module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boolean Cube Edge Isoperimetry and Projected VC Rademacher Width (`arXiv:2608.06363v1`)

Formalization of the Boolean cube notation, Lipschitz property of Hamming distance to a finite
trace, the Dudley-chaining/Haussler bound on projected Rademacher width, and the class-dependent
edge isoperimetric inequality from Section 2 of *An Optimal Agnostic PAC Algorithm*
(`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.cubeFlip`, `Papers.arxiv_2608_06363.cubeDisagree`,
  `Papers.arxiv_2608_06363.cubeDist`, `Papers.arxiv_2608_06363.cubeDist_abs_sub_le_one_of_adj`:
  coordinate flips, disagreement sets, distance to a finite trace, and `1`-Lipschitzness.
- `Papers.arxiv_2608_06363.cubeRadWidth`,
  `Papers.arxiv_2608_06363.cubeRadWidth_le_sixty_sqrt`:
  projected Rademacher width and the `60 * √(d * |D|)` VC entropy bound.
- `Papers.arxiv_2608_06363.projTrace`, `Papers.arxiv_2608_06363.fracOrientationWeight`,
  `Papers.arxiv_2608_06363.inducedCubeDirs`,
  `Papers.arxiv_2608_06363.fracOrientationWeight_add_cubeFlip`,
  `Papers.arxiv_2608_06363.sum_fracOrientationWeight_le`,
  `Papers.arxiv_2608_06363.card_inducedCubeEdges_eq_sum_fracOrientationWeight`,
  `Papers.arxiv_2608_06363.card_inducedCubeEdges_le`:
  fractional orientation weights and the class-dependent cube edge isoperimetric inequality.

## Source correspondence

Corresponds to Section 2 (lines 221–384), including `\eqref{eq:rho-lipschitz}`,
`\eqref{eq:vc-width}`, and `\Cref{lem:edge-rad}` (`\eqref{eq:fractional-edge}`,
`\eqref{eq:edge-rad}`, `\eqref{eq:edge-cut}`) of `main.tex`
(`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Cube Flips, Disagreement Sets, and Hamming Distance to Trace -/

section CubeDistance

/-- Flipping coordinate `p` of a binary labeling `v : P → ℤˣ`. -/
def cubeFlip {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) : P → ℤˣ :=
  Function.update v p (-v p)

/-- Definitional expansion of `cubeFlip`. -/
lemma cubeFlip_def {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) :
    cubeFlip v p = Function.update v p (-v p) := by rfl

/-- Evaluating `cubeFlip v p` at the flipped coordinate `p` negates `v p`. -/
@[simp]
theorem cubeFlip_self {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) :
    cubeFlip v p p = -v p := by
  rw [cubeFlip_def, Function.update_self]

/-- Evaluating `cubeFlip v p` at a coordinate `q ≠ p` leaves `v q` unchanged. -/
@[simp]
theorem cubeFlip_ne {P : Type*} [DecidableEq P] (v : P → ℤˣ) {p q : P} (hq : q ≠ p) :
    cubeFlip v p q = v q := by
  rw [cubeFlip_def, Function.update_of_ne hq]

/-- Flipping the same coordinate `p` twice recovers the original labeling `v`. -/
@[simp]
theorem cubeFlip_cubeFlip {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) :
    cubeFlip (cubeFlip v p) p = v := by
  ext q
  by_cases hq : q = p <;> simp [hq]

/-- Negating a unit in `ℤˣ` produces a distinct unit. -/
private lemma neg_units_int_ne_self (u : ℤˣ) : -u ≠ u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- `cubeFlip v p` is always distinct from `v`. -/
theorem cubeFlip_ne_self {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) :
    cubeFlip v p ≠ v := by
  intro h
  have hp : cubeFlip v p p = v p := congrFun h p
  rw [cubeFlip_self] at hp
  exact neg_units_int_ne_self (v p) hp

/-- For a fixed vertex `v`, the map `p ↦ cubeFlip v p` is injective. -/
theorem cubeFlip_right_injective {P : Type*} [DecidableEq P] (v : P → ℤˣ) :
    Function.Injective (cubeFlip v) := by
  intro p q hpq
  by_contra hne
  have hval : cubeFlip v p p = cubeFlip v q p := congrFun hpq p
  rw [cubeFlip_self, cubeFlip_ne v hne] at hval
  exact neg_units_int_ne_self (v p) hval

/-- Flipping coordinate `p` yields an adjacent vertex in `SimpleGraph.hammingGraph P ℤˣ`. -/
theorem hammingGraph_adj_cubeFlip {P : Type*} [DecidableEq P] (v : P → ℤˣ) (p : P) :
    (SimpleGraph.hammingGraph P ℤˣ).Adj v (cubeFlip v p) := by
  rw [cubeFlip_def]
  exact SimpleGraph.adj_hammingGraph_update v p (neg_units_int_ne_self (v p))

/-- Two labelings are adjacent in `SimpleGraph.hammingGraph P ℤˣ` if and only if one is obtained
from the other by flipping a single coordinate. -/
theorem hammingGraph_adj_iff_exists_cubeFlip {P : Type*} [DecidableEq P] {u v : P → ℤˣ} :
    (SimpleGraph.hammingGraph P ℤˣ).Adj u v ↔ ∃ p : P, v = cubeFlip u p := by
  refine ⟨fun hadj ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ hammingGraph_adj_cubeFlip u p⟩
  rw [SimpleGraph.hammingGraph_adj] at hadj
  obtain ⟨p, hne, heq⟩ := hadj
  refine ⟨p, funext fun q ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp
    rw [cubeFlip_self]
    rcases Int.units_eq_one_or (u q) with hu | hu <;>
      rcases Int.units_eq_one_or (v q) with hv | hv <;> simp_all
  · rw [cubeFlip_ne u hqp]
    exact (heq q hqp).symm

/-- Disagreement coordinate set `{p ∈ P | u p ≠ v p}` of two binary labelings on `P`. -/
def cubeDisagree {P : Type*} [Fintype P] (u v : P → ℤˣ) : Finset P :=
  Finset.univ.filter fun p ↦ u p ≠ v p

/-- Definitional expansion of `cubeDisagree`. -/
lemma cubeDisagree_def {P : Type*} [Fintype P] (u v : P → ℤˣ) :
    cubeDisagree u v = Finset.univ.filter fun p ↦ u p ≠ v p := by rfl

/-- Membership characterization for `cubeDisagree`. -/
@[simp, grind =]
theorem mem_cubeDisagree_iff {P : Type*} [Fintype P] {u v : P → ℤˣ} {p : P} :
    p ∈ cubeDisagree u v ↔ u p ≠ v p := by
  rw [cubeDisagree_def, Finset.mem_filter]
  simp

/-- Symmetry of `cubeDisagree`. -/
theorem cubeDisagree_comm {P : Type*} [Fintype P] (u v : P → ℤˣ) :
    cubeDisagree u v = cubeDisagree v u := by
  ext p
  simp [ne_comm]

/-- The disagreement set of a labeling with itself is empty. -/
@[simp]
theorem cubeDisagree_self {P : Type*} [Fintype P] (u : P → ℤˣ) :
    cubeDisagree u u = ∅ := by
  ext p
  simp

/-- The cardinality of `cubeDisagree u v` equals `hammingDist u v`. -/
theorem card_cubeDisagree_eq_hammingDist {P : Type*} [Fintype P] (u v : P → ℤˣ) :
    (cubeDisagree u v).card = hammingDist u v := by
  rw [cubeDisagree_def, hammingDist]

/-- Hamming distance from a labeling `v : P → ℤˣ` to a nonempty finite subset `ℱ ⊆ (P → ℤˣ)`. -/
def cubeDist {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (v : P → ℤˣ) : ℕ :=
  ℱ.inf' hℱ fun f ↦ hammingDist v f

/-- Definitional expansion of `cubeDist`. -/
lemma cubeDist_def {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (v : P → ℤˣ) : cubeDist ℱ hℱ v = ℱ.inf' hℱ fun f ↦ hammingDist v f := by rfl

/-- `cubeDist ℱ hℱ v` is bounded above by `hammingDist v f` for any `f ∈ ℱ`. -/
theorem cubeDist_le {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (v : P → ℤˣ) {f : P → ℤˣ} (hf : f ∈ ℱ) : cubeDist ℱ hℱ v ≤ hammingDist v f :=
  Finset.inf'_le (fun g ↦ hammingDist v g) hf

/-- There exists `f ∈ ℱ` attaining `hammingDist v f = cubeDist ℱ hℱ v`. -/
theorem exists_mem_cubeDist_eq {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (v : P → ℤˣ) : ∃ f ∈ ℱ, hammingDist v f = cubeDist ℱ hℱ v := by
  obtain ⟨f, hf, hmin⟩ := ℱ.exists_mem_eq_inf' hℱ fun g ↦ hammingDist v g
  exact ⟨f, hf, hmin.symm.trans (cubeDist_def ℱ hℱ v).symm⟩

/-- `cubeDist ℱ hℱ v = 0` if and only if `v ∈ ℱ`. -/
theorem cubeDist_eq_zero_iff {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (v : P → ℤˣ) : cubeDist ℱ hℱ v = 0 ↔ v ∈ ℱ := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨f, hf, hdist⟩ := exists_mem_cubeDist_eq ℱ hℱ v
    rw [h0] at hdist
    exact (hammingDist_eq_zero.mp hdist) ▸ hf
  · exact Nat.eq_zero_of_le_zero ((cubeDist_le ℱ hℱ v hv).trans_eq (hammingDist_self v))

/-- Adjacent cube vertices satisfy `|cubeDist ℱ hℱ v - cubeDist ℱ hℱ v'| ≤ 1` in `ℕ`-`ℤ`
notation. -/
theorem cubeDist_natAbs_sub_le_one_of_adj {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) {v v' : P → ℤˣ} (hadj : (SimpleGraph.hammingGraph P ℤˣ).Adj v v') :
    ((cubeDist ℱ hℱ v : ℤ) - (cubeDist ℱ hℱ v' : ℤ)).natAbs ≤ 1 := by
  have hvv' : hammingDist v v' = 1 :=
    SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one.mp hadj
  have htri₁ : cubeDist ℱ hℱ v ≤ cubeDist ℱ hℱ v' + 1 := by
    obtain ⟨f, hf, hdist⟩ := exists_mem_cubeDist_eq ℱ hℱ v'
    calc
      cubeDist ℱ hℱ v ≤ hammingDist v f := cubeDist_le ℱ hℱ v hf
      _ ≤ hammingDist v v' + hammingDist v' f := hammingDist_triangle v v' f
      _ = cubeDist ℱ hℱ v' + 1 := by rw [hvv', hdist, Nat.add_comm]
  have htri₂ : cubeDist ℱ hℱ v' ≤ cubeDist ℱ hℱ v + 1 := by
    obtain ⟨f, hf, hdist⟩ := exists_mem_cubeDist_eq ℱ hℱ v
    calc
      cubeDist ℱ hℱ v' ≤ hammingDist v' f := cubeDist_le ℱ hℱ v' hf
      _ ≤ hammingDist v' v + hammingDist v f := hammingDist_triangle v' v f
      _ = cubeDist ℱ hℱ v + 1 := by rw [hammingDist_comm v' v, hvv', hdist, Nat.add_comm]
  omega

/-- Adjacent cube vertices satisfy `|(cubeDist ℱ hℱ v : ℝ) - cubeDist ℱ hℱ v'| ≤ 1`. -/
theorem cubeDist_abs_sub_le_one_of_adj {P : Type*} [Fintype P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) {v v' : P → ℤˣ} (hadj : (SimpleGraph.hammingGraph P ℤˣ).Adj v v') :
    |(cubeDist ℱ hℱ v : ℝ) - (cubeDist ℱ hℱ v' : ℝ)| ≤ 1 := by
  have hnat := cubeDist_natAbs_sub_le_one_of_adj ℱ hℱ hadj
  have hle : |(cubeDist ℱ hℱ v : ℤ) - (cubeDist ℱ hℱ v' : ℤ)| ≤ 1 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnat
  exact_mod_cast hle

end CubeDistance

/-! ### 2. Projected Rademacher Width and VC Entropy Bound -/

section ProjectedRademacherWidth

/-- Unnormalized signed Rademacher width of the projection of `ℱ` onto a coordinate set `D`. -/
def cubeRadWidth {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (D : Finset P) : ℝ :=
  𝔼 ε : P → ℤˣ, ℱ.sup' hℱ fun f ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * ((f p : ℤ) : ℝ)

/-- Definitional expansion of `cubeRadWidth`. -/
lemma cubeRadWidth_def {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (D : Finset P) :
    cubeRadWidth ℱ hℱ D =
      𝔼 ε : P → ℤˣ, ℱ.sup' hℱ fun f ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * ((f p : ℤ) : ℝ) := by rfl

/-- Projected Rademacher width on the empty coordinate set vanishes. -/
@[simp]
theorem cubeRadWidth_empty {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) : cubeRadWidth ℱ hℱ ∅ = 0 := by
  simp [cubeRadWidth_def]

/-- Expectation of a linear form over uniform `ℤˣ`-valued signs vanishes. -/
private lemma expect_sum_sign_mul_eq_zero {P : Type*} [Fintype P] [DecidableEq P] (D : Finset P)
    (c : P → ℝ) : (𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ) * c p) = 0 := by
  have hneg : (𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ) * c p) =
      -𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ) * c p := by
    rw [← Finset.expect_neg_distrib]
    exact Fintype.expect_equiv (Equiv.neg (P → ℤˣ)) _ _ fun ε ↦ by
      simp [Finset.sum_neg_distrib]
  linarith

/-- Projected Rademacher width is nonnegative. -/
theorem cubeRadWidth_nonneg {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (D : Finset P) : 0 ≤ cubeRadWidth ℱ hℱ D := by
  obtain ⟨f₀, hf₀⟩ := id hℱ
  have hzero : (𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ) * ((f₀ p : ℤ) : ℝ)) = 0 :=
    expect_sum_sign_mul_eq_zero D fun p ↦ ((f₀ p : ℤ) : ℝ)
  rw [← hzero, cubeRadWidth_def]
  exact Finset.expect_le_expect fun ε _ ↦ Finset.le_sup'
    (fun f ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * ((f p : ℤ) : ℝ)) hf₀

private lemma expect_pi_units_congr {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ)
    (F : (κ → ℤˣ) → ℝ) :
    @Finset.expect (κ → ℤˣ) ℝ _ _
        (@Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _)) F =
      @Finset.expect (κ → ℤˣ) ℝ _ _
        (@Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _)) F := by
  congr 1
  ext ε
  simp

private lemma cubeRadWidth_eq_card_mul_expect {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (P → ℤˣ)} (hℱ : ℱ.Nonempty) {D : Finset P} (hD : D.Nonempty) :
    let _ : Nonempty ↥D := Finset.Nonempty.to_subtype hD
    let 𝒢 : Finset (↥D → ℝ) := ℱ.image fun f p ↦ ((f p.1 : ℤ) : ℝ)
    have h𝒢 : 𝒢.Nonempty := hℱ.image _
    cubeRadWidth ℱ hℱ D = (D.card : ℝ) *
      (let _ := Classical.decEq ↥D
       𝔼 δ : ↥D → ℤˣ, 𝒢.sup' h𝒢 fun g ↦
         ((Fintype.card ↥D : ℕ) : ℝ)⁻¹ * ∑ p : ↥D, ((δ p : ℤ) : ℝ) * g p) := by
  intro _ 𝒢 h𝒢
  let eSplit : (P → ℤˣ) ≃ (↥D → ℤˣ) × ({p : P // p ∉ D} → ℤˣ) :=
    { toFun := fun ε ↦ (fun p ↦ ε p.1, fun q ↦ ε q.1)
      invFun := fun p q ↦ if hq : q ∈ D then p.1 ⟨q, hq⟩ else p.2 ⟨q, hq⟩
      left_inv := fun ε ↦ by ext q; by_cases hq : q ∈ D <;> simp [hq]
      right_inv := fun p ↦ by
        ext q
        · simp [q.2]
        · simp [q.2] }
  have hsplit : cubeRadWidth ℱ hℱ D =
      𝔼 δ : ↥D → ℤˣ, ℱ.sup' hℱ fun f ↦ ∑ p : ↥D, ((δ p : ℤ) : ℝ) * ((f p.1 : ℤ) : ℝ) := by
    rw [cubeRadWidth_def]
    have heq := Fintype.expect_equiv eSplit
      (fun ε ↦ ℱ.sup' hℱ fun f ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * ((f p : ℤ) : ℝ))
      (fun p ↦ ℱ.sup' hℱ fun f ↦ ∑ q : ↥D, ((p.1 q : ℤ) : ℝ) * ((f q.1 : ℤ) : ℝ))
      fun ε ↦ by
        congr 1; ext f
        exact (Finset.sum_coe_sort D fun q ↦ ((ε q : ℤ) : ℝ) * ((f q : ℤ) : ℝ)).symm
    rw [heq, ← Finset.univ_product_univ, Finset.expect_product]
    simp
  have hsup_img : ∀ δ : ↥D → ℤˣ,
      (ℱ.sup' hℱ fun f ↦ ∑ p : ↥D, ((δ p : ℤ) : ℝ) * ((f p.1 : ℤ) : ℝ)) =
        𝒢.sup' h𝒢 fun g ↦ ∑ p : ↥D, ((δ p : ℤ) : ℝ) * g p := fun δ ↦ by
    dsimp only [𝒢]
    rw [Finset.sup'_image]
    rfl
  simp_rw [hsup_img] at hsplit
  have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hcard_eq : (Fintype.card ↥D : ℝ) = (D.card : ℝ) := by rw [Fintype.card_coe]
  rw [hsplit, expect_pi_units_congr Subtype.instDecidableEq (Classical.decEq ↥D)]
  dsimp only
  have hmul_sup : ∀ δ : ↥D → ℤˣ,
      (𝒢.sup' h𝒢 fun g ↦ ∑ p : ↥D, ((δ p : ℤ) : ℝ) * g p) =
        (D.card : ℝ) * (𝒢.sup' h𝒢 fun g ↦
          ((Fintype.card ↥D : ℕ) : ℝ)⁻¹ * ∑ p : ↥D, ((δ p : ℤ) : ℝ) * g p) := fun δ ↦ by
    rw [Finset.mul₀_sup' hcard_pos.le]
    congr 1; ext g
    rw [hcard_eq, mul_inv_cancel_left₀ hcard_pos.ne']
  simp_rw [hmul_sup, ← Finset.mul_expect]

private lemma empiricalL2Dist_toRealOn_eq {P : Type*} [DecidableEq P]
    (D : Finset P) (f₁ f₂ : P → ℤˣ) :
    empiricalL2Dist (id : ↥D → ↥D) (fun p : ↥D ↦ ((f₁ p.1 : ℤ) : ℝ))
      (fun p : ↥D ↦ ((f₂ p.1 : ℤ) : ℝ)) =
      2 * √(((symmDiff (D.filter fun p ↦ f₁ p = 1) (D.filter fun p ↦ f₂ p = 1)).card : ℝ) /
        (D.card : ℝ)) := by
  by_cases hD : D = ∅
  · subst hD; simp
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_coe]
  let A₁ := D.filter fun p ↦ f₁ p = 1
  let A₂ := D.filter fun p ↦ f₂ p = 1
  have hsq : ∀ p : P, (((f₁ p : ℤ) : ℝ) - ((f₂ p : ℤ) : ℝ)) ^ 2 =
      if f₁ p ≠ f₂ p then (4 : ℝ) else 0 := fun p ↦ by
    rcases Int.units_eq_one_or (f₁ p) with h1 | h1 <;>
      rcases Int.units_eq_one_or (f₂ p) with h2 | h2 <;> simp [h1, h2] <;> norm_num
  have hfilt : symmDiff A₁ A₂ = D.filter fun p ↦ f₁ p ≠ f₂ p := by
    ext p
    simp only [Finset.mem_symmDiff, Finset.mem_filter, A₁, A₂]
    rcases Int.units_eq_one_or (f₁ p) with h1 | h1 <;>
      rcases Int.units_eq_one_or (f₂ p) with h2 | h2 <;> simp [h1, h2]
  have hsum : (∑ p : ↥D, (((f₁ p.1 : ℤ) : ℝ) - ((f₂ p.1 : ℤ) : ℝ)) ^ 2) =
      4 * ((symmDiff A₁ A₂).card : ℝ) := by
    rw [Finset.sum_coe_sort D fun p ↦ (((f₁ p : ℤ) : ℝ) - ((f₂ p : ℤ) : ℝ)) ^ 2]
    simp_rw [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt]
    ring
  change √((D.card : ℝ)⁻¹ * ∑ p : ↥D, (((f₁ p.1 : ℤ) : ℝ) - ((f₂ p.1 : ℤ) : ℝ)) ^ 2) = _
  rw [hsum, show (D.card : ℝ)⁻¹ * (4 * ((symmDiff A₁ A₂).card : ℝ)) =
      (2 : ℝ) ^ 2 * (((symmDiff A₁ A₂).card : ℝ) / (D.card : ℝ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private lemma nat_add_one_le_two_pow : ∀ d : ℕ, d + 1 ≤ 2 ^ d
  | 0 => by decide
  | d + 1 => by
    have ih := nat_add_one_le_two_pow d
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

private lemma dudley_integrand_bound_aux {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    √(1 + 2 * Real.log 2 - Real.log u) ≤ 7 / 5 + (5 / 14) * (Real.log 2 - Real.log u) := by
  let x : ℝ := Real.log 2 - Real.log u
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log hu0 hu2)
  have hlog2 : Real.log 2 < 19 / 25 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsq : 1 + 2 * Real.log 2 - Real.log u ≤ (7 / 5 + (5 / 14) * x) ^ 2 := by
    have h1 : 1 + 2 * Real.log 2 - Real.log u = (1 + Real.log 2) + x := by simp [x]; ring
    have h2 : (7 / 5 + (5 / 14) * x) ^ 2 = 49 / 25 + x + (25 / 196) * x ^ 2 := by ring
    nlinarith [sq_nonneg x]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma intervalIntegral_sqrt_entropy_aux :
    ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Ioc 0 2) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 2, g u ≤ 7 / 5 + (5 / 14) * (Real.log 2 - Real.log u)) →
      ∫ u in Set.Ioc (0 : ℝ) 2, g u ≤ 123 / 35 := by
  intro g hg_int hg_le
  let H : ℝ → ℝ := fun u ↦ (123 / 70) * u + (5 / 14) * (u * Real.log 2 - u * Real.log u)
  let H' : ℝ → ℝ := fun u ↦ 7 / 5 + (5 / 14) * (Real.log 2 - Real.log u)
  have hH_cont : ContinuousOn H (Set.Icc 0 2) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log))
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt H (H' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ ↦ (123 / 70) * t) (123 / 70) u := by
      simpa using (hasDerivAt_id u).const_mul (123 / 70 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log 2) (Real.log 2) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.log 2)
    have h3 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log u + 1) u :=
      Real.hasDerivAt_mul_log hu.1.ne'
    have hcomb := h1.add ((h2.sub h3).const_mul (5 / 14 : ℝ))
    convert hcomb using 1
    simp only [H']
    ring
  have hH'_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 2, 0 ≤ H' u := fun u hu ↦ by
    have hlog : Real.log u ≤ Real.log 2 := Real.log_le_log hu.1 hu.2.le
    dsimp only [H']
    linarith
  have hH'_int : IntegrableOn H' (Set.Ioc 0 2) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hH_cont hH_deriv hH'_nonneg
  have hH'_ii : IntervalIntegrable H' volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr hH'_int
  have hftc : ∫ u in (0 : ℝ)..2, H' u = H 2 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hH_cont hH_deriv hH'_ii
  have hval : H 2 - H 0 = 123 / 35 := by
    simp only [H, zero_mul, Real.log_zero, mul_zero, sub_self, add_zero, sub_zero]
    norm_num
  have hmono : ∫ u in Set.Ioc (0 : ℝ) 2, g u ≤ ∫ u in Set.Ioc (0 : ℝ) 2, H' u :=
    setIntegral_mono_on hg_int hH'_int measurableSet_Ioc fun u hu ↦ hg_le u hu
  have h_eq : ∫ u in Set.Ioc (0 : ℝ) 2, H' u = ∫ u in (0 : ℝ)..2, H' u :=
    (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)).symm
  linarith

/-- **Projected VC Rademacher width bound**: if `1 ≤ d` and `HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d`,
then `cubeRadWidth ℱ hℱ D ≤ 60 * √((d : ℝ) * D.card)` for every `D : Finset P`. -/
theorem cubeRadWidth_le_sixty_sqrt {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) {d : ℕ} (hd : 1 ≤ d)
    (hvc : HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d) (D : Finset P) :
    cubeRadWidth ℱ hℱ D ≤ 60 * √((d : ℝ) * D.card) := by
  by_cases hD : D = ∅
  · subst hD; simp [cubeRadWidth_empty]
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  let _ : Nonempty ↥D := Finset.Nonempty.to_subtype hDne
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  let toRealOn : (P → ℤˣ) → (↥D → ℝ) := fun f p ↦ ((f p.1 : ℤ) : ℝ)
  let 𝒢 : Finset (↥D → ℝ) := ℱ.image toRealOn
  have h𝒢 : 𝒢.Nonempty := hℱ.image toRealOn
  let S : Set (EmpiricalL2 (id : ↥D → ↥D)) := toEmpiricalL2 id '' (𝒢 : Set (↥D → ℝ))
  have hdiam : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, empiricalL2Dist (id : ↥D → ↥D) g₁ g₂ ≤ 2 := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    rw [empiricalL2Dist_toRealOn_eq]
    have hsub : symmDiff (D.filter fun p ↦ f₁ p = 1) (D.filter fun p ↦ f₂ p = 1) ⊆ D :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hfrac : (((symmDiff (D.filter fun p ↦ f₁ p = 1) (D.filter fun p ↦ f₂ p = 1)).card : ℝ)) /
        (D.card : ℝ) ≤ 1 :=
      (div_le_one hD_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hsub))
    calc
      2 * √(((symmDiff (D.filter fun p ↦ f₁ p = 1) (D.filter fun p ↦ f₂ p = 1)).card : ℝ) /
          (D.card : ℝ)) ≤ 2 * √1 := by gcongr
      _ = 2 := by norm_num
  have hchain := expect_sup'_rademacher_le_dudleyEntropyIntegral (id : ↥D → ↥D) h𝒢
    (D := 2) (by norm_num) hdiam
  have hrad_le : cubeRadWidth ℱ hℱ D ≤ 12 * √(D.card : ℝ) * dudleyEntropyIntegral 2 S := by
    rw [cubeRadWidth_eq_card_mul_expect hℱ hDne]
    calc
      (D.card : ℝ) * _ ≤ (D.card : ℝ) *
          (12 / √(Fintype.card ↥D : ℝ) * dudleyEntropyIntegral 2 S) :=
        mul_le_mul_of_nonneg_left hchain hD_pos.le
      _ = 12 * √(D.card : ℝ) * dudleyEntropyIntegral 2 S := by
        rw [Fintype.card_coe]
        have hsqrt_pos : 0 < √(D.card : ℝ) := Real.sqrt_pos.mpr hD_pos
        have hsq : (D.card : ℝ) = √(D.card : ℝ) * √(D.card : ℝ) :=
          (Real.mul_self_sqrt hD_pos.le).symm
        calc
          (D.card : ℝ) * (12 / √(D.card : ℝ) * dudleyEntropyIntegral 2 S)
              = (√(D.card : ℝ) * √(D.card : ℝ)) *
                  (12 / √(D.card : ℝ) * dudleyEntropyIntegral 2 S) := by rw [← hsq]
          _ = √(D.card : ℝ) * (√(D.card : ℝ) * (12 / √(D.card : ℝ))) *
                dudleyEntropyIntegral 2 S := by ring
          _ = 12 * √(D.card : ℝ) * dudleyEntropyIntegral 2 S := by
            rw [mul_div_cancel₀ _ hsqrt_pos.ne']; ring
  let 𝒜 : Finset (Finset P) := (posFinsetFamily ℱ).trace D
  have h𝒜_sub : 𝒜 ⊆ D.powerset := Finset.trace_subset_powerset _ D
  have h𝒜_vc : 𝒜.vcDim ≤ d :=
    (Finset.vcDim_trace_le _ D).trans (vcDim_posFinsetFamily_le_of_hasBinaryVCDimLe hvc)
  have hcov_pt : ∀ ε ∈ Set.Ioc (0 : ℝ) 2,
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
        √(2 * (d : ℝ)) * (7 / 5 + (5 / 14) * (Real.log 2 - Real.log ε)) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε2 : ε ≤ 2 := hε.2
    let s : ℝ := (D.card : ℝ) * ε ^ 2 / 4
    have hs_pos : 0 < s := by positivity
    obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcov⟩ :=
      Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜 hs_pos
    have hℳ_haussler :
        (ℳ.card : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * D.card / s) ^ d) :=
      hℳsep.card_le_max_one_haussler (hℳ𝒜.trans h𝒜_sub)
        ((Finset.vcDim_mono hℳ𝒜).trans h𝒜_vc) hs_pos
    have hbase : 2 * Real.exp 1 * D.card / s = 8 * Real.exp 1 / ε ^ 2 := by
      simp only [s]; field_simp [hD_pos.ne', hε0.ne']; norm_num
    have hpow_ge_one : (1 : ℝ) ≤ (4 * Real.exp 1 / ε) ^ (2 * d) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hratio : (1 : ℝ) ≤ 4 * Real.exp 1 / ε := by
        rw [one_le_div hε0]
        linarith
      exact one_le_pow₀ hratio
    have hpow_bound :
        Real.exp 1 * ((d : ℝ) + 1) * (8 * Real.exp 1 / ε ^ 2) ^ d ≤
          (4 * Real.exp 1 / ε) ^ (2 * d) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hexp_pow : Real.exp 1 ≤ Real.exp 1 ^ d := by
        simpa using pow_le_pow_right₀ hexp1 hd
      have hd2 : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast nat_add_one_le_two_pow d
      have hrhs : (4 * Real.exp 1 / ε) ^ (2 * d) =
          Real.exp 1 ^ d * (2 : ℝ) ^ d * (8 * Real.exp 1 / ε ^ 2) ^ d := by
        rw [pow_mul, div_pow, mul_pow,
          show (4 : ℝ) ^ 2 = 16 by norm_num,
          show 16 * Real.exp 1 ^ 2 / ε ^ 2 = Real.exp 1 * 2 * (8 * Real.exp 1 / ε ^ 2) by ring,
          mul_pow, mul_pow]
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hexp_pow hd2 (by positivity) (by positivity))
        (by positivity)
    have hℳ_le : (ℳ.card : ℝ) ≤ (4 * Real.exp 1 / ε) ^ (2 * d) := by
      rw [hbase] at hℳ_haussler
      exact hℳ_haussler.trans (max_le hpow_ge_one hpow_bound)
    have hrep : ∀ M ∈ ℳ, ∃ f ∈ ℱ, D.filter (fun p ↦ f p = 1) = M := by
      intro M hM
      have hM_tr := hℳ𝒜 hM
      obtain ⟨B, hB, hDB⟩ := Finset.mem_trace.mp hM_tr
      obtain ⟨f, hf, rfl⟩ := mem_posFinsetFamily_iff.mp hB
      refine ⟨f, hf, ?_⟩
      rw [← hDB]
      ext p
      simp [Finset.mem_inter, Finset.mem_filter]
    choose rep hrep_mem hrep_eq using fun M : ↥ℳ ↦ hrep M.1 M.2
    let C : Set (EmpiricalL2 (id : ↥D → ↥D)) :=
      Set.range fun M : ↥ℳ ↦ toEmpiricalL2 id (toRealOn (rep M))
    have hC_sub : C ⊆ S := by
      rintro _ ⟨M, rfl⟩
      exact Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hrep_mem M)))
    have hC_cov : Metric.IsCover (Real.toNNReal ε) S C := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      let A : Finset P := D.filter fun p ↦ f p = 1
      have hA_mem : A ∈ 𝒜 := by
        refine Finset.mem_trace.mpr ⟨Finset.univ.filter fun p ↦ f p = 1,
          mem_posFinsetFamily_iff.mpr ⟨f, hf, rfl⟩, ?_⟩
        ext p; simp [A]
      obtain ⟨M, hM, hAM⟩ := hℳcov A hA_mem
      refine ⟨toEmpiricalL2 id (toRealOn (rep ⟨M, hM⟩)), ⟨⟨M, hM⟩, rfl⟩, ?_⟩
      change edist (toEmpiricalL2 id (toRealOn f)) (toEmpiricalL2 id (toRealOn (rep ⟨M, hM⟩))) ≤
        Real.toNNReal ε
      rw [edist_dist, dist_toEmpiricalL2, empiricalL2Dist_toRealOn_eq, hrep_eq ⟨M, hM⟩]
      have hdist_le : 2 * √(((symmDiff A M).card : ℝ) / (D.card : ℝ)) ≤ ε := by
        have h1 : ((symmDiff A M).card : ℝ) / (D.card : ℝ) ≤ ε ^ 2 / 4 := by
          rw [div_le_iff₀ hD_pos]
          linarith [show s = (D.card : ℝ) * (ε ^ 2 / 4) by simp [s]; ring]
        calc
          2 * √(((symmDiff A M).card : ℝ) / (D.card : ℝ)) ≤ 2 * √(ε ^ 2 / 4) := by gcongr
          _ = 2 * √((ε / 2) ^ 2) := by congr 2; ring
          _ = ε := by rw [Real.sqrt_sq (by positivity)]; ring
      exact ENNReal.ofReal_le_coe.mpr (by simpa [Real.coe_toNNReal _ hε0.le] using hdist_le)
    have hC_encard : C.encard ≤ (ℳ.card : ℕ∞) := by
      rw [show C = (fun M : ↥ℳ ↦ toEmpiricalL2 id (toRealOn (rep M))) '' Set.univ by
        exact Set.image_univ.symm]
      exact (Set.encard_image_le _ _).trans_eq (by simp)
    have hcov_le_ℳ :
        ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤ (ℳ.card : ℝ) := by
      have hle : Metric.coveringNumber (Real.toNNReal ε) S ≤ (ℳ.card : ℕ∞) :=
        (hC_cov.coveringNumber_le_encard hC_sub).trans hC_encard
      exact_mod_cast ENat.toNat_le_of_le_natCast hle
    have hcov_le : ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤
        (4 * Real.exp 1 / ε) ^ (2 * d) := hcov_le_ℳ.trans hℳ_le
    by_cases hN0 : (Metric.coveringNumber (Real.toNNReal ε) S).toNat = 0
    · rw [hN0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
      have hlog : Real.log ε ≤ Real.log 2 := Real.log_le_log hε0 hε2
      have : 0 ≤ 7 / 5 + (5 / 14) * (Real.log 2 - Real.log ε) := by linarith
      exact mul_nonneg (Real.sqrt_nonneg _) this
    · have hN_pos : (0 : ℝ) < ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤
          2 * (d : ℝ) * (1 + 2 * Real.log 2 - Real.log ε) := by
        calc
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)
              ≤ Real.log ((4 * Real.exp 1 / ε) ^ (2 * d)) :=
            Real.log_le_log hN_pos hcov_le
          _ = ((2 * d : ℕ) : ℝ) * Real.log (4 * Real.exp 1 / ε) := Real.log_pow _ _
          _ = 2 * (d : ℝ) * (Real.log (4 * Real.exp 1) - Real.log ε) := by
            push_cast
            rw [Real.log_div (by positivity) hε0.ne']
          _ = 2 * (d : ℝ) * (Real.log ((2 : ℝ) ^ 2) + Real.log (Real.exp 1) - Real.log ε) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne']
            norm_num
          _ = 2 * (d : ℝ) * (1 + 2 * Real.log 2 - Real.log ε) := by
            rw [Real.log_pow, Real.log_exp]
            push_cast
            ring
      have hsqrt_le : √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
          √(2 * (d : ℝ)) * √(1 + 2 * Real.log 2 - Real.log ε) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hlog_le
      exact hsqrt_le.trans (mul_le_mul_of_nonneg_left (dudley_integrand_bound_aux hε0 hε2)
        (Real.sqrt_nonneg _))
  have hS_fin : S.Finite := (𝒢.finite_toSet).image _
  have hdud_int : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
      (Set.Ioc 0 2) := integrableOn_dudleyEntropyIntegrand_of_finite hS_fin 2
  have hdud_le : dudleyEntropyIntegral 2 S ≤ √(2 * (d : ℝ)) * (123 / 35) := by
    rw [dudleyEntropyIntegral_def]
    by_cases hd0 : √(2 * (d : ℝ)) = 0
    · have hd0_eq : (2 * (d : ℝ)) = 0 := (Real.sqrt_eq_zero (by positivity)).mp hd0
      have : (d : ℝ) = 0 := by linarith
      have : d = 0 := Nat.cast_eq_zero.mp this
      omega
    have hsqrt_pos : 0 < √(2 * (d : ℝ)) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    have hscaled : ∫ ε in Set.Ioc (0 : ℝ) 2,
        (√(2 * (d : ℝ)))⁻¹ * √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
        123 / 35 :=
      intervalIntegral_sqrt_entropy_aux (hdud_int.const_mul _) fun u hu ↦ by
        rw [inv_mul_le_iff₀ hsqrt_pos]
        exact hcov_pt u hu
    rw [MeasureTheory.integral_const_mul, inv_mul_le_iff₀ hsqrt_pos] at hscaled
    exact hscaled
  have hconst : 12 * (123 / 35 : ℝ) * √2 ≤ 60 := by
    have h1 : (12 * (123 / 35 : ℝ) * √2) ^ 2 ≤ 60 ^ 2 := by
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  calc
    cubeRadWidth ℱ hℱ D ≤ 12 * √(D.card : ℝ) * dudleyEntropyIntegral 2 S := hrad_le
    _ ≤ 12 * √(D.card : ℝ) * (√(2 * (d : ℝ)) * (123 / 35)) := by gcongr
    _ = (12 * (123 / 35 : ℝ) * √2) * √((d : ℝ) * D.card) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (Nat.cast_nonneg d)]
      ring
    _ ≤ 60 * √((d : ℝ) * D.card) := by gcongr

end ProjectedRademacherWidth

/-! ### 3. Fractional Cube Orientation and Class-Dependent Edge Isoperimetry -/

section EdgeIsoperimetry

/-- Deterministic trace projection `projTrace ℱ hℱ T v` choosing the canonical element of `ℱ`
(with respect to `ℱ.equivFin`) that minimizes `#(T.filter fun p ↦ v p ≠ f p)`. -/
def projTrace {P : Type*} (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (T : Finset P) (v : P → ℤˣ) : P → ℤˣ :=
  let m : ℕ := ℱ.inf' hℱ fun f ↦ (T.filter fun p ↦ v p ≠ f p).card
  let e : ↥ℱ ≃ Fin ℱ.card := ℱ.equivFin
  let S : Finset (Fin ℱ.card) :=
    Finset.univ.filter fun i ↦ (T.filter fun p ↦ v p ≠ (e.symm i).1 p).card = m
  have hS : S.Nonempty := by
    obtain ⟨f, hf, hmin⟩ := ℱ.exists_mem_eq_inf' hℱ fun g ↦ (T.filter fun p ↦ v p ≠ g p).card
    refine ⟨e ⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [m] using hmin.symm
  (e.symm (S.min' hS)).1

/-- Definitional expansion of `projTrace`. -/
lemma projTrace_def {P : Type*} (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (T : Finset P) (v : P → ℤˣ) :
    projTrace ℱ hℱ T v =
      (let m : ℕ := ℱ.inf' hℱ fun f ↦ (T.filter fun p ↦ v p ≠ f p).card
       let e : ↥ℱ ≃ Fin ℱ.card := ℱ.equivFin
       let S : Finset (Fin ℱ.card) :=
         Finset.univ.filter fun i ↦ (T.filter fun p ↦ v p ≠ (e.symm i).1 p).card = m
       have hS : S.Nonempty := by
         obtain ⟨f, hf, hmin⟩ := ℱ.exists_mem_eq_inf' hℱ fun g ↦ (T.filter fun p ↦ v p ≠ g p).card
         refine ⟨e ⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
         simpa [m] using hmin.symm
       (e.symm (S.min' hS)).1) := by rfl

/-- `projTrace ℱ hℱ T v` always belongs to `ℱ`. -/
theorem projTrace_mem {P : Type*} (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (T : Finset P) (v : P → ℤˣ) : projTrace ℱ hℱ T v ∈ ℱ := by
  rw [projTrace_def]
  exact (ℱ.equivFin.symm _).2

/-- `projTrace ℱ hℱ T v` attains the minimum disagreement cardinality on `T` over `ℱ`. -/
theorem card_filter_projTrace_eq_inf' {P : Type*} (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (T : Finset P) (v : P → ℤˣ) :
    (T.filter fun p ↦ v p ≠ projTrace ℱ hℱ T v p).card =
      ℱ.inf' hℱ fun f ↦ (T.filter fun p ↦ v p ≠ f p).card := by
  rw [projTrace_def]
  dsimp only
  set m : ℕ := ℱ.inf' hℱ fun f ↦ (T.filter fun p ↦ v p ≠ f p).card
  set e : ↥ℱ ≃ Fin ℱ.card := ℱ.equivFin
  set S : Finset (Fin ℱ.card) :=
    Finset.univ.filter fun i ↦ (T.filter fun p ↦ v p ≠ (e.symm i).1 p).card = m
  have hS : S.Nonempty := by
    obtain ⟨f, hf, hmin⟩ := ℱ.exists_mem_eq_inf' hℱ fun g ↦ (T.filter fun p ↦ v p ≠ g p).card
    refine ⟨e ⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [m] using hmin.symm
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- `projTrace ℱ hℱ T v` has no more disagreements on `T` than any `f ∈ ℱ`. -/
theorem card_filter_projTrace_le {P : Type*} (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (T : Finset P) (v : P → ℤˣ) {f : P → ℤˣ} (hf : f ∈ ℱ) :
    (T.filter fun p ↦ v p ≠ projTrace ℱ hℱ T v p).card ≤ (T.filter fun p ↦ v p ≠ f p).card :=
  (card_filter_projTrace_eq_inf' ℱ hℱ T v).trans_le (Finset.inf'_le _ hf)

/-- `projTrace ℱ hℱ T v` depends on `v` only through its restriction to `T`. -/
theorem projTrace_congr {P : Type*} (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty)
    (T : Finset P) {v v' : P → ℤˣ} (hvv' : ∀ p ∈ T, v p = v' p) :
    projTrace ℱ hℱ T v = projTrace ℱ hℱ T v' := by
  have hfilt : ∀ f : P → ℤˣ,
      (T.filter fun p ↦ v p ≠ f p) = (T.filter fun p ↦ v' p ≠ f p) := fun f ↦
    Finset.filter_congr fun p hp ↦ by rw [hvv' p hp]
  simp only [projTrace_def, hfilt]

/-- Fractional orientation weight `w_{v, p}` defined as twice the unconditional probability over
random coordinate subsets `T = {q | ε q = -1}` that `p ∉ T` and `(projTrace ℱ hℱ T v) p ≠ v p`. -/
def fracOrientationWeight {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Finset (P → ℤˣ))
    (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (p : P) : ℝ :=
  2 * 𝔼 ε : P → ℤˣ,
    if ε p = 1 ∧ projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) v p ≠ v p then 1 else 0

/-- Definitional expansion of `fracOrientationWeight`. -/
lemma fracOrientationWeight_def {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (p : P) :
    fracOrientationWeight ℱ hℱ v p =
      2 * 𝔼 ε : P → ℤˣ,
        if ε p = 1 ∧ projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) v p ≠ v p then 1
        else 0 := by rfl

/-- Fractional orientation weights are nonnegative. -/
theorem fracOrientationWeight_nonneg {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (p : P) :
    0 ≤ fracOrientationWeight ℱ hℱ v p := by
  rw [fracOrientationWeight_def]
  exact mul_nonneg zero_le_two (Finset.expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma two_mul_expect_sign_eq_one {P : Type*} [Fintype P] [DecidableEq P] (p : P)
    (s : ℤˣ) : (2 : ℝ) * (𝔼 ε : P → ℤˣ, if ε p = s then (1 : ℝ) else 0) = 1 := by
  let flipEquiv : (P → ℤˣ) ≃ (P → ℤˣ) :=
    { toFun := fun ε ↦ cubeFlip ε p
      invFun := fun ε ↦ cubeFlip ε p
      left_inv := fun ε ↦ cubeFlip_cubeFlip ε p
      right_inv := fun ε ↦ cubeFlip_cubeFlip ε p }
  have hflip : (𝔼 ε : P → ℤˣ, if ε p = s then (1 : ℝ) else 0) =
      𝔼 ε : P → ℤˣ, if ε p = -s then (1 : ℝ) else 0 := by
    refine Fintype.expect_equiv flipEquiv _ _ fun ε ↦ ?_
    simp only [flipEquiv, Equiv.coe_fn_mk, cubeFlip_self]
    rcases Int.units_eq_one_or (ε p) with h1 | h1 <;>
      rcases Int.units_eq_one_or s with h2 | h2 <;> simp [h1, h2]
  have hsum : (𝔼 ε : P → ℤˣ, if ε p = s then (1 : ℝ) else 0) +
      (𝔼 ε : P → ℤˣ, if ε p = -s then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.expect_add_distrib]
    have hpt : ∀ ε : P → ℤˣ,
        (if ε p = s then (1 : ℝ) else 0) + (if ε p = -s then (1 : ℝ) else 0) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε p) with h1 | h1 <;>
        rcases Int.units_eq_one_or s with h2 | h2 <;> simp [h1, h2]
    simp_rw [hpt]
    simp
  linarith

/-- Endpoints of every cube edge have fractional orientation weights summing to `1`. -/
theorem fracOrientationWeight_add_cubeFlip {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (p : P) :
    fracOrientationWeight ℱ hℱ v p + fracOrientationWeight ℱ hℱ (cubeFlip v p) p = 1 := by
  rw [fracOrientationWeight_def, fracOrientationWeight_def, ← mul_add, ← Finset.expect_add_distrib]
  have hpt : ∀ ε : P → ℤˣ,
      (if ε p = 1 ∧ projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) v p ≠ v p then (1 : ℝ)
        else 0) +
      (if ε p = 1 ∧ projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) (cubeFlip v p) p ≠
          cubeFlip v p p then (1 : ℝ) else 0) =
      if ε p = 1 then 1 else 0 := fun ε ↦ by
    by_cases hε : ε p = 1
    · have hcongr : projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) (cubeFlip v p) =
          projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) v := by
        refine projTrace_congr ℱ hℱ _ fun q hq ↦ ?_
        have hq_neg : ε q = -1 := (Finset.mem_filter.mp hq).2
        have hqp : q ≠ p := fun heq ↦ by rw [heq, hε] at hq_neg; exact absurd hq_neg (by decide)
        exact cubeFlip_ne v hqp
      rw [hcongr]
      set a := projTrace ℱ hℱ (Finset.univ.filter fun q ↦ ε q = -1) v p
      rw [cubeFlip_self]
      rcases Int.units_eq_one_or a with ha | ha <;>
        rcases Int.units_eq_one_or (v p) with hv | hv <;> simp [hε, ha, hv]
    · simp [hε]
  simp_rw [hpt]
  exact two_mul_expect_sign_eq_one p 1

/-- Fractional orientation weights are at most `1`. -/
theorem fracOrientationWeight_le_one {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (p : P) :
    fracOrientationWeight ℱ hℱ v p ≤ 1 := by
  linarith [fracOrientationWeight_add_cubeFlip ℱ hℱ v p,
    fracOrientationWeight_nonneg ℱ hℱ (cubeFlip v p) p]

/-- Class-dependent fractional weight bound on any coordinate subset `D ⊆ P`:
`∑ p ∈ D, w_{v,p} ≤ cubeDist ℱ hℱ v + cubeRadWidth ℱ hℱ D`. -/
theorem sum_fracOrientationWeight_le {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (v : P → ℤˣ) (D : Finset P) :
    ∑ p ∈ D, fracOrientationWeight ℱ hℱ v p ≤ (cubeDist ℱ hℱ v : ℝ) + cubeRadWidth ℱ hℱ D := by
  let Tε : (P → ℤˣ) → Finset P := fun ε ↦ Finset.univ.filter fun q ↦ ε q = -1
  have hsum_eq : ∑ p ∈ D, fracOrientationWeight ℱ hℱ v p =
      2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
        if ε p = 1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0 := by
    simp_rw [fracOrientationWeight_def]
    rw [← Finset.mul_sum, Finset.expect_sum_comm]
  have hpt_id : ∀ (ε f : P → ℤˣ) (p : P),
      (if ε p = 1 ∧ f p ≠ v p then (1 : ℝ) else 0) =
        (if ε p = -1 ∧ f p ≠ v p then (1 : ℝ) else 0) +
          ((ε p : ℤ) : ℝ) * (if f p ≠ v p then (1 : ℝ) else 0) := fun ε f p ↦ by
    rcases Int.units_eq_one_or (ε p) with h | h <;> by_cases hfv : f p = v p <;> simp [h, hfv]
  have hsplit_expect : ∑ p ∈ D, fracOrientationWeight ℱ hℱ v p =
      (2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
        if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) +
      (2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
        ((ε p : ℤ) : ℝ) * (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)) := by
    rw [hsum_eq]
    have hpt_sum : ∀ ε : P → ℤˣ,
        (∑ p ∈ D, if ε p = 1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) =
        (∑ p ∈ D, if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) +
          ∑ p ∈ D, ((ε p : ℤ) : ℝ) *
            (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) := fun ε ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ hpt_id ε (projTrace ℱ hℱ (Tε ε) v) p
    simp_rw [hpt_sum, Finset.expect_add_distrib, mul_add]
  obtain ⟨fStar, hfStar_mem, hfStar_dist⟩ := exists_mem_cubeDist_eq ℱ hℱ v
  have hterm1 : (2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
      if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) ≤
      (cubeDist ℱ hℱ v : ℝ) := by
    have hpt1 : ∀ ε : P → ℤˣ,
        (∑ p ∈ D, if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) ≤
        ((Tε ε |>.filter fun p ↦ v p ≠ fStar p).card : ℝ) := fun ε ↦ by
      have hsub_univ : (∑ p ∈ D,
          if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) ≤
          ∑ p ∈ Finset.univ,
            if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
      have hcard_eq : (∑ p ∈ Finset.univ,
          if ε p = -1 ∧ projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) =
          ((Tε ε |>.filter fun p ↦ v p ≠ projTrace ℱ hℱ (Tε ε) v p).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 2; ext p
        simp [Tε, ne_comm]
      have hmin := card_filter_projTrace_le ℱ hℱ (Tε ε) v hfStar_mem
      exact hsub_univ.trans (hcard_eq.le.trans (Nat.cast_le.mpr hmin))
    have hexp_fStar : (2 * 𝔼 ε : P → ℤˣ, ((Tε ε |>.filter fun p ↦ v p ≠ fStar p).card : ℝ)) =
        (cubeDist ℱ hℱ v : ℝ) := by
      have hpt_fStar : ∀ ε : P → ℤˣ,
          ((Tε ε |>.filter fun p ↦ v p ≠ fStar p).card : ℝ) =
          ∑ p ∈ Finset.univ, if ε p = -1 ∧ v p ≠ fStar p then (1 : ℝ) else 0 := fun ε ↦ by
        rw [Finset.sum_boole]
        congr 2; ext p; simp [Tε]
      simp_rw [hpt_fStar]
      rw [Finset.expect_sum_comm, Finset.mul_sum]
      have hsum_p : ∀ p : P,
          2 * (𝔼 ε : P → ℤˣ, if ε p = -1 ∧ v p ≠ fStar p then (1 : ℝ) else 0) =
          if v p ≠ fStar p then (1 : ℝ) else 0 := fun p ↦ by
        by_cases hvf : v p ≠ fStar p
        · simp [hvf, two_mul_expect_sign_eq_one p (-1)]
        · simp [hvf]
      simp_rw [hsum_p, Finset.sum_boole]
      rw [← hfStar_dist, hammingDist]
    exact (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ε _ ↦ hpt1 ε)
      zero_le_two).trans_eq hexp_fStar
  have hterm2 : (2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
      ((ε p : ℤ) : ℝ) * (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)) ≤
      cubeRadWidth ℱ hℱ D := by
    have hpt2 : ∀ ε : P → ℤˣ,
        2 * (∑ p ∈ D, ((ε p : ℤ) : ℝ) *
          (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)) ≤
        (∑ p ∈ D, ((ε p : ℤ) : ℝ)) + ℱ.sup' hℱ fun g ↦
          ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ) := fun ε ↦ by
      have hsup : (∑ p ∈ D, ((ε p : ℤ) : ℝ) *
          (2 * if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)) ≤
          ℱ.sup' hℱ fun g ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * (2 * if g p ≠ v p then (1 : ℝ) else 0) :=
        Finset.le_sup'
          (fun g ↦ ∑ p ∈ D, ((ε p : ℤ) : ℝ) * (2 * if g p ≠ v p then (1 : ℝ) else 0))
          (projTrace_mem ℱ hℱ (Tε ε) v)
      have hmul2 : 2 * (∑ p ∈ D, ((ε p : ℤ) : ℝ) *
          (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)) =
          ∑ p ∈ D, ((ε p : ℤ) : ℝ) *
            (2 * if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hrewrite : ∀ g : P → ℤˣ,
          (∑ p ∈ D, ((ε p : ℤ) : ℝ) * (2 * if g p ≠ v p then (1 : ℝ) else 0)) =
          (∑ p ∈ D, ((ε p : ℤ) : ℝ)) +
            ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ) := fun g ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hne : (2 : ℝ) * (if g p ≠ v p then (1 : ℝ) else 0) =
            1 - ((g p : ℤ) : ℝ) * ((v p : ℤ) : ℝ) := by
          have h := ite_ne_unitsInt_eq (a := g p) (b := v p)
          linarith
        rw [hne]
        simp only [Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul]
        ring
      have hconst_add : (ℱ.sup' hℱ fun g ↦ (∑ p ∈ D, ((ε p : ℤ) : ℝ)) +
          ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ)) =
          (∑ p ∈ D, ((ε p : ℤ) : ℝ)) + ℱ.sup' hℱ fun g ↦
            ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ) := by
        refine le_antisymm
          (Finset.sup'_le hℱ _ fun g hg ↦ add_le_add_right (Finset.le_sup'
            (fun f ↦ ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((f p : ℤ) : ℝ)) hg) _)
          (by
            have hle_sub : (ℱ.sup' hℱ fun g ↦
                ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ)) ≤
                (ℱ.sup' hℱ fun g ↦ (∑ p ∈ D, ((ε p : ℤ) : ℝ)) +
                  ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ)) -
                  ∑ p ∈ D, ((ε p : ℤ) : ℝ) :=
              Finset.sup'_le hℱ _ fun g hg ↦ le_sub_iff_add_le'.mpr (Finset.le_sup'
                (fun f ↦ (∑ p ∈ D, ((ε p : ℤ) : ℝ)) +
                  ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((f p : ℤ) : ℝ)) hg)
            linarith)
      rw [hmul2]
      refine hsup.trans_eq ?_
      simp_rw [hrewrite, hconst_add]
    have hmean0 : (𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ)) = 0 := by
      simpa only [mul_one] using expect_sum_sign_mul_eq_zero D (fun _ ↦ (1 : ℝ))
    let signPerm : (P → ℤˣ) ≃ (P → ℤˣ) :=
      { toFun := fun ε p ↦ -(ε p * v p)
        invFun := fun δ p ↦ -(δ p * v p)
        left_inv := fun ε ↦ by
          ext p
          rcases Int.units_eq_one_or (v p) with h | h <;> simp [h]
        right_inv := fun δ ↦ by
          ext p
          rcases Int.units_eq_one_or (v p) with h | h <;> simp [h] }
    have hexp_perm : (𝔼 ε : P → ℤˣ, ℱ.sup' hℱ fun g ↦
        ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ)) =
        cubeRadWidth ℱ hℱ D := by
      rw [cubeRadWidth_def]
      exact Fintype.expect_equiv signPerm _ _ fun _ ↦ rfl
    calc
      2 * 𝔼 ε : P → ℤˣ, ∑ p ∈ D,
          ((ε p : ℤ) : ℝ) * (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0)
          = 𝔼 ε : P → ℤˣ, 2 * ∑ p ∈ D, ((ε p : ℤ) : ℝ) *
              (if projTrace ℱ hℱ (Tε ε) v p ≠ v p then (1 : ℝ) else 0) := by
            rw [Finset.mul_expect]
      _ ≤ 𝔼 ε : P → ℤˣ, ((∑ p ∈ D, ((ε p : ℤ) : ℝ)) + ℱ.sup' hℱ fun g ↦
            ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ)) :=
            Finset.expect_le_expect fun ε _ ↦ hpt2 ε
      _ = (𝔼 ε : P → ℤˣ, ∑ p ∈ D, ((ε p : ℤ) : ℝ)) +
            𝔼 ε : P → ℤˣ, ℱ.sup' hℱ fun g ↦
              ∑ p ∈ D, (((-(ε p * v p) : ℤˣ) : ℤ) : ℝ) * ((g p : ℤ) : ℝ) := by
            rw [Finset.expect_add_distrib]
      _ = cubeRadWidth ℱ hℱ D := by rw [hmean0, zero_add, hexp_perm]
  linarith

/-- Coordinate directions `D_U(v) = {p ∈ P | cubeFlip v p ∈ U}` from `v` to a neighbor in `U`. -/
def inducedCubeDirs {P : Type*} [Fintype P] [DecidableEq P] (U : Finset (P → ℤˣ))
    (v : P → ℤˣ) : Finset P :=
  Finset.univ.filter fun p ↦ cubeFlip v p ∈ U

/-- Definitional expansion of `inducedCubeDirs`. -/
lemma inducedCubeDirs_def {P : Type*} [Fintype P] [DecidableEq P] (U : Finset (P → ℤˣ))
    (v : P → ℤˣ) :
    inducedCubeDirs U v = Finset.univ.filter fun p ↦ cubeFlip v p ∈ U := by rfl

/-- Membership characterization for `inducedCubeDirs`. -/
@[simp, grind =]
theorem mem_inducedCubeDirs_iff {P : Type*} [Fintype P] [DecidableEq P]
    {U : Finset (P → ℤˣ)} {v : P → ℤˣ} {p : P} :
    p ∈ inducedCubeDirs U v ↔ cubeFlip v p ∈ U := by
  rw [inducedCubeDirs_def, Finset.mem_filter]
  simp

/-- `(inducedCubeDirs U v).card` equals the degree of `⟨v, hv⟩` in the induced Hamming subgraph
on `U`. -/
theorem card_inducedCubeDirs_eq_degree {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset (P → ℤˣ)) {v : P → ℤˣ} (hv : v ∈ U) :
    (inducedCubeDirs U v).card =
      ((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).degree ⟨v, hv⟩ := by
  let G := (SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun p hp ↦ ⟨cubeFlip v p, Finset.mem_coe.mpr
    (mem_inducedCubeDirs_iff.mp hp)⟩) ?_ ?_ ?_
  · intro p _
    rw [SimpleGraph.mem_neighborFinset]
    exact hammingGraph_adj_cubeFlip v p
  · intro p₁ _ p₂ _ heq
    exact cubeFlip_right_injective v (congrArg Subtype.val heq)
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨p, hp⟩ := hammingGraph_adj_iff_exists_cubeFlip.mp hu
    refine ⟨p, mem_inducedCubeDirs_iff.mpr (hp ▸ Finset.mem_coe.mp u.2), ?_⟩
    exact Subtype.ext hp.symm

/-- Handshaking identity for induced cube directions:
`∑ v ∈ U, (inducedCubeDirs U v).card = 2 * #((SimpleGraph.hammingGraph P ℤˣ).induce U).edgeFinset`.
-/
theorem sum_inducedCubeDirs_eq_two_mul_edges {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset (P → ℤˣ)) :
    ∑ v ∈ U, (inducedCubeDirs U v).card =
      2 * ((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card := by
  let G := (SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))
  have hsum : ∑ v ∈ U, (inducedCubeDirs U v).card = ∑ v : ↥(U : Set (P → ℤˣ)), G.degree v := by
    rw [← Finset.sum_coe_sort U]
    exact Finset.sum_congr rfl fun v _ ↦ card_inducedCubeDirs_eq_degree U (Finset.mem_coe.mp v.2)
  rw [hsum]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- Re-indexing an induced-direction sum by the involution `(v, p) ↦ (cubeFlip v p, p)`. -/
theorem sum_inducedCubeDirs_cubeFlip {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset (P → ℤˣ)) (φ : (P → ℤˣ) → P → ℝ) :
    ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ (cubeFlip v p) p =
      ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p := by
  have hL : (∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ (cubeFlip v p) p) =
      ∑ x ∈ U.sigma (inducedCubeDirs U), φ (cubeFlip x.1 x.2) x.2 :=
    (Finset.sum_sigma U (inducedCubeDirs U) fun x ↦ φ (cubeFlip x.1 x.2) x.2).symm
  have hR : (∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p) =
      ∑ x ∈ U.sigma (inducedCubeDirs U), φ x.1 x.2 :=
    (Finset.sum_sigma U (inducedCubeDirs U) fun x ↦ φ x.1 x.2).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ ↦ ⟨cubeFlip x.1 x.2, x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨v, p⟩ hx
    rw [Finset.mem_sigma, mem_inducedCubeDirs_iff] at hx ⊢
    exact ⟨hx.2, by simpa [cubeFlip_cubeFlip] using hx.1⟩
  · rintro ⟨v₁, p₁⟩ hx₁ ⟨v₂, p₂⟩ hx₂ heq
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨hv, hpeq⟩
    obtain rfl : p₁ = p₂ := eq_of_heq hpeq
    have hflip : v₁ = v₂ := by
      simpa [cubeFlip_cubeFlip] using congrArg (fun w ↦ cubeFlip w p₁) hv
    subst hflip
    rfl
  · rintro ⟨w, p⟩ hw
    rw [Finset.mem_sigma, mem_inducedCubeDirs_iff] at hw
    refine ⟨⟨cubeFlip w p, p⟩, Finset.mem_sigma.mpr ⟨hw.2, ?_⟩, ?_⟩
    · rw [mem_inducedCubeDirs_iff, cubeFlip_cubeFlip]
      exact hw.1
    · simp [cubeFlip_cubeFlip]

/-- Double-counting edge-incidence identity on `U`:
`2 * ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p` equals
`∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, (φ v p + φ (cubeFlip v p) p)`. -/
theorem two_mul_sum_inducedCubeDirs {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset (P → ℤˣ)) (φ : (P → ℤˣ) → P → ℝ) :
    2 * ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p =
      ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, (φ v p + φ (cubeFlip v p) p) := by
  have hflip := sum_inducedCubeDirs_cubeFlip U φ
  simp_rw [Finset.sum_add_distrib]
  linarith

/-- Exact edge count of the subgraph induced by `U` in terms of `fracOrientationWeight`. -/
theorem card_inducedCubeEdges_eq_sum_fracOrientationWeight {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (U : Finset (P → ℤˣ)) :
    (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ) =
      ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, fracOrientationWeight ℱ hℱ v p := by
  have hdouble := two_mul_sum_inducedCubeDirs U (fracOrientationWeight ℱ hℱ)
  have hadd : ∀ v : P → ℤˣ, ∀ p : P,
      fracOrientationWeight ℱ hℱ v p + fracOrientationWeight ℱ hℱ (cubeFlip v p) p = 1 :=
    fracOrientationWeight_add_cubeFlip ℱ hℱ
  simp_rw [hadd, Finset.sum_const, nsmul_eq_mul, mul_one] at hdouble
  have hedges : (∑ v ∈ U, ((inducedCubeDirs U v).card : ℝ)) =
      2 * (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ) := by
    exact_mod_cast sum_inducedCubeDirs_eq_two_mul_edges U
  linarith

/-- **Class-dependent edge isoperimetric inequality on the Boolean cube**:
for every `U : Finset (P → ℤˣ)`, the number of induced cube edges in `U` is at most
`∑ v ∈ U, (cubeDist ℱ hℱ v + cubeRadWidth ℱ hℱ (inducedCubeDirs U v))`. -/
theorem card_inducedCubeEdges_le {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) (hℱ : ℱ.Nonempty) (U : Finset (P → ℤˣ)) :
    (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ) ≤
      ∑ v ∈ U, ((cubeDist ℱ hℱ v : ℝ) + cubeRadWidth ℱ hℱ (inducedCubeDirs U v)) := by
  rw [card_inducedCubeEdges_eq_sum_fracOrientationWeight ℱ hℱ U]
  exact Finset.sum_le_sum fun v _ ↦ sum_fracOrientationWeight_le ℱ hℱ v (inducedCubeDirs U v)

end EdgeIsoperimetry

end

end Papers.arxiv_2608_06363
