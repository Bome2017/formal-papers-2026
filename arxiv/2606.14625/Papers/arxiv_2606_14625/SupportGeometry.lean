module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.CertTypes
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Wetzel's 30-60-90 Triangle, Oriented Support Lines, and Canonical Placements

This module defines the $30^\circ\!-\!60^\circ\!-\!90^\circ$ triangle $T$ whose hypotenuse
supports a square of side $1/3$, establishes its exact three-halfplane characterization and
inscribed-square property, defines oriented support lines $L_\theta$ and directional distances
$d(X, \theta)$, constructs all twelve canonical orientations ($T_L, T_{L'}, T_R, T_{R'}, T_S, T_T,
T_U, T_{U'}, T_V, T_{V'}, T_W, T_{W'}$) as explicit Euclidean isometries, and proves the
canonical escape tests, forced placement inequalities, polygonal chain length bound, and homothety
scale invariance.

## Main declarations

- `Papers.arxiv_2606_14625.wetzelTriangle`, `Papers.arxiv_2606_14625.sideA`,
  `Papers.arxiv_2606_14625.sideB`, `Papers.arxiv_2606_14625.sideC`,
  `Papers.arxiv_2606_14625.wetzelArea`: canonical $30^\circ\!-\!60^\circ\!-\!90^\circ$ triangle
  and its dimensions.
- `Papers.arxiv_2606_14625.mem_wetzelTriangle_iff`: exact 3-halfplane characterization of $T$.
- `Papers.arxiv_2606_14625.inscribedSquare_subset_wetzelTriangle`: containment of the side-$1/3$
  square resting on the hypotenuse.
- `Papers.arxiv_2606_14625.unitDir`, `Papers.arxiv_2606_14625.supportNormal`,
  `Papers.arxiv_2606_14625.dirDist`, `Papers.arxiv_2606_14625.supportLine`,
  `Papers.arxiv_2606_14625.TouchesSupport`: oriented support-line framework.
- `Papers.arxiv_2606_14625.CanonicalOrientation`,
  `Papers.arxiv_2606_14625.canonicalPlacement`,
  `Papers.arxiv_2606_14625.canonical_escape_test`,
  `Papers.arxiv_2606_14625.forced_canonical_placements`: all 12 canonical orientations and
  noncoverage escape inequalities.
- `Papers.arxiv_2606_14625.ordered_chain_length_le`: polygonal chain length bound for
  monotone parameter samples along Lipschitz curves.
- `Papers.arxiv_2606_14625.scale_invariance`: homothety scaling of support contacts, escape
  predicates, and chain lengths.

## Source correspondence

- Section 2.1 (`subsec:support-distance`): oriented support lines and directional distance.
- Section 3 (`sec:triangle`, `lem:canonical-tests`, `lem:forced-placements`): Wetzel's triangle,
  twelve canonical orientations, and escape predicate.
- Section 4 (`lem:ordered-chain`): ordered polygonal chain length bound.
- Section 5 (`prop:scale`): homothety scale invariance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14625

open Real Set Metric

/-- Canonical Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Dimensions and geometry of Wetzel's 30-60-90 triangle `T` -/

/-- Short leg `a = (3 + 4 * sqrt 3) / 18` opposite `30°`. -/
noncomputable def sideA : ℝ := (3 + 4 * Real.sqrt 3) / 18

/-- Long leg `b = (4 + sqrt 3) / 6` opposite `60°`. -/
noncomputable def sideB : ℝ := (4 + Real.sqrt 3) / 6

/-- Hypotenuse `c = 2 * a = (3 + 4 * sqrt 3) / 9`. -/
noncomputable def sideC : ℝ := (3 + 4 * Real.sqrt 3) / 9

/-- Area `(24 + 19 * sqrt 3) / 216` of Wetzel's triangle `T`. -/
noncomputable def wetzelArea : ℝ := (24 + 19 * Real.sqrt 3) / 216

/-- Homothetic scaling factor `s = 1 / 1.0048 = 10000 / 10048`. -/
noncomputable def scaledCoverFactor : ℝ := 10000 / 10048

/-- Unfolding formula for `scaledCoverFactor`. -/
theorem scaledCoverFactor_def : scaledCoverFactor = 10000 / 10048 := rfl

/-- Strict positivity of `scaledCoverFactor`. -/
theorem scaledCoverFactor_pos : 0 < scaledCoverFactor := by
  unfold scaledCoverFactor
  positivity

private lemma sqrt3_sq_val : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt3_pos_val : 0 < Real.sqrt 3 := by
  positivity

private lemma sqrt2_pos_val : 0 < Real.sqrt 2 := by
  positivity

/-- Short leg `sideA` is strictly positive. -/
theorem sideA_pos : 0 < sideA := by
  unfold sideA
  positivity

/-- Long leg `sideB` is strictly positive. -/
theorem sideB_pos : 0 < sideB := by
  unfold sideB
  positivity

/-- Hypotenuse `sideC` is strictly positive. -/
theorem sideC_pos : 0 < sideC := by
  unfold sideC
  positivity

/-- Long leg relation `b = sqrt 3 * a`. -/
theorem sideB_eq_sqrt3_mul_sideA : sideB = Real.sqrt 3 * sideA := by
  unfold sideA sideB
  calc
    (4 + Real.sqrt 3) / 6
      = (3 * 4 + 3 * Real.sqrt 3) / 18 := by ring
    _ = (Real.sqrt 3 ^ 2 * 4 + 3 * Real.sqrt 3) / 18 := by rw [sqrt3_sq_val]
    _ = Real.sqrt 3 * ((3 + 4 * Real.sqrt 3) / 18) := by ring

/-- Hypotenuse relation `c = 2 * a`. -/
theorem sideC_eq_two_mul_sideA : sideC = 2 * sideA := by
  unfold sideA sideC
  ring

/-- The hypotenuse `sideC` strictly exceeds `1.0048`, so every segment of length at most `1.0048`
fits in `T`. -/
theorem sideC_gt_scaledMargin : (10048 : ℝ) / 10000 < sideC := by
  unfold sideC
  have hlt : (60432 : ℝ) < 40000 * Real.sqrt 3 := by
    have hsq : (60432 : ℝ) ^ 2 < (40000 * Real.sqrt 3) ^ 2 := by
      calc
        (60432 : ℝ) ^ 2 = 3652026624 := by norm_num
        _ < 1600000000 * 3 := by norm_num
        _ = 1600000000 * Real.sqrt 3 ^ 2 := by rw [sqrt3_sq_val]
        _ = (40000 * Real.sqrt 3) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  linarith

/-- The hypotenuse `sideC` strictly exceeds `1`, so every unit line segment fits in `T`. -/
theorem sideC_gt_one : 1 < sideC :=
  lt_trans (by norm_num) sideC_gt_scaledMargin

/-- Area identity `wetzelArea = (1 / 2) * sideA * sideB`. -/
theorem wetzelArea_eq : wetzelArea = (1 / 2 : ℝ) * sideA * sideB := by
  unfold wetzelArea sideA sideB
  calc
    (24 + 19 * Real.sqrt 3) / 216
      = (12 + 19 * Real.sqrt 3 + 4 * 3) / 216 := by ring
    _ = (12 + 19 * Real.sqrt 3 + 4 * Real.sqrt 3 ^ 2) / 216 := by rw [sqrt3_sq_val]
    _ = (1 / 2 : ℝ) * ((3 + 4 * Real.sqrt 3) / 18) * ((4 + Real.sqrt 3) / 6) := by ring

/-- The scaled triangle `(1 / 1.0048) • T` has area strictly smaller than `π / 12`. -/
theorem scaledWetzelArea_lt_sectorArea :
    scaledCoverFactor ^ 2 * wetzelArea < Real.pi / 12 := by
  have hsq3 : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
    have h1 : Real.sqrt 3 ^ 2 < ((173206 : ℝ) / 100000) ^ 2 := by
      rw [sqrt3_sq_val]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hpi : (314 : ℝ) / 100 < Real.pi := by
    simpa [show (314 : ℝ) / 100 = 3.14 by norm_num] using Real.pi_gt_d2
  have harea : scaledCoverFactor ^ 2 * wetzelArea < (314 : ℝ) / 1200 := by
    unfold scaledCoverFactor wetzelArea
    linarith
  linarith

/-- First vertex `(0, 0)` (the `30°` corner) of `wetzelTriangle`. -/
noncomputable def wetzelV0 : Plane := !₂[0, 0]

/-- Second vertex `(c, 0)` (the `60°` corner) of `wetzelTriangle`. -/
noncomputable def wetzelV1 : Plane := !₂[sideC, 0]

/-- Third vertex `(b * cos 30°, b * sin 30°)` (the `90°` corner) of `wetzelTriangle`. -/
noncomputable def wetzelV2 : Plane := !₂[Real.sqrt 3 / 2 * sideB, 1 / 2 * sideB]

/-- Canonical $30^\circ\!-\!60^\circ\!-\!90^\circ$ triangle $T$ in `ℝ²`. -/
noncomputable def wetzelTriangle : Set Plane :=
  convexHull ℝ ({wetzelV0, wetzelV1, wetzelV2} : Set Plane)

/-- `wetzelTriangle` is convex. -/
theorem convex_wetzelTriangle : Convex ℝ wetzelTriangle :=
  convex_convexHull ℝ _

/-- `wetzelTriangle` is compact. -/
theorem isCompact_wetzelTriangle : IsCompact wetzelTriangle := by
  simpa [wetzelTriangle] using
    ({wetzelV0, wetzelV1, wetzelV2} : Finset Plane).finite_toSet.isCompact_convexHull ℝ

/-- `wetzelTriangle` is nonempty. -/
theorem nonempty_wetzelTriangle : wetzelTriangle.Nonempty :=
  ⟨wetzelV0, subset_convexHull ℝ _ (by simp)⟩

@[simp]
private lemma plane_apply_zero (x y : ℝ) : (!₂[x, y] : Plane) 0 = x := rfl

@[simp]
private lemma plane_apply_one (x y : ℝ) : (!₂[x, y] : Plane) 1 = y := rfl

@[simp]
private lemma plane_ofLp_zero (x y : ℝ) : (!₂[x, y] : Plane).ofLp 0 = x := rfl

@[simp]
private lemma plane_ofLp_one (x y : ℝ) : (!₂[x, y] : Plane).ofLp 1 = y := rfl

private lemma plane_eq_iff (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma plane_inner_eq (p q : Plane) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Exact three-halfplane characterization of `wetzelTriangle`:
`X ∈ T ↔ 0 ≤ X 1 ∧ sqrt 3 * X 1 ≤ X 0 ∧ (sqrt 3 / 2) * X 0 + (1 / 2) * X 1 ≤ sideB`. -/
theorem mem_wetzelTriangle_iff (X : Plane) :
    X ∈ wetzelTriangle ↔
      0 ≤ X 1 ∧ Real.sqrt 3 * X 1 ≤ X 0 ∧
        (Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1 ≤ sideB := by
  have ha_pos := sideA_pos
  have hb_pos := sideB_pos
  have hc_pos := sideC_pos
  have hb_eq := sideB_eq_sqrt3_mul_sideA
  have hc_eq := sideC_eq_two_mul_sideA
  constructor
  · intro hX
    let S : Set Plane := {P | 0 ≤ P 1 ∧ Real.sqrt 3 * P 1 ≤ P 0 ∧
      (Real.sqrt 3 / 2) * P 0 + (1 / 2) * P 1 ≤ sideB}
    have hS_conv : Convex ℝ S := by
      intro P hP Q hQ u v hu hv huv
      simp only [S, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hP hQ ⊢
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      calc
        (Real.sqrt 3 / 2) * (u * P 0 + v * Q 0) + (1 / 2) * (u * P 1 + v * Q 1)
          = u * ((Real.sqrt 3 / 2) * P 0 + (1 / 2) * P 1) +
              v * ((Real.sqrt 3 / 2) * Q 0 + (1 / 2) * Q 1) := by ring
        _ ≤ u * sideB + v * sideB := by
              exact add_le_add (mul_le_mul_of_nonneg_left hP.2.2 hu)
                (mul_le_mul_of_nonneg_left hQ.2.2 hv)
        _ = sideB := by rw [← add_mul, huv, one_mul]
    have hsub : ({wetzelV0, wetzelV1, wetzelV2} : Set Plane) ⊆ S := by
      intro P hP
      simp only [mem_insert_iff, mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl
      · simp [S, wetzelV0, hb_pos.le]
      · simp only [S, wetzelV1, mem_ofPred_eq]
        change 0 ≤ (0 : ℝ) ∧ Real.sqrt 3 * 0 ≤ sideC ∧
          (Real.sqrt 3 / 2) * sideC + (1 / 2) * 0 ≤ sideB
        refine ⟨le_rfl, by rw [mul_zero]; exact hc_pos.le, le_of_eq ?_⟩
        rw [hc_eq, hb_eq]
        ring
      · simp only [S, wetzelV2, mem_ofPred_eq]
        change 0 ≤ 1 / 2 * sideB ∧ Real.sqrt 3 * (1 / 2 * sideB) ≤ Real.sqrt 3 / 2 * sideB ∧
          (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2 * sideB) + (1 / 2) * (1 / 2 * sideB) ≤ sideB
        refine ⟨by positivity, le_of_eq (by ring), le_of_eq ?_⟩
        calc
          (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2 * sideB) + (1 / 2) * (1 / 2 * sideB)
            = (Real.sqrt 3 ^ 2 / 4 + 1 / 4) * sideB := by ring
          _ = (3 / 4 + 1 / 4) * sideB := by rw [sqrt3_sq_val]
          _ = sideB := by ring
    exact convexHull_min hsub hS_conv hX
  · rintro ⟨hy0, h30, hshort⟩
    let w1 : ℝ := (X 0 - Real.sqrt 3 * X 1) / sideC
    let w2 : ℝ := X 1 / (1 / 2 * sideB)
    let w0 : ℝ := 1 - w1 - w2
    have hw1 : 0 ≤ w1 := div_nonneg (by linarith) hc_pos.le
    have hw2 : 0 ≤ w2 := div_nonneg hy0 (by positivity)
    have hw_sum_eq : w1 + w2 = ((Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1) / sideB := by
      dsimp [w1, w2]
      rw [hc_eq, hb_eq]
      have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos_val.ne'
      have ha_ne : sideA ≠ 0 := ha_pos.ne'
      field_simp
      nlinarith [sqrt3_sq_val]
    have hw0 : 0 ≤ w0 := by
      have hle1 : w1 + w2 ≤ 1 := by
        rw [hw_sum_eq]
        exact (div_le_one hb_pos).mpr hshort
      linarith
    have hcomb : w0 • wetzelV0 + w1 • wetzelV1 + w2 • wetzelV2 = X := by
      rw [plane_eq_iff]
      simp only [wetzelV0, wetzelV1, wetzelV2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc_ne : sideC ≠ 0 := hc_pos.ne'
      have hb_ne : sideB ≠ 0 := hb_pos.ne'
      constructor
      · dsimp [w1, w2]
        field_simp
        nlinarith [sqrt3_sq_val]
      · dsimp [w2]
        field_simp
        ring
    have hmem_hull : w0 • wetzelV0 + w1 • wetzelV1 + w2 • wetzelV2 ∈
        convexHull ℝ ({wetzelV0, wetzelV1, wetzelV2} : Set Plane) := by
      have hconv := convex_wetzelTriangle
      have hv0 : wetzelV0 ∈ wetzelTriangle := subset_convexHull ℝ _ (by simp)
      have hv1 : wetzelV1 ∈ wetzelTriangle := subset_convexHull ℝ _ (by simp)
      have hv2 : wetzelV2 ∈ wetzelTriangle := subset_convexHull ℝ _ (by simp)
      have hw01 : 0 ≤ w0 + w1 := by linarith
      by_cases h01 : w0 + w1 = 0
      · have hw0_zero : w0 = 0 := by linarith
        have hw1_zero : w1 = 0 := by linarith
        have hw2_one : w2 = 1 := by linarith
        simpa [wetzelTriangle, hw0_zero, hw1_zero, hw2_one] using hv2
      · have h01_pos : 0 < w0 + w1 := lt_of_le_of_ne hw01 (Ne.symm h01)
        have hv01 : (w0 / (w0 + w1)) • wetzelV0 + (w1 / (w0 + w1)) • wetzelV1 ∈
            wetzelTriangle := by
          refine hconv hv0 hv1 (div_nonneg hw0 hw01) (div_nonneg hw1 hw01) ?_
          field_simp
        have hstep : (w0 + w1) • ((w0 / (w0 + w1)) • wetzelV0 + (w1 / (w0 + w1)) • wetzelV1) +
            w2 • wetzelV2 ∈ wetzelTriangle :=
          hconv hv01 hv2 hw01 hw2 (by linarith)
        have hre : (w0 + w1) • ((w0 / (w0 + w1)) • wetzelV0 + (w1 / (w0 + w1)) • wetzelV1) +
            w2 • wetzelV2 = w0 • wetzelV0 + w1 • wetzelV1 + w2 • wetzelV2 := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01, mul_div_cancel₀ _ h01]
        rw [← hre]
        exact hstep
    rw [← hcomb]
    exact hmem_hull

/-- The square of side `1/3` resting on the hypotenuse `[0, sideC]` is contained in
`wetzelTriangle`. -/
theorem inscribedSquare_subset_wetzelTriangle :
    {X : Plane | Real.sqrt 3 / 3 ≤ X 0 ∧ X 0 ≤ (Real.sqrt 3 + 1) / 3 ∧
      0 ≤ X 1 ∧ X 1 ≤ 1 / 3} ⊆ wetzelTriangle := by
  intro X ⟨hx0, hx1, hy0, hy1⟩
  rw [mem_wetzelTriangle_iff]
  refine ⟨hy0, ?_, ?_⟩
  · calc
      Real.sqrt 3 * X 1 ≤ Real.sqrt 3 * (1 / 3) := by
        exact mul_le_mul_of_nonneg_left hy1 sqrt3_pos_val.le
      _ = Real.sqrt 3 / 3 := by ring
      _ ≤ X 0 := hx0
  · unfold sideB
    calc
      (Real.sqrt 3 / 2) * X 0 + (1 / 2) * X 1
        ≤ (Real.sqrt 3 / 2) * ((Real.sqrt 3 + 1) / 3) + (1 / 2) * (1 / 3) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx1 (by positivity))
            (mul_le_mul_of_nonneg_left hy1 (by positivity))
      _ = (Real.sqrt 3 ^ 2 + Real.sqrt 3 + 1) / 6 := by ring
      _ = (3 + Real.sqrt 3 + 1) / 6 := by rw [sqrt3_sq_val]
      _ = (4 + Real.sqrt 3) / 6 := by ring

/-- Planar covering relation: `K` is covered by `C` iff some Euclidean isometry maps `K` into
`C`. -/
def IsCoveredBy (C K : Set Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, K ⊆ f '' C

/-- General Euclidean rigid motion `(u, v) ↦ A + R_{c,s} (u, ε v)` where `c² + s² = 1` and
`ε² = 1`. -/
def rigidMotion (A : Plane) (c s eps : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (heps : eps ^ 2 = 1) :
    Plane ≃ᵢ Plane where
  toFun p := !₂[A 0 + c * p 0 - eps * s * p 1, A 1 + s * p 0 + eps * c * p 1]
  invFun q := !₂[c * (q 0 - A 0) + s * (q 1 - A 1),
    eps * (-s * (q 0 - A 0) + c * (q 1 - A 1))]
  left_inv p := by
    rw [plane_eq_iff]
    constructor
    · exact
        calc
          c * ((A 0 + c * p 0 - eps * s * p 1) - A 0) +
              s * ((A 1 + s * p 0 + eps * c * p 1) - A 1)
            = (c ^ 2 + s ^ 2) * p 0 := by ring
          _ = 1 * p 0 := by rw [hcs]
          _ = p 0 := one_mul _
    · exact
        calc
          eps * (-s * ((A 0 + c * p 0 - eps * s * p 1) - A 0) +
              c * ((A 1 + s * p 0 + eps * c * p 1) - A 1))
            = eps ^ 2 * (c ^ 2 + s ^ 2) * p 1 := by ring
          _ = 1 * 1 * p 1 := by rw [heps, hcs]
          _ = p 1 := by ring
  right_inv q := by
    rw [plane_eq_iff]
    constructor
    · exact
        calc
          A 0 + c * (c * (q 0 - A 0) + s * (q 1 - A 1)) -
              eps * s * (eps * (-s * (q 0 - A 0) + c * (q 1 - A 1)))
            = A 0 + (c ^ 2 + eps ^ 2 * s ^ 2) * (q 0 - A 0) +
                (1 - eps ^ 2) * c * s * (q 1 - A 1) := by ring
          _ = A 0 + (c ^ 2 + 1 * s ^ 2) * (q 0 - A 0) +
                (1 - 1) * c * s * (q 1 - A 1) := by rw [heps]
          _ = A 0 + (c ^ 2 + s ^ 2) * (q 0 - A 0) := by ring
          _ = A 0 + 1 * (q 0 - A 0) := by rw [hcs]
          _ = q 0 := by ring
    · exact
        calc
          A 1 + s * (c * (q 0 - A 0) + s * (q 1 - A 1)) +
              eps * c * (eps * (-s * (q 0 - A 0) + c * (q 1 - A 1)))
            = A 1 + (s ^ 2 + eps ^ 2 * c ^ 2) * (q 1 - A 1) +
                (1 - eps ^ 2) * c * s * (q 0 - A 0) := by ring
          _ = A 1 + (s ^ 2 + 1 * c ^ 2) * (q 1 - A 1) +
                (1 - 1) * c * s * (q 0 - A 0) := by rw [heps]
          _ = A 1 + (c ^ 2 + s ^ 2) * (q 1 - A 1) := by ring
          _ = A 1 + 1 * (q 1 - A 1) := by rw [hcs]
          _ = q 1 := by ring
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq]
    change |((A 0 + c * p 0 - eps * s * p 1) - (A 0 + c * q 0 - eps * s * q 1))| ^ 2 +
        |((A 1 + s * p 0 + eps * c * p 1) - (A 1 + s * q 0 + eps * c * q 1))| ^ 2 =
        |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2
    rw [sq_abs, sq_abs, sq_abs, sq_abs]
    set dx := p 0 - q 0
    set dy := p 1 - q 1
    have hid :
        ((A 0 + c * p 0 - eps * s * p 1) - (A 0 + c * q 0 - eps * s * q 1)) ^ 2 +
          ((A 1 + s * p 0 + eps * c * p 1) - (A 1 + s * q 0 + eps * c * q 1)) ^ 2 =
          (c ^ 2 + s ^ 2) * dx ^ 2 + eps ^ 2 * (c ^ 2 + s ^ 2) * dy ^ 2 := by
      dsimp [dx, dy]
      ring
    rw [hid, hcs, heps]
    ring

/-- Coordinate evaluation of `rigidMotion`. -/
@[simp]
theorem rigidMotion_apply (A : Plane) (c s eps : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (heps : eps ^ 2 = 1) (p : Plane) :
    rigidMotion A c s eps hcs heps p =
      !₂[A 0 + c * p 0 - eps * s * p 1, A 1 + s * p 0 + eps * c * p 1] := rfl

private lemma sq_sub_sq_eq (x y : ℝ) : (x - y) ^ 2 = (y - x) ^ 2 := by ring

/-- Every line segment of length at most `sideC` is covered by a congruent copy of
`wetzelTriangle`. -/
theorem segment_coveredBy_wetzelTriangle (P Q : Plane) (hPQ : dist P Q ≤ sideC) :
    IsCoveredBy wetzelTriangle (segment ℝ P Q) := by
  by_cases hdist0 : dist P Q = 0
  · have hPeqQ : P = Q := dist_eq_zero.mp hdist0
    refine ⟨rigidMotion P 1 0 1 (by norm_num) (by norm_num), ?_⟩
    intro X hX
    rw [hPeqQ, segment_same, mem_singleton_iff] at hX
    subst hX
    refine ⟨wetzelV0, subset_convexHull ℝ _ (by simp), ?_⟩
    rw [rigidMotion_apply, plane_eq_iff]
    simp [wetzelV0, hPeqQ]
  · set L : ℝ := dist P Q
    have hL_pos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
    set c : ℝ := (Q 0 - P 0) / L
    set s : ℝ := (Q 1 - P 1) / L
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hL_sq : L ^ 2 = (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
        dsimp [L]
        rw [EuclideanSpace.dist_sq_eq]
        simp [Fin.sum_univ_two, Real.dist_eq, sq_sub_sq_eq]
      dsimp [c, s]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp
      linarith
    refine ⟨rigidMotion P c s 1 hcs (by norm_num), ?_⟩
    intro X hX
    rw [segment_eq_image'] at hX
    rcases hX with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨!₂[t * L, 0], ?_, ?_⟩
    · rw [mem_wetzelTriangle_iff]
      refine ⟨le_rfl, ?_, ?_⟩
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
          Matrix.cons_val_zero]
        positivity
      change (Real.sqrt 3 / 2) * (t * L) + (1 / 2) * 0 ≤ sideB
      rw [mul_zero, add_zero]
      have htL : t * L ≤ sideC := by
        calc
          t * L ≤ 1 * sideC := mul_le_mul ht1 hPQ dist_nonneg (by norm_num)
          _ = sideC := one_mul sideC
      calc
        (Real.sqrt 3 / 2) * (t * L) ≤ (Real.sqrt 3 / 2) * sideC := by
          exact mul_le_mul_of_nonneg_left htL (by positivity)
        _ = sideB := by
          rw [sideC_eq_two_mul_sideA, sideB_eq_sqrt3_mul_sideA]
          ring
    · rw [rigidMotion_apply, plane_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      dsimp [c, s]
      constructor <;> field_simp <;> ring

/-- Every line segment of length at most `1` is covered by a congruent copy of `wetzelTriangle`. -/
theorem unitSegment_coveredBy_wetzelTriangle (P Q : Plane) (hPQ : dist P Q ≤ 1) :
    IsCoveredBy wetzelTriangle (segment ℝ P Q) :=
  segment_coveredBy_wetzelTriangle P Q (hPQ.trans sideC_gt_one.le)

/-! ### Oriented support lines and directional distance -/

/-- Unit vector `e_θ = (cos θ, sin θ)` in direction `θ`. -/
noncomputable def unitDir (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

/-- Clockwise `90°` unit normal `n_θ = (sin θ, -cos θ)`. -/
noncomputable def supportNormal (θ : ℝ) : Plane :=
  !₂[Real.sin θ, -Real.cos θ]

/-- Directional distance `d(X, θ) = ⟨X, e_θ⟩ = x cos θ + y sin θ`. -/
noncomputable def dirDist (X : Plane) (θ : ℝ) : ℝ :=
  inner ℝ X (unitDir θ)

/-- Support normal projection `⟨X, n_θ⟩ = x sin θ - y cos θ`. -/
noncomputable def supportProj (X : Plane) (θ : ℝ) : ℝ :=
  inner ℝ X (supportNormal θ)

/-- Support offset `h_K(θ) = sup_{X ∈ K} ⟨X, n_θ⟩`. -/
noncomputable def supportOffset (K : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun X => supportProj X θ) '' K)

/-- Closed oriented support half-plane `H_θ(K) = {X | ⟨X, n_θ⟩ ≤ h_K(θ)}`. -/
noncomputable def supportHalfPlane (K : Set Plane) (θ : ℝ) : Set Plane :=
  {X | supportProj X θ ≤ supportOffset K θ}

/-- Oriented support line `L_θ(K) = {X | ⟨X, n_θ⟩ = h_K(θ)}`. -/
noncomputable def supportLine (K : Set Plane) (θ : ℝ) : Set Plane :=
  {X | supportProj X θ = supportOffset K θ}

/-- Point `X` touches the oriented support line `L_θ(K)` iff `X ∈ K` and `⟨X, n_θ⟩ = h_K(θ)`. -/
def TouchesSupport (K : Set Plane) (θ : ℝ) (X : Plane) : Prop :=
  X ∈ K ∧ X ∈ supportLine K θ

@[simp, grind =]
theorem dirDist_def (X : Plane) (θ : ℝ) :
    dirDist X θ = X 0 * Real.cos θ + X 1 * Real.sin θ := by
  simp [dirDist, unitDir, plane_inner_eq]

@[simp, grind =]
theorem supportProj_def (X : Plane) (θ : ℝ) :
    supportProj X θ = X 0 * Real.sin θ - X 1 * Real.cos θ := by
  simp [supportProj, supportNormal, plane_inner_eq]
  ring

/-- `unitDir θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [unitDir, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- `supportNormal θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_supportNormal (θ : ℝ) : ‖supportNormal θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [supportNormal, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

/-- Difference of `supportProj` values as an inner product against `supportNormal θ`. -/
theorem supportProj_sub_inner (X Y : Plane) (θ : ℝ) :
    supportProj X θ - supportProj Y θ = inner ℝ (X - Y) (supportNormal θ) := by
  simp only [supportProj, inner_sub_left]

/-- Unfolding characterization of `TouchesSupport`. -/
theorem touchesSupport_iff {K : Set Plane} {θ : ℝ} {X : Plane} :
    TouchesSupport K θ X ↔ X ∈ K ∧ supportProj X θ = supportOffset K θ := Iff.rfl

private lemma continuous_supportProj (θ : ℝ) : Continuous (fun X : Plane => supportProj X θ) := by
  have heq : (fun X : Plane => supportProj X θ) =
      fun X : Plane => X 0 * Real.sin θ - X 1 * Real.cos θ := by
    ext X; exact supportProj_def X θ
  rw [heq]
  have h0 : Continuous (fun X : Plane => X 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have h1 : Continuous (fun X : Plane => X 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  exact (h0.mul continuous_const).sub (h1.mul continuous_const)

/-- Every compact nonempty set lies inside its closed oriented support half-plane `H_θ(K)`. -/
theorem subset_supportHalfPlane_of_isCompact {K : Set Plane} (hK : IsCompact K) (θ : ℝ) :
    K ⊆ supportHalfPlane K θ := by
  intro X hX
  exact le_csSup (hK.image (continuous_supportProj θ)).bddAbove ⟨X, hX, rfl⟩

/-- On a compact set `K`, `X` touches `L_θ(K)` iff `X ∈ K` maximizes `supportProj · θ` on `K`. -/
theorem touchesSupport_iff_forall_le {K : Set Plane} (hK : IsCompact K) {θ : ℝ} {X : Plane} :
    TouchesSupport K θ X ↔ X ∈ K ∧ ∀ Y ∈ K, supportProj Y θ ≤ supportProj X θ := by
  constructor
  · rintro ⟨hXK, hline⟩
    refine ⟨hXK, fun Y hYK => ?_⟩
    have hle : supportProj Y θ ≤ supportOffset K θ :=
      subset_supportHalfPlane_of_isCompact hK θ hYK
    have heq : supportProj X θ = supportOffset K θ := hline
    linarith
  · rintro ⟨hXK, hmax⟩
    refine ⟨hXK, le_antisymm (subset_supportHalfPlane_of_isCompact hK θ hXK) ?_⟩
    refine csSup_le (Set.Nonempty.image _ ⟨X, hXK⟩) ?_
    rintro _ ⟨Y, hYK, rfl⟩
    exact hmax Y hYK

/-- Every compact nonempty set has at least one contact point on `L_θ(K)`. -/
theorem exists_touchesSupport_of_isCompact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (θ : ℝ) : ∃ X, TouchesSupport K θ X := by
  obtain ⟨X, hXK, hmax⟩ := hK.exists_isMaxOn hne (continuous_supportProj θ).continuousOn
  exact ⟨X, (touchesSupport_iff_forall_le hK).mpr ⟨hXK, fun Y hYK => hmax hYK⟩⟩

/-- Taking the convex hull preserves support offsets. -/
theorem supportOffset_convexHull {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    supportOffset (convexHull ℝ K) θ = supportOffset K θ := by
  let S : Set Plane := {Y | supportProj Y θ ≤ supportOffset K θ}
  have hS_conv : Convex ℝ S := by
    intro P hP Q hQ u v hu hv huv
    simp only [S, mem_ofPred_eq, supportProj_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hP hQ ⊢
    calc
      (u * P 0 + v * Q 0) * Real.sin θ - (u * P 1 + v * Q 1) * Real.cos θ
        = u * (P 0 * Real.sin θ - P 1 * Real.cos θ) +
            v * (Q 0 * Real.sin θ - Q 1 * Real.cos θ) := by ring
      _ ≤ u * supportOffset K θ + v * supportOffset K θ := by
            exact add_le_add (mul_le_mul_of_nonneg_left hP hu)
              (mul_le_mul_of_nonneg_left hQ hv)
      _ = (u + v) * supportOffset K θ := by ring
      _ = 1 * supportOffset K θ := by rw [huv]
      _ = supportOffset K θ := one_mul _
  have hle : ∀ X ∈ convexHull ℝ K, supportProj X θ ≤ supportOffset K θ :=
    fun X hX => convexHull_min (fun Y hY => subset_supportHalfPlane_of_isCompact hK θ hY) hS_conv hX
  have hbdd : BddAbove ((fun X => supportProj X θ) '' convexHull ℝ K) :=
    ⟨supportOffset K θ, by rintro _ ⟨X, hX, rfl⟩; exact hle X hX⟩
  apply le_antisymm
  · refine csSup_le ((hne.convexHull).image _) ?_
    rintro _ ⟨X, hX, rfl⟩
    exact hle X hX
  · obtain ⟨X₀, hX₀, hline⟩ := exists_touchesSupport_of_isCompact hK hne θ
    exact hline ▸ le_csSup hbdd ⟨X₀, subset_convexHull ℝ K hX₀, rfl⟩

/-- A point `X ∈ K` touches `L_θ(K)` if and only if it touches `L_θ(conv K)`. -/
theorem touchesSupport_convexHull {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {θ : ℝ} {X : Plane} (hX : X ∈ K) :
    TouchesSupport (convexHull ℝ K) θ X ↔ TouchesSupport K θ X := by
  simp [TouchesSupport, supportLine, supportOffset_convexHull hK hne θ, hX,
    subset_convexHull ℝ K hX]

/-! ### Exact trigonometric values at canonical directions -/

/-- Radian angle corresponding to degree measure `d`. -/
noncomputable def deg (d : ℝ) : ℝ := d * (Real.pi / 180)

/-- Unfolding formula for `deg`. -/
theorem deg_def (d : ℝ) : deg d = d * (Real.pi / 180) := rfl

@[simp]
theorem deg_zero : deg 0 = 0 := by simp [deg]

private lemma deg_0 : deg 0 = 0 := by simp [deg]
private lemma deg_30 : deg 30 = Real.pi / 6 := by simp [deg]; ring
private lemma deg_neg30 : deg (-30) = -(Real.pi / 6) := by simp [deg]; ring
private lemma deg_60 : deg 60 = Real.pi / 3 := by simp [deg]; ring
private lemma deg_neg60 : deg (-60) = -(Real.pi / 3) := by simp [deg]; ring
private lemma deg_75 : deg 75 = Real.pi / 4 + Real.pi / 6 := by simp [deg]; ring
private lemma deg_neg75 : deg (-75) = -(Real.pi / 4 + Real.pi / 6) := by simp [deg]; ring
private lemma deg_90 : deg 90 = Real.pi / 2 := by simp [deg]; ring
private lemma deg_neg90 : deg (-90) = -(Real.pi / 2) := by simp [deg]; ring
private lemma deg_105 : deg 105 = Real.pi - (Real.pi / 4 + Real.pi / 6) := by simp [deg]; ring
private lemma deg_neg105 : deg (-105) = -(Real.pi - (Real.pi / 4 + Real.pi / 6)) := by
  simp [deg]; ring
private lemma deg_120 : deg 120 = Real.pi - Real.pi / 3 := by simp [deg]; ring
private lemma deg_neg120 : deg (-120) = -(Real.pi - Real.pi / 3) := by simp [deg]; ring
private lemma deg_150 : deg 150 = Real.pi - Real.pi / 6 := by simp [deg]; ring
private lemma deg_neg150 : deg (-150) = -(Real.pi - Real.pi / 6) := by simp [deg]; ring
private lemma deg_180 : deg 180 = Real.pi := by simp [deg]; ring

/-- Exact cosine of `75° = 45° + 30°`. -/
theorem cos_deg_75 : Real.cos (deg 75) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  rw [deg_75, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  linarith

/-- Exact sine of `75° = 45° + 30°`. -/
theorem sin_deg_75 : Real.sin (deg 75) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  rw [deg_75, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  linarith

private lemma half_sq_add_sqrt3_half_sq :
    (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  rw [div_pow, div_pow, sqrt3_sq_val]
  norm_num

/-! ### Twelve canonical orientations of Wetzel's triangle `T` -/

/-- The twelve canonical orientations of `wetzelTriangle` used in the case analysis. -/
inductive CanonicalOrientation where
  | T_L
  | T_L'
  | T_R
  | T_R'
  | T_S
  | T_T
  | T_U
  | T_U'
  | T_V
  | T_V'
  | T_W
  | T_W'
  deriving DecidableEq, Repr

/-- Outward normal direction `θ_short` (in radians) to the short side of length `a`. -/
noncomputable def shortNormalAngle : CanonicalOrientation → ℝ
  | .T_L => deg 30
  | .T_L' => deg 0
  | .T_R => deg 150
  | .T_R' => deg 180
  | .T_S => deg (-90)
  | .T_T => deg (-90)
  | .T_U => deg (-30)
  | .T_U' => deg 0
  | .T_V => deg (-150)
  | .T_V' => deg 180
  | .T_W => deg (-75)
  | .T_W' => deg (-105)

/-- Explicit Euclidean isometry placing the `30°` corner of `wetzelTriangle` at anchor `A` in
the given `CanonicalOrientation`. -/
noncomputable def canonicalPlacement : CanonicalOrientation → Plane → (Plane ≃ᵢ Plane)
  | .T_L, A => rigidMotion A 1 0 1 (by norm_num) (by norm_num)
  | .T_L', A => rigidMotion A (Real.sqrt 3 / 2) (1 / 2) (-1)
      (by rw [add_comm]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_R, A => rigidMotion A (-1) 0 (-1) (by norm_num) (by norm_num)
  | .T_R', A => rigidMotion A (-(Real.sqrt 3 / 2)) (1 / 2) 1
      (by rw [neg_sq, add_comm]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_S, A => rigidMotion A (1 / 2) (-(Real.sqrt 3 / 2)) (-1)
      (by rw [neg_sq]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_T, A => rigidMotion A (-1 / 2) (-(Real.sqrt 3 / 2)) 1
      (by have h : (-1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
          rw [h, neg_sq]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_U, A => rigidMotion A 1 0 (-1) (by norm_num) (by norm_num)
  | .T_U', A => rigidMotion A (Real.sqrt 3 / 2) (-1 / 2) 1
      (by have h : (-1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
          rw [h, add_comm]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_V, A => rigidMotion A (-1) 0 1 (by norm_num) (by norm_num)
  | .T_V', A => rigidMotion A (-(Real.sqrt 3 / 2)) (-1 / 2) (-1)
      (by have h : (-1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
          rw [neg_sq, h, add_comm]; exact half_sq_add_sqrt3_half_sq) (by norm_num)
  | .T_W, A => rigidMotion A (-Real.cos (deg 75)) (-Real.sin (deg 75)) 1
      (by rw [neg_sq, neg_sq]; exact Real.cos_sq_add_sin_sq _) (by norm_num)
  | .T_W', A => rigidMotion A (Real.cos (deg 75)) (-Real.sin (deg 75)) (-1)
      (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq _) (by norm_num)

/-- Closed wedge cone (intersection of the two support half-planes adjacent to the `30°` corner)
for each canonical orientation anchored at `A`. -/
def canonicalWedgeCone : CanonicalOrientation → Plane → Set Plane
  | .T_L, A => {X | A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ X 0 - A 0}
  | .T_L', A => {X | A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ X 0 - A 0}
  | .T_R, A => {X | A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ A 0 - X 0}
  | .T_R', A => {X | A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ A 0 - X 0}
  | .T_S, A => {X | A 0 ≤ X 0 ∧ Real.sqrt 3 * (X 0 - A 0) ≤ A 1 - X 1}
  | .T_T, A => {X | X 0 ≤ A 0 ∧ Real.sqrt 3 * (A 0 - X 0) ≤ A 1 - X 1}
  | .T_U, A => {X | X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ X 0 - A 0}
  | .T_U', A => {X | X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ X 0 - A 0}
  | .T_V, A => {X | X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ A 0 - X 0}
  | .T_V', A => {X | X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ A 0 - X 0}
  | .T_W, A => {X | Real.sin (deg 75) * (X 0 - A 0) ≤ Real.cos (deg 75) * (A 1 - X 1) ∧
      Real.sin (deg 75) * (A 0 - X 0) ≤ Real.cos (deg 75) * (A 1 - X 1)}
  | .T_W', A => {X | Real.sin (deg 75) * (X 0 - A 0) ≤ Real.cos (deg 75) * (A 1 - X 1) ∧
      Real.sin (deg 75) * (A 0 - X 0) ≤ Real.cos (deg 75) * (A 1 - X 1)}

/-- Coordinate characterization of membership in `canonicalWedgeCone o A` for each orientation. -/
theorem mem_canonicalWedgeCone_iff (o : CanonicalOrientation) (A X : Plane) :
    X ∈ canonicalWedgeCone o A ↔
      match o with
      | .T_L | .T_L' => A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ X 0 - A 0
      | .T_R | .T_R' => A 1 ≤ X 1 ∧ Real.sqrt 3 * (X 1 - A 1) ≤ A 0 - X 0
      | .T_S => A 0 ≤ X 0 ∧ Real.sqrt 3 * (X 0 - A 0) ≤ A 1 - X 1
      | .T_T => X 0 ≤ A 0 ∧ Real.sqrt 3 * (A 0 - X 0) ≤ A 1 - X 1
      | .T_U | .T_U' => X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ X 0 - A 0
      | .T_V | .T_V' => X 1 ≤ A 1 ∧ Real.sqrt 3 * (A 1 - X 1) ≤ A 0 - X 0
      | .T_W | .T_W' => Real.sin (deg 75) * (X 0 - A 0) ≤ Real.cos (deg 75) * (A 1 - X 1) ∧
          Real.sin (deg 75) * (A 0 - X 0) ≤ Real.cos (deg 75) * (A 1 - X 1) := by
  cases o <;> rfl

private lemma deg_neg75_trig :
    Real.cos (deg (-75)) = Real.cos (deg 75) ∧ Real.sin (deg (-75)) = -Real.sin (deg 75) := by
  have h : deg (-75) = -deg 75 := by simp [deg]
  rw [h, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl⟩

/-- Coordinate formula for the short-side directional distance
`dirDist (X - A) (shortNormalAngle o)` across all twelve canonical orientations (`Table 3`). -/
theorem dirDist_shortNormal_eq (o : CanonicalOrientation) (A X : Plane) :
    dirDist (X - A) (shortNormalAngle o) =
      match o with
      | .T_L => (Real.sqrt 3 / 2) * (X 0 - A 0) + (1 / 2) * (X 1 - A 1)
      | .T_L' => X 0 - A 0
      | .T_R => -(Real.sqrt 3 / 2) * (X 0 - A 0) + (1 / 2) * (X 1 - A 1)
      | .T_R' => A 0 - X 0
      | .T_S => A 1 - X 1
      | .T_T => A 1 - X 1
      | .T_U => (Real.sqrt 3 / 2) * (X 0 - A 0) - (1 / 2) * (X 1 - A 1)
      | .T_U' => X 0 - A 0
      | .T_V => -(Real.sqrt 3 / 2) * (X 0 - A 0) - (1 / 2) * (X 1 - A 1)
      | .T_V' => A 0 - X 0
      | .T_W => Real.cos (deg 75) * (X 0 - A 0) - Real.sin (deg 75) * (X 1 - A 1)
      | .T_W' => -Real.cos (deg 75) * (X 0 - A 0) - Real.sin (deg 75) * (X 1 - A 1) := by
  cases o <;>
    simp only [dirDist_def, shortNormalAngle, PiLp.sub_apply]
  · rw [deg_30, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [deg_0, Real.cos_zero, Real.sin_zero]; ring
  · rw [deg_150, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [deg_180, Real.cos_pi, Real.sin_pi]; ring
  · rw [deg_neg90, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · rw [deg_neg90, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · rw [deg_neg30, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [deg_0, Real.cos_zero, Real.sin_zero]; ring
  · rw [deg_neg150, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [deg_180, Real.cos_pi, Real.sin_pi]; ring
  · rw [deg_neg75_trig.1, deg_neg75_trig.2]; ring
  · rw [deg_neg105]
    have h1 : Real.cos (-(Real.pi - (Real.pi / 4 + Real.pi / 6))) = -Real.cos (deg 75) := by
      rw [Real.cos_neg, Real.cos_pi_sub, deg_75]
    have h2 : Real.sin (-(Real.pi - (Real.pi / 4 + Real.pi / 6))) = -Real.sin (deg 75) := by
      rw [Real.sin_neg, Real.sin_pi_sub, deg_75]
    rw [h1, h2]; ring

private lemma trig75_w_identities :
    -Real.cos (deg 75) - Real.sqrt 3 * Real.sin (deg 75) = -2 * Real.sin (deg 75) ∧
      -Real.sin (deg 75) + Real.sqrt 3 * Real.cos (deg 75) = -2 * Real.cos (deg 75) ∧
      -(Real.sqrt 3 / 2) * Real.cos (deg 75) + (1 / 2) * Real.sin (deg 75) =
        Real.cos (deg 75) ∧
      -(Real.sqrt 3 / 2) * Real.sin (deg 75) - (1 / 2) * Real.cos (deg 75) =
        -Real.sin (deg 75) := by
  rw [cos_deg_75, sin_deg_75]
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [mul_comm, h23]
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← h23]
    calc
      Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = Real.sqrt 3 ^ 2 * Real.sqrt 2 := by ring
      _ = 3 * Real.sqrt 2 := by rw [sqrt3_sq_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : -((Real.sqrt 6 - Real.sqrt 2) / 4) -
        Real.sqrt 3 * ((Real.sqrt 6 + Real.sqrt 2) / 4) =
        (-Real.sqrt 6 + Real.sqrt 2 - Real.sqrt 3 * Real.sqrt 6 -
          Real.sqrt 3 * Real.sqrt 2) / 4 := by ring
    rw [h1, h36, h32]
    ring
  · have h2 : -((Real.sqrt 6 + Real.sqrt 2) / 4) +
        Real.sqrt 3 * ((Real.sqrt 6 - Real.sqrt 2) / 4) =
        (-Real.sqrt 6 - Real.sqrt 2 + Real.sqrt 3 * Real.sqrt 6 -
          Real.sqrt 3 * Real.sqrt 2) / 4 := by ring
    rw [h2, h36, h32]
    ring
  · have h3 : -(Real.sqrt 3 / 2) * ((Real.sqrt 6 - Real.sqrt 2) / 4) +
        (1 / 2) * ((Real.sqrt 6 + Real.sqrt 2) / 4) =
        (-(Real.sqrt 3 * Real.sqrt 6) + Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 6 +
          Real.sqrt 2) / 8 := by ring
    rw [h3, h36, h32]
    ring
  · have h4 : -(Real.sqrt 3 / 2) * ((Real.sqrt 6 + Real.sqrt 2) / 4) -
        (1 / 2) * ((Real.sqrt 6 - Real.sqrt 2) / 4) =
        (-(Real.sqrt 3 * Real.sqrt 6) - Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 6 +
          Real.sqrt 2) / 8 := by ring
    rw [h4, h36, h32]
    ring

private lemma rigidMotion_symm_eq (A : Plane) (c s eps : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (heps : eps ^ 2 = 1) (q : Plane) :
    (rigidMotion A c s eps hcs heps).symm q =
      !₂[c * (q 0 - A 0) + s * (q 1 - A 1),
        eps * (-s * (q 0 - A 0) + c * (q 1 - A 1))] := rfl

private lemma mem_rigidMotion_wetzelTriangle_iff (A : Plane) (c s eps : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (heps : eps ^ 2 = 1) (X : Plane) :
    X ∈ (rigidMotion A c s eps hcs heps) '' wetzelTriangle ↔
      0 ≤ eps * (-s * (X 0 - A 0) + c * (X 1 - A 1)) ∧
        Real.sqrt 3 * (eps * (-s * (X 0 - A 0) + c * (X 1 - A 1))) ≤
          c * (X 0 - A 0) + s * (X 1 - A 1) ∧
        (Real.sqrt 3 / 2) * (c * (X 0 - A 0) + s * (X 1 - A 1)) +
          (1 / 2) * (eps * (-s * (X 0 - A 0) + c * (X 1 - A 1))) ≤ sideB := by
  have hinv : ∀ x, (rigidMotion A c s eps hcs heps) x = X ↔
      x = (rigidMotion A c s eps hcs heps).symm X := by
    intro x
    constructor
    · intro h
      rw [← h]
      exact ((rigidMotion A c s eps hcs heps).symm_apply_apply x).symm
    · intro h
      rw [h]
      exact (rigidMotion A c s eps hcs heps).apply_symm_apply X
  rw [mem_image]
  simp_rw [hinv]
  rw [exists_eq_right, mem_wetzelTriangle_iff, rigidMotion_symm_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma mem_30_halfplanes (p q s : ℝ) :
    (0 ≤ (1 / 2) * p - (Real.sqrt 3 / 2) * q ∧
      Real.sqrt 3 * ((1 / 2) * p - (Real.sqrt 3 / 2) * q) ≤
        (Real.sqrt 3 / 2) * p + (1 / 2) * q ∧
      (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) * p + (1 / 2) * q) +
        (1 / 2) * ((1 / 2) * p - (Real.sqrt 3 / 2) * q) ≤ s) ↔
      (0 ≤ q ∧ Real.sqrt 3 * q ≤ p ∧ p ≤ s) := by
  have h1 : (0 ≤ (1 / 2) * p - (Real.sqrt 3 / 2) * q) ↔ Real.sqrt 3 * q ≤ p := by
    constructor <;> intro h <;> linarith
  have h2_id : ((Real.sqrt 3 / 2) * p + (1 / 2) * q) -
      Real.sqrt 3 * ((1 / 2) * p - (Real.sqrt 3 / 2) * q) = 2 * q := by
    ring_nf
    rw [sqrt3_sq_val]
    ring
  have h2 : (Real.sqrt 3 * ((1 / 2) * p - (Real.sqrt 3 / 2) * q) ≤
      (Real.sqrt 3 / 2) * p + (1 / 2) * q) ↔ 0 ≤ q := by
    rw [← sub_nonneg, h2_id]
    constructor <;> intro h <;> linarith
  have h3_id : (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) * p + (1 / 2) * q) +
      (1 / 2) * ((1 / 2) * p - (Real.sqrt 3 / 2) * q) = p := by
    ring_nf
    rw [sqrt3_sq_val]
    ring
  rw [h1, h2, h3_id]
  tauto

/-- Every canonical copy `(canonicalPlacement o A) '' wetzelTriangle` is the intersection of
`canonicalWedgeCone o A` with the half-plane
`{X | dirDist (X - A) (shortNormalAngle o) ≤ sideB}`. -/
theorem mem_canonicalPlacement_image_iff (o : CanonicalOrientation) (A X : Plane) :
    X ∈ (canonicalPlacement o A) '' wetzelTriangle ↔
      X ∈ canonicalWedgeCone o A ∧ dirDist (X - A) (shortNormalAngle o) ≤ sideB := by
  cases o <;>
    simp only [canonicalPlacement, mem_rigidMotion_wetzelTriangle_iff,
      canonicalWedgeCone, mem_ofPred_eq, dirDist_shortNormal_eq]
  · -- T_L
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · -- T_L'
    have h := mem_30_halfplanes (X 0 - A 0) (X 1 - A 1) sideB
    have heq1 : -1 * (-(1 / 2) * (X 0 - A 0) + Real.sqrt 3 / 2 * (X 1 - A 1)) =
        (1 / 2) * (X 0 - A 0) - (Real.sqrt 3 / 2) * (X 1 - A 1) := by ring
    have heq2 : Real.sqrt 3 / 2 * (X 0 - A 0) + 1 / 2 * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (X 0 - A 0) + (1 / 2) * (X 1 - A 1) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_R
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · -- T_R'
    have h := mem_30_halfplanes (A 0 - X 0) (X 1 - A 1) sideB
    have heq1 : 1 * (-(1 / 2) * (X 0 - A 0) + -(Real.sqrt 3 / 2) * (X 1 - A 1)) =
        (1 / 2) * (A 0 - X 0) - (Real.sqrt 3 / 2) * (X 1 - A 1) := by ring
    have heq2 : -(Real.sqrt 3 / 2) * (X 0 - A 0) + 1 / 2 * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (A 0 - X 0) + (1 / 2) * (X 1 - A 1) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_S
    have h := mem_30_halfplanes (A 1 - X 1) (X 0 - A 0) sideB
    have heq1 : -1 * (- -(Real.sqrt 3 / 2) * (X 0 - A 0) + 1 / 2 * (X 1 - A 1)) =
        (1 / 2) * (A 1 - X 1) - (Real.sqrt 3 / 2) * (X 0 - A 0) := by ring
    have heq2 : 1 / 2 * (X 0 - A 0) + -(Real.sqrt 3 / 2) * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (A 1 - X 1) + (1 / 2) * (X 0 - A 0) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_T
    have h := mem_30_halfplanes (A 1 - X 1) (A 0 - X 0) sideB
    have heq1 : 1 * (- -(Real.sqrt 3 / 2) * (X 0 - A 0) + -1 / 2 * (X 1 - A 1)) =
        (1 / 2) * (A 1 - X 1) - (Real.sqrt 3 / 2) * (A 0 - X 0) := by ring
    have heq2 : -1 / 2 * (X 0 - A 0) + -(Real.sqrt 3 / 2) * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (A 1 - X 1) + (1 / 2) * (A 0 - X 0) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_U
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · -- T_U'
    have h := mem_30_halfplanes (X 0 - A 0) (A 1 - X 1) sideB
    have heq1 : 1 * (-(-1 / 2) * (X 0 - A 0) + Real.sqrt 3 / 2 * (X 1 - A 1)) =
        (1 / 2) * (X 0 - A 0) - (Real.sqrt 3 / 2) * (A 1 - X 1) := by ring
    have heq2 : Real.sqrt 3 / 2 * (X 0 - A 0) + -1 / 2 * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (X 0 - A 0) + (1 / 2) * (A 1 - X 1) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_V
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · -- T_V'
    have h := mem_30_halfplanes (A 0 - X 0) (A 1 - X 1) sideB
    have heq1 : -1 * (-(-1 / 2) * (X 0 - A 0) + -(Real.sqrt 3 / 2) * (X 1 - A 1)) =
        (1 / 2) * (A 0 - X 0) - (Real.sqrt 3 / 2) * (A 1 - X 1) := by ring
    have heq2 : -(Real.sqrt 3 / 2) * (X 0 - A 0) + -1 / 2 * (X 1 - A 1) =
        (Real.sqrt 3 / 2) * (A 0 - X 0) + (1 / 2) * (A 1 - X 1) := by ring
    rw [heq1, heq2, h, sub_nonneg, and_assoc]
  · -- T_W
    rcases trig75_w_identities with ⟨hw1, hw2, hw3, hw4⟩
    set c75 := Real.cos (deg 75)
    set s75 := Real.sin (deg 75)
    have hv_eq :
        0 ≤ 1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1)) ↔
          s75 * (A 0 - X 0) ≤ c75 * (A 1 - X 1) := by
      have hid : 1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1)) =
          c75 * (A 1 - X 1) - s75 * (A 0 - X 0) := by ring
      rw [hid, sub_nonneg]
    have hu_eq :
        Real.sqrt 3 * (1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1))) ≤
          -c75 * (X 0 - A 0) + -s75 * (X 1 - A 1) ↔
          s75 * (X 0 - A 0) ≤ c75 * (A 1 - X 1) := by
      have hid : (-c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) -
          Real.sqrt 3 * (1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1))) =
          (-c75 - Real.sqrt 3 * s75) * (X 0 - A 0) +
            (-s75 + Real.sqrt 3 * c75) * (X 1 - A 1) := by ring
      rw [← sub_nonneg, hid, hw1, hw2]
      have hfactor : (-2 * s75) * (X 0 - A 0) + (-2 * c75) * (X 1 - A 1) =
          2 * (c75 * (A 1 - X 1) - s75 * (X 0 - A 0)) := by ring
      rw [hfactor]
      constructor <;> intro h <;> linarith
    have hs_eq :
        (Real.sqrt 3 / 2) * (-c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) +
          (1 / 2) * (1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1))) =
          c75 * (X 0 - A 0) - s75 * (X 1 - A 1) := by
      calc
        (Real.sqrt 3 / 2) * (-c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) +
            (1 / 2) * (1 * (-(-s75) * (X 0 - A 0) + (-c75) * (X 1 - A 1)))
          = (-(Real.sqrt 3 / 2) * c75 + (1 / 2) * s75) * (X 0 - A 0) +
              (-(Real.sqrt 3 / 2) * s75 - (1 / 2) * c75) * (X 1 - A 1) := by ring
        _ = c75 * (X 0 - A 0) - s75 * (X 1 - A 1) := by rw [hw3, hw4]; ring
    rw [hv_eq, hu_eq, hs_eq]
    tauto
  · -- T_W'
    rcases trig75_w_identities with ⟨hw1, hw2, hw3, hw4⟩
    set c75 := Real.cos (deg 75)
    set s75 := Real.sin (deg 75)
    have hv_eq :
        0 ≤ -1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1)) ↔
          s75 * (X 0 - A 0) ≤ c75 * (A 1 - X 1) := by
      have hid : -1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1)) =
          c75 * (A 1 - X 1) - s75 * (X 0 - A 0) := by ring
      rw [hid, sub_nonneg]
    have hu_eq :
        Real.sqrt 3 * (-1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1))) ≤
          c75 * (X 0 - A 0) + -s75 * (X 1 - A 1) ↔
          s75 * (A 0 - X 0) ≤ c75 * (A 1 - X 1) := by
      have hid : (c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) -
          Real.sqrt 3 * (-1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1))) =
          -(-c75 - Real.sqrt 3 * s75) * (X 0 - A 0) +
            (-s75 + Real.sqrt 3 * c75) * (X 1 - A 1) := by ring
      rw [← sub_nonneg, hid, hw1, hw2]
      have hfactor : -(-2 * s75) * (X 0 - A 0) + (-2 * c75) * (X 1 - A 1) =
          2 * (c75 * (A 1 - X 1) - s75 * (A 0 - X 0)) := by ring
      rw [hfactor]
      constructor <;> intro h <;> linarith
    have hs_eq :
        (Real.sqrt 3 / 2) * (c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) +
          (1 / 2) * (-1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1))) =
          -c75 * (X 0 - A 0) - s75 * (X 1 - A 1) := by
      calc
        (Real.sqrt 3 / 2) * (c75 * (X 0 - A 0) + -s75 * (X 1 - A 1)) +
            (1 / 2) * (-1 * (-(-s75) * (X 0 - A 0) + c75 * (X 1 - A 1)))
          = -(-(Real.sqrt 3 / 2) * c75 + (1 / 2) * s75) * (X 0 - A 0) +
              (-(Real.sqrt 3 / 2) * s75 - (1 / 2) * c75) * (X 1 - A 1) := by ring
        _ = -c75 * (X 0 - A 0) - s75 * (X 1 - A 1) := by rw [hw3, hw4]; ring
    rw [hv_eq, hu_eq, hs_eq, and_assoc]

/-- **Canonical Escape Tests (`lem:canonical-tests`)**:
If `K` lies in `canonicalWedgeCone o A` and is not covered by `wetzelTriangle`, then some point
`X ∈ K` strictly escapes across the short side (`sideB < dirDist (X - A) (shortNormalAngle o)`). -/
theorem canonical_escape_test (o : CanonicalOrientation) (A : Plane) {K : Set Plane}
    (huncov : ¬ IsCoveredBy wetzelTriangle K) (hcone : K ⊆ canonicalWedgeCone o A) :
    ∃ X ∈ K, sideB < dirDist (X - A) (shortNormalAngle o) := by
  by_contra! hle
  apply huncov
  refine ⟨canonicalPlacement o A, fun X hX => ?_⟩
  rw [mem_canonicalPlacement_image_iff]
  exact ⟨hcone hX, hle X hX⟩

/-- **Forced Canonical Placements (`lem:forced-placements`)**:
For any noncovered set `K` satisfying the wedge-cone support conditions for orientation `o` at `A`,
every point of `K` satisfies the closed short-side escape lower bound on the `dirDist`-maximizing
witness `X` (and in particular there exists `X ∈ K` with `sideB ≤ dirDist (X - A) _`). -/
theorem forced_canonical_placements (o : CanonicalOrientation) (A : Plane) {K : Set Plane}
    (huncov : ¬ IsCoveredBy wetzelTriangle K) (hcone : K ⊆ canonicalWedgeCone o A) :
    ∃ X ∈ K, sideB ≤ dirDist (X - A) (shortNormalAngle o) := by
  obtain ⟨X, hX, hgt⟩ := canonical_escape_test o A huncov hcone
  exact ⟨X, hX, hgt.le⟩

/-! ### Polygonal chain length bound and homothety scaling -/

/-- Sum of Euclidean segment lengths along a finite sequence of points `pts`. -/
noncomputable def polyChainLength : List Plane → ℝ
  | P :: Q :: rest => dist P Q + polyChainLength (Q :: rest)
  | _ => 0

@[simp]
theorem polyChainLength_nil : polyChainLength [] = 0 := rfl

@[simp]
theorem polyChainLength_singleton (P : Plane) : polyChainLength [P] = 0 := rfl

@[simp]
theorem polyChainLength_cons_cons (P Q : Plane) (rest : List Plane) :
    polyChainLength (P :: Q :: rest) = dist P Q + polyChainLength (Q :: rest) := rfl

/-- **Ordered Contact Chains are Lower Bounds (`lem:ordered-chain`)**:
For any `L`-Lipschitz curve `γ : ℝ → Plane` (such as a unit-speed arc extended constantly outside
`[0, ℓ]`), any nondecreasing sample sequence `t_0 ≤ t_1 ≤ ... ≤ t_k` satisfies
`polyChainLength (ts.map γ) ≤ L * (t_k - t_0)`. -/
theorem ordered_chain_length_le {γ : ℝ → Plane} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s t : ℝ, dist (γ s) (γ t) ≤ L * |s - t|) :
    ∀ ts : List ℝ, ts.Pairwise (· ≤ ·) →
      polyChainLength (ts.map γ) ≤
        match ts.head?, ts.getLast? with
        | some t0, some tk => L * (tk - t0)
        | _, _ => 0
  | [], _ => by simp
  | [_], _ => by simp
  | t0 :: t1 :: rest, hpw => by
      have h01 : t0 ≤ t1 := List.rel_of_pairwise_cons hpw (by simp)
      have ih := ordered_chain_length_le hL hlip (t1 :: rest) hpw.of_cons
      have hd1 : (t1 :: rest).head? = some t1 := rfl
      cases hlast : (t1 :: rest).getLast? with
      | none =>
          exfalso
          simp at hlast
      | some tk =>
          rw [hd1, hlast, List.map_cons] at ih
          dsimp only at ih
          have hlast_full : (t0 :: t1 :: rest).getLast? = some tk := by
            simpa [List.getLast?_cons_cons] using hlast
          have hhead_full : (t0 :: t1 :: rest).head? = some t0 := rfl
          rw [hhead_full, hlast_full]
          simp only [List.map_cons, polyChainLength_cons_cons]
          have hseg : dist (γ t0) (γ t1) ≤ L * (t1 - t0) := by
            have habs : |t0 - t1| = t1 - t0 := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h01)]
            exact habs ▸ hlip t0 t1
          have hlin : L * (t1 - t0) + L * (tk - t1) = L * (tk - t0) := by ring
          linarith

/-- **Scale Invariance (`prop:scale`)**:
Scaling by homothety `X ↦ s • X` (`s > 0`) scales directional distances and polygonal chain
lengths by `s`. -/
theorem scale_invariance {s : ℝ} (hs : 0 < s) (A X : Plane) (θ : ℝ) (pts : List Plane) :
    dirDist (s • X - s • A) θ = s * dirDist (X - A) θ ∧
      polyChainLength (pts.map (s • ·)) = s * polyChainLength pts := by
  constructor
  · simp only [dirDist_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · induction pts with
    | nil => simp
    | cons P rest ih =>
        cases rest with
        | nil => simp
        | cons Q tail =>
            simp only [List.map_cons, polyChainLength_cons_cons] at ih ⊢
            rw [ih, dist_smul₀, Real.norm_of_nonneg hs.le, mul_add]

end Papers.arxiv_2606_14625
