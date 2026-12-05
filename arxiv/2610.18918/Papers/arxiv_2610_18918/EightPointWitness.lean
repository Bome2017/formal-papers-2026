module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Denis Paliy, Rafał Wrona,
   "Short Proofs for the Minimum Number of Determined Circles", arXiv:2610.18918 (v1),
   https://arxiv.org/abs/2610.18918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18918.EightPoints

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eight-Point Extremal Witness

Explicit eight-point planar configuration in `ℚ(√7)` determining `17` circles and the exact
extremal evaluation `minDeterminedCircles 8 = 17` for Erdős Problem 506 in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2610_18918.eightPointConfig`: Explicit eight-point planar configuration in
  `ℚ(√7)`.
- `Papers.arxiv_2610_18918.card_eightPointConfig`: Cardinality `eightPointConfig.card = 8`.
- `Papers.arxiv_2610_18918.isAdmissible_eightPointConfig`: Admissibility of `eightPointConfig`.
- `Papers.arxiv_2610_18918.determinedCirclesCount_eightPointConfig`: Exact circle count
  `determinedCirclesCount eightPointConfig = 17`.
- `Papers.arxiv_2610_18918.minDeterminedCircles_eight`: Exact extremal value
  `minDeterminedCircles 8 = 17`.

## Source correspondence

`main_.tex` (`arXiv:2610.18918v1`, Section 2):

- Eight-point sharpness construction and `f(8) = 17`:
  `eightPointConfig`, `card_eightPointConfig`, `isAdmissible_eightPointConfig`,
  `determinedCirclesCount_eightPointConfig`, `minDeterminedCircles_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18918

section Sharpness

private abbrev Z7 := ℤ × ℤ

private abbrev Z7Pt := Z7 × Z7

private noncomputable def z7Unscaled (q : Z7) : ℝ :=
  (q.1 : ℝ) + (q.2 : ℝ) * Real.sqrt 7

private noncomputable def z7Real (q : Z7) : ℝ :=
  z7Unscaled q / 36

private lemma z7Real_inj : Function.Injective z7Real := by
  intro q₁ q₂ h
  have hu : z7Unscaled q₁ = z7Unscaled q₂ := by
    simp only [z7Real] at h
    linarith
  by_cases hb : q₁.2 = q₂.2
  · have ha : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by
      simp only [z7Unscaled, hb] at hu
      linarith
    exact Prod.ext (Int.cast_inj.mp ha) hb
  · exfalso
    have hirr : Irrational (Real.sqrt 7) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 7)
    have hne0 : ((q₁.2 : ℝ) - (q₂.2 : ℝ)) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hb)
    have heq : Real.sqrt 7 = (((q₂.1 - q₁.1 : ℚ) / (q₁.2 - q₂.2 : ℚ) : ℚ) : ℝ) := by
      simp only [z7Unscaled] at hu
      push_cast
      field_simp
      linarith
    exact hirr.ne_rat ((q₂.1 - q₁.1 : ℚ) / (q₁.2 - q₂.2 : ℚ)) heq

private noncomputable def z7Pt (p : Z7Pt) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z7Real p.1, z7Real p.2]

private lemma z7Pt_inj : Function.Injective z7Pt := by
  intro p₁ p₂ h
  have h0 : z7Real p₁.1 = z7Real p₂.1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : z7Real p₁.2 = z7Real p₂.2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  exact Prod.ext (z7Real_inj h0) (z7Real_inj h1)

private def z7Add (a b : Z7) : Z7 :=
  (a.1 + b.1, a.2 + b.2)

private def z7Sub (a b : Z7) : Z7 :=
  (a.1 - b.1, a.2 - b.2)

private def z7Mul (a b : Z7) : Z7 :=
  (a.1 * b.1 + 7 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def z7Sq (a : Z7) : Z7 :=
  z7Mul a a

private lemma z7Unscaled_add (a b : Z7) :
    z7Unscaled (z7Add a b) = z7Unscaled a + z7Unscaled b := by
  simp only [z7Unscaled, z7Add]
  push_cast
  ring

private lemma z7Unscaled_sub (a b : Z7) :
    z7Unscaled (z7Sub a b) = z7Unscaled a - z7Unscaled b := by
  simp only [z7Unscaled, z7Sub]
  push_cast
  ring

private lemma z7Unscaled_mul (a b : Z7) :
    z7Unscaled (z7Mul a b) = z7Unscaled a * z7Unscaled b := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  simp only [z7Unscaled, z7Mul]
  push_cast
  ring_nf
  rw [h7]

private lemma z7Unscaled_sq (a : Z7) :
    z7Unscaled (z7Sq a) = z7Unscaled a ^ 2 := by
  rw [z7Sq, z7Unscaled_mul, sq]

private def z7Collinear (p₁ p₂ p₃ : Z7Pt) : Bool :=
  z7Mul (z7Sub p₂.1 p₁.1) (z7Sub p₃.2 p₁.2) ==
    z7Mul (z7Sub p₃.1 p₁.1) (z7Sub p₂.2 p₁.2)

private lemma collinear_plane_of_cross {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h : (x₂ - x₁) * (y₃ - y₁) = (x₃ - x₁) * (y₂ - y₁)) :
    Collinear ℝ ({!₂[x₁, y₁], !₂[x₂, y₂], !₂[x₃, y₃]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hx : x₂ - x₁ = 0
  · have hx12 : x₂ = x₁ := sub_eq_zero.mp hx
    rw [hx, zero_mul] at h
    by_cases hy : y₂ - y₁ = 0
    · have hy12 : y₂ = y₁ := sub_eq_zero.mp hy
      have hp12 : (!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) = !₂[x₁, y₁] := by
        ext i; fin_cases i <;> simp [hx12, hy12]
      have hset : ({!₂[x₁, y₁], !₂[x₂, y₂], !₂[x₃, y₃]} :
          Set (EuclideanSpace ℝ (Fin 2))) = {!₂[x₁, y₁], !₂[x₃, y₃]} := by
        ext z
        simp only [hp12, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hset ▸ collinear_pair ℝ !₂[x₁, y₁] !₂[x₃, y₃]
    · have hx13 : x₃ = x₁ := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hy)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨!₂[x₁, y₁], !₂[0, 1], fun z hz ↦ ?_⟩
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by ext i; fin_cases i <;> simp⟩
      · exact ⟨y₂ - y₁, by ext i; fin_cases i <;> simp [hx12]⟩
      · exact ⟨y₃ - y₁, by ext i; fin_cases i <;> simp [hx13]⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨!₂[x₁, y₁], !₂[x₂ - x₁, y₂ - y₁], fun z hz ↦ ?_⟩
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by ext i; fin_cases i <;> simp⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp⟩
    · refine ⟨(x₃ - x₁) / (x₂ - x₁), ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change x₃ = (x₃ - x₁) / (x₂ - x₁) * (x₂ - x₁) + x₁
        field_simp
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change y₃ = (x₃ - x₁) / (x₂ - x₁) * (y₂ - y₁) + y₁
        field_simp
        linarith

private lemma collinear_of_z7Collinear {p₁ p₂ p₃ : Z7Pt}
    (h : z7Collinear p₁ p₂ p₃ = true) :
    Collinear ℝ ({z7Pt p₁, z7Pt p₂, z7Pt p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq := congrArg z7Unscaled (beq_iff_eq.mp h)
  rw [z7Unscaled_mul, z7Unscaled_mul, z7Unscaled_sub, z7Unscaled_sub,
    z7Unscaled_sub, z7Unscaled_sub] at heq
  refine collinear_plane_of_cross ?_
  simp only [z7Real]
  linear_combination heq / 1296

private def z7OnCircle (p c : Z7Pt) (r2 : Z7) : Bool :=
  z7Add (z7Sq (z7Sub p.1 c.1)) (z7Sq (z7Sub p.2 c.2)) == (36 * r2.1, 36 * r2.2)

private lemma mem_sphere_of_z7OnCircle {p c : Z7Pt} {r2 : Z7}
    (hr2 : 0 ≤ z7Real r2) (h : z7OnCircle p c r2 = true) :
    z7Pt p ∈ (⟨z7Pt c, Real.sqrt (z7Real r2)⟩ :
      EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
  have heq := congrArg z7Unscaled (beq_iff_eq.mp h)
  rw [z7Unscaled_add, z7Unscaled_sq, z7Unscaled_sq, z7Unscaled_sub, z7Unscaled_sub] at heq
  have hr2_unscaled : z7Unscaled (36 * r2.1, 36 * r2.2) = 36 * z7Unscaled r2 := by
    simp only [z7Unscaled]
    push_cast
    ring
  rw [hr2_unscaled] at heq
  rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hr2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [z7Pt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, z7Real]
  linear_combination heq / 1296

private def pts8 : Fin 8 → Z7Pt := ![
  ((-54, 0), (0, 18)), ((-18, 0), (0, 18)), ((18, 0), (0, 18)), ((54, 0), (0, 18)),
  ((9, -9), (9, 9)), ((-9, -9), (-9, 9)), ((-9, 9), (9, 9)), ((9, 9), (-9, 9))
]

private def circCenter17 : Fin 17 → Z7Pt := ![
  ((-36, 0), (36, 0)), ((36, 0), (36, 0)), ((0, 0), (0, 0)),
  ((-36, 0), (-36, 0)), ((36, 0), (-36, 0)), ((-18, 0), (0, 18)),
  ((18, 0), (0, 18)), ((0, 0), (36, 36)), ((0, 0), (-36, 36)),
  ((0, 0), (12, 12)), ((0, 0), (-12, 12)), ((-18, 0), (36, 18)),
  ((-18, 0), (-36, 18)), ((18, 0), (-36, 18)), ((18, 0), (36, 18)),
  ((-9, 0), (0, 9)), ((9, 0), (0, 9))
]

private def circR2_17 : Fin 17 → Z7 := ![
  (108, -36), (108, -36), (36, 0), (108, 36), (108, 36),
  (36, 0), (36, 0), (180, 36), (180, -36), (20, -4), (20, 4),
  (72, 0), (72, 0), (72, 0), (72, 0), (18, 0), (18, 0)
]

private noncomputable def circ17 (i : Fin 17) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨z7Pt (circCenter17 i), Real.sqrt (z7Real (circR2_17 i))⟩

private def onCirc17 (i : Fin 17) (j : Fin 8) : Bool :=
  z7OnCircle (pts8 j) (circCenter17 i) (circR2_17 i)

private def orderedTriples8 : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a ↦
    (List.finRange 8).flatMap fun b ↦
      (List.finRange 8).filterMap fun c ↦
        if a < b && b < c then some (a, b, c) else none

private def tripleCovered (t : Fin 8 × Fin 8 × Fin 8) : Bool :=
  z7Collinear (pts8 t.1) (pts8 t.2.1) (pts8 t.2.2) ||
    (List.finRange 17).any fun i ↦ onCirc17 i t.1 && onCirc17 i t.2.1 && onCirc17 i t.2.2

/-- Explicit eight-point planar configuration attaining `17` determined circles. -/
noncomputable def eightPointConfig : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let u : ℝ := Real.sqrt 7
  exact {
    !₂[-3 / 2, u / 2], !₂[-1 / 2, u / 2], !₂[1 / 2, u / 2], !₂[3 / 2, u / 2],
    !₂[(1 - u) / 4, (1 + u) / 4], !₂[-(1 + u) / 4, (u - 1) / 4],
    !₂[(u - 1) / 4, (u + 1) / 4], !₂[(u + 1) / 4, (u - 1) / 4]
  }

private lemma eightPointConfig_eq_image :
    eightPointConfig = (Finset.univ : Finset (Fin 8)).image (fun i ↦ z7Pt (pts8 i)) := by
  classical
  ext x
  simp only [eightPointConfig, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false]
  have hp : ∀ k : Fin 8, z7Pt (pts8 k) = match k with
      | 0 => !₂[-3 / 2, Real.sqrt 7 / 2]
      | 1 => !₂[-1 / 2, Real.sqrt 7 / 2]
      | 2 => !₂[1 / 2, Real.sqrt 7 / 2]
      | 3 => !₂[3 / 2, Real.sqrt 7 / 2]
      | 4 => !₂[(1 - Real.sqrt 7) / 4, (1 + Real.sqrt 7) / 4]
      | 5 => !₂[-(1 + Real.sqrt 7) / 4, (Real.sqrt 7 - 1) / 4]
      | 6 => !₂[(Real.sqrt 7 - 1) / 4, (Real.sqrt 7 + 1) / 4]
      | 7 => !₂[(Real.sqrt 7 + 1) / 4, (Real.sqrt 7 - 1) / 4] := fun k ↦ by
    fin_cases k <;>
      · ext i
        fin_cases i <;>
          · simp only [z7Pt, z7Real, z7Unscaled, pts8]
            push_cast
            ring
  simp only [hp]
  tauto

private lemma pts8_injective : Function.Injective pts8 := by
  have hb : (List.finRange 8).all
      (fun i ↦ (List.finRange 8).all fun j ↦ !(pts8 i == pts8 j) || (i == j)) = true := by
    decide
  intro i j hij
  have h1 := List.all_eq_true.mp hb i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [beq_iff_eq.mpr hij, Bool.not_true, Bool.false_or] at h2
  exact beq_iff_eq.mp h2

/-- `eightPointConfig` has cardinality `8`. -/
theorem card_eightPointConfig : eightPointConfig.card = 8 := by
  rw [eightPointConfig_eq_image,
    Finset.card_image_of_injective _ (fun i j hij ↦ pts8_injective (z7Pt_inj hij)),
    Finset.card_fin]

/-- `eightPointConfig` is admissible (neither collinear nor concyclic). -/
theorem isAdmissible_eightPointConfig : IsAdmissible eightPointConfig := by
  rw [isAdmissible_iff]
  have hmem : ∀ i : Fin 8, z7Pt (pts8 i) ∈ eightPointConfig := fun i ↦ by
    rw [eightPointConfig_eq_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨fun hcol ↦ ?_, fun hconc ↦ ?_⟩
  · have hcol3 : Collinear ℝ ({z7Pt (pts8 0), z7Pt (pts8 1), z7Pt (pts8 4)} :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol.subset fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr (hmem _)
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol3
    obtain ⟨r₀, hr₀⟩ := hv (z7Pt (pts8 0)) (Set.mem_insert _ _)
    obtain ⟨r₁, hr₁⟩ := hv (z7Pt (pts8 1)) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨r₄, hr₄⟩ := hv (z7Pt (pts8 4))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hx0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hr₀
    have hy0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hr₀
    have hx1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hr₁
    have hy1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hr₁
    have hy4 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hr₄
    simp only [z7Pt, z7Real, z7Unscaled, pts8, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hy0 hx1 hy1 hy4
    push_cast at hx0 hy0 hx1 hy1 hy4
    have hv0 : (r₁ - r₀) * v.ofLp 0 = 1 := by linarith
    have hv1 : (r₁ - r₀) * v.ofLp 1 = 0 := by linarith
    have hr10 : r₁ - r₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hv0; norm_num at hv0
    have hv1_0 : v.ofLp 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hr10
    rw [hv1_0, mul_zero] at hy0 hy4
    have hu1 : Real.sqrt 7 = 1 := by linarith
    have hu7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    rw [hu1] at hu7
    norm_num at hu7
  · obtain ⟨s, hs⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp hconc.Cospherical
    have hinj : Function.Injective (fun i ↦ z7Pt (pts8 i)) :=
      fun i j hij ↦ pts8_injective (z7Pt_inj hij)
    have hnc := not_collinear_of_mem_sphere
      (hinj.ne (by decide : (0 : Fin 8) ≠ 1))
      (hinj.ne (by decide : (0 : Fin 8) ≠ 2))
      (hinj.ne (by decide : (1 : Fin 8) ≠ 2))
      (hs (Finset.mem_coe.mpr (hmem 0)))
      (hs (Finset.mem_coe.mpr (hmem 1)))
      (hs (Finset.mem_coe.mpr (hmem 2)))
    have hcol_b : z7Collinear (pts8 0) (pts8 1) (pts8 2) = true := by decide
    exact hnc (collinear_of_z7Collinear hcol_b)

/-- `eightPointConfig` determines `17` distinct circles. -/
theorem determinedCirclesCount_eightPointConfig :
    determinedCirclesCount eightPointConfig = 17 := by
  classical
  have hr2_nonneg : ∀ i : Fin 17, 0 ≤ z7Real (circR2_17 i) := by
    have hb : (List.finRange 17).all
        (fun i ↦ decide (0 ≤ (circR2_17 i).1 + min (3 * (circR2_17 i).2) 0)) = true := by
      decide
    have hu0 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
    have hu3 : Real.sqrt 7 ≤ 3 := by
      have h9 : Real.sqrt 7 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      have hs9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    intro i
    have hi := of_decide_eq_true (List.all_eq_true.mp hb i (List.mem_finRange i))
    have hiR : (0 : ℝ) ≤ ((circR2_17 i).1 : ℝ) + min (3 * ((circR2_17 i).2 : ℝ)) 0 := by
      exact_mod_cast hi
    rw [z7Real, z7Unscaled]
    have hnum : (0 : ℝ) ≤ ((circR2_17 i).1 : ℝ) + ((circR2_17 i).2 : ℝ) * Real.sqrt 7 := by
      rcases le_total 0 ((circR2_17 i).2 : ℝ) with hb2 | hb2
      · have hmin : min (3 * ((circR2_17 i).2 : ℝ)) 0 = 0 := min_eq_right (by linarith)
        have hmul : 0 ≤ ((circR2_17 i).2 : ℝ) * Real.sqrt 7 := mul_nonneg hb2 hu0
        linarith
      · have hmin : min (3 * ((circR2_17 i).2 : ℝ)) 0 = 3 * ((circR2_17 i).2 : ℝ) :=
          min_eq_left (by linarith)
        have hmul : 3 * ((circR2_17 i).2 : ℝ) ≤ ((circR2_17 i).2 : ℝ) * Real.sqrt 7 := by
          nlinarith
        linarith
    linarith
  have honCirc_mem : ∀ (i : Fin 17) (j : Fin 8),
      onCirc17 i j = true → z7Pt (pts8 j) ∈ circ17 i :=
    fun i j hij ↦ mem_sphere_of_z7OnCircle (hr2_nonneg i) hij
  have hinj_pts : Function.Injective (fun j ↦ z7Pt (pts8 j)) :=
    fun j₁ j₂ hij ↦ pts8_injective (z7Pt_inj hij)
  have hcirc_det : ∀ i : Fin 17, circ17 i ∈ determinedCircles eightPointConfig := by
    have hb : (List.finRange 17).all
        (fun i ↦ decide (3 ≤ ((List.finRange 8).filter fun j ↦ onCirc17 i j).length)) = true := by
      decide
    intro i
    have hlen : 3 ≤ ((List.finRange 8).filter fun j ↦ onCirc17 i j).length :=
      of_decide_eq_true (List.all_eq_true.mp hb i (List.mem_finRange i))
    let J : Finset (Fin 8) := Finset.univ.filter fun j ↦ onCirc17 i j = true
    have hJ_card : 3 ≤ J.card := by
      have hlist : J.val = ↑((List.finRange 8).filter fun j ↦ onCirc17 i j) := by
        simp [J, Finset.univ, Fintype.elems]
      rw [Finset.card_def, hlist, Multiset.coe_card]
      exact hlen
    have hsub : J.image (fun j ↦ z7Pt (pts8 j)) ⊆ eightPointConfig.filter (· ∈ circ17 i) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨eightPointConfig_eq_image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j),
        honCirc_mem i j hj.2⟩
    have h3 : 3 ≤ circlePointCount eightPointConfig (circ17 i) := by
      rw [circlePointCount_def]
      calc 3 ≤ J.card := hJ_card
        _ = (J.image (fun j ↦ z7Pt (pts8 j))).card :=
          (Finset.card_image_of_injective J hinj_pts).symm
        _ ≤ (eightPointConfig.filter (· ∈ circ17 i)).card := Finset.card_le_card hsub
    exact (mem_determinedCircles_of_three_le_circlePointCount h3).2
  have hcirc_inj : Function.Injective circ17 := by
    have hb : (List.finRange 17).all (fun i₁ ↦ (List.finRange 17).all fun i₂ ↦
        !(circCenter17 i₁ == circCenter17 i₂) || (i₁ == i₂)) = true := by
      decide
    intro i₁ i₂ heq
    have h1 := List.all_eq_true.mp hb i₁ (List.mem_finRange i₁)
    have h2 := List.all_eq_true.mp h1 i₂ (List.mem_finRange i₂)
    have hcent : circCenter17 i₁ = circCenter17 i₂ :=
      z7Pt_inj (congrArg EuclideanGeometry.Sphere.center heq)
    rw [beq_iff_eq.mpr hcent, Bool.not_true, Bool.false_or] at h2
    exact beq_iff_eq.mp h2
  have htriples : ∀ j₁ j₂ j₃ : Fin 8, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      Collinear ℝ ({z7Pt (pts8 j₁), z7Pt (pts8 j₂), z7Pt (pts8 j₃)} :
        Set (EuclideanSpace ℝ (Fin 2))) ∨
        ∃ i : Fin 17, onCirc17 i j₁ = true ∧ onCirc17 i j₂ = true ∧ onCirc17 i j₃ = true := by
    have hb : orderedTriples8.all tripleCovered = true := by decide
    let P : Fin 8 → Fin 8 → Fin 8 → Prop := fun a b c ↦
      Collinear ℝ ({z7Pt (pts8 a), z7Pt (pts8 b), z7Pt (pts8 c)} :
        Set (EuclideanSpace ℝ (Fin 2))) ∨
        ∃ i : Fin 17, onCirc17 i a = true ∧ onCirc17 i b = true ∧ onCirc17 i c = true
    have hord : ∀ a b c : Fin 8, a < b → b < c → P a b c := by
      intro a b c hab hbc
      have hmem : (a, b, c) ∈ orderedTriples8 := by
        simp only [orderedTriples8, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
          true_and]
        refine ⟨a, b, c, ?_⟩
        simp [hab, hbc]
      have hcov := List.all_eq_true.mp hb (a, b, c) hmem
      simp only [tripleCovered, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, true_and] at hcov
      rcases hcov with hcol | ⟨i, ⟨hi1, hi2⟩, hi3⟩
      · exact Or.inl (collinear_of_z7Collinear hcol)
      · exact Or.inr ⟨i, hi1, hi2, hi3⟩
    have h23 : ∀ {a b c}, P a b c → P a c b := by
      rintro a b c (h | ⟨i, h1, h2, h3⟩)
      · exact Or.inl (h.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
      · exact Or.inr ⟨i, h1, h3, h2⟩
    have h12 : ∀ {a b c}, P a b c → P b a c := by
      rintro a b c (h | ⟨i, h1, h2, h3⟩)
      · exact Or.inl (h.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp)
      · exact Or.inr ⟨i, h2, h1, h3⟩
    intro j₁ j₂ j₃ h12' h13' h23'
    rcases lt_or_gt_of_ne h12' with h12lt | h12gt <;>
      rcases lt_or_gt_of_ne h13' with h13lt | h13gt <;>
      rcases lt_or_gt_of_ne h23' with h23lt | h23gt
    · exact hord j₁ j₂ j₃ h12lt h23lt
    · exact h23 (hord j₁ j₃ j₂ h13lt h23gt)
    · omega
    · exact h23 (h12 (hord j₃ j₁ j₂ h13gt h12lt))
    · exact h12 (hord j₂ j₁ j₃ h12gt h13lt)
    · omega
    · exact h12 (h23 (hord j₂ j₃ j₁ h23lt h13gt))
    · exact h12 (h23 (h12 (hord j₃ j₂ j₁ h23gt h12gt)))
  have hdet_eq : determinedCircles eightPointConfig =
      (Finset.univ : Finset (Fin 17)).image circ17 := by
    ext s
    rw [Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩ := mem_determinedCircles_iff.mp hs
      obtain ⟨hab, hac, hbc⟩ := pairwise_ne_of_not_collinear hnc
      rw [eightPointConfig_eq_image, Finset.mem_image] at ha hb hc
      rcases ha with ⟨j₁, _, rfl⟩
      rcases hb with ⟨j₂, _, rfl⟩
      rcases hc with ⟨j₃, _, rfl⟩
      have h12 : j₁ ≠ j₂ := fun h ↦ hab (h ▸ rfl)
      have h13 : j₁ ≠ j₃ := fun h ↦ hac (h ▸ rfl)
      have h23 : j₂ ≠ j₃ := fun h ↦ hbc (h ▸ rfl)
      rcases htriples j₁ j₂ j₃ h12 h13 h23 with hcol | ⟨i, hi1, hi2, hi3⟩
      · exact (hnc hcol).elim
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        exact (eq_circumcircle_of_mem hnc
          (honCirc_mem i j₁ hi1) (honCirc_mem i j₂ hi2) (honCirc_mem i j₃ hi3)).trans
          (eq_circumcircle_of_mem hnc has hbs hcs).symm
    · rintro ⟨i, _, rfl⟩
      exact hcirc_det i
  rw [determinedCirclesCount_def, hdet_eq,
    Finset.card_image_of_injective _ hcirc_inj, Finset.card_fin]

/-- The minimum number of circles determined by an admissible eight-point planar configuration
is `17`. -/
theorem minDeterminedCircles_eight : minDeterminedCircles 8 = 17 := by
  have hle : minDeterminedCircles 8 ≤ 17 := by
    have h := minDeterminedCircles_le_of_isAdmissible isAdmissible_eightPointConfig
    rwa [card_eightPointConfig, determinedCirclesCount_eightPointConfig] at h
  have hge : 17 ≤ minDeterminedCircles 8 := by
    obtain ⟨P, hcard, hP, hcnt⟩ := exists_isAdmissible_eq_minDeterminedCircles (by omega : 4 ≤ 8)
    rw [← hcnt]
    exact eight_points_determinedCirclesCount_ge hP hcard
  omega

end Sharpness

end Papers.arxiv_2610_18918
