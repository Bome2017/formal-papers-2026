module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Refinement
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Skinny-Tetrahedron Degeneration for n ≥ 6

Formalizes Section 5 (L400–488) and the Section 7 temporary edge-preservation ratio (L602–606)
of `arXiv:2609.29153`, under standard Lean axioms.

## Main declarations

- `pLarge`, `qLarge`: anisotropic contraction factors (`eq:pq`) and their bounds for `n ≥ 6`
- `largeTetPoints`, `largeTet`, `largeTet_volume`, `largeIntermediateTet`: canonical tetrahedra
  `F_k` (`eq:largecoords`) and first longest-edge `n`-section child `U_k`
- `largeTet_isUniqueLongestEdge_AD`, `largeIntermediateTet_isUniqueLongestEdge_BD`: unique longest
  edge admissibility at both steps of the cycle
- `rotZPi`, `largeTet_twoStep_congruence`, `largeDescendantSeq`: exact two-step congruence cycle
  (`eq:largecycle`) and concrete infinite unique-LE descendant sequence
- `largeTet_normalizedVolume_le`, `tendsto_normalizedVolume_largeDescendantSeq`: normalized-volume
  decay (`eq:largevol`)
- `largeTet_angle_C_tendsto`, `largeTet_angle_B_tendsto`, `largeTet_angle_D_tendsto`: planar base
  angle limits (`→ π`, `→ 0`, `→ 0`)
- `large_tempEdgeRatio_tendsto`: temporary edge-preservation ratio `h_{U_k} / h_{F_k} → 1`
- `largeDescendantSeq_not_minAngle`, `largeDescendantSeq_not_maxAngle`,
  `largeDescendantSeq_not_normalizedVolume`, `largeDescendantSeq_not_shapeRegularity`: failures of
  the minimum angle, maximum angle, normalized-volume, and shape-regularity conditions

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 5 (`eq:pq`, `eq:largecoords`, `eq:largecycle`, `eq:largevol`, L400–488)
  - Section 7 (temporary edge ratio for `n ≥ 6`, L602–606)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Anisotropic Contraction Parameters `pLarge` and `qLarge` (eq:pq) -/

/-- Smaller anisotropic contraction factor `p = (n - 1 - √(n² - 6n + 1)) / (2n)` (`eq:pq`). -/
@[expose] noncomputable def pLarge (n : ℕ) : ℝ :=
  ((n : ℝ) - 1 - Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1)) / (2 * n)

/-- Larger anisotropic contraction factor `q = (n - 1 + √(n² - 6n + 1)) / (2n)` (`eq:pq`). -/
@[expose] noncomputable def qLarge (n : ℕ) : ℝ :=
  ((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1)) / (2 * n)

theorem pLarge_def (n : ℕ) :
    pLarge n = ((n : ℝ) - 1 - Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1)) / (2 * n) := rfl

theorem qLarge_def (n : ℕ) :
    qLarge n = ((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1)) / (2 * n) := rfl

private lemma disc_large_ge_one {n : ℕ} (hn : 6 ≤ n) :
    1 ≤ (n : ℝ) ^ 2 - 6 * n + 1 := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma one_le_sqrt_disc_large {n : ℕ} (hn : 6 ≤ n) :
    1 ≤ Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1) :=
  Real.one_le_sqrt.mpr (disc_large_ge_one hn)

private lemma sqrt_disc_large_lt {n : ℕ} (hn : 6 ≤ n) :
    Real.sqrt ((n : ℝ) ^ 2 - 6 * n + 1) < (n : ℝ) - 1 := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

theorem pLarge_pos {n : ℕ} (hn : 6 ≤ n) : 0 < pLarge n := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pLarge_def]
  exact div_pos (by linarith [sqrt_disc_large_lt hn]) (by linarith)

theorem pLarge_lt_qLarge {n : ℕ} (hn : 6 ≤ n) : pLarge n < qLarge n := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pLarge_def, qLarge_def]
  exact div_lt_div_of_pos_right (by linarith [one_le_sqrt_disc_large hn]) (by linarith)

theorem qLarge_pos {n : ℕ} (hn : 6 ≤ n) : 0 < qLarge n :=
  (pLarge_pos hn).trans (pLarge_lt_qLarge hn)

theorem qLarge_lt_one {n : ℕ} (hn : 6 ≤ n) : qLarge n < 1 := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [qLarge_def, div_lt_one (by linarith)]
  linarith [sqrt_disc_large_lt hn]

theorem pLarge_lt_one {n : ℕ} (hn : 6 ≤ n) : pLarge n < 1 :=
  (pLarge_lt_qLarge hn).trans (qLarge_lt_one hn)

theorem pLarge_add_qLarge {n : ℕ} (hn : 6 ≤ n) :
    pLarge n + qLarge n = ((n : ℝ) - 1) / n := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [pLarge_def, qLarge_def]; field_simp [hnR]; ring

theorem pLarge_mul_qLarge {n : ℕ} (hn : 6 ≤ n) :
    pLarge n * qLarge n = 1 / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  set d : ℝ := (n : ℝ) ^ 2 - 6 * n + 1
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (zero_le_one.trans (disc_large_ge_one hn))
  rw [pLarge_def, qLarge_def]
  change ((n : ℝ) - 1 - Real.sqrt d) / (2 * n) * (((n : ℝ) - 1 + Real.sqrt d) / (2 * n)) =
    1 / (n : ℝ)
  have hnum : ((n : ℝ) - 1 - Real.sqrt d) * ((n : ℝ) - 1 + Real.sqrt d) = 4 * n := by
    calc ((n : ℝ) - 1 - Real.sqrt d) * ((n : ℝ) - 1 + Real.sqrt d)
        = ((n : ℝ) - 1) ^ 2 - Real.sqrt d ^ 2 := by ring
      _ = ((n : ℝ) - 1) ^ 2 - ((n : ℝ) ^ 2 - 6 * n + 1) := by rw [hsq]
      _ = 4 * n := by ring
  rw [div_mul_div_comm, hnum]; field_simp [hnR]; ring

theorem half_le_qLarge {n : ℕ} (hn : 6 ≤ n) : (1 : ℝ) / 2 ≤ qLarge n := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [qLarge_def, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_sqrt_disc_large hn]

theorem pLarge_le_third {n : ℕ} (hn : 6 ≤ n) : pLarge n ≤ 1 / 3 := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hq := half_le_qLarge hn
  have hqpos : 0 < qLarge n := by linarith
  have hmul : pLarge n * (n * qLarge n) = 1 := by
    calc pLarge n * (n * qLarge n) = (pLarge n * qLarge n) * n := by ring
      _ = (1 / (n : ℝ)) * n := by rw [pLarge_mul_qLarge hn]
      _ = 1 := one_div_mul_cancel hn0
  rw [show pLarge n = 1 / (n * qLarge n) by rw [eq_div_iff (mul_pos (by linarith) hqpos).ne', hmul]]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

theorem pLarge_sq_div_qLarge_le {n : ℕ} (hn : 6 ≤ n) :
    (pLarge n) ^ 2 / qLarge n ≤ 2 / 9 := by
  have hsq : (pLarge n) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [pLarge_pos hn, pLarge_le_third hn]
  exact (div_le_div₀ (by positivity) hsq (by positivity) (half_le_qLarge hn)).trans_eq
    (by norm_num)

theorem pLarge_div_qLarge_lt_one {n : ℕ} (hn : 6 ≤ n) :
    pLarge n / qLarge n < 1 :=
  (div_lt_one (qLarge_pos hn)).mpr (pLarge_lt_qLarge hn)

theorem inv_le_qLarge {n : ℕ} (hn : 6 ≤ n) : (n : ℝ)⁻¹ ≤ qLarge n := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  exact hinv.trans (half_le_qLarge hn)

/-! ### 2. Canonical Tetrahedra `F_k` (eq:largecoords) and First Child `U_k` -/

/-- Vertex tuple `(A_k, B_k, C_k, D_k)` for the `n ≥ 6` canonical tetrahedron `F_k`
(`eq:largecoords`). -/
@[expose] noncomputable def largeTetPoints (n k : ℕ) : Fin 4 → Vec3 :=
  ![mkVec3 0 0 ((n : ℝ)⁻¹ ^ k), mkVec3 0 0 0,
    mkVec3 (pLarge n * (qLarge n) ^ k) (qLarge n * (pLarge n) ^ k) 0,
    mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0]

theorem largeTetPoints_def (n k : ℕ) :
    largeTetPoints n k =
      ![mkVec3 0 0 ((n : ℝ)⁻¹ ^ k), mkVec3 0 0 0,
        mkVec3 (pLarge n * (qLarge n) ^ k) (qLarge n * (pLarge n) ^ k) 0,
        mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0] := rfl

@[simp, grind =] theorem largeTetPoints_zero (n k : ℕ) :
    largeTetPoints n k 0 = mkVec3 0 0 ((n : ℝ)⁻¹ ^ k) := rfl

@[simp, grind =] theorem largeTetPoints_one (n k : ℕ) :
    largeTetPoints n k 1 = mkVec3 0 0 0 := rfl

@[simp, grind =] theorem largeTetPoints_two (n k : ℕ) :
    largeTetPoints n k 2 =
      mkVec3 (pLarge n * (qLarge n) ^ k) (qLarge n * (pLarge n) ^ k) 0 := rfl

@[simp, grind =] theorem largeTetPoints_three (n k : ℕ) :
    largeTetPoints n k 3 = mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0 := rfl

private noncomputable def largePointsMatrix (n k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (largeTetPoints n k i.succ -ᵥ largeTetPoints n k 0) j

private lemma largePointsMatrix_det {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largePointsMatrix n k).det = (qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ (2 * k) := by
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [Matrix.det_fin_three]
  simp only [largePointsMatrix, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    hs2, largeTetPoints_zero, largeTetPoints_one, largeTetPoints_two,
    largeTetPoints_three, vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
  have hmul : pLarge n * qLarge n = (n : ℝ)⁻¹ := by simpa [one_div] using pLarge_mul_qLarge hn
  have hpq : (pLarge n) ^ k * (qLarge n) ^ k = (n : ℝ)⁻¹ ^ k := by rw [← mul_pow, hmul]
  calc
    (0 - 0) * (qLarge n * (pLarge n) ^ k - 0) * (0 - (n : ℝ)⁻¹ ^ k) -
      (0 - 0) * (0 - (n : ℝ)⁻¹ ^ k) * ((pLarge n) ^ k - 0) -
      (0 - 0) * (pLarge n * (qLarge n) ^ k - 0) * (0 - (n : ℝ)⁻¹ ^ k) +
      (0 - 0) * (0 - (n : ℝ)⁻¹ ^ k) * ((qLarge n) ^ k - 0) +
      (0 - (n : ℝ)⁻¹ ^ k) * (pLarge n * (qLarge n) ^ k - 0) * ((pLarge n) ^ k - 0) -
      (0 - (n : ℝ)⁻¹ ^ k) * (qLarge n * (pLarge n) ^ k - 0) * ((qLarge n) ^ k - 0)
      = (qLarge n - pLarge n) * ((n : ℝ)⁻¹ ^ k * ((pLarge n) ^ k * (qLarge n) ^ k)) := by ring
    _ = (qLarge n - pLarge n) * ((n : ℝ)⁻¹ ^ k * (n : ℝ)⁻¹ ^ k) := by rw [hpq]
    _ = (qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ (2 * k) := by rw [two_mul, pow_add]

private lemma linearIndependent_of_matrix_det_ne_zero {v : Fin 3 → Vec3}
    (hdet : (Matrix.of fun i j ↦ v i j).det ≠ 0) :
    LinearIndependent ℝ v := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ v i j
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hvm : Matrix.vecMul c M = 0 := by
    ext j
    simpa [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using
      congrArg (fun u : Vec3 ↦ u j) hc
  have hmul : Matrix.vecMul c (M * M.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvm, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
  exact (mul_eq_zero.mp (by simpa using congrFun hmul i)).resolve_left hdet

theorem affineIndependent_largeTetPoints {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    AffineIndependent ℝ (largeTetPoints n k) := by
  have hdet_ne : (largePointsMatrix n k).det ≠ 0 := by
    rw [largePointsMatrix_det hn k]
    have hqp : 0 < qLarge n - pLarge n := sub_pos.mpr (pLarge_lt_qLarge hn)
    positivity
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ ⟨x.1.val - 1, by have := x.1.isLt; have := x.2; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun ⟨x, hx⟩ ↦ by ext; fin_cases x <;> simp at hx ⊢ }
  rw [← linearIndependent_equiv e]
  exact linearIndependent_of_matrix_det_ne_zero hdet_ne

/-- The canonical `n ≥ 6` counterexample tetrahedron `F_k` (`eq:largecoords`). -/
@[expose] noncomputable def largeTet (n : ℕ) (hn : 6 ≤ n) (k : ℕ) : Tet where
  points := largeTetPoints n k
  independent := affineIndependent_largeTetPoints hn k

theorem largeTet_def (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    largeTet n hn k = ⟨largeTetPoints n k, affineIndependent_largeTetPoints hn k⟩ := rfl

@[simp, grind =] theorem largeTet_points (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    (largeTet n hn k).points = largeTetPoints n k := rfl

theorem tetEdgeMatrix_largeTet_det {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (tetEdgeMatrix (largeTet n hn k)).det = (qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ (2 * k) :=
  largePointsMatrix_det hn k

theorem largeTet_volume {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largeTet n hn k).volume = (qLarge n - pLarge n) / 6 * (n : ℝ)⁻¹ ^ (2 * k) := by
  rw [tetVolume_eq_abs_det_div_six, tetEdgeMatrix_largeTet_det hn k]
  have hqp : 0 ≤ qLarge n - pLarge n := sub_nonneg.mpr (pLarge_lt_qLarge hn).le
  rw [abs_of_nonneg (by positivity)]; ring

private lemma largeTet_mem_tetEdges_AD (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    s(largeTetPoints n k 0, largeTetPoints n k 3) ∈ tetEdges (largeTet n hn k) :=
  mem_tetEdges_of_ne (T := largeTet n hn k) (by decide : (0 : Fin 4) ≠ 3)

/-- The intermediate child `U_k` obtained by subdividing edge `A_k D_k` of `F_k` into `n`
parts and retaining the child adjacent to `D_k`. -/
noncomputable def largeIntermediateTet (n : ℕ) (hn : 6 ≤ n) (k : ℕ) : Tet :=
  edgeNSectionChild (largeTet n hn k) n (by omega)
    (largeTetPoints n k 0) (largeTetPoints n k 3)
    (largeTet_mem_tetEdges_AD n hn k) ⟨n - 1, by omega⟩

theorem largeIntermediateTet_def (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    largeIntermediateTet n hn k =
      edgeNSectionChild (largeTet n hn k) n (by omega)
        (largeTetPoints n k 0) (largeTetPoints n k 3)
        (mem_tetEdges_of_ne (T := largeTet n hn k) (by decide : (0 : Fin 4) ≠ 3))
        ⟨n - 1, by omega⟩ := by
  rw [largeIntermediateTet]

@[simp] theorem largeIntermediateTet_points_zero (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).points 0 =
      subdivPoint (largeTetPoints n k 0) (largeTetPoints n k 3) n (n - 1) := by
  simp [largeIntermediateTet]

@[simp] theorem largeIntermediateTet_points_one (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).points 1 = largeTetPoints n k 3 := by
  have hsub : (n - 1 : ℕ) + 1 = n := by omega
  simp [largeIntermediateTet, hsub, subdivPoint_self _ _ (by omega : n ≠ 0)]

private lemma largeIntermediateTet_otherVertices {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    otherVertex0 (largeTet n hn k) (largeTet_mem_tetEdges_AD n hn k) =
      largeTetPoints n k 1 ∧
    otherVertex1 (largeTet n hn k) (largeTet_mem_tetEdges_AD n hn k) =
      largeTetPoints n k 2 := by
  have hinj := (largeTet n hn k).independent.injective
  exact otherVertices_eq_of_lt (largeTet_mem_tetEdges_AD n hn k) (by decide : (1 : Fin 4) < 2)
    (hinj.ne (by decide : (1 : Fin 4) ≠ 0)) (hinj.ne (by decide : (1 : Fin 4) ≠ 3))
    (hinj.ne (by decide : (2 : Fin 4) ≠ 0)) (hinj.ne (by decide : (2 : Fin 4) ≠ 3))

@[simp] theorem largeIntermediateTet_points_two (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).points 2 = largeTetPoints n k 1 := by
  rw [largeIntermediateTet, edgeNSectionChild_points_two]
  exact (largeIntermediateTet_otherVertices hn k).1

@[simp] theorem largeIntermediateTet_points_three (n : ℕ) (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).points 3 = largeTetPoints n k 2 := by
  rw [largeIntermediateTet, edgeNSectionChild_points_three]
  exact (largeIntermediateTet_otherVertices hn k).2

theorem largeIntermediateTet_points_zero_eq {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).points 0 =
      mkVec3 (((n : ℝ) - 1) / n * (qLarge n) ^ k)
        (((n : ℝ) - 1) / n * (pLarge n) ^ k) ((n : ℝ)⁻¹ ^ (k + 1)) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [largeIntermediateTet_points_zero, subdivPoint_eq_add, hn1, largeTetPoints_zero,
    largeTetPoints_three, mkVec3_smul, mkVec3_smul, mkVec3_add]
  apply vec3_ext
  · simp
  · simp
  · simp only [mkVec3_two, mul_zero, add_zero, pow_succ]
    field_simp [hnR]; ring

/-! ### 3. Edge Comparisons and Unique Longest Edges (Section 5.1) -/

theorem largeTet_dist_sq_AB (n k : ℕ) :
    dist (largeTetPoints n k 0) (largeTetPoints n k 1) ^ 2 = (n : ℝ)⁻¹ ^ (2 * k) := by
  simp only [largeTetPoints_zero, largeTetPoints_one, dist_sq_mkVec3]
  rw [sub_zero, sub_zero, ← pow_mul, mul_comm k 2]; ring

theorem largeTet_dist_sq_BC (n k : ℕ) :
    dist (largeTetPoints n k 1) (largeTetPoints n k 2) ^ 2 =
      (pLarge n) ^ 2 * (qLarge n) ^ (2 * k) + (qLarge n) ^ 2 * (pLarge n) ^ (2 * k) := by
  simp only [largeTetPoints_one, largeTetPoints_two, dist_sq_mkVec3]
  rw [mul_comm 2 k, pow_mul, pow_mul]; ring

theorem largeTet_dist_sq_BD (n k : ℕ) :
    dist (largeTetPoints n k 1) (largeTetPoints n k 3) ^ 2 =
      (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) := by
  simp only [largeTetPoints_one, largeTetPoints_three, dist_sq_mkVec3]
  rw [mul_comm 2 k, pow_mul, pow_mul]; ring

theorem largeTet_dist_sq_CD (n k : ℕ) :
    dist (largeTetPoints n k 2) (largeTetPoints n k 3) ^ 2 =
      (1 - pLarge n) ^ 2 * (qLarge n) ^ (2 * k) +
        (1 - qLarge n) ^ 2 * (pLarge n) ^ (2 * k) := by
  simp only [largeTetPoints_two, largeTetPoints_three, dist_sq_mkVec3]
  rw [mul_comm 2 k, pow_mul, pow_mul]; ring

theorem largeTet_dist_sq_AC (n k : ℕ) :
    dist (largeTetPoints n k 0) (largeTetPoints n k 2) ^ 2 =
      (pLarge n) ^ 2 * (qLarge n) ^ (2 * k) + (qLarge n) ^ 2 * (pLarge n) ^ (2 * k) +
        (n : ℝ)⁻¹ ^ (2 * k) := by
  simp only [largeTetPoints_zero, largeTetPoints_two, dist_sq_mkVec3]
  have h1 : (qLarge n ^ k) ^ 2 = qLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : (pLarge n ^ k) ^ 2 = pLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h3 : ((n : ℝ)⁻¹ ^ k) ^ 2 = (n : ℝ)⁻¹ ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [← h1, ← h2, ← h3]; ring

theorem largeTet_dist_sq_AD (n k : ℕ) :
    dist (largeTetPoints n k 0) (largeTetPoints n k 3) ^ 2 =
      (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) + (n : ℝ)⁻¹ ^ (2 * k) := by
  simp only [largeTetPoints_zero, largeTetPoints_three, dist_sq_mkVec3]
  have h1 : (qLarge n ^ k) ^ 2 = qLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : (pLarge n ^ k) ^ 2 = pLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h3 : ((n : ℝ)⁻¹ ^ k) ^ 2 = (n : ℝ)⁻¹ ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [← h1, ← h2, ← h3]; ring

private lemma dist_lt_of_sq_lt {u₁ v₁ u₂ v₂ : Vec3}
    (h : dist u₁ v₁ ^ 2 < dist u₂ v₂ ^ 2) : dist u₁ v₁ < dist u₂ v₂ :=
  (sq_lt_sq₀ dist_nonneg dist_nonneg).mp h

private lemma largeTet_dist_sq_BC_lt_BD {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    dist (largeTetPoints n k 1) (largeTetPoints n k 2) ^ 2 <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) ^ 2 := by
  rw [largeTet_dist_sq_BC, largeTet_dist_sq_BD]
  have hp2 : (pLarge n) ^ 2 < 1 := by nlinarith [pLarge_pos hn, pLarge_lt_one hn]
  have hq2 : (qLarge n) ^ 2 < 1 := by nlinarith [qLarge_pos hn, qLarge_lt_one hn]
  have h1 := mul_lt_mul_of_pos_right hp2 (pow_pos (qLarge_pos hn) (2 * k))
  have h2 := mul_lt_mul_of_pos_right hq2 (pow_pos (pLarge_pos hn) (2 * k))
  linarith

private lemma largeTet_dist_sq_CD_lt_BD {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    dist (largeTetPoints n k 2) (largeTetPoints n k 3) ^ 2 <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) ^ 2 := by
  rw [largeTet_dist_sq_CD, largeTet_dist_sq_BD]
  have h1p2 : (1 - pLarge n) ^ 2 < 1 := by nlinarith [pLarge_pos hn, pLarge_lt_one hn]
  have h1q2 : (1 - qLarge n) ^ 2 < 1 := by nlinarith [qLarge_pos hn, qLarge_lt_one hn]
  have h1 := mul_lt_mul_of_pos_right h1p2 (pow_pos (qLarge_pos hn) (2 * k))
  have h2 := mul_lt_mul_of_pos_right h1q2 (pow_pos (pLarge_pos hn) (2 * k))
  linarith

theorem largeTet_isUniqueLongestEdge_AD {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    IsUniqueLongestEdge (largeTet n hn k)
      s(largeTetPoints n k 0, largeTetPoints n k 3) := by
  refine isUniqueLongestEdge_of_lt (largeTet_mem_tetEdges_AD n hn k) ?_
  have hX : 0 < (qLarge n) ^ (2 * k) := pow_pos (qLarge_pos hn) _
  have hY : 0 < (pLarge n) ^ (2 * k) := pow_pos (pLarge_pos hn) _
  have hH : 0 < (n : ℝ)⁻¹ ^ (2 * k) := by positivity
  have hBC_BD := largeTet_dist_sq_BC_lt_BD hn k
  have hCD_BD := largeTet_dist_sq_CD_lt_BD hn k
  have hAB : dist (largeTetPoints n k 0) (largeTetPoints n k 1) <
      dist (largeTetPoints n k 0) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt (by rw [largeTet_dist_sq_AB, largeTet_dist_sq_AD]; linarith)
  have hAC : dist (largeTetPoints n k 0) (largeTetPoints n k 2) <
      dist (largeTetPoints n k 0) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt (by
      rw [largeTet_dist_sq_AC, largeTet_dist_sq_AD]
      rw [largeTet_dist_sq_BC, largeTet_dist_sq_BD] at hBC_BD; linarith)
  have hBC : dist (largeTetPoints n k 1) (largeTetPoints n k 2) <
      dist (largeTetPoints n k 0) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt (by
      rw [largeTet_dist_sq_AD]; rw [largeTet_dist_sq_BD] at hBC_BD; linarith)
  have hBD : dist (largeTetPoints n k 1) (largeTetPoints n k 3) <
      dist (largeTetPoints n k 0) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt (by rw [largeTet_dist_sq_BD, largeTet_dist_sq_AD]; linarith)
  have hCD : dist (largeTetPoints n k 2) (largeTetPoints n k 3) <
      dist (largeTetPoints n k 0) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt (by
      rw [largeTet_dist_sq_AD]; rw [largeTet_dist_sq_BD] at hCD_BD; linarith)
  intro e' he' hne
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he'
  fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap, dist_comm]

theorem largeTet_maxEdgeLength {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largeTet n hn k).maxEdgeLength =
      Real.sqrt ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) + (n : ℝ)⁻¹ ^ (2 * k)) := by
  have huniq := largeTet_isUniqueLongestEdge_AD hn k
  rw [← huniq.1.2, edgeLength_mk, ← Real.sqrt_sq dist_nonneg, largeTet_dist_sq_AD]

theorem pow_qLarge_le_largeTet_maxEdgeLength {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (qLarge n) ^ k ≤ (largeTet n hn k).maxEdgeLength := by
  have hq : 0 ≤ (qLarge n) ^ k := pow_nonneg (qLarge_pos hn).le k
  have hsq : ((qLarge n) ^ k) ^ 2 = (qLarge n) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [largeTet_maxEdgeLength hn k, ← Real.sqrt_sq hq, hsq]
  exact Real.sqrt_le_sqrt (by
    linarith [pow_nonneg (pLarge_pos hn).le (2 * k),
      (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ (2 * k))])

private lemma inv_pow_succ_sq (n k : ℕ) :
    ((n : ℝ)⁻¹ ^ (k + 1)) ^ 2 = (n : ℝ)⁻¹ ^ (2 * k) / (n : ℝ) ^ 2 := by
  have h2 : ((n : ℝ)⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := inv_pow (n : ℝ) 2
  rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, h2, div_eq_mul_inv]

theorem largeIntermediateTet_dist_sq_MB {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 2) ^ 2 =
      (((n : ℝ) - 1) / n) ^ 2 * ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) +
        (n : ℝ)⁻¹ ^ (2 * k) / (n : ℝ) ^ 2 := by
  rw [largeIntermediateTet_points_zero_eq hn k, largeIntermediateTet_points_two,
    largeTetPoints_one, dist_sq_mkVec3]
  have h1 : (qLarge n ^ k) ^ 2 = qLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : (pLarge n ^ k) ^ 2 = pLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [sub_zero, sub_zero, sub_zero, inv_pow_succ_sq, ← h1, ← h2]; ring

theorem largeIntermediateTet_dist_sq_MC {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 3) ^ 2 =
      (qLarge n) ^ 2 * (qLarge n) ^ (2 * k) + (pLarge n) ^ 2 * (pLarge n) ^ (2 * k) +
        (n : ℝ)⁻¹ ^ (2 * k) / (n : ℝ) ^ 2 := by
  rw [largeIntermediateTet_points_zero_eq hn k, largeIntermediateTet_points_three,
    largeTetPoints_two, dist_sq_mkVec3]
  have hpq := pLarge_add_qLarge hn
  have htp : ((n : ℝ) - 1) / n - pLarge n = qLarge n := by linarith
  have htq : ((n : ℝ) - 1) / n - qLarge n = pLarge n := by linarith
  have h1 : (qLarge n ^ k) ^ 2 = qLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : (pLarge n ^ k) ^ 2 = pLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [sub_zero, ← sub_mul, ← sub_mul, htp, htq, mul_pow, mul_pow, inv_pow_succ_sq, h1, h2]

theorem largeIntermediateTet_dist_sq_MD {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 1) ^ 2 =
      ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) + (n : ℝ)⁻¹ ^ (2 * k)) / (n : ℝ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [largeIntermediateTet_points_zero_eq hn k, largeIntermediateTet_points_one,
    largeTetPoints_three, dist_sq_mkVec3]
  have hsub : ((n : ℝ) - 1) / n - 1 = -(1 / (n : ℝ)) := by field_simp [hnR]; ring
  have hx : ((n : ℝ) - 1) / n * qLarge n ^ k - qLarge n ^ k = -(qLarge n ^ k / n) := by
    calc ((n : ℝ) - 1) / n * qLarge n ^ k - qLarge n ^ k
        = (((n : ℝ) - 1) / n - 1) * qLarge n ^ k := by ring
      _ = -(1 / (n : ℝ)) * qLarge n ^ k := by rw [hsub]
      _ = -(qLarge n ^ k / n) := by ring
  have hy : ((n : ℝ) - 1) / n * pLarge n ^ k - pLarge n ^ k = -(pLarge n ^ k / n) := by
    calc ((n : ℝ) - 1) / n * pLarge n ^ k - pLarge n ^ k
        = (((n : ℝ) - 1) / n - 1) * pLarge n ^ k := by ring
      _ = -(1 / (n : ℝ)) * pLarge n ^ k := by rw [hsub]
      _ = -(pLarge n ^ k / n) := by ring
  have h1 : (qLarge n ^ k) ^ 2 = qLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have h2 : (pLarge n ^ k) ^ 2 = pLarge n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [sub_zero, hx, hy, neg_sq, neg_sq, div_pow, div_pow, inv_pow_succ_sq, h1, h2]; ring

theorem largeIntermediateTet_isUniqueLongestEdge_BD {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    IsUniqueLongestEdge (largeIntermediateTet n hn k)
      s(largeTetPoints n k 1, largeTetPoints n k 3) := by
  have hBD_mem : s(largeTetPoints n k 1, largeTetPoints n k 3) ∈
      tetEdges (largeIntermediateTet n hn k) := by
    rw [← largeIntermediateTet_points_two n hn k, ← largeIntermediateTet_points_one n hn k]
    exact mem_tetEdges_of_ne (by decide)
  refine isUniqueLongestEdge_of_lt hBD_mem ?_
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 := pLarge_pos hn
  have hq0 := qLarge_pos hn
  have hX : 0 < (qLarge n) ^ (2 * k) := pow_pos hq0 _
  have hY : 0 < (pLarge n) ^ (2 * k) := pow_pos hp0 _
  have hH_le_X : (n : ℝ)⁻¹ ^ (2 * k) ≤ (qLarge n) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) (inv_le_qLarge hn) _
  have hL : 0 < (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) := by linarith
  have hH_le_L : (n : ℝ)⁻¹ ^ (2 * k) ≤ (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) := by
    linarith
  have ht_bound : (((n : ℝ) - 1) / n) ^ 2 + 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_pow, ← add_div, div_lt_one (by positivity)]; nlinarith
  have hMB_lt :
      (((n : ℝ) - 1) / n) ^ 2 * ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) +
        (n : ℝ)⁻¹ ^ (2 * k) / (n : ℝ) ^ 2 <
      (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k) := by
    have hdiv : (n : ℝ)⁻¹ ^ (2 * k) / (n : ℝ) ^ 2 ≤
        ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hH_le_L (by positivity)
    have hlin :
        (((n : ℝ) - 1) / n) ^ 2 * ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) +
          ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) / (n : ℝ) ^ 2 =
        ((((n : ℝ) - 1) / n) ^ 2 + 1 / (n : ℝ) ^ 2) *
          ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) := by ring
    have hmul_lt := mul_lt_mul_of_pos_right ht_bound hL
    linarith
  have hMB : dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 2) <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) :=
    dist_lt_of_sq_lt
      (by rw [largeIntermediateTet_dist_sq_MB hn k, largeTet_dist_sq_BD]; exact hMB_lt)
  have hMC : dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 3) <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) := by
    refine dist_lt_of_sq_lt ?_
    rw [largeIntermediateTet_dist_sq_MC hn k, largeTet_dist_sq_BD]
    have hpt : (pLarge n) ^ 2 < (((n : ℝ) - 1) / n) ^ 2 := by
      have hlt : pLarge n < ((n : ℝ) - 1) / n := by
        linarith [pLarge_add_qLarge hn, qLarge_pos hn]
      nlinarith
    have hqt : (qLarge n) ^ 2 < (((n : ℝ) - 1) / n) ^ 2 := by
      have hlt : qLarge n < ((n : ℝ) - 1) / n := by
        linarith [pLarge_add_qLarge hn, pLarge_pos hn]
      nlinarith
    have h1 := mul_lt_mul_of_pos_right hqt hX
    have h2 := mul_lt_mul_of_pos_right hpt hY
    linarith
  have hMD : dist ((largeIntermediateTet n hn k).points 0)
      ((largeIntermediateTet n hn k).points 1) <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) := by
    refine dist_lt_of_sq_lt ?_
    rw [largeIntermediateTet_dist_sq_MD hn k, largeTet_dist_sq_BD, div_lt_iff₀ (by positivity)]
    have hn2 : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul_ge := mul_le_mul_of_nonneg_left hn2 hL.le
    linarith
  have hBC : dist ((largeIntermediateTet n hn k).points 2)
      ((largeIntermediateTet n hn k).points 3) <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) := by
    rw [largeIntermediateTet_points_two, largeIntermediateTet_points_three]
    exact dist_lt_of_sq_lt (largeTet_dist_sq_BC_lt_BD hn k)
  have hCD : dist ((largeIntermediateTet n hn k).points 3)
      ((largeIntermediateTet n hn k).points 1) <
      dist (largeTetPoints n k 1) (largeTetPoints n k 3) := by
    rw [largeIntermediateTet_points_three, largeIntermediateTet_points_one]
    exact dist_lt_of_sq_lt (largeTet_dist_sq_CD_lt_BD hn k)
  intro e' he' hne
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he'
  fin_cases i <;> fin_cases j <;>
    simp_all [largeIntermediateTet_points_one, largeIntermediateTet_points_two,
      largeIntermediateTet_points_three, Sym2.eq_swap, dist_comm]

theorem largeIntermediateTet_maxEdgeLength {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largeIntermediateTet n hn k).maxEdgeLength =
      Real.sqrt ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)) := by
  have huniq := largeIntermediateTet_isUniqueLongestEdge_BD hn k
  rw [← huniq.1.2, edgeLength_mk, ← Real.sqrt_sq dist_nonneg, largeTet_dist_sq_BD]

/-! ### 4. Two-Step Congruence Cycle (eq:largecycle) and Unique-LE Branch -/

private noncomputable def rotZPiLinear : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun v := mkVec3 (-v 0) (-v 1) (v 2)
  invFun v := mkVec3 (-v 0) (-v 1) (v 2)
  map_add' u v := by apply vec3_ext <;> simp <;> ring
  map_smul' c v := by apply vec3_ext <;> simp
  left_inv v := by apply vec3_ext <;> simp
  right_inv v := by apply vec3_ext <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Rotation by `π` about the vertical `z`-axis, sending `(x, y, z) ↦ (-x, -y, z)`. -/
noncomputable def rotZPi : Vec3 ≃ᵃⁱ[ℝ] Vec3 :=
  rotZPiLinear.toAffineIsometryEquiv

@[simp] theorem rotZPi_apply (x y z : ℝ) :
    rotZPi (mkVec3 x y z) = mkVec3 (-x) (-y) z := by
  apply vec3_ext <;> simp [rotZPi, rotZPiLinear]

/-- Two-step affine isometry combining translation by `-N` and `rotZPi`. -/
noncomputable def largeTwoStepEquiv (n k : ℕ) : Vec3 ≃ᵃⁱ[ℝ] Vec3 :=
  (AffineIsometryEquiv.constVAdd ℝ Vec3
    (-subdivPoint (largeTetPoints n k 1) (largeTetPoints n k 3) n (n - 1))).trans rotZPi

theorem largeTwoStepEquiv_apply (n k : ℕ) (x : Vec3) :
    largeTwoStepEquiv n k x =
      rotZPi (x - subdivPoint (largeTetPoints n k 1) (largeTetPoints n k 3) n (n - 1)) := by
  simp [largeTwoStepEquiv, neg_add_eq_sub]

/-- Exact two-step congruence cycle `F_k → U_k → F_{k+1}` (`eq:largecycle`). -/
theorem largeTet_twoStep_congruence {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    let U := largeIntermediateTet n hn k
    let hBD : s(largeTetPoints n k 1, largeTetPoints n k 3) ∈ tetEdges U :=
      (largeIntermediateTet_isUniqueLongestEdge_BD hn k).1.1
    let V := edgeNSectionChild U n (by omega)
      (largeTetPoints n k 1) (largeTetPoints n k 3) hBD ⟨n - 2, by omega⟩
    mapTet (V.reindex (Equiv.swap 0 2)) (largeTwoStepEquiv n k) = largeTet n hn (k + 1) := by
  intro U hBD V
  rcases twoStepStencil_map (n := n) (by omega) ((n : ℝ)⁻¹ ^ k)
    (pLarge n * (qLarge n) ^ k) (qLarge n * (pLarge n) ^ k) ((qLarge n) ^ k) ((pLarge n) ^ k)
    with ⟨hM, hN, hP, hC⟩
  have hV_other :
      otherVertex0 U hBD = U.points 0 ∧ otherVertex1 U hBD = U.points 3 := by
    refine otherVertices_eq_of_lt hBD (by decide : (0 : Fin 4) < 3) ?_ ?_ ?_ ?_
    · rw [← largeIntermediateTet_points_two n hn k]; exact U.independent.injective.ne (by decide)
    · rw [← largeIntermediateTet_points_one n hn k]; exact U.independent.injective.ne (by decide)
    · rw [← largeIntermediateTet_points_two n hn k]; exact U.independent.injective.ne (by decide)
    · rw [← largeIntermediateTet_points_one n hn k]; exact U.independent.injective.ne (by decide)
  have hmul : pLarge n * qLarge n = 1 / (n : ℝ) := pLarge_mul_qLarge hn
  have hadd : pLarge n + qLarge n = ((n : ℝ) - 1) / n := pLarge_add_qLarge hn
  apply Affine.Simplex.ext
  intro i
  fin_cases i
  · change largeTwoStepEquiv n k (V.points 2) = largeTetPoints n (k + 1) 0
    rw [largeTwoStepEquiv_apply, edgeNSectionChild_points_two, hV_other.1,
      largeIntermediateTet_points_zero]
    change rotZPi (subdivPoint (mkVec3 0 0 ((n : ℝ)⁻¹ ^ k))
        (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 1) -
      subdivPoint (mkVec3 0 0 0) (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 1)) = _
    rw [hM, rotZPi_apply, neg_zero, largeTetPoints_zero, pow_succ, div_eq_mul_inv]
  · change largeTwoStepEquiv n k (V.points 1) = largeTetPoints n (k + 1) 1
    rw [largeTwoStepEquiv_apply, edgeNSectionChild_points_one]
    have hn21 : (n - 2 : ℕ) + 1 = n - 1 := by omega
    change rotZPi (subdivPoint (mkVec3 0 0 0) (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n
        ((n - 2 : ℕ) + 1) -
      subdivPoint (mkVec3 0 0 0) (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 1)) = _
    rw [hn21, hN, rotZPi_apply, neg_zero, largeTetPoints_one]
  · change largeTwoStepEquiv n k (V.points 0) = largeTetPoints n (k + 1) 2
    rw [largeTwoStepEquiv_apply, edgeNSectionChild_points_zero]
    change rotZPi (subdivPoint (mkVec3 0 0 0)
        (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 2) -
      subdivPoint (mkVec3 0 0 0) (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 1)) = _
    rw [hP, mkVec3_smul, rotZPi_apply, mul_zero, largeTetPoints_two]
    apply vec3_ext <;> simp only [mkVec3_zero, mkVec3_one, mkVec3_two, pow_succ]
    · calc -(-((1 : ℝ) / n) * (qLarge n) ^ k)
          = (1 / (n : ℝ)) * (qLarge n) ^ k := by ring
        _ = (pLarge n * qLarge n) * (qLarge n) ^ k := by rw [hmul]
        _ = pLarge n * ((qLarge n) ^ k * qLarge n) := by ring
    · calc -(-((1 : ℝ) / n) * (pLarge n) ^ k)
          = (1 / (n : ℝ)) * (pLarge n) ^ k := by ring
        _ = (pLarge n * qLarge n) * (pLarge n) ^ k := by rw [hmul]
        _ = qLarge n * ((pLarge n) ^ k * pLarge n) := by ring
  · change largeTwoStepEquiv n k (V.points 3) = largeTetPoints n (k + 1) 3
    rw [largeTwoStepEquiv_apply, edgeNSectionChild_points_three, hV_other.2,
      largeIntermediateTet_points_three]
    change rotZPi (mkVec3 (pLarge n * (qLarge n) ^ k) (qLarge n * (pLarge n) ^ k) 0 -
      subdivPoint (mkVec3 0 0 0) (mkVec3 ((qLarge n) ^ k) ((pLarge n) ^ k) 0) n (n - 1)) = _
    rw [hC, mkVec3_smul, mkVec3_sub, mul_zero, sub_zero, rotZPi_apply, largeTetPoints_three]
    have htp : ((n : ℝ) - 1) / n - pLarge n = qLarge n := by linarith
    have htq : ((n : ℝ) - 1) / n - qLarge n = pLarge n := by linarith
    apply vec3_ext <;> simp only [mkVec3_zero, mkVec3_one, mkVec3_two, pow_succ]
    · calc -(pLarge n * (qLarge n) ^ k - ((n : ℝ) - 1) / n * (qLarge n) ^ k)
          = (((n : ℝ) - 1) / n - pLarge n) * (qLarge n) ^ k := by ring
        _ = (qLarge n) ^ k * qLarge n := by rw [htp, mul_comm]
    · calc -(qLarge n * (pLarge n) ^ k - ((n : ℝ) - 1) / n * (pLarge n) ^ k)
          = (((n : ℝ) - 1) / n - qLarge n) * (pLarge n) ^ k := by ring
        _ = (pLarge n) ^ k * pLarge n := by rw [htq, mul_comm]

private lemma largeTet_isUniqueLEChild_intermediate {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    IsUniqueLEChild n (by omega) (largeTet n hn k) (largeIntermediateTet n hn k) :=
  ⟨largeTetPoints n k 0, largeTetPoints n k 3,
    largeTet_mem_tetEdges_AD n hn k,
    largeTet_isUniqueLongestEdge_AD hn k,
    mem_edgeNSection_iff.mpr ⟨⟨n - 1, by omega⟩, rfl⟩⟩

private lemma largeIntermediateTet_isUniqueLEChild_next {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    IsUniqueLEChild n (by omega) (largeIntermediateTet n hn k)
      ((mapTet (largeTet n hn (k + 1)) (largeTwoStepEquiv n k).symm).reindex
        (Equiv.swap 0 2)) := by
  let hBD : s(largeTetPoints n k 1, largeTetPoints n k 3) ∈
      tetEdges (largeIntermediateTet n hn k) :=
    (largeIntermediateTet_isUniqueLongestEdge_BD hn k).1.1
  let V := edgeNSectionChild (largeIntermediateTet n hn k) n (by omega)
    (largeTetPoints n k 1) (largeTetPoints n k 3) hBD ⟨n - 2, by omega⟩
  have hV_child : IsUniqueLEChild n (by omega) (largeIntermediateTet n hn k) V :=
    ⟨largeTetPoints n k 1, largeTetPoints n k 3, hBD,
      largeIntermediateTet_isUniqueLongestEdge_BD hn k,
      mem_edgeNSection_iff.mpr ⟨⟨n - 2, by omega⟩, rfl⟩⟩
  have hcong := largeTet_twoStep_congruence hn k
  have hV_eq :
      V = (mapTet (largeTet n hn (k + 1)) (largeTwoStepEquiv n k).symm).reindex
        (Equiv.swap 0 2) := by
    apply Affine.Simplex.ext
    intro i
    have hpt := congrFun (congrArg Affine.Simplex.points hcong) (Equiv.swap (0 : Fin 4) 2 i)
    simp only [mapTet_points, Affine.Simplex.reindex_points, Function.comp_apply,
      Equiv.symm_swap, Equiv.swap_apply_self] at hpt ⊢
    rw [← hpt, AffineIsometryEquiv.symm_apply_apply]
  exact hV_eq ▸ hV_child

private noncomputable def largeEvenStep (n : ℕ) (hn : 6 ≤ n) :
    ℕ → (Vec3 ≃ᵃⁱ[ℝ] Vec3) × (Fin 4 ≃ Fin 4)
  | 0 => (AffineIsometryEquiv.refl ℝ Vec3, Equiv.refl (Fin 4))
  | k + 1 =>
    let prev := largeEvenStep n hn k
    let τ₁ := (isUniqueLEChild_reindex_exists prev.2
      (isUniqueLEChild_mapTet prev.1 (largeTet_isUniqueLEChild_intermediate hn k))).choose
    let τ₂ := (isUniqueLEChild_reindex_exists τ₁
      (isUniqueLEChild_mapTet prev.1 (largeIntermediateTet_isUniqueLEChild_next hn k))).choose
    ((largeTwoStepEquiv n k).symm.trans prev.1, (Equiv.swap (0 : Fin 4) 2).trans τ₂)

private noncomputable def largeOddEquiv (n : ℕ) (hn : 6 ≤ n) (k : ℕ) : Fin 4 ≃ Fin 4 :=
  let prev := largeEvenStep n hn k
  (isUniqueLEChild_reindex_exists prev.2
    (isUniqueLEChild_mapTet prev.1 (largeTet_isUniqueLEChild_intermediate hn k))).choose

/-- Concrete infinite unique-longest-edge `n`-section descendant sequence starting at
`largeTet n hn 0` for `n ≥ 6`. -/
noncomputable def largeDescendantSeq (n : ℕ) (hn : 6 ≤ n) (m : ℕ) : Tet :=
  if m % 2 = 0 then
    let p := largeEvenStep n hn (m / 2)
    (mapTet (largeTet n hn (m / 2)) p.1).reindex p.2
  else
    let p := largeEvenStep n hn (m / 2)
    (mapTet (largeIntermediateTet n hn (m / 2)) p.1).reindex (largeOddEquiv n hn (m / 2))

theorem largeDescendantSeq_zero {n : ℕ} (hn : 6 ≤ n) :
    largeDescendantSeq n hn 0 = largeTet n hn 0 := by
  ext i; simp [largeDescendantSeq, largeEvenStep]

theorem largeDescendantSeq_even_congr {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    ∃ f : Vec3 ≃ᵃⁱ[ℝ] Vec3, ∃ σ : Fin 4 ≃ Fin 4,
      largeDescendantSeq n hn (2 * k) = (mapTet (largeTet n hn k) f).reindex σ := by
  refine ⟨(largeEvenStep n hn k).1, (largeEvenStep n hn k).2, ?_⟩
  simp [largeDescendantSeq, Nat.mul_div_right k (by decide : 0 < 2)]

theorem largeDescendantSeq_odd_congr {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    ∃ f : Vec3 ≃ᵃⁱ[ℝ] Vec3, ∃ σ : Fin 4 ≃ Fin 4,
      largeDescendantSeq n hn (2 * k + 1) =
        (mapTet (largeIntermediateTet n hn k) f).reindex σ := by
  refine ⟨(largeEvenStep n hn k).1, largeOddEquiv n hn k, ?_⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [largeDescendantSeq, hdiv]

theorem largeDescendantSeq_isUniqueLE {n : ℕ} (hn : 6 ≤ n) :
    IsUniqueLEDescendantSeq n (by omega) (largeDescendantSeq n hn) := by
  intro m
  by_cases hm : m % 2 = 0
  · let k := m / 2
    have hm1 : (m + 1) % 2 ≠ 0 := by omega
    have hd1 : (m + 1) / 2 = k := by omega
    have hstep := (isUniqueLEChild_reindex_exists (largeEvenStep n hn k).2
      (isUniqueLEChild_mapTet (largeEvenStep n hn k).1
        (largeTet_isUniqueLEChild_intermediate hn k))).choose_spec
    simpa [largeDescendantSeq, hm, hm1, hd1, k, largeOddEquiv] using hstep
  · let k := m / 2
    have hm1 : (m + 1) % 2 = 0 := by omega
    have hd1 : (m + 1) / 2 = k + 1 := by omega
    let prev := largeEvenStep n hn k
    let τ₁ := largeOddEquiv n hn k
    let hspec := isUniqueLEChild_reindex_exists τ₁
      (isUniqueLEChild_mapTet prev.1 (largeIntermediateTet_isUniqueLEChild_next hn k))
    have hstep := hspec.choose_spec
    let τ₂ := hspec.choose
    have heq_next :
        (mapTet ((mapTet (largeTet n hn (k + 1)) (largeTwoStepEquiv n k).symm).reindex
          (Equiv.swap 0 2)) prev.1).reindex τ₂ =
        (mapTet (largeTet n hn (k + 1)) (largeEvenStep n hn (k + 1)).1).reindex
          (largeEvenStep n hn (k + 1)).2 := by ext i; rfl
    change IsUniqueLEChild n _ _ ((mapTet _ _).reindex τ₂) at hstep
    rw [heq_next] at hstep
    simpa [largeDescendantSeq, hm, hm1, hd1, k, prev, τ₁] using hstep

/-! ### 5. Normalized Volume, Base Planar Angles, Edge Ratio, and Failures -/

theorem largeTet_normalizedVolume_le {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    normalizedVolume (largeTet n hn k) ≤
      (qLarge n - pLarge n) / 6 * ((pLarge n) ^ 2 / qLarge n) ^ k := by
  rw [normalizedVolume_def, largeTet_volume hn k]
  have hq0 := qLarge_pos hn
  have hqp : 0 ≤ (qLarge n - pLarge n) / 6 :=
    div_nonneg (sub_nonneg.mpr (pLarge_lt_qLarge hn).le) (by norm_num)
  have hmax : (qLarge n) ^ (3 * k) ≤ (largeTet n hn k).maxEdgeLength ^ 3 := by
    rw [mul_comm 3 k, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq0.le k) (pow_qLarge_le_largeTet_maxEdgeLength hn k) 3
  have hdiv : (qLarge n - pLarge n) / 6 * (n : ℝ)⁻¹ ^ (2 * k) /
      (largeTet n hn k).maxEdgeLength ^ 3 ≤
      (qLarge n - pLarge n) / 6 * (n : ℝ)⁻¹ ^ (2 * k) / (qLarge n) ^ (3 * k) :=
    div_le_div_of_nonneg_left (mul_nonneg hqp (by positivity)) (pow_pos hq0 _) hmax
  refine hdiv.trans_eq ?_
  have hmul : (n : ℝ)⁻¹ = pLarge n * qLarge n := by
    simpa [one_div] using (pLarge_mul_qLarge hn).symm
  rw [hmul, mul_pow, div_pow, show 3 * k = 2 * k + k by ring, pow_add, ← pow_mul]
  have hq2_ne : (qLarge n) ^ (2 * k) ≠ 0 := (pow_pos hq0 _).ne'
  have hqk_ne : (qLarge n) ^ k ≠ 0 := (pow_pos hq0 _).ne'
  field_simp [hq2_ne, hqk_ne]

private lemma reindexTet_normalizedVolume (T : Tet) (σ : Fin 4 ≃ Fin 4) :
    normalizedVolume (T.reindex σ) = normalizedVolume T := by
  simp [normalizedVolume_def, reindexTet_maxEdgeLength, T.volume_reindex σ]

private lemma reindexTet_shapeRatio (T : Tet) (σ : Fin 4 ≃ Fin 4) :
    shapeRatio (T.reindex σ) = shapeRatio T := by
  simp [shapeRatio_def, reindexTet_maxEdgeLength, T.inradius_reindex σ]

theorem tendsto_normalizedVolume_largeDescendantSeq {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k ↦ normalizedVolume (largeDescendantSeq n hn (2 * k))) atTop (nhds 0) := by
  have hpow_lim : Tendsto (fun k : ℕ ↦ ((pLarge n) ^ 2 / qLarge n) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sq_nonneg _) (qLarge_pos hn).le)
      ((pLarge_sq_div_qLarge_le hn).trans_lt (by norm_num))
  have hbound_lim :
      Tendsto (fun k : ℕ ↦ (qLarge n - pLarge n) / 6 * ((pLarge n) ^ 2 / qLarge n) ^ k)
        atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hpow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
    (fun _ ↦ (normalizedVolume_pos _).le) fun k ↦ ?_
  obtain ⟨f, σ, heq⟩ := largeDescendantSeq_even_congr hn k
  rw [heq, reindexTet_normalizedVolume, mapTet_normalizedVolume]
  exact largeTet_normalizedVolume_le hn k

theorem largeTet_height_zero {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (largeTet n hn k).height 0 = (n : ℝ)⁻¹ ^ k := by
  let T := largeTet n hn k
  have hmem : T.points 1 ∈ affineSpan ℝ (Set.range (T.faceOpposite 0).points) :=
    T.points_mem_affineSpan_faceOpposite.mpr (by decide)
  have horth : T.points 0 -ᵥ T.points 1 ∈
      (affineSpan ℝ (Set.range (T.faceOpposite 0).points)).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ (0 : Fin 3),
      Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, T.points 0 -ᵥ T.points 1⟫ = 0)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases j <;>
      simp [T, vsub_eq_sub, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hfoot : T.altitudeFoot 0 = T.points 1 := by
    rw [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
      EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
    exact ⟨hmem, horth⟩
  change dist (T.points 0) (T.altitudeFoot 0) = (n : ℝ)⁻¹ ^ k
  rw [hfoot]
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by simp [T])

theorem largeTet_shapeRatio_ge {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (pLarge n)⁻¹ ^ k ≤ shapeRatio (largeTet n hn k) := by
  have hp0 := pLarge_pos hn
  have hq0 := qLarge_pos hn
  have hinr : (largeTet n hn k).inradius ≤ (n : ℝ)⁻¹ ^ k :=
    (inradius_le_height (largeTet n hn k) 0).trans_eq (largeTet_height_zero hn k)
  have hdiv : (qLarge n) ^ k / (n : ℝ)⁻¹ ^ k ≤ shapeRatio (largeTet n hn k) := by
    rw [shapeRatio_def]
    exact div_le_div₀ (largeTet n hn k).maxEdgeLength_nonneg
      (pow_qLarge_le_largeTet_maxEdgeLength hn k) (largeTet n hn k).inradius_pos hinr
  refine le_trans ?_ hdiv
  have hmul : qLarge n / (n : ℝ)⁻¹ = (pLarge n)⁻¹ := by
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hpq : pLarge n * qLarge n * n = 1 := by
      calc pLarge n * qLarge n * n = (1 / (n : ℝ)) * n := by rw [pLarge_mul_qLarge hn]
        _ = 1 := one_div_mul_cancel hnR
    field_simp [hp0.ne', hq0.ne', hnR]; linarith
  rw [← div_pow, hmul]

theorem largeTet_angle_C_tendsto {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k ↦ ∠ ((largeTet n hn k).points 1) ((largeTet n hn k).points 2)
      ((largeTet n hn k).points 3)) atTop (nhds Real.pi) := by
  let p := pLarge n
  let q := qLarge n
  have hp0 : 0 < p := pLarge_pos hn
  have hq0 : 0 < q := qLarge_pos hn
  have hp1 : p < 1 := pLarge_lt_one hn
  let ε : ℕ → ℝ := fun k ↦ (p / q) ^ k
  have hε : Tendsto ε atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp0.le hq0.le) (pLarge_div_qLarge_lt_one hn)
  let u : ℕ → Vec3 := fun k ↦ mkVec3 (-p) (-q * ε k) 0
  let v : ℕ → Vec3 := fun k ↦ mkVec3 (1 - p) ((1 - q) * ε k) 0
  have hcos_eq (k : ℕ) :
      Real.cos (∠ ((largeTet n hn k).points 1) ((largeTet n hn k).points 2)
        ((largeTet n hn k).points 3)) =
        ⟪u k, v k⟫ / (‖u k‖ * ‖v k‖) := by
    have hq_pos : 0 < q ^ k := pow_pos hq0 k
    have hqk_ε : q ^ k * ε k = p ^ k := by
      change q ^ k * (p / q) ^ k = p ^ k
      rw [div_pow, mul_div_cancel₀ _ hq_pos.ne']
    have hBC : (largeTet n hn k).points 1 -ᵥ (largeTet n hn k).points 2 = q ^ k • u k := by
      apply vec3_ext <;> simp only [largeTet_points, largeTetPoints_one, largeTetPoints_two,
        vsub_eq_sub, mkVec3_sub, mkVec3_smul, mkVec3_zero, mkVec3_one, mkVec3_two, u, p, q]
      · ring
      · calc 0 - q * p ^ k = -(q * (q ^ k * ε k)) := by rw [hqk_ε]; ring
          _ = q ^ k * (-q * ε k) := by ring
      · ring
    have hDC : (largeTet n hn k).points 3 -ᵥ (largeTet n hn k).points 2 = q ^ k • v k := by
      apply vec3_ext <;> simp only [largeTet_points, largeTetPoints_three, largeTetPoints_two,
        vsub_eq_sub, mkVec3_sub, mkVec3_smul, mkVec3_zero, mkVec3_one, mkVec3_two, v, p, q]
      · ring
      · calc p ^ k - q * p ^ k = (1 - q) * (q ^ k * ε k) := by rw [hqk_ε]; ring
          _ = q ^ k * ((1 - q) * ε k) := by ring
      · ring
    rw [EuclideanGeometry.angle, hBC, hDC, InnerProductGeometry.cos_angle,
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg hq_pos.le]
    have hq2 : q ^ k * q ^ k ≠ 0 := (mul_pos hq_pos hq_pos).ne'
    field_simp [hq_pos.ne', hq2]
  have hε2 : Tendsto (fun k ↦ ε k * ε k) atTop (nhds 0) := by simpa using hε.mul hε
  have hnum : Tendsto (fun k ↦ ⟪u k, v k⟫) atTop (nhds (-p * (1 - p))) := by
    have hlim : Tendsto (fun k ↦ -p * (1 - p) + (-q * (1 - q)) * (ε k * ε k)) atTop
        (nhds (-p * (1 - p) + (-q * (1 - q)) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hε2)
    rw [mul_zero, add_zero] at hlim
    exact hlim.congr fun k ↦ by simp only [u, v, inner_mkVec3]; ring
  have hnorm_u : Tendsto (fun k ↦ ‖u k‖) atTop (nhds p) := by
    have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (nhds (p ^ 2)) := by
      have hlim : Tendsto (fun k ↦ p ^ 2 + q ^ 2 * (ε k * ε k)) atTop
          (nhds (p ^ 2 + q ^ 2 * 0)) := tendsto_const_nhds.add (tendsto_const_nhds.mul hε2)
      rw [mul_zero, add_zero] at hlim
      exact hlim.congr fun k ↦ by simp only [u, norm_sq_mkVec3]; ring
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖u k‖ ^ 2)) atTop (nhds (Real.sqrt (p ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp hsq
    rw [Real.sqrt_sq hp0.le] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hnorm_v : Tendsto (fun k ↦ ‖v k‖) atTop (nhds (1 - p)) := by
    have hsq : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (nhds ((1 - p) ^ 2)) := by
      have hlim : Tendsto (fun k ↦ (1 - p) ^ 2 + (1 - q) ^ 2 * (ε k * ε k)) atTop
          (nhds ((1 - p) ^ 2 + (1 - q) ^ 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hε2)
      rw [mul_zero, add_zero] at hlim
      exact hlim.congr fun k ↦ by simp only [v, norm_sq_mkVec3]; ring
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖v k‖ ^ 2)) atTop
        (nhds (Real.sqrt ((1 - p) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp hsq
    rw [Real.sqrt_sq (sub_pos.mpr hp1).le] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hcos_lim : Tendsto (fun k ↦ Real.cos (∠ ((largeTet n hn k).points 1)
      ((largeTet n hn k).points 2) ((largeTet n hn k).points 3))) atTop (nhds (-1)) := by
    have hden_ne : p * (1 - p) ≠ 0 := (mul_pos hp0 (sub_pos.mpr hp1)).ne'
    have hdiv : Tendsto (fun k ↦ ⟪u k, v k⟫ / (‖u k‖ * ‖v k‖)) atTop
        (nhds (-p * (1 - p) / (p * (1 - p)))) := hnum.div (hnorm_u.mul hnorm_v) hden_ne
    have hval : -p * (1 - p) / (p * (1 - p)) = -1 := by
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    rw [hval] at hdiv
    exact hdiv.congr fun k ↦ (hcos_eq k).symm
  have harccos := hcos_lim.arccos
  rw [Real.arccos_neg_one] at harccos
  exact harccos.congr fun k ↦ Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _)

theorem largeTet_angle_B_tendsto {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k ↦ ∠ ((largeTet n hn k).points 2) ((largeTet n hn k).points 1)
      ((largeTet n hn k).points 3)) atTop (nhds 0) := by
  have hdiff : Tendsto (fun k ↦ Real.pi - ∠ ((largeTet n hn k).points 1)
      ((largeTet n hn k).points 2) ((largeTet n hn k).points 3)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := Real.pi)).sub (largeTet_angle_C_tendsto hn)
    rwa [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun _ ↦ EuclideanGeometry.angle_nonneg _ _ _) fun k ↦ ?_
  have hne : (largeTet n hn k).points 1 ≠ (largeTet n hn k).points 2 :=
    (largeTet n hn k).independent.injective.ne (by decide)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    ((largeTet n hn k).points 3) hne
  rw [EuclideanGeometry.angle_comm ((largeTet n hn k).points 3)] at hsum
  linarith [EuclideanGeometry.angle_nonneg ((largeTet n hn k).points 1)
    ((largeTet n hn k).points 3) ((largeTet n hn k).points 2)]

theorem largeTet_angle_D_tendsto {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k ↦ ∠ ((largeTet n hn k).points 1) ((largeTet n hn k).points 3)
      ((largeTet n hn k).points 2)) atTop (nhds 0) := by
  have hdiff : Tendsto (fun k ↦ Real.pi - ∠ ((largeTet n hn k).points 1)
      ((largeTet n hn k).points 2) ((largeTet n hn k).points 3)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := Real.pi)).sub (largeTet_angle_C_tendsto hn)
    rwa [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun _ ↦ EuclideanGeometry.angle_nonneg _ _ _) fun k ↦ ?_
  have hne : (largeTet n hn k).points 1 ≠ (largeTet n hn k).points 2 :=
    (largeTet n hn k).independent.injective.ne (by decide)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    ((largeTet n hn k).points 3) hne
  rw [EuclideanGeometry.angle_comm ((largeTet n hn k).points 3)] at hsum
  linarith [EuclideanGeometry.angle_nonneg ((largeTet n hn k).points 2)
    ((largeTet n hn k).points 1) ((largeTet n hn k).points 3)]

theorem large_tempEdgeRatio_tendsto {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k ↦ (largeIntermediateTet n hn k).maxEdgeLength /
      (largeTet n hn k).maxEdgeLength) atTop (nhds 1) := by
  have hp0 := pLarge_pos hn
  have hq0 := qLarge_pos hn
  let r : ℕ → ℝ := fun k ↦
    (n : ℝ)⁻¹ ^ (2 * k) / ((qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k))
  have hr_lim : Tendsto r atTop (nhds 0) := by
    have hp2 : (pLarge n) ^ 2 < 1 := by nlinarith [pLarge_lt_one hn]
    have hpow : Tendsto (fun k : ℕ ↦ ((pLarge n) ^ 2) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hp2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ div_nonneg (by positivity) (by positivity)) fun k ↦ ?_
    have hmul : (n : ℝ)⁻¹ = pLarge n * qLarge n := by
      simpa [one_div] using (pLarge_mul_qLarge hn).symm
    have hle : r k ≤ (n : ℝ)⁻¹ ^ (2 * k) / (qLarge n) ^ (2 * k) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hq0 _)
        (by linarith [pow_pos hp0 (2 * k)])
    exact hle.trans_eq
      (by rw [hmul, mul_pow, mul_div_cancel_right₀ _ (pow_pos hq0 _).ne', pow_mul])
  have hratio_eq (k : ℕ) :
      (largeIntermediateTet n hn k).maxEdgeLength / (largeTet n hn k).maxEdgeLength =
        Real.sqrt ((1 + r k)⁻¹) := by
    rw [largeIntermediateTet_maxEdgeLength hn k, largeTet_maxEdgeLength hn k]
    set L := (qLarge n) ^ (2 * k) + (pLarge n) ^ (2 * k)
    set H := (n : ℝ)⁻¹ ^ (2 * k)
    have hL : 0 < L := by positivity
    rw [← Real.sqrt_div hL.le]
    congr 1
    have h1r : 1 + r k = (L + H) / L := by
      change 1 + H / L = (L + H) / L
      field_simp [hL.ne']
    rw [h1r, inv_div]
  have hsqrt : Tendsto (fun k ↦ Real.sqrt ((1 + r k)⁻¹)) atTop (nhds (Real.sqrt ((1 + 0)⁻¹))) :=
    (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds.add hr_lim).inv₀ (by norm_num))
  rw [add_zero, inv_one, Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun k ↦ (hratio_eq k).symm

theorem largeDescendantSeq_not_minAngle {n : ℕ} (hn : 6 ≤ n) :
    ¬ SeqSatisfiesMinAngle (largeDescendantSeq n hn) := by
  rintro ⟨α₀, hα₀, hcond⟩
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((largeTet_angle_B_tendsto hn).eventually (gt_mem_nhds hα₀))
  obtain ⟨f, σ, heq⟩ := largeDescendantSeq_even_congr hn k
  have hmem : ∠ ((largeTet n hn k).points 2) ((largeTet n hn k).points 1)
      ((largeTet n hn k).points 3) ∈ elementAngles (largeDescendantSeq n hn (2 * k)) := by
    rw [heq, reindexTet_elementAngles, mapTet_elementAngles]
    exact mem_elementAngles_of_planar (by decide) (by decide) (by decide)
  linarith [hk k le_rfl, hcond (2 * k) _ hmem]

theorem largeDescendantSeq_not_maxAngle {n : ℕ} (hn : 6 ≤ n) :
    ¬ SeqSatisfiesMaxAngle (largeDescendantSeq n hn) := by
  rintro ⟨α₁, hα₁, hcond⟩
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((largeTet_angle_C_tendsto hn).eventually (lt_mem_nhds hα₁))
  obtain ⟨f, σ, heq⟩ := largeDescendantSeq_even_congr hn k
  have hmem : ∠ ((largeTet n hn k).points 1) ((largeTet n hn k).points 2)
      ((largeTet n hn k).points 3) ∈ elementAngles (largeDescendantSeq n hn (2 * k)) := by
    rw [heq, reindexTet_elementAngles, mapTet_elementAngles]
    exact mem_elementAngles_of_planar (by decide) (by decide) (by decide)
  linarith [hk k le_rfl, hcond (2 * k) _ hmem]

theorem largeDescendantSeq_not_normalizedVolume {n : ℕ} (hn : 6 ≤ n) :
    ¬ SeqSatisfiesNormalizedVolume (largeDescendantSeq n hn) := by
  rintro ⟨c, hc, hcond⟩
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_normalizedVolume_largeDescendantSeq hn).eventually (gt_mem_nhds hc))
  linarith [hk k le_rfl, hcond (2 * k)]

theorem largeDescendantSeq_not_shapeRegularity {n : ℕ} (hn : 6 ≤ n) :
    ¬ SeqSatisfiesShapeRegularity (largeDescendantSeq n hn) := by
  rintro ⟨C, hC, hcond⟩
  have hgt : 1 < (pLarge n)⁻¹ := by
    have hp0 := pLarge_pos hn
    nlinarith [pLarge_le_third hn, inv_mul_cancel₀ hp0.ne']
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually (Filter.eventually_gt_atTop C))
  have hkC : C < (pLarge n)⁻¹ ^ k := hk k le_rfl
  obtain ⟨f, σ, heq⟩ := largeDescendantSeq_even_congr hn k
  have hsr : shapeRatio (largeDescendantSeq n hn (2 * k)) = shapeRatio (largeTet n hn k) := by
    rw [heq, reindexTet_shapeRatio, mapTet_shapeRatio]
  linarith [hkC, largeTet_shapeRatio_ge hn k, hcond (2 * k), hsr]

end Papers.arxiv_2609_29153
