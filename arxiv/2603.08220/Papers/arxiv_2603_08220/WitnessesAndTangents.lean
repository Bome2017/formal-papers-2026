module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08220.Defs
public import Papers.arxiv_2603_08220.KinematicsAndCovariant
public import Papers.arxiv_2603_08220.Axisymmetric
public import Papers.arxiv_2603_08220.ThermodynamicsAndCamClay
public import Papers.arxiv_2603_08220.Linearisation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Sobolev.W1p.Basic

/-! # Non-Vacuity Witnesses, Time-Rate Kinematics & Spatial Tangent (`arXiv:2603.08220v1`)
Table 2 non-vacuity witnesses, Appendix B.1 spatial tangent linearisation, Appendix A
time-rate identity, and Section 5.1 axisymmetric surface projections (standard Lean axioms). -/

public section

namespace Papers.arxiv_2603_08220

open Matrix MeasureTheory PaperLib
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Non-Trivial Weighted Axisymmetric Sobolev Witness (Section 5.2 / Section 6 Table 2) -/

/-- Hollow cylinder `RZ`-meridian open domain `Ω_cyl = (10, 15) × (0, 10)` from Table 2. -/
noncomputable def Ω_cyl : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Set.Ioo (10 : ℝ) 15 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 10}
  is_open' := (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private theorem Ω_cyl_def : (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Set.Ioo (10 : ℝ) 15 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 10} := by rfl

@[simp, grind =]
theorem mem_Ω_cyl_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Ω_cyl ↔ x 0 ∈ Set.Ioo (10 : ℝ) 15 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 10 := by
  rw [← SetLike.mem_coe, Ω_cyl_def]; rfl

/-- The hollow cylinder meridian domain `Ω_cyl` has finite Lebesgue measure. -/
theorem Ω_cyl_volume_lt_top : volume (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  refine (measure_mono fun x hx ↦ ?_).trans_lt (measure_ball_lt_top (x := 0) (r := 30))
  rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hx; rw [Metric.mem_ball, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg x) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

private theorem mem_closure_Ω_cyl_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ closure (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x 0 ∈ Set.Icc (10 : ℝ) 15 ∧ x 1 ∈ Set.Icc (0 : ℝ) 10 := by
  constructor
  · intro hx
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | y 0 ∈ Set.Icc (10 : ℝ) 15 ∧ y 1 ∈ Set.Icc (0 : ℝ) 10}
    have hK_closed : IsClosed K :=
      ((isClosed_Icc (a := (10 : ℝ)) (b := 15)).preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isClosed_Icc (a := (0 : ℝ)) (b := 10)).preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hsub : (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := fun y hy ↦ by
      rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hy
      exact ⟨Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩
    exact closure_minimal hsub hK_closed hx
  · intro hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(25 / 2 : ℝ), 5]
    let t : ℝ := min (1 / 2) (ε / (2 * (‖x - c‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • c
    have hc0 : c 0 = 25 / 2 := rfl
    have hc1 : c 1 = 5 := rfl
    have hq0 : q 0 = (1 - t) * x 0 + t * (25 / 2) := by
      dsimp only [q]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hc0]
    have hq1 : q 1 = (1 - t) * x 1 + t * 5 := by
      dsimp only [q]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hc1]
    refine ⟨q, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_Ω_cyl_iff, hq0, hq1]
      have h0a : 0 ≤ (1 - t) * (x 0 - 10) := mul_nonneg (by linarith) (by linarith [hx.1.1])
      have h0b : 0 ≤ (1 - t) * (15 - x 0) := mul_nonneg (by linarith) (by linarith [hx.1.2])
      have h1a : 0 ≤ (1 - t) * x 1 := mul_nonneg (by linarith) hx.2.1
      have h1b : 0 ≤ (1 - t) * (10 - x 1) := mul_nonneg (by linarith) (by linarith [hx.2.2])
      have e0 : (1 - t) * x 0 + t * (25 / 2) = 10 + (1 - t) * (x 0 - 10) + t * (5 / 2) := by
        ring
      have e0' : (1 - t) * x 0 + t * (25 / 2) = 15 - (1 - t) * (15 - x 0) - t * (5 / 2) := by
        ring
      have e1' : (1 - t) * x 1 + t * 5 = 10 - (1 - t) * (10 - x 1) - t * 5 := by ring
      exact ⟨⟨by linarith [h0a, e0], by linarith [h0b, e0']⟩,
        ⟨by linarith [h1a], by linarith [h1b, e1']⟩⟩
    · have hdiff : x - q = t • (x - c) := by
        dsimp only [q]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_le : t ≤ ε / (2 * (‖x - c‖ + 1)) := min_le_right _ _
      have hmul : t * ‖x - c‖ ≤ (ε / (2 * (‖x - c‖ + 1))) * ‖x - c‖ :=
        mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      have hden : 0 < 2 * (‖x - c‖ + 1) := by positivity
      have hdiv : ‖x - c‖ / (2 * (‖x - c‖ + 1)) < 1 :=
        (div_lt_one hden).mpr (by linarith [norm_nonneg (x - c)])
      have hlt : (ε / (2 * (‖x - c‖ + 1))) * ‖x - c‖ < ε := by
        calc (ε / (2 * (‖x - c‖ + 1))) * ‖x - c‖
            = ε * (‖x - c‖ / (2 * (‖x - c‖ + 1))) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left hdiv hε
          _ = ε := mul_one ε
      exact hmul.trans_lt hlt

private theorem mem_frontier_Ω_cyl_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x 0 ∈ Set.Icc (10 : ℝ) 15 ∧ x 1 ∈ Set.Icc (0 : ℝ) 10 ∧
        ¬(x 0 ∈ Set.Ioo (10 : ℝ) 15 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 10) := by
  change x ∈ closure (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ∧
    x ∉ interior (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [Ω_cyl.isOpen.interior_eq, mem_closure_Ω_cyl_iff, SetLike.mem_coe, mem_Ω_cyl_iff, and_assoc]

private theorem exists_chart_Ω_cyl {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : BoundaryGraphChart 2, C.center = z ∧ C.profile 0 = 0 ∧
      (∀ a b : EuclideanSpace ℝ (Fin (2 - 1)), |C.profile a - C.profile b| ≤ 2 * ‖a - b‖) ∧
      C.MatchesCylinder (1 / 4) 2 (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_frontier_Ω_cyl_iff] at hz
  rcases hz with ⟨hz0, hz1, hz_not⟩
  let c₀ : ℝ := if z 0 ≤ 25 / 2 then 10 else 15
  let s₀ : ℝ := if z 0 ≤ 25 / 2 then 1 else -1
  let c₁ : ℝ := if z 1 ≤ 5 then 0 else 10
  let s₁ : ℝ := if z 1 ≤ 5 then 1 else -1
  let κ : ℝ := Real.sqrt 2 / 2
  have hs₀_sq : s₀ ^ 2 = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  have hs₁_sq : s₁ ^ 2 = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hκ_sq : 2 * κ ^ 2 = 1 := by
    dsimp only [κ]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![κ * (s₀ * v 0 - s₁ * v 1), κ * (s₀ * v 0 + s₁ * v 1)]
      invFun := fun v ↦ WithLp.toLp 2 ![s₀ * κ * (v 0 + v 1), s₁ * κ * (v 1 - v 0)]
      left_inv := fun v ↦ by
        apply PiLp.ext; intro i; fin_cases i
        · change s₀ * κ * (κ * (s₀ * v 0 - s₁ * v 1) + κ * (s₀ * v 0 + s₁ * v 1)) = v 0
          calc s₀ * κ * (κ * (s₀ * v 0 - s₁ * v 1) + κ * (s₀ * v 0 + s₁ * v 1))
              = s₀ ^ 2 * (2 * κ ^ 2) * v 0 := by ring
            _ = v 0 := by rw [hs₀_sq, hκ_sq]; ring
        · change s₁ * κ * (κ * (s₀ * v 0 + s₁ * v 1) - κ * (s₀ * v 0 - s₁ * v 1)) = v 1
          calc s₁ * κ * (κ * (s₀ * v 0 + s₁ * v 1) - κ * (s₀ * v 0 - s₁ * v 1))
              = s₁ ^ 2 * (2 * κ ^ 2) * v 1 := by ring
            _ = v 1 := by rw [hs₁_sq, hκ_sq]; ring
      right_inv := fun v ↦ by
        apply PiLp.ext; intro i; fin_cases i
        · change κ * (s₀ * (s₀ * κ * (v 0 + v 1)) - s₁ * (s₁ * κ * (v 1 - v 0))) = v 0
          calc κ * (s₀ * (s₀ * κ * (v 0 + v 1)) - s₁ * (s₁ * κ * (v 1 - v 0)))
              = κ ^ 2 * (s₀ ^ 2 * (v 0 + v 1) - s₁ ^ 2 * (v 1 - v 0)) := by ring
            _ = (2 * κ ^ 2) * v 0 := by rw [hs₀_sq, hs₁_sq]; ring
            _ = v 0 := by rw [hκ_sq]; ring
        · change κ * (s₀ * (s₀ * κ * (v 0 + v 1)) + s₁ * (s₁ * κ * (v 1 - v 0))) = v 1
          calc κ * (s₀ * (s₀ * κ * (v 0 + v 1)) + s₁ * (s₁ * κ * (v 1 - v 0)))
              = κ ^ 2 * (s₀ ^ 2 * (v 0 + v 1) + s₁ ^ 2 * (v 1 - v 0)) := by ring
            _ = (2 * κ ^ 2) * v 1 := by rw [hs₀_sq, hs₁_sq]; ring
            _ = v 1 := by rw [hκ_sq]; ring
      map_add' := fun u v ↦ by
        apply PiLp.ext; intro i; rw [PiLp.add_apply]; fin_cases i
        · change κ * (s₀ * (u + v) 0 - s₁ * (u + v) 1) =
              κ * (s₀ * u 0 - s₁ * u 1) + κ * (s₀ * v 0 - s₁ * v 1)
          rw [PiLp.add_apply, PiLp.add_apply]; ring
        · change κ * (s₀ * (u + v) 0 + s₁ * (u + v) 1) =
              κ * (s₀ * u 0 + s₁ * u 1) + κ * (s₀ * v 0 + s₁ * v 1)
          rw [PiLp.add_apply, PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by
        apply PiLp.ext; intro i; rw [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; fin_cases i
        · change κ * (s₀ * (r • v) 0 - s₁ * (r • v) 1) = r * (κ * (s₀ * v 0 - s₁ * v 1))
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        · change κ * (s₀ * (r • v) 0 + s₁ * (r • v) 1) = r * (κ * (s₀ * v 0 + s₁ * v 1))
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      norm_map' := fun v ↦ by
        change ‖WithLp.toLp 2 ![κ * (s₀ * v 0 - s₁ * v 1), κ * (s₀ * v 0 + s₁ * v 1)]‖ = ‖v‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : (WithLp.toLp 2 ![κ * (s₀ * v 0 - s₁ * v 1), κ * (s₀ * v 0 + s₁ * v 1)] :
            EuclideanSpace ℝ (Fin 2)) 0 = κ * (s₀ * v 0 - s₁ * v 1) := rfl
        have h1 : (WithLp.toLp 2 ![κ * (s₀ * v 0 - s₁ * v 1), κ * (s₀ * v 0 + s₁ * v 1)] :
            EuclideanSpace ℝ (Fin 2)) 1 = κ * (s₀ * v 0 + s₁ * v 1) := rfl
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq_abs, sq_abs]
        calc (κ * (s₀ * v 0 - s₁ * v 1)) ^ 2 + (κ * (s₀ * v 0 + s₁ * v 1)) ^ 2
            = (2 * κ ^ 2) * (s₀ ^ 2 * v 0 ^ 2 + s₁ ^ 2 * v 1 ^ 2) := by ring
          _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hκ_sq, hs₀_sq, hs₁_sq]; ring }
  let uz₀ : ℝ := s₀ * (z 0 - c₀)
  let uz₁ : ℝ := s₁ * (z 1 - c₁)
  let t₀ : ℝ := κ * (uz₀ - uz₁)
  let profile : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ := fun a ↦ |a 0 + t₀| - |t₀|
  let C : BoundaryGraphChart 2 := { center := z, rotation := Q, profile := profile }
  have huz₀_nn : 0 ≤ uz₀ := by
    dsimp only [uz₀, s₀, c₀]; split_ifs <;> [linarith [hz0.1]; linarith [hz0.2]]
  have huz₁_nn : 0 ≤ uz₁ := by
    dsimp only [uz₁, s₁, c₁]; split_ifs <;> [linarith [hz1.1]; linarith [hz1.2]]
  have huz_zero : uz₀ = 0 ∨ uz₁ = 0 := by
    by_contra hne
    rcases not_or.mp hne with ⟨hne0, hne1⟩
    have hlt0 : 0 < uz₀ := lt_of_le_of_ne huz₀_nn (Ne.symm hne0)
    have hlt1 : 0 < uz₁ := lt_of_le_of_ne huz₁_nn (Ne.symm hne1)
    by_cases h0 : z 0 ≤ 25 / 2 <;> by_cases h1 : z 1 ≤ 5
    · have hu0 : uz₀ = z 0 - 10 := by dsimp only [uz₀, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
      have hu1 : uz₁ = z 1 := by dsimp only [uz₁, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
      exact hz_not ⟨⟨by linarith, by linarith [hz0.2]⟩, ⟨by linarith, by linarith⟩⟩
    · have hu0 : uz₀ = z 0 - 10 := by dsimp only [uz₀, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
      have hu1 : uz₁ = 10 - z 1 := by dsimp only [uz₁, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
      exact hz_not ⟨⟨by linarith, by linarith [hz0.2]⟩, ⟨by linarith, by linarith⟩⟩
    · have hu0 : uz₀ = 15 - z 0 := by dsimp only [uz₀, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
      have hu1 : uz₁ = z 1 := by dsimp only [uz₁, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
      exact hz_not ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hz1.2]⟩⟩
    · have hu0 : uz₀ = 15 - z 0 := by dsimp only [uz₀, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
      have hu1 : uz₁ = 10 - z 1 := by dsimp only [uz₁, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
      exact hz_not ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ht₀_abs : |t₀| = κ * (uz₀ + uz₁) := by
    dsimp only [t₀]
    rw [abs_mul, abs_of_pos hκ_pos]
    congr 1
    rcases huz_zero with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg huz₁_nn, zero_add]
    · rw [h, sub_zero, abs_of_nonneg huz₀_nn, add_zero]
  have hcyl_iff : ∀ y ∈ boundaryCylinder 2 (1 / 4) 2,
      (C.fromCoord y ∈ (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔
        C.profile (tangentialCoord y) < verticalCoord y) ∧
      (C.fromCoord y ∈ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔
        verticalCoord y = C.profile (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hy_norm_sq : ‖y‖ ^ 2 < 2 ^ 2 := by
      have hsplit := norm_sq_euclideanSplitJoin (by omega : 0 < 2)
        (tangentialCoord y) (verticalCoord y)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsplit
      have ht_sq : ‖tangentialCoord y‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hty
      have hv_lt : |verticalCoord y| < 3 / 2 := by linarith
      have hv_sq : (verticalCoord y) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (verticalCoord y)]
        exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hv_lt
      linarith
    have hy_norm : ‖y‖ < 2 := (sq_lt_sq₀ (norm_nonneg y) (by norm_num)).mp hy_norm_sq
    let x : EuclideanSpace ℝ (Fin 2) := C.fromCoord y
    have hx_norm : ‖x - z‖ < 2 := by
      have hsub : x - z = Q.symm y := by
        dsimp only [x]; rw [BoundaryGraphChart.fromCoord_apply]
        change (z + Q.symm y) - z = Q.symm y; abel
      rw [hsub, Q.symm.norm_map]; exact hy_norm
    have hx0_lt : |x 0 - z 0| < 2 := by
      calc |x 0 - z 0| = |(x - z) 0| := by rw [PiLp.sub_apply]
        _ ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 0
        _ < 2 := hx_norm
    have hx1_lt : |x 1 - z 1| < 2 := by
      calc |x 1 - z 1| = |(x - z) 1| := by rw [PiLp.sub_apply]
        _ ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 1
        _ < 2 := hx_norm
    have hx0_bd := abs_lt.mp hx0_lt
    have hx1_bd := abs_lt.mp hx1_lt
    let u : ℝ := s₀ * (x 0 - c₀)
    let w : ℝ := s₁ * (x 1 - c₁)
    have hx0_ioo : x 0 ∈ Set.Ioo (10 : ℝ) 15 ↔ 0 < u := by
      rw [Set.mem_Ioo]
      by_cases h0 : z 0 ≤ 25 / 2
      · have hu : u = x 0 - 10 := by dsimp only [u, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
        rw [hu]
        exact ⟨fun ⟨ha, _⟩ ↦ by linarith [ha], fun ha ↦ ⟨by linarith [ha], by linarith⟩⟩
      · have hu : u = 15 - x 0 := by dsimp only [u, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
        rw [hu]
        exact ⟨fun ⟨_, hb⟩ ↦ by linarith [hb], fun ha ↦ ⟨by linarith, by linarith [ha]⟩⟩
    have hx0_icc : x 0 ∈ Set.Icc (10 : ℝ) 15 ↔ 0 ≤ u := by
      rw [Set.mem_Icc]
      by_cases h0 : z 0 ≤ 25 / 2
      · have hu : u = x 0 - 10 := by dsimp only [u, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
        rw [hu]
        exact ⟨fun ⟨ha, _⟩ ↦ by linarith [ha], fun ha ↦ ⟨by linarith [ha], by linarith⟩⟩
      · have hu : u = 15 - x 0 := by dsimp only [u, s₀, c₀]; simp only [h0, ↓reduceIte]; ring
        rw [hu]
        exact ⟨fun ⟨_, hb⟩ ↦ by linarith [hb], fun ha ↦ ⟨by linarith, by linarith [ha]⟩⟩
    have hx1_ioo : x 1 ∈ Set.Ioo (0 : ℝ) 10 ↔ 0 < w := by
      rw [Set.mem_Ioo]
      by_cases h1 : z 1 ≤ 5
      · have hw : w = x 1 := by dsimp only [w, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
        rw [hw]; exact ⟨fun ⟨ha, _⟩ ↦ ha, fun ha ↦ ⟨ha, by linarith⟩⟩
      · have hw : w = 10 - x 1 := by dsimp only [w, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
        rw [hw]
        exact ⟨fun ⟨_, hb⟩ ↦ by linarith [hb], fun ha ↦ ⟨by linarith, by linarith [ha]⟩⟩
    have hx1_icc : x 1 ∈ Set.Icc (0 : ℝ) 10 ↔ 0 ≤ w := by
      rw [Set.mem_Icc]
      by_cases h1 : z 1 ≤ 5
      · have hw : w = x 1 := by dsimp only [w, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
        rw [hw]; exact ⟨fun ⟨ha, _⟩ ↦ ha, fun ha ↦ ⟨ha, by linarith⟩⟩
      · have hw : w = 10 - x 1 := by dsimp only [w, s₁, c₁]; simp only [h1, ↓reduceIte]; ring
        rw [hw]
        exact ⟨fun ⟨_, hb⟩ ↦ by linarith [hb], fun ha ↦ ⟨by linarith, by linarith [ha]⟩⟩
    have hyQ : Q (x - z) = y := by
      have htc : C.toCoord x = Q (x - z) := BoundaryGraphChart.toCoord_apply C x
      rw [← htc]; exact C.toCoord_fromCoord y
    have hy0_eq : y 0 = κ * (u - w) - t₀ := by
      have hq : (Q (x - z)) 0 = κ * (s₀ * (x - z) 0 - s₁ * (x - z) 1) := rfl
      rw [← hyQ, hq, PiLp.sub_apply, PiLp.sub_apply]
      dsimp only [u, w, t₀, uz₀, uz₁]; ring
    have hy1_eq : y 1 = κ * (u + w) - |t₀| := by
      have hq : (Q (x - z)) 1 = κ * (s₀ * (x - z) 0 + s₁ * (x - z) 1) := rfl
      rw [← hyQ, hq, PiLp.sub_apply, PiLp.sub_apply, ht₀_abs]
      dsimp only [u, w, uz₀, uz₁]; ring
    have htang : (tangentialCoord y) 0 = y 0 := tangentialCoord_apply y 0
    have hvert : verticalCoord y = y 1 := verticalCoord_apply_of_pos (by omega : 0 < 2) y
    have hdiff_eq : verticalCoord y - C.profile (tangentialCoord y) = κ * ((u + w) - |u - w|) := by
      rw [hvert]; dsimp only [C, profile]; rw [htang, hy0_eq, hy1_eq]
      have habs : |(κ * (u - w) - t₀) + t₀| = κ * |u - w| := by
        rw [sub_add_cancel, abs_mul, abs_of_pos hκ_pos]
      rw [habs]; ring
    constructor
    · change x ∈ (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
      have hlt_iff : C.profile (tangentialCoord y) < verticalCoord y ↔
          0 < κ * ((u + w) - |u - w|) := by rw [← sub_pos, hdiff_eq]
      rw [SetLike.mem_coe, mem_Ω_cyl_iff, hx0_ioo, hx1_ioo, hlt_iff]
      have hκ_mul : 0 < κ * ((u + w) - |u - w|) ↔ |u - w| < u + w := by
        constructor
        · intro h
          by_contra hle
          have hle' : (u + w) - |u - w| ≤ 0 := by linarith
          linarith [mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hle']
        · intro h; exact mul_pos hκ_pos (sub_pos.mpr h)
      rw [hκ_mul, abs_lt]
      exact ⟨fun ⟨hu, hw⟩ ↦ ⟨by linarith [hu, hw], by linarith [hu, hw]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1, h2], by linarith [h1, h2]⟩⟩
    · change x ∈ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
      have heq_iff : verticalCoord y = C.profile (tangentialCoord y) ↔
          κ * ((u + w) - |u - w|) = 0 := by rw [← sub_eq_zero, hdiff_eq]
      rw [mem_frontier_Ω_cyl_iff, hx0_icc, hx1_icc, hx0_ioo, hx1_ioo, heq_iff,
        mul_eq_zero, or_iff_right hκ_pos.ne', sub_eq_zero]
      constructor
      · rintro ⟨hu, hw, hnot⟩
        by_cases hu0 : u = 0
        · rw [hu0, zero_add, zero_sub, abs_neg, abs_of_nonneg hw]
        · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          have hw0 : w = 0 := le_antisymm (not_lt.mp fun hw_pos ↦ hnot ⟨hu_pos, hw_pos⟩) hw
          rw [hw0, add_zero, sub_zero, abs_of_nonneg hu]
      · intro heq
        rcases le_or_gt u w with huw | huw
        · rw [abs_of_nonpos (sub_nonpos.mpr huw)] at heq
          exact ⟨by linarith [heq, huw], by linarith [heq], fun ⟨h1, _⟩ ↦ by linarith [heq, h1]⟩
        · rw [abs_of_pos (sub_pos.mpr huw)] at heq
          exact ⟨by linarith [heq], by linarith [heq, huw], fun ⟨_, h2⟩ ↦ by linarith [heq, h2]⟩
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · dsimp only [C, profile]; rw [PiLp.zero_apply, zero_add, sub_self]
  · intro a b
    dsimp only [C, profile]
    have h1 : (|a 0 + t₀| - |t₀|) - (|b 0 + t₀| - |t₀|) = |a 0 + t₀| - |b 0 + t₀| := by ring
    have h2 : abs (|a 0 + t₀| - |b 0 + t₀|) ≤ |(a 0 + t₀) - (b 0 + t₀)| := by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (a 0 + t₀) (b 0 + t₀)
    have h3 : (a 0 + t₀) - (b 0 + t₀) = (a - b) 0 := by rw [PiLp.sub_apply]; ring
    rw [h1]
    calc abs (|a 0 + t₀| - |b 0 + t₀|)
        ≤ |(a 0 + t₀) - (b 0 + t₀)| := h2
      _ = |(a - b) 0| := by rw [h3]
      _ ≤ ‖a - b‖ := PiLp.norm_apply_le (a - b) 0
      _ ≤ 2 * ‖a - b‖ := by linarith [norm_nonneg (a - b)]
  · rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [Set.mem_inter_iff, C.mem_image_toCoord, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp hx⟩,
        fun ⟨hy, hlt⟩ ↦ ⟨(hcyl_iff y hy).1.mpr hlt, hy⟩⟩
    · ext y
      simp only [Set.mem_inter_iff, C.mem_image_toCoord, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp hx⟩,
        fun ⟨hy, heq⟩ ↦ ⟨(hcyl_iff y hy).2.mpr heq, hy⟩⟩

/-- The hollow cylinder meridian domain `Ω_cyl = (10, 15) × (0, 10)` is a bounded Lipschitz
domain in `ℝ²`. -/
theorem Ω_cyl_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine isBoundedLipschitzDomain_iff.mpr ⟨?_, 1 / 4, 2, ?_⟩
  · refine (Metric.isBounded_closedBall (x := 0) (r := 30)).subset fun x hx ↦ ?_
    rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  · exact hasLipschitzBoundary_iff.mpr
      ⟨by norm_num, by norm_num, by norm_num, Ω_cyl.isOpen, fun _ hz ↦ exists_chart_Ω_cyl hz⟩

/-- Explicit non-zero element of `AxisymmetricSobolevSpace Ω_cyl Ω_cyl_isBoundedLipschitzDomain
Γ₀ Γ_D 0` and `axSobolevSubmodule Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D` on the hollow
cylinder meridian `Ω_cyl`, built from the smooth boundary-vanishing profile `u₀(x) = x₀ (15 - x₀)`.
-/
theorem axisymmetricSobolev_nontrivial_witness :
    let Γ₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let Γ_D : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 15}
    let φBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    ∃ s : AxisymmetricSobolevSpace Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D φBar,
      s.sobolev ≠ 0 ∧
        s.sobolev ∈ axSobolevSubmodule Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D := by
  intro Γ₀ Γ_D φBar
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * (15 - x 0)
  have hu₀_cont : Continuous u₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.mul
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hu₀_cd : ContDiff ℝ 1 u₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hΩK : (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 30 := by
    intro x hx; rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  obtain ⟨w₀, hw₀, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω_cyl) (p := (2 : ENNReal))
      (u := u₀) isOpen_univ hu₀_cd.contDiffOn (isCompact_closedBall 0 30) hΩK (Set.subset_univ _)
  let sob : TauCeti.PDE.SobolevH1Vec Ω_cyl := WithLp.toLp 2 ![w₀, 0]
  let rep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![u₀ x, 0]
  have hrep_cont : Continuous rep := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact hu₀_cont; exact continuous_const])
  have hrep_ae : ∀ i : Fin 2,
      ∀ᵐ x ∂volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))),
        rep x i = TauCeti.W1p.value (sob i) x := by
    intro i; fin_cases i
    · exact hw₀.mono fun x hx ↦ hx.symm
    · dsimp
      rw [show sob 1 = (0 : TauCeti.W1p volume Ω_cyl 2) from rfl,
        show TauCeti.W1p.value (0 : TauCeti.W1p volume Ω_cyl 2) = 0 by
          rw [← TauCeti.W1p.valueL_apply, map_zero]]
      exact (Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))))).mono fun x hx ↦ hx.symm
  have hwt : IntegrableOn (fun x ↦ (rep x 0) ^ 2 / x 0)
      (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (rep x 0) ^ 2 / x 0)
        (volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((hu₀_cont.pow 2).measurable.div
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).aestronglyMeasurable
    refine IntegrableOn.of_bound Ω_cyl_volume_lt_top hm (15 ^ 4 / 10 : ℝ) ?_
    filter_upwards [ae_restrict_mem Ω_cyl.isOpen.measurableSet] with x hx
    rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hx
    have h1 : 0 ≤ x 0 * (15 - x 0) := by nlinarith [hx.1.1, hx.1.2]
    have h2 : x 0 * (15 - x 0) ≤ 15 ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have hnum : (rep x 0) ^ 2 ≤ 15 ^ 4 := by
      change (x 0 * (15 - x 0)) ^ 2 ≤ 15 ^ 4; nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by linarith [hx.1.1])]
    calc (rep x 0) ^ 2 / x 0
        ≤ 15 ^ 4 / x 0 := div_le_div_of_nonneg_right hnum (by linarith [hx.1.1])
      _ ≤ 15 ^ 4 / 10 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hx.1.1.le
  have hΓ₀_meas : MeasurableSet Γ₀ :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet
  have hΓD_meas : MeasurableSet Γ_D :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet
  let s : AxisymmetricSobolevSpace Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D φBar :=
    AxisymmetricSobolevSpace.ofContinuousRep Ω_cyl_isBoundedLipschitzDomain sob rep
      hrep_cont.continuousOn hrep_ae hΓ₀_meas
      (fun x hx ↦ by simp [rep, u₀, show x 0 = 0 from hx]) hΓD_meas
      (fun x hx ↦ by ext i; fin_cases i <;> simp [rep, u₀, φBar, show x 0 = 15 from hx]) hwt
  refine ⟨s, fun h0 ↦ ?_, (mem_axSobolevSubmodule_iff s.sobolev).mpr ⟨s, rfl⟩⟩
  have hval0 : TauCeti.W1p.value (sob 0) = 0 := by
    have hs0 : s.sobolev = sob := AxisymmetricSobolevSpace.ofContinuousRep_sobolev ..
    rw [← hs0, h0, PiLp.zero_apply, TauCeti.W1p.value_zero]
  have hae0 : ∀ᵐ x ∂volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))), u₀ x = 0 := by
    filter_upwards [hrep_ae 0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))))] with x hx hz
    have hx' : rep x 0 = TauCeti.W1p.value (sob 0) x := hx
    rw [hval0] at hx'
    calc u₀ x = rep x 0 := rfl
      _ = (0 : Lp ℝ 2 (volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))))) x := hx'
      _ = 0 := hz
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(12 : ℝ), 5]
  have hp0 : p 0 = 12 := rfl
  have hp1 : p 1 = 5 := rfl
  have hB_sub : Metric.ball p 1 ⊆ (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0 : |x 0 - 12| < 1 := by
      calc |x 0 - 12| = |(x - p) 0| := by rw [PiLp.sub_apply, hp0]
        _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) 0
        _ < 1 := hx
    have hx1 : |x 1 - 5| < 1 := by
      calc |x 1 - 5| = |(x - p) 1| := by rw [PiLp.sub_apply, hp1]
        _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) 1
        _ < 1 := hx
    rw [abs_lt] at hx0 hx1
    rw [SetLike.mem_coe, mem_Ω_cyl_iff, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB_ne0 : Metric.ball p 1 ⊆ {x | ¬u₀ x = 0} := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0 : |x 0 - 12| < 1 := by
      calc |x 0 - 12| = |(x - p) 0| := by rw [PiLp.sub_apply, hp0]
        _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) 0
        _ < 1 := hx
    rw [abs_lt] at hx0
    have hpos : 0 < u₀ x := by dsimp only [u₀]; nlinarith [hx0.1, hx0.2]
    exact hpos.ne'
  have hnull : volume (Metric.ball p 1) = 0 := by
    have hres : volume.restrict (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) (Metric.ball p 1) = 0 :=
      measure_mono_null hB_ne0 hae0
    rwa [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr hB_sub] at hres
  exact (Metric.measure_ball_pos volume p one_pos).ne' hnull

/-- Contrast with `axisymmetricSobolev_nontrivial_witness`: a non-zero constant vector field is
excluded from `axSobolevSubmodule Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D` because its radial
partial Sobolev trace on `Γ_D ∩ frontier Ω_cyl` must vanish surface-a.e. -/
theorem constW1pVec_not_mem_axSobolevSubmodule :
    let Γ₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let Γ_D : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 15}
    TauCeti.PDE.constW1pVec Ω_cyl_volume_lt_top (WithLp.toLp 2 ![1, 0]) ∉
      axSobolevSubmodule Ω_cyl Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D := by
  intro Γ₀ Γ_D hmem
  have hdir := axSobolevSubmodule_le_mixedDirichletSubmodule Ω_cyl_isBoundedLipschitzDomain Γ₀ Γ_D
    hmem
  rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff] at hdir
  have hzero : TauCeti.PDE.partialBoundaryTraceL (by norm_num : (0 : ℕ) < 2)
      Ω_cyl_isBoundedLipschitzDomain Γ_D
      (TauCeti.PDE.constW1p Ω_cyl_volume_lt_top (1 : ℝ)) = 0 := by
    have h0 := congrArg (fun f ↦ f (0 : Fin 2)) hdir
    rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply,
      TauCeti.PDE.constW1pVec_apply] at h0
    exact h0
  have h10 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        Γ_D] 0 := by
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hzero,
      TauCeti.PDE.partialBoundaryTraceL_ae_eq (by norm_num : (0 : ℕ) < 2)
        Ω_cyl_isBoundedLipschitzDomain Γ_D (TauCeti.PDE.constW1p Ω_cyl_volume_lt_top (1 : ℝ)),
      ae_restrict_of_ae (TauCeti.PDE.frontierTraceEuclidL_constW1p_ae (by norm_num : (0 : ℕ) < 2)
        Ω_cyl_isBoundedLipschitzDomain Ω_cyl_volume_lt_top (1 : ℝ))] with x h1 h2 h3
    exact h3.symm.trans (h2.symm.trans h1)
  have hnull : (TauCeti.PDE.euclideanSurfaceMeasure
      (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2)))) Γ_D = 0 := by
    rw [← Measure.restrict_apply_univ]
    have huniv :
        {x : EuclideanSpace ℝ (Fin 2) | ¬((1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)} =
          Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Pi.zero_apply]
      exact one_ne_zero
    rw [← huniv]
    exact ae_iff.mp h10
  have hΓD_meas : MeasurableSet Γ_D :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hΓD_meas] at hnull
  change (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
    (Γ_D ∩ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2)))) = 0 at hnull
  let ι : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![15, 5 + t 0]
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    have h0 : (ι a - ι b) 0 = 0 := by
      rw [PiLp.sub_apply]; change (15 : ℝ) - 15 = 0; ring
    have h1 : (ι a - ι b) 1 = a 0 - b 0 := by
      rw [PiLp.sub_apply]; change (5 + a 0) - (5 + b 0) = a 0 - b 0; ring
    have h0' : (a - b) 0 = a 0 - b 0 := by rw [PiLp.sub_apply]
    rw [h0, h1, h0']
    simp only [Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, zero_add, sq_abs]
  have hι_sub : ι '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆
      Γ_D ∩ frontier (Ω_cyl : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at ht
    have ht0 : |t 0| < 1 := by
      calc |t 0| = ‖t 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖t‖ := PiLp.norm_apply_le t 0
        _ < 1 := ht
    rw [abs_lt] at ht0
    have hι0 : (ι t) 0 = 15 := rfl
    have hι1 : (ι t) 1 = 5 + t 0 := rfl
    refine ⟨hι0, ?_⟩
    rw [mem_frontier_Ω_cyl_iff, hι0, hι1, Set.mem_Icc, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩,
      fun ⟨⟨_, hlt⟩, _⟩ ↦ by linarith [hlt]⟩
  have hball_null : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      (ι '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 :=
    measure_mono_null hι_sub hnull
  rw [hι_iso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1] at hball_null
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne' hball_null

/-- Full equivalence between `axSobolevSubmodule` and `TauCeti.PDE.mixedDirichletSubmodule` on the
hollow cylinder meridian `Ω_cyl` (which is bounded away from the symmetry axis `x 0 = 0`),
without any continuity assumption. -/
theorem axSobolevSubmodule_Ω_cyl_eq_mixedDirichlet (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    axSobolevSubmodule Ω_cyl Ω_cyl_isBoundedLipschitzDomain {x | x 0 = 0} Γ_D =
      TauCeti.PDE.mixedDirichletSubmodule (by norm_num : (0 : ℕ) < 2)
        Ω_cyl_isBoundedLipschitzDomain Γ_D := by
  refine axSobolevSubmodule_eq_mixedDirichletSubmodule_of_disjoint Ω_cyl_isBoundedLipschitzDomain
    Γ_D (r := 10) (by norm_num) (fun x hx ↦ ?_) (Set.disjoint_left.mpr fun x hfr hx0 ↦ ?_)
  · rw [SetLike.mem_coe, mem_Ω_cyl_iff] at hx
    exact hx.1.1.le
  · rw [mem_frontier_Ω_cyl_iff, Set.mem_Icc] at hfr
    have hx0' : x 0 = 0 := hx0
    linarith [hfr.1.1]

/-! ### 2. Table 2 Linear Hardening & Hencky–Cam-Clay KKT Witness (Section 6) -/

/-- Linear hardening specialization (`κ = 0`) of `henckyHardeningEnergy` (Section 6). -/
theorem henckyHardeningEnergy_linear_of_kappa_zero
    (K G H α : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) :
    henckyHardeningEnergy K G H 0 α εe z =
      (K / 2) * (εe.trace) ^ 2 + G * (deviatoricNorm εe) ^ 2 + (H / 2) * z ^ 2 := by
  rw [henckyHardeningEnergy_eq]; ring

/-- Joint non-vacuity witness for the Section 6 Table 2 material parameters (`E = 1.375e9`,
`ν = 0.375`, `H = 765e6`, `m = 1`, `p₀c = 24e7`) satisfying Modified Cam-Clay yielding,
zero plastic volumetric gradient, KKT complementarity, and strictly positive dissipation. -/
theorem table2_mcc_hencky_kkt_witness :
    let E : ℝ := 1.375e9; let ν : ℝ := 0.375
    let K : ℝ := E / (3 * (1 - 2 * ν)); let G : ℝ := E / (2 * (1 + ν))
    let H : ℝ := 765e6; let m : ℝ := 1; let p₀c : ℝ := 24e7
    let ξ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5 * p₀c / 6, p₀c / 3, p₀c / 3]
    0 < K ∧ 0 < G ∧ 0 < H ∧ ξ.IsSymm ∧ meanStress ξ = p₀c / 2 ∧
      vonMisesStress ξ = m * (p₀c / 2) ∧ modifiedCamClayYield m p₀c ξ 0 = 0 ∧
      (mccStressGrad m p₀c ξ 0).trace = 0 ∧ mccStressGrad m p₀c ξ 0 ≠ 0 ∧
      Elasticity.IsKuhnTuckerPlastic 1 (modifiedCamClayYield m p₀c ξ 0) ∧
      0 < plasticDissipation 1 ξ 0 (1 • mccStressGrad m p₀c ξ 0) (-(1 * (-p₀c / 2))) := by
  intro E ν K G H m p₀c ξ
  have htr_ξ : ξ.trace = 3 / 2 * p₀c := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num [ξ, p₀c]
  have hmean : meanStress ξ = p₀c / 2 := by rw [meanStress_def, htr_ξ]; ring
  have hnorm_sq : ‖ξ‖ ^ 2 = 11 / 12 * p₀c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, ξ, p₀c]; norm_num
  have hdev_sq : ‖Elasticity.deviatoric ξ‖ ^ 2 = p₀c ^ 2 / 6 := by
    have h := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric ξ
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h; rw [hnorm_sq, htr_ξ] at h; linarith
  have hvm : vonMisesStress ξ = m * (p₀c / 2) := by
    have hvm_nn : 0 ≤ vonMisesStress ξ := by rw [vonMisesStress_def, deviatoricNorm_def]; positivity
    have hvm_sq : (vonMisesStress ξ) ^ 2 = (m * (p₀c / 2)) ^ 2 := by
      rw [vonMisesStress_def, deviatoricNorm_def, mul_pow, Real.sq_sqrt (by norm_num), hdev_sq]
      norm_num [m, p₀c]
    nlinarith [sq_nonneg (vonMisesStress ξ - m * (p₀c / 2)),
      show 0 ≤ m * (p₀c / 2) by norm_num [m, p₀c]]
  have hyield : modifiedCamClayYield m p₀c ξ 0 = 0 := by
    rw [modifiedCamClayYield_def, hmean, hvm]; norm_num [m, p₀c]
  have hgrad_ne : mccStressGrad m p₀c ξ 0 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [mccStressGrad_def, hmean, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Elasticity.deviatoric_apply, Matrix.trace_diagonal, Fin.sum_univ_three] at h00
    norm_num [ξ, m, p₀c] at h00
  have hdiss :
      0 < plasticDissipation 1 ξ 0 (1 • mccStressGrad m p₀c ξ 0) (-(1 * (-p₀c / 2))) := by
    rw [plasticDissipation_def, one_smul, mccStressGrad_def, inner_add_right,
      real_inner_comm ((3 / m ^ 2) • Elasticity.deviatoric ξ) ξ,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm ξ (Elasticity.deviatoric ξ), Elasticity.frobenius_inner_deviatoric_right,
      real_inner_self_eq_norm_sq, real_inner_comm (_ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm ξ (1 : Matrix (Fin 3) (Fin 3) ℝ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_one, Matrix.trace_transpose, htr_ξ, hmean, hdev_sq]; norm_num [m, p₀c]
  exact ⟨by norm_num [K, E, ν], by norm_num [G, E, ν], by norm_num [H], Matrix.isSymm_diagonal _,
    hmean, hvm, hyield, by rw [trace_mccStressGrad, hmean]; norm_num [p₀c], hgrad_ne,
    by rw [Elasticity.isKuhnTuckerPlastic_iff, hyield]; norm_num, hdiss⟩

/-! ### 3. Full Appendix B.1 Internal Force Integrand Fréchet Derivative -/

private noncomputable def matLinCLM {ι : Type*} [Fintype ι] (f : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (hadd : ∀ A B, f (A + B) = f A + f B) (hsmul : ∀ (c : ℝ) A, f (c • A) = c • f A) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := hadd, map_smul' := hsmul } : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)

private noncomputable def matEntryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun M : Matrix ι ι ℝ ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ)

private theorem differentiableAt_det_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : DifferentiableAt ℝ (Matrix.det : Matrix ι ι ℝ → ℝ) A := by
  rw [show (Matrix.det : Matrix ι ι ℝ → ℝ) = fun M ↦
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i from
    funext fun M ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (HasFDerivAt.finsetProd fun i _ ↦
    (matEntryCLM (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private theorem isBoundedBilinearMap_matMul {ι : Type*} [Fintype ι] :
    IsBoundedBilinearMap ℝ (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul; smul_left c A B := Matrix.smul_mul c A B
  add_right := Matrix.mul_add; smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

private theorem isBoundedBilinearMap_doubleContract {ι : Type*} [Fintype ι] :
    IsBoundedBilinearMap ℝ (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ doubleContract p.1 p.2) where
  add_left A₁ A₂ B := by simp only [doubleContract_def, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
  smul_left c A B := by simp only [doubleContract_def, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  add_right A B₁ B₂ := by simp only [doubleContract_def, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]
  smul_right c A B := by
    simp only [doubleContract_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    rw [one_mul, doubleContract_def, ← Matrix.frobenius_real_inner_eq_sum_mul]
    exact abs_real_inner_le_norm A B⟩

private theorem hasFDerivAt_matrix_inv_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : IsUnit X.det) :
    HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (matLinCLM (fun dY ↦ -(X⁻¹ * dY * X⁻¹))
        (fun A B ↦ by simp only [Matrix.mul_add, Matrix.add_mul, neg_add])
        (fun c A ↦ by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_neg])) X := by
  have hdet := differentiableAt_det_mat X
  have hinv_diff : DifferentiableAt ℝ (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) X := by
    rw [show (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
        fun M ↦ ∑ i : ι, ∑ j : ι, (M.det⁻¹ * M.adjugate i j) • Matrix.single i j (1 : ℝ) from
      funext fun M ↦ by ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and,
        Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      ((hdet.inv hX.ne_zero).mul (Matrix.differentiableAt_adjugate_apply id X
        (fun k l ↦ (matEntryCLM k l).differentiableAt) i j)).smul_const _
  have hprod_const : (fun M : Matrix ι ι ℝ ↦ M * M⁻¹) =ᶠ[nhds X] fun _ ↦ 1 :=
    ((hdet.continuousAt.eventually_ne hX.ne_zero).mono fun _ h ↦
      isUnit_iff_ne_zero.mpr h).mono fun M hM ↦ Matrix.mul_nonsing_inv M hM
  have hprod_deriv := (isBoundedBilinearMap_matMul.hasFDerivAt (X, X⁻¹)).comp X
    ((ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)).hasFDerivAt.prodMk hinv_diff.hasFDerivAt)
  have huniq := (hprod_deriv.congr_of_eventuallyEq hprod_const.symm).unique
    (hasFDerivAt_const (1 : Matrix ι ι ℝ) X)
  refine hinv_diff.hasFDerivAt.congr_fderiv ?_; ext dY
  have hlin : X * fderiv ℝ Inv.inv X dY + dY * X⁻¹ = 0 := by
    have h0 := DFunLike.congr_fun huniq dY
    rw [ContinuousLinearMap.comp_apply, isBoundedBilinearMap_matMul.deriv_apply] at h0
    change X * fderiv ℝ Inv.inv X dY + dY * X⁻¹ = 0 at h0; exact h0
  have hmul := congrArg (X⁻¹ * ·) hlin
  rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul X hX,
    Matrix.one_mul] at hmul
  rw [eq_neg_of_add_eq_zero_left hmul]; simp [matLinCLM, Matrix.mul_assoc]

private theorem hasFDerivAt_bOf {ι : Type*} [Fintype ι] (G_int_inv g_t X : Matrix ι ι ℝ) :
    HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv * Yᵀ * g_t)
      (fderiv ℝ (fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv * Yᵀ * g_t) X) X := by
  let L₁ := matLinCLM (· * G_int_inv) (fun A B ↦ Matrix.add_mul A B _)
    (fun c A ↦ Matrix.smul_mul c A _)
  let L₂ := matLinCLM (fun Y ↦ Yᵀ * g_t)
    (fun A B ↦ by rw [Matrix.transpose_add, Matrix.add_mul])
    (fun c A ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul])
  have hcomp := (isBoundedBilinearMap_matMul.hasFDerivAt (L₁ X, L₂ X)).comp X
    (L₁.hasFDerivAt.prodMk L₂.hasFDerivAt)
  rw [show (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) ∘ (fun Y ↦ (L₁ Y, L₂ Y)) =
      fun Y ↦ Y * G_int_inv * Yᵀ * g_t from
    funext fun Y ↦ by simp [L₁, L₂, matLinCLM, Matrix.mul_assoc]] at hcomp
  exact hcomp.differentiableAt.hasFDerivAt

private theorem sum_pair_mul_sum_pair {ι : Type*} [Fintype ι]
    (u : ι → ι → ℝ) (B : Elasticity.FourthOrderTensor ι) (H : Matrix ι ι ℝ) :
    (∑ g : ι, ∑ h : ι, u g h * ∑ c : ι, ∑ d : ι, B g h c d * H c d) =
      ∑ c : ι, ∑ d : ι, (∑ g : ι, ∑ h : ι, u g h * B g h c d) * H c d := by
  simp_rw [Finset.mul_sum]
  rw [show (∑ g : ι, ∑ h : ι, ∑ c : ι, ∑ d : ι, u g h * (B g h c d * H c d)) =
      ∑ g : ι, ∑ c : ι, ∑ d : ι, ∑ h : ι, u g h * (B g h c d * H c d) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  simp_rw [Finset.sum_mul, mul_assoc]

private theorem applyMatrix_comp2_sum {ι : Type*} [Fintype ι]
    (u : ι → ι → ℝ) (L B : Elasticity.FourthOrderTensor ι) (H : Matrix ι ι ℝ) :
    (∑ e : ι, ∑ f : ι, u e f * Elasticity.applyMatrix L (Elasticity.applyMatrix B H) e f) =
      ∑ c : ι, ∑ d : ι,
        (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, u e f * L e f g h * B g h c d) * H c d := by
  simp only [Elasticity.applyMatrix_apply]; simp_rw [fun e f ↦ sum_pair_mul_sum_pair (L e f) B H]
  rw [sum_pair_mul_sum_pair u (fun e f c d ↦ ∑ g : ι, ∑ h : ι, L e f g h * B g h c d) H]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ congrArg (· * H c d) ?_
  simp only [Finset.mul_sum, mul_assoc]

private theorem spatialTangentA_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jp : ℝ) (GinvX ζ : Matrix ι ι ℝ)
    (Dalg deps L B : Elasticity.FourthOrderTensor ι) (H : Matrix ι ι ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      GinvX a b * spatialTangentA Jp ζ Dalg deps L B a b c d * H c d) =
      Jp * (-doubleContract (GinvX * H) ζ + doubleContract GinvX ζ * H.trace +
        (1 / 2 : ℝ) * (doubleContract GinvX
          (Elasticity.applyMatrix Dalg (Elasticity.applyMatrix L (Elasticity.applyMatrix B H))) -
          doubleContract GinvX ζ *
            (Elasticity.applyMatrix deps
              (Elasticity.applyMatrix L (Elasticity.applyMatrix B H))).trace)) := by
  let LBH := Elasticity.applyMatrix L (Elasticity.applyMatrix B H)
  have h1 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      GinvX a b * (-ζ a d * (1 : Matrix ι ι ℝ) c b) * H c d) = -doubleContract (GinvX * H) ζ := by
    rw [doubleContract_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (∑ b : ι, ∑ c : ι, ∑ d : ι, GinvX a b * (-ζ a d * (1 : Matrix ι ι ℝ) c b) * H c d) =
        ∑ b : ι, ∑ d : ι, -(GinvX a b * H b d * ζ a d) from Finset.sum_congr rfl fun b _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ ↦ by
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [Matrix.one_apply_ne hcb])
          (fun hb ↦ absurd (Finset.mem_univ b) hb)]; simp; ring), Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have h2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      GinvX a b * (ζ a b * (1 : Matrix ι ι ℝ) c d) * H c d) = doubleContract GinvX ζ * H.trace := by
    rw [doubleContract_def, Matrix.trace]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [Matrix.one_apply_ne hdc.symm])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    simp only [Matrix.one_apply_eq, mul_one, Matrix.diag_apply]
  have h3 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, GinvX a b * (∑ e : ι, ∑ f : ι, ∑ g : ι,
      ∑ h : ι, Dalg a b e f * L e f g h * B g h c d) * H c d) =
      doubleContract GinvX (Elasticity.applyMatrix Dalg LBH) := by
    rw [doubleContract_def]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Elasticity.applyMatrix_apply, applyMatrix_comp2_sum (Dalg a b) L B H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have h4 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, GinvX a b * (ζ a b * ∑ e : ι, ∑ f : ι, ∑ g : ι,
      ∑ h : ι, (∑ m : ι, deps m m e f) * L e f g h * B g h c d) * H c d) =
      doubleContract GinvX ζ * (Elasticity.applyMatrix deps LBH).trace := by
    have htr : (Elasticity.applyMatrix deps LBH).trace =
        ∑ c : ι, ∑ d : ι, (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
          (∑ m : ι, deps m m e f) * L e f g h * B g h c d) * H c d := by
      rw [Matrix.trace, show (∑ m : ι, (Elasticity.applyMatrix deps LBH).diag m) =
          ∑ e : ι, ∑ f : ι, (∑ m : ι, deps m m e f) * LBH e f from by
        simp_rw [Matrix.diag_apply, Elasticity.applyMatrix_apply deps]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)]
      exact applyMatrix_comp2_sum (fun e f ↦ ∑ m : ι, deps m m e f) L B H
    rw [htr, doubleContract_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : ∀ a b c d, GinvX a b * spatialTangentA Jp ζ Dalg deps L B a b c d * H c d =
      Jp * (GinvX a b * (-ζ a d * (1 : Matrix ι ι ℝ) c b) * H c d) +
      Jp * (GinvX a b * (ζ a b * (1 : Matrix ι ι ℝ) c d) * H c d) +
      Jp * (1 / 2 : ℝ) * (GinvX a b * (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
        Dalg a b e f * L e f g h * B g h c d) * H c d) -
      Jp * (1 / 2 : ℝ) * (GinvX a b * (ζ a b * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
        (∑ m : ι, deps m m e f) * L e f g h * B g h c d) * H c d) := fun a b c d ↦ by
    rw [spatialTangentA_apply, show (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
        (Dalg a b e f - ζ a b * ∑ m : ι, deps m m e f) * L e f g h * B g h c d) =
        (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, Dalg a b e f * L e f g h * B g h c d) -
          ζ a b * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
            (∑ m : ι, deps m m e f) * L e f g h * B g h c d from by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]]; ring
  have pull (c : ℝ) (f : ι → ι → ι → ι → ℝ) : (∑ a, ∑ b, ∑ k, ∑ l, c * f a b k l) =
      c * ∑ a, ∑ b, ∑ k, ∑ l, f a b k l := by simp_rw [← Finset.mul_sum]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [pull, pull, pull, pull, h1, h2, h3, h4]; ring

/-- Full Appendix B.1 Fréchet derivative of the internal force integrand `J^p (G₀_test X⁻¹ : ζ)`
along `H * X` equals the double contraction with `spatialTangentA`
(`eq:internal_force_vector_linearised_components_1`, `MainArxiv.tex` lines 3028–3273). -/
theorem internalForceIntegrand_fderiv_eq_spatialTangentA
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ G_int_inv g_t G₀_test X H : Matrix ι ι ℝ)
    (log_b ε_of_tr ζ_of : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (L deps_depsTr Dalg : Elasticity.FourthOrderTensor ι)
    (hX : IsUnit X.det) (hg_symm : g_t.IsSymm) (hg_det : IsUnit g_t.det)
    (hlog : DifferentiableAt ℝ log_b (X * G_int_inv * Xᵀ * g_t))
    (hε : DifferentiableAt ℝ ε_of_tr ((1 / 2 : ℝ) • log_b (X * G_int_inv * Xᵀ * g_t)))
    (hζ : DifferentiableAt ℝ ζ_of ((1 / 2 : ℝ) • log_b (X * G_int_inv * Xᵀ * g_t)))
    (hL : ∀ M, fderiv ℝ log_b (X * G_int_inv * Xᵀ * g_t) M = Elasticity.applyMatrix L M)
    (hdeps : ∀ M,
      fderiv ℝ ε_of_tr ((1 / 2 : ℝ) • log_b (X * G_int_inv * Xᵀ * g_t)) M =
        Elasticity.applyMatrix deps_depsTr M)
    (hDalg : ∀ M,
      fderiv ℝ ζ_of ((1 / 2 : ℝ) • log_b (X * G_int_inv * Xᵀ * g_t)) M =
        Elasticity.applyMatrix Dalg M) :
    let b_of : Matrix ι ι ℝ → Matrix ι ι ℝ := fun Y ↦ Y * G_int_inv * Yᵀ * g_t
    let ε_tr : Matrix ι ι ℝ → Matrix ι ι ℝ := fun Y ↦ (1 / 2 : ℝ) • log_b (b_of Y)
    let Jp : Matrix ι ι ℝ → ℝ := fun Y ↦
      curvilinearJacobian G₀ Gₜ Y * Real.exp (-(ε_of_tr (ε_tr Y)).trace)
    let ζ : Matrix ι ι ℝ → Matrix ι ι ℝ := fun Y ↦ ζ_of (ε_tr Y)
    fderiv ℝ (fun Y ↦ Jp Y * doubleContract (G₀_test * Y⁻¹) (ζ Y)) X (H * X) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (G₀_test * X⁻¹) a b *
          spatialTangentA (Jp X) (ζ X) Dalg deps_depsTr L (fourthOrderB (b_of X) g_t) a b c d *
          H c d := by
  intro b_of ε_tr Jp ζ
  let B := fourthOrderB (b_of X) g_t
  let dB : Elasticity.FourthOrderTensor ι := fun g h c A ↦ ∑ d : ι, B g h c d * X⁻¹ A d
  have hb_has := hasFDerivAt_bOf G_int_inv g_t X
  have hdB : ∀ M, fderiv ℝ b_of X M = Elasticity.applyMatrix dB M := fun M ↦ by
    ext g h
    have hdir := fourthOrderB_directional_deriv G_int_inv g_t X (M * X⁻¹) hg_symm hg_det g h
    rw [show (M * X⁻¹) * X = M by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul X hX, Matrix.mul_one]] at hdir
    rw [hdir, Elasticity.applyMatrix_apply]; simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun A _ ↦ ?_)
    simp only [dB, Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hdB_HX : Elasticity.applyMatrix dB (H * X) = Elasticity.applyMatrix B H := by
    ext g h; simp only [Elasticity.applyMatrix_apply, dB, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
    have hk : ∀ i : ι, ∑ x : ι, B g h c i * X⁻¹ x i * (H c d * X d x) =
        B g h c i * H c d * (1 : Matrix ι ι ℝ) d i := fun i ↦ by
      rw [← Matrix.mul_nonsing_inv X hX, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hk i, Finset.sum_eq_single d
      (fun i _ hid ↦ by simp [Matrix.one_apply_ne hid.symm])
      (fun hd ↦ absurd (Finset.mem_univ d) hd)]; simp
  have hεtr_has := (hlog.hasFDerivAt.comp X hb_has).const_smul (1 / 2 : ℝ)
  let hG0L := matLinCLM (G₀_test * ·) (Matrix.mul_add G₀_test) (Matrix.mul_smul G₀_test)
  have hf_has := (isBoundedBilinearMap_doubleContract.hasFDerivAt (G₀_test * X⁻¹, ζ X)).comp X
    ((hG0L.hasFDerivAt.comp X (hasFDerivAt_matrix_inv_frob hX)).prodMk
      (hζ.hasFDerivAt.comp X hεtr_has))
  let c_jac : ℝ := Real.sqrt Gₜ.det / Real.sqrt G₀.det
  have hJ_has : HasFDerivAt (fun Y ↦ curvilinearJacobian G₀ Gₜ Y)
      (c_jac • fderiv ℝ (Matrix.det : Matrix ι ι ℝ → ℝ) X) X := by
    rw [show (fun Y ↦ curvilinearJacobian G₀ Gₜ Y) = fun Y ↦ c_jac • Y.det from
      funext fun Y ↦ by rw [curvilinearJacobian_def, smul_eq_mul, mul_comm]]
    exact (differentiableAt_det_mat X).hasFDerivAt.const_smul c_jac
  have hJp_diff : DifferentiableAt ℝ Jp X := (hJ_has.mul
    (((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℝ)).hasFDerivAt.comp X
      (hε.hasFDerivAt.comp X hεtr_has)).neg.exp)).differentiableAt
  have hfd_eq := DFunLike.congr_fun (hJp_diff.hasFDerivAt.mul hf_has).fderiv (H * X)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    isBoundedBilinearMap_doubleContract.deriv_apply, ContinuousLinearMap.comp_apply] at hfd_eq
  change fderiv ℝ (fun Y ↦ Jp Y * doubleContract (G₀_test * Y⁻¹) (ζ Y)) X (H * X) =
    Jp X * (doubleContract (G₀_test * X⁻¹) ((fderiv ℝ ζ_of (ε_tr X)) ((1 / 2 : ℝ) •
      ((fderiv ℝ log_b (b_of X)) (fderiv ℝ b_of X (H * X))))) +
      doubleContract (hG0L (-(X⁻¹ * (H * X) * X⁻¹))) (ζ X)) +
      doubleContract (G₀_test * X⁻¹) (ζ X) * fderiv ℝ Jp X (H * X) at hfd_eq
  have hJp_deriv : fderiv ℝ Jp X (H * X) = Jp X * (H.trace - (1 / 2 : ℝ) *
      (Elasticity.applyMatrix deps_depsTr
        (Elasticity.applyMatrix L (Elasticity.applyMatrix B H))).trace) := by
    have hp := plasticJacobian_deriv_identity G₀ Gₜ b_of log_b ε_of_tr dB L deps_depsTr X (H * X)
      hX hb_has.differentiableAt hlog hε hdB hL hdeps
    have htr1 : doubleContract (X⁻¹)ᵀ (H * X) = H.trace := by
      rw [show doubleContract (X⁻¹)ᵀ (H * X) = (X⁻¹ * (H * X)).trace from by
        rw [doubleContract_def, Matrix.trace, Finset.sum_comm]; refine Finset.sum_congr rfl
          fun _ _ ↦ by simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply],
        ← Matrix.mul_assoc X⁻¹ H X, Matrix.trace_mul_comm (X⁻¹ * H) X,
        ← Matrix.mul_assoc X X⁻¹ H, Matrix.mul_nonsing_inv X hX, Matrix.one_mul]
    let T := Elasticity.tensorComp (Elasticity.tensorComp deps_depsTr L) dB
    have htr2 : doubleContract (trace12 T) (H * X) =
        (Elasticity.applyMatrix deps_depsTr
          (Elasticity.applyMatrix L (Elasticity.applyMatrix B H))).trace := by
      rw [show doubleContract (trace12 T) (H * X) =
            (Elasticity.applyMatrix T (H * X)).trace from by
          simp only [doubleContract_def, trace12_apply, Matrix.trace, Matrix.diag_apply,
            Elasticity.applyMatrix_apply, Finset.sum_mul]
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm,
        Elasticity.applyMatrix_tensorComp, Elasticity.applyMatrix_tensorComp, hdB_HX]
    have hsplit : doubleContract ((X⁻¹)ᵀ - (1 / 2 : ℝ) • trace12 T) (H * X) =
        doubleContract (X⁻¹)ᵀ (H * X) - (1 / 2 : ℝ) * doubleContract (trace12 T) (H * X) := by
      simp only [doubleContract_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hp, hsplit, htr1, htr2]
  have hA_deriv : doubleContract (hG0L (-(X⁻¹ * (H * X) * X⁻¹))) (ζ X) =
      -doubleContract (G₀_test * X⁻¹ * H) (ζ X) := by
    rw [show hG0L (-(X⁻¹ * (H * X) * X⁻¹)) = -(G₀_test * X⁻¹ * H) from by
      change G₀_test * -(X⁻¹ * (H * X) * X⁻¹) = -(G₀_test * X⁻¹ * H)
      rw [Matrix.mul_neg, Matrix.mul_assoc X⁻¹ (H * X) X⁻¹, Matrix.mul_assoc H X X⁻¹,
        Matrix.mul_nonsing_inv X hX, Matrix.mul_one, Matrix.mul_assoc],
      doubleContract_def, doubleContract_def]
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hζ_deriv : doubleContract (G₀_test * X⁻¹) ((fderiv ℝ ζ_of (ε_tr X)) ((1 / 2 : ℝ) •
      ((fderiv ℝ log_b (b_of X)) (fderiv ℝ b_of X (H * X))))) = (1 / 2 : ℝ) *
      doubleContract (G₀_test * X⁻¹) (Elasticity.applyMatrix Dalg
        (Elasticity.applyMatrix L (Elasticity.applyMatrix B H))) := by
    have hb_dir : fderiv ℝ b_of X (H * X) = Elasticity.applyMatrix B H := by
      ext g h; rw [Elasticity.applyMatrix_apply]
      exact fourthOrderB_directional_deriv G_int_inv g_t X H hg_symm hg_det g h
    rw [hb_dir, hL, ContinuousLinearMap.map_smul, hDalg, doubleContract_def, doubleContract_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hfd_eq, hA_deriv, hζ_deriv, hJp_deriv,
    spatialTangentA_sum (Jp X) (G₀_test * X⁻¹) (ζ X) Dalg deps_depsTr L B H]; ring

/-! ### 4. Appendix A Time-Rate `∂X/∂t` & Section 5.1 Axisymmetric Surfaces -/

private theorem vec_eq_sum_single {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    v = ∑ k : Fin D, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext K; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]; rw [Finset.sum_eq_single K] <;> simp +contextual [Ne.symm]

/-- Appendix A time derivative of the curvilinear deformation gradient basis representation
`∂/∂t (∑_a X^a_A g_a(xₜ)) = ∑_a V^a|_A g_a(xₜ)` (`MainArxiv.tex` lines 2634–2654). -/
theorem timeDeriv_curvilinearDefGrad_basis {D : ℕ}
    {Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xₜ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {X : ℝ → Matrix (Fin D) (Fin D) ℝ}
    {V : ℝ → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin D)} {t : ℝ} {A : Fin D}
    (hΦₜ : ContDiffAt ℝ 2 Φₜ (xₜ t x₀))
    (hJₜ : IsUnit (Curvilinear.jacobianMatrix Φₜ (xₜ t x₀)).det)
    (hxₜ : ∀ b : Fin D, HasDerivAt (fun s ↦ xₜ s x₀ b) (V t b x₀) t)
    (hX : ∀ a : Fin D, HasDerivAt (fun s ↦ X s a A) (Curvilinear.partialDeriv A (V t a) x₀) t) :
    HasDerivAt (fun s ↦ ∑ a : Fin D, X s a A • covariantBasis Φₜ (xₜ s x₀) a)
      (∑ a : Fin D,
        twoPointCovariantGrad Φₜ (xₜ t) (fun _ ↦ X t) (V t) x₀ a A •
          covariantBasis Φₜ (xₜ t x₀) a) t := by
  have hx_vec : HasDerivAt (fun s ↦ xₜ s x₀)
      (∑ b : Fin D, V t b x₀ • EuclideanSpace.single b (1 : ℝ)) t := by
    rw [show (fun s ↦ xₜ s x₀) = fun s ↦ ∑ b, xₜ s x₀ b • EuclideanSpace.single b (1 : ℝ)
      from funext fun s ↦ vec_eq_sum_single _]
    exact HasDerivAt.fun_sum fun b _ ↦ (hxₜ b).smul_const _
  have hcov_diff (a : Fin D) : DifferentiableAt ℝ (fun y ↦ covariantBasis Φₜ y a) (xₜ t x₀) := by
    rw [show (fun y ↦ covariantBasis Φₜ y a) = fun y ↦
        ∑ K, Curvilinear.jacobianMatrix Φₜ y K a • EuclideanSpace.single K (1 : ℝ) from
      funext fun y ↦ (vec_eq_sum_single _).trans (by simp [covariantBasis_apply])]
    exact DifferentiableAt.fun_sum fun K _ ↦
      (Curvilinear.differentiableAt_jacobianMatrix_entry hΦₜ K a).smul_const _
  have hcov_deriv (a : Fin D) : HasDerivAt (fun s ↦ covariantBasis Φₜ (xₜ s x₀) a)
      (∑ b, V t b x₀ • ∑ c, christoffelSymbol Φₜ (xₜ t x₀) c a b •
        covariantBasis Φₜ (xₜ t x₀) c) t := by
    refine ((hcov_diff a).hasFDerivAt.comp_hasDerivAt t hx_vec).congr_deriv ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [map_smul]; congr 1
    rw [← partialDeriv_covariantBasis hJₜ a b]; ext K
    have hK := DFunLike.congr_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) K : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).hasFDerivAt.comp
        (xₜ t x₀) (hcov_diff a).hasFDerivAt).fderiv (EuclideanSpace.single b (1 : ℝ))
    rw [ContinuousLinearMap.comp_apply] at hK
    change fderiv ℝ (fun y ↦ covariantBasis Φₜ y a K) (xₜ t x₀) (EuclideanSpace.single b 1) =
      fderiv ℝ (fun y ↦ covariantBasis Φₜ y a) (xₜ t x₀) (EuclideanSpace.single b 1) K at hK
    rw [← hK, ← Curvilinear.partialDeriv_eq_fderiv]
  refine (HasDerivAt.fun_sum fun a _ ↦ (hX a).smul (hcov_deriv a)).congr_deriv ?_
  simp only [twoPointCovariantGrad_apply, add_smul, Finset.sum_add_distrib]
  rw [add_comm]; congr 1; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun c _ ↦ ?_; simp_rw [← Finset.sum_smul]; congr 1
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [christoffelSymbol_symm hΦₜ c a b]; ring

private noncomputable abbrev proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem pd_cyl (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    Curvilinear.partialDeriv j (fun z ↦ z 0 * f (z 1)) y =
      if j = 0 then f (y 1) else if j = 1 then y 0 * f' (y 1) else 0 := by
  rw [Curvilinear.partialDeriv_eq_fderiv, show (fun z ↦ z 0 * f (z 1)) =
    ⇑(proj3 0) * (f ∘ ⇑(proj3 1)) from rfl, ((proj3 0).hasFDerivAt.mul
      ((hf (y 1)).comp_hasFDerivAt y (proj3 1).hasFDerivAt)).fderiv]
  fin_cases j <;> simp [proj3]

private theorem jacobianMatrix_cylindrical_pt (y : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix cylindricalToCartesian y =
      !![Real.cos (y 1), -(y 0 * Real.sin (y 1)), 0;
         Real.sin (y 1), y 0 * Real.cos (y 1), 0; 0, 0, 1] := by
  ext i j; rw [Curvilinear.jacobianMatrix_apply]; fin_cases i <;> dsimp
  · rw [show (fun z ↦ cylindricalToCartesian z 0) = fun z ↦ z 0 * Real.cos (z 1) from
      funext cylindricalToCartesian_zero, pd_cyl Real.cos _ Real.hasDerivAt_cos]
    fin_cases j <;> simp
  · rw [show (fun z ↦ cylindricalToCartesian z 1) = fun z ↦ z 0 * Real.sin (z 1) from
      funext cylindricalToCartesian_one, pd_cyl Real.sin _ Real.hasDerivAt_sin]
    fin_cases j <;> simp
  · rw [show (fun z ↦ cylindricalToCartesian z 2) = fun z ↦ z 2 from
      funext cylindricalToCartesian_two, Curvilinear.partialDeriv_coord]
    fin_cases j <;> simp

/-- Section 5.1 axisymmetric surface-of-revolution cross-product projection onto the
cylindrical contravariant basis (`MainArxiv.tex` lines 1384–1401). -/
theorem axSurfaceCrossProduct_inner_contravariantBasis
    {R : ℝ} (hR : R ≠ 0) (dR dZ θ Z : ℝ) (i : Fin 3) :
    ⟪axSurfaceCrossProduct R dR dZ θ,
        contravariantBasis cylindricalToCartesian (WithLp.toLp 2 ![R, θ, Z]) i⟫_ℝ =
      ![-R * dZ, 0, R * dR] i := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R, θ, Z]
  let Jinv : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.cos θ, Real.sin θ, 0; -Real.sin θ / R, Real.cos θ / R, 0; 0, 0, 1]
  have hx0 : x 0 = R := rfl; have hx1 : x 1 = θ := rfl
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hJinv : (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ = Jinv := by
    refine Matrix.inv_eq_right_inv ?_; ext a b
    rw [Matrix.mul_apply, jacobianMatrix_cylindrical_pt, hx0, hx1, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [Jinv] <;> field_simp [hR] <;> nlinarith
  have hdet_unit : IsUnit (Curvilinear.jacobianMatrix cylindricalToCartesian x).det := by
    rw [show (Curvilinear.jacobianMatrix cylindricalToCartesian x).det = R by
      rw [jacobianMatrix_cylindrical_pt, hx0, hx1, Matrix.det_fin_three]; simp
      linear_combination R * htrig]
    exact isUnit_iff_ne_zero.mpr hR
  change ⟪axSurfaceCrossProduct R dR dZ θ, contravariantBasis cylindricalToCartesian x i⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp_rw [RCLike.inner_apply, conj_trivial, contravariantBasis_apply_eq_inv hdet_unit, hJinv,
    axSurfaceCrossProduct_def]
  fin_cases i <;> simp [Jinv]
  · linear_combination (-R * dZ) * htrig
  · field_simp [hR]; ring

/-- Section 5.1 integrated `2π` axisymmetric surface-of-revolution projection onto the
cylindrical contravariant basis (`MainArxiv.tex` lines 1384–1401). -/
theorem axSurface_integral_contravariantBasis
    {R : ℝ} (hR : R ≠ 0) (dR dZ Z : ℝ) (i : Fin 3) :
    (∫ θ in Set.Ioo 0 (2 * Real.pi),
        ⟪axSurfaceCrossProduct R dR dZ θ,
          contravariantBasis cylindricalToCartesian (WithLp.toLp 2 ![R, θ, Z]) i⟫_ℝ) =
      ![-(2 * Real.pi) * R * dZ, 0, (2 * Real.pi) * R * dR] i := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦
        axSurfaceCrossProduct_inner_contravariantBasis hR dR dZ θ Z i,
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  fin_cases i <;> simp <;> ring

end Papers.arxiv_2603_08220
