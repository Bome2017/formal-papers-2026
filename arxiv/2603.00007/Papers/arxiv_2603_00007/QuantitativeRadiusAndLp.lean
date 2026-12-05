module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00007.BoxAndRotationStability

import Papers.arxiv_2603_00007.SuccessiveMinimaPerturbation

/-!
# Quantitative Stability Radius under Rotations

This module formalizes Section 5 of Chao Wang's preprint *Quantitative Stability of the
Betke-Henk-Wills Conjecture* (`arXiv:2603.00007v1`, March 2026) under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2603_00007.boxCircumradius`: circumradius `R_{diag} = √(∑_{i=1}^d α_i^2)`
  of an axis-aligned box.
* `Papers.arxiv_2603_00007.boxIsolationDist`: lattice isolation distance
  `Δ = dist(∂K_0, ℤ^d \ K_0)`.
* `Papers.arxiv_2603_00007.inter_rotatedBox_stdLattice_subset` and
  `Papers.arxiv_2603_00007.latticePointCount_rotatedBox_le_of_lt_radius`: Step 1 of
  Theorem 5, showing `K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d` and `G(K_R, ℤ^d) ≤ G(K_0, ℤ^d)` whenever
  `‖R - I‖ < Δ / R_{diag}`.
* `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius`,
  `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_two`, and
  `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_and_ratio`: quantitative
  stability of the Betke-Henk-Wills inequality under rotations within radius `Δ / R_{diag}`
  (Section 5, Theorem 5).
* `Papers.arxiv_2603_00007.unitCube_stability_radius`: evaluation of the stability radius
  `1 / √d` for the unit cube `α_i = 1 / 2` (Section 5, Remark 6).

## Source correspondence

* Section 5, Theorem 5: `boxCircumradius`,
  `boxIsolationDist`, `inter_rotatedBox_stdLattice_subset`,
  `latticePointCount_rotatedBox_le_of_lt_radius`,
  `betkeHenkWills_rotatedBox_of_lt_radius`,
  `betkeHenkWills_rotatedBox_of_lt_radius_two`,
  `betkeHenkWills_rotatedBox_of_lt_radius_and_ratio`.
* Section 5, Remark 6: `unitCube_stability_radius`.

## Formalization notes

* Step 2 of Theorem 5 (`main.tex:177`) claims `R(K_R) ≥ R(K_0)` under `‖R - I‖ < Δ / R_{diag}`
  alone, which can fail when `α_d < 1 ≤ α_1` (formalized in `Step2Counterexample.lean`).
  Here `BetkeHenkWillsHolds` is proved under `(∀ i, 1 ≤ α i) ∨ (∀ i : Fin d, 0 < i.1 → α i < 1)`
  (covering all `d = 2` boxes unconditionally in `betkeHenkWills_rotatedBox_of_lt_radius_two`) or
  under the additional bound `‖R - I‖ ≤ α_d / α_1`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

/-! ### Circumradius and Lattice Isolation Distance -/

/-- The circumradius `R_{diag} = √(∑_{i=1}^d α_i^2)` of an axis-aligned box with semi-axes
`α_i`. -/
noncomputable def boxCircumradius {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, α i ^ 2)

/-- Unfolding lemma for `boxCircumradius`. -/
theorem boxCircumradius_def {d : ℕ} (α : Fin d → ℝ) :
    boxCircumradius α = Real.sqrt (∑ i : Fin d, α i ^ 2) := by
  unfold boxCircumradius
  rfl

/-- `boxCircumradius α` is non-negative. -/
theorem boxCircumradius_nonneg {d : ℕ} (α : Fin d → ℝ) : 0 ≤ boxCircumradius α :=
  Real.sqrt_nonneg _

/-- Every point of `axisBox α hα` has Euclidean norm at most `boxCircumradius α`. -/
theorem norm_le_boxCircumradius_of_mem_axisBox {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ axisBox α hα) :
    ‖x‖ ≤ boxCircumradius α := by
  rw [boxCircumradius_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.2 (by
    rw [abs_of_pos (hα i)]
    exact (mem_axisBox_iff.1 hx) i)

/-- Distance `inf_{a ∈ A, b ∈ B} dist a b` between two subsets of a pseudo-metric space. -/
noncomputable def setDist {X : Type*} [PseudoMetricSpace X] (A B : Set X) : ℝ :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b}

/-- Unfolding lemma for `setDist`. -/
theorem setDist_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    setDist A B = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b} := by
  unfold setDist
  rfl

/-- `setDist A B` is always non-negative. -/
theorem setDist_nonneg {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    0 ≤ setDist A B := by
  rw [setDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- For any `a ∈ A` and `b ∈ B`, `setDist A B ≤ dist a b`. -/
theorem setDist_le_dist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b := by
  rw [setDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, b, hb, rfl⟩
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- The lattice isolation distance `Δ = dist(∂K_0, ℤ^d \ K_0)` between the topological
frontier of `K_0 = axisBox α hα` and the exterior lattice points. -/
noncomputable def boxIsolationDist {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) : ℝ :=
  setDist (frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))
    ((stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
      (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))

/-- Unfolding lemma for `boxIsolationDist`. -/
theorem boxIsolationDist_def {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    boxIsolationDist α hα =
      setDist (frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))
        ((stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
          (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))) := by
  unfold boxIsolationDist
  rfl

/-- Every interior/box point `x ∈ K_0` and exterior lattice point `y ∈ ℤ^d \ K_0` are
separated by at least `Δ = boxIsolationDist α hα`, because the segment `[x, y]` crosses
`∂K_0`. -/
theorem boxIsolationDist_le_dist_of_notMem {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ axisBox α hα)
    (hy : y ∈ (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
      (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))) :
    boxIsolationDist α hα ≤ dist x y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by continuity
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right ((axisBox α hα).isCompact.isClosed.preimage hγ_cont)
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨Set.left_mem_Icc.2 zero_le_one, ?_⟩
    change γ 0 ∈ (axisBox α hα : Set _)
    simpa [γ] using hx
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem ⟨0, h0S⟩
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_mem.1
  have hγt₀_box : γ t₀ ∈ (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := ht₀_mem.2
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ hy.2 ?_
    have h1 : γ 1 = y := by simp [γ]
    rw [← h1, ← heq]
    exact hγt₀_box
  have hfront : γ t₀ ∈ frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨subset_closure hγt₀_box, ?_⟩
    intro h_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h_int)
    let δ : ℝ := min ((1 - t₀) / 2) (r / (2 * (dist x y + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have ht₁_le_one : t₀ + δ ≤ 1 := by
      have : δ ≤ (1 - t₀) / 2 := min_le_left _ _
      linarith
    have ht₁_not_mem : t₀ + δ ∉ S := fun hmem ↦
      (le_csSup hS_comp.bddAbove hmem).not_gt (by linarith)
    have hdist : dist (γ (t₀ + δ)) (γ t₀) < r := by
      have hdiff : γ (t₀ + δ) - γ t₀ = δ • (y - x) := by
        simp only [γ]
        module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, ← dist_eq_norm,
        dist_comm]
      have hδ_le : δ ≤ r / (2 * (dist x y + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (dist x y + 1) := by positivity
      calc
        δ * dist x y ≤ (r / (2 * (dist x y + 1))) * dist x y :=
            mul_le_mul_of_nonneg_right hδ_le dist_nonneg
        _ < (r / (2 * (dist x y + 1))) * (2 * (dist x y + 1)) := by
            gcongr
            linarith [dist_nonneg (x := x) (y := y)]
        _ = r := div_mul_cancel₀ _ hden_pos.ne'
    exact ht₁_not_mem ⟨⟨by linarith [ht₀_Icc.1], ht₁_le_one⟩, hball hdist⟩
  have hdist_le : dist (γ t₀) y ≤ dist x y := by
    have hdiff_y : γ t₀ - y = (1 - t₀) • (x - y) := by
      simp only [γ]
      module
    rw [dist_eq_norm, hdiff_y, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht₀_Icc.2]), ← dist_eq_norm]
    nlinarith [ht₀_Icc.1, dist_nonneg (x := x) (y := y)]
  rw [boxIsolationDist_def]
  exact (setDist_le_dist hfront hy).trans hdist_le

/-- In positive dimension `0 < d`, the lattice isolation distance of any axis-aligned box is
at most `1`. -/
theorem boxIsolationDist_le_one {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    boxIsolationDist α hα ≤ 1 := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let x : EuclideanSpace ℝ (Fin d) := (α i₀) • EuclideanSpace.basisFun (Fin d) ℝ i₀
  let m : ℤ := ⌊α i₀⌋ + 1
  let y : EuclideanSpace ℝ (Fin d) := (m : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
  have hx : x ∈ axisBox α hα := by
    rw [mem_axisBox_iff]
    intro i
    by_cases hi : i = i₀
    · simp [x, hi, EuclideanSpace.basisFun_apply, abs_of_pos (hα i₀)]
    · simp [x, EuclideanSpace.basisFun_apply, hi, (hα i).le]
  have hyLat : y ∈ stdLattice d := by
    have hsm := Submodule.smul_mem (stdLattice d) m (basisFun_mem_stdLattice i₀)
    simpa [y, Int.cast_smul_eq_zsmul] using hsm
  have hyNot : y ∉ axisBox α hα := by
    intro hyBox
    have hle := (mem_axisBox_iff.1 hyBox) i₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℤ) < m := by
        have := Int.floor_nonneg.2 (hα i₀).le
        omega
      exact_mod_cast this
    have hcoord : |y i₀| = (m : ℝ) := by
      simp [y, EuclideanSpace.basisFun_apply, abs_of_pos hm_pos]
    rw [hcoord] at hle
    have hlt : α i₀ < (m : ℝ) := by
      have : α i₀ < (⌊α i₀⌋ : ℝ) + 1 := Int.lt_floor_add_one (α i₀)
      simp [m]
    linarith
  have hdist : dist x y ≤ 1 := by
    have hdiff : x - y = (α i₀ - (m : ℝ)) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
      simp only [x, y]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
    have h1 : α i₀ < (m : ℝ) := by
      have : α i₀ < (⌊α i₀⌋ : ℝ) + 1 := Int.lt_floor_add_one (α i₀)
      simp [m]
    have h2 : (m : ℝ) - 1 ≤ α i₀ := by
      have : (⌊α i₀⌋ : ℝ) ≤ α i₀ := Int.floor_le (α i₀)
      have hm_sub : (m : ℝ) - 1 = (⌊α i₀⌋ : ℝ) := by
        simp only [m]
        push_cast
        ring
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  exact (boxIsolationDist_le_dist_of_notMem α hα hx ⟨hyLat, hyNot⟩).trans hdist

/-! ### Quantitative Stability Radius (Section 5, Theorem 5 & Remark 6) -/

/-- **Lattice-Point Containment under Small Rotations**: if `‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`,
then no exterior lattice point `y ∈ ℤ^d \ K_0` can enter `K_R = R K_0`, so
`K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d`. -/
theorem inter_rotatedBox_stdLattice_subset {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((axisBox α hα : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro y ⟨hyKR, hyLat⟩
  refine ⟨?_, hyLat⟩
  by_contra hyNot
  rw [SetLike.mem_coe] at hyKR hyNot
  have hRinv_mem : ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y ∈ axisBox α hα :=
    mem_rotatedBox_iff.1 hyKR
  have hΔ_le : boxIsolationDist α hα ≤
      dist (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) y :=
    boxIsolationDist_le_dist_of_notMem α hα hRinv_mem ⟨hyLat, hyNot⟩
  have hdisp_le :
      dist (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) y ≤
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * boxCircumradius α := by
    rw [dist_eq_norm, ← norm_so_inv_sub_id_eq R]
    have hdiff : ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y - y =
        (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := rfl
    rw [hdiff]
    have hynorm : ‖y‖ ≤ boxCircumradius α := by
      have : ‖y‖ = ‖((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y‖ :=
        (norm_so_apply R⁻¹ y).symm
      rw [this]
      exact norm_le_boxCircumradius_of_mem_axisBox hRinv_mem
    exact ((((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hynorm (norm_nonneg _))
  have hR_nonneg : 0 ≤ ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
  have hcirc_pos : 0 < boxCircumradius α := by
    by_contra hle
    push Not at hle
    have h0 : boxCircumradius α = 0 := le_antisymm hle (boxCircumradius_nonneg α)
    rw [h0, div_zero] at hR
    linarith
  have hprod_lt : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * boxCircumradius α <
      boxIsolationDist α hα := by
    rwa [lt_div_iff₀ hcirc_pos] at hR
  linarith

/-- **Invariance of the Lattice Point Count under Small Rotations**: if
`‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`, then `G(K_R, ℤ^d) ≤ G(K_0, ℤ^d)`. -/
theorem latticePointCount_rotatedBox_le_of_lt_radius {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
      latticePointCount (stdLattice d) (axisBox α hα) :=
  latticePointCount_le_of_inter_subset (inter_rotatedBox_stdLattice_subset α hα R hR)

/-- **Refined Stability Radius**: for an axis-aligned box `K_0 = ∏_{i=1}^d [-α_i, α_i]` with
ordered semi-axes `α_1 ≥ … ≥ α_d > 0` satisfying either `α_d ≥ 1` (all semi-axes at least `1`) or
`α_2 < 1` (at most one semi-axis at least `1`, including sub-unit boxes and the unit cube
`α_i = 1 / 2`), the Betke-Henk-Wills inequality is maintained for `K_R = R K_0` whenever
`‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (hregime : (∀ i, 1 ≤ α i) ∨ (∀ i : Fin d, 0 < i.1 → α i < 1))
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R) := by
  rw [betkeHenkWillsHolds_iff]
  have hsub := inter_rotatedBox_stdLattice_subset α hα R hR
  have hstep1 : latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
      latticePointCount (stdLattice d) (axisBox α hα) :=
    latticePointCount_le_of_inter_subset hsub
  rcases hregime with hge1 | hsub1
  · have hsmall : ∀ hd : 0 < d,
        ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
          α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩ := by
      intro hd
      have hΔ1 : boxIsolationDist α hα ≤ 1 := boxIsolationDist_le_one hd α hα
      have hα0_le : α ⟨0, hd⟩ ≤ boxCircumradius α := by
        rw [boxCircumradius_def]
        have hsq : α ⟨0, hd⟩ ^ 2 ≤ ∑ i : Fin d, α i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (α i)) (Finset.mem_univ _)
        exact (Real.sqrt_sq (hα ⟨0, hd⟩).le).symm.trans_le (Real.sqrt_le_sqrt hsq)
      have hdiv_le : boxIsolationDist α hα / boxCircumradius α ≤ 1 / α ⟨0, hd⟩ :=
        div_le_div₀ zero_le_one hΔ1 (hα ⟨0, hd⟩) hα0_le
      have hratio_ge : 1 / α ⟨0, hd⟩ ≤ α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩ :=
        div_le_div_of_nonneg_right (hge1 _) (hα ⟨0, hd⟩).le
      linarith
    have hstep2 := (successiveMin_rotatedBox_le_of_le_ratio α hα hanti R hsmall).2
    have hbox := betkeHenkWills_axisBox α hα hanti
    rw [betkeHenkWillsHolds_iff] at hbox
    omega
  · let eR : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Unitary.linearIsometryEquiv (R : unitary _)).toContinuousLinearEquiv
    have hR0 : 0 ∈ interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
      have heq : rotatedBox α hα R = (axisBox α hα).map (eR : _ →L[ℝ] _) := by
        ext y
        rw [SetLike.mem_coe, mem_rotatedBox_iff, SetLike.mem_coe, ConvexBody.mem_map]
        refine ⟨fun hy ↦ ⟨_, hy, so_apply_inv_apply R y⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩
        change ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
          ((R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x) ∈ axisBox α hα
        rw [so_inv_apply_apply]
        exact hx
      rw [heq]
      exact zero_mem_interior_map_of_equiv (zero_mem_interior_axisBox α hα) eR
    by_cases hd : 0 < d
    · have hKR_symm : ∀ x ∈ rotatedBox α hα R, -x ∈ rotatedBox α hα R := by
        intro x hx
        rw [mem_rotatedBox_iff] at hx ⊢
        rw [map_neg]
        exact axisBox_symm α hα hx
      let i₀ : Fin d := ⟨0, hd⟩
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i₀
      let g : ℝ := gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) e₀
      have he₀_ne : e₀ ≠ 0 := by
        intro hzero
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hzero
        simp [e₀, EuclideanSpace.basisFun_apply] at this
      have hg_pos : 0 < g := (ConvexBody.gauge_pos_iff hR0).2 he₀_ne
      let B : ℤ := ⌊1 / g⌋
      have hB_nonneg : 0 ≤ B := Int.floor_nonneg.2 (div_nonneg zero_le_one hg_pos.le)
      let I : Finset ℤ := Finset.Icc (-B) B
      have hcount_le : latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
          2 * Int.toNat B + 1 := by
        let S_img : Set (EuclideanSpace ℝ (Fin d)) :=
          (fun m : ℤ ↦ (m : ℝ) • e₀) '' (I : Set ℤ)
        have hS_fin : S_img.Finite := I.finite_toSet.image _
        have hsub_img : ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
            Set (EuclideanSpace ℝ (Fin d))) ∩
            (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆ S_img := by
          intro y hy
          obtain ⟨hyBox, hyLat⟩ := hsub hy
          rw [SetLike.mem_coe] at hyBox hyLat
          obtain ⟨z₀, hz₀⟩ := mem_stdLattice_iff.1 hyLat i₀
          have hy_eq : y = (z₀ : ℝ) • e₀ := by
            ext i
            by_cases hi : i = i₀
            · subst hi
              simp [e₀, hz₀, EuclideanSpace.basisFun_apply]
            · have hi_pos : 0 < i.1 := by
                rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
                · exfalso
                  exact hi (Fin.ext h0)
                · exact hpos
              obtain ⟨zi, hzi⟩ := mem_stdLattice_iff.1 hyLat i
              have hyi_le : |y i| ≤ α i := (mem_axisBox_iff.1 hyBox) i
              have hyi_lt : |y i| < 1 := hyi_le.trans_lt (hsub1 i hi_pos)
              rw [hzi] at hyi_lt
              have hzi_lt : |zi| < 1 := by exact_mod_cast hyi_lt
              obtain ⟨hgt1, hlt1⟩ := abs_lt.1 hzi_lt
              have hzi0 : zi = 0 := by omega
              simp [e₀, hzi, hzi0, EuclideanSpace.basisFun_apply, hi]
          have hg_smul_le : |(z₀ : ℝ)| * g ≤ 1 := by
            rcases le_or_gt (0 : ℝ) (z₀ : ℝ) with hz0_nonneg | hz0_neg
            · have hmem : (z₀ : ℝ) • e₀ ∈ ((rotatedBox α hα R :
                  ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) := hy_eq ▸ hy.1
              have hle1 : gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) ((z₀ : ℝ) • e₀) ≤ 1 :=
                gauge_le_one_of_mem hmem
              rw [gauge_smul_of_nonneg hz0_nonneg, smul_eq_mul] at hle1
              rwa [abs_of_nonneg hz0_nonneg]
            · have hneg_mem : -y ∈ rotatedBox α hα R := hKR_symm y hy.1
              have hneg_eq : ((-z₀ : ℤ) : ℝ) • e₀ = -y := by
                rw [hy_eq]
                push_cast
                module
              have hneg_nonneg : (0 : ℝ) ≤ ((-z₀ : ℤ) : ℝ) := by
                push_cast
                linarith
              have hle1 : gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) (((-z₀ : ℤ) : ℝ) • e₀) ≤ 1 :=
                gauge_le_one_of_mem (by rw [hneg_eq]; exact hneg_mem)
              rw [gauge_smul_of_nonneg hneg_nonneg, smul_eq_mul] at hle1
              have habs : ((-z₀ : ℤ) : ℝ) = |(z₀ : ℝ)| := by
                push_cast
                rw [abs_of_neg hz0_neg]
              rwa [habs] at hle1
          have habs_le : |(z₀ : ℝ)| ≤ 1 / g := (le_div_iff₀ hg_pos).2 hg_smul_le
          obtain ⟨hlow, hhigh⟩ := abs_le.1 habs_le
          have hz_le_B : z₀ ≤ B := Int.le_floor.2 hhigh
          have hnegz_le_B : -z₀ ≤ B := Int.le_floor.2 (by push_cast; linarith)
          exact ⟨z₀, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, hz_le_B⟩), hy_eq.symm⟩
        rw [latticePointCount_def]
        calc
          Set.ncard (((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d))) ∩
              (stdLattice d : Set (EuclideanSpace ℝ (Fin d))))
              ≤ Set.ncard S_img := Set.ncard_le_ncard hsub_img hS_fin
          _ ≤ Set.ncard (I : Set ℤ) := Set.ncard_image_le I.finite_toSet
          _ = I.card := Set.ncard_coe_finset I
          _ = 2 * Int.toNat B + 1 := by
              rw [Int.card_Icc]
              omega
      have hcount_le_floor : 2 * Int.toNat B + 1 ≤ Int.toNat ⌊2 / g + 1⌋ := by
        have hle_int : (2 * B + 1 : ℤ) ≤ ⌊2 / g + 1⌋ := by
          rw [Int.le_floor]
          push_cast
          have hB_le : (B : ℝ) ≤ 1 / g := Int.floor_le (1 / g)
          have h2 : 2 * (1 / g) = 2 / g := by ring
          linarith
        have hnat := Int.toNat_le_toNat hle_int
        omega
      let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
        ⟨0, by simpa [finrank_euclideanSpace_fin] using hd⟩
      have hlam0_le : ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ ≤ g := by
        refine ZLattice.successiveMin_le (t := g) hg_pos.le
          (v := fun _ : Fin (0 + 1) ↦ e₀)
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp
            (fun _ : Fin (0 + 1) ↦ i₀) (fun a b _ ↦ Fin.ext (by omega)))
          (fun _ ↦ basisFun_mem_stdLattice i₀) ?_
        intro _
        exact (ConvexBody.gauge_le_iff_mem_smul hR0 hg_pos).1 le_rfl
      have hlam0_pos : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ :=
        ZLattice.successiveMin_pos (stdLattice d) hR0 k₀
      have hfloor_le_k₀ : Int.toNat ⌊2 / g + 1⌋ ≤
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ + 1⌋ := by
        refine Int.toNat_le_toNat (Int.floor_le_floor ?_)
        have hdiv : 2 / g ≤ 2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ := by
          gcongr
        linarith
      have hk₀_le_prod :
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ + 1⌋ ≤
          bhwProduct (stdLattice d) (rotatedBox α hα R) := by
        rw [bhwProduct_def]
        refine Finset.single_le_prod
          (f := fun k ↦ (Int.toNat
            ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1⌋ : ℕ))
          (fun k _ ↦ ?_) (Finset.mem_univ k₀)
        have hk_pos : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k :=
          ZLattice.successiveMin_pos (stdLattice d) hR0 k
        have hge : (1 : ℤ) ≤
            ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1⌋ := by
          rw [Int.le_floor, Int.cast_one]
          have : 0 < 2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k :=
            div_pos zero_lt_two hk_pos
          linarith
        omega
      omega
    · have hbox1 : latticePointCount (stdLattice d) (axisBox α hα) = 1 := by
        rw [latticePointCount_axisBox α hα]
        exact Finset.prod_eq_one fun i _ ↦ absurd i.pos hd
      have hbhw_ge1 := one_le_bhwProduct (stdLattice d) hR0
      omega

/-- **Unconditional Two-Dimensional Stability Radius**: in dimension `d = 2`, for every
axis-aligned rectangle `K_0 = [-α_0, α_0] × [-α_1, α_1]` with `α_0 ≥ α_1 > 0`, the
Betke-Henk-Wills inequality holds for `K_R = R K_0` whenever
`‖R - I‖ < Δ / √(α_0^2 + α_1^2)`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_two (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    BetkeHenkWillsHolds (stdLattice 2) (rotatedBox α hα R) := by
  refine betkeHenkWills_rotatedBox_of_lt_radius α hα hanti ?_ R hR
  by_cases h1 : 1 ≤ α 1
  · left
    intro i
    fin_cases i
    · exact h1.trans (hanti (by decide : (0 : Fin 2) ≤ 1))
    · exact h1
  · right
    push Not at h1
    intro i hi
    fin_cases i
    · simp at hi
    · exact h1

/-- **Quantitative Stability Radius for General Semi-Axes**: for any positive semi-axes
`α_1 ≥ … ≥ α_d > 0`, `BetkeHenkWillsHolds` is maintained whenever
`‖R - I‖ < Δ / √(∑ α_i^2)` and `‖R - I‖ ≤ α_d / α_1`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_and_ratio {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α)
    (hratio : ∀ hd : 0 < d,
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
        α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R) := by
  rw [betkeHenkWillsHolds_iff]
  have hstep1 := latticePointCount_rotatedBox_le_of_lt_radius α hα R hR
  have hstep2 := (successiveMin_rotatedBox_le_of_le_ratio α hα hanti R hratio).2
  have hbox := betkeHenkWills_axisBox α hα hanti
  rw [betkeHenkWillsHolds_iff] at hbox
  omega

/-- **Unit Cube Stability Radius**: for the `d`-dimensional unit cube `[-1/2, 1/2]^d`
(`d ≥ 1`), `Δ = 1 / 2`, `R_{diag} = √d / 2`, and the stability radius equals
`Δ / R_{diag} = 1 / √d`. -/
theorem unitCube_stability_radius {d : ℕ} (hd : 0 < d) :
    let α : Fin d → ℝ := fun _ ↦ 1 / 2
    let hα : ∀ i : Fin d, 0 < α i := fun _ ↦ by norm_num
    boxIsolationDist α hα = 1 / 2 ∧
    boxCircumradius α = Real.sqrt d / 2 ∧
    boxIsolationDist α hα / boxCircumradius α = 1 / Real.sqrt d := by
  intro α hα
  have hΔ : boxIsolationDist α hα = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · let i₀ : Fin d := ⟨0, hd⟩
      let x : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
      let y : EuclideanSpace ℝ (Fin d) := (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
      have hx : x ∈ axisBox α hα := by
        rw [mem_axisBox_iff]
        intro i
        by_cases hi : i = i₀
        · subst hi; norm_num [x, α, EuclideanSpace.basisFun_apply]
        · norm_num [x, α, EuclideanSpace.basisFun_apply, hi]
      have hyLat : y ∈ stdLattice d := by
        simpa [y] using basisFun_mem_stdLattice i₀
      have hyNot : y ∉ axisBox α hα := by
        intro hyBox
        have := (mem_axisBox_iff.1 hyBox) i₀
        norm_num [y, α, EuclideanSpace.basisFun_apply] at this
      have hdist : dist x y = 1 / 2 := by
        have hdiff : x - y = (-1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
          simp only [x, y]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
        norm_num
      exact (boxIsolationDist_le_dist_of_notMem α hα hx ⟨hyLat, hyNot⟩).trans hdist.le
    · rw [boxIsolationDist_def, setDist_def]
      refine le_csInf ?_ ?_
      · refine ⟨1 / 2, ?_⟩
        let i₀ : Fin d := ⟨0, hd⟩
        let w : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
        let y : EuclideanSpace ℝ (Fin d) := (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
        have hw_box : w ∈ (axisBox α hα : Set _) := by
          rw [SetLike.mem_coe, mem_axisBox_iff]
          intro i
          by_cases hi : i = i₀
          · simp [w, hi, α, EuclideanSpace.basisFun_apply]
          · norm_num [w, α, EuclideanSpace.basisFun_apply, hi]
        have hw_front : w ∈ frontier (axisBox α hα : Set _) := by
          refine ⟨subset_closure hw_box, ?_⟩
          intro h_int
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h_int)
          have hmem : (1 / 2 + r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ ∈
              (axisBox α hα : Set _) := by
            refine hball ?_
            have hdiff : (1 / 2 + r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ - w =
                (r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
              simp only [w]; module
            rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
              (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one,
              abs_of_pos (by linarith)]
            linarith
          have hle := (mem_axisBox_iff.1 hmem) i₀
          have hle' : |1 / 2 + r / 2| ≤ 1 / 2 := by
            simpa [α, EuclideanSpace.basisFun_apply] using hle
          rw [abs_of_pos (by linarith)] at hle'
          linarith
        have hyLat : y ∈ stdLattice d := by simpa [y] using basisFun_mem_stdLattice i₀
        have hyNot : y ∉ axisBox α hα := by
          intro hmem
          have := (mem_axisBox_iff.1 hmem) i₀
          norm_num [y, α, EuclideanSpace.basisFun_apply] at this
        refine ⟨w, hw_front, y, ⟨hyLat, hyNot⟩, ?_⟩
        have hdiff : w - y = (-1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
          simp only [w, y]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
        norm_num
      · rintro _ ⟨w, hw, y, ⟨hyLat, hyNot⟩, rfl⟩
        have hw_box : w ∈ axisBox α hα := by
          have hcl : w ∈ closure (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := hw.1
          rwa [(axisBox α hα).isCompact.isClosed.closure_eq] at hcl
        have hex : ∃ i : Fin d, 1 / 2 < |y i| := by
          by_contra hall
          push Not at hall
          exact hyNot (mem_axisBox_iff.2 hall)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 hyLat i
        have hz_ne : z ≠ 0 := by
          intro hzero
          rw [hz, hzero, Int.cast_zero, abs_zero] at hi
          linarith
        have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
        have hwi : |w i| ≤ 1 / 2 := (mem_axisBox_iff.1 hw_box) i
        have hcoord_le : |w i - y i| ≤ dist w y := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (w - y) i
        have htri : |y i| ≤ |w i| + |w i - y i| := by
          simpa [add_sub_cancel, abs_sub_comm] using abs_add_le (w i) (y i - w i)
        rw [hz] at htri hcoord_le
        linarith
  have hRdiag : boxCircumradius α = Real.sqrt d / 2 := by
    rw [boxCircumradius_def]
    simp only [α, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * (1 / 2 : ℝ) ^ 2 = (d : ℝ) / 4 by ring,
      Real.sqrt_div (Nat.cast_nonneg d), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hΔ, hRdiag, ?_⟩
  rw [hΔ, hRdiag]
  field_simp

/-- Non-degenerate two-dimensional non-vacuity witness for `betkeHenkWills_rotatedBox_of_lt_radius`
and `betkeHenkWills_rotatedBox_of_lt_radius_two` on the unit square `[-1/2, 1/2]^2`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_nonvacuous :
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hα : ∀ i : Fin 2, 0 < α i := fun _ ↦ by norm_num
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      0 < ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
        boxIsolationDist α hα / boxCircumradius α ∧
      BetkeHenkWillsHolds (stdLattice 2) (rotatedBox α hα R) := by
  intro α hα
  have hrad : 0 < boxIsolationDist α hα / boxCircumradius α := by
    rw [(unitCube_stability_radius (d := 2) (by decide)).2.2]
    positivity
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_small_nontrivial_rotation_fin_two hrad
  exact ⟨R, hR_pos, hR_lt,
    betkeHenkWills_rotatedBox_of_lt_radius_two α hα (fun _ _ _ ↦ le_rfl) R hR_lt⟩

end Papers.arxiv_2603_00007
