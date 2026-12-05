module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Quantitative Stability of the
   Betke-Henk-Wills Conjecture", arXiv:2602.06662 (v1), https://arxiv.org/abs/2602.06662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06662.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Local and Quantitative Stability of the Betke-Henk-Wills Inequality under Rotation

Formalization of Sections 4 and 5 of Chao Wang,
*Quantitative Stability of the Betke-Henk-Wills Conjecture*, `arXiv:2602.06662v1`:
rotated boxes `rotatedBoxBody`, the Euclidean distance `exteriorBoxDist` from the boundary of an
axis-aligned box to the exterior integer lattice `ℤ^d \ K_0`, quantitative exterior exclusion under
small rotations, strict stability in critical integer-box configurations (`Section 4, Theorem 5`),
and explicit rotation stability radii (`Section 5, Theorem 6`).

## Main declarations

* `rotatedBoxBody`: the rotated box `K_R = R K_0` for a linear isometry equivalence `R`.
* `exteriorBoxDist`: the distance `Δ = min_i (⌊α_i⌋_+ + 1 - α_i)` from `∂K_0` to `ℤ^d \ K_0`.
* `rotatedBoxBody_inter_stdLattice_subset`: exterior exclusion `K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d` when
  `‖R - I‖ < Δ / (√d (α_0 + Δ))`.
* `strict_stability_integer_box`: strict inequality `G(K_R, ℤ^d) < ℛ(K_R, ℤ^d)` for small
  nontrivial rotations `R ∈ SO(d)` of an integer box (`Section 4, Theorem 5`).
* `explicit_stability_radius_count` and `explicit_stability_radius_integer_box`: explicit rotation
  stability radius `‖R - I‖ < Δ / (√d (α_0 + Δ))` (`Section 5, Theorem 6`).
-/

public section

open Module Submodule
open scoped Pointwise Topology

namespace Papers.arxiv_2602_06662

/-! ### Rotated axis-aligned boxes `K_R = R K_0` -/

/-- The rotated axis-aligned box `K_R = R K_0` obtained by applying a linear isometry equivalence
`R` of `EuclideanSpace ℝ (Fin d)` to `boxBody α hα`. -/
@[expose] noncomputable def rotatedBoxBody {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  (boxBody α hα).map (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

lemma rotatedBoxBody_def {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    rotatedBoxBody R α hα =
      (boxBody α hα).map (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  rfl

@[simp]
theorem mem_rotatedBoxBody_iff {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ rotatedBoxBody R α hα ↔ R.symm x ∈ boxBody α hα := by
  rw [rotatedBoxBody_def, ConvexBody.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨R.symm x, hx, by simp⟩

/-- Every rotated axis-aligned box is `o`-symmetric. -/
theorem isOriginSymmetric_rotatedBoxBody {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    IsOriginSymmetric (rotatedBoxBody R α hα) := by
  intro x hx
  rw [mem_rotatedBoxBody_iff, map_neg]
  exact isOriginSymmetric_boxBody α hα (R.symm x) ((mem_rotatedBoxBody_iff R α hα x).1 hx)

/-- Every rotated axis-aligned box with positive semi-axes contains `0` in its interior. -/
theorem zero_mem_interior_rotatedBoxBody {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) := by
  have heq : (rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) =
      R.toHomeomorph '' (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [rotatedBoxBody_def, ConvexBody.coe_map]
    rfl
  rw [heq, ← R.toHomeomorph.image_interior]
  exact ⟨0, zero_mem_interior_boxBody α hα, map_zero R⟩

/-- For a linear isometry equivalence `R`, `‖R⁻¹ - I‖ = ‖R - I‖`. -/
theorem opNorm_symm_sub_id_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) :
    ‖(R.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ =
      ‖(R : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := by
  have hpt : ∀ x : E,
      ‖((R.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ =
        ‖((R : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ := by
    intro x
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    calc ‖R.symm x - x‖
        = ‖R (R.symm x - x)‖ := (R.norm_map _).symm
      _ = ‖x - R x‖ := by simp [map_sub]
      _ = ‖R x - x‖ := norm_sub_rev x (R x)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hpt x]
    exact ContinuousLinearMap.le_opNorm _ x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hpt x]
    exact ContinuousLinearMap.le_opNorm _ x

/-! ### Euclidean distance from `∂K_0` to `ℤ^d \ K_0` -/

/-- The Euclidean distance `Δ = min_i (⌊α_i⌋_+ + 1 - α_i)` from the boundary of the axis-aligned
box `boxBody α hα` to the exterior integer lattice `ℤ^d \ K_0`. -/
@[expose] noncomputable def exteriorBoxDist {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ (⌊α i⌋₊ + 1 : ℝ) - α i)

lemma exteriorBoxDist_def {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) :
    exteriorBoxDist hd α =
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ (⌊α i⌋₊ + 1 : ℝ) - α i) :=
  rfl

/-- `exteriorBoxDist hd α` is strictly positive for any `α : Fin d → ℝ`. -/
theorem exteriorBoxDist_pos {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) :
    0 < exteriorBoxDist hd α := by
  rw [exteriorBoxDist_def, Finset.lt_inf'_iff ⟨⟨0, hd⟩, Finset.mem_univ _⟩]
  intro i _
  exact sub_pos.2 (Nat.lt_floor_add_one (α i))

/-- Every exterior lattice point `y ∈ ℤ^d \ K_0` is at Euclidean distance at least
`exteriorBoxDist hd α` from every point `x ∈ K_0`. -/
theorem exteriorBoxDist_le_dist {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {y x : EuclideanSpace ℝ (Fin d)} (hyL : y ∈ stdLattice d) (hyK : y ∉ boxBody α hα)
    (hxK : x ∈ boxBody α hα) :
    exteriorBoxDist hd α ≤ dist y x := by
  rw [mem_boxBody_iff] at hyK hxK
  push Not at hyK
  obtain ⟨i, hi⟩ := hyK
  obtain ⟨z, hz⟩ := (mem_stdLattice_iff.1 hyL) i
  have hfloor_lt : ⌊α i⌋₊ < z.natAbs := by
    by_contra hle
    push Not at hle
    have hcast : (z.natAbs : ℝ) ≤ α i := (Nat.le_floor_iff (hα i).le).1 hle
    have habs : |y i| = (z.natAbs : ℝ) := by
      rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have hstep : (⌊α i⌋₊ + 1 : ℝ) ≤ |y i| := by
    have hnat : ⌊α i⌋₊ + 1 ≤ z.natAbs := hfloor_lt
    have habs : |y i| = (z.natAbs : ℝ) := by
      rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact_mod_cast hnat
  have hcoord : |y i| - |x i| ≤ dist y x := by
    calc |y i| - |x i|
        ≤ |y i - x i| := abs_sub_abs_le_abs_sub (y i) (x i)
      _ = ‖(y - x) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
      _ = dist y x := (dist_eq_norm y x).symm
  calc exteriorBoxDist hd α
      ≤ (⌊α i⌋₊ + 1 : ℝ) - α i := Finset.inf'_le _ (Finset.mem_univ i)
    _ ≤ |y i| - |x i| := sub_le_sub hstep (hxK i)
    _ ≤ dist y x := hcoord

/-- `exteriorBoxDist hd α` is attained between an exterior lattice point `y ∈ ℤ^d \ K_0` and a
boundary point `x ∈ frontier K_0`. -/
theorem exists_exteriorBoxDist_attained {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    ∃ y ∈ stdLattice d, y ∉ boxBody α hα ∧
      ∃ x ∈ frontier (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))),
        dist y x = exteriorBoxDist hd α := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i ↦ (⌊α i⌋₊ + 1 : ℝ) - α i)
  let y : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single i₀ ((⌊α i₀⌋₊ + 1 : ℕ) : ℝ)
  let x : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single i₀ (α i₀)
  refine ⟨y, ?_, ?_, x, ?_, ?_⟩
  · rw [mem_stdLattice_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi
      refine ⟨(⌊α i⌋₊ + 1 : ℤ), ?_⟩
      simp [y]
    · refine ⟨0, ?_⟩
      simp [y, hi]
  · rw [mem_boxBody_iff]
    push Not
    refine ⟨i₀, ?_⟩
    simp only [y, PiLp.single_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [abs_of_pos (by positivity)]
    exact Nat.lt_floor_add_one (α i₀)
  · rw [frontier, Set.mem_sdiff, (boxBody α hα).isCompact.isClosed.closure_eq]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_boxBody_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp [x, abs_of_pos (hα i)]
      · simp [x, hi, (hα i).le]
    · intro hxint
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hxint
      let x' : EuclideanSpace ℝ (Fin d) :=
        x + (r / 2) • EuclideanSpace.single i₀ (1 : ℝ)
      have hx'mem : x' ∈ (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x' - x = (r / 2) • EuclideanSpace.single i₀ (1 : ℝ) := add_sub_cancel_left x _
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr),
          PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hr
      rw [SetLike.mem_coe, mem_boxBody_iff] at hx'mem
      have hcoord := hx'mem i₀
      simp only [x', x, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at hcoord
      have hpos : 0 < α i₀ + r / 2 := by linarith [hα i₀]
      rw [abs_of_pos hpos] at hcoord
      linarith
  · rw [dist_eq_norm, exteriorBoxDist_def, hi₀]
    have hdiff : y - x = EuclideanSpace.single i₀ ((⌊α i₀⌋₊ + 1 : ℝ) - α i₀) := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp [y, x]
      · simp [y, x, hi]
    rw [hdiff, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 (Nat.lt_floor_add_one (α i₀)))]

/-- When all semi-axes `α_i` are natural numbers, `exteriorBoxDist hd α = 1`. -/
theorem exteriorBoxDist_eq_one_of_nat {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ)
    (hint : ∀ i, ∃ n : ℕ, α i = n) :
    exteriorBoxDist hd α = 1 := by
  rw [exteriorBoxDist_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := hint ⟨0, hd⟩
    calc Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ (⌊α i⌋₊ + 1 : ℝ) - α i)
        ≤ (⌊α ⟨0, hd⟩⌋₊ + 1 : ℝ) - α ⟨0, hd⟩ := Finset.inf'_le _ (Finset.mem_univ _)
      _ = 1 := by rw [hn, Nat.floor_natCast]; ring
  · refine (Finset.le_inf'_iff ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _).2 fun i _ ↦ ?_
    obtain ⟨n, hn⟩ := hint i
    rw [hn, Nat.floor_natCast]
    linarith

/-! ### Quantitative exterior exclusion (`V2.tex:241-254`) -/

/-- If `‖R - I‖ < Δ / (√d (α_0 + Δ))`, no exterior lattice point of `K_0` can enter
`K_R = R K_0`. -/
theorem rotatedBoxBody_inter_stdLattice_subset {d : ℕ} (hd : 0 < d)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      exteriorBoxDist hd α / (Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α))) :
    ((rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro y ⟨hyR, hyL⟩
  refine ⟨?_, hyL⟩
  by_contra hyK
  have hΔpos : 0 < exteriorBoxDist hd α := exteriorBoxDist_pos hd α
  have hα0 : 0 < α ⟨0, hd⟩ := hα ⟨0, hd⟩
  have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hxK : R.symm y ∈ boxBody α hα := (mem_rotatedBoxBody_iff R α hα y).1 hyR
  have hdist : exteriorBoxDist hd α ≤ dist y (R.symm y) :=
    exteriorBoxDist_le_dist hd hyL hyK hxK
  have hynorm : ‖y‖ ≤ α ⟨0, hd⟩ * Real.sqrt d := by
    have hxball := boxBody_subset_closedBall hα hα0.le
      (fun i ↦ hanti (Fin.le_def.2 (Nat.zero_le i.1))) hxK
    rw [Metric.mem_closedBall, dist_zero_right, R.symm.norm_map] at hxball
    exact hxball
  have hdisp : dist y (R.symm y) ≤
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ := by
    calc dist y (R.symm y)
        = ‖y - R.symm y‖ := dist_eq_norm y (R.symm y)
      _ = ‖R.symm y - y‖ := norm_sub_rev y (R.symm y)
      _ = ‖((R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y‖ := by simp
      _ ≤ ‖(R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
      _ = ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ := by
          rw [opNorm_symm_sub_id_eq]
  have hy_lt : ‖y‖ < Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α) := by
    nlinarith
  have hden_pos : 0 < Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α) := by positivity
  have hmul_lt :
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ <
        exteriorBoxDist hd α := by
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
    · rw [← hy0, mul_zero]
      exact hΔpos
    · calc ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖
          < (exteriorBoxDist hd α / (Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α))) *
              (Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α)) :=
            mul_lt_mul'' hR hy_lt (norm_nonneg _) (norm_nonneg _)
        _ = exteriorBoxDist hd α := div_mul_cancel₀ _ hden_pos.ne'
  linarith

/-! ### Auxiliary lemmas for successive minima and vertices of rotated boxes -/

private lemma bhwBound_boxBody_le_bhwBound_rotatedBoxBody {d : ℕ} (hd : 0 < d)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
      α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩) :
    bhwBound (stdLattice d) (boxBody α hα) ≤ bhwBound (stdLattice d) (rotatedBoxBody R α hα) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hRsymm : ‖(R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ α ilast / α i₀ := by
    rwa [opNorm_symm_sub_id_eq]
  rw [bhwBound_def, bhwBound_def]
  let e : Fin d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm
  rw [← e.prod_comp, ← e.prod_comp]
  refine Finset.prod_le_prod fun k _ ↦ Nat.floor_mono ?_
  have hmin0 : ZLattice.successiveMin (stdLattice d) (boxBody α hα) (e k) = 1 / α k :=
    successiveMin_stdLattice_boxBody α hα hanti k
  have hminR : ZLattice.successiveMin (stdLattice d) (rotatedBoxBody R α hα) (e k) ≤ 1 / α k := by
    let idx := e k
    let v : Fin (idx + 1) → EuclideanSpace ℝ (Fin d) :=
      fun m ↦ EuclideanSpace.single ⟨m.1, lt_of_lt_of_le m.2 (Nat.succ_le_of_lt k.2)⟩ (1 : ℝ)
    have hv_lin : LinearIndependent ℝ v := by
      refine EuclideanSpace.orthonormal_single.linearIndependent.comp _ ?_
      intro a b hab
      ext
      simpa using congr_arg Fin.val hab
    have hvL : ∀ m, v m ∈ stdLattice d := fun m ↦ Submodule.subset_span ⟨_, rfl⟩
    have hvK : ∀ m, v m ∈ (1 / α k) • (rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) := by
      intro m
      refine ⟨α k • v m, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_rotatedBoxBody_iff, mem_boxBody_iff]
        intro j
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hα k)]
        by_cases hjk : j ≤ k
        · have hcoord : |(R.symm (v m)) j| ≤ 1 := by
            calc |(R.symm (v m)) j|
                = ‖(R.symm (v m)) j‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖R.symm (v m)‖ := PiLp.norm_apply_le _ j
              _ = ‖v m‖ := R.symm.norm_map _
              _ = 1 := by simp [v]
          have hratio : 1 ≤ α j / α k := (one_le_div (hα k)).2 (hanti hjk)
          calc α k * |(R.symm (v m)) j|
              ≤ α k * (α j / α k) := mul_le_mul_of_nonneg_left (hcoord.trans hratio) (hα k).le
            _ = α j := mul_div_cancel₀ _ (hα k).ne'
        · have hkj : k < j := lt_of_not_ge hjk
          let m' : Fin d := ⟨m.1, lt_of_lt_of_le m.2 (Nat.succ_le_of_lt k.2)⟩
          have hm'j : j ≠ m' := by
            intro h
            have h1 : m'.1 ≤ k.1 := Nat.lt_succ_iff.1 m.2
            have h2 : k.1 < j.1 := hkj
            omega
          have hvmj : (v m) j = 0 := by simp [v, m', hm'j]
          have hcoord : |(R.symm (v m)) j| ≤ α ilast / α i₀ := by
            calc |(R.symm (v m)) j|
                = |(R.symm (v m) - v m) j| := by simp [hvmj]
              _ = ‖((R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
                    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (v m) j‖ := by
                  simp [Real.norm_eq_abs]
              _ ≤ ‖((R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
                    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (v m)‖ :=
                  PiLp.norm_apply_le _ j
              _ ≤ ‖(R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
                    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖v m‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖(R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
                    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := by simp [v]
              _ ≤ α ilast / α i₀ := hRsymm
          have hratio : α ilast / α i₀ ≤ α j / α k := by
            have hnum : α ilast ≤ α j := hanti (Fin.le_def.2 (Nat.le_sub_one_of_lt j.2))
            have hden : α k ≤ α i₀ := hanti (Fin.le_def.2 (Nat.zero_le k.1))
            calc α ilast / α i₀
                ≤ α j / α i₀ := div_le_div_of_nonneg_right hnum (hα i₀).le
              _ ≤ α j / α k := div_le_div_of_nonneg_left (hα j).le (hα k) hden
          calc α k * |(R.symm (v m)) j|
              ≤ α k * (α j / α k) := mul_le_mul_of_nonneg_left (hcoord.trans hratio) (hα k).le
            _ = α j := mul_div_cancel₀ _ (hα k).ne'
      · dsimp only
        rw [smul_smul, one_div_mul_cancel (hα k).ne', one_smul]
    exact ZLattice.successiveMin_le (one_div_nonneg.2 (hα k).le) hv_lin hvL hvK
  have hposR : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBoxBody R α hα) (e k) :=
    ZLattice.successiveMin_pos (stdLattice d) (zero_mem_interior_rotatedBoxBody R α hα) (e k)
  rw [hmin0]
  linarith [div_le_div_of_nonneg_left zero_le_two hposR hminR]

private lemma exists_vertex_not_mem_rotatedBoxBody {d : ℕ} (hd : 0 < d)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (hint : ∀ i, ∃ n : ℕ, α i = n)
    (hRpos : 0 < ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖)
    (hRlt : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      1 / (Real.sqrt d * (α ⟨0, hd⟩ + 1))) :
    ∃ u : EuclideanSpace ℝ (Fin d),
      u ∈ (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∧
      u ∈ (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ∧
      u ∉ rotatedBoxBody R α hα := by
  let vertex : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ WithLp.toLp 2 fun i : Fin d ↦ if s i then α i else -α i
  have hvertex_apply : ∀ (s : Fin d → Bool) (i : Fin d),
      vertex s i = if s i then α i else -α i := fun _ _ ↦ rfl
  have hvertex_box : ∀ s, vertex s ∈ boxBody α hα := by
    intro s
    rw [mem_boxBody_iff]
    intro i
    rw [hvertex_apply]
    split_ifs <;> simp [abs_of_pos (hα i)]
  have hvertex_lat : ∀ s, vertex s ∈ stdLattice d := by
    intro s
    rw [mem_stdLattice_iff]
    intro i
    obtain ⟨n, hn⟩ := hint i
    rw [hvertex_apply, hn]
    split_ifs
    · exact ⟨(n : ℤ), by simp⟩
    · exact ⟨-(n : ℤ), by simp⟩
  by_contra hall
  push Not at hall
  have hfix_vertex : ∀ s, R.symm (vertex s) = vertex s := by
    intro s
    have hsR : vertex s ∈ rotatedBoxBody R α hα := hall (vertex s) (hvertex_box s) (hvertex_lat s)
    have hvsK : R.symm (vertex s) ∈ boxBody α hα := (mem_rotatedBoxBody_iff R α hα (vertex s)).1 hsR
    rw [mem_boxBody_iff] at hvsK
    have hsum_eq : ∑ i : Fin d, ‖R.symm (vertex s) i‖ ^ 2 = ∑ i : Fin d, ‖vertex s i‖ ^ 2 := by
      have hnorm : ‖R.symm (vertex s)‖ ^ 2 = ‖vertex s‖ ^ 2 := by rw [R.symm.norm_map]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hnorm
      exact hnorm
    have hcoord_sq : ∀ i : Fin d, ‖R.symm (vertex s) i‖ ^ 2 ≤ ‖vertex s i‖ ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hvertex_apply]
      have habs_u : |if s i then α i else -α i| = α i := by
        split_ifs <;> simp [abs_of_pos (hα i)]
      rw [habs_u]
      nlinarith [abs_nonneg (R.symm (vertex s) i), hvsK i]
    have hcoord_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ‖R.symm (vertex s) i‖ ^ 2 = ‖vertex s i‖ ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hcoord_sq i).1 hsum_eq
    have hunorm : ‖vertex s‖ ≤ α ⟨0, hd⟩ * Real.sqrt d := by
      have hball := boxBody_subset_closedBall hα (hα ⟨0, hd⟩).le
        (fun i ↦ hanti (Fin.le_def.2 (Nat.zero_le i.1))) (hvertex_box s)
      rwa [Metric.mem_closedBall, dist_zero_right] at hball
    have hdisp_lt : ‖R.symm (vertex s) - vertex s‖ < 1 := by
      have hden_pos : 0 < Real.sqrt d * (α ⟨0, hd⟩ + 1) := by
        have := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
        have := hα ⟨0, hd⟩
        positivity
      calc ‖R.symm (vertex s) - vertex s‖
          = ‖((R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (vertex s)‖ := by simp
        _ ≤ ‖(R.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖vertex s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖vertex s‖ := by
            rw [opNorm_symm_sub_id_eq]
        _ ≤ (1 / (Real.sqrt d * (α ⟨0, hd⟩ + 1))) * (α ⟨0, hd⟩ * Real.sqrt d) :=
            mul_le_mul hRlt.le hunorm (norm_nonneg _) (by positivity)
        _ < 1 := by
            rw [div_mul_eq_mul_div, div_lt_one hden_pos]
            have := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
            nlinarith
    ext i
    have hsq := hcoord_eq i (Finset.mem_univ i)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hsq
    have habs_eq : |R.symm (vertex s) i| = |vertex s i| :=
      (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 hsq
    have hdiff_lt : |R.symm (vertex s) i - vertex s i| < 1 := by
      calc |R.symm (vertex s) i - vertex s i|
          = ‖(R.symm (vertex s) - vertex s) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖R.symm (vertex s) - vertex s‖ := PiLp.norm_apply_le _ i
        _ < 1 := hdisp_lt
    obtain ⟨n, hn⟩ := hint i
    have hn_ge : 1 ≤ α i := by
      have hnpos : 0 < n := by
        have := hα i
        rw [hn] at this
        exact Nat.cast_pos.1 this
      rw [hn]
      exact_mod_cast hnpos
    have hu_abs : |vertex s i| = α i := by
      rw [hvertex_apply]
      split_ifs <;> simp [abs_of_pos (hα i)]
    rcases abs_eq_abs.1 habs_eq with heq | hneg
    · exact heq
    · exfalso
      rw [hneg] at hdiff_lt
      have htwo : |-vertex s i - vertex s i| = 2 * α i := by
        have : -vertex s i - vertex s i = -(2 * vertex s i) := by ring
        rw [this, abs_neg, abs_mul, Nat.abs_ofNat, hu_abs]
      linarith
  have hfix_basis : ∀ k : Fin d,
      R.symm (EuclideanSpace.single k (1 : ℝ)) = EuclideanSpace.single k (1 : ℝ) := by
    intro k
    let sPos : Fin d → Bool := fun _ ↦ true
    let sNeg : Fin d → Bool := fun i ↦ decide (i ≠ k)
    have hsub : vertex sPos - vertex sNeg = (2 * α k) • EuclideanSpace.single k (1 : ℝ) := by
      ext i
      by_cases hik : i = k
      · subst hik
        simp [sPos, sNeg, hvertex_apply, two_mul]
      · simp [sPos, sNeg, hik, hvertex_apply]
    have h2α : 2 * α k ≠ 0 := by linarith [hα k]
    have hsmul : (2 * α k) • R.symm (EuclideanSpace.single k (1 : ℝ)) =
        (2 * α k) • EuclideanSpace.single k (1 : ℝ) := by
      calc (2 * α k) • R.symm (EuclideanSpace.single k (1 : ℝ))
          = R.symm ((2 * α k) • EuclideanSpace.single k (1 : ℝ)) := (map_smul _ _ _).symm
        _ = R.symm (vertex sPos - vertex sNeg) := by rw [← hsub]
        _ = R.symm (vertex sPos) - R.symm (vertex sNeg) := map_sub _ _ _
        _ = vertex sPos - vertex sNeg := by rw [hfix_vertex sPos, hfix_vertex sNeg]
        _ = (2 * α k) • EuclideanSpace.single k (1 : ℝ) := hsub
    exact smul_right_injective _ h2α hsmul
  have hR_id : (R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    ext x i
    have hx : x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
      ext r
      simp [Pi.single_apply]
    have hRsymm_x : R.symm x = x := by
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [map_smul, hfix_basis, ← hx]
    have hRx : R x = x := by
      calc R x = R (R.symm x) := by rw [hRsymm_x]
        _ = x := R.apply_symm_apply x
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hRx
  rw [hR_id, sub_self, norm_zero] at hRpos
  exact lt_irrefl 0 hRpos

/-! ### Section 4: Strict stability in critical configurations (`thm:strict_stability`) -/

/-- **Theorem 5 (Strict Stability in Critical Configurations)** (`V2.tex:191-196`):
when `K_0 = ∏_{i=1}^d [-α_i, α_i]` is an integer box (`α_1 ≥ ... ≥ α_d ∈ ℤ_{>0}`), there exists
`δ > 0` such that every nontrivial rotation `R ∈ SO(d)` with `0 < ‖R - I‖ < δ` satisfies the
strict Betke-Henk-Wills inequality `G(K_R, ℤ^d) < ℛ(K_R, ℤ^d)`. -/
theorem strict_stability_integer_box {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (hint : ∀ i, ∃ n : ℕ, α i = n) :
    ∃ δ > 0, ∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
      LinearMap.det (R : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 →
      0 < ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ →
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ < δ →
      latticePointCount (stdLattice d) (rotatedBoxBody R α hα) <
        bhwBound (stdLattice d) (rotatedBoxBody R α hα) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun R _ hpos _ ↦ ?_⟩
    have hRid : (R : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0)) := by
      ext x i
      exact Fin.elim0 i
    rw [hRid, sub_self, norm_zero] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨1, zero_lt_one, fun R hdet hpos _ ↦ ?_⟩
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let b : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    have hb0 : b 0 = e₀ := by
      ext i
      fin_cases i
      simp [b, e₀]
    have hdet_eq : (R e₀) 0 = 1 := by
      have hmat := LinearMap.det_toMatrix b
        (R : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      rw [hdet, Matrix.det_fin_one] at hmat
      have hentry : LinearMap.toMatrix b b
          (R : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) 0 0 = (R e₀) 0 := by
        simp [LinearMap.toMatrix_apply, b, hb0]
      linarith
    have hRid : (R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext x i
      fin_cases i
      have hx : x = x 0 • e₀ := by
        ext j
        fin_cases j
        simp [e₀]
      conv_lhs => rw [hx]
      simp [map_smul, hdet_eq]
    rw [hRid, sub_self, norm_zero] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let i₀ : Fin d := ⟨0, hd⟩
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  refine ⟨min (α ilast / α i₀) (1 / (Real.sqrt d * (α i₀ + 1))), ?_, fun R _ hpos hlt ↦ ?_⟩
  · refine lt_min (div_pos (hα ilast) (hα i₀)) ?_
    have := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
    have := hα i₀
    positivity
  have hlt1 : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ < α ilast / α i₀ :=
    lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ < 1 / (Real.sqrt d * (α i₀ + 1)) :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  have hΔ1 : exteriorBoxDist hd α = 1 := exteriorBoxDist_eq_one_of_nat hd α hint
  have hsub :
      ((rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    refine rotatedBoxBody_inter_stdLattice_subset hd R α hα hanti ?_
    rwa [hΔ1]
  obtain ⟨u, huK, huL, huR⟩ := exists_vertex_not_mem_rotatedBoxBody hd R α hα hanti hint hpos hlt2
  have hssub :
      ((rotatedBoxBody R α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) ⊂
        (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hsub, fun hrev ↦ ?_⟩
    exact huR (hrev ⟨huK, huL⟩).1
  have hcount_lt : latticePointCount (stdLattice d) (rotatedBoxBody R α hα) <
      bhwBound (stdLattice d) (boxBody α hα) := by
    rw [← latticePointCount_boxBody_eq_bhwBound α hα hanti hint]
    exact latticePointCount_lt_of_ssubset (stdLattice d) hssub
  have hbhw_le : bhwBound (stdLattice d) (boxBody α hα) ≤
      bhwBound (stdLattice d) (rotatedBoxBody R α hα) :=
    bhwBound_boxBody_le_bhwBound_rotatedBoxBody hd R α hα hanti hlt1.le
  exact lt_of_lt_of_le hcount_lt hbhw_le

/-! ### Section 5: Explicit stability radius (`V2.tex:230-236`) -/

/-- **Theorem 6a (Explicit Stability Radius for Lattice Point Count)** (`V2.tex:230-236`):
for any axis-aligned box `K_0 = ∏_{i=1}^d [-α_i, α_i]` with `α_1 ≥ ... ≥ α_d > 0`, if
`‖R - I‖ < Δ / (√d (α_0 + Δ))`, then `G(K_R, ℤ^d) ≤ G(K_0, ℤ^d) ≤ ℛ(K_0, ℤ^d)`. -/
theorem explicit_stability_radius_count {d : ℕ} (hd : 0 < d)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      exteriorBoxDist hd α / (Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α))) :
    latticePointCount (stdLattice d) (rotatedBoxBody R α hα) ≤
        latticePointCount (stdLattice d) (boxBody α hα) ∧
      latticePointCount (stdLattice d) (rotatedBoxBody R α hα) ≤
        bhwBound (stdLattice d) (boxBody α hα) := by
  have hsub := rotatedBoxBody_inter_stdLattice_subset hd R α hα hanti hR
  have hdisc : DiscreteTopology (stdLattice d).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (stdLattice d))
  have hfin : ((boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
    AddSubgroup.finite_inter (stdLattice d).toAddSubgroup (boxBody α hα).isBounded
  have hcount : latticePointCount (stdLattice d) (rotatedBoxBody R α hα) ≤
      latticePointCount (stdLattice d) (boxBody α hα) := by
    rw [latticePointCount_def, latticePointCount_def]
    exact Set.ncard_le_ncard hsub hfin
  exact ⟨hcount, hcount.trans (betkeHenkWills_boxBody α hα hanti)⟩

/-- **Theorem 6b (Explicit Stability Radius for Integer Boxes)** (`V2.tex:230-236`):
when `K_0` is an integer box (`α_1 ≥ ... ≥ α_d ∈ ℤ_{>0}`), the Betke-Henk-Wills inequality
holds for `K_R = R K_0` whenever `‖R - I‖ < Δ / (√d (α_0 + Δ))`. -/
theorem explicit_stability_radius_integer_box {d : ℕ} (hd : 0 < d)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (hint : ∀ i, ∃ n : ℕ, α i = n)
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      exteriorBoxDist hd α / (Real.sqrt d * (α ⟨0, hd⟩ + exteriorBoxDist hd α))) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBoxBody R α hα) := by
  rw [betkeHenkWillsHolds_iff]
  have hΔ1 : exteriorBoxDist hd α = 1 := exteriorBoxDist_eq_one_of_nat hd α hint
  have hR1 : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
    1 / (Real.sqrt d * (α ⟨0, hd⟩ + 1)) := by
    rwa [hΔ1] at hR
  let i₀ : Fin d := ⟨0, hd⟩
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hratio : 1 / (Real.sqrt d * (α i₀ + 1)) ≤ α ilast / α i₀ := by
    obtain ⟨n, hn⟩ := hint ilast
    have hnpos : 0 < n := by
      have := hα ilast
      rw [hn] at this
      exact Nat.cast_pos.1 this
    have hilast_ge : 1 ≤ α ilast := by
      rw [hn]
      exact_mod_cast hnpos
    have hsqrtd_ge : 1 ≤ Real.sqrt d := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.2 hd)
    have hden_ge : α i₀ ≤ Real.sqrt d * (α i₀ + 1) := by
      have := hα i₀
      nlinarith
    calc 1 / (Real.sqrt d * (α i₀ + 1))
        ≤ 1 / α i₀ := one_div_le_one_div_of_le (hα i₀) hden_ge
      _ ≤ α ilast / α i₀ := div_le_div_of_nonneg_right hilast_ge (hα i₀).le
  have hcount := (explicit_stability_radius_count hd R α hα hanti hR).2
  have hbhw := bhwBound_boxBody_le_bhwBound_rotatedBoxBody hd R α hα hanti (hR1.le.trans hratio)
  exact hcount.trans hbhw

end Papers.arxiv_2602_06662
