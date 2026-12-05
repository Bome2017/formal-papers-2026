module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.Saturation
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Side Assignment, Conjugation Stability, and Continued Arguments

This module formalizes the geometric side-assignment core of Section 2.3 (lines 405–476) of
*A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Modular integer indexing**: `finOfInt` and its arithmetic API.
* **Lifted arguments and conjugation**: `exists_lifted_arg_of_isStrictlyPosConvex`,
  `isStrictlyPosConvex_conj_reverse`, and `isMinBranchAreaPolygon_conj`.
* **Half-open side assignment**: `exists_halfOpen_side_assignment`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Modular Integer Indexing -/

/-- Reduction of an integer `m : ℤ` modulo `N` into `Fin N`. -/
def finOfInt (N : ℕ) [NeZero N] (m : ℤ) : Fin N :=
  ⟨(m % (N : ℤ)).toNat, by
    have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr (NeZero.pos N))
    have := Int.emod_nonneg m (Int.natCast_pos.mpr (NeZero.pos N)).ne'; omega⟩

/-- Definitional unfolding of `finOfInt`. -/
theorem finOfInt_def (N : ℕ) [NeZero N] (m : ℤ) :
    finOfInt N m = ⟨(m % (N : ℤ)).toNat, by
      have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr (NeZero.pos N))
      have := Int.emod_nonneg m (Int.natCast_pos.mpr (NeZero.pos N)).ne'; omega⟩ := by rfl

/-- Underlying natural-number value of `finOfInt N m`. -/
@[simp, grind =]
theorem finOfInt_val (N : ℕ) [NeZero N] (m : ℤ) :
    (finOfInt N m).val = (m % (N : ℤ)).toNat := by rfl

/-- On natural numbers, `finOfInt N (n : ℤ)` reduces via `Fin.ofNat N n`. -/
@[simp, grind =]
theorem finOfInt_natCast (N : ℕ) [NeZero N] (n : ℕ) :
    finOfInt N (n : ℤ) = Fin.ofNat N n := by
  ext; simp only [finOfInt_val, Fin.val_ofNat]; rw [← Int.natCast_emod, Int.toNat_natCast]

/-- Applying `finOfInt N` to the value of `i : Fin N` recovers `i`. -/
@[grind =]
theorem finOfInt_fin_val {N : ℕ} [NeZero N] (i : Fin N) : finOfInt N (i.val : ℤ) = i := by
  ext; simp

/-- `finOfInt N` is periodic with period `N`. -/
@[grind =]
theorem finOfInt_add_self (N : ℕ) [NeZero N] (m : ℤ) :
    finOfInt N (m + (N : ℤ)) = finOfInt N m := by ext; simp [finOfInt_val]

/-- `finOfInt N` is invariant under subtracting `N`. -/
@[grind =]
theorem finOfInt_sub_self (N : ℕ) [NeZero N] (m : ℤ) :
    finOfInt N (m - (N : ℤ)) = finOfInt N m := by ext; simp [finOfInt_val]

/-- `finOfInt N` is additive into `Fin N`. -/
@[simp, grind =]
theorem finOfInt_add (N : ℕ) [NeZero N] (a b : ℤ) :
    finOfInt N (a + b) = finOfInt N a + finOfInt N b := by
  have hN0 : (N : ℤ) ≠ 0 := (Int.natCast_pos.mpr (NeZero.pos N)).ne'
  ext; simp only [finOfInt_val, Fin.val_add]
  have ha := Int.toNat_of_nonneg (Int.emod_nonneg a hN0)
  have hb := Int.toNat_of_nonneg (Int.emod_nonneg b hN0)
  have hab := Int.toNat_of_nonneg (Int.emod_nonneg (a + b) hN0)
  zify; rw [hab, ha, hb, Int.add_emod]

/-- `finOfInt N` preserves subtraction into `Fin N`. -/
@[simp, grind =]
theorem finOfInt_sub (N : ℕ) [NeZero N] (a b : ℤ) :
    finOfInt N (a - b) = finOfInt N a - finOfInt N b := by
  apply eq_sub_of_add_eq; rw [← finOfInt_add, sub_add_cancel]

/-- `finOfInt N 0 = 0`. -/
@[simp, grind =]
theorem finOfInt_zero (N : ℕ) [NeZero N] : finOfInt N 0 = 0 := by ext; simp

/-- `finOfInt N 1 = 1`. -/
@[simp, grind =]
theorem finOfInt_one (N : ℕ) [NeZero N] : finOfInt N 1 = (1 : Fin N) := by
  ext; simp only [finOfInt_val, Fin.val_one']
  rw [← Int.natCast_one, ← Int.natCast_emod, Int.toNat_natCast]

private lemma fin_add_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) : a + 1 ≠ a := by
  intro h; have h1 : (1 : Fin N) = 0 := by simpa using congrArg (· - a) h
  have := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < N)] at this

private lemma periodic_add_mul_int {N : ℕ} {G : Type*} [AddCommGroup G] {f : ℤ → G} {T : G}
    (hper : ∀ m : ℤ, f (m + (N : ℤ)) = f m + T) (z c : ℤ) :
    f (z + c * (N : ℤ)) = f z + c • T := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + ((n : ℤ) + 1) * (N : ℤ) = (z + (n : ℤ) * (N : ℤ)) + (N : ℤ) by ring, hper, ih,
      add_zsmul, one_zsmul, add_assoc]
  | pred n ih =>
    have h1 := hper (z + (-(n : ℤ) - 1) * (N : ℤ))
    rw [show z + (-(n : ℤ) - 1) * (N : ℤ) + (N : ℤ) = z + (-(n : ℤ)) * (N : ℤ) by ring, ih] at h1
    have hsub : ((-(n : ℤ) - 1 : ℤ) • T) + T = (-(n : ℤ)) • T := by
      simp [sub_eq_add_neg, add_zsmul, add_assoc]
    rw [← hsub, ← add_assoc] at h1; exact add_right_cancel h1.symm

private lemma finOfInt_eq_iff_exists_mul {N : ℕ} [NeZero N] (a b : ℤ) :
    finOfInt N a = finOfInt N b ↔ ∃ c : ℤ, a = b + c * (N : ℤ) := by
  have hdec : ∀ m : ℤ, m = ((finOfInt N m).val : ℤ) + (m / (N : ℤ)) * (N : ℤ) := fun m ↦ by
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
    rw [finOfInt_val, Int.toNat_of_nonneg (Int.emod_nonneg m hN.ne')]
    linarith [Int.mul_ediv_add_emod m (N : ℤ)]
  exact ⟨fun h ↦ ⟨a / (N : ℤ) - b / (N : ℤ), by
    have ha := hdec a; have hb := hdec b; rw [h] at ha; linarith⟩, fun ⟨c, hc⟩ ↦ by
    rw [hc, finOfInt_add, show finOfInt N (c * (N : ℤ)) = 0 by ext; simp [finOfInt_val],
      add_zero]⟩

/-- Any branch-and-area-minimizing invariant polygon contains `0` in its interior. -/
theorem zero_mem_interior_of_isMinBranchAreaPolygon {N : ℕ} {ζ : ℂ} {P : Set ℂ}
    (hext : ExtremalPolygonSpec N ζ) (hmin : IsMinBranchAreaPolygon N ζ P) :
    (0 : ℂ) ∈ interior P :=
  zero_mem_interior_of_nonreal_polytope hext.1 hext.2.1 hext.2.2.1.le (by
    obtain ⟨c, hc⟩ := hmin.1.2.1
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
    exact ⟨c, interior_subset hc, c + ((r / 2 : ℝ) : ℂ), interior_subset (hb (by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]; linarith)), fun h ↦ by
      have hre := congrArg Complex.re (show ((r / 2 : ℝ) : ℂ) = 0 by linear_combination -h)
      simp at hre; linarith⟩) hmin.1.1 hmin.1.2.2.1

/-! ### Area Form, Lifted Arguments, and Conjugation -/

private lemma areaForm_polar (r₁ r₂ θ₁ θ₂ : ℝ) :
    Complex.orientation.areaForm ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
      ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) = r₁ * r₂ * Real.sin (θ₂ - θ₁) := by
  simp only [Complex.areaForm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    mul_neg]
  rw [show (r₁ : ℂ) * Complex.exp (-((θ₁ : ℂ) * Complex.I)) *
      ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
      ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) by
    push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

private lemma areaForm_conj (u w : ℂ) :
    Complex.orientation.areaForm (conj u) (conj w) = -Complex.orientation.areaForm u w := by
  simp only [Complex.areaForm, Complex.conj_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma areaForm_mul_left (ζ u w : ℂ) :
    Complex.orientation.areaForm (ζ * u) (ζ * w) = ‖ζ‖ ^ 2 * Complex.orientation.areaForm u w := by
  simp only [Complex.areaForm, map_mul]
  rw [show conj ζ * conj u * (ζ * w) = ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (conj u * w) by
      rw [mul_mul_mul_comm, Complex.conj_mul', Complex.ofReal_pow],
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- If `0 ∈ interior (poly.hull ℝ)` for a strictly positively convex polygon, every vertex is
nonzero and consecutive vertices span a positively oriented triangle with the origin. -/
theorem areaForm_vertex_next_pos {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    (h0 : (0 : ℂ) ∈ interior (poly.hull ℝ)) (i : Fin N) :
    poly i ≠ 0 ∧ 0 < Complex.orientation.areaForm (poly i) (poly (i + 1)) := by
  have h0_mem := Polygon.mem_openEdgeHalfPlane_iff.mp
    (Set.mem_iInter.mp (hsp.interior_hull_eq_iInter_openEdgeHalfPlane ▸ h0) i)
  rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub, zero_sub,
    LinearMap.map_sub₂, map_neg, map_neg, Complex.orientation.areaForm_apply_self, neg_zero,
    sub_zero, Complex.orientation.areaForm_swap (poly (i + 1)) (poly i), neg_neg] at h0_mem
  exact ⟨fun h0i ↦ by simp [h0i] at h0_mem, h0_mem⟩

/-- Reversing the complex conjugate of a strictly positively convex polygon preserves strict
positive convexity. -/
theorem isStrictlyPosConvex_conj_reverse {N : ℕ} {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation) :
    ((poly.map Complex.conjCLE.toAffineMap).reverse).IsStrictlyPosConvex Complex.orientation := by
  have hm : (poly.map Complex.conjCLE.toAffineMap).IsStrictlyPosConvex (-Complex.orientation) := by
    refine ⟨hsp.three_le, fun i k hki hkj ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
      Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub]
    change 0 < (-Complex.orientation).areaForm
      (conj (poly (finRotate N i)) - conj (poly i)) (conj (poly k) - conj (poly i))
    rw [← map_sub, ← map_sub, Orientation.areaForm_neg_orientation, LinearMap.neg_apply,
      LinearMap.neg_apply, areaForm_conj, neg_neg]
    simpa [Polygon.edgeVec_def, vsub_eq_sub] using
      Polygon.mem_openEdgeHalfPlane_iff.mp (hsp.vertex_mem_openEdgeHalfPlane i k hki hkj)
  simpa using (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
    (-Complex.orientation) (poly.map Complex.conjCLE.toAffineMap)).mpr hm

private lemma eq_shift_of_isStrictlyPosConvex_hull_eq {N : ℕ} [NeZero N]
    {poly₁ poly₂ : Polygon ℂ N} (hsp₁ : poly₁.IsStrictlyPosConvex Complex.orientation)
    (hsp₂ : poly₂.IsStrictlyPosConvex Complex.orientation)
    (hhull : poly₁.hull ℝ = poly₂.hull ℝ) :
    ∃ s : Fin N, ∀ i : Fin N, poly₁ i = poly₂ (i + s) := by
  have hvset : poly₁.vertexSet = poly₂.vertexSet := by
    rw [← hsp₁.extremePoints_hull, hhull, hsp₂.extremePoints_hull]
  obtain ⟨s, hs⟩ := Polygon.mem_vertexSet_iff.mp (hvset ▸ poly₁.apply_mem_vertexSet 0)
  have hind : ∀ k : ℕ, (hk : k < N) → poly₁ ⟨k, hk⟩ = poly₂ (⟨k, hk⟩ + s) := fun k ↦ by
    induction k with
    | zero => intro hk; simpa using hs.symm
    | succ k ih =>
      intro hk; let j : Fin N := ⟨k, by omega⟩
      have hj1 : (⟨k + 1, hk⟩ : Fin N) = j + 1 := by
        ext; simp [j, Fin.val_add, Nat.mod_eq_of_lt hk,
          Nat.mod_eq_of_lt (by have := hsp₁.three_le; omega : 1 < N)]
      rw [hj1]; have hprev := ih (by omega)
      obtain ⟨m, hm⟩ := Polygon.mem_vertexSet_iff.mp (hvset ▸ poly₁.apply_mem_vertexSet (j + 1))
      have hm_ne : m ≠ j + s := fun heq ↦ fin_add_one_ne (by have := hsp₁.three_le; omega) j
        (hsp₁.injective (by rw [← hm, heq, ← hprev]))
      have hm_eq : m = j + s + 1 := by
        by_contra hne
        have hpos2 := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hsp₂.vertex_mem_openEdgeHalfPlane (j + s) m hm_ne (by rw [finRotate_apply]; exact hne))
        rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub] at hpos2
        obtain ⟨l, hl⟩ := Polygon.mem_vertexSet_iff.mp
          (hvset.symm ▸ poly₂.apply_mem_vertexSet (j + s + 1))
        have hpos1 := Polygon.mem_openEdgeHalfPlane_iff.mp (hsp₁.vertex_mem_openEdgeHalfPlane j l
          (fun h ↦ fin_add_one_ne (by have := hsp₁.three_le; omega) (j + s)
            (hsp₂.injective (by rw [← hl, h, hprev])))
          (by rw [finRotate_apply]; exact fun h ↦ hne (hsp₂.injective (by rw [hm, ← h, hl]))))
        rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub, hprev, ← hm, hl,
          Complex.orientation.areaForm_swap] at hpos1
        linarith
      rw [← hm, hm_eq]; congr 1; abel
  exact ⟨s, fun i ↦ hind i.val i.isLt⟩

/-- Existence of strictly increasing, `2π`-periodic lifted real arguments for a strictly positively
convex polygon containing `0` in its interior. -/
theorem exists_lifted_arg_of_isStrictlyPosConvex {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    (h0 : (0 : ℂ) ∈ interior (poly.hull ℝ)) :
    ∃ Φ : ℤ → ℝ, StrictMono Φ ∧ (∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi) ∧
      (∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi) ∧
      (∀ m : ℤ, poly (finOfInt N m) =
        (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I)) := by
  have hn3 : 3 ≤ N := hsp.three_le; have hN_pos : 0 < N := by omega
  have hN0 : (N : ℤ) ≠ 0 := (Int.natCast_pos.mpr hN_pos).ne'
  have hinfo := isPolytope_hull_of_isStrictlyPosConvex hsp
  obtain ⟨poly₀, hsp₀, hhull₀, -, hmono₀⟩ :=
    exists_isStrictlyPosConvex_polygon_of_isPolytope hinfo.1 hinfo.2.1 hinfo.2.2.2.symm
  obtain ⟨s, hs⟩ := eq_shift_of_isStrictlyPosConvex_hull_eq hsp hsp₀ hhull₀.symm
  have hmono : StrictMono fun i : Fin N ↦ Complex.arg (poly₀ i) := hmono₀ h0
  have h0' : (0 : ℂ) ∈ interior (poly₀.hull ℝ) := hhull₀.symm ▸ h0
  let Φ₀ : ℤ → ℝ := fun m ↦
    Complex.arg (poly₀ (finOfInt N m)) + ((m / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  have hper₀ : ∀ m : ℤ, Φ₀ (m + (N : ℤ)) = Φ₀ m + 2 * Real.pi := fun m ↦ by
    have hdiv : (m + (N : ℤ)) / (N : ℤ) = m / (N : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hN0]
    simp only [Φ₀, finOfInt_add_self, hdiv]; push_cast; ring
  have hpol₀ : ∀ m : ℤ, poly₀ (finOfInt N m) =
      (‖poly₀ (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ₀ m : ℂ) * Complex.I) := fun m ↦ by
    dsimp [Φ₀]; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [show ((((m / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((m / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hstep₀ : ∀ m : ℤ, 0 < Φ₀ (m + 1) - Φ₀ m ∧ Φ₀ (m + 1) - Φ₀ m < Real.pi := fun m ↦ by
    set r : ℕ := (m % (N : ℤ)).toNat
    have hr_lt : r < N := by
      have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hN_pos); have := Int.emod_nonneg m hN0
      omega
    have hm_eq : m = (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg m hN0)]; exact (Int.mul_ediv_add_emod m (N : ℤ)).symm
    have hpos_lt2pi : 0 < Φ₀ (m + 1) - Φ₀ m ∧ Φ₀ (m + 1) - Φ₀ m < 2 * Real.pi := by
      by_cases hr1 : r + 1 < N
      · have hdiv1 : (m + 1) / (N : ℤ) = m / (N : ℤ) := by
          have h1 := Int.mul_ediv_add_emod (m + 1) (N : ℤ)
          have h2 := Int.emod_nonneg (m + 1) hN0
          have h3 := Int.emod_lt_of_pos (m + 1) (Int.natCast_pos.mpr hN_pos); nlinarith
        have hlt : finOfInt N m < finOfInt N (m + 1) := by
          rw [Fin.lt_def, finOfInt_val, finOfInt_val,
            show (m + 1) % (N : ℤ) = (r : ℤ) + 1 by
              have h1 := Int.mul_ediv_add_emod (m + 1) (N : ℤ)
              rw [hdiv1] at h1; linarith]
          omega
        dsimp [Φ₀]; rw [hdiv1]
        exact ⟨by linarith [hmono hlt], by
          linarith [(Complex.arg_mem_Ioc (poly₀ (finOfInt N (m + 1)))).2,
            (Complex.arg_mem_Ioc (poly₀ (finOfInt N m))).1]⟩
      · have hN1 : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
        have hm1 : m + 1 = (N : ℤ) * (m / (N : ℤ) + 1) := by
          conv_lhs => rw [hm_eq]
          rw [show r = N - 1 by omega, add_assoc, hN1]; ring
        have hdiv1 : (m + 1) / (N : ℤ) = m / (N : ℤ) + 1 := by
          rw [hm1, Int.mul_ediv_cancel_left _ hN0]
        have hfin1 : finOfInt N (m + 1) = 0 := by ext; simp [finOfInt_val, hm1]
        have hfin0 : (0 : Fin N) < finOfInt N m := by
          rw [Fin.lt_def, Fin.val_zero, finOfInt_val]; change 0 < r; omega
        dsimp [Φ₀]; rw [hdiv1, hfin1]; push_cast
        exact ⟨by linarith [(Complex.arg_mem_Ioc (poly₀ 0)).1,
            (Complex.arg_mem_Ioc (poly₀ (finOfInt N m))).2], by linarith [hmono hfin0]⟩
    have harea := (areaForm_vertex_next_pos hsp₀ h0' (finOfInt N m)).2
    rw [show finOfInt N m + 1 = finOfInt N (m + 1) by simp] at harea
    rw [hpol₀ m, hpol₀ (m + 1), areaForm_polar] at harea
    have hsin := pos_of_mul_pos_right harea (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine ⟨hpos_lt2pi.1, ?_⟩
    by_contra hge; rw [not_lt] at hge
    have hsn := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (x := Φ₀ (m + 1) - Φ₀ m - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at hsn; linarith
  let Φ : ℤ → ℝ := fun m ↦ Φ₀ (m + (s.val : ℤ))
  have hgap : ∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi := fun m ↦ by
    have := hstep₀ (m - 1 + (s.val : ℤ))
    rwa [show m - 1 + (s.val : ℤ) + 1 = m + (s.val : ℤ) by ring] at this
  refine ⟨Φ, strictMono_int_of_lt_succ fun m ↦ by
      have := (hgap (m + 1)).1; rw [add_sub_cancel_right] at this; linarith,
    fun m ↦ by dsimp [Φ]; rw [show m + (N : ℤ) + (s.val : ℤ) = (m + (s.val : ℤ)) + (N : ℤ) by
      ring, hper₀],
    hgap, fun m ↦ ?_⟩
  have hidx : finOfInt N (m + (s.val : ℤ)) = finOfInt N m + s := by simp
  dsimp [Φ]; rw [hs (finOfInt N m), ← hidx]; exact hpol₀ (m + (s.val : ℤ))

/-- Complex conjugation preserves `IsMinBranchAreaPolygon`. -/
theorem isMinBranchAreaPolygon_conj {N : ℕ} {ζ : ℂ} {P : Set ℂ}
    (hmin : IsMinBranchAreaPolygon N ζ P) :
    IsMinBranchAreaPolygon N (conj ζ) (Complex.conjCLE '' P) := by
  let e : ℂ ≃ₗ[ℝ] ℂ := Complex.conjCLE.toLinearEquiv
  have he_eq : ∀ Q : Set ℂ, Complex.conjCLE '' Q = e '' Q := fun _ ↦ rfl
  have he_inv : ∀ Q : Set ℂ, e '' (e '' Q) = Q := fun Q ↦ by
    ext z; simp only [Set.mem_image, e, ContinuousLinearEquiv.coe_toLinearEquiv,
      Complex.conjCLE_apply]
    exact ⟨fun ⟨_, ⟨x, hx, hxw⟩, hwz⟩ ↦ (by rw [← hwz, ← hxw, Complex.conj_conj] : x = z) ▸ hx,
      fun hz ↦ ⟨conj z, ⟨z, hz, rfl⟩, Complex.conj_conj z⟩⟩
  have he_ext : ∀ Q : Set ℂ, (e '' Q).extremePoints ℝ = e '' Q.extremePoints ℝ := fun Q ↦ by
    ext y; constructor
    · intro hy; obtain ⟨x, hxP, rfl⟩ := extremePoints_subset hy
      rw [mem_extremePoints_iff_left] at hy
      exact ⟨x, ⟨hxP, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx⟩ ↦ e.injective (hy.2 (e x₁)
        ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, by
          rw [← hx, map_add, map_smul, map_smul]⟩)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩; rw [mem_extremePoints_iff_left] at hx ⊢
      refine ⟨⟨x, hx.1, rfl⟩, fun y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩ ⟨a, b, ha, hb, hab, hy⟩ ↦ ?_⟩
      subst hy₁ hy₂; exact congrArg e (hx.2 x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, e.injective (by
        rw [map_add, map_smul, map_smul, hy])⟩)
  have he_int : ∀ Q : Set ℂ, (interior (e '' Q)).Nonempty ↔ (interior Q).Nonempty := fun Q ↦ by
    rw [show interior (e '' Q) = Complex.conjCLE.toHomeomorph '' interior Q from
      (Complex.conjCLE.toHomeomorph.image_interior Q).symm]; exact Set.image_nonempty
  have he_smul : ∀ Q : Set ℂ, ((conj ζ) • (e '' Q)) ⊆ (e '' Q) ↔ (ζ • Q) ⊆ Q := fun Q ↦ ⟨by
    rintro hsub _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hw_eq⟩ := hsub ⟨e z, ⟨z, hz, rfl⟩, rfl⟩
    have hweq : w = ζ * z := by simpa [e, smul_eq_mul, map_mul] using congrArg conj hw_eq
    change ζ * z ∈ Q; rwa [← hweq], by
    rintro hsub _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ζ * z, hsub ⟨z, hz, rfl⟩, by simp [e, smul_eq_mul, map_mul]⟩⟩
  have he_branch : ∀ Q : Set ℂ,
      vertexBranchCount (Algebra.lmul ℝ ℂ (conj ζ)) (e '' Q) =
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ) Q := fun Q ↦ by
    have hfix : vertexFixedCount (Algebra.lmul ℝ ℂ (conj ζ)) (e '' Q) =
        vertexFixedCount (Algebra.lmul ℝ ℂ ζ) Q := by
      rw [vertexFixedCount_def, vertexFixedCount_def, he_ext Q]
      have hset : {v ∈ e '' Q.extremePoints ℝ |
            (Algebra.lmul ℝ ℂ (conj ζ)) v ∈ e '' Q.extremePoints ℝ} =
          e '' {v ∈ Q.extremePoints ℝ | (Algebra.lmul ℝ ℂ ζ) v ∈ Q.extremePoints ℝ} := by
        ext y; simp only [Set.mem_image, e, ContinuousLinearEquiv.coe_toLinearEquiv,
          Complex.conjCLE_apply]
        exact ⟨fun ⟨⟨x, hx, hyx⟩, w, hw, hw_eq⟩ ↦ ⟨x, ⟨hx, by
            have hw' : w = ζ * x := by simpa [← hyx, map_mul] using congrArg conj hw_eq
            change ζ * x ∈ Q.extremePoints ℝ; rwa [← hw']⟩, hyx⟩,
          fun ⟨x, ⟨hx, hTx⟩, hyx⟩ ↦ ⟨⟨x, hx, hyx⟩, ζ * x, hTx, by simp [← hyx, map_mul]⟩⟩
      rw [hset, Set.ncard_image_of_injective _ e.injective]
    rw [vertexBranchCount_def, vertexBranchCount_def, he_ext Q,
      Set.ncard_image_of_injective _ e.injective, hfix]
  have he_vol : ∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty →
      (Q.extremePoints ℝ).ncard = N →
      MeasureTheory.volume.real (e '' Q) = MeasureTheory.volume.real Q := by
    intro Q hQ_poly hQ_int hQ_card
    obtain ⟨poly, hsp, hhull, -, -⟩ :=
      exists_isStrictlyPosConvex_polygon_of_isPolytope hQ_poly hQ_int hQ_card.symm
    have : NeZero N := ⟨by have := hsp.three_le; omega⟩
    let poly' : Polygon ℂ N := (poly.map Complex.conjCLE.toAffineMap).reverse
    have hsp' := isStrictlyPosConvex_conj_reverse hsp
    have hhull' : poly'.hull ℝ = e '' Q := by
      rw [Polygon.hull_reverse, Polygon.hull_map, hhull]; rfl
    rw [← hhull', volume_real_hull_eq_signedArea_complex hsp', ← hhull,
      volume_real_hull_eq_signedArea_complex hsp,
      Polygon.signedArea_eq_shoelaceAt _ (0 : ℂ), Polygon.signedArea_eq_shoelaceAt _ (0 : ℂ),
      Polygon.shoelaceAt_def, Polygon.shoelaceAt_def]
    congr 1
    refine Fintype.sum_equiv
      { toFun := fun i : Fin N ↦ -(i + 1), invFun := fun j : Fin N ↦ (-j) - 1,
        left_inv := fun i ↦ by dsimp; rw [neg_neg, add_sub_cancel_right],
        right_inv := fun j ↦ by dsimp; rw [sub_add_cancel, neg_neg] } _ _ fun i ↦ ?_
    have hp' : ∀ k : Fin N, poly' k = conj (poly (-k)) := fun k ↦ by
      simp only [poly', Polygon.reverse_apply, Polygon.map_apply]; rfl
    simp only [Equiv.coe_fn_mk, vsub_eq_sub, sub_zero, finRotate_apply]
    change Complex.orientation.areaForm (poly' i) (poly' (i + 1)) = _
    rw [hp', hp', areaForm_conj, Complex.orientation.areaForm_swap (poly (-i)) (poly (-(i + 1))),
      neg_neg, show -(i + 1) + 1 = -i by rw [neg_add, add_assoc, neg_add_cancel, add_zero]]
  have he_norm : ∀ Q : Set ℂ, IsNormalizedInvariantPolygon N (conj ζ) (e '' Q) ↔
      IsNormalizedInvariantPolygon N ζ Q := fun Q ↦ ⟨fun ⟨hQp, hQi, hQinv, hQc, hQb, v, hv, hn⟩ ↦ by
    rw [he_ext] at hv; obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨he_inv Q ▸ hQp.image_linearMap e.toLinearMap, (he_int Q).mp hQi, (he_smul Q).mp hQinv,
      by rwa [he_ext, Set.ncard_image_of_injective _ e.injective] at hQc,
      fun z hz ↦ by simpa [e] using hQb (e z) ⟨z, hz, rfl⟩, w, hw, by simpa [e] using hn⟩,
    fun ⟨hQp, hQi, hQinv, hQc, hQb, v, hv, hn⟩ ↦ ⟨hQp.image_linearMap e.toLinearMap,
      (he_int Q).mpr hQi, (he_smul Q).mpr hQinv,
      by rw [he_ext, Set.ncard_image_of_injective _ e.injective, hQc],
      by rintro _ ⟨z, hz, rfl⟩; simpa [e] using hQb z hz,
      e v, he_ext Q ▸ ⟨v, hv, rfl⟩, by simpa [e] using hn⟩⟩
  refine ⟨(he_norm P).mpr hmin.1, fun Q hQp hQi hQinv hQcard ↦ ?_, fun Q hQn hQb ↦ ?_⟩
  · have hQ_eq : Q = e '' (e '' Q) := (he_inv Q).symm
    rw [he_eq P, he_branch P, show vertexBranchCount (Algebra.lmul ℝ ℂ (conj ζ)) Q =
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ) (e '' Q) by
        conv_lhs => rw [hQ_eq]; exact he_branch _]
    exact hmin.2.1 (e '' Q) (hQp.image_linearMap e.toLinearMap) ((he_int Q).mpr hQi)
      ((he_smul (e '' Q)).mp (by rwa [he_inv Q]))
      (by rw [he_ext, Set.ncard_image_of_injective _ e.injective, hQcard])
  · have hQ_eq : Q = e '' (e '' Q) := (he_inv Q).symm
    have hQn' : IsNormalizedInvariantPolygon N ζ (e '' Q) := (he_norm (e '' Q)).mp (hQ_eq ▸ hQn)
    rw [he_eq P, he_vol P hmin.1.1 hmin.1.2.1 hmin.1.2.2.2.1,
      show MeasureTheory.volume.real Q = MeasureTheory.volume.real (e '' Q) by
        conv_lhs => rw [hQ_eq]; exact he_vol (e '' Q) hQn'.1 hQn'.2.1 hQn'.2.2.2.1]
    exact hmin.2.2 (e '' Q) hQn'
      (by rw [← he_branch (e '' Q), ← hQ_eq, hQb, he_eq P, he_branch P])

/-! ### Sector, Cut Polytope, and Side Assignment Helpers -/

/-- Polar-coordinate characterization of an open sector spanned by two rays separated by less than
`π`. -/
theorem polar_openSector_iff {r₁ r₂ r θ₁ θ₂ θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr : 0 < r) (h12_0 : 0 < θ₂ - θ₁) (h12_pi : θ₂ - θ₁ < Real.pi) :
    (0 < Complex.orientation.areaForm ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      0 < Complex.orientation.areaForm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) ↔
    ∃ k : ℤ, θ₁ + 2 * Real.pi * (k : ℝ) < θ ∧ θ < θ₂ + 2 * Real.pi * (k : ℝ) := by
  rw [areaForm_polar, areaForm_polar]
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    have hs1 : 0 < Real.sin (θ - θ₁) := pos_of_mul_pos_right h1 (by positivity)
    have hs2 : 0 < Real.sin (θ₂ - θ) := pos_of_mul_pos_right h2 (by positivity)
    let k : ℤ := ⌊(θ - θ₁) / (2 * Real.pi)⌋
    have hk_le := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le
      ((θ - θ₁) / (2 * Real.pi)))
    have hk_lt := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one
      ((θ - θ₁) / (2 * Real.pi)))
    set α : ℝ := θ - θ₁ - (k : ℝ) * (2 * Real.pi)
    have hsα : 0 < Real.sin α := by
      rwa [show θ - θ₁ = α + (k : ℝ) * (2 * Real.pi) by dsimp [α]; ring,
        Real.sin_add_int_mul_two_pi] at hs1
    have hα_pos : 0 < α := lt_of_le_of_ne (by dsimp [α]; linarith) fun h0 ↦ by
      rw [← h0, Real.sin_zero] at hsα; exact lt_irrefl _ hsα
    have hα_lt_pi : α < Real.pi := by
      by_contra hge; rw [not_lt] at hge
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := α - 2 * Real.pi)
        (by dsimp [α]; linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at this; linarith
    set β : ℝ := (θ₂ - θ₁) - α
    have hsβ : 0 < Real.sin β := by
      rwa [show θ₂ - θ = β + ((-k : ℤ) : ℝ) * (2 * Real.pi) by dsimp [β, α]; push_cast; ring,
        Real.sin_add_int_mul_two_pi] at hs2
    have hβ_pos : 0 < β := by
      by_contra hle; rw [not_lt] at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := β) hle (by dsimp [β]; linarith)]
    exact ⟨k, by dsimp [α] at hα_pos; linarith, by dsimp [β, α] at hβ_pos; linarith⟩
  · rintro ⟨k, hk1, hk2⟩
    have h1 : 0 < Real.sin (θ - θ₁) := by
      rw [show θ - θ₁ = (θ - θ₁ - 2 * Real.pi * (k : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (θ₂ - θ) := by
      rw [show θ₂ - θ = (θ₂ + 2 * Real.pi * (k : ℝ) - θ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact ⟨mul_pos (mul_pos hr₁ hr) h1, mul_pos (mul_pos hr hr₂) h2⟩

private lemma eq_of_same_ray_frontier {P : Set ℂ} (hconv : Convex ℝ P) (hcl : IsClosed P)
    (h0 : (0 : ℂ) ∈ interior P) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ frontier P) (hz₂ : z₂ ∈ frontier P)
    {c : ℝ} (hc : 0 < c) (hray : z₂ = c • z₁) : z₁ = z₂ := by
  have hz₁P : z₁ ∈ P := hcl.closure_eq ▸ hz₁.1
  have hz₂P : z₂ ∈ P := hcl.closure_eq ▸ hz₂.1
  rcases lt_trichotomy c 1 with hlt | rfl | hgt
  · exact (hz₂.2 ((show z₂ = c • z₁ + (1 - c) • (0 : ℂ) by rw [smul_zero, add_zero, hray]) ▸
      hconv.combo_self_interior_mem_interior hz₁P h0 hc.le (sub_pos.mpr hlt) (by ring))).elim
  · simp [hray]
  · exact (hz₁.2 ((show z₁ = c⁻¹ • z₂ + (1 - c⁻¹) • (0 : ℂ) by
      rw [smul_zero, add_zero, hray, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]) ▸
      hconv.combo_self_interior_mem_interior hz₂P h0 (inv_nonneg.mpr hc.le)
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)) (by ring))).elim

private lemma not_mem_halfPlane_iff_openSector {P : Set ℂ} (hconv : Convex ℝ P) (hcl : IsClosed P)
    (h0 : (0 : ℂ) ∈ interior P) {u w : ℂ} (hu : u ∈ frontier P) (hw : w ∈ frontier P)
    (hD : 0 < Complex.orientation.areaForm u w) {v : ℂ} (hv : v ∈ P.extremePoints ℝ) :
    Complex.orientation.areaForm (w - u) (v - u) < 0 ↔
      0 < Complex.orientation.areaForm u v ∧ 0 < Complex.orientation.areaForm v w := by
  have huP : u ∈ P := hcl.closure_eq ▸ hu.1
  have hwP : w ∈ P := hcl.closure_eq ▸ hw.1
  have hvP : v ∈ P := extremePoints_subset hv
  set D := Complex.orientation.areaForm u w
  set a := Complex.orientation.areaForm v w / D
  set b := Complex.orientation.areaForm u v / D
  have hv_lin : v = a • u + b • w := by
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    apply mul_left_cancel₀ hDC
    have h1 : (D : ℂ) * (a • u + b • w) =
        (Complex.orientation.areaForm v w : ℂ) * u +
        (Complex.orientation.areaForm u v : ℂ) * w := by
      dsimp [a, b]; simp only [mul_add]; push_cast
      rw [← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC, ← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC]
    rw [h1]; simp only [D, Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    apply Complex.ext <;> simp <;> ring
  have harea : Complex.orientation.areaForm (w - u) (v - u) = (1 - a - b) * D := by
    rw [show v - u = (a - 1) • u + b • w by rw [hv_lin]; module, LinearMap.map_sub₂, map_add,
      map_add, map_smul, map_smul, map_smul, map_smul, Complex.orientation.areaForm_apply_self,
      Complex.orientation.areaForm_apply_self, Complex.orientation.areaForm_swap w u]
    simp only [D, smul_eq_mul]; ring
  have hcontra_neg : ∀ {p q : ℂ} {s t : ℝ}, p ∈ frontier P → q ∈ P →
      v = s • p + t • q → 1 < s + t → t ≤ 0 → False := by
    intro p q s t hp hq hlin hst ht
    have hs : 0 < s := by linarith
    have h1t : 0 < 1 - t := by linarith
    have hmem : (1 / (1 - t)) • v + ((-t) / (1 - t)) • q ∈ P :=
      hconv hvP hq (div_nonneg zero_le_one h1t.le) (div_nonneg (by linarith) h1t.le)
        (by field_simp [h1t.ne']; ring)
    have hp_eq : p = ((1 - t) / s) • ((1 / (1 - t)) • v + ((-t) / (1 - t)) • q) +
        ((s + t - 1) / s) • (0 : ℂ) := by
      rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul,
        show (1 - t) / s * (1 / (1 - t)) = 1 / s by field_simp [h1t.ne', hs.ne'],
        show (1 - t) / s * (-t / (1 - t)) = -t / s by field_simp [h1t.ne', hs.ne'],
        hlin, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hs.ne', one_smul]; module
    exact hp.2 (hp_eq ▸ hconv.combo_self_interior_mem_interior hmem h0
      (div_nonneg h1t.le hs.le) (div_pos (by linarith) hs) (by field_simp [hs.ne']; ring))
  rw [harea]
  constructor
  · intro hneg
    have hab1 : 1 < a + b := by nlinarith [hneg, hD]
    have hb_pos : 0 < b := by_contra fun h ↦ hcontra_neg hu hwP hv_lin hab1 (not_lt.mp h)
    have ha_pos : 0 < a := by_contra fun h ↦
      hcontra_neg hw huP (by rw [hv_lin, add_comm]) (by linarith) (not_lt.mp h)
    exact ⟨by nlinarith [div_mul_cancel₀ (Complex.orientation.areaForm u v) hD.ne'],
      by nlinarith [div_mul_cancel₀ (Complex.orientation.areaForm v w) hD.ne']⟩
  · rintro ⟨h1, h2⟩
    have ha_pos : 0 < a := div_pos h2 hD
    have hb_pos : 0 < b := div_pos h1 hD
    have hab1 : 1 < a + b := by
      by_contra hle; rw [not_lt] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have huv_mem : (a / (a + b)) • u + (b / (a + b)) • w ∈ P :=
          hconv huP hwP (div_nonneg ha_pos.le (by linarith)) (div_nonneg hb_pos.le (by linarith))
            (by field_simp [show a + b ≠ 0 by linarith])
        have hv_int : v ∈ interior P :=
          (show v = (a + b) • ((a / (a + b)) • u + (b / (a + b)) • w) + (1 - a - b) • (0 : ℂ) by
            rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ (by linarith), mul_div_cancel₀ _ (by linarith), hv_lin]) ▸
            hconv.combo_self_interior_mem_interior huv_mem h0 (by linarith) (by linarith) (by ring)
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hv_int)
        have hstep : ∀ s : ℝ, |s| < r → v + (s : ℂ) ∈ P := fun s hs ↦ interior_subset (hball (by
          simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real] using hs))
        have hseg : v ∈ openSegment ℝ (v + ((r / 2 : ℝ) : ℂ)) (v + ((-(r / 2) : ℝ) : ℂ)) :=
          ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
            simp only [Complex.real_smul]; push_cast; ring⟩
        have hre := congrArg Complex.re (show ((r / 2 : ℝ) : ℂ) = 0 by
          have := (mem_extremePoints_iff_left.mp hv).2 _
            (hstep (r / 2) (by rw [abs_of_pos (by linarith)]; linarith)) _
            (hstep (-(r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) hseg
          linear_combination this)
        simp at hre; linarith
      · have hseg : v ∈ openSegment ℝ u w := ⟨a, b, ha_pos, hb_pos, heq, hv_lin.symm⟩
        have h1 := (mem_extremePoints_iff_left.mp hv).2 u huP w hwP hseg
        have h2 := (mem_extremePoints_iff_left.mp hv).2 w hwP u huP
          ((openSegment_symm ℝ u w).symm ▸ hseg)
        have hD' : 0 < Complex.orientation.areaForm u w := hD
        rw [h1.trans h2.symm, Complex.orientation.areaForm_apply_self] at hD'
        exact lt_irrefl 0 hD'
    nlinarith [hD, hab1]

private lemma eq_smul_of_areaForm_zero {u w : ℂ} (hu : u ≠ 0)
    (h : Complex.orientation.areaForm u w = 0) : ∃ t : ℝ, w = t • u := by
  refine ⟨(conj u * w).re / ‖u‖ ^ 2, ?_⟩
  have hprod : conj u * w = ((conj u * w).re : ℂ) :=
    Complex.ext rfl (by simpa [Complex.areaForm] using h)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)))
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) * w = (u * conj u) * w := by
        rw [mul_comm u, Complex.conj_mul', Complex.ofReal_pow]
    _ = ((conj u * w).re : ℂ) * u := by rw [mul_assoc, mul_comm u]; conv_lhs => rw [hprod]
    _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (((conj u * w).re / ‖u‖ ^ 2) • u) := by
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)]

private lemma mem_edgeSet_of_hull_areaForm_zero {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation) {e : Fin N} {x : ℂ}
    (hx : x ∈ poly.hull ℝ)
    (h0 : Complex.orientation.areaForm (poly.edgeVec e) (x -ᵥ poly e) = 0) :
    x ∈ poly.edgeSet ℝ e := by
  classical
  rw [Polygon.hull_def, Polygon.vertexSet_def, convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨t, c, hc_nn, hc_sum, hc_eq⟩ := hx
  let ψ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun z ↦ Complex.orientation.areaForm (poly.edgeVec e) (z -ᵥ poly e))
    (Complex.orientation.areaForm (poly.edgeVec e)) (poly e) fun _ ↦ by simp
  have hsum0 : ∑ k ∈ t, c k * ψ (poly k) = 0 := by
    have hψ_x : ψ x = 0 := h0
    rw [← hψ_x, ← hc_eq, Finset.map_affineCombination _ _ _ hc_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]; simp [smul_eq_mul]
  have hnn : ∀ k ∈ t, 0 ≤ c k * ψ (poly k) := fun k hk ↦ mul_nonneg (hc_nn k hk)
    (Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hsp.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane e k))
  let w : Fin N → ℝ := fun k ↦ if k ∈ t then c k else 0
  have hw_zero : ∀ k, k ∉ ({e, finRotate N e} : Finset (Fin N)) → w k = 0 := fun k hk ↦ by
    dsimp [w]; split_ifs with hkt
    · have hne : k ≠ e ∧ k ≠ finRotate N e := by simpa using hk
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k hkt)).resolve_right
        (Polygon.mem_openEdgeHalfPlane_iff.mp
          (hsp.vertex_mem_openEdgeHalfPlane e k hne.1 hne.2)).ne'
    · rfl
  have hne_e : e ≠ finRotate N e := by
    rw [finRotate_apply]; exact (fin_add_one_ne (by have := hsp.three_le; omega) e).symm
  have hsum2 : w e + w (finRotate N e) = 1 := by
    rw [← Finset.sum_pair hne_e, Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
      hw_zero k hk]; simp [w, hc_sum]
  have hvec2 : x = w e • poly e + w (finRotate N e) • poly (finRotate N e) := by
    rw [← Finset.sum_pair (f := fun k ↦ w k • poly k) hne_e,
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by rw [hw_zero k hk, zero_smul],
      ← hc_eq, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum,
      ← Finset.sum_subset (Finset.subset_univ t) (fun k _ hk ↦ by simp [w, hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [w, hk]
  rw [Polygon.edgeSet, affineSegment_eq_segment, hvec2]
  exact ⟨w e, w (finRotate N e), by dsimp [w]; split_ifs with h; exacts [hc_nn _ h, le_rfl],
    by dsimp [w]; split_ifs with h; exacts [hc_nn _ h, le_rfl], hsum2, rfl⟩

private lemma cut_polytope_extremePoints_subset {N : ℕ} [NeZero N] {poly y : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    (hspy : y.IsStrictlyPosConvex Complex.orientation)
    (h0P : (0 : ℂ) ∈ interior (poly.hull ℝ)) (h0y : (0 : ℂ) ∈ interior (y.hull ℝ))
    (hy_front : ∀ j : Fin N, y j ∈ frontier (poly.hull ℝ)) (j : Fin N)
    (hne : poly.hull ℝ ∩ y.closedEdgeHalfPlane Complex.orientation j ≠ poly.hull ℝ) :
    let P := poly.hull ℝ; let H := y.closedEdgeHalfPlane Complex.orientation j; let Q := P ∩ H
    Convex.IsPolytope Q ∧
    Q.extremePoints ℝ ⊆ {v ∈ P.extremePoints ℝ | v ∈ H} ∪ {y j, y (j + 1)} := by
  classical
  intro P H Q
  have hP_info := isPolytope_hull_of_isStrictlyPosConvex hsp
  have hQ_conv : Convex ℝ Q := hP_info.1.convex.inter (y.convex_closedEdgeHalfPlane _ j)
  have hQ_cpt : IsCompact Q := hP_info.1.isCompact.inter_right (y.isClosed_closedEdgeHalfPlane _ j)
  have hsub : Q.extremePoints ℝ ⊆ {v ∈ P.extremePoints ℝ | v ∈ H} ∪ {y j, y (j + 1)} := by
    intro z hz
    have hzQ : z ∈ Q := extremePoints_subset hz
    let φ : ℂ → ℝ := fun x ↦ Complex.orientation.areaForm (y (j + 1) - y j) (x - y j)
    have hφ_aff : ∀ (s t : ℝ) (u w : ℂ), s + t = 1 → φ (s • u + t • w) = s * φ u + t * φ w := by
      intro s t u w hst
      have hsub' : s • u + t • w - y j = s • (u - y j) + t • (w - y j) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
      change Complex.orientation.areaForm (y (j + 1) - y j) (s • u + t • w - y j) = _
      rw [hsub', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hzH : 0 ≤ φ z := by
      simpa [φ, Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub] using
        Polygon.mem_closedEdgeHalfPlane_iff.mp hzQ.2
    rcases lt_or_eq_of_le hzH with hpos | hzero
    · left; refine ⟨⟨hzQ.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx⟩ ↦ ?_⟩, hzQ.2⟩
      set M := |φ x₁| + |φ x₂| + 1; let ε : ℝ := min (min a b / 2) (φ z / (2 * M))
      have hε_pos : 0 < ε := by positivity
      have hε_ab : ε < a ∧ ε < b := ⟨lt_of_le_of_lt (min_le_left _ _) (by
        linarith [min_le_left a b]), lt_of_le_of_lt (min_le_left _ _) (by
        linarith [min_le_right a b])⟩
      have hε_φ : ε * |φ x₁ - φ x₂| ≤ φ z / 2 := by
        have h1 : ε ≤ φ z / (2 * M) := min_le_right _ _
        have h2 : |φ x₁ - φ x₂| ≤ M := by dsimp [M]; linarith [abs_sub (φ x₁) (φ x₂)]
        have h3 : (φ z / (2 * M)) * M = φ z / 2 := by field_simp [show M ≠ 0 by positivity]
        nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
      let z₁ := (a + ε) • x₁ + (b - ε) • x₂; let z₂ := (a - ε) • x₁ + (b + ε) • x₂
      have hφ_z : a * φ x₁ + b * φ x₂ = φ z := by rw [← hφ_aff a b x₁ x₂ hab, hx]
      have hz₁Q : z₁ ∈ Q := ⟨hP_info.1.convex hx₁ hx₂ (by linarith) (by linarith) (by linarith),
        Polygon.mem_closedEdgeHalfPlane_iff.mpr (by
          rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub]
          change 0 ≤ φ z₁; rw [hφ_aff (a + ε) (b - ε) x₁ x₂ (by linarith)]
          nlinarith [neg_abs_le (φ x₁ - φ x₂), hφ_z, hε_φ, hpos])⟩
      have hz₂Q : z₂ ∈ Q := ⟨hP_info.1.convex hx₁ hx₂ (by linarith) (by linarith) (by linarith),
        Polygon.mem_closedEdgeHalfPlane_iff.mpr (by
          rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub]
          change 0 ≤ φ z₂; rw [hφ_aff (a - ε) (b + ε) x₁ x₂ (by linarith)]
          nlinarith [le_abs_self (φ x₁ - φ x₂), hφ_z, hε_φ, hpos])⟩
      have hmid : z ∈ openSegment ℝ z₁ z₂ := ⟨1 / 2, 1 / 2, by positivity, by positivity,
        by norm_num, by dsimp [z₁, z₂]; rw [← hx]; simp only [Complex.real_smul]; push_cast; ring⟩
      have hz₁_eq := (mem_extremePoints_iff_left.mp hz).2 z₁ hz₁Q z₂ hz₂Q hmid
      have hdiff0 : (-ε) • (x₂ - x₁) = 0 := by
        have hsub1 : z₁ - z = (-ε) • (x₂ - x₁) := by
          dsimp [z₁]; rw [← hx]; simp only [Complex.real_smul]; push_cast; ring
        rw [← hsub1, hz₁_eq, sub_self]
      have hx12 : x₂ = x₁ := sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_left (by linarith))
      rw [← hx, hx12, ← add_smul, hab, one_smul]
    · right
      have hyne : y (j + 1) - y j ≠ 0 := sub_ne_zero.mpr fun h ↦
        fin_add_one_ne (by have := hspy.three_le; omega) j (hspy.injective h)
      obtain ⟨t, ht⟩ := eq_smul_of_areaForm_zero hyne hzero.symm
      have hz_eq : z = (1 - t) • y j + t • y (j + 1) := by
        rw [show z = y j + (z - y j) by abel, ht]; module
      have hclP : closure P = P := hP_info.1.isCompact.isClosed.closure_eq
      have hyjQ : y j ∈ Q := ⟨hclP ▸ (hy_front j).1, y.apply_mem_closedEdgeHalfPlane_self _ j⟩
      have hyj1Q : y (j + 1) ∈ Q := ⟨hclP ▸ (hy_front (j + 1)).1, by
        rw [← finRotate_apply]; exact y.apply_finRotate_mem_closedEdgeHalfPlane _ j⟩
      have hnot_same_edge : ∀ e : Fin N,
          ¬ (y j ∈ poly.edgeSet ℝ e ∧ y (j + 1) ∈ poly.edgeSet ℝ e) := by
        rintro e ⟨he1, he2⟩
        rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] at he1 he2
        obtain ⟨a₁, b₁, _, _, hab₁, h1⟩ := he1; obtain ⟨a₂, b₂, _, _, hab₂, h2⟩ := he2
        have hy_diff : y (j + 1) - y j = (b₂ - b₁) • (poly (e + 1) - poly e) := by
          rw [← h1, ← h2, show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith]; module
        have hy_e : y j - poly e = b₁ • (poly (e + 1) - poly e) := by
          rw [← h1, show a₁ = 1 - b₁ by linarith]; module
        have hlin_eq : ∀ x : ℂ, φ x =
            (b₂ - b₁) * Complex.orientation.areaForm (poly (e + 1) - poly e) (x - poly e) := by
          intro x; dsimp [φ]
          rw [show x - y j = (x - poly e) - (y j - poly e) by abel, hy_diff, hy_e,
            LinearMap.map_smul₂, map_sub, map_smul, Complex.orientation.areaForm_apply_self,
            smul_zero, sub_zero, smul_eq_mul]
        have h0_y : 0 < φ 0 := by
          have h := Polygon.mem_openEdgeHalfPlane_iff.mp
            (Set.mem_iInter.mp (hspy.interior_hull_eq_iInter_openEdgeHalfPlane ▸ h0y) j)
          rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub] at h; exact h
        have h0_p : 0 < Complex.orientation.areaForm (poly (e + 1) - poly e) (0 - poly e) := by
          have h := Polygon.mem_openEdgeHalfPlane_iff.mp
            (Set.mem_iInter.mp (hsp.interior_hull_eq_iInter_openEdgeHalfPlane ▸ h0P) e)
          rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub] at h; exact h
        have hbb_pos : 0 < b₂ - b₁ := by nlinarith [hlin_eq 0, h0_y, h0_p]
        apply hne; refine Set.Subset.antisymm Set.inter_subset_left fun x hx ↦ ⟨hx, ?_⟩
        rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub,
          vsub_eq_sub]; change 0 ≤ φ x; rw [hlin_eq x]
        have hxp := Polygon.mem_closedEdgeHalfPlane_iff.mp
          (Set.mem_iInter.mp (hsp.hull_eq_iInter_closedEdgeHalfPlane ▸ hx) e)
        rw [Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub, vsub_eq_sub] at hxp
        exact mul_nonneg hbb_pos.le hxp
      have hcontra_openSeg : ∀ {u₁ u₂ u₃ : ℂ}, u₁ ∈ P → u₂ ∈ P → u₃ ∈ frontier P →
          u₃ ∈ openSegment ℝ u₁ u₂ →
          ∃ e : Fin N, u₁ ∈ poly.edgeSet ℝ e ∧ u₂ ∈ poly.edgeSet ℝ e ∧ u₃ ∈ poly.edgeSet ℝ e := by
        intro u₁ u₂ u₃ hu₁ hu₂ hu₃ ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩
        obtain ⟨e, t', ht', heq⟩ :=
          Polygon.mem_boundary_iff.mp (hsp.frontier_hull_eq_boundary ▸ hu₃)
        have he3 : u₃ ∈ poly.edgeSet ℝ e := by
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact ⟨1 - t', t', sub_nonneg.mpr ht'.2, ht'.1, by ring, by
            rw [← heq, Polygon.edgePath, AffineMap.lineMap_apply_module]⟩
        have hψ : ∀ x ∈ P, 0 ≤ Complex.orientation.areaForm (poly.edgeVec e) (x -ᵥ poly e) :=
          fun x hx ↦ Polygon.mem_closedEdgeHalfPlane_iff.mp
            (Set.mem_iInter.mp (hsp.hull_eq_iInter_closedEdgeHalfPlane ▸ hx) e)
        have hψ3 : Complex.orientation.areaForm (poly.edgeVec e) (u₃ -ᵥ poly e) = 0 := by
          rw [← heq, Polygon.edgePath, AffineMap.lineMap_apply_module, vsub_eq_sub,
            show (1 - t') • poly e + t' • poly (finRotate N e) - poly e = t' • poly.edgeVec e by
              rw [Polygon.edgeVec_def, vsub_eq_sub]; module,
            map_smul, Complex.orientation.areaForm_apply_self, smul_zero]
        have hcomb0 : s₁ * Complex.orientation.areaForm (poly.edgeVec e) (u₁ -ᵥ poly e) +
            s₂ * Complex.orientation.areaForm (poly.edgeVec e) (u₂ -ᵥ poly e) = 0 := by
          rw [← hψ3, ← hcomb]; simp only [vsub_eq_sub]
          rw [show s₁ • u₁ + s₂ • u₂ - poly e = s₁ • (u₁ - poly e) + s₂ • (u₂ - poly e) by
            rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hs12, one_smul],
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hψ1 := hψ u₁ hu₁; have hψ2 := hψ u₂ hu₂
        exact ⟨e, mem_edgeSet_of_hull_areaForm_zero hsp hu₁ (by nlinarith),
          mem_edgeSet_of_hull_areaForm_zero hsp hu₂ (by nlinarith), he3⟩
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · obtain ⟨e, -, hy1e, hyje⟩ := hcontra_openSeg hzQ.1 hyj1Q.1 (hy_front j)
          ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos (by linarith),
            div_pos (by linarith) (by linarith), by field_simp [show 1 - t ≠ 0 by linarith]; ring,
            by rw [hz_eq, smul_add, smul_smul, smul_smul, one_div,
                inv_mul_cancel₀ (show 1 - t ≠ 0 by linarith), one_smul]; module⟩
        exact (hnot_same_edge e ⟨hyje, hy1e⟩).elim
      · simp [hz_eq]
      · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
        · have hseg : z ∈ openSegment ℝ (y j) (y (j + 1)) :=
            ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, by ring, hz_eq.symm⟩
          have h1 := (mem_extremePoints_iff_left.mp hz).2 (y j) hyjQ (y (j + 1)) hyj1Q hseg
          have h2 := (mem_extremePoints_iff_left.mp hz).2 (y (j + 1)) hyj1Q (y j) hyjQ
            ((openSegment_symm ℝ (y j) (y (j + 1))).symm ▸ hseg)
          exact (hyne (sub_eq_zero.mpr (h1.trans h2.symm).symm)).elim
        · simp [hz_eq]
        · obtain ⟨e, hyje, -, hy1e⟩ := hcontra_openSeg hyjQ.1 hzQ.1 (hy_front (j + 1))
            ⟨(t - 1) / t, 1 / t, div_pos (by linarith) ht_pos, div_pos one_pos ht_pos,
              by field_simp [ht_pos.ne']; ring, by
                rw [hz_eq, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ ht_pos.ne',
                  one_smul]; module⟩
          exact (hnot_same_edge e ⟨hyje, hy1e⟩).elim
  have hP_fin : (P.extremePoints ℝ).Finite := hP_info.2.2.1 ▸ poly.finite_vertexSet
  have hsub1 : {v ∈ P.extremePoints ℝ | v ∈ H} ⊆ P.extremePoints ℝ := fun _ hv ↦ hv.1
  have hfin_rhs : ({v ∈ P.extremePoints ℝ | v ∈ H} ∪ ({y j, y (j + 1)} : Set ℂ)).Finite :=
    (hP_fin.subset hsub1).union (Set.toFinite _)
  have hQ_fin : (Q.extremePoints ℝ).Finite := hfin_rhs.subset hsub
  have hQ_hull : Q = convexHull ℝ (Q.extremePoints ℝ) := by
    have hcl := closure_convexHull_extremePoints hQ_cpt hQ_conv
    rwa [(hQ_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, eq_comm] at hcl
  refine ⟨?_, hsub⟩
  rw [hQ_hull, ← hQ_fin.coe_toFinset]; exact Convex.isPolytope_convexHull_finset _

private lemma shift_of_unique_periodic {N : ℕ} (hN : 0 < N) (I : ℤ → ℤ → Prop)
    (huniq : ∀ m, ∃! n, I m n) (hper : ∀ m n, I m n → I (m + (N : ℤ)) (n + (N : ℤ)))
    (hstep : ∀ m n₁ n₂, I m n₁ → I (m + 1) n₂ → n₁ < n₂) :
    ∃ c : ℤ, ∀ m : ℤ, I m (m + c) := by
  let u : ℤ → ℤ := fun m ↦ Classical.choose (huniq m).exists
  have hu : ∀ m, I m (u m) := fun m ↦ Classical.choose_spec (huniq m).exists
  have hu_per : ∀ m, u (m + (N : ℤ)) = u m + (N : ℤ) := fun m ↦
    (huniq (m + (N : ℤ))).unique (hu _) (hper m (u m) (hu m))
  have hu_inc : ∀ m, 1 ≤ u (m + 1) - u m := fun m ↦ by
    have := hstep m (u m) (u (m + 1)) (hu m) (hu (m + 1)); omega
  have hsum_N : ∑ k ∈ Finset.range N, (u ((k : ℤ) + 1) - u (k : ℤ)) = (N : ℤ) := by
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (u ((k : ℤ) + 1) - u (k : ℤ)) =
        u (n : ℤ) - u 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [htele N, show (N : ℤ) = 0 + (N : ℤ) by ring, hu_per 0]; ring
  have hu_eq1 : ∀ k : ℕ, k < N → u ((k : ℤ) + 1) - u (k : ℤ) = 1 := fun k hk ↦ by
    have hdiff0 : ∑ m ∈ Finset.range N, ((u ((m : ℤ) + 1) - u (m : ℤ)) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_N, Finset.sum_const, Finset.card_range]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by
      have := hu_inc (m : ℤ); omega).mp hdiff0 k (Finset.mem_range.mpr hk)
    omega
  have hu_step : ∀ m : ℤ, u (m + 1) = u m + 1 := fun m ↦ by
    have : NeZero N := ⟨hN.ne'⟩
    have hm_eq : m = ((finOfInt N m).val : ℤ) + (m / (N : ℤ)) * (N : ℤ) := by
      rw [finOfInt_val, Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_pos.mpr hN).ne')]
      linarith [Int.mul_ediv_add_emod m (N : ℤ)]
    rw [hm_eq, add_right_comm, periodic_add_mul_int hu_per, periodic_add_mul_int hu_per]
    linarith [hu_eq1 (finOfInt N m).val (finOfInt N m).isLt]
  refine ⟨u 0, fun m ↦ ?_⟩
  have hum : u m = m + u 0 := by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hu_step, ih]; ring
    | pred n ih => have := hu_step (-(n : ℤ) - 1); rw [sub_add_cancel] at this; omega
  exact hum ▸ hu m

/-! ### Half-Open Side Assignment Theorem -/

/-- **Half-open side assignment** (Section 2.3, `eq:contacts`): under `ExtremalPolygonSpec N ζ`,
replacing `(ζ, P)` by `(conj ζ, conj '' P)` if necessary, there is a branch-and-area-minimizing
`N`-gon `poly`, a cyclic shift `s : Fin N`, and weights `β : Fin N → ℝ` in `[0, 1)` such that
`ζ' * poly (i - s) = β i • poly (i - 1) + (1 - β i) • poly i` for every `i : Fin N`. -/
theorem exists_halfOpen_side_assignment {N : ℕ} [NeZero N] {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) :
    ∃ (ζ' : ℂ) (P' : Set ℂ) (poly : Polygon ℂ N) (s : Fin N) (β : Fin N → ℝ),
      (ζ' = ζ ∨ ζ' = conj ζ) ∧
      ExtremalPolygonSpec N ζ' ∧
      IsMinBranchAreaPolygon N ζ' P' ∧
      poly.IsStrictlyPosConvex Complex.orientation ∧
      poly.hull ℝ = P' ∧
      (∀ i : Fin N, 0 ≤ β i ∧ β i < 1) ∧
      (∀ i : Fin N, ζ' * poly (i - s) = β i • poly (i - 1) + (1 - β i) • poly i) := by
  classical
  have hn3 : 3 ≤ N := extremalPolygonSpec_three_le hext
  have hN_pos : 0 < N := by omega
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hext.2.1
  obtain ⟨P, hmin⟩ := exists_isMinBranchAreaPolygon hext
  obtain ⟨poly, hsp, hhull, -, -⟩ :=
    exists_isStrictlyPosConvex_polygon_of_isPolytope hmin.1.1 hmin.1.2.1 hmin.1.2.2.2.1.symm
  have h0P : (0 : ℂ) ∈ interior P := zero_mem_interior_of_isMinBranchAreaPolygon hext hmin
  have hsat := saturation_of_extremalPolygonSpec hext hmin.1.1 hmin.1.2.1 hmin.1.2.2.1
    hmin.1.2.2.2.1.le
  let y : Polygon ℂ N := ⟨fun j ↦ ζ * poly j⟩
  have hspy : y.IsStrictlyPosConvex Complex.orientation := by
    refine ⟨hsp.three_le, fun i k hki hkj ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    change 0 < Complex.orientation.areaForm (ζ * poly (finRotate N i) - ζ * poly i)
      (ζ * poly k - ζ * poly i)
    rw [← mul_sub, ← mul_sub, areaForm_mul_left]
    have hm := Polygon.mem_openEdgeHalfPlane_iff.mp (hsp.vertex_mem_openEdgeHalfPlane i k hki hkj)
    rw [Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hm
    exact mul_pos (sq_pos_of_pos hext.2.1) hm
  have hy_hull : y.hull ℝ = ζ • P := by
    let T : ℂ →ᵃ[ℝ] ℂ := (Algebra.lmul ℝ ℂ ζ).toAffineMap
    have hmap : y = poly.map T := by ext j; simp [y, Polygon.map_apply, T]
    rw [hmap, Polygon.hull_map, hhull]; ext z; simp [Set.mem_smul_set, T]
  have h0y : (0 : ℂ) ∈ interior (y.hull ℝ) := by
    rw [hy_hull, show (ζ • P) = (Homeomorph.mulLeft₀ ζ hζ0) '' P by
      ext z; simp [Set.mem_smul_set], ← (Homeomorph.mulLeft₀ ζ hζ0).image_interior]
    exact ⟨0, h0P, by simp⟩
  have hy_front : ∀ j : Fin N, y j ∈ frontier P := fun j ↦
    hsat.2.1 (poly j) (hhull ▸ hsp.extremePoints_hull ▸ poly.apply_mem_vertexSet j)
  obtain ⟨Φ₀, hΦ₀_mono, hΦ₀_per, hΦ₀_gap, hΦ₀_pol⟩ :=
    exists_lifted_arg_of_isStrictlyPosConvex hsp (hhull.symm ▸ h0P)
  obtain ⟨Ψ, hΨ_mono, hΨ_per, hΨ_gap, hΨ_pol⟩ :=
    exists_lifted_arg_of_isStrictlyPosConvex hspy h0y
  have hΦ₀_shift : ∀ z c : ℤ, Φ₀ (z + c * (N : ℤ)) = Φ₀ z + (c : ℝ) * (2 * Real.pi) :=
    fun z c ↦ by simpa [zsmul_eq_mul] using periodic_add_mul_int hΦ₀_per z c
  have hΨ_shift : ∀ z c : ℤ, Ψ (z + c * (N : ℤ)) = Ψ z + (c : ℝ) * (2 * Real.pi) :=
    fun z c ↦ by simpa [zsmul_eq_mul] using periodic_add_mul_int hΨ_per z c
  have hpoly_ne0 : ∀ i : Fin N, poly i ≠ 0 := fun i ↦
    (areaForm_vertex_next_pos hsp (hhull.symm ▸ h0P) i).1
  have hy_ne0 : ∀ j : Fin N, y j ≠ 0 := fun j ↦ (areaForm_vertex_next_pos hspy h0y j).1
  -- Step 1: Integer-indexed characterization of open arcs and endpoint coincidences
  let H : Fin N → Set ℂ := fun j ↦ y.closedEdgeHalfPlane Complex.orientation j
  let openArc : Fin N → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i : Fin N ↦ poly i ∉ H j
  let ε : Fin N → ℕ := fun j ↦ if y j ∈ P.extremePoints ℝ then 1 else 0
  let r : Fin N → ℕ := fun j ↦ (openArc j).card + ε (j + 1)
  let l : Fin N → ℕ := fun j ↦ (openArc j).card + ε j
  let k : Fin N → ℕ := fun j ↦ (openArc j).card + ε j + ε (j + 1)
  have hmem_openArc_int : ∀ m n : ℤ, finOfInt N n ∈ openArc (finOfInt N m) ↔
      ∃ q : ℤ, Ψ m + 2 * Real.pi * (q : ℝ) < Φ₀ n ∧
        Φ₀ n < Ψ (m + 1) + 2 * Real.pi * (q : ℝ) := fun m n ↦ by
    simp only [openArc, Finset.mem_filter, Finset.mem_univ, true_and, H,
      Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_apply, vsub_eq_sub,
      not_le]
    have hv : poly (finOfInt N n) ∈ P.extremePoints ℝ :=
      hhull ▸ hsp.extremePoints_hull ▸ poly.apply_mem_vertexSet (finOfInt N n)
    rw [not_mem_halfPlane_iff_openSector hmin.1.1.convex hmin.1.1.isCompact.isClosed h0P
      (hy_front _) (hy_front _) (areaForm_vertex_next_pos hspy h0y _).2 hv]
    have hm1 : finOfInt N (m + 1) = finOfInt N m + 1 := by simp
    conv_lhs => rw [hΨ_pol m, ← hm1, hΨ_pol (m + 1), hΦ₀_pol n]
    have hgap := hΨ_gap (m + 1); rw [add_sub_cancel_right] at hgap
    exact polar_openSector_iff (norm_pos_iff.mpr (hy_ne0 _)) (norm_pos_iff.mpr (hy_ne0 _))
      (norm_pos_iff.mpr (hpoly_ne0 _)) hgap.1 hgap.2
  have heq_y_int : ∀ m n : ℤ, poly (finOfInt N n) = y (finOfInt N m) ↔
      ∃ q : ℤ, Φ₀ n = Ψ m + 2 * Real.pi * (q : ℝ) := fun m n ↦ by
    constructor
    · intro h
      have hexp : Complex.exp (((Φ₀ n - Ψ m : ℝ) : ℂ) * Complex.I) = 1 := by
        have h1 : Complex.exp ((Φ₀ n : ℂ) * Complex.I) = Complex.exp ((Ψ m : ℂ) * Complex.I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy_ne0 _)))
            (by rw [← hΨ_pol m, ← h]; exact (hΦ₀_pol n).symm)
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hexp
      have hqR : Φ₀ n - Ψ m = (q : ℝ) * (2 * Real.pi) := by
        have := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hq
        simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at this
        simpa [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
      exact ⟨q, by linarith⟩
    · rintro ⟨q, hq⟩
      have hny : (‖y (finOfInt N m)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy_ne0 _))
      have hray : poly (finOfInt N n) = (‖poly (finOfInt N n)‖ / ‖y (finOfInt N m)‖) •
          y (finOfInt N m) := by
        have hpol_m := hΨ_pol m
        calc poly (finOfInt N n)
            = (‖poly (finOfInt N n)‖ : ℂ) * Complex.exp ((Φ₀ n : ℂ) * Complex.I) := hΦ₀_pol n
          _ = (‖poly (finOfInt N n)‖ : ℂ) * Complex.exp ((Ψ m : ℂ) * Complex.I) := by
              rw [hq, Complex.ofReal_add, add_mul, Complex.exp_add,
                show ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I =
                  (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
                Complex.exp_int_mul_two_pi_mul_I, mul_one]
          _ = ((‖poly (finOfInt N n)‖ / ‖y (finOfInt N m)‖ : ℝ) : ℂ) *
                ((‖y (finOfInt N m)‖ : ℂ) * Complex.exp ((Ψ m : ℂ) * Complex.I)) := by
              rw [Complex.ofReal_div]; field_simp [hny]
          _ = (‖poly (finOfInt N n)‖ / ‖y (finOfInt N m)‖) • y (finOfInt N m) := by
              rw [← hpol_m, Complex.real_smul]
      exact (eq_of_same_ray_frontier hmin.1.1.convex hmin.1.1.isCompact.isClosed h0P (hy_front _)
        (by rw [← hhull, hsp.frontier_hull_eq_boundary]; exact poly.apply_mem_boundary ℝ _)
        (div_pos (norm_pos_iff.mpr (hpoly_ne0 _)) (norm_pos_iff.mpr (hy_ne0 _))) hray).symm
  have hmem_R_iff : ∀ m n : ℤ,
      (finOfInt N n ∈ openArc (finOfInt N m) ∨ poly (finOfInt N n) = y (finOfInt N m + 1)) ↔
      ∃ q : ℤ, Ψ m + 2 * Real.pi * (q : ℝ) < Φ₀ n ∧
        Φ₀ n ≤ Ψ (m + 1) + 2 * Real.pi * (q : ℝ) := fun m n ↦ by
    rw [hmem_openArc_int, show finOfInt N m + 1 = finOfInt N (m + 1) by simp, heq_y_int]
    refine ⟨fun h ↦ h.elim (fun ⟨q, h1, h2⟩ ↦ ⟨q, h1, h2.le⟩) (fun ⟨q, hq⟩ ↦ ⟨q, ?_, hq.le⟩),
      fun ⟨q, h1, h2⟩ ↦ (lt_or_eq_of_le h2).elim (fun h ↦ Or.inl ⟨q, h1, h⟩) (Or.inr ⟨q, ·⟩)⟩
    have hgap := (hΨ_gap (m + 1)).1; rw [add_sub_cancel_right] at hgap; linarith
  have hmem_L_iff : ∀ m n : ℤ,
      (finOfInt N n ∈ openArc (finOfInt N m) ∨ poly (finOfInt N n) = y (finOfInt N m)) ↔
      ∃ q : ℤ, Ψ m + 2 * Real.pi * (q : ℝ) ≤ Φ₀ n ∧
        Φ₀ n < Ψ (m + 1) + 2 * Real.pi * (q : ℝ) := fun m n ↦ by
    rw [hmem_openArc_int, heq_y_int]
    refine ⟨fun h ↦ h.elim (fun ⟨q, h1, h2⟩ ↦ ⟨q, h1.le, h2⟩) (fun ⟨q, hq⟩ ↦ ⟨q, hq.symm.le, ?_⟩),
      fun ⟨q, h1, h2⟩ ↦ (lt_or_eq_of_le h1).elim (fun h ↦ Or.inl ⟨q, h, h2⟩)
        (Or.inr ⟨q, ·.symm⟩)⟩
    have hgap := (hΨ_gap (m + 1)).1; rw [add_sub_cancel_right] at hgap; linarith
  have hpart : ∀ i : Fin N, ∃! j : Fin N, i ∈ openArc j ∨ poly i = y (j + 1) := fun i ↦ by
    let θ := Φ₀ (i.val : ℤ); let q : ℤ := ⌊(θ - Ψ 0) / (2 * Real.pi)⌋; have hpi := Real.pi_pos
    have hq_le : Ψ 0 + (q : ℝ) * (2 * Real.pi) ≤ θ := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
        (Int.floor_le ((θ - Ψ 0) / (2 * Real.pi)))]
    have hq_lt : θ < Ψ 0 + ((q : ℝ) + 1) * (2 * Real.pi) := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
        (Int.lt_floor_add_one ((θ - Ψ 0) / (2 * Real.pi)))]
    let q' : ℤ := if θ = Ψ 0 + (q : ℝ) * (2 * Real.pi) then q - 1 else q
    have hθ_lo : Ψ 0 + (q' : ℝ) * (2 * Real.pi) < θ := by
      dsimp [q']; split_ifs with h; · push_cast; linarith
      · exact lt_of_le_of_ne hq_le (Ne.symm h)
    have hθ_hi : θ ≤ Ψ (N : ℤ) + (q' : ℝ) * (2 * Real.pi) := by
      rw [show Ψ (N : ℤ) = Ψ 0 + 2 * Real.pi by simpa using hΨ_per 0]
      dsimp [q']; split_ifs with h <;> [push_cast; skip] <;> linarith
    have hex_m : ∃ m : ℕ, m < N ∧ Ψ ((m : ℤ) + 1) + (q' : ℝ) * (2 * Real.pi) ≥ θ :=
      ⟨N - 1, by omega, by rwa [show ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) by omega]⟩
    let m := Nat.find hex_m; have hm_spec := Nat.find_spec hex_m
    have hm_lo : Ψ (m : ℤ) + (q' : ℝ) * (2 * Real.pi) < θ := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos; · simpa [hm0] using hθ_lo
      · have hprev := Nat.find_min hex_m (Nat.sub_lt hm_pos Nat.zero_lt_one)
        push Not at hprev; have := hprev (by omega)
        rwa [show ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) by omega] at this
    let j₀ : Fin N := ⟨m, hm_spec.1⟩
    have hj₀_mem : i ∈ openArc j₀ ∨ poly i = y (j₀ + 1) := by
      simpa using (hmem_R_iff (j₀.val : ℤ) (i.val : ℤ)).mpr ⟨q', by linarith, by linarith⟩
    refine ⟨j₀, hj₀_mem, fun j hj ↦ ?_⟩
    have huniq_a : ∀ j' : Fin N, (i ∈ openArc j' ∨ poly i = y (j' + 1)) →
        ∃ a : ℤ, finOfInt N a = j' ∧ Ψ a < θ ∧ θ ≤ Ψ (a + 1) := fun j' hj' ↦ by
      obtain ⟨c, hc1, hc2⟩ := (hmem_R_iff (j'.val : ℤ) (i.val : ℤ)).mp (by simpa using hj')
      refine ⟨(j'.val : ℤ) + c * (N : ℤ), by simp [show finOfInt N (c * (N : ℤ)) = 0 by
          ext; simp [finOfInt_val]], by rw [hΨ_shift]; linarith,
        by rw [show (j'.val : ℤ) + c * (N : ℤ) + 1 = ((j'.val : ℤ) + 1) + c * (N : ℤ) by ring,
          hΨ_shift]; linarith⟩
    obtain ⟨a₁, ha₁, h1lo, h1hi⟩ := huniq_a j hj
    obtain ⟨a₂, ha₂, h2lo, h2hi⟩ := huniq_a j₀ hj₀_mem
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · linarith [hΨ_mono.monotone (by omega : a₁ + 1 ≤ a₂)]
      · rfl
      · linarith [hΨ_mono.monotone (by omega : a₂ + 1 ≤ a₁)]
    rw [← ha₁, ← ha₂, ha_eq]
  have hopen_disj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Disjoint (openArc j₁) (openArc j₂) :=
    fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((hpart i).unique (Or.inl hi₁) (Or.inl hi₂))
  have hcard_arc_union : ∀ (j m : Fin N), (∀ i, poly i = y m → i ∉ openArc j) →
      (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y m).card =
        (openArc j).card + ε m := fun j m hnot ↦ by
    dsimp [ε]; by_cases hm : y m ∈ P.extremePoints ℝ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      obtain ⟨i₁, hi₁⟩ := Polygon.mem_vertexSet_iff.mp (hsp.extremePoints_hull ▸ hhull ▸ hm)
      have heq : (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y m) =
          insert i₁ (openArc j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inr fun heq ↦ Or.inl (hsp.injective (heq.trans hi₁.symm)),
          fun h ↦ h.elim (fun heq ↦ Or.inr (heq ▸ hi₁)) Or.inl⟩
      rw [heq, Finset.card_insert_of_notMem (hnot i₁ hi₁)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, add_zero]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, or_iff_left_iff_imp]
      intro heq; exact (hm (heq ▸ hhull ▸ hsp.extremePoints_hull ▸ poly.apply_mem_vertexSet i)).elim
  have hR_card : ∀ j : Fin N,
      (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y (j + 1)).card = r j :=
    fun j ↦ hcard_arc_union j (j + 1) fun i hi ↦ by
      simp only [openArc, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hi, H]
      rw [← finRotate_apply]; exact y.apply_finRotate_mem_closedEdgeHalfPlane _ j
  have hL_card : ∀ j : Fin N,
      (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y j).card = l j :=
    fun j ↦ hcard_arc_union j j fun i hi ↦ by
      simp only [openArc, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hi, H]
      exact y.apply_mem_closedEdgeHalfPlane_self Complex.orientation j
  have hsum_r : ∑ j : Fin N, r j = N := by
    let R : Fin N → Finset (Fin N) := fun j ↦
      Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y (j + 1)
    have hR_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) R := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((hpart i).unique (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2)
    have hR_biUnion : Finset.univ.biUnion R = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, R,
        Finset.mem_filter]; exact (hpart i).exists
    calc ∑ j : Fin N, r j = ∑ j : Fin N, (R j).card :=
          Finset.sum_congr rfl fun j _ ↦ (hR_card j).symm
      _ = (Finset.univ.biUnion R).card := (Finset.card_biUnion hR_disj).symm
      _ = N := by rw [hR_biUnion, Finset.card_fin]
  -- Step 2: Cut bound `k j ≤ 2` and uniqueness of proper cut with `k j = 2`
  have hk_bound : ∀ j : Fin N, k j ≤ 2 ∧ (P ∩ H j = P → (openArc j).card = 0) ∧
      (P ∩ H j ≠ P → k j = 2 → ∀ v ∈ P.extremePoints ℝ, ‖v‖ = 1 → v ∉ H j) := by
    intro j
    by_cases hQP : P ∩ H j = P
    · have hemp : openArc j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have hpiH : poly i ∈ P ∩ H j := hQP.symm ▸ (hhull ▸ poly.apply_mem_hull ℝ i)
        exact (Finset.mem_filter.mp hi).2 hpiH.2
      exact ⟨by dsimp [k, ε]; rw [hemp, Finset.card_empty]; split_ifs <;> omega,
        fun _ ↦ by rw [hemp, Finset.card_empty], fun h ↦ (h hQP).elim⟩
    · obtain ⟨hQ_poly, hQ_ext_sub⟩ := cut_polytope_extremePoints_subset hsp hspy
        (hhull.symm ▸ h0P) h0y (hhull.symm ▸ hy_front) j (hhull.symm ▸ hQP)
      rw [hhull] at hQ_poly hQ_ext_sub; set Q := P ∩ H j
      have hTP_Q : (ζ • P) ⊆ Q := Set.subset_inter hmin.1.2.2.1
        (hy_hull ▸ (y.hull_subset_iInter_closedEdgeHalfPlane hspy.isWeaklyPosConvex).trans
          (Set.iInter_subset _ j))
      have hQ_ge : N ≤ (Q.extremePoints ℝ).ncard := hext.2.2.2.2.1 Q hQ_poly
        ⟨0, interior_mono (hy_hull ▸ hTP_Q) h0y⟩
        ((Set.smul_set_mono Set.inter_subset_left).trans hTP_Q)
      let S_keep : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
        poly i ∈ H j ∧ poly i ≠ y j ∧ poly i ≠ y (j + 1)
      have hV_sub : {v ∈ P.extremePoints ℝ | v ∈ H j} ∪ {y j, y (j + 1)} ⊆
          (S_keep.image poly : Set ℂ) ∪ {y j, y (j + 1)} := by
        rintro v (⟨hv_ext, hvH⟩ | hv_y)
        · by_cases h1 : v = y j; · exact Or.inr (Or.inl h1)
          · by_cases h2 : v = y (j + 1); · exact Or.inr (Or.inr h2)
            · left; obtain ⟨i, hi⟩ := Polygon.mem_vertexSet_iff.mp
                (hsp.extremePoints_hull ▸ hhull ▸ hv_ext)
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, hi.symm ▸ hvH, hi.symm ▸ h1, hi.symm ▸ h2⟩, hi⟩)
        · exact Or.inr hv_y
      have hS_keep_card : S_keep.card + k j = N := by
        let Ej := Finset.univ.filter fun i : Fin N ↦ poly i = y j
        let Fj := Finset.univ.filter fun i : Fin N ↦ poly i = y (j + 1)
        have hdisj_oE : Disjoint (openArc j) Ej := Finset.disjoint_filter.mpr fun i _ ho he ↦
          ho (he.symm ▸ y.apply_mem_closedEdgeHalfPlane_self _ j)
        have hdisj_oF : Disjoint (openArc j) Fj := Finset.disjoint_filter.mpr fun i _ ho hf ↦
          ho (hf.symm ▸ finRotate_apply j ▸ y.apply_finRotate_mem_closedEdgeHalfPlane _ j)
        have hdisj_EF : Disjoint Ej Fj := Finset.disjoint_filter.mpr fun i _ he hf ↦
          fin_add_one_ne (by omega) j (hspy.injective (hf.symm.trans he))
        have hskeep_eq : S_keep = Finset.univ \ ((openArc j ∪ Ej) ∪ Fj) := by
          ext i; simp only [S_keep, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, openArc, Ej, Fj]
          by_cases hH : poly i ∈ H j <;> simp [hH]
        have hEj_card : Ej.card = ε j := by
          have h1 := hL_card j
          rw [show (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y j) =
            openArc j ∪ Ej by ext i; simp [Ej], Finset.card_union_of_disjoint hdisj_oE] at h1
          dsimp [l] at h1; omega
        have hFj_card : Fj.card = ε (j + 1) := by
          have h1 := hR_card j
          rw [show (Finset.univ.filter fun i : Fin N ↦ i ∈ openArc j ∨ poly i = y (j + 1)) =
            openArc j ∪ Fj by ext i; simp [Fj], Finset.card_union_of_disjoint hdisj_oF] at h1
          dsimp [r] at h1; omega
        rw [hskeep_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdisj_oF, hdisj_EF⟩), Finset.card_union_of_disjoint hdisj_oE, hEj_card, hFj_card]
        have hsum_le : (openArc j).card + ε j + ε (j + 1) ≤ N := by
          have hle := Finset.card_le_univ ((openArc j ∪ Ej) ∪ Fj)
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_oF, hdisj_EF⟩),
            Finset.card_union_of_disjoint hdisj_oE, hEj_card, hFj_card, Fintype.card_fin] at hle
          exact hle
        dsimp [k]; omega
      have hQ_le : (Q.extremePoints ℝ).ncard ≤ S_keep.card + 2 :=
        ((Set.ncard_le_ncard (hQ_ext_sub.trans hV_sub)
          ((S_keep.image poly).finite_toSet.union (Set.toFinite _))).trans
          (Set.ncard_union_le _ _)).trans (by
            rw [Set.ncard_coe_finset]
            have h1 := Finset.card_image_le (s := S_keep) (f := poly)
            have h2 : ({y j, y (j + 1)} : Set ℂ).ncard ≤ 2 :=
              (Set.ncard_insert_le _ _).trans (by simp)
            omega)
      refine ⟨by omega, fun h ↦ (hQP h).elim, fun _ hk2 v hv_ext hv_norm hvH ↦ ?_⟩
      have hQ_vert : Q.extremePoints ℝ ⊆ P.extremePoints ℝ ∪ (ζ • P.extremePoints ℝ) :=
        hQ_ext_sub.trans (Set.union_subset (fun _ hv ↦ Or.inl hv.1) (by
          rintro x (rfl | rfl)
          exacts [Or.inr ⟨poly j, hhull ▸ hsp.extremePoints_hull ▸ poly.apply_mem_vertexSet j, rfl⟩,
            Or.inr ⟨poly (j + 1), hhull ▸ hsp.extremePoints_hull ▸
              poly.apply_mem_vertexSet (j + 1), rfl⟩]))
      exact hQP (eq_of_subcut_isMinBranchAreaPolygon hζ0 hmin hQ_poly hTP_Q Set.inter_subset_left
        (by omega) hQ_vert ⟨v, hv_ext, hv_norm, extremePoints_subset hv_ext, hvH⟩)
  have huniq_k2 : ∀ j₁ j₂ : Fin N, P ∩ H j₁ ≠ P → k j₁ = 2 → P ∩ H j₂ ≠ P → k j₂ = 2 → j₁ = j₂ := by
    intro j₁ j₂ hq1 hk1 hq2 hk2
    obtain ⟨vstar, hvstar_ext, hvstar_norm⟩ := hmin.1.2.2.2.2.2
    obtain ⟨i_star, hi_star⟩ := Polygon.mem_vertexSet_iff.mp
      (hsp.extremePoints_hull ▸ hhull ▸ hvstar_ext)
    by_contra hne
    exact Finset.disjoint_left.mp (hopen_disj j₁ j₂ hne)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hi_star ▸ (hk_bound j₁).2.2 hq1 hk1 vstar hvstar_ext hvstar_norm⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hi_star ▸ (hk_bound j₂).2.2 hq2 hk2 vstar hvstar_ext hvstar_norm⟩)
  -- Step 3: Dichotomy (`∀ j, r j = 1` or `∀ j, l j = 1`)
  have hdichot : (∀ j : Fin N, r j = 1) ∨ (∀ j : Fin N, l j = 1) := by
    by_cases hall : ∀ j : Fin N, r j = 1
    · exact Or.inl hall
    · right
      have hr_le2 : ∀ j : Fin N, r j ≤ 2 := fun j ↦ by
        have := (hk_bound j).1; dsimp [k, r] at this ⊢; omega
      obtain ⟨s, hs⟩ : ∃ s : Fin N, r s = 2 := by
        by_contra hno; push Not at hno
        have hle1 : ∀ j : Fin N, r j ≤ 1 := fun j ↦ by have := hr_le2 j; have := hno j; omega
        refine hall fun j ↦ ?_; by_contra hj1
        have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ ↦ hle1 i)
          ⟨j, Finset.mem_univ j, by have := hle1 j; omega⟩
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hsum_r] at hlt; omega
      have hs_cut : P ∩ H s ≠ P := fun heq ↦ by
        have h0 := (hk_bound s).2.1 heq; dsimp [r, ε] at hs; split_ifs at hs <;> omega
      have hks : k s = 2 := by have := (hk_bound s).1; dsimp [k, r] at this hs ⊢; omega
      have hεs : ε s = 0 := by dsimp [k, r] at hks hs; omega
      have hne_s_le1 : ∀ j : Fin N, j ≠ s → r j ≤ 1 := fun j hjs ↦ by
        by_contra hgt; have hrj2 : r j = 2 := by have := hr_le2 j; omega
        have hj_cut : P ∩ H j ≠ P := fun heq ↦ by
          have h0 := (hk_bound j).2.1 heq; dsimp [r, ε] at hrj2; split_ifs at hrj2 <;> omega
        have hkj : k j = 2 := by have := (hk_bound j).1; dsimp [k, r] at this hrj2 ⊢; omega
        exact hjs (huniq_k2 j s hj_cut hkj hs_cut hks)
      obtain ⟨t, hts, hrt, hr_other⟩ :
          ∃ t : Fin N, t ≠ s ∧ r t = 0 ∧ ∀ j : Fin N, j ≠ s → j ≠ t → r j = 1 := by
        have hsum_er : ∑ j ∈ Finset.univ.erase s, r j = N - 2 := by
          have := Finset.add_sum_erase Finset.univ r (Finset.mem_univ s); rw [hsum_r, hs] at this
          omega
        have hsum1 : ∑ m ∈ Finset.univ.erase s, (1 - r m) = 1 := by
          have hadd : ∑ m ∈ Finset.univ.erase s, (r m + (1 - r m)) = ∑ _ ∈ Finset.univ.erase s, 1 :=
            Finset.sum_congr rfl fun m hm ↦ by have := hne_s_le1 m (Finset.mem_erase.mp hm).1; omega
          rw [Finset.sum_add_distrib, hsum_er, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin, smul_eq_mul,
            mul_one] at hadd
          omega
        obtain ⟨t, ht_mem, ht0⟩ : ∃ t ∈ Finset.univ.erase s, r t = 0 := by
          by_contra hno; push Not at hno
          have hz : ∑ m ∈ Finset.univ.erase s, (1 - r m) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by have := hno m hm; omega
          omega
        refine ⟨t, (Finset.mem_erase.mp ht_mem).1, ht0, fun j hjs hjt ↦ ?_⟩
        have hsum_t := Finset.add_sum_erase (Finset.univ.erase s) (fun m ↦ 1 - r m) ht_mem
        rw [ht0, hsum1] at hsum_t
        have hj0 := Finset.sum_eq_zero_iff.mp (by omega : ∑ m ∈ (Finset.univ.erase s).erase t,
          (1 - r m) = 0) j (Finset.mem_erase.mpr
            ⟨hjt, Finset.mem_erase.mpr ⟨hjs, Finset.mem_univ _⟩⟩)
        have := hne_s_le1 j hjs; omega
      have hεs1 : ε (s + 1) = 1 := by
        by_contra hne1
        have hεs1_0 : ε (s + 1) = 0 := by dsimp [ε] at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
        have hcard2 : (openArc s).card = 2 := by dsimp [r] at hs; omega
        obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (openArc s).card)
        have hshift_open : ∀ i ∈ openArc s,
            ∃ m : ℤ, finOfInt N m = i ∧ Ψ (s.val : ℤ) < Φ₀ m ∧ Φ₀ m < Ψ ((s.val : ℤ) + 1) := by
          intro i hi
          obtain ⟨q, hlo, hhi⟩ := (hmem_openArc_int (s.val : ℤ) (i.val : ℤ)).mp (by simpa using hi)
          have hsh := hΦ₀_shift (i.val : ℤ) (-q); push_cast at hsh
          refine ⟨(i.val : ℤ) - q * (N : ℤ), by simp [show finOfInt N (q * (N : ℤ)) = 0 by
            ext; simp [finOfInt_val]],
            by rw [show (i.val : ℤ) - q * (N : ℤ) = (i.val : ℤ) + (-q) * (N : ℤ) by ring, hsh]
               linarith,
            by rw [show (i.val : ℤ) - q * (N : ℤ) = (i.val : ℤ) + (-q) * (N : ℤ) by ring, hsh]
               linarith⟩
        obtain ⟨m₁, hm1_eq, hm1_lo, hm1_hi⟩ := hshift_open i₁ hi₁
        obtain ⟨m₂, hm2_eq, hm2_lo, hm2_hi⟩ := hshift_open i₂ hi₂
        have hm_ne : m₁ ≠ m₂ := fun h ↦ h12 (by rw [← hm1_eq, ← hm2_eq, h])
        let m₀ : ℤ := min m₁ m₂
        have hm₀_lo : Ψ (s.val : ℤ) < Φ₀ m₀ := by
          dsimp [m₀]; rcases le_total m₁ m₂ with h | h <;> simp [h, hm1_lo, hm2_lo]
        have hm₀1_hi : Φ₀ (m₀ + 1) < Ψ ((s.val : ℤ) + 1) := by
          refine lt_of_le_of_lt (hΦ₀_mono.monotone (by dsimp [m₀]; omega : m₀ + 1 ≤ max m₁ m₂)) ?_
          rcases le_total m₁ m₂ with h | h <;> simp [h, hm1_hi, hm2_hi]
        let e : Fin N := finOfInt N m₀
        have he1 : e ∈ openArc s := by
          simpa [e] using (hmem_openArc_int (s.val : ℤ) m₀).mpr
            ⟨0, by simp [hm₀_lo], by simp; linarith [hΦ₀_mono (by omega : m₀ < m₀ + 1)]⟩
        have he2 : e + 1 ∈ openArc s := by
          simpa [e] using (hmem_openArc_int (s.val : ℤ) (m₀ + 1)).mpr
            ⟨0, by simp; linarith [hΦ₀_mono (by omega : m₀ < m₀ + 1)], by simp [hm₀1_hi]⟩
        obtain ⟨z, hz_edge, hz_y⟩ := hsat.2.2 Complex.orientation poly hsp hhull e
        rw [← hy_hull, Polygon.hull_def, Polygon.vertexSet_def,
          convexHull_range_eq_exists_affineCombination] at hz_y
        obtain ⟨S_y, c_y, hc_nn, hc_sum, hc_eq⟩ := hz_y
        let ψ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk'
          (fun x ↦ Complex.orientation.areaForm (poly.edgeVec e) (x -ᵥ poly e))
          (Complex.orientation.areaForm (poly.edgeVec e)) (poly e) fun _ ↦ by simp
        have hψ_z : ψ z = 0 := by
          rw [Polygon.edgeSet, affineSegment_eq_segment] at hz_edge
          obtain ⟨a, b, _, _, hab, hcomb⟩ := hz_edge
          change Complex.orientation.areaForm (poly (finRotate N e) - poly e) (z - poly e) = 0
          rw [← hcomb, show a • poly e + b • poly (finRotate N e) - poly e =
            b • (poly (finRotate N e) - poly e) by rw [show a = 1 - b by linarith]; module,
            map_smul, Complex.orientation.areaForm_apply_self, smul_zero]
        have hψ_sum : ∑ m ∈ S_y, c_y m * ψ (y m) = 0 := by
          rw [← hψ_z, ← hc_eq, Finset.map_affineCombination _ _ _ hc_sum,
            Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]; simp [smul_eq_mul]
        have hψ_nn : ∀ m ∈ S_y, 0 ≤ c_y m * ψ (y m) := fun m hm ↦ mul_nonneg (hc_nn m hm)
          (Polygon.mem_closedEdgeHalfPlane_iff.mp (Set.mem_iInter.mp
            (hsp.hull_eq_iInter_closedEdgeHalfPlane ▸ hhull ▸
              (hmin.1.1.isCompact.isClosed.closure_eq ▸ (hy_front m).1)) e))
        obtain ⟨m_y, hm_yS, hm_pos⟩ : ∃ m ∈ S_y, 0 < c_y m := by
          by_contra hno; push Not at hno
          linarith [Finset.sum_eq_zero fun m hm ↦ le_antisymm (hno m hm) (hc_nn m hm)]
        have hym_edge : y m_y ∈ poly.edgeSet ℝ e :=
          mem_edgeSet_of_hull_areaForm_zero hsp
            (hhull ▸ (hmin.1.1.isCompact.isClosed.closure_eq ▸ (hy_front m_y).1))
            ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hψ_nn).mp hψ_sum m_y
              hm_yS)).resolve_left hm_pos.ne')
        rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply] at hym_edge
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hym_edge
        have hsec_e : ∀ i ∈ openArc s, 0 < Complex.orientation.areaForm (y s) (poly i) ∧
            0 < Complex.orientation.areaForm (poly i) (y (s + 1)) := fun i hi ↦ by
          have hnot := (Finset.mem_filter.mp hi).2
          rw [show H s = y.closedEdgeHalfPlane Complex.orientation s from rfl,
            Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_apply,
            vsub_eq_sub, vsub_eq_sub, not_le] at hnot
          exact (not_mem_halfPlane_iff_openSector hmin.1.1.convex hmin.1.1.isCompact.isClosed h0P
            (hy_front s) (hy_front (s + 1)) (areaForm_vertex_next_pos hspy h0y s).2
            (hhull ▸ hsp.extremePoints_hull ▸ poly.apply_mem_vertexSet i)).mp hnot
        have ha1 := hsec_e e he1; have ha2 := hsec_e (e + 1) he2
        have hcomb_pos : ∀ {x y' : ℝ}, 0 < x → 0 < y' → 0 < a * x + b * y' := fun hx hy' ↦ by
          rcases eq_or_lt_of_le ha with rfl | h
          · simpa using mul_pos (by linarith) hy'
          · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy'.le)
        have hsec1 : 0 < Complex.orientation.areaForm (y s) (y m_y) := by
          rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          exact hcomb_pos ha1.1 ha2.1
        have hsec2 : 0 < Complex.orientation.areaForm (y m_y) (y (s + 1)) := by
          rw [← hcomb, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
            smul_eq_mul, smul_eq_mul]; exact hcomb_pos ha1.2 ha2.2
        have hgap := hΨ_gap ((s.val : ℤ) + 1); rw [add_sub_cancel_right] at hgap
        have hs' := hΨ_pol (s.val : ℤ); rw [finOfInt_fin_val] at hs'
        have hm' := hΨ_pol (m_y.val : ℤ); rw [finOfInt_fin_val] at hm'
        have hs1' := hΨ_pol ((s.val : ℤ) + 1)
        rw [show finOfInt N ((s.val : ℤ) + 1) = s + 1 by simp] at hs1'
        obtain ⟨q, hq1, hq2⟩ := (polar_openSector_iff (norm_pos_iff.mpr (hy_ne0 s))
          (norm_pos_iff.mpr (hy_ne0 (s + 1))) (norm_pos_iff.mpr (hy_ne0 m_y)) hgap.1 hgap.2).mp
          ⟨by rw [← hs', ← hm']; exact hsec1, by rw [← hm', ← hs1']; exact hsec2⟩
        have hlt1 : (s.val : ℤ) + q * (N : ℤ) < (m_y.val : ℤ) :=
          hΨ_mono.lt_iff_lt.mp (by rw [hΨ_shift]; linarith)
        have hlt2 : (m_y.val : ℤ) < ((s.val : ℤ) + 1) + q * (N : ℤ) :=
          hΨ_mono.lt_iff_lt.mp (by rw [hΨ_shift]; linarith)
        omega
      have hdrop_t : ∀ j : Fin N, ε j = 1 → ε (j + 1) = 0 → j = t := fun j h1 h0 ↦ by
        by_contra hjt
        have hjs : j ≠ s := fun h ↦ by rw [h, hεs] at h1; omega
        have hrj : r j = 1 := hr_other j hjs hjt
        have hkj : k j = 2 := by dsimp [k, r] at *; omega
        exact hjs (huniq_k2 j s (fun heq ↦ by have := (hk_bound j).2.1 heq; dsimp [r] at hrj; omega)
          hkj hs_cut hks)
      have hsum_diff : ∑ j : Fin N, ((ε (j + 1) : ℤ) - (ε j : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib, Fintype.sum_equiv (Equiv.addRight (1 : Fin N))
          (fun j ↦ (ε (j + 1) : ℤ)) (fun j ↦ (ε j : ℤ)) (fun _ ↦ rfl), sub_self]
      have hε01 : ∀ j : Fin N, ε j = 0 ∨ ε j = 1 := fun j ↦ by dsimp [ε]; split_ifs <;> simp
      have hdiff_ge0 : ∀ j : Fin N, j ≠ t → (0 : ℤ) ≤ (ε (j + 1) : ℤ) - (ε j : ℤ) := fun j hjt ↦ by
        rcases hε01 j with h | h <;> rcases hε01 (j + 1) with h' | h'
        · simp [h, h']
        · simp [h, h']
        · exact (hjt (hdrop_t j h h')).elim
        · simp [h, h']
      have hdiff_t_ge : (-1 : ℤ) ≤ (ε (t + 1) : ℤ) - (ε t : ℤ) := by
        rcases hε01 t with h | h <;> rcases hε01 (t + 1) with h' | h' <;> omega
      have hrest_nn : (0 : ℤ) ≤ ∑ j ∈ (Finset.univ.erase t).erase s,
          ((ε (j + 1) : ℤ) - (ε j : ℤ)) :=
        Finset.sum_nonneg fun j hj ↦ hdiff_ge0 j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hsum_split : ((ε (t + 1) : ℤ) - (ε t : ℤ)) + ((ε (s + 1) : ℤ) - (ε s : ℤ)) +
          ∑ j ∈ (Finset.univ.erase t).erase s, ((ε (j + 1) : ℤ) - (ε j : ℤ)) = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ (ε (j + 1) : ℤ) - (ε j : ℤ))
          (Finset.mem_univ t)
        have h2 := Finset.add_sum_erase (Finset.univ.erase t)
          (fun j ↦ (ε (j + 1) : ℤ) - (ε j : ℤ)) (Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_univ s⟩)
        linarith [hsum_diff]
      have hdiff_t : (ε (t + 1) : ℤ) - (ε t : ℤ) = -1 := by omega
      have hsum_er : ∑ j ∈ (Finset.univ.erase t).erase s, ((ε (j + 1) : ℤ) - (ε j : ℤ)) = 0 := by
        omega
      intro j
      have hl_eq : (l j : ℤ) = (r j : ℤ) + (ε j : ℤ) - (ε (j + 1) : ℤ) := by dsimp [l, r]; omega
      by_cases hjs : j = s; · subst hjs; omega
      · by_cases hjt : j = t; · subst hjt; omega
        · have hdj := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
            hdiff_ge0 m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1).mp hsum_er j
            (Finset.mem_erase.mpr ⟨hjs, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ j⟩⟩)
          have := hr_other j hjs hjt; omega
  -- Step 4: Recover contact weights from angular bracketing
  have hseg_of_angle : ∀ (m n : ℤ), Φ₀ (n - 1) ≤ Ψ m → Ψ m ≤ Φ₀ n →
      ∃ β₀ : ℝ, 0 ≤ β₀ ∧ β₀ ≤ 1 ∧
        y (finOfInt N m) = β₀ • poly (finOfInt N (n - 1)) + (1 - β₀) • poly (finOfInt N n) ∧
        (β₀ = 0 ↔ Ψ m = Φ₀ n) ∧ (β₀ = 1 ↔ Ψ m = Φ₀ (n - 1)) := by
    intro m n hlo hhi
    have hray_eq : ∀ {k : ℤ}, Ψ m = Φ₀ k → y (finOfInt N m) = poly (finOfInt N k) := fun hk ↦
      ((heq_y_int m _).mpr ⟨0, by simp [hk]⟩).symm
    rcases eq_or_lt_of_le hhi with heq | hlt_hi
    · exact ⟨0, le_rfl, zero_le_one,
        by rw [zero_smul, zero_add, sub_zero, one_smul]; exact hray_eq heq,
        ⟨fun _ ↦ heq, fun _ ↦ rfl⟩, ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith [(hΦ₀_gap n).1]⟩⟩
    · rcases eq_or_lt_of_le hlo with heq | hlt_lo
      · exact ⟨1, zero_le_one, le_rfl,
          by rw [one_smul, sub_self, zero_smul, add_zero]; exact hray_eq heq.symm,
          ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩, ⟨fun _ ↦ heq.symm, fun _ ↦ rfl⟩⟩
      · obtain ⟨e, t', ht', heq_e⟩ := Polygon.mem_boundary_iff.mp
          (hsp.frontier_hull_eq_boundary ▸ hhull.symm ▸ hy_front (finOfInt N m))
        have hcomb : y (finOfInt N m) = (1 - t') • poly e + t' • poly (e + 1) := by
          rw [← heq_e, Polygon.edgePath, AffineMap.lineMap_apply_module, finRotate_apply]
        have hnot_vert : ∀ i : Fin N, y (finOfInt N m) ≠ poly i := fun i heq ↦ by
          obtain ⟨q, hq⟩ := (heq_y_int m (i.val : ℤ)).mp (by simpa using heq.symm)
          have hsh := hΦ₀_shift (i.val : ℤ) (-q); push_cast at hsh
          have h1 := hΦ₀_mono.lt_iff_lt.mp (by linarith : Φ₀ (n - 1) < Φ₀ ((i.val : ℤ) + (-q) * N))
          have h2 := hΦ₀_mono.lt_iff_lt.mp (by linarith : Φ₀ ((i.val : ℤ) + (-q) * N) < Φ₀ n)
          omega
        have ht'_pos : 0 < t' := lt_of_le_of_ne ht'.1 fun h ↦
          hnot_vert e (by rw [hcomb, ← h, sub_zero, one_smul, zero_smul, add_zero])
        have ht'_lt1 : t' < 1 := lt_of_le_of_ne ht'.2 fun h ↦
          hnot_vert (e + 1) (by rw [hcomb, h, sub_self, zero_smul, zero_add, one_smul])
        have ha_pos := (areaForm_vertex_next_pos hsp (hhull.symm ▸ h0P) e).2
        have ha1 : 0 < Complex.orientation.areaForm (poly e) (y (finOfInt N m)) := by
          rw [hcomb, map_add, map_smul, map_smul, Complex.orientation.areaForm_apply_self,
            smul_zero, zero_add, smul_eq_mul]; exact mul_pos ht'_pos ha_pos
        have ha2 : 0 < Complex.orientation.areaForm (y (finOfInt N m)) (poly (e + 1)) := by
          rw [hcomb, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
            Complex.orientation.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul]
          exact mul_pos (sub_pos.mpr ht'_lt1) ha_pos
        have hgap := hΦ₀_gap ((e.val : ℤ) + 1); rw [add_sub_cancel_right] at hgap
        have he' := hΦ₀_pol (e.val : ℤ); rw [finOfInt_fin_val] at he'
        have he1' := hΦ₀_pol ((e.val : ℤ) + 1)
        rw [show finOfInt N ((e.val : ℤ) + 1) = e + 1 by simp] at he1'
        obtain ⟨q, hq1, hq2⟩ := (polar_openSector_iff (norm_pos_iff.mpr (hpoly_ne0 e))
          (norm_pos_iff.mpr (hpoly_ne0 (e + 1))) (norm_pos_iff.mpr (hy_ne0 _)) hgap.1 hgap.2).mp
          ⟨by rw [← he', ← hΨ_pol m]; exact ha1, by rw [← hΨ_pol m, ← he1']; exact ha2⟩
        have h1 : Φ₀ ((e.val : ℤ) + q * (N : ℤ)) < Ψ m := by rw [hΦ₀_shift]; linarith
        have h2 : Ψ m < Φ₀ ((e.val : ℤ) + q * (N : ℤ) + 1) := by
          rw [show (e.val : ℤ) + q * (N : ℤ) + 1 = ((e.val : ℤ) + 1) + q * (N : ℤ) by ring,
            hΦ₀_shift]; linarith
        have ha := hΦ₀_mono.lt_iff_lt.mp (lt_trans h1 hlt_hi)
        have hb := hΦ₀_mono.lt_iff_lt.mp (lt_trans hlt_lo h2)
        have he_eq : e = finOfInt N (n - 1) := by
          simpa [show finOfInt N (q * (N : ℤ)) = 0 by ext; simp [finOfInt_val]] using
            congrArg (finOfInt N) (by omega : (e.val : ℤ) + q * (N : ℤ) = n - 1)
        have he1_eq : e + 1 = finOfInt N n := by rw [he_eq, ← finOfInt_one, ← finOfInt_add]; simp
        exact ⟨1 - t', by linarith, by linarith,
          by rw [← he_eq, ← he1_eq, sub_sub_cancel]; exact hcomb,
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  -- Step 5: Unified shift extraction for Case 1 (`∀ j, r j = 1`) and Case 2 (`∀ j, l j = 1`)
  have hshift_of_arc : ∀ (P_arc : Fin N → Fin N → Prop) (I : ℤ → ℤ → Prop),
      (∀ j, (Finset.univ.filter fun i : Fin N ↦ P_arc j i).card = 1) →
      (∀ m n : ℤ, P_arc (finOfInt N m) (finOfInt N n) ↔ ∃ q : ℤ, I m (n - q * (N : ℤ))) →
      (∀ m n : ℤ, I m n → Ψ m ≤ Φ₀ n ∧ Φ₀ n ≤ Ψ (m + 1)) →
      (∀ m n : ℤ, I m n → I (m + (N : ℤ)) (n + (N : ℤ))) →
      (∀ m n₁ n₂ : ℤ, I m n₁ → I (m + 1) n₂ → n₁ < n₂) →
      ∃ c : ℤ, ∀ m : ℤ, I m (m + c) := by
    intro P_arc I hcard hiff hbd hper hstep
    refine shift_of_unique_periodic hN_pos I (fun m ↦ ?_) hper hstep
    set j := finOfInt N m
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (hcard j)
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin N ↦ P_arc j i :=
      hi₀_eq ▸ Finset.mem_singleton_self i₀
    obtain ⟨q₀, hq₀⟩ := (hiff m (i₀.val : ℤ)).mp
      (by simpa [j] using (Finset.mem_filter.mp hi₀_mem).2)
    refine ⟨(i₀.val : ℤ) - q₀ * (N : ℤ), hq₀, fun n hn ↦ ?_⟩
    have hfin_eq : ∀ x : ℤ, I m x → finOfInt N x = i₀ := fun x hx ↦ by
      have hmem_f : finOfInt N x ∈ Finset.univ.filter fun i : Fin N ↦ P_arc j i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff m x).mpr ⟨0, by simpa using hx⟩⟩
      rwa [hi₀_eq, Finset.mem_singleton] at hmem_f
    obtain ⟨c, hc⟩ := (finOfInt_eq_iff_exists_mul n ((i₀.val : ℤ) - q₀ * (N : ℤ))).mp
      ((hfin_eq n hn).trans (hfin_eq _ hq₀).symm)
    have hgap := hΨ_gap (m + 1); rw [add_sub_cancel_right] at hgap
    have hsh := hΦ₀_shift ((i₀.val : ℤ) - q₀ * (N : ℤ)) c; rw [← hc] at hsh
    have hbdn := hbd m n hn; have hbd0 := hbd m _ hq₀; have hpi := Real.pi_pos
    have hc0 : c = 0 := by
      have h1 : c < (1 : ℤ) := by
        exact_mod_cast (by nlinarith [hbdn.2, hbd0.1, hgap.2] : (c : ℝ) < 1)
      have h2 : (-1 : ℤ) < c := by
        exact_mod_cast (by nlinarith [hbdn.1, hbd0.2, hgap.2] : (-1 : ℝ) < c)
      omega
    rw [hc, hc0, zero_mul, add_zero]
  have hΦ_sub : ∀ n q : ℤ, Φ₀ (n - q * (N : ℤ)) = Φ₀ n - 2 * Real.pi * (q : ℝ) := fun n q ↦ by
    have hsh := hΦ₀_shift n (-q); push_cast at hsh
    rw [show n - q * (N : ℤ) = n + (-q) * (N : ℤ) by ring, hsh]; ring
  rcases hdichot with hr1 | hl1
  · obtain ⟨c, hc⟩ := hshift_of_arc (fun j i ↦ i ∈ openArc j ∨ poly i = y (j + 1))
      (fun m n ↦ Ψ m < Φ₀ n ∧ Φ₀ n ≤ Ψ (m + 1)) (fun j ↦ by convert (hR_card j).trans (hr1 j))
      (fun m n ↦ (hmem_R_iff m n).trans ⟨fun ⟨q, h1, h2⟩ ↦ ⟨q, by rw [hΦ_sub]; linarith,
          by rw [hΦ_sub]; linarith⟩,
        fun ⟨q, h1, h2⟩ ↦ ⟨q, by rw [hΦ_sub] at *; exact ⟨by linarith, by linarith⟩⟩⟩)
      (fun _ _ h ↦ ⟨h.1.le, h.2⟩)
      (fun m n h ↦ ⟨by rw [hΨ_per, hΦ₀_per]; linarith [h.1],
        by rw [show m + (N : ℤ) + 1 = (m + 1) + (N : ℤ) by ring, hΨ_per, hΦ₀_per]; linarith [h.2]⟩)
      (fun _ _ _ h1 h2 ↦ hΦ₀_mono.lt_iff_lt.mp (lt_of_le_of_lt h1.2 h2.1))
    have hex_β : ∀ i : Fin N, ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧
        ζ * poly (i - finOfInt N c) = β₀ • poly (i - 1) + (1 - β₀) • poly i := fun i ↦ by
      let m : ℤ := (i.val : ℤ) - c
      have hprev := (hc (m - 1)).2
      rw [sub_add_cancel, show m - 1 + c = (i.val : ℤ) - 1 by dsimp [m]; ring] at hprev
      have hcur := (hc m).1; rw [show m + c = (i.val : ℤ) by dsimp [m]; ring] at hcur
      obtain ⟨β₀, h0, h1, hcomb, h0iff, -⟩ := hseg_of_angle m (i.val : ℤ) hprev hcur.le
      rw [show finOfInt N m = i - finOfInt N c by simp [m],
        show finOfInt N ((i.val : ℤ) - 1) = i - 1 by simp, finOfInt_fin_val] at hcomb
      exact ⟨β₀, lt_of_le_of_ne h0 fun h ↦ hcur.ne (h0iff.mp h.symm), h1, hcomb⟩
    choose β₀ hβ₀_spec using hex_β
    let poly₂ : Polygon ℂ N := (poly.map Complex.conjCLE.toAffineMap).reverse
    refine ⟨conj ζ, Complex.conjCLE '' P, poly₂, 1 - finOfInt N c, fun k ↦ 1 - β₀ (1 - k),
      Or.inr rfl, extremalPolygonSpec_conj hext, isMinBranchAreaPolygon_conj hmin,
      isStrictlyPosConvex_conj_reverse hsp,
      by rw [Polygon.hull_reverse, Polygon.hull_map, hhull]; rfl,
      fun k ↦ ⟨sub_nonneg.mpr (hβ₀_spec (1 - k)).2.1, by linarith [(hβ₀_spec (1 - k)).1]⟩,
      fun k ↦ ?_⟩
    have h1 := congrArg conj (hβ₀_spec (1 - k)).2.2
    rw [map_mul, map_add, Complex.real_smul, Complex.real_smul, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal] at h1
    have hpoly₂ : ∀ j : Fin N, poly₂ j = conj (poly (-j)) := fun j ↦ by
      simp only [poly₂, Polygon.reverse_apply, Polygon.map_apply]; rfl
    rw [hpoly₂, hpoly₂, hpoly₂,
      show -(k - (1 - finOfInt N c)) = 1 - k - finOfInt N c by abel,
      show -(k - 1) = 1 - k by abel, show -k = 1 - k - 1 by abel, h1]
    simp only [Complex.real_smul]; push_cast; ring
  · obtain ⟨c, hc⟩ := hshift_of_arc (fun j i ↦ i ∈ openArc j ∨ poly i = y j)
      (fun m n ↦ Ψ m ≤ Φ₀ n ∧ Φ₀ n < Ψ (m + 1)) (fun j ↦ by convert (hL_card j).trans (hl1 j))
      (fun m n ↦ (hmem_L_iff m n).trans ⟨fun ⟨q, h1, h2⟩ ↦ ⟨q, by rw [hΦ_sub]; linarith,
          by rw [hΦ_sub]; linarith⟩,
        fun ⟨q, h1, h2⟩ ↦ ⟨q, by rw [hΦ_sub] at *; exact ⟨by linarith, by linarith⟩⟩⟩)
      (fun _ _ h ↦ ⟨h.1, h.2.le⟩)
      (fun m n h ↦ ⟨by rw [hΨ_per, hΦ₀_per]; linarith [h.1],
        by rw [show m + (N : ℤ) + 1 = (m + 1) + (N : ℤ) by ring, hΨ_per, hΦ₀_per]; linarith [h.2]⟩)
      (fun _ _ _ h1 h2 ↦ hΦ₀_mono.lt_iff_lt.mp (lt_of_lt_of_le h1.2 h2.1))
    have hex_β : ∀ i : Fin N, ∃ β₀ : ℝ, 0 ≤ β₀ ∧ β₀ < 1 ∧
        ζ * poly (i - finOfInt N c) = β₀ • poly (i - 1) + (1 - β₀) • poly i := fun i ↦ by
      let m : ℤ := (i.val : ℤ) - c
      have hprev := (hc (m - 1)).2
      rw [sub_add_cancel, show m - 1 + c = (i.val : ℤ) - 1 by dsimp [m]; ring] at hprev
      have hcur := (hc m).1; rw [show m + c = (i.val : ℤ) by dsimp [m]; ring] at hcur
      obtain ⟨β₀, h0, h1, hcomb, -, h1iff⟩ := hseg_of_angle m (i.val : ℤ) hprev.le hcur
      rw [show finOfInt N m = i - finOfInt N c by simp [m],
        show finOfInt N ((i.val : ℤ) - 1) = i - 1 by simp, finOfInt_fin_val] at hcomb
      exact ⟨β₀, h0, lt_of_le_of_ne h1 fun h ↦ hprev.ne (h1iff.mp h).symm, hcomb⟩
    choose β₀ hβ₀_spec using hex_β
    exact ⟨ζ, P, poly, finOfInt N c, β₀, Or.inl rfl, hext, hmin, hsp, hhull,
      fun i ↦ ⟨(hβ₀_spec i).1, (hβ₀_spec i).2.1⟩, fun i ↦ (hβ₀_spec i).2.2⟩

end Papers.arxiv_2609_26058
