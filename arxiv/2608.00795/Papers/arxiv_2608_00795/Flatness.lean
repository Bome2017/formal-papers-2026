module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.ConvexBody
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Flatness Theorem and Constructive Unimodular Completion

This module establishes the lattice-geometric ingredients required by Appendix A of Woo and Shin
(*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Primitive integer vectors**: `IsPrimitive`, equivalence with `gcd = 1`, and primitive scaling
  `exists_primitive_scaling`.
* **Directional and lattice width (`main.tex:665–677`)**: `dirWidth`, `latticeWidth`, homothety
  scaling (`latticeWidth_homothety`), and attainment by a primitive integer vector on any
  full-dimensional compact convex body (`exists_primitive_attaining_latticeWidth`).
* **Max-volume simplex sandwiching**: for any full-dimensional compact convex `C ⊆ ℝ^r` (`r ≥ 1`),
  an affine normalization `T(x) = A⁻¹(x - v₀)` satisfying
  `B₂(c, 1 / (r + √r)) ⊆ T(C) ⊆ [-1, 1]^r ⊆ B₂(c, 2√r)`.
* **Banaszczyk covering-radius transference (`banaszczyk_covering_transference`)**: proved
  unconditionally from `CslibFrontier`'s Micciancio–Regev smoothing-parameter and discrete Gaussian
  off-center tail bounds (`ZLattice.smoothingParameter_le_sqrt_div_minimum_dual`,
  `ZLattice.discreteGaussian_norm_sub_gt_sqrt_lt_of_smoothingParameter_le`).
* **Unconditional polynomial Flatness Theorem (`flatness_theorem`, `main.tex:671–677`)**: with
  explicit polynomial bound `flatnessBound r = 8 * r ^ 3` (`C' = 8, m = 3`), every
  full-dimensional compact convex body `C ⊆ ℝ^r` disjoint from `ℤ^r` in its interior satisfies
  `latticeWidth C ≤ 8 * r ^ 3`.
* **Constructive unimodular completion (`unimodularCompletion`, `main.tex:131, 802, 836`)**:
  completes any primitive `a ∈ ℤ^r` to `W ∈ GL_r(ℤ)` with `aᵀ W = e_rᵀ` via `O(r)` elementary
  `2 × 2` unimodular transformations, inducing an explicit lattice bijection on the hyperplane
  slice `{z ∈ ℤ^r | aᵀ z = s}`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Primitive Integer Vectors -/

/-- An integer vector `a : Fin r → ℤ` is primitive if every common integer divisor of its
coordinates is a unit (`±1`). -/
def IsPrimitive {r : ℕ} (a : Fin r → ℤ) : Prop :=
  ∀ d : ℤ, (∀ i, d ∣ a i) → IsUnit d

/-- Every primitive integer vector is nonzero. -/
theorem IsPrimitive.ne_zero {r : ℕ} {a : Fin r → ℤ} (ha : IsPrimitive a) : a ≠ 0 := by
  intro h0
  have hunit : IsUnit (0 : ℤ) := ha 0 fun i ↦ by simp [h0]
  exact not_isUnit_zero hunit

/-- Equivalence between `IsPrimitive a` and `Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1`. -/
theorem isPrimitive_iff_gcd_eq_one {r : ℕ} (a : Fin r → ℤ) :
    IsPrimitive a ↔ Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1 := by
  constructor
  · intro ha
    set g := Finset.univ.gcd (fun i ↦ (a i).natAbs)
    have hdvd : ∀ i, (g : ℤ) ∣ a i := fun i ↦
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hunit : IsUnit (g : ℤ) := ha (g : ℤ) hdvd
    have habs : ((g : ℤ).natAbs) = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    simpa using habs
  · intro hgcd d hdvd
    have hndvd : d.natAbs ∣ Finset.univ.gcd (fun i ↦ (a i).natAbs) :=
      Finset.dvd_gcd fun i _ ↦ Int.natAbs_dvd_natAbs.mpr (hdvd i)
    rw [hgcd, Nat.dvd_one] at hndvd
    exact Int.isUnit_iff_natAbs_eq.mpr hndvd

/-- Every nonzero integer vector is a positive integer multiple of a primitive integer vector. -/
theorem exists_primitive_scaling {r : ℕ} {a : Fin r → ℤ} (ha : a ≠ 0) :
    ∃ (g : ℕ) (b : Fin r → ℤ), 0 < g ∧ IsPrimitive b ∧ ∀ i, a i = (g : ℤ) * b i := by
  set g := Finset.univ.gcd (fun i ↦ (a i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply ha
    ext i
    have hd : (a i).natAbs = 0 := by
      have h := Finset.gcd_dvd (f := fun j ↦ (a j).natAbs) (Finset.mem_univ i)
      exact Nat.eq_zero_of_zero_dvd (hg0 ▸ h)
    exact Int.natAbs_eq_zero.mp hd
  let b : Fin r → ℤ := fun i ↦ a i / (g : ℤ)
  have hmul : ∀ i, a i = (g : ℤ) * b i := fun i ↦ by
    have hdvd : (g : ℤ) ∣ a i := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact (Int.mul_ediv_cancel' hdvd).symm
  refine ⟨g, b, hg_pos, ?_, hmul⟩
  intro d hd
  have hgdvd : ((g : ℤ) * d).natAbs ∣ g := by
    refine Finset.dvd_gcd fun i _ ↦ ?_
    rw [hmul i]
    exact Int.natAbs_dvd_natAbs.mpr (mul_dvd_mul_left (g : ℤ) (hd i))
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hgdvd
  have h1 : d.natAbs ∣ 1 := by
    rcases hgdvd with ⟨k, hk⟩
    have hmul1 : g * (d.natAbs * k) = g * 1 := by linarith
    have hdk : d.natAbs * k = 1 := Nat.eq_of_mul_eq_mul_left hg_pos hmul1
    exact ⟨k, hdk.symm⟩
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h1)

/-! ## Directional Width and Lattice Width -/

/-- The directional width `max_{x ∈ C} aᵀ x - min_{x ∈ C} aᵀ x` of `C ⊆ ℝ^r` along `a ∈ ℤ^r`. -/
noncomputable def dirWidth {r : ℕ} (C : Set (Fin r → ℝ)) (a : Fin r → ℤ) : ℝ :=
  sSup ((fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) '' C) -
    sInf ((fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) '' C)

/-- Helper: continuity of the linear functional `x ↦ ∑ i, (a i : ℝ) * x i`. -/
private theorem continuous_intDot {r : ℕ} (a : Fin r → ℤ) :
    Continuous (fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- On a nonempty compact set `C`, the linear functional `aᵀ x` attains both its maximum and
minimum, and `dirWidth C a` equals their difference. -/
theorem exists_dirWidth_extrema {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hne : C.Nonempty) (a : Fin r → ℤ) :
    ∃ xMin ∈ C, ∃ xMax ∈ C,
      (∀ x ∈ C, ∑ i, (a i : ℝ) * xMin i ≤ ∑ i, (a i : ℝ) * x i) ∧
      (∀ x ∈ C, ∑ i, (a i : ℝ) * x i ≤ ∑ i, (a i : ℝ) * xMax i) ∧
      dirWidth C a = (∑ i, (a i : ℝ) * xMax i) - (∑ i, (a i : ℝ) * xMin i) := by
  have hcont := continuous_intDot a
  obtain ⟨xMin, hxMin, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨xMax, hxMax, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hImgComp : IsCompact ((fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) '' C) :=
    hcomp.image hcont
  have hSup : sSup ((fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) '' C) =
      ∑ i, (a i : ℝ) * xMax i := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hmax hx
    · exact le_csSup hImgComp.bddAbove ⟨xMax, hxMax, rfl⟩
  have hInf : sInf ((fun x : Fin r → ℝ ↦ ∑ i, (a i : ℝ) * x i) '' C) =
      ∑ i, (a i : ℝ) * xMin i := by
    refine le_antisymm ?_ ?_
    · exact csInf_le hImgComp.bddBelow ⟨xMin, hxMin, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hmin hx
  exact ⟨xMin, hxMin, xMax, hxMax, fun x hx ↦ hmin hx, fun x hx ↦ hmax hx,
    by rw [dirWidth, hSup, hInf]⟩

/-- Nonnegativity of `dirWidth` on a nonempty compact set. -/
theorem dirWidth_nonneg {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) (hne : C.Nonempty)
    (a : Fin r → ℤ) : 0 ≤ dirWidth C a := by
  obtain ⟨xMin, _, xMax, hxMax, hmin, _, heq⟩ := exists_dirWidth_extrema hcomp hne a
  rw [heq]
  linarith [hmin xMax hxMax]

/-- Upper bound on `dirWidth C a` from a pairwise bound on `aᵀ (x₁ - x₂)`. -/
theorem dirWidth_le_of_bound {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) (hne : C.Nonempty)
    (a : Fin r → ℤ) {M : ℝ}
    (hM : ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∑ i, (a i : ℝ) * (x₁ i - x₂ i) ≤ M) :
    dirWidth C a ≤ M := by
  obtain ⟨xMin, hxMin, xMax, hxMax, _, _, heq⟩ := exists_dirWidth_extrema hcomp hne a
  rw [heq]
  have hdiff : (∑ i, (a i : ℝ) * xMax i) - (∑ i, (a i : ℝ) * xMin i) =
      ∑ i, (a i : ℝ) * (xMax i - xMin i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  exact hM xMax hxMax xMin hxMin

/-- Positive integer scaling of `dirWidth`. -/
theorem dirWidth_smul_nat {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) (hne : C.Nonempty)
    (g : ℕ) (b : Fin r → ℤ) :
    dirWidth C (fun i ↦ (g : ℤ) * b i) = (g : ℝ) * dirWidth C b := by
  obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax, heq⟩ := exists_dirWidth_extrema hcomp hne b
  obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax, hyeq⟩ :=
    exists_dirWidth_extrema hcomp hne (fun i ↦ (g : ℤ) * b i)
  have hcast : ∀ x : Fin r → ℝ,
      (∑ i, (((g : ℤ) * b i : ℤ) : ℝ) * x i) = (g : ℝ) * ∑ i, (b i : ℝ) * x i := fun x ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hmax_eq : (∑ i, (((g : ℤ) * b i : ℤ) : ℝ) * yMax i) =
      (g : ℝ) * ∑ i, (b i : ℝ) * xMax i := by
    refine le_antisymm ?_ ?_
    · rw [hcast]; exact mul_le_mul_of_nonneg_left (hmax yMax hyMax) hg
    · rw [← hcast]; exact hymax xMax hxMax
  have hmin_eq : (∑ i, (((g : ℤ) * b i : ℤ) : ℝ) * yMin i) =
      (g : ℝ) * ∑ i, (b i : ℝ) * xMin i := by
    refine le_antisymm ?_ ?_
    · rw [← hcast]; exact hymin xMin hxMin
    · rw [hcast]; exact mul_le_mul_of_nonneg_left (hmin yMin hyMin) hg
  rw [hyeq, heq, hmax_eq, hmin_eq, mul_sub]

/-- Homothety scaling of `dirWidth`: for `α > 0`, scaling `C` around `x₀` by `α` multiplies
`dirWidth` by `α`. -/
theorem dirWidth_homothety {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) (hne : C.Nonempty)
    (x₀ : Fin r → ℝ) {α : ℝ} (hα : 0 < α) (a : Fin r → ℤ) :
    dirWidth ((fun x ↦ (1 - α) • x₀ + α • x) '' C) a = α * dirWidth C a := by
  let f : (Fin r → ℝ) → (Fin r → ℝ) := fun x ↦ (1 - α) • x₀ + α • x
  have hf_cont : Continuous f := continuous_const.add (continuous_id.const_smul α)
  have hC0_comp : IsCompact (f '' C) := hcomp.image hf_cont
  have hC0_ne : (f '' C).Nonempty := hne.image f
  obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax, heq⟩ := exists_dirWidth_extrema hcomp hne a
  obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax, hyeq⟩ :=
    exists_dirWidth_extrema hC0_comp hC0_ne a
  have hlin : ∀ x : Fin r → ℝ,
      (∑ i, (a i : ℝ) * f x i) =
        (1 - α) * (∑ i, (a i : ℝ) * x₀ i) + α * (∑ i, (a i : ℝ) * x i) := fun x ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rcases hyMin with ⟨uMin, huMin, rfl⟩
  rcases hyMax with ⟨uMax, huMax, rfl⟩
  have hmax_eq : (∑ i, (a i : ℝ) * f uMax i) =
      (1 - α) * (∑ i, (a i : ℝ) * x₀ i) + α * (∑ i, (a i : ℝ) * xMax i) := by
    refine le_antisymm ?_ ?_
    · rw [hlin]; linarith [mul_le_mul_of_nonneg_left (hmax uMax huMax) hα.le]
    · rw [← hlin]; exact hymax (f xMax) ⟨xMax, hxMax, rfl⟩
  have hmin_eq : (∑ i, (a i : ℝ) * f uMin i) =
      (1 - α) * (∑ i, (a i : ℝ) * x₀ i) + α * (∑ i, (a i : ℝ) * xMin i) := by
    refine le_antisymm ?_ ?_
    · rw [← hlin]; exact hymin (f xMin) ⟨xMin, hxMin, rfl⟩
    · rw [hlin]; linarith [mul_le_mul_of_nonneg_left (hmin uMin huMin) hα.le]
  rw [hyeq, heq, hmax_eq, hmin_eq]
  ring

/-- The lattice width `w_ℤ(C) = inf_{a ∈ ℤ^r \ {0}} dirWidth C a` (`main.tex:666–669`). -/
noncomputable def latticeWidth {r : ℕ} (C : Set (Fin r → ℝ)) : ℝ :=
  sInf {w : ℝ | ∃ a : Fin r → ℤ, a ≠ 0 ∧ w = dirWidth C a}

/-- Every nonzero integer direction gives an upper bound on `latticeWidth C`. -/
theorem latticeWidth_le_dirWidth {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hne : C.Nonempty) {a : Fin r → ℤ} (ha : a ≠ 0) :
    latticeWidth C ≤ dirWidth C a := by
  refine csInf_le ?_ ⟨a, ha, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨b, _, rfl⟩
  exact dirWidth_nonneg hcomp hne b

/-- Nonnegativity of `latticeWidth` on a nonempty compact set (`r ≥ 1`). -/
theorem latticeWidth_nonneg {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hne : C.Nonempty) : 0 ≤ latticeWidth C := by
  have hneS : ({w : ℝ | ∃ a : Fin r → ℤ, a ≠ 0 ∧ w = dirWidth C a}).Nonempty := by
    refine ⟨dirWidth C (Pi.single ⟨0, hr⟩ 1), Pi.single ⟨0, hr⟩ 1, ?_, rfl⟩
    intro h0
    have := congrFun h0 ⟨0, hr⟩
    simp at this
  refine le_csInf hneS ?_
  rintro _ ⟨a, _, rfl⟩
  exact dirWidth_nonneg hcomp hne a

/-- Homothety scaling of `latticeWidth` (`main.tex:821–823`). -/
theorem latticeWidth_homothety {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hne : C.Nonempty) (x₀ : Fin r → ℝ) {α : ℝ} (hα : 0 < α) :
    latticeWidth ((fun x ↦ (1 - α) • x₀ + α • x) '' C) = α * latticeWidth C := by
  let f : (Fin r → ℝ) → (Fin r → ℝ) := fun x ↦ (1 - α) • x₀ + α • x
  have hC0_comp : IsCompact (f '' C) :=
    hcomp.image (continuous_const.add (continuous_id.const_smul α))
  have hC0_ne : (f '' C).Nonempty := hne.image f
  have ha0 : (Pi.single ⟨0, hr⟩ (1 : ℤ) : Fin r → ℤ) ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hr⟩; simp at this
  have hS_ne : ({w : ℝ | ∃ a : Fin r → ℤ, a ≠ 0 ∧ w = dirWidth C a}).Nonempty :=
    ⟨dirWidth C _, _, ha0, rfl⟩
  have hS0_ne : ({w : ℝ | ∃ a : Fin r → ℤ, a ≠ 0 ∧ w = dirWidth (f '' C) a}).Nonempty :=
    ⟨dirWidth (f '' C) _, _, ha0, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hα]
    refine le_csInf hS_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [div_le_iff₀' hα, ← dirWidth_homothety hcomp hne x₀ hα a]
    exact latticeWidth_le_dirWidth hC0_comp hC0_ne ha
  · refine le_csInf hS0_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [dirWidth_homothety hcomp hne x₀ hα a]
    exact mul_le_mul_of_nonneg_left (latticeWidth_le_dirWidth hcomp hne ha) hα.le

/-- Lower bound on `dirWidth C a` when `C` contains a Euclidean ball `euclidBall x₀ δ`. -/
theorem two_mul_radius_mul_norm_le_dirWidth {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (x₀ : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) (hball : euclidBall x₀ δ ⊆ C) (a : Fin r → ℤ) :
    2 * δ * euclidNorm (fun i ↦ (a i : ℝ)) ≤ dirWidth C a := by
  have hne : C.Nonempty := ⟨x₀, hball (mem_euclidBall_iff.mpr (by simp [hδ.le]))⟩
  let aR : Fin r → ℝ := fun i ↦ (a i : ℝ)
  by_cases ha : aR = 0
  · simp [aR, ha, dirWidth_nonneg hcomp hne]
  · have hnorm_pos : 0 < euclidNorm aR := by
      rcases lt_or_eq_of_le (euclidNorm_nonneg aR) with h | h
      · exact h
      · exact absurd ((euclidNorm_eq_zero_iff aR).mp h.symm) ha
    let u : Fin r → ℝ := (δ / euclidNorm aR) • aR
    have hu_norm : euclidNorm u = δ := by
      rw [euclidNorm_smul, abs_of_pos (div_pos hδ hnorm_pos),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hplus : x₀ + u ∈ C := hball (mem_euclidBall_iff.mpr (by
      rw [add_sub_cancel_left, hu_norm]))
    have hminus : x₀ - u ∈ C := hball (mem_euclidBall_iff.mpr (by
      rw [sub_sub_cancel_left, euclidNorm_neg, hu_norm]))
    obtain ⟨xMin, _, xMax, _, hmin, hmax, heq⟩ := exists_dirWidth_extrema hcomp hne a
    have hdiff : (∑ i, aR i * (x₀ + u) i) - (∑ i, aR i * (x₀ - u) i) = 2 * δ * euclidNorm aR := by
      have h1 : (∑ i, aR i * (x₀ + u) i) - (∑ i, aR i * (x₀ - u) i) =
          2 * (δ / euclidNorm aR) * ∑ i, (aR i) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, ← euclidNorm_sq aR]
      field_simp [hnorm_pos.ne']
    rw [heq]
    have hup := hmax (x₀ + u) hplus
    have hlo := hmin (x₀ - u) hminus
    dsimp only [aR] at hdiff
    linarith

/-- Any open subset containing `x₀` contains a closed Euclidean ball `euclidBall x₀ δ` with
`δ > 0`. -/
theorem exists_euclidBall_subset_of_mem_interior {r : ℕ} {C : Set (Fin r → ℝ)} {x₀ : Fin r → ℝ}
    (hx₀ : x₀ ∈ interior C) :
    ∃ δ : ℝ, 0 < δ ∧ euclidBall x₀ δ ⊆ interior C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have hi : |y i - x₀ i| ≤ euclidNorm (y - x₀) := by
    have hsq : |y i - x₀ i| ^ 2 ≤ (euclidNorm (y - x₀)) ^ 2 := by
      rw [sq_abs, euclidNorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((y - x₀) j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (y i - x₀ i), euclidNorm_nonneg (y - x₀)]
  have hy' : euclidNorm (y - x₀) ≤ ε / 2 := mem_euclidBall_iff.mp hy
  linarith

/-- On any full-dimensional compact convex body `C ⊆ ℝ^r` (`r ≥ 1`), the lattice width `w_ℤ(C)`
is attained by a primitive integer vector `a ∈ ℤ^r`. -/
theorem exists_primitive_attaining_latticeWidth {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hint : (interior C).Nonempty) :
    ∃ a : Fin r → ℤ, IsPrimitive a ∧ dirWidth C a = latticeWidth C := by
  classical
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨δ, hδ, hball⟩ := exists_euclidBall_subset_of_mem_interior hx₀
  have hballC : euclidBall x₀ δ ⊆ C := hball.trans interior_subset
  have hne : C.Nonempty := ⟨x₀, interior_subset hx₀⟩
  let e₀ : Fin r → ℤ := Pi.single ⟨0, hr⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hr⟩; simp [e₀] at this
  set W₀ := dirWidth C e₀
  set B : ℕ := Nat.ceil (W₀ / (2 * δ)) + 1
  let box : Finset (Fin r → ℤ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun a ↦ a ≠ 0)
  have he₀_mem : e₀ ∈ box := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, he₀⟩
    by_cases hi : i = ⟨0, hr⟩
    · subst hi; simp only [e₀, Pi.single_eq_same]; omega
    · simp only [e₀, Pi.single_eq_of_ne hi]; omega
  obtain ⟨aStar, haStar_mem, haStar_min⟩ :=
    box.exists_min_image (fun a ↦ dirWidth C a) ⟨e₀, he₀_mem⟩
  have haStar_ne : aStar ≠ 0 := (Finset.mem_filter.mp haStar_mem).2
  have haStar_le : ∀ a : Fin r → ℤ, a ≠ 0 → dirWidth C aStar ≤ dirWidth C a := by
    intro a ha
    by_cases hle : dirWidth C a ≤ W₀
    · have ha_mem : a ∈ box := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, ha⟩
        have h1 := two_mul_radius_mul_norm_le_dirWidth hcomp x₀ hδ hballC a
        have h2 : |(a i : ℝ)| ≤ euclidNorm (fun j ↦ (a j : ℝ)) := by
          have hsq : |(a i : ℝ)| ^ 2 ≤ (euclidNorm (fun j ↦ (a j : ℝ))) ^ 2 := by
            rw [sq_abs, euclidNorm_sq]
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j : ℝ)) (Finset.mem_univ i)
          nlinarith [abs_nonneg (a i : ℝ), euclidNorm_nonneg (fun j ↦ (a j : ℝ))]
        have h3 : |(a i : ℝ)| ≤ W₀ / (2 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * δ)]
        have h4 : |(a i : ℝ)| ≤ (B : ℝ) := by
          have hceil := Nat.le_ceil (W₀ / (2 * δ))
          have hB : (Nat.ceil (W₀ / (2 * δ)) : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast Nat.le_succ _
          linarith
        have h5 : (|a i| : ℝ) ≤ (B : ℝ) := by exact_mod_cast h4
        have h6 : |a i| ≤ (B : ℤ) := by exact_mod_cast h5
        exact abs_le.mp h6
      exact haStar_min a ha_mem
    · exact (haStar_min e₀ he₀_mem).trans (le_of_not_ge hle)
  have hmin_eq : dirWidth C aStar = latticeWidth C := by
    refine le_antisymm ?_ (latticeWidth_le_dirWidth hcomp hne haStar_ne)
    refine le_csInf ⟨dirWidth C e₀, e₀, he₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact haStar_le a ha
  obtain ⟨g, b, hg_pos, hb_prim, hmul⟩ := exists_primitive_scaling haStar_ne
  refine ⟨b, hb_prim, ?_⟩
  have hEqFun : aStar = fun i ↦ (g : ℤ) * b i := funext hmul
  have hscale : dirWidth C aStar = (g : ℝ) * dirWidth C b := by
    rw [hEqFun]; exact dirWidth_smul_nat hcomp hne g b
  have hb_ge : latticeWidth C ≤ dirWidth C b :=
    latticeWidth_le_dirWidth hcomp hne hb_prim.ne_zero
  have hg_ge : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hbn : 0 ≤ dirWidth C b := dirWidth_nonneg hcomp hne b
  refine le_antisymm ?_ hb_ge
  nlinarith

/-! ## Standard Simplex Inball and Max-Volume Simplex Sandwiching -/

/-- The standard `r`-simplex `Δ_r = {y ≥ 0 | ∑ y_i ≤ 1}` contains the Euclidean ball centered at
`c = (1 / (r + √r)) • 1` of radius `1 / (r + √r)`. -/
theorem stdSimplex_contains_inball {r : ℕ} (hr : 1 ≤ r) :
    let rad : ℝ := 1 / ((r : ℝ) + Real.sqrt (r : ℝ))
    let c : Fin r → ℝ := fun _ ↦ rad
    ∀ y ∈ euclidBall c rad, (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := by
  intro rad c y hy
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hden_pos : 0 < (r : ℝ) + Real.sqrt (r : ℝ) := by positivity
  have hrad_pos : 0 < rad := div_pos one_pos hden_pos
  have hy_norm : euclidNorm (y - c) ≤ rad := mem_euclidBall_iff.mp hy
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : |y i - c i| ≤ euclidNorm (y - c) := by
      have hsq : |y i - c i| ^ 2 ≤ (euclidNorm (y - c)) ^ 2 := by
        rw [sq_abs, euclidNorm_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((y - c) j)) (Finset.mem_univ i)
      nlinarith [abs_nonneg (y i - c i), euclidNorm_nonneg (y - c)]
    have habs : |y i - rad| ≤ rad := hi.trans hy_norm
    linarith [(abs_le.mp habs).1]
  · have hcs : (∑ i : Fin r, (y i - c i)) ^ 2 ≤ (r : ℝ) * (euclidNorm (y - c)) ^ 2 := by
      rw [euclidNorm_sq]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r ↦ (1 : ℝ))
        (fun i ↦ y i - c i)
      simpa using h
    have hsum_diff : ∑ i : Fin r, (y i - c i) ≤ Real.sqrt (r : ℝ) * rad := by
      have h1 : (∑ i : Fin r, (y i - c i)) ^ 2 ≤ (Real.sqrt (r : ℝ) * rad) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]
        exact hcs.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (euclidNorm_nonneg _) hy_norm 2) hr_pos.le)
      nlinarith [sq_nonneg (∑ i : Fin r, (y i - c i)),
        mul_nonneg (Real.sqrt_nonneg (r : ℝ)) hrad_pos.le]
    have hsum_c : ∑ _i : Fin r, rad = (r : ℝ) * rad := by simp
    have hsplit : ∑ i : Fin r, y i = (∑ _i : Fin r, rad) + ∑ i : Fin r, (y i - c i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c]
    rw [hsplit, hsum_c]
    have htotal : (r : ℝ) * rad + Real.sqrt (r : ℝ) * rad = 1 := by
      dsimp only [rad]
      field_simp [hden_pos.ne']
    linarith

/-- Continuity of the determinant of the difference matrix `(v_{j+1} - v_0)_j`. -/
private theorem continuous_simplexDet {r : ℕ} :
    Continuous (fun v : Fin (r + 1) → (Fin r → ℝ) ↦
      |(Matrix.of fun k (j : Fin r) ↦ v j.succ k - v 0 k).det|) := by
  refine continuous_abs.comp ?_
  have hmat : Continuous (fun v : Fin (r + 1) → (Fin r → ℝ) ↦
      Matrix.of fun k (j : Fin r) ↦ v j.succ k - v 0 k) :=
    continuous_pi fun k ↦ continuous_pi fun j ↦
      ((continuous_apply k).comp (continuous_apply j.succ)).sub
        ((continuous_apply k).comp (continuous_apply 0))
  exact continuous_id.matrix_det.comp hmat

/-- Max-volume simplex sandwiching: every full-dimensional compact convex body `C ⊆ ℝ^r` (`r ≥ 1`)
admits an invertible affine map `y ↦ v₀ + A y` mapping the standard simplex inball
`euclidBall c (1 / (r + √r))` into `C`, while `A⁻¹(C - v₀) ⊆ [-1, 1]^r`. -/
theorem exists_simplex_sandwich {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty) :
    ∃ (v₀ : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ),
      IsUnit A.det ∧
      (∀ y ∈ euclidBall (fun _ : Fin r ↦ 1 / ((r : ℝ) + Real.sqrt (r : ℝ)))
          (1 / ((r : ℝ) + Real.sqrt (r : ℝ))),
        v₀ + A.mulVec y ∈ C) ∧
      (∀ x ∈ C, ∀ j : Fin r, |(A⁻¹.mulVec (x - v₀)) j| ≤ 1) := by
  classical
  let K : Set (Fin (r + 1) → (Fin r → ℝ)) := Set.pi Set.univ fun _ ↦ C
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ hcomp
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨δ, hδ, hball⟩ := exists_euclidBall_subset_of_mem_interior hx₀
  have hballC : euclidBall x₀ δ ⊆ C := hball.trans interior_subset
  let w : Fin (r + 1) → (Fin r → ℝ) :=
    Fin.cons x₀ (fun j ↦ x₀ + Pi.single j δ)
  have hw_mem : w ∈ K := by
    intro idx _
    refine Fin.cases ?_ (fun j ↦ ?_) idx
    · exact hballC (mem_euclidBall_iff.mpr (by simp [w, hδ.le]))
    · refine hballC (mem_euclidBall_iff.mpr ?_)
      simp only [w, Fin.cons_succ, add_sub_cancel_left]
      have hsq : (euclidNorm (Pi.single j δ : Fin r → ℝ)) ^ 2 = δ ^ 2 := by
        rw [euclidNorm_sq]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      nlinarith [euclidNorm_nonneg (Pi.single j δ : Fin r → ℝ)]
  obtain ⟨v, hv_mem, hv_max⟩ :=
    hK_comp.exists_isMaxOn ⟨w, hw_mem⟩ continuous_simplexDet.continuousOn
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j ↦ v j.succ k - v 0 k
  have hw_det : |(Matrix.of fun k (j : Fin r) ↦ w j.succ k - w 0 k).det| = δ ^ r := by
    have hmat : (Matrix.of fun k (j : Fin r) ↦ w j.succ k - w 0 k) =
        Matrix.diagonal (fun _ : Fin r ↦ δ) := by
      ext k j
      simp only [w, Fin.cons_succ, Fin.cons_zero, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      abs_of_pos (pow_pos hδ r)]
  have hA_det_pos : 0 < |A.det| := by
    have hge : δ ^ r ≤ |A.det| := hw_det ▸ hv_max hw_mem
    exact lt_of_lt_of_le (pow_pos hδ r) hge
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (abs_pos.mp hA_det_pos)
  refine ⟨v 0, A, hA_unit, ?_, ?_⟩
  · intro y hy
    obtain ⟨hy_nn, hy_sum⟩ := stdSimplex_contains_inball hr y hy
    let weights : Fin (r + 1) → ℝ := Fin.cons (1 - ∑ j, y j) y
    have hcomb : ∑ idx : Fin (r + 1), weights idx • v idx ∈ C := by
      refine hconv.sum_mem (fun idx _ ↦ ?_) ?_ (fun idx _ ↦ hv_mem idx (Set.mem_univ _))
      · refine Fin.cases ?_ (fun j ↦ ?_) idx
        · simp [weights]; linarith
        · simp [weights, hy_nn j]
      · rw [Fin.sum_univ_succ]
        simp [weights]
    have heq : ∑ idx : Fin (r + 1), weights idx • v idx = v 0 + A.mulVec y := by
      ext k
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [weights, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      have h1 : (1 - ∑ j : Fin r, y j) * v 0 k + ∑ j : Fin r, y j * v j.succ k =
          v 0 k + ∑ j : Fin r, (v j.succ k - v 0 k) * y j := by
        have hsub : (∑ j : Fin r, (v j.succ k - v 0 k) * y j) =
            (∑ j : Fin r, y j * v j.succ k) - (∑ j : Fin r, y j) * v 0 k := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      exact h1
    rw [← heq]
    exact hcomb
  · intro x hx j
    let y : Fin r → ℝ := A⁻¹.mulVec (x - v 0)
    have hAy : A.mulVec y = x - v 0 := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
    let v' : Fin (r + 1) → (Fin r → ℝ) := Function.update v j.succ x
    have hv'_mem : v' ∈ K := by
      intro idx _
      by_cases hidx : idx = j.succ
      · subst hidx; simp [v', hx]
      · simp [v', hidx, hv_mem idx (Set.mem_univ _)]
    have hmat' : (Matrix.of fun k (i : Fin r) ↦ v' i.succ k - v' 0 k) =
        A.updateCol j (fun k ↦ ∑ i : Fin r, y i • A k i) := by
      ext k i
      have h0ne : (0 : Fin (r + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      by_cases hij : i = j
      · subst hij
        have hval : ∑ i' : Fin r, y i' • A k i' = (A.mulVec y) k := by
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.updateCol_self, hval, hAy]
        simp [v', h0ne]
      · have hsne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
        rw [Matrix.updateCol_ne hij]
        simp [v', hsne, h0ne, A]
    have hdet' : |(Matrix.of fun k (i : Fin r) ↦ v' i.succ k - v' 0 k).det| = |y j| * |A.det| := by
      rw [hmat', Matrix.det_updateCol_sum, smul_eq_mul, abs_mul]
    have hle : |y j| * |A.det| ≤ |A.det| := hdet' ▸ hv_max hv'_mem
    nlinarith

/-! ## Banaszczyk Covering-Radius Transference and Unconditional Flatness Theorem -/

/-- Unconditional Banaszczyk covering-radius transference bound from `CslibFrontier`'s
Micciancio–Regev smoothing-parameter and discrete Gaussian tail theorems: for any full-rank
discrete lattice `L` in a nontrivial finite-dimensional real inner product space `E`, every
target `v ∈ E` lies within distance `dim(E) / λ₁(L*)` of some lattice point `z ∈ L`. -/
private theorem banaszczyk_covering_transference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (v : E) :
    ∃ z ∈ L, ‖z - v‖ ≤
      (Module.finrank ℝ E : ℝ) /
        ZLattice.minimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  have hnpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hDne : D ≠ ⊥ := by
    intro hbot
    have htop : Submodule.span ℝ (D : Set E) = ⊤ := IsZLattice.span_top
    rw [hbot] at htop
    have hbot' : Submodule.span ℝ ((⊥ : Submodule ℤ E) : Set E) = ⊥ := by simp
    rw [hbot'] at htop
    have : Nontrivial E := inferInstance
    exact bot_ne_top htop
  have hmin_pos : 0 < ZLattice.minimum D := ZLattice.minimum_pos hDne
  let r : ℕ := Module.finrank ℝ E
  let s : ℝ := Real.sqrt (r : ℝ) / ZLattice.minimum D
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)) hmin_pos
  let ε : ℝ := (1 / 2 : ℝ) ^ r
  have hε0 : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hnpos.ne'
  have hε1 : ε < 1 := by linarith
  have hη : ZLattice.smoothingParameter L ε ≤ s :=
    ZLattice.smoothingParameter_le_sqrt_div_minimum_dual L
  have htail :=
    ZLattice.discreteGaussian_norm_sub_gt_sqrt_lt_of_smoothingParameter_le
      L s hs_pos v ε hε0 hε1 hη
  have h4 : (1 / 4 : ℝ) ^ r ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) hnpos.ne'
  have hfrac : (1 + ε) / (1 - ε) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hprod_le : (1 + ε) / (1 - ε) * (1 / 4 : ℝ) ^ r ≤ 1 := by
    have h1 : (1 + ε) / (1 - ε) * (1 / 4 : ℝ) ^ r ≤ 3 * (1 / 4 : ℝ) :=
      mul_le_mul hfrac h4 (by positivity) (by norm_num)
    linarith
  have hlt1 : (ZLattice.discreteGaussian L s hs_pos v).toOuterMeasure
      {z : L | s * Real.sqrt (r : ℝ) < ‖(z : E) - v‖} < 1 := by
    refine htail.trans_le ?_
    calc ENNReal.ofReal ((1 + ε) / (1 - ε) * (1 / 4 : ℝ) ^ r)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hprod_le
      _ = 1 := ENNReal.ofReal_one
  by_contra hnone
  push Not at hnone
  have hsub : (ZLattice.discreteGaussian L s hs_pos v).support ⊆
      {z : L | s * Real.sqrt (r : ℝ) < ‖(z : E) - v‖} := by
    intro z _
    change s * Real.sqrt (r : ℝ) < ‖(z : E) - v‖
    have hs_mul : s * Real.sqrt (r : ℝ) = (r : ℝ) / ZLattice.minimum D := by
      dsimp only [s]
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg r)]
    rw [hs_mul]
    exact hnone z.1 z.2
  have heq1 : (ZLattice.discreteGaussian L s hs_pos v).toOuterMeasure
      {z : L | s * Real.sqrt (r : ℝ) < ‖(z : E) - v‖} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub
  exact (ne_of_lt hlt1) heq1

/-- Explicit integer constant `C' = 8` for the polynomial flatness bound (`main.tex:677`). -/
def flatnessConst : ℕ := 8

/-- Explicit integer exponent `m = 3` for the polynomial flatness bound (`main.tex:677`). -/
def flatnessExp : ℕ := 3

/-- Explicit polynomial flatness bound `φ(r) = 8 r^3` (`main.tex:677`). -/
def flatnessBound (r : ℕ) : ℝ :=
  (flatnessConst : ℝ) * (r : ℝ) ^ flatnessExp

/-- Explicit formula `flatnessBound r = 8 * r ^ 3`. -/
theorem flatnessBound_eq (r : ℕ) : flatnessBound r = 8 * (r : ℝ) ^ 3 := by
  unfold flatnessBound flatnessConst flatnessExp
  norm_cast

/-- Positivity of `flatnessBound r` for `r ≥ 1`. -/
theorem flatnessBound_pos {r : ℕ} (hr : 1 ≤ r) : 0 < flatnessBound r := by
  unfold flatnessBound flatnessConst flatnessExp
  have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  positivity

/-- Unconditional Polynomial Flatness Theorem (`main.tex:671–677`): if a full-dimensional compact
convex set `C ⊆ ℝ^r` (`r ≥ 1`) contains no integer point in its interior, then its lattice width
satisfies `w_ℤ(C) ≤ 8 r^3`. -/
theorem flatness_theorem {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hnoInt : ∀ z : Fin r → ℤ, (fun i ↦ (z i : ℝ)) ∉ interior C) :
    latticeWidth C ≤ flatnessBound r := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin r)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hr)
  obtain ⟨v₀, A, hA_unit, hInball, hOutBox⟩ := exists_simplex_sandwich hr hcomp hconv hint
  let M : Matrix (Fin r) (Fin r) ℝ := A⁻¹
  have hMA : M * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAM : A * M = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hM_unit : IsUnit M.det := by
    have : M.det * A.det = 1 := by rw [← Matrix.det_mul, hMA, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  -- Linear equivalence `e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r)` given by `M`.
  let eLin : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.ofLinearMap M.mulVecLin A.mulVecLin
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hMA])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hAM])
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    eLin.trans (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv
  let b : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    (Pi.basisFun ℝ (Fin r)).map e
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℤ (Set.range b)
  have : DiscreteTopology L := inferInstance
  have : IsZLattice ℝ L := ⟨ZSpan.span_top b⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin r))) L
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  have hDne : D ≠ ⊥ := by
    intro hbot
    have htop : Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin r))) = ⊤ := IsZLattice.span_top
    rw [hbot] at htop
    have hbot' : Submodule.span ℝ ((⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) :
        Set (EuclideanSpace ℝ (Fin r))) = ⊥ := by simp
    rw [hbot'] at htop
    exact bot_ne_top htop
  -- Formula for `b j` and linear combinations of `b`.
  have hb_apply : ∀ j : Fin r, b j = WithLp.toLp 2 (M.mulVec (Pi.single j 1)) := fun j ↦ by
    simp [b, e, eLin, Pi.basisFun_apply]
  have hsum_b : ∀ x : Fin r → ℝ,
      (∑ j : Fin r, x j • b j) = WithLp.toLp 2 (M.mulVec x) := fun x ↦ by
    have h1 : (∑ j : Fin r, x j • b j) = e (∑ j : Fin r, x j • Pi.single j 1) := by
      simp [b, map_sum, map_smul, Pi.basisFun_apply]
    have h2 : (∑ j : Fin r, x j • (Pi.single j (1 : ℝ) : Fin r → ℝ)) = x := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, h2]
    rfl
  -- Step 1: Bound `λ₁(D) ≤ r / r_in` where `r_in = 1 / (r + √r)`.
  let rIn : ℝ := 1 / ((r : ℝ) + Real.sqrt (r : ℝ))
  let c : Fin r → ℝ := fun _ ↦ rIn
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrIn_pos : 0 < rIn := div_pos one_pos (by positivity)
  have hmin_pos : 0 < ZLattice.minimum D := ZLattice.minimum_pos hDne
  have hmin_le : ZLattice.minimum D ≤ (r : ℝ) / rIn := by
    by_contra hgt
    push Not at hgt
    have hcov_lt : (r : ℝ) / ZLattice.minimum D < rIn := by
      rw [div_lt_iff₀ hmin_pos]
      have h1 := (div_lt_iff₀ hrIn_pos).mp hgt
      linarith
    let vTarget : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (c + M.mulVec v₀)
    obtain ⟨u, huL, hu_dist⟩ := banaszczyk_covering_transference L vTarget
    rw [finrank_euclideanSpace_fin] at hu_dist
    have hu_mem : ∃ z : Fin r → ℤ, u = ∑ j : Fin r, (z j : ℝ) • b j := by
      rw [Submodule.mem_span_range_iff_exists_fun] at huL
      rcases huL with ⟨z, rfl⟩
      exact ⟨z, Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (z j) (b j)).symm⟩
    rcases hu_mem with ⟨z, rfl⟩
    let zR : Fin r → ℝ := fun i ↦ (z i : ℝ)
    rw [hsum_b zR] at hu_dist
    -- Show `M.mulVec (zR - v₀)` lies in the open ball around `c` of radius `rIn`.
    have hdist_lt : euclidNorm (M.mulVec (zR - v₀) - c) < rIn := by
      have hdiff : M.mulVec (zR - v₀) - c = M.mulVec zR - (c + M.mulVec v₀) := by
        rw [Matrix.mulVec_sub]; ext i; simp; ring
      rw [hdiff, euclidNorm_eq_piLp_norm]
      exact lt_of_le_of_lt hu_dist hcov_lt
    -- Hence `zR ∈ interior C`, contradicting `hnoInt z`.
    let U : Set (Fin r → ℝ) := {x | euclidNorm (M.mulVec (x - v₀) - c) < rIn}
    have hU_open : IsOpen U := by
      have hcont : Continuous (fun x : Fin r → ℝ ↦ euclidNorm (M.mulVec (x - v₀) - c)) := by
        have hlin : Continuous (fun x : Fin r → ℝ ↦ M.mulVec (x - v₀) - c) := by
          refine continuous_pi fun i ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
          exact (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).sub continuous_const)).sub continuous_const
        have hnorm : Continuous (fun y : Fin r → ℝ ↦ euclidNorm y) := by
          simp_rw [euclidNorm_eq_piLp_norm]
          exact continuous_norm.comp (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous_toFun
        exact hnorm.comp hlin
      exact isOpen_lt hcont continuous_const
    have hU_sub : U ⊆ C := by
      intro x hx
      have hy : M.mulVec (x - v₀) ∈ euclidBall c rIn := mem_euclidBall_iff.mpr (le_of_lt hx)
      have hmem := hInball (M.mulVec (x - v₀)) hy
      have hx_eq : v₀ + A.mulVec (M.mulVec (x - v₀)) = x := by
        rw [Matrix.mulVec_mulVec, hAM, Matrix.one_mulVec, add_sub_cancel]
      rwa [hx_eq] at hmem
    have hz_int : zR ∈ interior C := interior_maximal hU_sub hU_open hdist_lt
    exact hnoInt z hz_int
  -- Step 2: Pick a shortest nonzero vector `w ∈ D` and extract `a ∈ ℤ^r \ {0}`.
  obtain ⟨w, hwD, hw_ne, hw_norm⟩ := ZLattice.exists_norm_eq_minimum hDne
  let a : Fin r → ℤ := fun j ↦
    LinearMap.BilinForm.dualSubmodulePairing (innerₗ (EuclideanSpace ℝ (Fin r)))
      ⟨w, hwD⟩ ⟨b j, Submodule.subset_span ⟨j, rfl⟩⟩
  have ha_spec : ∀ j : Fin r, (a j : ℝ) = @inner ℝ _ _ w (b j) := fun j ↦ by
    have h := LinearMap.BilinForm.dualSubmodulePairing_spec
      (innerₗ (EuclideanSpace ℝ (Fin r))) ⟨w, hwD⟩ ⟨b j, Submodule.subset_span ⟨j, rfl⟩⟩
    simpa [a, innerₗ_apply_apply] using h
  have ha_ne : a ≠ 0 := by
    intro h0
    have hall : ∀ j : Fin r, @inner ℝ _ _ w (b j) = 0 := fun j ↦ by
      rw [← ha_spec j, h0]; simp
    have hww : @inner ℝ _ _ w w = 0 := by
      conv_lhs => rhs; rw [← b.sum_repr w]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, hall j, mul_zero]
    exact hw_ne (inner_self_eq_zero.mp hww)
  -- Step 3: Bound `dirWidth C a` via Cauchy–Schwarz.
  have hne : C.Nonempty := ⟨hint.some, interior_subset hint.some_mem⟩
  have hdir_le : dirWidth C a ≤ (r : ℝ) / rIn * (4 * Real.sqrt (r : ℝ)) := by
    refine dirWidth_le_of_bound hcomp hne a fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hdot : ∑ j : Fin r, (a j : ℝ) * (x₁ j - x₂ j) =
        @inner ℝ _ _ w (WithLp.toLp 2 (M.mulVec (x₁ - x₂))) := by
      rw [← hsum_b (x₁ - x₂), inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, ha_spec j]
      simp [mul_comm]
    rw [hdot]
    have hcs : @inner ℝ _ _ w (WithLp.toLp 2 (M.mulVec (x₁ - x₂))) ≤
        ‖w‖ * ‖WithLp.toLp 2 (M.mulVec (x₁ - x₂))‖ := real_inner_le_norm _ _
    have hdiff_norm : ‖WithLp.toLp 2 (M.mulVec (x₁ - x₂))‖ ≤ 4 * Real.sqrt (r : ℝ) := by
      rw [← euclidNorm_eq_piLp_norm]
      have hcoord : ∀ j : Fin r, |(M.mulVec (x₁ - x₂)) j| ≤ 2 := fun j ↦ by
        have hsub : M.mulVec (x₁ - x₂) = M.mulVec (x₁ - v₀) - M.mulVec (x₂ - v₀) := by
          rw [← Matrix.mulVec_sub]; congr 1; ext k; simp
        rw [hsub, Pi.sub_apply]
        have h1 := hOutBox x₁ hx₁ j
        have h2 := hOutBox x₂ hx₂ j
        exact (abs_sub _ _).trans (by linarith)
      have hsq : (euclidNorm (M.mulVec (x₁ - x₂))) ^ 2 ≤ (4 * Real.sqrt (r : ℝ)) ^ 2 := by
        rw [euclidNorm_sq, mul_pow, Real.sq_sqrt hr_pos.le]
        calc ∑ j : Fin r, ((M.mulVec (x₁ - x₂)) j) ^ 2
            ≤ ∑ _j : Fin r, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hc := hcoord j
              have hsq' : ((M.mulVec (x₁ - x₂)) j) ^ 2 = |(M.mulVec (x₁ - x₂)) j| ^ 2 :=
                (sq_abs _).symm
              rw [hsq']; nlinarith [abs_nonneg ((M.mulVec (x₁ - x₂)) j)]
          _ = 4 * (r : ℝ) := by simp [mul_comm]
          _ ≤ 4 ^ 2 * (r : ℝ) := by linarith
      nlinarith [euclidNorm_nonneg (M.mulVec (x₁ - x₂)), Real.sqrt_nonneg (r : ℝ)]
    calc @inner ℝ _ _ w (WithLp.toLp 2 (M.mulVec (x₁ - x₂)))
        ≤ ‖w‖ * ‖WithLp.toLp 2 (M.mulVec (x₁ - x₂))‖ := hcs
      _ ≤ ((r : ℝ) / rIn) * (4 * Real.sqrt (r : ℝ)) := by
          rw [hw_norm]
          exact mul_le_mul hmin_le hdiff_norm (norm_nonneg _) (div_nonneg hr_pos.le hrIn_pos.le)
  -- Step 4: Simplify `(r / rIn) * (4 √r) ≤ 8 r^3`.
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsq : (Real.sqrt (r : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hr_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (r : ℝ)]
  have hfinal : (r : ℝ) / rIn * (4 * Real.sqrt (r : ℝ)) ≤ flatnessBound r := by
    unfold flatnessBound flatnessConst flatnessExp
    have hrIn_eq : (r : ℝ) / rIn = (r : ℝ) * ((r : ℝ) + Real.sqrt (r : ℝ)) := by
      dsimp only [rIn]; field_simp
    rw [hrIn_eq]
    have h1 : (r : ℝ) + Real.sqrt (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
    have h2 : 4 * Real.sqrt (r : ℝ) ≤ 4 * (r : ℝ) := by linarith
    have h3 : (r : ℝ) * ((r : ℝ) + Real.sqrt (r : ℝ)) ≤ (r : ℝ) * (2 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hr_pos.le
    have h4 : (r : ℝ) * ((r : ℝ) + Real.sqrt (r : ℝ)) * (4 * Real.sqrt (r : ℝ)) ≤
        (r : ℝ) * (2 * (r : ℝ)) * (4 * (r : ℝ)) :=
      mul_le_mul h3 h2 (by positivity) (by positivity)
    calc (r : ℝ) * ((r : ℝ) + Real.sqrt (r : ℝ)) * (4 * Real.sqrt (r : ℝ))
        ≤ (r : ℝ) * (2 * (r : ℝ)) * (4 * (r : ℝ)) := h4
      _ = ((8 : ℕ) : ℝ) * (r : ℝ) ^ 3 := by push_cast; ring
  exact (latticeWidth_le_dirWidth hcomp hne ha_ne).trans (hdir_le.trans hfinal)

/-- Contrapositive of the Flatness Theorem (`main.tex:824–826`): if
`latticeWidth C > flatnessBound r`, then `interior C` contains an integer lattice point. -/
theorem exists_int_mem_interior_of_flatnessBound_lt {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hwide : flatnessBound r < latticeWidth C) :
    ∃ z : Fin r → ℤ, (fun i ↦ (z i : ℝ)) ∈ interior C := by
  by_contra hno
  push Not at hno
  linarith [flatness_theorem hr hcomp hconv hint hno]

/-! ## Constructive Unimodular Completion (`aᵀ W = e_rᵀ`) -/

/-- Elementary `2 × 2` unimodular matrix acting on coordinates `0` and `1` of `Fin (r + 2)`,
putting `((q, u), (-p, v))` in the top-left `2 × 2` block and `1` on the remaining diagonal. -/
private def elemUnimod (r : ℕ) (q u p v : ℤ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then q
    else if i = 0 ∧ j = 1 then u
    else if i = 1 ∧ j = 0 then -p
    else if i = 1 ∧ j = 1 then v
    else if i = j then 1
    else 0

/-- Inverse of `elemUnimod r q u p v` when `q * v + p * u = 1`. -/
private def elemUnimodInv (r : ℕ) (q u p v : ℤ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then v
    else if i = 0 ∧ j = 1 then -u
    else if i = 1 ∧ j = 0 then p
    else if i = 1 ∧ j = 1 then q
    else if i = j then 1
    else 0

private theorem elemUnimod_mul_inv (r : ℕ) {q u p v : ℤ} (hdet : q * v + p * u = 1) :
    elemUnimod r q u p v * elemUnimodInv r q u p v = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin (r + 2), elemUnimod r q u p v i k * elemUnimodInv r q u p v k j) =
      elemUnimod r q u p v i 0 * elemUnimodInv r q u p v 0 j +
      elemUnimod r q u p v i 1 * elemUnimodInv r q u p v 1 j +
      ∑ k : Fin r, elemUnimod r q u p v i k.succ.succ * elemUnimodInv r q u p v k.succ.succ j := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    ring
  have h0 : ∀ k : Fin r, k.succ.succ ≠ 0 := fun k ↦ Fin.succ_ne_zero _
  have h1 : ∀ k : Fin r, k.succ.succ ≠ 1 := fun k h ↦
    Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa [Fin.succ_zero_eq_one] using h))
  have h0' : ∀ k : Fin r, (0 : Fin (r + 2)) ≠ k.succ.succ := fun k ↦ (h0 k).symm
  have h1' : ∀ k : Fin r, (1 : Fin (r + 2)) ≠ k.succ.succ := fun k ↦ (h1 k).symm
  rw [hsum]
  refine Fin.cases ?_ (fun i1 ↦ Fin.cases ?_ (fun i2 ↦ ?_) i1) i
  · refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun j2 ↦ ?_) j1) j
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, h0, h1, h0', and_self, and_false,
        false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, Finset.sum_const_zero, add_zero]
      linarith
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, Fin.succ_zero_eq_one, h0, h1, h0',
        and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      ring
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, h0, h1, h0', h1', and_self, and_false,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun j2 ↦ ?_) j1) j
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, Fin.succ_zero_eq_one, h0, h1, h1',
        and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      ring
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, Fin.succ_zero_eq_one, h0, h1, h1',
        and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      linarith
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, Fin.succ_zero_eq_one, h0, h1, h0', h1',
        and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  · refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun j2 ↦ ?_) j1) j
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, h0, h1, and_self, false_and,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, Fin.succ_zero_eq_one, h0, h1,
        and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    · simp only [elemUnimod, elemUnimodInv, Matrix.of_apply, h0, h1, false_and, and_false,
        ↓reduceIte, zero_mul, add_zero, zero_add]
      by_cases hij : i2 = j2
      · subst hij
        rw [Finset.sum_eq_single i2]
        · simp
        · intro k _ hki
          have : i2.succ.succ ≠ k.succ.succ := fun h ↦
            hki (Fin.succ_injective _ (Fin.succ_injective _ h)).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i2) h
      · have hne : i2.succ.succ ≠ j2.succ.succ := fun h ↦
          hij (Fin.succ_injective _ (Fin.succ_injective _ h))
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i2 = k
        · subst hik; simp [hne]
        · have : i2.succ.succ ≠ k.succ.succ := fun h ↦
            hik (Fin.succ_injective _ (Fin.succ_injective _ h))
          simp [this]

private theorem elemUnimod_inv_mul (r : ℕ) {q u p v : ℤ} (hdet : q * v + p * u = 1) :
    elemUnimodInv r q u p v * elemUnimod r q u p v = 1 := by
  have h1 : elemUnimodInv r q u p v = elemUnimod r v (-u) (-p) q := by
    ext i j; simp [elemUnimod, elemUnimodInv]
  have h2 : elemUnimod r q u p v = elemUnimodInv r v (-u) (-p) q := by
    ext i j; simp [elemUnimod, elemUnimodInv]
  rw [h1, h2]
  exact elemUnimod_mul_inv r (by linarith)

/-- Block diagonal embedding `diag(1, W')` of `Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ` into
`Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ`. -/
private def blockDiagOne {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ W i' j') j)
      i

private theorem blockDiagOne_mul {r : ℕ} (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) :
    blockDiagOne A * blockDiagOne B = blockDiagOne (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagOne]
  · simp [blockDiagOne]
  · simp [blockDiagOne]
  · simp [blockDiagOne, Matrix.mul_apply]

private theorem blockDiagOne_one (r : ℕ) :
    blockDiagOne (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagOne]
  · simp [blockDiagOne, (Fin.succ_ne_zero j').symm]
  · simp [blockDiagOne, Fin.succ_ne_zero i']
  · simp [blockDiagOne, Matrix.one_apply, Fin.succ_inj]

/-- Single step matrix `E(a₀, a₁)` eliminating the `0`-th entry of `a : Fin (r + 2) → ℤ`. -/
private def elimFirstStep (r : ℕ) (a₀ a₁ : ℤ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ × Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
  if a₀ = 0 ∧ a₁ = 0 then (1, 1)
  else
    let g : ℤ := (Int.gcd a₀ a₁ : ℤ)
    let p : ℤ := a₀ / g
    let q : ℤ := a₁ / g
    let u : ℤ := Int.gcdA a₀ a₁
    let v : ℤ := Int.gcdB a₀ a₁
    (elemUnimod r q u p v, elemUnimodInv r q u p v)

private theorem elimFirstStep_spec (r : ℕ) (a : Fin (r + 2) → ℤ) :
    let E := (elimFirstStep r (a 0) (a 1)).1
    let Einv := (elimFirstStep r (a 0) (a 1)).2
    E * Einv = 1 ∧ Einv * E = 1 ∧ Matrix.vecMul a E 0 = 0 := by
  dsimp only [elimFirstStep]
  split_ifs with h0
  · refine ⟨Matrix.mul_one 1, Matrix.mul_one 1, ?_⟩
    simp [Matrix.vecMul_one, h0.1]
  · set gNat : ℕ := Int.gcd (a 0) (a 1)
    have hg_pos : 0 < gNat := by
      by_contra h
      have hg0 : gNat = 0 := by omega
      have ha0 : a 0 = 0 := by
        have := Int.gcd_eq_zero_iff.mp hg0; exact this.1
      have ha1 : a 1 = 0 := by
        have := Int.gcd_eq_zero_iff.mp hg0; exact this.2
      exact h0 ⟨ha0, ha1⟩
    set g : ℤ := (gNat : ℤ)
    have hg_ne : g ≠ 0 := by dsimp only [g]; exact_mod_cast hg_pos.ne'
    have hd0 : g ∣ a 0 := Int.gcd_dvd_left (a 0) (a 1)
    have hd1 : g ∣ a 1 := Int.gcd_dvd_right (a 0) (a 1)
    set p : ℤ := a 0 / g
    set q : ℤ := a 1 / g
    set u : ℤ := Int.gcdA (a 0) (a 1)
    set v : ℤ := Int.gcdB (a 0) (a 1)
    have hp : g * p = a 0 := Int.mul_ediv_cancel' hd0
    have hq : g * q = a 1 := Int.mul_ediv_cancel' hd1
    have hbez : g = a 0 * u + a 1 * v := Int.gcd_eq_gcd_ab (a 0) (a 1)
    have hdet : q * v + p * u = 1 := by
      have hmul : g * (q * v + p * u) = g * 1 := by
        calc g * (q * v + p * u) = (g * p) * u + (g * q) * v := by ring
          _ = a 0 * u + a 1 * v := by rw [hp, hq]
          _ = g := hbez.symm
          _ = g * 1 := (mul_one g).symm
      exact mul_left_cancel₀ hg_ne hmul
    refine ⟨elemUnimod_mul_inv r hdet, elemUnimod_inv_mul r hdet, ?_⟩
    have h0' : ∀ k : Fin r, k.succ.succ ≠ 0 := fun k ↦ Fin.succ_ne_zero _
    have h1' : ∀ k : Fin r, k.succ.succ ≠ 1 := fun k h ↦
      Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa [Fin.succ_zero_eq_one] using h))
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, elemUnimod, Matrix.of_apply, and_self, ↓reduceIte,
      h0', h1', false_and, zero_ne_one, one_ne_zero, mul_zero, Finset.sum_const_zero, add_zero]
    calc a 0 * q + a 1 * -p = (g * p) * q + (g * q) * -p := by rw [hp, hq]
      _ = 0 := by ring

/-- Constructive unimodular completion (`main.tex:131, 802, 836`): returns `(W, W⁻¹)` with
`W ∈ GL_{r+1}(ℤ)` built from `r` elementary `2 × 2` unimodular steps (plus one sign entry),
satisfying `Matrix.vecMul a W = e_last` whenever `a` is primitive. -/
def unimodularCompletionPair : ∀ {r : ℕ}, (Fin (r + 1) → ℤ) →
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ × Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ
  | 0, a =>
    let D := Matrix.diagonal (fun _ : Fin 1 ↦ a 0)
    (D, D)
  | r + 1, a =>
    let step := elimFirstStep r (a 0) (a 1)
    let a' : Fin (r + 1) → ℤ := fun j ↦ Matrix.vecMul a step.1 j.succ
    let recPair := unimodularCompletionPair a'
    (step.1 * blockDiagOne recPair.1, blockDiagOne recPair.2 * step.2)

/-- The unimodular completion matrix `W` for `a : Fin (r + 1) → ℤ`. -/
def unimodularCompletion {r : ℕ} (a : Fin (r + 1) → ℤ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  (unimodularCompletionPair a).1

/-- The explicit integer inverse `W⁻¹` of `unimodularCompletion a`. -/
def unimodularCompletionInv {r : ℕ} (a : Fin (r + 1) → ℤ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  (unimodularCompletionPair a).2

/-- Specification of `unimodularCompletion`: for every primitive `a : Fin (r + 1) → ℤ`,
`W * W⁻¹ = 1`, `W⁻¹ * W = 1`, and `Matrix.vecMul a W = e_{last}`. -/
theorem unimodularCompletion_spec : ∀ {r : ℕ} (a : Fin (r + 1) → ℤ), IsPrimitive a →
    unimodularCompletion a * unimodularCompletionInv a = 1 ∧
      unimodularCompletionInv a * unimodularCompletion a = 1 ∧
      Matrix.vecMul a (unimodularCompletion a) = Pi.single (Fin.last r) 1
  | 0, a, ha => by
    have ha0_unit : IsUnit (a 0) := ha (a 0) fun i ↦ by fin_cases i; exact dvd_rfl
    have hsq : a 0 * a 0 = 1 := by
      rcases Int.isUnit_iff.mp ha0_unit with h | h <;> simp [h]
    simp only [unimodularCompletion, unimodularCompletionInv, unimodularCompletionPair]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [hsq]
    · ext i j; fin_cases i; fin_cases j; simp [hsq]
    · ext j; fin_cases j; simp [Matrix.vecMul, dotProduct, hsq]
  | r + 1, a, ha => by
    set E := (elimFirstStep r (a 0) (a 1)).1
    set Einv := (elimFirstStep r (a 0) (a 1)).2
    obtain ⟨hEEinv, hEinvE, hzero⟩ := elimFirstStep_spec r a
    let a' : Fin (r + 1) → ℤ := fun j ↦ Matrix.vecMul a E j.succ
    have ha'_prim : IsPrimitive a' := by
      intro d hd
      have hdiv_aE : ∀ k : Fin (r + 2), d ∣ Matrix.vecMul a E k := fun k ↦
        Fin.cases (by rw [hzero]; exact dvd_zero d) (fun j ↦ hd j) k
      refine ha d fun i ↦ ?_
      have hback : a = Matrix.vecMul (Matrix.vecMul a E) Einv := by
        rw [Matrix.vecMul_vecMul, hEEinv, Matrix.vecMul_one]
      rw [hback, Matrix.vecMul, dotProduct]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hdiv_aE k) (Einv k i)
    obtain ⟨hW1, hW2, hWa'⟩ := unimodularCompletion_spec a' ha'_prim
    simp only [unimodularCompletion, unimodularCompletionInv, unimodularCompletionPair]
      at hW1 hW2 hWa' ⊢
    set W' := (unimodularCompletionPair a').1
    set W'inv := (unimodularCompletionPair a').2
    refine ⟨?_, ?_, ?_⟩
    · calc (E * blockDiagOne W') * (blockDiagOne W'inv * Einv)
          = E * (blockDiagOne W' * blockDiagOne W'inv) * Einv := by simp [Matrix.mul_assoc]
        _ = E * blockDiagOne (W' * W'inv) * Einv := by rw [blockDiagOne_mul]
        _ = E * 1 * Einv := by rw [hW1, blockDiagOne_one]
        _ = 1 := by rw [Matrix.mul_one, hEEinv]
    · calc (blockDiagOne W'inv * Einv) * (E * blockDiagOne W')
          = blockDiagOne W'inv * (Einv * E) * blockDiagOne W' := by simp [Matrix.mul_assoc]
        _ = blockDiagOne W'inv * blockDiagOne W' := by rw [hEinvE, Matrix.mul_one]
        _ = blockDiagOne (W'inv * W') := blockDiagOne_mul _ _
        _ = 1 := by rw [hW2, blockDiagOne_one]
    · rw [← Matrix.vecMul_vecMul]
      ext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        simp [blockDiagOne, hzero]
      · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        simp only [blockDiagOne, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero,
          zero_add]
        have h1 : (∑ i : Fin (r + 1), Matrix.vecMul a E i.succ * W' i j') =
            Matrix.vecMul a' W' j' := rfl
        rw [h1, hWa']
        by_cases hj : j' = Fin.last r
        · subst hj
          have : (Fin.last r).succ = Fin.last (r + 1) := rfl
          simp [this]
        · have : j'.succ ≠ Fin.last (r + 1) := fun h ↦ hj (Fin.succ_injective _ h)
          simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne this]

/-- Existence of a unimodular completion `W ∈ GL_r(ℤ)` with `Matrix.vecMul a W = e_{r-1}` for any
`r ≥ 1` and primitive `a : Fin r → ℤ` (`main.tex:131, 802, 836`). -/
theorem exists_unimodular_completion {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℤ} (ha : IsPrimitive a) :
    ∃ W Winv : Matrix (Fin r) (Fin r) ℤ,
      W * Winv = 1 ∧ Winv * W = 1 ∧
      Matrix.vecMul a W = Pi.single ⟨r - 1, by omega⟩ 1 := by
  cases r with
  | zero => omega
  | succ m =>
    refine ⟨unimodularCompletion a, unimodularCompletionInv a, ?_⟩
    simpa [Fin.last] using unimodularCompletion_spec a ha

/-- Unimodular hyperplane slice parametrization `ψ_s(t) = W (t, s)ᵀ` (`main.tex:802, 840–842`). -/
def unimodularSliceMap {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (s : ℤ)
    (t : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  (W.map Int.cast).mulVec (Fin.snoc t (s : ℝ))

/-- Linear part `A_W ∈ ℝ^{(r+1) × r}` (the first `r` columns of `W`) of `unimodularSliceMap`. -/
def unimodularSliceMatrix {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) :
    Matrix (Fin (r + 1)) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (W i j.castSucc : ℝ)

/-- Left inverse `B_W ∈ ℝ^{r × (r+1)}` (the first `r` rows of `W⁻¹`) of `unimodularSliceMatrix`. -/
def unimodularSliceLeftInv {r : ℕ} (Winv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) :
    Matrix (Fin r) (Fin (r + 1)) ℝ :=
  Matrix.of fun j i ↦ (Winv j.castSucc i : ℝ)

/-- Affine offset `b_{W, s}` (column `last` of `W` scaled by `s`) of `unimodularSliceMap`. -/
def unimodularSliceOffset {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (s : ℤ) :
    Fin (r + 1) → ℝ :=
  fun i ↦ (W i (Fin.last r) : ℝ) * (s : ℝ)

/-- `unimodularSliceMap W s t = A_W t + b_{W, s}`. -/
theorem unimodularSliceMap_eq_affine {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (s : ℤ)
    (t : Fin r → ℝ) :
    unimodularSliceMap W s t =
      (unimodularSliceMatrix W).mulVec t + unimodularSliceOffset W s := by
  ext i
  simp only [unimodularSliceMap, unimodularSliceMatrix, unimodularSliceOffset, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.add_apply]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Left-inverse identity `B_W * A_W = 1` when `W⁻¹ * W = 1`. -/
theorem unimodularSliceLeftInv_mul {r : ℕ} {W Winv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ}
    (hinv : Winv * W = 1) :
    unimodularSliceLeftInv Winv * unimodularSliceMatrix W = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hZ : ∑ k : Fin (r + 1), Winv i.castSucc k * W k j.castSucc =
      if i.castSucc = j.castSucc then 1 else 0 := by
    have := congrFun (congrFun hinv i.castSucc) j.castSucc
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hcast : (∑ k : Fin (r + 1), (Winv i.castSucc k : ℝ) * (W k j.castSucc : ℝ)) =
      ((∑ k : Fin (r + 1), Winv i.castSucc k * W k j.castSucc : ℤ) : ℝ) := by
    push_cast; rfl
  simp only [unimodularSliceLeftInv, unimodularSliceMatrix, Matrix.of_apply]
  rw [hcast, hZ]
  by_cases hij : i = j
  · subst hij; simp
  · have : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
    simp [hij, this]

/-- Bijection between integer points `t ∈ ℤ^r` and integer points `z ∈ ℤ^{r+1}` on the slice
`aᵀ z = s` via `t ↦ W (t, s)ᵀ` (`main.tex:802, 835–855`). -/
theorem unimodularSliceMap_int_bijection {r : ℕ} {a : Fin (r + 1) → ℤ}
    {W Winv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ}
    (hW1 : W * Winv = 1)
    (hWa : Matrix.vecMul a W = Pi.single (Fin.last r) 1) (s : ℤ) :
    (∀ t : Fin r → ℤ,
      let z : Fin (r + 1) → ℤ := W.mulVec (Fin.snoc t s)
      (fun i ↦ (z i : ℝ)) = unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∧
        (∑ i, a i * z i) = s) ∧
    (∀ z : Fin (r + 1) → ℤ, (∑ i, a i * z i) = s →
      ∃ t : Fin r → ℤ, W.mulVec (Fin.snoc t s) = z) := by
  refine ⟨fun t ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    refine ⟨?_, ?_⟩
    · ext i
      simp only [unimodularSliceMap, Matrix.mulVec, dotProduct, Matrix.map_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    · have hdot : ∑ i, a i * (W.mulVec (Fin.snoc t s)) i =
          dotProduct (Matrix.vecMul a W) (Fin.snoc t s) :=
        Matrix.dotProduct_mulVec a W (Fin.snoc t s)
      rw [hdot, hWa, dotProduct]
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  · let u : Fin (r + 1) → ℤ := Winv.mulVec z
    have hWu : W.mulVec u = z := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hW1, Matrix.one_mulVec]
    have hu_last : u (Fin.last r) = s := by
      have hdot : dotProduct a z = dotProduct (Matrix.vecMul a W) u := by
        rw [← hWu, Matrix.dotProduct_mulVec]
      have hlhs : dotProduct a z = s := hz
      have hrhs : dotProduct (Matrix.vecMul a W) u = u (Fin.last r) := by
        rw [hWa, dotProduct, Finset.sum_eq_single (Fin.last r)]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    refine ⟨fun j ↦ u j.castSucc, ?_⟩
    have hsnoc : Fin.snoc (fun j : Fin r ↦ u j.castSucc) s = u := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [hu_last]
      · simp
    rw [hsnoc, hWu]

end Papers.arxiv_2608_00795
