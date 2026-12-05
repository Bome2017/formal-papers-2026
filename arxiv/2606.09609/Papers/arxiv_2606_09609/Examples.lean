module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.Defs

import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Concrete Examples, Exact Geometry, and Boundary-Claim Refutations

Formalizes the concrete examples from Section 3.3 (`Example 1`, `\label{ex:nonlinear}`) and
Section 6 (`\label{sec:numerics}`) of Huang, Li, and Wang (`arXiv:2606.09609`,
`PDVI.tex`) strictly inside `Papers.«arxiv-2606.09609»` under
standard Lean axioms.

## Main declarations

- `example1PDVI`, `example1G`, `example1PDVI_assCore`, `example1PDVI_interior_nonempty`,
  `example1PDVI_isNonsingular`, `example1PDVI_satisfiesArchimedean`: planar annular parametric
  VI system and verification of all regularity hypotheses.
- `example1_imageG_iff`: exact inequality characterization of `G(K)`.
- `example1_paramFeasibleSet_eq_univ`: unconditional proof that `𝒟 = ℝ²`.
- `example1_solSet_zero`: characterization of `𝒮(0, 0) = {(0, u₁) | 1 ≤ u₁² ≤ 4}`.
- `example1_solSet_finite_of_x0_ne_zero`, `example1_solSet_finite_of_ne_zero`: finiteness of
  `𝒮(x)` whenever `x₀ ≠ 0` or more generally `x ≠ ![0, 0]`.
- `example1_contRegion_eq_singleton`: proof that `𝒟_cont = {![0, 0]}`.
- `example1_bdry_claim_false`, `example1_bdryRegion_ne_compl_imageG`: witness
  `![1/8, 3/8] ∈ G(K) ∩ 𝒟_∂` refuting `𝒟_∂ = ℝ² \ G(K)`.
- `example1_int_claim_false`, `example1_intRegion_ne_interior_imageG_sdiff_zero`: witness
  `![2, 0] ∈ 𝒟_int \ interior (G(K))` refuting `𝒟_int = interior (G(K)) \ {(0, 0)}`.
- `cyberPhysicalPDVI`, `cyberPhysicalPDVI_assCore`, `cyberPhysicalPDVI_interior_nonempty`,
  `cyberPhysicalPDVI_isNonsingular`, `cyberPhysicalPDVI_satisfiesArchimedean`,
  `cyberPhysicalPDVI_interior_equilibria`: Section 6 cyber-physical PDVI model and exact
  interior equilibria at `x₀ = ![2, 1]`.

## Source correspondence

- `PDVI.tex:447-519` (`\label{ex:nonlinear}`): `example1PDVI`, `example1G`,
  `example1_imageG_iff`, `example1_paramFeasibleSet_eq_univ`, `example1_solSet_zero`,
  `example1_solSet_finite_of_x0_ne_zero`, `example1_solSet_finite_of_ne_zero`,
  `example1_contRegion_eq_singleton`.
- `PDVI.tex:503` (claimed `𝒟_∂ = ℝ² \ G(K)`): refuted by `example1_bdry_claim_false`.
- `PDVI.tex:505` (claimed `𝒟_int = interior (G(K)) \ {(0, 0)}`): refuted by
  `example1_int_claim_false`.
- `PDVI.tex:842-906` (`\label{sec:numerics}`): `cyberPhysicalPDVI` and
  `cyberPhysicalPDVI_interior_equilibria`.
-/

public section

namespace Papers.arxiv_2606_09609

open Filter MvPolynomial Set Topology
open scoped BigOperators

/-! ### 1. Shared Annular Constraint Geometry and VI Helpers -/

section AnnularHelpers

private lemma feasibleSet_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    P.feasibleSet = {u : Fin 2 → ℝ | 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4} := by
  ext u
  rw [PDVISystem.mem_feasibleSet_iff]
  simp only [Fin.forall_fin_two, PDVISystem.evalg_apply, hg0, hg1, map_sub, map_add, map_pow,
    map_one, map_ofNat, eval_X, sub_nonneg, mem_ofPred_eq]

private lemma interior_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    interior P.feasibleSet =
      {u : Fin 2 → ℝ | 1 < u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 < 4} := by
  rw [feasibleSet_annulus hg0 hg1]
  let U : Set (Fin 2 → ℝ) := {u | 1 < u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 < 4}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2) := by fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  refine Set.Subset.antisymm ?_ (interior_maximal (fun u hu ↦ ⟨hu.1.le, hu.2.le⟩) hU_open)
  intro u hu
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have huK : 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4 := interior_subset hu
  let t : ℝ := min (1 / 2) (r / (2 * (‖u‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr0 (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hball : ∀ s : ℝ, |s| ≤ t → (1 + s) • u ∈ interior {v : Fin 2 → ℝ |
      1 ≤ v 0 ^ 2 + v 1 ^ 2 ∧ v 0 ^ 2 + v 1 ^ 2 ≤ 4} := by
    intro s hs
    refine hr (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show (1 + s) • u - u = s • u by ext i; simp; ring, norm_smul,
      Real.norm_eq_abs]
    have hle : t ≤ r / (2 * (‖u‖ + 1)) := min_le_right _ _
    have hpos : (‖u‖ + 1 : ℝ) ≠ 0 := by positivity
    calc
      |s| * ‖u‖ ≤ (r / (2 * (‖u‖ + 1))) * (‖u‖ + 1) := by gcongr <;> linarith
      _ = r / 2 := by field_simp [hpos]
      _ < r := half_lt_self hr0
  refine ⟨lt_of_le_of_ne huK.1 fun h1 ↦ ?_, lt_of_le_of_ne huK.2 fun h4 ↦ ?_⟩
  · have hv := (interior_subset (hball (-t) (by rw [abs_neg, abs_of_pos ht0]))).1
    have hsq : ((1 + -t) • u) 0 ^ 2 + ((1 + -t) • u) 1 ^ 2 =
        (1 - t) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq, ← h1, mul_one] at hv
    nlinarith
  · have hv := (interior_subset (hball t (by rw [abs_of_pos ht0]))).2
    have hsq : ((1 + t) • u) 0 ^ 2 + ((1 + t) • u) 1 ^ 2 =
        (1 + t) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq, h4] at hv
    nlinarith

private lemma frontier_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    frontier P.feasibleSet =
      {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 = 1 ∨ u 0 ^ 2 + u 1 ^ 2 = 4} := by
  rw [frontier, P.isClosed_feasibleSet.closure_eq, interior_annulus hg0 hg1,
    feasibleSet_annulus hg0 hg1]
  ext u
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h4⟩, hnot⟩
    by_cases h1eq : u 0 ^ 2 + u 1 ^ 2 = 1
    · exact Or.inl h1eq
    · exact Or.inr (le_antisymm h4 (hnot (lt_of_le_of_ne h1 (Ne.symm h1eq))))
  · rintro (h1 | h4)
    · exact ⟨⟨h1.ge, by linarith⟩, fun hgt ↦ by linarith⟩
    · exact ⟨⟨by linarith, h4.le⟩, fun _ ↦ h4.ge⟩

private lemma interior_nonempty_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    (interior P.feasibleSet).Nonempty := by
  rw [interior_annulus hg0 hg1]
  exact ⟨![3 / 2, 0], by norm_num⟩

private lemma isNonsingular_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    P.IsNonsingular := by
  rw [PDVISystem.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hdisj : ¬ (MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g 0)) = 0 ∧
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g 1)) = 0) := by
    rintro ⟨h0, h1⟩
    simp only [hg0, hg1, map_sub, map_add, map_pow, map_one, map_ofNat, map_X, eval_X] at h0 h1
    have hthree : (3 : ℂ) = 0 := by linear_combination h0 + h1
    norm_num at hthree
  have hsingle : Subsingleton {k : Fin 2 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g k)) = 0} := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    fin_cases x <;> fin_cases y <;> try rfl
    · exact absurd ⟨hx, hy⟩ hdisj
    · exact absurd ⟨hy, hx⟩ hdisj
  have hcoord (j : Fin 2) :
      c idx * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (P.g idx.1))) = 0 := by
    have hcj := congr_fun hc j
    rw [Finset.sum_apply, Finset.sum_eq_single idx
      (fun k _ hki ↦ (hki (Subsingleton.elim k idx)).elim)
      (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)] at hcj
    simpa using hcj
  rcases idx with ⟨i, hi⟩
  have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hsq_ne : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    rcases hi01 with rfl | rfl <;>
      · simp only [hg0, hg1, map_sub, map_add, map_pow, map_one, map_ofNat, map_X, eval_X] at hi
        intro hz0; rw [hz0] at hi; norm_num at hi
  obtain ⟨j, hzj⟩ : ∃ j : Fin 2, z j ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hsq_ne (by simp [hnone 0, hnone 1])
  have hcj := hcoord j
  have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi01 with rfl | rfl
  · have hp : MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (P.g 0))) = 2 * z j := by
      rcases hj01 with rfl | rfl <;>
        · simp only [hg0, map_sub, map_add, map_pow, map_one, map_X]
          simp [Derivation.leibniz_pow]
    rw [hp] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right (mul_ne_zero two_ne_zero hzj)
  · have hp : MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (P.g 1))) = -(2 * z j) := by
      rcases hj01 with rfl | rfl <;>
        · simp only [hg1, map_sub, map_add, map_pow, map_ofNat, map_X]
          rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 4]; simp [Derivation.leibniz_pow]
    rw [hp] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hzj))

private lemma satisfiesAssCore_annulus {P : PDVISystem 2 2 2}
    (hg0 : P.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1) (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) :
    P.SatisfiesAssCore where
  nonempty := by rw [feasibleSet_annulus hg0 hg1]; exact ⟨![1, 0], by norm_num, by norm_num⟩
  compact := by
    rw [feasibleSet_annulus hg0 hg1]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-2 : ℝ) 2) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont : Continuous (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2) := by fun_prop
    refine hcomp.of_isClosed_subset
      ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)) ?_
    intro u ⟨_, hu2⟩ i _
    have hu0 : u 0 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_right (sq_nonneg (u 1))) hu2
    have hu1 : u 1 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_left (sq_nonneg (u 0))) hu2
    fin_cases i <;> exact abs_le_of_sq_le_sq' (by dsimp; nlinarith) (by norm_num)
  licq u _ := PDVISystem.IsNonsingular.hasLICQAt P (isNonsingular_annulus hg0 hg1) u

private lemma satisfiesArchimedean_annulus {P : PDVISystem 2 2 2}
    (hg1 : P.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2)) : P.SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  refine ⟨4, by norm_num, 0, ![0, 1], IsSumSq.zero, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> [exact IsSumSq.zero; exact IsSumSq.one]
  · simp [Fin.sum_univ_two, hg1, map_ofNat]

private lemma mem_solSet_of_evalF_eq_zero {P : PDVISystem 2 2 2} {x u : Fin 2 → ℝ}
    (hu : u ∈ P.feasibleSet) (hF : P.evalF x u = 0) : u ∈ P.solSet x := by
  rw [PDVISystem.mem_solSet_iff]
  exact ⟨hu, fun z _ ↦ by rw [hF]; simp⟩

private lemma evalF_eq_zero_of_mem_interior {P : PDVISystem 2 2 2} {x u : Fin 2 → ℝ}
    (hu : u ∈ P.solSet x) (hint : u ∈ interior P.feasibleSet) : P.evalF x u = 0 := by
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
  have hball : ∀ j : Fin 2, ∀ s : ℝ, |s| < r →
      (fun k : Fin 2 ↦ if k = j then u k + s else u k) ∈ P.feasibleSet := by
    intro j s hs
    refine interior_subset (hr (Metric.mem_ball.mpr ((dist_pi_lt_iff hr0).mpr fun k ↦ ?_)))
    by_cases hkj : k = j
    · subst hkj; simpa [Real.dist_eq] using hs
    · simpa [hkj] using hr0
  ext j
  have hv_le : ∀ s : ℝ, |s| < r → 0 ≤ P.evalF x u j * s := fun s hs ↦ by
    have hz := (P.mem_solSet_iff.mp hu).2 _ (hball j s hs)
    have hsum : (∑ k : Fin 2, P.evalF x u k *
        ((if k = j then u k + s else u k) - u k)) = P.evalF x u j * s := by
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [Fin.sum_univ_two]
    rwa [hsum] at hz
  have h1 := hv_le (r / 2) (by rw [abs_of_pos (half_pos hr0)]; linarith)
  have h2 := hv_le (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr0)]; linarith)
  change P.evalF x u j = 0; nlinarith

end AnnularHelpers

/-! ### 2. Example 1 (`ex:nonlinear`): System, Regularity, Image `G(K)`, and `𝒟 = ℝ²` -/

section Example1

/-- Planar annular parametric polynomial VI system. -/
noncomputable def example1PDVI : PDVISystem 2 2 2 where
  f := 0
  F := ![X (Sum.inr 0) ^ 3 - X (Sum.inl 0),
    X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1)]
  g := ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]

theorem example1PDVI_def :
    example1PDVI = ⟨0, ![X (Sum.inr 0) ^ 3 - X (Sum.inl 0),
      X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1)],
      ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]⟩ := by rfl

@[simp, grind =] theorem example1PDVI_f (i : Fin 2) : example1PDVI.f i = 0 := by rfl

@[simp, grind =]
theorem example1PDVI_F_zero : example1PDVI.F 0 = X (Sum.inr 0) ^ 3 - X (Sum.inl 0) := by rfl

@[simp, grind =]
theorem example1PDVI_F_one :
    example1PDVI.F 1 = X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1) := by rfl

@[simp, grind =]
theorem example1PDVI_g_zero : example1PDVI.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := by rfl

@[simp, grind =]
theorem example1PDVI_g_one : example1PDVI.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2) := by rfl

@[simp, grind =]
theorem example1PDVI_feasibleSet :
    example1PDVI.feasibleSet =
      {u : Fin 2 → ℝ | 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4} :=
  feasibleSet_annulus example1PDVI_g_zero example1PDVI_g_one

/-- The polynomial vector field `G(u) = (u₀³, u₀ u₁²)ᵀ` defining `F(x, u) = G(u) - x`. -/
def example1G (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0 ^ 3, u 0 * u 1 ^ 2]

theorem example1G_def : example1G = fun u : Fin 2 → ℝ ↦ ![u 0 ^ 3, u 0 * u 1 ^ 2] := by rfl
@[simp, grind =] theorem example1G_zero (u : Fin 2 → ℝ) : example1G u 0 = u 0 ^ 3 := by rfl
@[simp, grind =] theorem example1G_one (u : Fin 2 → ℝ) : example1G u 1 = u 0 * u 1 ^ 2 := by rfl

@[simp, grind =]
theorem example1PDVI_evalF (x u : Fin 2 → ℝ) : example1PDVI.evalF x u = example1G u - x := by
  ext j; fin_cases j <;> simp [PDVISystem.evalF_apply]

/-- Verification of core regularity (`SatisfiesAssCore`) for `example1PDVI`. -/
theorem example1PDVI_assCore : example1PDVI.SatisfiesAssCore :=
  satisfiesAssCore_annulus example1PDVI_g_zero example1PDVI_g_one

/-- The annular constraint set of `example1PDVI` has nonempty interior. -/
theorem example1PDVI_interior_nonempty : (interior example1PDVI.feasibleSet).Nonempty :=
  interior_nonempty_annulus example1PDVI_g_zero example1PDVI_g_one

/-- The annular constraint polynomials of `example1PDVI` are complex nonsingular. -/
theorem example1PDVI_isNonsingular : example1PDVI.IsNonsingular :=
  isNonsingular_annulus example1PDVI_g_zero example1PDVI_g_one

/-- The constraint tuple of `example1PDVI` satisfies the Archimedean condition. -/
theorem example1PDVI_satisfiesArchimedean : example1PDVI.SatisfiesArchimedean :=
  satisfiesArchimedean_annulus example1PDVI_g_one

private lemma rpow_three_one_third {r : ℝ} (hr : 0 ≤ r) : (r ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = r := by
  rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr]; norm_num

private lemma rpow_one_third_cube {r : ℝ} (hr : 0 ≤ r) : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
  rw [← Real.rpow_natCast (r ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hr]; norm_num

/-- Exact semialgebraic inequality characterization of the image `G(K)` for `example1PDVI`. -/
theorem example1_imageG_iff (x : Fin 2 → ℝ) :
    x ∈ example1G '' example1PDVI.feasibleSet ↔
      -8 ≤ x 0 ∧ x 0 ≤ 8 ∧ 0 ≤ x 0 * x 1 ∧
        (0 < x 0 → |x 0| ^ (1 / 3 : ℝ) - x 0 ≤ x 1 ∧
          x 1 ≤ 4 * |x 0| ^ (1 / 3 : ℝ) - x 0) ∧
        (x 0 < 0 → -4 * |x 0| ^ (1 / 3 : ℝ) - x 0 ≤ x 1 ∧
          x 1 ≤ -(|x 0| ^ (1 / 3 : ℝ)) - x 0) ∧
        (x 0 = 0 → x 1 = 0) := by
  constructor
  · rintro ⟨u, huK, rfl⟩
    rw [example1PDVI_feasibleSet] at huK
    rcases huK with ⟨hu1, hu4⟩
    have hu0sq : u 0 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_right (sq_nonneg (u 1))) hu4
    have hu0_ge : -2 ≤ u 0 := by nlinarith
    have hu0_le : u 0 ≤ 2 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [example1G_zero]; nlinarith [sq_nonneg (u 0 - 1)]
    · simp only [example1G_zero]; nlinarith [sq_nonneg (u 0 + 1)]
    · simp only [example1G_zero, example1G_one]
      have hsq : u 0 ^ 3 * (u 0 * u 1 ^ 2) = (u 0 ^ 2 * u 1) ^ 2 := by ring
      rw [hsq]; exact sq_nonneg _
    · intro hx0
      simp only [example1G_zero, example1G_one] at hx0 ⊢
      have hu0_pos : 0 < u 0 := by
        by_contra hle
        have hle0 : u 0 ≤ 0 := not_lt.mp hle
        have hnp : u 0 ^ 3 ≤ 0 := by nlinarith [sq_nonneg (u 0)]
        linarith
      rw [abs_of_pos hx0, rpow_three_one_third hu0_pos.le]
      constructor <;> nlinarith
    · intro hx0
      simp only [example1G_zero, example1G_one] at hx0 ⊢
      have hu0_neg : u 0 < 0 := by
        by_contra hge
        have hge0 : 0 ≤ u 0 := not_lt.mp hge
        have hnn : 0 ≤ u 0 ^ 3 := by nlinarith [sq_nonneg (u 0)]
        linarith
      rw [abs_of_neg hx0, show -(u 0 ^ 3) = (-u 0) ^ 3 by ring,
        rpow_three_one_third (neg_pos.mpr hu0_neg).le]
      constructor <;> nlinarith
    · intro hx0
      simp only [example1G_zero, example1G_one] at hx0 ⊢
      have hu0_zero : u 0 = 0 := by by_contra hne; exact pow_ne_zero 3 hne hx0
      simp [hu0_zero]
  · rintro ⟨_, _, hprod, hpos, hneg, hzero⟩
    rcases lt_trichotomy (x 0) 0 with hx_neg | hx_eq | hx_pos
    · obtain ⟨hl, hr⟩ := hneg hx_neg
      let r : ℝ := |x 0| ^ (1 / 3 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (abs_pos.mpr hx_neg.ne) _
      have hr_cube : r ^ 3 = -x 0 := by
        dsimp [r]; rw [rpow_one_third_cube (abs_nonneg _), abs_of_neg hx_neg]
      have hdiv_nn : 0 ≤ x 1 / (-r) :=
        div_nonneg_of_nonpos (by nlinarith) (neg_nonpos.mpr hr_pos.le)
      let u : Fin 2 → ℝ := ![-r, Real.sqrt (x 1 / (-r))]
      refine ⟨u, ?_, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · rw [example1PDVI_feasibleSet]
        have hmul : (-r) * (u 0 ^ 2 + u 1 ^ 2) = x 0 + x 1 := by
          simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.sq_sqrt hdiv_nn]
          field_simp [neg_ne_zero.mpr hr_pos.ne']
          linarith [hr_cube]
        constructor <;> nlinarith
      · simp only [example1G_zero, u, Matrix.cons_val_zero]
        rw [show (-r) ^ 3 = -(r ^ 3) by ring, hr_cube, neg_neg]
      · simp only [example1G_one, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt hdiv_nn]
        exact mul_div_cancel₀ _ (neg_ne_zero.mpr hr_pos.ne')
    · refine ⟨![0, 1], by rw [example1PDVI_feasibleSet]; norm_num,
        funext (Fin.forall_fin_two.mpr ⟨by simp [hx_eq], by simp [hzero hx_eq]⟩)⟩
    · obtain ⟨hl, hr⟩ := hpos hx_pos
      let r : ℝ := |x 0| ^ (1 / 3 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (abs_pos.mpr hx_pos.ne') _
      have hr_cube : r ^ 3 = x 0 := by
        dsimp [r]; rw [rpow_one_third_cube (abs_nonneg _), abs_of_pos hx_pos]
      have hdiv_nn : 0 ≤ x 1 / r := div_nonneg (by nlinarith) hr_pos.le
      let u : Fin 2 → ℝ := ![r, Real.sqrt (x 1 / r)]
      refine ⟨u, ?_, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · rw [example1PDVI_feasibleSet]
        have hmul : r * (u 0 ^ 2 + u 1 ^ 2) = x 0 + x 1 := by
          simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.sq_sqrt hdiv_nn]; field_simp [hr_pos.ne']; linarith [hr_cube]
        constructor <;> nlinarith
      · simp only [example1G_zero, u, Matrix.cons_val_zero]; exact hr_cube
      · simp only [example1G_one, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt hdiv_nn]; exact mul_div_cancel₀ _ hr_pos.ne'

private lemma example1_neg_mem_solSet_iff {x u : Fin 2 → ℝ} :
    -u ∈ example1PDVI.solSet (-x) ↔ u ∈ example1PDVI.solSet x := by
  rw [PDVISystem.mem_solSet_iff, PDVISystem.mem_solSet_iff]
  have hK : ∀ w : Fin 2 → ℝ, -w ∈ example1PDVI.feasibleSet ↔ w ∈ example1PDVI.feasibleSet :=
    fun w ↦ by simp only [example1PDVI_feasibleSet, mem_ofPred_eq, Pi.neg_apply, neg_sq]
  refine and_congr (hK u) ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hvi := h (-z) ((hK z).mpr hz)
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, Pi.neg_apply,
      example1G_zero, example1G_one] at hvi ⊢
    convert hvi using 1; ring
  · have hvi := h (-z) ((hK z).mpr hz)
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, Pi.neg_apply,
      example1G_zero, example1G_one] at hvi ⊢
    convert hvi using 1; ring

private lemma example1_outer_normal_sol {x u : Fin 2 → ℝ} {c : ℝ}
    (hu_norm : u 0 ^ 2 + u 1 ^ 2 = 4) (hc : 0 ≤ c)
    (h0 : u 0 ^ 3 - x 0 = -c * u 0) (h1 : u 0 * u 1 ^ 2 - x 1 = -c * u 1) :
    u ∈ example1PDVI.solSet x := by
  rw [PDVISystem.mem_solSet_iff]
  refine ⟨by rw [example1PDVI_feasibleSet]; constructor <;> linarith, fun z hz ↦ ?_⟩
  rw [example1PDVI_feasibleSet] at hz
  simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, example1G_zero, example1G_one]
  rw [h0, h1]
  have hcs : 0 ≤ u 0 ^ 2 + u 1 ^ 2 - (u 0 * z 0 + u 1 * z 1) := by
    nlinarith [sq_nonneg (u 0 - z 0), sq_nonneg (u 1 - z 1), hz.2]
  have hid : (-c * u 0) * (z 0 - u 0) + (-c * u 1) * (z 1 - u 1) =
      c * (u 0 ^ 2 + u 1 ^ 2 - (u 0 * z 0 + u 1 * z 1)) := by ring
  rw [hid]
  exact mul_nonneg hc hcs

private lemma example1_exists_sol_of_pos {x : Fin 2 → ℝ} (hx0 : 0 < x 0) :
    ∃ u : Fin 2 → ℝ, u ∈ example1PDVI.solSet x := by
  let b : ℝ := min 2 (x 0 ^ (1 / 3 : ℝ))
  have hr_pos : 0 < x 0 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hb_pos : 0 < b := lt_min (by norm_num) hr_pos
  have hb2 : b ≤ 2 := min_le_left _ _
  have hbr : b ≤ x 0 ^ (1 / 3 : ℝ) := min_le_right _ _
  let ε : ℝ := min (b / 2) (x 0 / (4 * (4 + |x 1|)))
  have hε_pos : 0 < ε := lt_min (half_pos hb_pos) (div_pos hx0 (by positivity))
  have hε_le_b2 : ε ≤ b / 2 := min_le_left _ _
  have hε_le_b : ε ≤ b := le_trans hε_le_b2 (by linarith)
  have hε_le_1 : ε ≤ 1 := by linarith
  have hε_cube : ε ^ 3 ≤ x 0 / 8 := by
    calc
      ε ^ 3 ≤ (x 0 ^ (1 / 3 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hε_pos.le (by linarith) 3
      _ = (x 0 ^ (1 / 3 : ℝ)) ^ 3 / 8 := by ring
      _ = x 0 / 8 := by rw [rpow_one_third_cube hx0.le]
  have hsqrt_ge : 1 ≤ Real.sqrt (4 - ε ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have htail_ge : (7 / 8 : ℝ) * x 0 ≤ (x 0 - ε ^ 3) * Real.sqrt (4 - ε ^ 2) := by
    have : (7 / 8 : ℝ) * x 0 ≤ x 0 - ε ^ 3 := by linarith
    nlinarith
  have hhead_bound : |ε ^ 2 * (4 - ε ^ 2) - x 1 * ε| ≤ x 0 / 4 := by
    have h4_ge : (0 : ℝ) ≤ 4 - ε ^ 2 := by nlinarith
    have hnn : 0 ≤ ε ^ 2 * (4 - ε ^ 2) := mul_nonneg (sq_nonneg ε) h4_ge
    have hsq1 : ε ^ 2 * (4 - ε ^ 2) ≤ 4 * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hsq2 : 4 * ε ^ 2 ≤ 4 * ε := by nlinarith
    have hsq : ε ^ 2 * (4 - ε ^ 2) ≤ 4 * ε := le_trans hsq1 hsq2
    have h1 : |ε ^ 2 * (4 - ε ^ 2) - x 1 * ε| ≤ (4 + |x 1|) * ε := by
      rw [abs_le]
      constructor <;> nlinarith [neg_abs_le (x 1), le_abs_self (x 1)]
    have hden : (0 : ℝ) < 4 + |x 1| := by positivity
    calc
      |ε ^ 2 * (4 - ε ^ 2) - x 1 * ε| ≤ (4 + |x 1|) * ε := h1
      _ ≤ (4 + |x 1|) * (x 0 / (4 * (4 + |x 1|))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = x 0 / 4 := by field_simp [hden.ne']
  let ψPos : ℝ → ℝ :=
    fun t ↦ t ^ 2 * (4 - t ^ 2) - x 1 * t + (x 0 - t ^ 3) * Real.sqrt (4 - t ^ 2)
  let ψNeg : ℝ → ℝ :=
    fun t ↦ t ^ 2 * (4 - t ^ 2) - x 1 * t - (x 0 - t ^ 3) * Real.sqrt (4 - t ^ 2)
  have hψPos_cont : ContinuousOn ψPos (Set.Icc ε b) := by fun_prop
  have hψNeg_cont : ContinuousOn ψNeg (Set.Icc ε b) := by fun_prop
  have hψPos_ε : 0 ≤ ψPos ε := by dsimp [ψPos]; linarith [(abs_le.mp hhead_bound).1]
  have hψNeg_ε : ψNeg ε ≤ 0 := by dsimp [ψNeg]; linarith [(abs_le.mp hhead_bound).2]
  have build_sol : ∀ (s : ℝ), s ^ 2 = 1 → ∀ u₀ ∈ Set.Icc ε b,
      u₀ ^ 2 * (4 - u₀ ^ 2) - x 1 * u₀ + s * ((x 0 - u₀ ^ 3) * Real.sqrt (4 - u₀ ^ 2)) = 0 →
      ∃ u : Fin 2 → ℝ, u ∈ example1PDVI.solSet x := by
    intro s hs_sq u₀ ⟨hu₀_ge, hu₀_le⟩ hzero
    have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hε_pos hu₀_ge
    have hu₀_cube : u₀ ^ 3 ≤ x 0 := by
      calc
        u₀ ^ 3 ≤ (x 0 ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hu₀_pos.le (le_trans hu₀_le hbr) 3
        _ = x 0 := rpow_one_third_cube hx0.le
    have h4sub : 0 ≤ 4 - u₀ ^ 2 := by nlinarith [le_trans hu₀_le hb2]
    let u₁ : ℝ := s * Real.sqrt (4 - u₀ ^ 2)
    let c : ℝ := (x 0 - u₀ ^ 3) / u₀
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hu₀_cube) hu₀_pos.le
    have hu1_sq : u₁ ^ 2 = 4 - u₀ ^ 2 := by
      dsimp [u₁]; rw [mul_pow, hs_sq, one_mul, Real.sq_sqrt h4sub]
    refine ⟨![u₀, u₁], example1_outer_normal_sol (by simp; linarith [hu1_sq]) hc ?_ ?_⟩
    · simp only [Matrix.cons_val_zero]; dsimp [c]; field_simp [hu₀_pos.ne']; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : u₀ * (u₀ * u₁ ^ 2 - x 1 + c * u₁) = 0 := by
        calc
          u₀ * (u₀ * u₁ ^ 2 - x 1 + ((x 0 - u₀ ^ 3) / u₀) * u₁)
              = u₀ ^ 2 * (4 - u₀ ^ 2) - x 1 * u₀ + (x 0 - u₀ ^ 3) * u₁ := by
                  rw [hu1_sq]; field_simp [hu₀_pos.ne']
          _ = u₀ ^ 2 * (4 - u₀ ^ 2) - x 1 * u₀ +
                s * ((x 0 - u₀ ^ 3) * Real.sqrt (4 - u₀ ^ 2)) := by dsimp [u₁]; ring
          _ = 0 := hzero
      linarith [(mul_eq_zero.mp hmul).resolve_left hu₀_pos.ne']
  have h8cube : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, rpow_three_one_third (by norm_num)]
  by_cases hgt : 8 < x 0
  · have hr_gt2 : 2 < x 0 ^ (1 / 3 : ℝ) := by
      rw [h8cube]; exact Real.rpow_lt_rpow (by norm_num) hgt (by norm_num)
    have hb_eq2 : b = 2 := min_eq_left hr_gt2.le
    by_cases hx1 : 0 ≤ x 1
    · have hψPos_b : ψPos b ≤ 0 := by
        rw [hb_eq2]; dsimp [ψPos]; rw [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num, Real.sqrt_zero]
        linarith
      obtain ⟨u₀, hu₀, hzero⟩ := intermediate_value_Icc' hε_le_b hψPos_cont ⟨hψPos_b, hψPos_ε⟩
      exact build_sol 1 (by norm_num) u₀ hu₀ (by simpa [ψPos] using hzero)
    · have hx1_neg : x 1 ≤ 0 := (not_le.mp hx1).le
      have hψNeg_b : 0 ≤ ψNeg b := by
        rw [hb_eq2]; dsimp [ψNeg]; rw [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num, Real.sqrt_zero]
        linarith
      obtain ⟨u₀, hu₀, hzero⟩ := intermediate_value_Icc hε_le_b hψNeg_cont ⟨hψNeg_ε, hψNeg_b⟩
      exact build_sol (-1) (by norm_num) u₀ hu₀ (by dsimp [ψNeg] at hzero; linarith)
  · have hb_eq_r : b = x 0 ^ (1 / 3 : ℝ) :=
      min_eq_right (by rw [h8cube]; exact Real.rpow_le_rpow hx0.le (not_lt.mp hgt) (by norm_num))
    have hb_cube : b ^ 3 = x 0 := by rw [hb_eq_r, rpow_one_third_cube hx0.le]
    by_cases hx1 : 4 * x 0 ^ (1 / 3 : ℝ) - x 0 ≤ x 1
    · have hψPos_b : ψPos b ≤ 0 := by
        dsimp [ψPos]; rw [hb_cube, sub_self, zero_mul, add_zero]
        rw [show b ^ 2 * (4 - b ^ 2) - x 1 * b = b * (4 * b - b ^ 3 - x 1) by ring,
          hb_cube, hb_eq_r]
        exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by linarith)
      obtain ⟨u₀, hu₀, hzero⟩ := intermediate_value_Icc' hε_le_b hψPos_cont ⟨hψPos_b, hψPos_ε⟩
      exact build_sol 1 (by norm_num) u₀ hu₀ (by simpa [ψPos] using hzero)
    · have hx1_lt : x 1 ≤ 4 * x 0 ^ (1 / 3 : ℝ) - x 0 := (not_le.mp hx1).le
      have hψNeg_b : 0 ≤ ψNeg b := by
        dsimp [ψNeg]; rw [hb_cube, sub_self, zero_mul, sub_zero]
        rw [show b ^ 2 * (4 - b ^ 2) - x 1 * b = b * (4 * b - b ^ 3 - x 1) by ring,
          hb_cube, hb_eq_r]
        exact mul_nonneg hr_pos.le (by linarith)
      obtain ⟨u₀, hu₀, hzero⟩ := intermediate_value_Icc hε_le_b hψNeg_cont ⟨hψNeg_ε, hψNeg_b⟩
      exact build_sol (-1) (by norm_num) u₀ hu₀ (by dsimp [ψNeg] at hzero; linarith)

/-- Every parameter `x ∈ ℝ²` admits a VI solution for `example1PDVI` (`𝒟 = ℝ²`). -/
theorem example1_paramFeasibleSet_eq_univ : example1PDVI.paramFeasibleSet = Set.univ := by
  ext x
  simp only [PDVISystem.mem_paramFeasibleSet_iff, Set.mem_univ, iff_true]
  rcases lt_trichotomy (x 0) 0 with hx_neg | hx_zero | hx_pos
  · obtain ⟨u, hu⟩ := example1_exists_sol_of_pos (show 0 < (-x) 0 by simp [hx_neg])
    exact ⟨-u, by simpa [neg_neg] using example1_neg_mem_solSet_iff.mpr hu⟩
  · suffices ∀ s : ℝ, s ^ 2 = 1 → 0 ≤ s * x 1 → ![0, s * 2] ∈ example1PDVI.solSet x by
      by_cases hx1 : 0 ≤ x 1
      · exact ⟨_, this 1 (by norm_num) (by linarith)⟩
      · exact ⟨_, this (-1) (by norm_num) (by nlinarith)⟩
    intro s hs hprod
    refine example1PDVI.mem_solSet_iff.mpr
      ⟨by rw [example1PDVI_feasibleSet]; simp [mul_pow, hs]; norm_num, fun z hz ↦ ?_⟩
    rw [example1PDVI_feasibleSet] at hz
    have hz1 : z 1 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_left (sq_nonneg (z 0))) hz.2
    have hsz : s * z 1 ≤ 2 := by
      nlinarith [sq_nonneg (s * z 1 - 2), show (s * z 1) ^ 2 = s ^ 2 * z 1 ^ 2 by ring]
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, example1G_zero,
      example1G_one, Matrix.cons_val_zero, Matrix.cons_val_one, hx_zero]
    nlinarith [hprod]
  · exact example1_exists_sol_of_pos hx_pos

/-- Exact continuum solution fiber at the origin for `example1PDVI`. -/
theorem example1_solSet_zero :
    example1PDVI.solSet ![0, 0] =
      {u : Fin 2 → ℝ | u 0 = 0 ∧ 1 ≤ u 1 ^ 2 ∧ u 1 ^ 2 ≤ 4} := by
  ext u
  rw [PDVISystem.mem_solSet_iff, example1PDVI_feasibleSet]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hu1, hu4⟩, hvi⟩
    have hzK : ![-u 0, u 1] ∈
        {w : Fin 2 → ℝ | 1 ≤ w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 ≤ 4} := by
      simpa [neg_sq] using And.intro hu1 hu4
    have htest := hvi ![-u 0, u 1] hzK
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, example1G_zero, example1G_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at htest
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0 ^ 2)])
    refine ⟨hu0, ?_, ?_⟩ <;> nlinarith [hu0]
  · rintro ⟨hu0, h1, h4⟩
    refine ⟨⟨by nlinarith [hu0], by nlinarith [hu0]⟩, fun z _ ↦ ?_⟩
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, example1G_zero, example1G_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu0, sub_zero]
    norm_num

/-! ### 3. Finite Solution Fibers and Boundary-Claim Refutations (`PDVI.tex:503, 505`) -/

section BoundaryRefutations

private lemma tangent_orthogonality_on_circle {x u : Fin 2 → ℝ} {rSq : ℝ}
    (hr1 : 1 ≤ rSq) (hr4 : rSq ≤ 4) (hcirc : u 0 ^ 2 + u 1 ^ 2 = rSq)
    (hu : u ∈ example1PDVI.solSet x) :
    (u 0 ^ 3 - x 0) * u 1 - (u 0 * u 1 ^ 2 - x 1) * u 0 = 0 := by
  let A : ℝ := (u 0 * u 1 ^ 2 - x 1) * u 0 - (u 0 ^ 3 - x 0) * u 1
  let B : ℝ := (u 0 ^ 3 - x 0) * u 0 + (u 0 * u 1 ^ 2 - x 1) * u 1
  have hvi_t : ∀ t : ℝ, 0 ≤ (2 * t / (1 + t ^ 2)) * (A - t * B) := by
    intro t
    let d : ℝ := 1 + t ^ 2
    have hd_pos : 0 < d := by positivity
    let z : Fin 2 → ℝ :=
      ![((1 - t ^ 2) * u 0 - 2 * t * u 1) / d, ((1 - t ^ 2) * u 1 + 2 * t * u 0) / d]
    have hz0 : z 0 = ((1 - t ^ 2) * u 0 - 2 * t * u 1) / d := rfl
    have hz1 : z 1 = ((1 - t ^ 2) * u 1 + 2 * t * u 0) / d := rfl
    have hnum : ((1 - t ^ 2) * u 0 - 2 * t * u 1) ^ 2 +
        ((1 - t ^ 2) * u 1 + 2 * t * u 0) ^ 2 = d ^ 2 * rSq := by
      calc
        ((1 - t ^ 2) * u 0 - 2 * t * u 1) ^ 2 + ((1 - t ^ 2) * u 1 + 2 * t * u 0) ^ 2
            = (1 + t ^ 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
        _ = d ^ 2 * rSq := by rw [hcirc]
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 = rSq := by
      rw [hz0, hz1, div_pow, div_pow, ← add_div, hnum,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hd_pos.ne')]
    have hzK : z ∈ example1PDVI.feasibleSet := by
      rw [example1PDVI_feasibleSet]; exact ⟨by linarith [hz_sq], by linarith [hz_sq]⟩
    have htest := (example1PDVI.mem_solSet_iff.mp hu).2 z hzK
    simp only [Fin.sum_univ_two, example1PDVI_evalF, Pi.sub_apply, example1G_zero,
      example1G_one] at htest
    have heq : (u 0 ^ 3 - x 0) * (z 0 - u 0) + (u 0 * u 1 ^ 2 - x 1) * (z 1 - u 1) =
        (2 * t / (1 + t ^ 2)) * (A - t * B) := by
      dsimp [z, d, A, B]; field_simp; ring
    rwa [heq] at htest
  have hA_nonneg : 0 ≤ A := by
    by_contra hlt
    have hA_neg : A < 0 := not_le.mp hlt
    let t : ℝ := (-A) / (2 * (|B| + 1))
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hA_neg) (by positivity)
    have hnonneg : 0 ≤ A - t * B :=
      nonneg_of_mul_nonneg_right (hvi_t t) (div_pos (by positivity) (by positivity))
    have hden : (0 : ℝ) < |B| + 1 := by positivity
    have h1 : t * (-B) ≤ t * |B| :=
      (abs_neg B ▸ mul_le_mul_of_nonneg_left (le_abs_self (-B)) ht_pos.le)
    have h2 : t * |B| ≤ t * (|B| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h3 : t * (|B| + 1) = (-A) / 2 := by dsimp [t]; field_simp [hden.ne']
    linarith
  have hA_nonpos : A ≤ 0 := by
    by_contra hgt
    have hA_pos : 0 < A := not_le.mp hgt
    let t : ℝ := -(A / (2 * (|B| + 1)))
    have ht_neg : t < 0 := neg_neg_of_pos (div_pos hA_pos (by positivity))
    have hfac_neg : 2 * t / (1 + t ^ 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hnonneg_prod := hvi_t t
    have hnonpos : A - t * B ≤ 0 := by nlinarith
    have hden : (0 : ℝ) < |B| + 1 := by positivity
    have h1 : (-t) * (-B) ≤ (-t) * |B| :=
      (abs_neg B ▸ mul_le_mul_of_nonneg_left (le_abs_self (-B)) (neg_pos.mpr ht_neg).le)
    have h2 : (-t) * |B| ≤ (-t) * (|B| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (neg_pos.mpr ht_neg).le
    have h3 : (-t) * (|B| + 1) = A / 2 := by dsimp [t]; field_simp [hden.ne']
    linarith
  have hA_zero : A = 0 := le_antisymm hA_nonpos hA_nonneg
  dsimp [A] at hA_zero; linarith

private noncomputable def circleRootPoly (x : Fin 2 → ℝ) (rSq : ℝ) : Polynomial ℝ :=
  ((Polynomial.X * (Polynomial.C rSq - Polynomial.X ^ 2) - Polynomial.C (x 1)) *
    Polynomial.X) ^ 2 -
    (Polynomial.C rSq - Polynomial.X ^ 2) * (Polynomial.X ^ 3 - Polynomial.C (x 0)) ^ 2

private lemma circleRootPoly_ne_zero (x : Fin 2 → ℝ) (rSq : ℝ) :
    circleRootPoly x rSq ≠ 0 := by
  intro hzero
  let a := x 0
  let b := x 1
  have hexpand : circleRootPoly x rSq =
      Polynomial.C 2 * Polynomial.X ^ 8 +
        Polynomial.C (-(3 * rSq)) * Polynomial.X ^ 6 +
        Polynomial.C (2 * (b - a)) * Polynomial.X ^ 5 +
        Polynomial.C (rSq ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (2 * rSq * (a - b)) * Polynomial.X ^ 3 +
        Polynomial.C (a ^ 2 + b ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (rSq * a ^ 2) := by
    simp only [circleRootPoly, map_neg, map_mul, map_sub, map_add, map_pow, map_ofNat]
    dsimp [a, b]; ring
  have hcoeff : (circleRootPoly x rSq).coeff 8 = 2 := by
    rw [hexpand]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  norm_num at hcoeff

private lemma finite_solSet_on_circle (x : Fin 2 → ℝ) {rSq : ℝ} (hr1 : 1 ≤ rSq) (hr4 : rSq ≤ 4) :
    {u : Fin 2 → ℝ | u ∈ example1PDVI.solSet x ∧ u 0 ^ 2 + u 1 ^ 2 = rSq}.Finite := by
  have hroots : {a : ℝ | (circleRootPoly x rSq).IsRoot a}.Finite :=
    Polynomial.finite_setOfPred_isRoot (circleRootPoly_ne_zero x rSq)
  have hfin : (⋃ a ∈ {a : ℝ | (circleRootPoly x rSq).IsRoot a},
      ({![a, Real.sqrt (rSq - a ^ 2)], ![a, -Real.sqrt (rSq - a ^ 2)]} :
        Set (Fin 2 → ℝ))).Finite :=
    hroots.biUnion fun a _ ↦ (Set.finite_singleton _).insert _
  refine hfin.subset fun u ⟨hu_sol, hcirc⟩ ↦ ?_
  have htan := tangent_orthogonality_on_circle hr1 hr4 hcirc hu_sol
  have hu1_sq : u 1 ^ 2 = rSq - u 0 ^ 2 := by linarith
  have heq : (u 0 ^ 3 - x 0) * u 1 = (u 0 * u 1 ^ 2 - x 1) * u 0 := by linarith
  have hpoly_eq : ((u 0 ^ 3 - x 0) * u 1) ^ 2 = ((u 0 * u 1 ^ 2 - x 1) * u 0) ^ 2 := by rw [heq]
  have heval : (circleRootPoly x rSq).IsRoot (u 0) := by
    rw [Polynomial.IsRoot.def]
    simp only [circleRootPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← hu1_sq]; linarith [hpoly_eq]
  have hsqrt_sq : (Real.sqrt (rSq - u 0 ^ 2)) ^ 2 = u 1 ^ 2 := by
    rw [Real.sq_sqrt (by linarith [sq_nonneg (u 1)]), hu1_sq]
  refine Set.mem_iUnion₂.mpr ⟨u 0, heval, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt_sq.symm with hpos | hneg
  · left; exact funext (Fin.forall_fin_two.mpr ⟨rfl, hpos⟩)
  · right; exact funext (Fin.forall_fin_two.mpr ⟨rfl, hneg⟩)

/-- Whenever `x₀ ≠ 0`, the VI solution set `example1PDVI.solSet x` is finite. -/
theorem example1_solSet_finite_of_x0_ne_zero {x : Fin 2 → ℝ} (hx0 : x 0 ≠ 0) :
    (example1PDVI.solSet x).Finite := by
  have hsub : example1PDVI.solSet x ⊆
      (example1PDVI.solSet x ∩ interior example1PDVI.feasibleSet) ∪
      {u : Fin 2 → ℝ | u ∈ example1PDVI.solSet x ∧ u 0 ^ 2 + u 1 ^ 2 = 1} ∪
      {u : Fin 2 → ℝ | u ∈ example1PDVI.solSet x ∧ u 0 ^ 2 + u 1 ^ 2 = 4} := by
    intro u hu
    by_cases hint : u ∈ interior example1PDVI.feasibleSet
    · exact Or.inl (Or.inl ⟨hu, hint⟩)
    · have hu_fr : u ∈ frontier example1PDVI.feasibleSet := by
        rw [frontier, example1PDVI.isClosed_feasibleSet.closure_eq]
        exact ⟨example1PDVI.solSet_subset_feasibleSet x hu, hint⟩
      rw [frontier_annulus example1PDVI_g_zero example1PDVI_g_one] at hu_fr
      rcases hu_fr with h1 | h4 <;> [exact Or.inl (Or.inr ⟨hu, h1⟩); exact Or.inr ⟨hu, h4⟩]
  refine Set.Finite.subset ((Set.Finite.union ?_
    (finite_solSet_on_circle x le_rfl (by norm_num))).union
    (finite_solSet_on_circle x (by norm_num) le_rfl)) hsub
  let p : Polynomial ℝ := Polynomial.X ^ 3 - Polynomial.C (x 0)
  have hp_ne : p ≠ 0 := by
    intro hzero
    have hcoeff : p.coeff 3 = 1 := by dsimp [p]; simp [Polynomial.coeff_X_pow]
    rw [hzero, Polynomial.coeff_zero] at hcoeff; norm_num at hcoeff
  have hfin_int : (⋃ a ∈ {a : ℝ | p.IsRoot a},
      ({![a, Real.sqrt (x 1 / a)], ![a, -Real.sqrt (x 1 / a)]} : Set (Fin 2 → ℝ))).Finite :=
    (Polynomial.finite_setOfPred_isRoot hp_ne).biUnion fun a _ ↦ (Set.finite_singleton _).insert _
  refine hfin_int.subset fun u ⟨hu_sol, hu_int⟩ ↦ ?_
  have hF0 := evalF_eq_zero_of_mem_interior hu_sol hu_int
  have hG : example1G u = x := sub_eq_zero.mp (by simpa [example1PDVI_evalF] using hF0)
  have hu0_cube : u 0 ^ 3 = x 0 := by simpa [example1G_zero] using congr_fun hG 0
  have hu0_mul : u 0 * u 1 ^ 2 = x 1 := by simpa [example1G_one] using congr_fun hG 1
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hx0 (by rw [← hu0_cube, h0]; norm_num)
  have hu1_sq : u 1 ^ 2 = x 1 / u 0 := eq_div_of_mul_eq hu0_ne (by linarith [hu0_mul])
  have heval : p.IsRoot (u 0) := by rw [Polynomial.IsRoot.def]; simp [p, hu0_cube]
  have hu1_eq : u 1 ^ 2 = Real.sqrt (x 1 / u 0) ^ 2 := by
    rw [hu1_sq, Real.sq_sqrt (by rw [← hu1_sq]; exact sq_nonneg (u 1))]
  refine Set.mem_iUnion₂.mpr ⟨u 0, heval, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu1_eq with hpos | hneg
  · left; exact funext (Fin.forall_fin_two.mpr ⟨rfl, hpos⟩)
  · right; exact funext (Fin.forall_fin_two.mpr ⟨rfl, hneg⟩)

/-- Whenever `x ≠ 0` (`x ≠ ![0, 0]`), the VI solution set `example1PDVI.solSet x` is finite. -/
theorem example1_solSet_finite_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ ![0, 0]) :
    (example1PDVI.solSet x).Finite := by
  by_cases hx0 : x 0 ≠ 0
  · exact example1_solSet_finite_of_x0_ne_zero hx0
  · push Not at hx0
    have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext (Fin.forall_fin_two.mpr ⟨hx0, h1⟩))
    have hsub : example1PDVI.solSet x ⊆
        {u : Fin 2 → ℝ | u ∈ example1PDVI.solSet x ∧ u 0 ^ 2 + u 1 ^ 2 = 1} ∪
        {u : Fin 2 → ℝ | u ∈ example1PDVI.solSet x ∧ u 0 ^ 2 + u 1 ^ 2 = 4} := by
      intro u hu
      by_cases hint : u ∈ interior example1PDVI.feasibleSet
      · have hF0 := evalF_eq_zero_of_mem_interior hu hint
        have hG : example1G u = x := sub_eq_zero.mp (by simpa [example1PDVI_evalF] using hF0)
        have hu0 : u 0 = 0 := by
          have h0 : u 0 ^ 3 = 0 := by simpa [example1G_zero, hx0] using congr_fun hG 0
          by_contra hne
          exact pow_ne_zero 3 hne h0
        have hu1 : x 1 = 0 := by simpa [example1G_one, hu0] using (congr_fun hG 1).symm
        exact absurd hu1 hx1
      · have hu_fr : u ∈ frontier example1PDVI.feasibleSet := by
          rw [frontier, example1PDVI.isClosed_feasibleSet.closure_eq]
          exact ⟨example1PDVI.solSet_subset_feasibleSet x hu, hint⟩
        rw [frontier_annulus example1PDVI_g_zero example1PDVI_g_one] at hu_fr
        rcases hu_fr with h1 | h4 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h4⟩]
    exact Set.Finite.subset
      ((finite_solSet_on_circle x le_rfl (by norm_num)).union
        (finite_solSet_on_circle x (by norm_num) le_rfl)) hsub

/-- Exact characterization of the continuum-solution region for `example1PDVI`:
`example1PDVI.contRegion = {![0, 0]}` (`PDVI.tex:509`). -/
theorem example1_contRegion_eq_singleton :
    example1PDVI.contRegion = {![0, 0]} := by
  ext x
  rw [PDVISystem.mem_contRegion_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hdim⟩
    by_contra hx
    have h01 : (1 : WithBot ℕ∞) ≤ 0 :=
      le_trans hdim
        (TauCeti.semialgebraicDim_le_zero_of_finite (example1_solSet_finite_of_ne_zero hx))
    norm_num at h01
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [example1_paramFeasibleSet_eq_univ]; exact Set.mem_univ _
    · have hr : (0 : ℝ) < 1 / 2 := by norm_num
      let X : Set (Fin 1 → ℝ) := Metric.ball (0 : Fin 1 → ℝ) (1 / 2)
      have : Nonempty ↥X := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
      let emb : ↥X → Fin 2 → ℝ := fun s ↦ ![0, 3 / 2 + s.1 0]
      have hemb_cont : Continuous emb := continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)
      have hemb : Topology.IsEmbedding emb :=
        Topology.IsEmbedding.of_comp hemb_cont
          (g := fun u : Fin 2 → ℝ ↦ (fun _ : Fin 1 ↦ u 1 - 3 / 2))
          (continuous_pi fun _ ↦ (continuous_apply 1).sub continuous_const) <| by
            convert (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : ↥X → _))
              using 1
            ext s i; fin_cases i; simp [emb]
      have hrange : Set.range emb ⊆ example1PDVI.solSet ![0, 0] := by
        rintro _ ⟨s, rfl⟩
        rw [example1_solSet_zero]
        have hs : |s.1 0| < 1 / 2 := by
          simpa [Real.dist_eq] using (dist_pi_lt_iff hr).mp s.2 0
        have hlo : 1 < 3 / 2 + s.1 0 := by linarith [(abs_lt.mp hs).1]
        have hhi : 3 / 2 + s.1 0 < 2 := by linarith [(abs_lt.mp hs).2]
        refine ⟨rfl, ?_, ?_⟩ <;> dsimp [emb] <;> nlinarith
      exact TauCeti.le_semialgebraicDim hemb hrange Metric.isOpen_ball.isOpenEmbedding_subtypeVal

private lemma not_mem_contRegion_of_x0_ne_zero {x : Fin 2 → ℝ} (hx0 : x 0 ≠ 0) :
    x ∉ example1PDVI.contRegion := fun hcont ↦ by
  have h01 : (1 : WithBot ℕ∞) ≤ 0 := le_trans (example1PDVI.mem_contRegion_iff.mp hcont).2
    (TauCeti.semialgebraicDim_le_zero_of_finite (example1_solSet_finite_of_x0_ne_zero hx0))
  norm_num at h01

/-- The point `(1/8, 3/8)` lies in `G(K) ∩ 𝒟_∂`, refuting `𝒟_∂ = ℝ² \ G(K)`. -/
theorem example1_bdry_claim_false :
    ![1 / 8, 3 / 8] ∈ example1G '' example1PDVI.feasibleSet ∩ example1PDVI.bdryRegion := by
  let x : Fin 2 → ℝ := ![1 / 8, 3 / 8]
  let u₀ : Fin 2 → ℝ := ![1 / 2, Real.sqrt (3 / 4)]
  have hu₀K : u₀ ∈ example1PDVI.feasibleSet := by
    rw [example1PDVI_feasibleSet]
    simp only [u₀, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hu₀G : example1G u₀ = x := by
    refine funext (Fin.forall_fin_two.mpr ⟨by simp [u₀, x]; norm_num, ?_⟩)
    simp only [example1G_one, u₀, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hu₀_sol : u₀ ∈ example1PDVI.solSet x :=
    mem_solSet_of_evalF_eq_zero hu₀K (by simp [example1PDVI_evalF, hu₀G])
  have hx_bdry_sub : example1PDVI.solSet x ⊆ frontier example1PDVI.feasibleSet := by
    intro u hu
    rw [frontier, example1PDVI.isClosed_feasibleSet.closure_eq]
    refine ⟨example1PDVI.solSet_subset_feasibleSet x hu, fun hu_int ↦ ?_⟩
    have hF0 := evalF_eq_zero_of_mem_interior hu hu_int
    have hG : example1G u = x := sub_eq_zero.mp (by simpa [example1PDVI_evalF] using hF0)
    have hu0_cube : u 0 ^ 3 = 1 / 8 := by simpa [example1G_zero, x] using congr_fun hG 0
    have hu0_mul : u 0 * u 1 ^ 2 = 3 / 8 := by simpa [example1G_one, x] using congr_fun hG 1
    have hfac : (u 0 - 1 / 2) * (u 0 ^ 2 + u 0 / 2 + 1 / 4) = 0 := by linarith [hu0_cube]
    have hpos_q : 0 < u 0 ^ 2 + u 0 / 2 + 1 / 4 := by nlinarith [sq_nonneg (u 0 + 1 / 4)]
    have hu0_eq : u 0 = 1 / 2 := by rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    rw [hu0_eq] at hu0_mul
    have hu1_sq : u 1 ^ 2 = 3 / 4 := by linarith
    have hu0_sq : u 0 ^ 2 = 1 / 4 := by rw [hu0_eq]; norm_num
    rw [interior_annulus example1PDVI_g_zero example1PDVI_g_one] at hu_int
    linarith [hu_int.1, hu0_sq, hu1_sq]
  exact ⟨⟨u₀, hu₀K, hu₀G⟩, example1PDVI.mem_bdryRegion_iff.mpr
    ⟨⟨example1PDVI.mem_paramFeasibleSet_iff.mpr ⟨u₀, hu₀_sol⟩,
      not_mem_contRegion_of_x0_ne_zero (by norm_num [x])⟩, hx_bdry_sub⟩⟩

/-- Direct set-inequality refutation of the claim `𝒟_∂ = ℝ² \ G(K)`. -/
theorem example1_bdryRegion_ne_compl_imageG :
    example1PDVI.bdryRegion ≠ (example1G '' example1PDVI.feasibleSet)ᶜ := by
  intro heq
  obtain ⟨himg, hbdry⟩ := example1_bdry_claim_false
  exact (heq ▸ hbdry : ![1 / 8, 3 / 8] ∈ (example1G '' example1PDVI.feasibleSet)ᶜ) himg

/-- The point `(2, 0)` lies in `𝒟_int \ interior (G(K))`, refuting
`𝒟_int = interior (G(K)) \ {(0, 0)}`. -/
theorem example1_int_claim_false :
    ![2, 0] ∈ example1PDVI.intRegion \ interior (example1G '' example1PDVI.feasibleSet) := by
  let x : Fin 2 → ℝ := ![2, 0]
  let u₀ : Fin 2 → ℝ := ![Real.rpow 2 (1 / 3), 0]
  have hu₀_gt1 : 1 < Real.rpow 2 (1 / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hu₀_cube : (Real.rpow 2 (1 / 3)) ^ 3 = 2 := rpow_one_third_cube (by norm_num)
  have hu₀_lt2 : Real.rpow 2 (1 / 3) < 2 := by
    by_contra hle
    have hge : 2 ≤ Real.rpow 2 (1 / 3) := not_lt.mp hle
    have ha2 : (4 : ℝ) ≤ (Real.rpow 2 (1 / 3)) ^ 2 := by nlinarith
    have ha3 : (8 : ℝ) ≤ (Real.rpow 2 (1 / 3)) ^ 3 := by nlinarith
    linarith
  have hu₀_int : u₀ ∈ interior example1PDVI.feasibleSet := by
    rw [interior_annulus example1PDVI_g_zero example1PDVI_g_one]
    simp only [u₀, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor <;> nlinarith
  have hu₀G : example1G u₀ = x := funext (Fin.forall_fin_two.mpr
    ⟨by simp only [example1G_zero, u₀, x, Matrix.cons_val_zero]; exact hu₀_cube,
      by simp [example1G_one, u₀, x]⟩)
  have hu₀_sol : u₀ ∈ example1PDVI.solSet x :=
    mem_solSet_of_evalF_eq_zero (interior_subset hu₀_int) (by simp [example1PDVI_evalF, hu₀G])
  have hx_int : x ∈ example1PDVI.intRegion := example1PDVI.mem_intRegion_iff.mpr
    ⟨⟨example1PDVI.mem_paramFeasibleSet_iff.mpr ⟨u₀, hu₀_sol⟩,
      not_mem_contRegion_of_x0_ne_zero (by norm_num [x])⟩, ⟨u₀, hu₀_sol, hu₀_int⟩⟩
  have hx_not_intG : x ∉ interior (example1G '' example1PDVI.feasibleSet) := by
    intro hx_in
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_in
    let y : Fin 2 → ℝ := ![2, -(r / 2)]
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr0]
      intro j
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [x, y] using hr0
      · simp [x, y, abs_of_pos hr0]; linarith
    have hprod := (example1_imageG_iff y).mp (interior_subset (hr hy_ball)) |>.2.2.1
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one] at hprod; linarith
  exact ⟨hx_int, hx_not_intG⟩

/-- Direct set-inequality refutation of the claim `𝒟_int = interior (G(K)) \ {(0, 0)}`. -/
theorem example1_intRegion_ne_interior_imageG_sdiff_zero :
    example1PDVI.intRegion ≠
      interior (example1G '' example1PDVI.feasibleSet) \ {(![0, 0] : Fin 2 → ℝ)} := by
  intro heq
  obtain ⟨hint, hnot⟩ := example1_int_claim_false
  exact hnot (heq ▸ hint : ![2, 0] ∈ interior (example1G '' example1PDVI.feasibleSet) \
    {(![0, 0] : Fin 2 → ℝ)}).1

end BoundaryRefutations

end Example1

/-! ### 4. Section 6 Cyber-Physical System (`sec:numerics`, `PDVI.tex:842-906`) -/

section CyberPhysical

/-- Cyber-physical PDVI system with annular actuator limits `1 ≤ ‖u‖² ≤ 4` and Duffing-type
state dynamics. -/
noncomputable def cyberPhysicalPDVI : PDVISystem 2 2 2 where
  f := ![X (Sum.inl 1) - X (Sum.inr 0) - 2,
    -C (1 / 10 : ℝ) * X (Sum.inl 1) - X (Sum.inl 0) -
      C (1 / 2 : ℝ) * X (Sum.inl 0) ^ 3 +
      C (4 / 5 : ℝ) * X (Sum.inr 0) * X (Sum.inl 1) +
      C (3 / 5 : ℝ) * X (Sum.inr 1) * X (Sum.inl 0)]
  F := ![X (Sum.inr 0) ^ 3 - X (Sum.inl 0),
    X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1)]
  g := ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]

theorem cyberPhysicalPDVI_def :
    cyberPhysicalPDVI = ⟨
      ![X (Sum.inl 1) - X (Sum.inr 0) - 2,
        -C (1 / 10 : ℝ) * X (Sum.inl 1) - X (Sum.inl 0) -
          C (1 / 2 : ℝ) * X (Sum.inl 0) ^ 3 +
          C (4 / 5 : ℝ) * X (Sum.inr 0) * X (Sum.inl 1) +
          C (3 / 5 : ℝ) * X (Sum.inr 1) * X (Sum.inl 0)],
      ![X (Sum.inr 0) ^ 3 - X (Sum.inl 0),
        X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1)],
      ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]⟩ := by
  rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_f_zero :
    cyberPhysicalPDVI.f 0 = X (Sum.inl 1) - X (Sum.inr 0) - 2 := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_f_one :
    cyberPhysicalPDVI.f 1 =
      -C (1 / 10 : ℝ) * X (Sum.inl 1) - X (Sum.inl 0) -
        C (1 / 2 : ℝ) * X (Sum.inl 0) ^ 3 +
        C (4 / 5 : ℝ) * X (Sum.inr 0) * X (Sum.inl 1) +
        C (3 / 5 : ℝ) * X (Sum.inr 1) * X (Sum.inl 0) := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_F_zero :
    cyberPhysicalPDVI.F 0 = X (Sum.inr 0) ^ 3 - X (Sum.inl 0) := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_F_one :
    cyberPhysicalPDVI.F 1 = X (Sum.inr 0) * X (Sum.inr 1) ^ 2 - X (Sum.inl 1) := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_g_zero : cyberPhysicalPDVI.g 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_g_one : cyberPhysicalPDVI.g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2) := by rfl

@[simp, grind =]
theorem cyberPhysicalPDVI_feasibleSet :
    cyberPhysicalPDVI.feasibleSet =
      {u : Fin 2 → ℝ | 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4} :=
  feasibleSet_annulus cyberPhysicalPDVI_g_zero cyberPhysicalPDVI_g_one

@[simp, grind =]
theorem cyberPhysicalPDVI_evalF (x u : Fin 2 → ℝ) :
    cyberPhysicalPDVI.evalF x u = example1G u - x := by
  ext j; fin_cases j <;> simp [PDVISystem.evalF_apply]

theorem cyberPhysicalPDVI_evalf_zero (x u : Fin 2 → ℝ) :
    cyberPhysicalPDVI.evalf x u 0 = x 1 - u 0 - 2 := by
  simp [PDVISystem.evalf_apply]

theorem cyberPhysicalPDVI_evalf_one (x u : Fin 2 → ℝ) :
    cyberPhysicalPDVI.evalf x u 1 =
      -(1 / 10 : ℝ) * x 1 - x 0 - (1 / 2 : ℝ) * x 0 ^ 3 +
        (4 / 5 : ℝ) * u 0 * x 1 + (3 / 5 : ℝ) * u 1 * x 0 := by
  simp [PDVISystem.evalf_apply]

theorem cyberPhysicalPDVI_solSet_eq (x : Fin 2 → ℝ) :
    cyberPhysicalPDVI.solSet x = example1PDVI.solSet x := by
  ext u; simp [PDVISystem.mem_solSet_iff]

/-- Verification of core regularity (`SatisfiesAssCore`) for `cyberPhysicalPDVI`. -/
theorem cyberPhysicalPDVI_assCore : cyberPhysicalPDVI.SatisfiesAssCore :=
  satisfiesAssCore_annulus cyberPhysicalPDVI_g_zero cyberPhysicalPDVI_g_one

/-- The annular constraint set of `cyberPhysicalPDVI` has nonempty interior. -/
theorem cyberPhysicalPDVI_interior_nonempty : (interior cyberPhysicalPDVI.feasibleSet).Nonempty :=
  interior_nonempty_annulus cyberPhysicalPDVI_g_zero cyberPhysicalPDVI_g_one

/-- The annular constraint polynomials of `cyberPhysicalPDVI` are complex nonsingular. -/
theorem cyberPhysicalPDVI_isNonsingular : cyberPhysicalPDVI.IsNonsingular :=
  isNonsingular_annulus cyberPhysicalPDVI_g_zero cyberPhysicalPDVI_g_one

/-- The constraint tuple of `cyberPhysicalPDVI` satisfies the Archimedean condition. -/
theorem cyberPhysicalPDVI_satisfiesArchimedean : cyberPhysicalPDVI.SatisfiesArchimedean :=
  satisfiesArchimedean_annulus cyberPhysicalPDVI_g_one

/-- At `(2, 1)`, the two symmetric interior points `(2^{1/3}, ± 2^{-1/6})` are exact interior VI
solutions for `cyberPhysicalPDVI`, whence `(2, 1) ∈ cyberPhysicalPDVI.paramFeasibleSet`. -/
theorem cyberPhysicalPDVI_interior_equilibria :
    ![Real.rpow 2 (1 / 3), Real.rpow 2 (-1 / 6)] ∈
      cyberPhysicalPDVI.solSet ![2, 1] ∩ interior cyberPhysicalPDVI.feasibleSet ∧
    ![Real.rpow 2 (1 / 3), -Real.rpow 2 (-1 / 6)] ∈
      cyberPhysicalPDVI.solSet ![2, 1] ∩ interior cyberPhysicalPDVI.feasibleSet ∧
    ![2, 1] ∈ cyberPhysicalPDVI.paramFeasibleSet := by
  let a : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let b : ℝ := (2 : ℝ) ^ (-1 / 6 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_gt1 : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ha_cube : a ^ 3 = 2 := rpow_one_third_cube (by norm_num)
  have ha_lt : a < 3 / 2 := lt_of_not_ge fun hge ↦ by
    have ha3 : (27 / 8 : ℝ) ≤ a ^ 3 := by nlinarith [sq_nonneg a]
    linarith
  have hb_sq : b ^ 2 = a⁻¹ := by
    dsimp [a, b]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 6 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    norm_num
  have ha_mul_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have ha_inv_lt1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_gt1
  have hsol : ∀ y : ℝ, y ^ 2 = a⁻¹ →
      ![a, y] ∈ cyberPhysicalPDVI.solSet ![2, 1] ∩ interior cyberPhysicalPDVI.feasibleSet := by
    intro y hy
    have hy_int : ![a, y] ∈ interior cyberPhysicalPDVI.feasibleSet := by
      rw [interior_annulus cyberPhysicalPDVI_g_zero cyberPhysicalPDVI_g_one]
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hy]
      constructor <;> nlinarith
    have hy_eval : cyberPhysicalPDVI.evalF ![2, 1] ![a, y] = 0 := by
      rw [cyberPhysicalPDVI_evalF, sub_eq_zero]
      exact funext (Fin.forall_fin_two.mpr
        ⟨by simp [example1G_zero, ha_cube], by simp [example1G_one, hy, ha_mul_inv]⟩)
    exact ⟨mem_solSet_of_evalF_eq_zero (interior_subset hy_int) hy_eval, hy_int⟩
  have hplus := hsol b hb_sq
  have hminus := hsol (-b) (by rw [neg_sq, hb_sq])
  change ![a, b] ∈ cyberPhysicalPDVI.solSet ![2, 1] ∩ interior cyberPhysicalPDVI.feasibleSet ∧
    ![a, -b] ∈ cyberPhysicalPDVI.solSet ![2, 1] ∩ interior cyberPhysicalPDVI.feasibleSet ∧
    ![2, 1] ∈ cyberPhysicalPDVI.paramFeasibleSet
  exact ⟨hplus, hminus, cyberPhysicalPDVI.mem_paramFeasibleSet_iff.mpr ⟨![a, b], hplus.1⟩⟩

end CyberPhysical

end Papers.arxiv_2606_09609
