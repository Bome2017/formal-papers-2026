module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.CircleMain

/-!
# Dual Quadrature Node Problem and Equivalence with Circle Sign Uncertainty

This module formalizes the dual `N`-point quadrature problem `(P4)` on `AddCircle (1 : ℝ)`, the
explicit `(N + 1)`-node OPUC/RKHS quadrature construction from zeros of `A_{N+1}(z; dμ)`, and the
equivalence theorem `ρ(μ, N) = Λ(μ, N + 1)` of Tolibjon Ismoilov, *Sharp sign uncertainty for
trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsCircleQuadNodes`: `N`-point quadrature node sets on
  `AddCircle (1 : ℝ)` with weights in `(0, 1]` exact on `IsRealTrigPoly (N - 1)`.
* `Papers.«arxiv-2606.02299».circleBestQuadRadius`: the dual extremal quadrature radius `Λ(μ, N)`
  from Problem `(P4)`.
* `Papers.«arxiv-2606.02299».circleQuadNodesOPUC`,
  `Papers.«arxiv-2606.02299».circleQuadWeightOPUC`,
  `Papers.«arxiv-2606.02299».isCircleQuadNodes_circleQuadNodesOPUC`: explicit `(N + 1)`-point
  OPUC/RKHS quadrature formula realizing minimal distance at least `circleFirstZeroRadius μ N`.
* `Papers.«arxiv-2606.02299».circleBestSignRadius_eq_circleBestQuadRadius`: Theorem
  `\ref{thm:equivalence-with-quadrature-problem}`, proving
  `circleBestSignRadius μ N = circleBestQuadRadius μ (N + 1)` for symmetric probability measures
  `μ` and `1 ≤ N`.

## Source correspondence

* Section 1.6.4 (`arXiv:2606.02299v1`, lines 492–516): `\eqref{eq:n-point-quadrature}`, Problem
  `\ref{prob:quadrature-formulas}` (`(P4)`), and Theorem
  `\ref{thm:equivalence-with-quadrature-problem}`.
* Section 4.3 (`arXiv:2606.02299v1`, lines 1087–1121): proof of Theorem
  `\ref{thm:equivalence-with-quadrature-problem}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set

/-! ### Quadrature Nodes and Extremal Quadrature Problem -/

/-- A finite proper subset `ξ ⊂neq AddCircle (1 : ℝ)` of cardinality `N` is an `N`-point
quadrature node set for `μ` if there exist weights `w : AddCircle (1 : ℝ) → ℝ` taking values in
`(0, 1]` on `ξ` such that `∫ x, f x ∂μ = ∑ z ∈ ξ, w z * f z` for every real trigonometric
polynomial `f` of degree at most `N - 1`. -/
def IsCircleQuadNodes (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (ξ : Finset (AddCircle (1 : ℝ))) : Prop :=
  ξ.card = N ∧ (ξ : Set (AddCircle (1 : ℝ))) ≠ Set.univ ∧
    ∃ w : AddCircle (1 : ℝ) → ℝ, (∀ z ∈ ξ, 0 < w z ∧ w z ≤ 1) ∧
      ∀ f : AddCircle (1 : ℝ) → ℝ, IsRealTrigPoly (N - 1) f →
        ∫ x, f x ∂μ = ∑ z ∈ ξ, w z * f z

/-- Definitional unfolding of `IsCircleQuadNodes`. -/
theorem isCircleQuadNodes_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (ξ : Finset (AddCircle (1 : ℝ))) :
    IsCircleQuadNodes μ N ξ =
      (ξ.card = N ∧ (ξ : Set (AddCircle (1 : ℝ))) ≠ Set.univ ∧
        ∃ w : AddCircle (1 : ℝ) → ℝ, (∀ z ∈ ξ, 0 < w z ∧ w z ≤ 1) ∧
          ∀ f : AddCircle (1 : ℝ) → ℝ, IsRealTrigPoly (N - 1) f →
            ∫ x, f x ∂μ = ∑ z ∈ ξ, w z * f z) := by
  unfold IsCircleQuadNodes; rfl

/-- Characterization of `IsCircleQuadNodes`. -/
theorem isCircleQuadNodes_iff {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {ξ : Finset (AddCircle (1 : ℝ))} :
    IsCircleQuadNodes μ N ξ ↔
      ξ.card = N ∧ (ξ : Set (AddCircle (1 : ℝ))) ≠ Set.univ ∧
        ∃ w : AddCircle (1 : ℝ) → ℝ, (∀ z ∈ ξ, 0 < w z ∧ w z ≤ 1) ∧
          ∀ f : AddCircle (1 : ℝ) → ℝ, IsRealTrigPoly (N - 1) f →
            ∫ x, f x ∂μ = ∑ z ∈ ξ, w z * f z := by
  unfold IsCircleQuadNodes; rfl

/-- An `N`-point quadrature node set has cardinality `N`. -/
theorem IsCircleQuadNodes.card_eq {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {ξ : Finset (AddCircle (1 : ℝ))} (hξ : IsCircleQuadNodes μ N ξ) : ξ.card = N :=
  (isCircleQuadNodes_iff.mp hξ).1

/-- When `1 ≤ N`, every `N`-point quadrature node set is nonempty. -/
theorem IsCircleQuadNodes.nonempty {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {ξ : Finset (AddCircle (1 : ℝ))} (hξ : IsCircleQuadNodes μ N ξ) (hN : 1 ≤ N) :
    ξ.Nonempty :=
  Finset.card_pos.mp (by rw [hξ.card_eq]; omega)

/-- The dual extremal quadrature radius `Λ(μ, N)`: the supremum over nonempty `N`-point quadrature
node sets `ξ` for `μ` of the minimal distance `min_{z ∈ ξ} ‖z‖` from `0`, defaulting to `0` when
no such node set exists. -/
def circleBestQuadRadius (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (ξ : Finset (AddCircle (1 : ℝ))) (h : ξ.Nonempty),
    IsCircleQuadNodes μ N ξ ∧ r = ξ.inf' h (fun z ↦ ‖z‖)}

/-- Definitional unfolding of `circleBestQuadRadius`. -/
theorem circleBestQuadRadius_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleBestQuadRadius μ N =
      sSup {r : ℝ | ∃ (ξ : Finset (AddCircle (1 : ℝ))) (h : ξ.Nonempty),
        IsCircleQuadNodes μ N ξ ∧ r = ξ.inf' h (fun z ↦ ‖z‖)} := by
  unfold circleBestQuadRadius; rfl

/-- The set of minimal node distances of `N`-point quadratures for `μ` is bounded above by `1 / 2`.
-/
theorem bddAbove_circleQuadRadiusSet (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    BddAbove {r : ℝ | ∃ (ξ : Finset (AddCircle (1 : ℝ))) (h : ξ.Nonempty),
      IsCircleQuadNodes μ N ξ ∧ r = ξ.inf' h (fun z ↦ ‖z‖)} := by
  refine ⟨1 / 2, ?_⟩
  rintro r ⟨ξ, hne, _, rfl⟩
  obtain ⟨z, hz⟩ := hne
  exact (Finset.inf'_le (fun z : AddCircle (1 : ℝ) ↦ ‖z‖) hz).trans (norm_le_half z)

/-- `circleBestQuadRadius μ N` is always nonnegative. -/
theorem circleBestQuadRadius_nonneg (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    0 ≤ circleBestQuadRadius μ N := by
  rw [circleBestQuadRadius_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨ξ, hne, _, rfl⟩
  exact Finset.le_inf' hne _ fun z _ ↦ norm_nonneg z

/-- `circleBestQuadRadius μ N` never exceeds `1 / 2`. -/
theorem circleBestQuadRadius_le_half (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleBestQuadRadius μ N ≤ 1 / 2 := by
  rw [circleBestQuadRadius_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨ξ, hne, _, rfl⟩
  obtain ⟨z, hz⟩ := hne
  exact (Finset.inf'_le (fun z : AddCircle (1 : ℝ) ↦ ‖z‖) hz).trans (norm_le_half z)

/-- Any nonempty `N`-point quadrature node set `ξ` bounds `circleBestQuadRadius μ N` from below by
its minimal node norm. -/
theorem le_circleBestQuadRadius {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {ξ : Finset (AddCircle (1 : ℝ))} (hξ : IsCircleQuadNodes μ N ξ) (h : ξ.Nonempty) :
    ξ.inf' h (fun z ↦ ‖z‖) ≤ circleBestQuadRadius μ N := by
  rw [circleBestQuadRadius_def]
  exact le_csSup (bddAbove_circleQuadRadiusSet μ N) ⟨ξ, h, hξ, rfl⟩

/-- Any nonnegative upper bound on the minimal node norm of all nonempty `N`-point quadrature node
sets bounds `circleBestQuadRadius μ N` from above. -/
theorem circleBestQuadRadius_le {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (ξ : Finset (AddCircle (1 : ℝ))) (hne : ξ.Nonempty),
      IsCircleQuadNodes μ N ξ → ξ.inf' hne (fun z ↦ ‖z‖) ≤ b) :
    circleBestQuadRadius μ N ≤ b := by
  rw [circleBestQuadRadius_def]
  refine Real.sSup_le ?_ hb
  rintro r ⟨ξ, hne, hξ, rfl⟩
  exact h ξ hne hξ

/-- When no `N`-point quadrature node set exists for `μ`, `circleBestQuadRadius μ N = 0`. -/
theorem circleBestQuadRadius_eq_zero_of_not_exists {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    (h : ¬ ∃ ξ, IsCircleQuadNodes μ N ξ) : circleBestQuadRadius μ N = 0 := by
  rw [circleBestQuadRadius_def]
  have hempty : {r : ℝ | ∃ (ξ : Finset (AddCircle (1 : ℝ))) (hne : ξ.Nonempty),
      IsCircleQuadNodes μ N ξ ∧ r = ξ.inf' hne (fun z ↦ ‖z‖)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ξ _ hξ _
    exact h ⟨ξ, hξ⟩
  rw [hempty, Real.sSup_empty]

/-- For `N = 0`, no nonempty `0`-point quadrature exists, so `circleBestQuadRadius μ 0 = 0`. -/
@[simp]
theorem circleBestQuadRadius_zero (μ : Measure (AddCircle (1 : ℝ))) :
    circleBestQuadRadius μ 0 = 0 := by
  rw [circleBestQuadRadius_def]
  have hempty : {r : ℝ | ∃ (ξ : Finset (AddCircle (1 : ℝ))) (hne : ξ.Nonempty),
      IsCircleQuadNodes μ 0 ξ ∧ r = ξ.inf' hne (fun z ↦ ‖z‖)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ξ hne hξ _
    have hpos : 0 < ξ.card := Finset.card_pos.mpr hne
    rw [hξ.card_eq] at hpos
    exact Nat.not_lt_zero 0 hpos
  rw [hempty, Real.sSup_empty]

/-! ### Explicit `(N + 1)`-Node OPUC / RKHS Quadrature -/

private lemma addCircle_coe_ne_univ (ξ : Finset (AddCircle (1 : ℝ))) :
    (ξ : Set (AddCircle (1 : ℝ))) ≠ Set.univ := by
  intro h
  have hinj : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨ha.1.le, by linarith [ha.2]⟩ ⟨hb.1.le, by linarith [hb.2]⟩).mp hab
  have hinf : (Set.univ : Set (AddCircle (1 : ℝ))).Infinite :=
    ((Set.Ioo_infinite zero_lt_one).image hinj).mono (Set.subset_univ _)
  rw [← h] at hinf
  exact hinf ξ.finite_toSet

/-- The `(N + 1)`-point OPUC/RKHS quadrature node set on `AddCircle (1 : ℝ)`, obtained by pulling
back the roots of `rkhsParaOrthog N (opucRKHSPoly (addCircleToCircleMeasure μ) N) (π / 2)`
(equivalently, the zeros of `opucAuxA (addCircleToCircleMeasure μ) (N + 1)`). -/
def circleQuadNodesOPUC (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    Finset (AddCircle (1 : ℝ)) :=
  (rkhsParaOrthog N (opucRKHSPoly (addCircleToCircleMeasure μ) N)
      (Real.pi / 2)).roots.toFinset.preimage
    (fun x : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne x : ℂ))
    ((Subtype.val_injective.comp homeomorphCircleOne.injective).injOn)

/-- Definitional unfolding of `circleQuadNodesOPUC`. -/
theorem circleQuadNodesOPUC_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleQuadNodesOPUC μ N =
      (rkhsParaOrthog N (opucRKHSPoly (addCircleToCircleMeasure μ) N)
          (Real.pi / 2)).roots.toFinset.preimage
        (fun x : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne x : ℂ))
        ((Subtype.val_injective.comp homeomorphCircleOne.injective).injOn) := by
  unfold circleQuadNodesOPUC; rfl

/-- Membership characterization for `circleQuadNodesOPUC`. -/
theorem mem_circleQuadNodesOPUC_iff {μ : Measure (AddCircle (1 : ℝ))} {N : ℕ}
    {x : AddCircle (1 : ℝ)} :
    x ∈ circleQuadNodesOPUC μ N ↔
      (homeomorphCircleOne x : ℂ) ∈
        (rkhsParaOrthog N (opucRKHSPoly (addCircleToCircleMeasure μ) N)
          (Real.pi / 2)).roots.toFinset := by
  rw [circleQuadNodesOPUC_def, Finset.mem_preimage]

/-- The OPUC/RKHS quadrature weight at `x : AddCircle (1 : ℝ)`, given by
`(rkhsKernel N (opucRKHSPoly (addCircleToCircleMeasure μ) N) z z).re⁻¹` for
`z = (homeomorphCircleOne x : ℂ)`. -/
def circleQuadWeightOPUC (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (x : AddCircle (1 : ℝ)) : ℝ :=
  (rkhsKernel N (opucRKHSPoly (addCircleToCircleMeasure μ) N)
    (homeomorphCircleOne x : ℂ) (homeomorphCircleOne x : ℂ)).re⁻¹

/-- Definitional unfolding of `circleQuadWeightOPUC`. -/
theorem circleQuadWeightOPUC_def (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ)
    (x : AddCircle (1 : ℝ)) :
    circleQuadWeightOPUC μ N x =
      (rkhsKernel N (opucRKHSPoly (addCircleToCircleMeasure μ) N)
        (homeomorphCircleOne x : ℂ) (homeomorphCircleOne x : ℂ)).re⁻¹ := by
  unfold circleQuadWeightOPUC; rfl

/-- When `((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`,
`circleQuadNodesOPUC μ N` has exact cardinality `N + 1`. -/
theorem circleQuadNodesOPUC_card {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ] {N : ℕ}
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    (circleQuadNodesOPUC μ N).card = N + 1 := by
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  let R := (rkhsParaOrthog N P (Real.pi / 2)).roots.toFinset
  have hcard_eq : (circleQuadNodesOPUC μ N).card = R.card := by
    refine Finset.card_bij (fun x _ ↦ (homeomorphCircleOne x : ℂ)) ?_ ?_ ?_
    · intro x hx
      exact mem_circleQuadNodesOPUC_iff.mp hx
    · intro a _ b _ hab
      exact homeomorphCircleOne.injective (Subtype.ext hab)
    · intro z hz
      have hz_root : (rkhsParaOrthog N P (Real.pi / 2)).eval z = 0 :=
        (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
          (Multiset.mem_toFinset.mp hz)
      have hz_norm : ‖z‖ = 1 := hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero hz_root
      refine ⟨homeomorphCircleOne.symm ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩, ?_, ?_⟩
      · rw [mem_circleQuadNodesOPUC_iff]
        have hcoe : (homeomorphCircleOne
            (homeomorphCircleOne.symm ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩) : ℂ) = z :=
          congrArg (fun c : Circle ↦ (c : ℂ)) (homeomorphCircleOne.apply_symm_apply _)
        rwa [hcoe]
      · exact congrArg (fun c : Circle ↦ (c : ℂ)) (homeomorphCircleOne.apply_symm_apply _)
  exact hcard_eq.trans (card_roots_toFinset_rkhsParaOrthog hP (Real.pi / 2))

/-- When `((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`,
`circleQuadNodesOPUC μ N` is nonempty. -/
theorem circleQuadNodesOPUC_nonempty {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    {N : ℕ} (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    (circleQuadNodesOPUC μ N).Nonempty :=
  Finset.card_pos.mp (by rw [circleQuadNodesOPUC_card hn]; exact Nat.succ_pos N)

/-- Every OPUC/RKHS quadrature weight `circleQuadWeightOPUC μ N x` is strictly positive when
`((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`. -/
theorem circleQuadWeightOPUC_pos {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ] {N : ℕ}
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    (x : AddCircle (1 : ℝ)) :
    0 < circleQuadWeightOPUC μ N x := by
  rw [circleQuadWeightOPUC_def]
  exact inv_pos.mpr
    ((isHermiteBiehlerPoly_opucRKHSPoly hn).rkhsKernel_diag_pos (homeomorphCircleOne x : ℂ))

/-- Exact `(N + 1)`-point quadrature identity over `circleQuadNodesOPUC μ N` with weights
`circleQuadWeightOPUC μ N` for all real trigonometric polynomials of degree at most `N`. -/
theorem integral_eq_sum_circleQuadNodesOPUC {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    {N : ℕ} (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {f : AddCircle (1 : ℝ) → ℝ} (hf : IsRealTrigPoly N f) :
    ∫ x, f x ∂μ =
      ∑ z ∈ circleQuadNodesOPUC μ N, circleQuadWeightOPUC μ N z * f z := by
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  let R := (rkhsParaOrthog N P (Real.pi / 2)).roots.toFinset
  let toNode : ∀ ξ : R, AddCircle (1 : ℝ) := fun ξ ↦
    homeomorphCircleOne.symm ⟨ξ.1, mem_sphere_zero_iff_norm.mpr
      (hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
        ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
          (Multiset.mem_toFinset.mp ξ.2)))⟩
  have hcoe : ∀ ξ : R, (homeomorphCircleOne (toNode ξ) : ℂ) = ξ.1 := fun ξ ↦
    congrArg (fun c : Circle ↦ (c : ℂ)) (homeomorphCircleOne.apply_symm_apply _)
  rw [trigPoly_quadrature_formula hn (Real.pi / 2) hf]
  refine Finset.sum_bij (fun ξ _ ↦ toNode ξ) ?_ ?_ ?_ ?_
  · intro ξ _
    rw [mem_circleQuadNodesOPUC_iff, hcoe ξ]
    exact ξ.2
  · intro a _ b _ hab
    have hval := congrArg (fun x : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne x : ℂ)) hab
    rw [hcoe a, hcoe b] at hval
    exact Subtype.ext hval
  · intro x hx
    have hx' : (homeomorphCircleOne x : ℂ) ∈ R := mem_circleQuadNodesOPUC_iff.mp hx
    refine ⟨⟨(homeomorphCircleOne x : ℂ), hx'⟩, Finset.mem_attach R _, ?_⟩
    apply homeomorphCircleOne.injective
    apply Subtype.ext
    exact hcoe ⟨(homeomorphCircleOne x : ℂ), hx'⟩
  · intro ξ _
    rw [circleQuadWeightOPUC_def, hcoe ξ, div_eq_inv_mul]

/-- For a probability measure `μ`, every node weight `circleQuadWeightOPUC μ N z` on
`circleQuadNodesOPUC μ N` is at most `1`. -/
theorem circleQuadWeightOPUC_le_one {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    {N : ℕ} (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {z : AddCircle (1 : ℝ)} (hz : z ∈ circleQuadNodesOPUC μ N) :
    circleQuadWeightOPUC μ N z ≤ 1 := by
  have hsum := integral_eq_sum_circleQuadNodesOPUC hn (IsRealTrigPoly.const N (1 : ℝ))
  have hint : ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂μ = 1 := by
    rw [integral_const]; simp
  rw [hint] at hsum
  have hsum1 : ∑ x ∈ circleQuadNodesOPUC μ N, circleQuadWeightOPUC μ N x = 1 := by
    simpa only [mul_one] using hsum.symm
  calc
    circleQuadWeightOPUC μ N z ≤ ∑ x ∈ circleQuadNodesOPUC μ N, circleQuadWeightOPUC μ N x :=
      Finset.single_le_sum (fun x _ ↦ (circleQuadWeightOPUC_pos hn x).le) hz
    _ = 1 := hsum1

/-- For a probability measure `μ` satisfying
`((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`,
`circleQuadNodesOPUC μ N` is an `(N + 1)`-point quadrature node set for `μ`. -/
theorem isCircleQuadNodes_circleQuadNodesOPUC {μ : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure μ] {N : ℕ}
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    IsCircleQuadNodes μ (N + 1) (circleQuadNodesOPUC μ N) := by
  rw [isCircleQuadNodes_iff]
  refine ⟨circleQuadNodesOPUC_card hn, addCircle_coe_ne_univ _,
    circleQuadWeightOPUC μ N, fun z hz ↦ ⟨circleQuadWeightOPUC_pos hn z,
      circleQuadWeightOPUC_le_one hn hz⟩,
    fun f hf ↦ integral_eq_sum_circleQuadNodesOPUC hn (by simpa using hf)⟩

/-- For a symmetric finite measure `μ` with `1 ≤ N` and
`((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`, every node of
`circleQuadNodesOPUC μ N` has norm at least `circleFirstZeroRadius μ N`. -/
theorem circleFirstZeroRadius_le_norm_of_mem_circleQuadNodesOPUC
    {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ)
    {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    {z : AddCircle (1 : ℝ)} (hz : z ∈ circleQuadNodesOPUC μ N) :
    circleFirstZeroRadius μ N ≤ ‖z‖ := by
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν N
  have hP : IsHermiteBiehlerPoly N P := isHermiteBiehlerPoly_opucRKHSPoly hn
  have hz_root : (rkhsParaOrthog N P (Real.pi / 2)).eval (homeomorphCircleOne z : ℂ) = 0 :=
    (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
      (Multiset.mem_toFinset.mp (mem_circleQuadNodesOPUC_iff.mp hz))
  have hA_zero : (opucAuxA ν (N + 1)).eval (homeomorphCircleOne z : ℂ) = 0 :=
    (opucAuxA_eval_eq_zero_iff hn (homeomorphCircleOne z : ℂ)).mpr hz_root
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) z : ℝ)
  have ht_coe : (t : AddCircle (1 : ℝ)) = z :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
  have ht_mem : t ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) z).2
  have hnorm_z : ‖z‖ = |t| := by
    rw [← ht_coe]
    exact norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨ht_mem.1.le, by linarith [ht_mem.2]⟩)
  have hce : (homeomorphCircleOne z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * t) := by
    rw [← ht_coe, homeomorphCircleOne_apply, coe_toCircle_coe_eq_exp]
  rw [hce] at hA_zero
  obtain ⟨_, _, _, _, hno_zero⟩ := circleFirstZeroRadius_spec hμ hN hn
  by_contra! hlt
  rw [hnorm_z] at hlt
  exact hno_zero t (abs_lt.mp hlt) hA_zero

/-- The minimal node norm on `circleQuadNodesOPUC μ N` is at least `circleFirstZeroRadius μ N`. -/
theorem circleFirstZeroRadius_le_inf'_circleQuadNodesOPUC
    {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ] (hμ : IsSymmetricCircleMeasure μ)
    {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    circleFirstZeroRadius μ N ≤
      (circleQuadNodesOPUC μ N).inf' (circleQuadNodesOPUC_nonempty hn) (fun z ↦ ‖z‖) :=
  Finset.le_inf' (circleQuadNodesOPUC_nonempty hn) _ fun _ hz ↦
    circleFirstZeroRadius_le_norm_of_mem_circleQuadNodesOPUC hμ hN hn hz

/-! ### Equivalence Between Sign Uncertainty `(P1)` and Quadrature `(P4)` -/

/-- When `#supp(μ) ≤ N < ∞`, no `(N + 1)`-point quadrature node set exists for `μ`. -/
theorem not_exists_isCircleQuadNodes_of_encard_le {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] {N : ℕ}
    (hfin : (addCircleToCircleMeasure μ).support.encard ≤ (N : ℕ∞)) :
    ¬ ∃ ξ, IsCircleQuadNodes μ (N + 1) ξ := by
  rintro ⟨ξ, hξ⟩
  let ν := addCircleToCircleMeasure μ
  have hsupp_fin : ν.support.Finite :=
    Set.encard_lt_top_iff.mp (hfin.trans_lt (ENat.natCast_lt_top N))
  let S : Finset Circle := hsupp_fin.toFinset
  have hS_card : S.card ≤ N := Nat.cast_le.mp <| by
    rw [← Set.encard_coe_eq_coe_finsetCard S, hsupp_fin.coe_toFinset]; exact hfin
  let Q : ℂ[X] := ∏ z ∈ S, (X - C (z : ℂ))
  have hQ_ne : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hQ_deg : Q.natDegree ≤ N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C _]
    simpa using hS_card
  let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ ‖Q.eval (homeomorphCircleOne x : ℂ)‖ ^ 2
  have hf_trig : IsRealTrigPoly N f := (isRealTrigPoly_norm_sq_eval Q).mono hQ_deg
  obtain ⟨hξ_card, _, w, hw, hquad⟩ := isCircleQuadNodes_iff.mp hξ
  have hsum0 : ∑ z ∈ ξ, w z * f z = 0 := by
    have hq := hquad f (by simpa using hf_trig)
    have hint := integral_norm_sq_prod_support_eq_zero hsupp_fin
    change ∫ x, f x ∂μ = 0 at hint
    rw [hint] at hq
    exact hq.symm
  have hfz : ∀ z ∈ ξ, Q.eval (homeomorphCircleOne z : ℂ) = 0 := by
    intro z hz
    have hwz : w z * f z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        mul_nonneg (hw x hx).1.le (sq_nonneg _)).mp hsum0 z hz
    have hfz0 : f z = 0 := (mul_eq_zero.mp hwz).resolve_left (hw z hz).1.ne'
    dsimp only [f] at hfz0
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hfz0)
  let Z : Finset ℂ := ξ.image (fun z : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne z : ℂ))
  have hZ_card : Z.card = N + 1 := by
    have hinj : Function.Injective (fun z : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne z : ℂ)) :=
      Subtype.val_injective.comp homeomorphCircleOne.injective
    rw [Finset.card_image_of_injective _ hinj, hξ_card]
  have hZ_sub : Z ⊆ Q.roots.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hfz z hz))
  have hle : N + 1 ≤ N :=
    hZ_card.symm.trans_le
      ((Finset.card_le_card hZ_sub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg)))
  omega

/-- When `#supp(μ) ≤ N < ∞`, `circleBestQuadRadius μ (N + 1) = 0`. -/
theorem circleBestQuadRadius_eq_zero_of_encard_le {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] {N : ℕ}
    (hfin : (addCircleToCircleMeasure μ).support.encard ≤ (N : ℕ∞)) :
    circleBestQuadRadius μ (N + 1) = 0 :=
  circleBestQuadRadius_eq_zero_of_not_exists (not_exists_isCircleQuadNodes_of_encard_le hfin)

private lemma isCoprime_X_sub_C_sq_sq' {a b : ℂ} (hab : a ≠ b) :
    IsCoprime ((X - C a) ^ 2) ((X - C b) ^ 2) :=
  (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow (m := 2) (n := 2)

/-- Every nonempty `(N + 1)`-point quadrature node set `ξ` for `μ` has minimal node norm at most
`circleBestSignRadius μ N`. -/
theorem inf'_le_circleBestSignRadius_of_isCircleQuadNodes {μ : Measure (AddCircle (1 : ℝ))}
    {N : ℕ} {ξ : Finset (AddCircle (1 : ℝ))} (hξ : IsCircleQuadNodes μ (N + 1) ξ)
    (hne : ξ.Nonempty) :
    ξ.inf' hne (fun z ↦ ‖z‖) ≤ circleBestSignRadius μ N := by
  rw [le_circleBestSignRadius_iff]
  intro f hf hf_ne
  by_contra! hlt
  obtain ⟨hξ_card, _, w, hw, hquad⟩ := isCircleQuadNodes_iff.mp hξ
  have hf_nonneg : ∀ z ∈ ξ, 0 ≤ f z := fun z hz ↦
    nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
      (by simpa [dist_zero_left] using hlt.trans_le (Finset.inf'_le (fun z ↦ ‖z‖) hz))
  have hsum_nonneg : 0 ≤ ∑ z ∈ ξ, w z * f z :=
    Finset.sum_nonneg fun z hz ↦ mul_nonneg (hw z hz).1.le (hf_nonneg z hz)
  have hsum0 : ∑ z ∈ ξ, w z * f z = 0 := by
    have hq := hquad f (by simpa using hf.1)
    linarith [hf.2.2]
  have hfz : ∀ z ∈ ξ, f z = 0 := fun z hz ↦ by
    have hwz : w z * f z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        mul_nonneg (hw x hx).1.le (hf_nonneg x hx)).mp hsum0 z hz
    exact (mul_eq_zero.mp hwz).resolve_left (hw z hz).1.ne'
  obtain ⟨W, hW_deg, hW⟩ := hf.1.exists_polynomial_lift
  have hW_ne : W ≠ 0 := by
    intro hW0; apply hf_ne; ext x
    have hx := hW x; rw [hW0, eval_zero, mul_eq_zero] at hx
    rcases hx with hpow | hfx
    · exfalso
      have hn1 : ‖(AddCircle.toCircle x : ℂ) ^ N‖ = 1 := by simp [Circle.norm_coe]
      rw [hpow, norm_zero] at hn1; exact zero_ne_one hn1
    · exact Complex.ofReal_eq_zero.mp hfx
  have hdvd : ∀ z ∈ ξ, (X - C (homeomorphCircleOne z : ℂ)) ^ 2 ∣ W := by
    intro z hz
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hev_nonneg : ∀ᶠ t : ℝ in nhds t₀, 0 ≤ f (t : AddCircle (1 : ℝ)) := by
      let U : Set ℝ := {t : ℝ | lastSignChangeRadius 0 f < ‖(t : AddCircle (1 : ℝ))‖}
      have hopen : IsOpen U :=
        isOpen_lt continuous_const (continuous_norm.comp (AddCircle.continuous_mk' 1))
      have hmem : t₀ ∈ U := show lastSignChangeRadius 0 f < ‖(t₀ : AddCircle (1 : ℝ))‖ from
        hlt.trans_le (Finset.inf'_le (fun z ↦ ‖z‖) hz)
      exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun t ht ↦
        nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle f)
          (by
            simpa [dist_zero_left] using
              (show lastSignChangeRadius 0 f < ‖(t : AddCircle (1 : ℝ))‖ from ht))
    have hd := dvd_sq_polynomial_lift_of_eventually_nonneg hf.1
      (fun x ↦ by simpa [homeomorphCircleOne_apply] using hW x) (hfz _ hz) hev_nonneg
    have hexp : Complex.exp (2 * Real.pi * Complex.I * t₀) =
        (homeomorphCircleOne (t₀ : AddCircle (1 : ℝ)) : ℂ) := by
      rw [homeomorphCircleOne_apply, coe_toCircle_coe_eq_exp]
    rwa [hexp] at hd
  let Z : Finset ℂ := ξ.image (fun z : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne z : ℂ))
  have hZ_card : Z.card = N + 1 := by
    have hinj : Function.Injective (fun z : AddCircle (1 : ℝ) ↦ (homeomorphCircleOne z : ℂ)) :=
      Subtype.val_injective.comp homeomorphCircleOne.injective
    rw [Finset.card_image_of_injective _ hinj, hξ_card]
  have hZ_dvd : ∀ ζ ∈ Z, (X - C ζ) ^ 2 ∣ W := fun ζ hζ ↦ by
    rcases Finset.mem_image.mp hζ with ⟨z, hz, rfl⟩
    exact hdvd z hz
  have hprod_dvd : (∏ ζ ∈ Z, (X - C ζ) ^ 2) ∣ W :=
    Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ isCoprime_X_sub_C_sq_sq' hab) hZ_dvd
  have hprod_deg : (∏ ζ ∈ Z, (X - C ζ) ^ 2).natDegree = 2 * (N + 1) := by
    have hmonic : ∀ ζ ∈ Z, ((X - C ζ) ^ 2).Monic := fun ζ _ ↦ (Polynomial.monic_X_sub_C ζ).pow 2
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    have hsq_deg : ∀ ζ : ℂ, ((X - C ζ) ^ 2).natDegree = 2 := fun ζ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hsq_deg, Finset.sum_const, smul_eq_mul, hZ_card]
    ring
  have hdeg_le : 2 * (N + 1) ≤ W.natDegree :=
    hprod_deg ▸ Polynomial.natDegree_le_of_dvd hprod_dvd hW_ne
  omega

/-- General upper bound `circleBestQuadRadius μ (N + 1) ≤ circleBestSignRadius μ N`. -/
theorem circleBestQuadRadius_le_circleBestSignRadius (μ : Measure (AddCircle (1 : ℝ))) (N : ℕ) :
    circleBestQuadRadius μ (N + 1) ≤ circleBestSignRadius μ N :=
  circleBestQuadRadius_le (circleBestSignRadius_nonneg μ N) fun _ hne hξ ↦
    inf'_le_circleBestSignRadius_of_isCircleQuadNodes hξ hne

/-- **Equivalence with the dual quadrature problem**: for every symmetric Borel probability
measure `μ` on `AddCircle (1 : ℝ)` and every `N ≥ 1`,
`circleBestSignRadius μ N = circleBestQuadRadius μ (N + 1)`. -/
theorem circleBestSignRadius_eq_circleBestQuadRadius {μ : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N) :
    circleBestSignRadius μ N = circleBestQuadRadius μ (N + 1) := by
  rcases le_or_gt (addCircleToCircleMeasure μ).support.encard (N : ℕ∞) with hle | hlt
  · rw [circleBestSignRadius_eq_zero_of_encard_le hle,
      circleBestQuadRadius_eq_zero_of_encard_le hle]
  · have hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard := by
      push_cast; exact Order.add_one_le_of_lt hlt
    refine le_antisymm ?_ (circleBestQuadRadius_le_circleBestSignRadius μ N)
    calc
      circleBestSignRadius μ N = circleFirstZeroRadius μ N :=
        circleBestSignRadius_eq_circleFirstZeroRadius hμ hN hn
      _ ≤ (circleQuadNodesOPUC μ N).inf' (circleQuadNodesOPUC_nonempty hn) (fun z ↦ ‖z‖) :=
        circleFirstZeroRadius_le_inf'_circleQuadNodesOPUC hμ hN hn
      _ ≤ circleBestQuadRadius μ (N + 1) :=
        le_circleBestQuadRadius (isCircleQuadNodes_circleQuadNodesOPUC hn)
          (circleQuadNodesOPUC_nonempty hn)

/-- Under `IsSymmetricCircleMeasure μ`, `1 ≤ N`, and
`((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard`, the OPUC/RKHS quadrature
node set `circleQuadNodesOPUC μ N` attains the optimal minimal norm `circleFirstZeroRadius μ N`.
-/
theorem inf'_circleQuadNodesOPUC_eq_circleFirstZeroRadius {μ : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    (circleQuadNodesOPUC μ N).inf' (circleQuadNodesOPUC_nonempty hn) (fun z ↦ ‖z‖) =
      circleFirstZeroRadius μ N := by
  refine le_antisymm ?_ (circleFirstZeroRadius_le_inf'_circleQuadNodesOPUC hμ hN hn)
  calc
    (circleQuadNodesOPUC μ N).inf' (circleQuadNodesOPUC_nonempty hn) (fun z ↦ ‖z‖)
        ≤ circleBestQuadRadius μ (N + 1) :=
          le_circleBestQuadRadius (isCircleQuadNodes_circleQuadNodesOPUC hn)
            (circleQuadNodesOPUC_nonempty hn)
    _ = circleBestSignRadius μ N := (circleBestSignRadius_eq_circleBestQuadRadius hμ hN).symm
    _ = circleFirstZeroRadius μ N := circleBestSignRadius_eq_circleFirstZeroRadius hμ hN hn

/-- Exact dual quadrature radius for normalized Haar measure `AddCircle.haarAddCircle` on
`AddCircle (1 : ℝ)` and `1 ≤ N`. -/
theorem circleBestQuadRadius_haarAddCircle {N : ℕ} (hN : 1 ≤ N) :
    circleBestQuadRadius (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (N + 1) =
      1 / (2 * (N + 1 : ℝ)) := by
  rw [← circleBestSignRadius_eq_circleBestQuadRadius isSymmetricCircleMeasure_haarAddCircle hN,
    circleBestSignRadius_haarAddCircle hN]

/-- Exact dual quadrature radius for standard `volume` on `AddCircle (1 : ℝ)` and `1 ≤ N`. -/
theorem circleBestQuadRadius_volume {N : ℕ} (hN : 1 ≤ N) :
    circleBestQuadRadius (volume : Measure (AddCircle (1 : ℝ))) (N + 1) =
      1 / (2 * (N + 1 : ℝ)) := by
  rw [volume_eq_haarAddCircle_one]
  exact circleBestQuadRadius_haarAddCircle hN

end Papers.arxiv_2606_02299
