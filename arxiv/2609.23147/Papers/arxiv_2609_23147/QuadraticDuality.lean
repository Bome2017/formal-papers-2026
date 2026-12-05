module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.QuadraticMoment

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Coefficient-Span Hahn-Banach Duality and Decoupling for Quadratic Chaos

Formalizes the finite-dimensional coefficient-span Hahn-Banach matrix-family duality, orthogonal
Gaussian decoupling `S_F ≤ M`, and diagonal splitting `B_F ≤ B_0 + H_F` in Lean with standard
axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Section 4).

## Main declarations

- `Papers.arxiv_2609_23147.coeffSpan`, `Papers.arxiv_2609_23147.coeffDualMatrix`,
  `Papers.arxiv_2609_23147.dualUnitBallMatrices`: compact matrix family induced by the dual unit
  ball of the finite-dimensional coefficient span, with exact identifications
  `matrixGaussianWidth_dualUnitBallMatrices`, `decoupledChaosSup_dualUnitBallMatrices`,
  `fixedInputWidth_dualUnitBallMatrices`, `matrixFrobRadius_dualUnitBallMatrices`, and
  `matrixOpRadius_dualUnitBallMatrices`.
- `Papers.arxiv_2609_23147.banachDecoupledSup_le_banachChaosMean`: `S_F ≤ M` via orthogonal
  Gaussian rotation.
- `Papers.arxiv_2609_23147.banachFixedWidth_le_offDiag_add_frob`: `B_F ≤ B_0 + H_F` via
  off-diagonal / diagonal splitting.

## Source correspondence

- `arXiv:2609.23147`, Section 4 (`\eqref{eq:SFM}`, `\eqref{eq:diagonal}`, and dual-unit-ball
  parameter identifications): `coeffSpan`, `dualUnitBallMatrices`,
  `isCompact_dualUnitBallMatrices`, `matrixGaussianWidth_dualUnitBallMatrices`,
  `decoupledChaosSup_dualUnitBallMatrices`, `fixedInputWidth_dualUnitBallMatrices`,
  `matrixFrobRadius_dualUnitBallMatrices`, `matrixOpRadius_dualUnitBallMatrices`,
  `banachDecoupledSup_le_banachChaosMean`, `banachFixedWidth_le_offDiag_add_frob`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

private lemma sSup_image_nonneg' {α : Type*} (S : Set α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sSup (f '' S) :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x

private lemma csSup_image_le_of_forall' {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} {b : ℝ} (hf : ∀ x ∈ S, f x ≤ b) : sSup (f '' S) ≤ b :=
  csSup_le (hS.image f) fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hf x hx

private lemma abs_coord_le_norm {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |g i| ≤ ‖g‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j ↦ (g j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ g i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma integrable_norm_rpow_stdGaussian (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ q)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := TauCeti.integrable_norm_comp_rpow_stdGaussian
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (q := max 1 q) (le_max_left 1 q)
  refine ((integrable_const (1 : ℝ)).add h1).mono'
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg g) q)]
  rcases le_or_gt ‖g‖ 1 with hg | hg
  · have hle : ‖g‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg g) hg hq
    have hnn : 0 ≤ ‖g‖ ^ max 1 q := Real.rpow_nonneg (norm_nonneg g) _
    change ‖g‖ ^ q ≤ 1 + ‖g‖ ^ max 1 q
    linarith
  · have hle : ‖g‖ ^ q ≤ ‖g‖ ^ max 1 q :=
      Real.rpow_le_rpow_of_exponent_le hg.le (le_max_right 1 q)
    change ‖g‖ ^ q ≤ 1 + ‖g‖ ^ max 1 q
    linarith

/-! ### 3. Duality on the Finite-Dimensional Coefficient Span -/

section Duality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Finite-dimensional real submodule spanned by the coefficients `a_{i j}` (`1 ≤ i, j ≤ n`). -/
def coeffSpan (a : Fin n → Fin n → F) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range (Function.uncurry a))

theorem coeffSpan_def (a : Fin n → Fin n → F) :
    coeffSpan a = Submodule.span ℝ (Set.range (Function.uncurry a)) := by rfl

/-- Every coefficient `a_{i j}` belongs to `coeffSpan a`. -/
theorem apply_mem_coeffSpan (a : Fin n → Fin n → F) (i j : Fin n) :
    a i j ∈ coeffSpan a :=
  Submodule.subset_span ⟨(i, j), rfl⟩

instance finiteDimensional_coeffSpan (a : Fin n → Fin n → F) :
    FiniteDimensional ℝ (coeffSpan a) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (Function.uncurry a))

/-- Matrix `A_φ = (φ(a_{i j}))_{i, j}` induced by a continuous linear functional `φ` on
`coeffSpan a`. -/
def coeffDualMatrix (a : Fin n → Fin n → F) (φ : StrongDual ℝ (coeffSpan a)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ ⟨a i j, apply_mem_coeffSpan a i j⟩

theorem coeffDualMatrix_def (a : Fin n → Fin n → F) (φ : StrongDual ℝ (coeffSpan a)) :
    coeffDualMatrix a φ = Matrix.of fun i j ↦ φ ⟨a i j, apply_mem_coeffSpan a i j⟩ := by rfl

@[simp, grind =]
theorem coeffDualMatrix_apply (a : Fin n → Fin n → F) (φ : StrongDual ℝ (coeffSpan a))
    (i j : Fin n) :
    coeffDualMatrix a φ i j = φ ⟨a i j, apply_mem_coeffSpan a i j⟩ := by rfl

/-- Matrix family `𝒜 = {A_φ : ‖φ‖ ≤ 1}` obtained as the image of the dual unit ball of
`coeffSpan a`. -/
def dualUnitBallMatrices (a : Fin n → Fin n → F) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  coeffDualMatrix a '' Metric.closedBall (0 : StrongDual ℝ (coeffSpan a)) 1

theorem dualUnitBallMatrices_def (a : Fin n → Fin n → F) :
    dualUnitBallMatrices a =
      coeffDualMatrix a '' Metric.closedBall (0 : StrongDual ℝ (coeffSpan a)) 1 := by rfl

/-- Nonemptiness of `dualUnitBallMatrices a` (containing the zero matrix via `φ = 0`). -/
theorem dualUnitBallMatrices_nonempty (a : Fin n → Fin n → F) :
    (dualUnitBallMatrices a).Nonempty :=
  ⟨coeffDualMatrix a 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

private lemma continuous_coeffDualMatrix (a : Fin n → Fin n → F) :
    Continuous (coeffDualMatrix a) :=
  continuous_matrix fun i j ↦
    (ContinuousLinearMap.apply ℝ ℝ (⟨a i j, apply_mem_coeffSpan a i j⟩ : coeffSpan a)).continuous

/-- Compactness of `dualUnitBallMatrices a` in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    IsCompact (dualUnitBallMatrices a) := by
  have : ProperSpace (StrongDual ℝ (coeffSpan a)) :=
    FiniteDimensional.proper ℝ (StrongDual ℝ (coeffSpan a))
  exact (isCompact_closedBall (0 : StrongDual ℝ (coeffSpan a)) 1).image
    (continuous_coeffDualMatrix a)

/-- Metric boundedness of `dualUnitBallMatrices a`. -/
theorem isBounded_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    Bornology.IsBounded (dualUnitBallMatrices a) :=
  (isCompact_dualUnitBallMatrices a).isBounded

private lemma sSup_comm_image {α β : Type*} {S : Set α} {T : Set β}
    (hS : S.Nonempty) (hT : T.Nonempty) {f : α → β → ℝ}
    (hbddS : ∀ b ∈ T, BddAbove ((fun u ↦ f u b) '' S))
    (hbddT : ∀ u ∈ S, BddAbove ((fun b ↦ f u b) '' T))
    (hbdd_supT : BddAbove ((fun u ↦ sSup ((fun b ↦ f u b) '' T)) '' S))
    (hbdd_supS : BddAbove ((fun b ↦ sSup ((fun u ↦ f u b) '' S)) '' T)) :
    sSup ((fun u ↦ sSup ((fun b ↦ f u b) '' T)) '' S) =
      sSup ((fun b ↦ sSup ((fun u ↦ f u b) '' S)) '' T) :=
  le_antisymm
    (csSup_image_le_of_forall' hS fun u hu ↦ csSup_image_le_of_forall' hT fun b hb ↦
      (le_csSup (hbddS b hb) ⟨u, hu, rfl⟩).trans (le_csSup hbdd_supS ⟨b, hb, rfl⟩))
    (csSup_image_le_of_forall' hT fun b hb ↦ csSup_image_le_of_forall' hS fun u hu ↦
      (le_csSup (hbddT u hu) ⟨b, hb, rfl⟩).trans (le_csSup hbdd_supT ⟨u, hu, rfl⟩))

private lemma dual_unitBall_sSup_eq_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) :
    sSup ((fun φ : StrongDual ℝ E ↦ |φ v|) '' Metric.closedBall (0 : StrongDual ℝ E) 1) = ‖v‖ := by
  have hne : (Metric.closedBall (0 : StrongDual ℝ E) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbdd : BddAbove ((fun φ : StrongDual ℝ E ↦ |φ v|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1) := by
    refine ⟨‖v‖, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact (φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (by simpa using hφ))
  refine le_antisymm (csSup_image_le_of_forall' hne fun φ hφ ↦
    (φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (by simpa using hφ))) ?_
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ v
  have hφ_mem : φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hφ_norm
  have hval : |φ v| = ‖v‖ := by
    rw [show φ v = ‖v‖ from hφ_val, abs_of_nonneg (norm_nonneg v)]
  exact hval ▸ le_csSup hbdd ⟨φ, hφ_mem, rfl⟩

private lemma sSup_dual_comm {α : Type*} {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {T : Set α} (hT : T.Nonempty) (Φ : α → V) {C : ℝ}
    (hC : ∀ u ∈ T, ‖Φ u‖ ≤ C) :
    sSup ((fun φ : StrongDual ℝ V ↦ sSup ((fun u ↦ |φ (Φ u)|) '' T)) ''
        Metric.closedBall (0 : StrongDual ℝ V) 1) =
      sSup ((fun u ↦ ‖Φ u‖) '' T) := by
  set Bdual := Metric.closedBall (0 : StrongDual ℝ V) 1
  have hneD : Bdual.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hnorm : ∀ u : α, ‖Φ u‖ = sSup ((fun φ : StrongDual ℝ V ↦ |φ (Φ u)|) '' Bdual) :=
    fun u ↦ (dual_unitBall_sSup_eq_norm (Φ u)).symm
  simp_rw [hnorm]
  have hpt : ∀ φ ∈ Bdual, ∀ u ∈ T, |φ (Φ u)| ≤ C := fun φ hφ u hu ↦
    ((φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa [Bdual] using hφ))).trans (hC u hu)
  exact sSup_comm_image hneD hT
    (fun u hu ↦ ⟨C, fun _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ hpt φ hφ u hu⟩)
    (fun φ hφ ↦ ⟨C, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hpt φ hφ u hu⟩)
    ⟨C, fun _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ csSup_image_le_of_forall' hT fun u hu ↦ hpt φ hφ u hu⟩
    ⟨C, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ csSup_image_le_of_forall' hneD fun φ hφ ↦ hpt φ hφ u hu⟩

private lemma euclid_norm_eq_sSup_unitBall {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ = sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ |⟪v, x⟫|) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦ |⟪v, x⟫|) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨‖v‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (abs_real_inner_le_norm v x).trans
      (mul_le_of_le_one_right (norm_nonneg v) (by simpa using hx))⟩
  refine le_antisymm ?_ (csSup_image_le_of_forall' hne fun x hx ↦
    (abs_real_inner_le_norm v x).trans
      (mul_le_of_le_one_right (norm_nonneg v) (by simpa using hx)))
  by_cases hv : v = 0
  · subst hv; simp only [norm_zero]; exact sSup_image_nonneg' _ fun _ ↦ abs_nonneg _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin d) := (‖v‖)⁻¹ • v
    have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hval : |⟪v, u⟫| = ‖v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul, abs_of_nonneg hv_pos.le]
    exact hval ▸ le_csSup hbdd ⟨u, hu_mem, rfl⟩

private lemma frobNorm_eq_sSup_frobBall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.matrixFrobNorm A =
      sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦ |∑ i : Fin n, ∑ j : Fin n, X i j * A i j|) ''
        {X : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm X ≤ 1}) := by
  set B_Frob : Set (Matrix (Fin n) (Fin n) ℝ) := {X | Matrix.matrixFrobNorm X ≤ 1}
  have hne : B_Frob.Nonempty := ⟨0, by simp [B_Frob]⟩
  have hcs : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      |∑ i : Fin n, ∑ j : Fin n, X i j * A i j| ≤
        Matrix.matrixFrobNorm X * Matrix.matrixFrobNorm A := fun X ↦ by
    let e := finProdFinEquiv (m := n) (n := n)
    let u : EuclideanSpace ℝ (Fin (n * n)) := WithLp.toLp 2 (fun k ↦ X (e.symm k).1 (e.symm k).2)
    let w : EuclideanSpace ℝ (Fin (n * n)) := WithLp.toLp 2 (fun k ↦ A (e.symm k).1 (e.symm k).2)
    have hinner : ⟪u, w⟫ = ∑ i : Fin n, ∑ j : Fin n, X i j * A i j := by
      rw [PiLp.inner_apply, ← e.sum_comp]
      simp [u, w, RCLike.inner_apply, mul_comm, Fintype.sum_prod_type]
    have hu_norm : ‖u‖ = Matrix.matrixFrobNorm X := by
      rw [EuclideanSpace.norm_eq, Matrix.matrixFrobNorm_def, ← e.sum_comp]
      simp [u, Fintype.sum_prod_type]
    have hw_norm : ‖w‖ = Matrix.matrixFrobNorm A := by
      rw [EuclideanSpace.norm_eq, Matrix.matrixFrobNorm_def, ← e.sum_comp]
      simp [w, Fintype.sum_prod_type]
    simpa [hinner, hu_norm, hw_norm] using abs_real_inner_le_norm u w
  have hbdd : BddAbove ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
      |∑ i : Fin n, ∑ j : Fin n, X i j * A i j|) '' B_Frob) :=
    ⟨Matrix.matrixFrobNorm A, fun _ ⟨X, hX, hEq⟩ ↦
      hEq ▸ (hcs X).trans (mul_le_of_le_one_left (Matrix.matrixFrobNorm_nonneg A) hX)⟩
  refine le_antisymm ?_ (csSup_image_le_of_forall' hne fun X hX ↦
    (hcs X).trans (mul_le_of_le_one_left (Matrix.matrixFrobNorm_nonneg A) hX))
  by_cases hA : A = 0
  · subst hA; rw [Matrix.matrixFrobNorm_zero]; exact sSup_image_nonneg' _ fun _ ↦ abs_nonneg _
  · have hpos : 0 < Matrix.matrixFrobNorm A :=
      (Matrix.matrixFrobNorm_nonneg A).lt_of_ne' (Matrix.matrixFrobNorm_eq_zero_iff.not.mpr hA)
    let X : Matrix (Fin n) (Fin n) ℝ := (Matrix.matrixFrobNorm A)⁻¹ • A
    have hX_mem : X ∈ B_Frob := by
      change Matrix.matrixFrobNorm X ≤ 1
      rw [Matrix.matrixFrobNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hval : |∑ i : Fin n, ∑ j : Fin n, X i j * A i j| = Matrix.matrixFrobNorm A := by
      have hsum : ∑ i : Fin n, ∑ j : Fin n, X i j * A i j =
          (Matrix.matrixFrobNorm A)⁻¹ * Matrix.matrixFrobNorm A ^ 2 := by
        rw [Matrix.matrixFrobNorm_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [X, Real.norm_eq_abs, sq, mul_assoc]
      rw [hsum, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, abs_of_nonneg hpos.le]
    exact hval ▸ le_csSup hbdd ⟨X, hX_mem, rfl⟩

private lemma l2_opNorm_eq_sSup_unitBalls {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = sSup ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |⟪xy.1, A.toEuclideanLin xy.2⟫|) ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  set B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hne₁ : B₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hle_op : ∀ x ∈ B₁, ∀ y ∈ B₁, |⟪x, A.toEuclideanLin y⟫| ≤ ‖A‖ := fun x hx y hy ↦ by
    have hAy : ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := by
      have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap A).le_opNorm y
      rwa [← Matrix.l2_opNorm_def] at h
    calc |⟪x, A.toEuclideanLin y⟫|
        ≤ ‖x‖ * (‖A‖ * ‖y‖) := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hAy (norm_nonneg x))
      _ ≤ 1 * (‖A‖ * 1) := mul_le_mul (by simpa [B₁] using hx)
          (mul_le_mul_of_nonneg_left (by simpa [B₁] using hy) (norm_nonneg A))
          (mul_nonneg (norm_nonneg A) (norm_nonneg y)) zero_le_one
      _ = ‖A‖ := by ring
  have hbdd : BddAbove ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |⟪xy.1, A.toEuclideanLin xy.2⟫|) '' (B₁ ×ˢ B₁)) :=
    ⟨‖A‖, fun _ ⟨⟨x, y⟩, hxy, hEq⟩ ↦ hEq ▸ hle_op x hxy.1 y hxy.2⟩
  refine le_antisymm ?_ (csSup_image_le_of_forall' (hne₁.prod hne₁)
    fun ⟨x, y⟩ hxy ↦ hle_op x hxy.1 y hxy.2)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (sSup_image_nonneg' _ fun _ ↦ abs_nonneg _) fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy; simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let uy : EuclideanSpace ℝ (Fin n) := (‖y‖)⁻¹ • y
  have huy : uy ∈ B₁ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hAuy : A.toEuclideanLin y = ‖y‖ • A.toEuclideanLin uy := by simp [uy, smul_smul, hy_pos.ne']
  change ‖A.toEuclideanLin y‖ ≤ _ * ‖y‖
  rw [hAuy, norm_smul, Real.norm_of_nonneg hy_pos.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hy_pos.le
  rw [euclid_norm_eq_sSup_unitBall (A.toEuclideanLin uy)]
  exact csSup_image_le_of_forall' hne₁ fun x hx ↦
    real_inner_comm (A.toEuclideanLin uy) x ▸ le_csSup hbdd ⟨(x, uy), ⟨hx, huy⟩, rfl⟩

private lemma matrix_sum_mem_coeffSpan (a : Fin n → Fin n → F) (X : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, X i j • a i j) ∈ coeffSpan a :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (X i j) (apply_mem_coeffSpan a i j)

private lemma apply_coeffSpan_matrix_sum (a : Fin n → Fin n → F) (X : Fin n → Fin n → ℝ)
    (φ : StrongDual ℝ (coeffSpan a)) :
    φ ⟨∑ i : Fin n, ∑ j : Fin n, X i j • a i j, matrix_sum_mem_coeffSpan a X⟩ =
      ∑ i : Fin n, ∑ j : Fin n, X i j * coeffDualMatrix a φ i j := by
  have hsub : (⟨∑ i : Fin n, ∑ j : Fin n, X i j • a i j, matrix_sum_mem_coeffSpan a X⟩ :
      coeffSpan a) = ∑ i : Fin n, ∑ j : Fin n, X i j • ⟨a i j, apply_mem_coeffSpan a i j⟩ := by
    ext; simp
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, coeffDualMatrix_apply]

private lemma inner_coeffDualMatrix_toEuclideanLin (a : Fin n → Fin n → F)
    (φ : StrongDual ℝ (coeffSpan a)) (g x : EuclideanSpace ℝ (Fin n)) :
    ⟪g, (coeffDualMatrix a φ).toEuclideanLin x⟫ =
      φ ⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
        matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩ := by
  rw [apply_coeffSpan_matrix_sum a (fun i j ↦ g i * x j) φ, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_transpose_coeffDualMatrix_toEuclideanLin (a : Fin n → Fin n → F)
    (φ : StrongDual ℝ (coeffSpan a)) (g x : EuclideanSpace ℝ (Fin n)) :
    ⟪(coeffDualMatrix a φ)ᵀ.toEuclideanLin g, x⟫ =
      φ ⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
        matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩ := by
  have hadj : ⟪g, (coeffDualMatrix a φ).toEuclideanLin x⟫ =
      ⟪(coeffDualMatrix a φ)ᵀ.toEuclideanLin g, x⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj]
  exact inner_coeffDualMatrix_toEuclideanLin a φ g x

private lemma sSup_abs_inner_dualUnitBallMatrices (a : Fin n → Fin n → F)
    (g x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) ''
        dualUnitBallMatrices a) =
      ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖ := by
  rw [dualUnitBallMatrices_def, Set.image_image]
  have heq : ((fun φ : StrongDual ℝ (coeffSpan a) ↦
      |⟪g, (coeffDualMatrix a φ).toEuclideanLin x⟫|) ''
      Metric.closedBall (0 : StrongDual ℝ (coeffSpan a)) 1) =
      ((fun φ : StrongDual ℝ (coeffSpan a) ↦
        |φ ⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
          matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩|) ''
        Metric.closedBall (0 : StrongDual ℝ (coeffSpan a)) 1) := by
    ext r; constructor <;> rintro ⟨φ, hφ, rfl⟩ <;> refine ⟨φ, hφ, ?_⟩ <;> dsimp only <;>
      rw [inner_coeffDualMatrix_toEuclideanLin]
  rw [heq]
  exact dual_unitBall_sSup_eq_norm
    (⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
      matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩ : coeffSpan a)

/-- **Duality for `W`**: `matrixGaussianWidth` of `dualUnitBallMatrices a` equals
`banachGaussianWidth a`. -/
theorem matrixGaussianWidth_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    matrixGaussianWidth (dualUnitBallMatrices a) = banachGaussianWidth a := by
  rw [matrixGaussianWidth_def, banachGaussianWidth_def, dualUnitBallMatrices_def]
  set B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hne₁ : B₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [Set.image_image]
  have h1 : ∀ φ : StrongDual ℝ (coeffSpan a),
      ‖(coeffDualMatrix a φ)ᵀ.toEuclideanLin g‖ =
        sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
          |φ ⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
            matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩|) '' B₁) := fun φ ↦ by
    rw [euclid_norm_eq_sSup_unitBall]
    congr 1; ext r; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      dsimp only <;> rw [inner_transpose_coeffDualMatrix_toEuclideanLin]
  simp_rw [h1]
  exact sSup_dual_comm hne₁
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      (⟨∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j,
        matrix_sum_mem_coeffSpan a (fun i j ↦ g i * x j)⟩ : coeffSpan a))
    fun x hx ↦ (norm_bilinear_le_banachOpNorm a g x).trans
      (mul_le_of_le_one_right (mul_nonneg (banachOpNorm_nonneg a) (norm_nonneg g))
        (by simpa [B₁] using hx))

/-- **Duality for `S`**: `decoupledChaosSup` of `dualUnitBallMatrices a` equals
`banachDecoupledSup a`. -/
theorem decoupledChaosSup_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    decoupledChaosSup (dualUnitBallMatrices a) = banachDecoupledSup a := by
  rw [decoupledChaosSup_def, banachDecoupledSup_def]
  exact integral_congr_ae (ae_of_all _ fun gh ↦ sSup_abs_inner_dualUnitBallMatrices a gh.1 gh.2)

/-- **Duality for `B`**: `fixedInputWidth` of `dualUnitBallMatrices a` equals
`banachFixedWidth a`. -/
theorem fixedInputWidth_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    fixedInputWidth (dualUnitBallMatrices a) = banachFixedWidth a := by
  rw [fixedInputWidth_def, banachFixedWidth_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫ g, sSup ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) ''
        dualUnitBallMatrices a) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := fun x ↦
    integral_congr_ae (ae_of_all _ fun g ↦ sSup_abs_inner_dualUnitBallMatrices a g x)
  congr 1; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp only [hpt x]⟩

/-- **Duality for `H`**: `matrixFrobRadius` of `dualUnitBallMatrices a` equals
`banachFrobNorm a`. -/
theorem matrixFrobRadius_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    ProbabilityTheory.matrixFrobRadius (dualUnitBallMatrices a) = banachFrobNorm a := by
  rw [ProbabilityTheory.matrixFrobRadius_def, banachFrobNorm_def, dualUnitBallMatrices_def,
    Set.image_image]
  set B_HS := {X : Matrix (Fin n) (Fin n) ℝ | Matrix.matrixFrobNorm X ≤ 1}
  have hne_HS : B_HS.Nonempty := ⟨0, by simp [B_HS]⟩
  have h1 : ∀ φ : StrongDual ℝ (coeffSpan a),
      Matrix.matrixFrobNorm (coeffDualMatrix a φ) =
        sSup ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
          |φ ⟨∑ i : Fin n, ∑ j : Fin n, X i j • a i j,
            matrix_sum_mem_coeffSpan a (fun i j ↦ X i j)⟩|) '' B_HS) := fun φ ↦ by
    rw [frobNorm_eq_sSup_frobBall]
    congr 1; ext r; constructor <;> rintro ⟨X, hX, rfl⟩ <;> refine ⟨X, hX, ?_⟩ <;>
      dsimp only <;> rw [apply_coeffSpan_matrix_sum a (fun i j ↦ X i j) φ]
  simp_rw [h1]
  exact sSup_dual_comm hne_HS
    (fun X : Matrix (Fin n) (Fin n) ℝ ↦
      (⟨∑ i : Fin n, ∑ j : Fin n, X i j • a i j,
        matrix_sum_mem_coeffSpan a (fun i j ↦ X i j)⟩ : coeffSpan a))
    fun X hX ↦ (norm_sum_smul_le_banachFrobNorm a X).trans
      (mul_le_of_le_one_right (banachFrobNorm_nonneg a) hX)

/-- **Duality for `D`**: `matrixOpRadius` of `dualUnitBallMatrices a` equals `banachOpNorm a`. -/
theorem matrixOpRadius_dualUnitBallMatrices (a : Fin n → Fin n → F) :
    ProbabilityTheory.matrixOpRadius (dualUnitBallMatrices a) = banachOpNorm a := by
  rw [ProbabilityTheory.matrixOpRadius_def, banachOpNorm_def, dualUnitBallMatrices_def,
    Set.image_image]
  set B₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hne₂ : B₂.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self zero_le_one,
    Metric.mem_closedBall_self zero_le_one⟩
  have h1 : ∀ φ : StrongDual ℝ (coeffSpan a),
      ‖coeffDualMatrix a φ‖ =
        sSup ((fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |φ ⟨∑ i : Fin n, ∑ j : Fin n, (xy.1 i * xy.2 j) • a i j,
            matrix_sum_mem_coeffSpan a (fun i j ↦ xy.1 i * xy.2 j)⟩|) '' B₂) := fun φ ↦ by
    rw [l2_opNorm_eq_sSup_unitBalls]
    congr 1; ext r; constructor <;> rintro ⟨xy, hxy, rfl⟩ <;> refine ⟨xy, hxy, ?_⟩ <;>
      dsimp only <;> rw [inner_coeffDualMatrix_toEuclideanLin]
  simp_rw [h1]
  exact sSup_dual_comm hne₂
    (fun xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (⟨∑ i : Fin n, ∑ j : Fin n, (xy.1 i * xy.2 j) • a i j,
        matrix_sum_mem_coeffSpan a (fun i j ↦ xy.1 i * xy.2 j)⟩ : coeffSpan a))
    fun xy hxy ↦ le_csSup (bddAbove_banachOpNorm_image a) ⟨xy, hxy, rfl⟩

end Duality

/-! ### 4. Decoupling and Diagonal Splitting -/

section DecouplingAndDiagonal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private lemma map_linear_comb_stdGaussian (n : ℕ) (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          c₁ • gh.1 + c₂ • gh.2) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    c₁ • ContinuousLinearMap.fst ℝ _ _ + c₂ • ContinuousLinearMap.snd ℝ _ _
  change (γ.prod γ).map Φ = γ
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map, charFunDual_prod]
  have hcomp_inl : (L.comp Φ).comp (.inl ℝ _ _) = c₁ • L := by ext x; simp [Φ]
  have hcomp_inr : (L.comp Φ).comp (.inr ℝ _ _) = c₂ • L := by ext x; simp [Φ]
  rw [hcomp_inl, hcomp_inr, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm : ‖c₁ • L‖ ^ 2 + ‖c₂ • L‖ ^ 2 = ‖L‖ ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    linear_combination ‖L‖ ^ 2 * hc
  have hnormC : (((‖c₁ • L‖ : ℂ) ^ 2) + ((‖c₂ • L‖ : ℂ) ^ 2)) = ((‖L‖ : ℂ) ^ 2) := by
    exact_mod_cast hnorm
  change -((‖c₁ • L‖ : ℂ) ^ 2) / 2 + -((‖c₂ • L‖ : ℂ) ^ 2) / 2 = -((‖L‖ : ℂ) ^ 2) / 2
  rw [show ∀ a b : ℂ, -a / 2 + -b / 2 = -(a + b) / 2 from fun a b ↦ by ring, hnormC]

/-- **Gaussian decoupling bound `S_F ≤ M`**: for symmetric coefficients `a_{i j} = a_{j i}` in any
real normed space `F`, `banachDecoupledSup a ≤ banachChaosMean a`. -/
theorem banachDecoupledSup_le_banachChaosMean (a : Fin n → Fin n → F)
    (ha : ∀ i j, a i j = a j i) :
    banachDecoupledSup a ≤ banachChaosMean a := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let s := (1 / Real.sqrt 2 : ℝ)
  have hs_sq : s ^ 2 + s ^ 2 = 1 := by
    dsimp [s]; rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]; ring
  have hs_neg_sq : s ^ 2 + (-s) ^ 2 = 1 := by rw [neg_sq]; exact hs_sq
  let uFn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun gh ↦ s • gh.1 + s • gh.2
  let vFn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun gh ↦ s • gh.1 + (-s) • gh.2
  have hu_cont : Continuous uFn := by dsimp [uFn]; fun_prop
  have hv_cont : Continuous vFn := by dsimp [vFn]; fun_prop
  have hu_map : (γ.prod γ).map uFn = γ := map_linear_comb_stdGaussian n s s hs_sq
  have hv_map : (γ.prod γ).map vFn = γ := map_linear_comb_stdGaussian n s (-s) hs_neg_sq
  have hdiff_id : ∀ gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      banachQuadChaos a (uFn gh) - banachQuadChaos a (vFn gh) =
        (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j := fun gh ↦ by
    rw [banachQuadChaos_def, banachQuadChaos_def, ← Finset.sum_sub_distrib]
    have hcross : ∑ i : Fin n, ∑ j : Fin n, (gh.2 i * gh.1 j) • a i j =
        ∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (gh.2 j) (gh.1 i), ha j i]
    have hterm : ∀ i j : Fin n,
        (((uFn gh i * uFn gh j - if i = j then 1 else 0) • a i j) -
          ((vFn gh i * vFn gh j - if i = j then 1 else 0) • a i j)) =
          (gh.1 i * gh.2 j) • a i j + (gh.2 i * gh.1 j) • a i j := fun i j ↦ by
      rw [← sub_smul, ← add_smul]
      congr 1
      have hsq2 : 2 * s ^ 2 = 1 := by linarith [hs_sq]
      change (s * gh.1 i + s * gh.2 i) * (s * gh.1 j + s * gh.2 j) - (if i = j then 1 else 0) -
          ((s * gh.1 i + (-s) * gh.2 i) * (s * gh.1 j + (-s) * gh.2 j) -
            (if i = j then 1 else 0)) = gh.1 i * gh.2 j + gh.2 i * gh.1 j
      linear_combination (gh.1 i * gh.2 j + gh.2 i * gh.1 j) * hsq2
    simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib]
    rw [hcross, two_smul]
  have hpt : ∀ gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖ ≤
        (1 / 2 : ℝ) * ‖banachQuadChaos a (uFn gh)‖ +
          (1 / 2 : ℝ) * ‖banachQuadChaos a (vFn gh)‖ := fun gh ↦ by
    have h := congrArg norm (hdiff_id gh)
    rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h
    linarith [norm_sub_le (banachQuadChaos a (uFn gh)) (banachQuadChaos a (vFn gh))]
  have hu_int : Integrable (fun gh ↦ ‖banachQuadChaos a (uFn gh)‖) (γ.prod γ) :=
    (integrable_map_measure (continuous_norm_banachQuadChaos a).aestronglyMeasurable
      hu_cont.measurable.aemeasurable).mp (hu_map.symm ▸ integrable_norm_banachQuadChaos a)
  have hv_int : Integrable (fun gh ↦ ‖banachQuadChaos a (vFn gh)‖) (γ.prod γ) :=
    (integrable_map_measure (continuous_norm_banachQuadChaos a).aestronglyMeasurable
      hv_cont.measurable.aemeasurable).mp (hv_map.symm ▸ integrable_norm_banachQuadChaos a)
  have hu_eq : ∫ gh, ‖banachQuadChaos a (uFn gh)‖ ∂(γ.prod γ) = banachChaosMean a := by
    calc ∫ gh, ‖banachQuadChaos a (uFn gh)‖ ∂(γ.prod γ)
        = ∫ g, ‖banachQuadChaos a g‖ ∂((γ.prod γ).map uFn) :=
          (integral_map hu_cont.measurable.aemeasurable
            (continuous_norm_banachQuadChaos a).aestronglyMeasurable).symm
      _ = ∫ g, ‖banachQuadChaos a g‖ ∂γ := by rw [hu_map]
      _ = banachChaosMean a := (banachChaosMean_def a).symm
  have hv_eq : ∫ gh, ‖banachQuadChaos a (vFn gh)‖ ∂(γ.prod γ) = banachChaosMean a := by
    calc ∫ gh, ‖banachQuadChaos a (vFn gh)‖ ∂(γ.prod γ)
        = ∫ g, ‖banachQuadChaos a g‖ ∂((γ.prod γ).map vFn) :=
          (integral_map hv_cont.measurable.aemeasurable
            (continuous_norm_banachQuadChaos a).aestronglyMeasurable).symm
      _ = ∫ g, ‖banachQuadChaos a g‖ ∂γ := by rw [hv_map]
      _ = banachChaosMean a := (banachChaosMean_def a).symm
  rw [banachDecoupledSup_def]
  calc ∫ gh, ‖∑ i : Fin n, ∑ j : Fin n, (gh.1 i * gh.2 j) • a i j‖ ∂(γ.prod γ)
      ≤ ∫ gh, ((1 / 2 : ℝ) * ‖banachQuadChaos a (uFn gh)‖ +
          (1 / 2 : ℝ) * ‖banachQuadChaos a (vFn gh)‖) ∂(γ.prod γ) :=
        integral_mono (integrable_banachDecoupledSup_integrand a)
          ((hu_int.const_mul _).add (hv_int.const_mul _)) hpt
    _ = (1 / 2 : ℝ) * banachChaosMean a + (1 / 2 : ℝ) * banachChaosMean a := by
        rw [integral_add (hu_int.const_mul _) (hv_int.const_mul _),
          integral_const_mul, integral_const_mul, hu_eq, hv_eq]
    _ = banachChaosMean a := by ring

private lemma integral_coord_sq_stdGaussian {n : ℕ} (i : Fin n) :
    ∫ g : EuclideanSpace ℝ (Fin n), (g i) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hinner : ∀ g : EuclideanSpace ℝ (Fin n), g i = innerSL ℝ e g := fun g ↦ by
    simp [e, PiLp.inner_apply]
  simp_rw [hinner]
  have hgauss := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (innerSL ℝ e)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, he_norm]
    at hgauss
  have h1 := TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerSL ℝ e) = gaussianReal 0 1 := by
    simpa using hgauss
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at h1
  simpa using h1

private lemma integrable_coord_sq_stdGaussian {n : ℕ} (i : Fin n) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ (g i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h2 := integrable_norm_rpow_stdGaussian n (q := 2) zero_le_two
  have hc : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ (g i) ^ 2) := (continuous_coord i).pow 2
  refine h2.mono' hc.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  change ‖(g i) ^ 2‖ ≤ ‖g‖ ^ (2 : ℝ)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm g i) 2

private lemma integrable_sqrt_weighted_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hS_int : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_stdGaussian i).mul_const ((x i) ^ 2)
  have hcont : Continuous
      (fun g : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2)) := by
    have hc := continuous_coord (n := n)
    exact Real.continuous_sqrt.comp (by fun_prop)
  refine ((integrable_const (1 : ℝ)).add hS_int).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  have hnn : 0 ≤ ∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt _ ≤ 1 + _
  nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) - 1)]

private lemma integral_sqrt_weighted_sq_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∫ g : EuclideanSpace ℝ (Fin n), Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ ‖x‖ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set S : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ ∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2
  have hS_nn : ∀ g, 0 ≤ S g := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS_int : Integrable S γ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_stdGaussian i).mul_const ((x i) ^ 2)
  have hjensen : (∫ g, Real.sqrt (S g) ∂γ) ^ 2 ≤ ∫ g, S g ∂γ := by
    set m := ∫ g, Real.sqrt (S g) ∂γ
    have hint_sqrt : Integrable (fun g ↦ Real.sqrt (S g)) γ := integrable_sqrt_weighted_sq x
    have hsq_eq : ∀ g, Real.sqrt (S g) ^ 2 = S g := fun g ↦ Real.sq_sqrt (hS_nn g)
    have hsq_int : Integrable (fun g ↦ Real.sqrt (S g) ^ 2) γ := by
      simpa only [hsq_eq] using hS_int
    have hvar_nn : 0 ≤ ∫ g, (Real.sqrt (S g) - m) ^ 2 ∂γ :=
      integral_nonneg fun g ↦ sq_nonneg _
    have hexp : ∀ g, (Real.sqrt (S g) - m) ^ 2 =
        Real.sqrt (S g) ^ 2 + (-2 * m * Real.sqrt (S g) + m ^ 2) := fun g ↦ by ring
    have hint_lin : Integrable (fun g ↦ -2 * m * Real.sqrt (S g) + m ^ 2) γ :=
      (hint_sqrt.const_mul (-2 * m)).add (integrable_const (m ^ 2))
    simp_rw [hexp] at hvar_nn
    rw [integral_add hsq_int hint_lin,
      integral_add (hint_sqrt.const_mul (-2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
    simp_rw [hsq_eq] at hvar_nn
    change 0 ≤ ∫ g, S g ∂γ + (-2 * m * m + m ^ 2) at hvar_nn
    linarith
  have hmean : ∫ g, S g ∂γ = ‖x‖ ^ 2 := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_stdGaussian i).mul_const ((x i) ^ 2)]
    simp_rw [integral_mul_const, integral_coord_sq_stdGaussian, one_mul]
    exact (EuclideanSpace.real_norm_sq_eq x).symm
  rw [hmean] at hjensen
  have hint_nn : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin n), Real.sqrt (S g) ∂γ :=
    integral_nonneg fun g ↦ Real.sqrt_nonneg (S g)
  nlinarith [hint_nn, norm_nonneg x]

/-- **Diagonal-splitting bound `B_F ≤ B_0 + H_F`**: for arbitrary (not necessarily symmetric)
coefficients `a_{i j}` in any real normed space `F`,
`banachFixedWidth a ≤ banachOffDiagWidth a + banachFrobNorm a`. -/
theorem banachFixedWidth_le_offDiag_add_frob (a : Fin n → Fin n → F) :
    banachFixedWidth a ≤ banachOffDiagWidth a + banachFrobNorm a := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  rw [banachFixedWidth_def]
  refine csSup_image_le_of_forall' ⟨0, Metric.mem_closedBall_self zero_le_one⟩ fun x hx ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by simpa [B₁] using hx
  have hsplit : ∀ g : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j) =
        (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j) +
          ∑ i : Fin n, ∑ j : Fin n, (Matrix.diagonal (fun k ↦ g k * x k) i j) • a i j :=
    fun g ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
  have hdiag_frob : ∀ g : EuclideanSpace ℝ (Fin n),
      Matrix.matrixFrobNorm (Matrix.diagonal (fun k : Fin n ↦ g k * x k)) =
        Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) := fun g ↦ by
    rw [Matrix.matrixFrobNorm_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpt : ∀ g : EuclideanSpace ℝ (Fin n),
      ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖ ≤
        ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖ +
          banachFrobNorm a * Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) := fun g ↦ by
    rw [hsplit g]
    exact (norm_add_le _ _).trans (add_le_add_right
      ((norm_sum_smul_le_banachFrobNorm a _).trans_eq (by rw [hdiag_frob g])) _)
  have hsqrt_int := integrable_sqrt_weighted_sq x
  have hoff_le : ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖ ∂γ ≤
      banachOffDiagWidth a := by
    rw [banachOffDiagWidth_def]
    exact le_csSup (bddAbove_banachOffDiagWidth_image a) ⟨x, hx, rfl⟩
  have hdiag_le : banachFrobNorm a *
      ∫ g, Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) ∂γ ≤ banachFrobNorm a :=
    (mul_le_mul_of_nonneg_left (integral_sqrt_weighted_sq_le_norm x) (banachFrobNorm_nonneg a))
      |>.trans (mul_le_of_le_one_right (banachFrobNorm_nonneg a) hx1)
  calc ∫ g, ‖∑ i : Fin n, ∑ j : Fin n, (g i * x j) • a i j‖ ∂γ
      ≤ ∫ g, (‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖ +
          banachFrobNorm a * Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2)) ∂γ :=
        integral_mono (integrable_norm_bilinear_stdGaussian a x)
          ((integrable_norm_offDiag_stdGaussian a x).add (hsqrt_int.const_mul _)) hpt
    _ = (∫ g, ‖∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (g i * x j) • a i j‖ ∂γ) +
          banachFrobNorm a * ∫ g, Real.sqrt (∑ i : Fin n, (g i) ^ 2 * (x i) ^ 2) ∂γ := by
        rw [integral_add (integrable_norm_offDiag_stdGaussian a x) (hsqrt_int.const_mul _),
          integral_const_mul]
    _ ≤ banachOffDiagWidth a + banachFrobNorm a := add_le_add hoff_le hdiag_le

end DecouplingAndDiagonal

end Papers.arxiv_2609_23147
