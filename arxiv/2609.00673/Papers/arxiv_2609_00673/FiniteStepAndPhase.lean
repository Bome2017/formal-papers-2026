module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.ConservedVector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finite-Step Characterization and Phase Parametrization of Discrete General Helices

Formalization of the finite-step quotient characterization on the generic branch
($\phi_j \notin \{0, \pi\}$), the torsion-angle nonvanishing and alternating-step remarks,
explicit helical axis and acute-angle reconstruction, and the complete phase characterization
(including the backtracking $\phi_j = \pi$ branch and alternating-locus nonuniqueness).

## Main declarations

- `Papers.«arxiv-2609.00673».IsFiniteStepCompatible`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_iff_isFiniteStepCompatible`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_of_three`:
  finite-step quotient characterization on the generic branch ($\phi_j \notin \{0, \pi\}$).
- `Papers.«arxiv-2609.00673».torsionAngle_ne_zero_of_isNonOrthogonalDiscreteGeneralHelix`,
  `Papers.«arxiv-2609.00673».compatible_at_torsionAngle_eq_pi`:
  impossibility of zero torsion and alternating reduction at $\phi_j = \pi$.
- `Papers.«arxiv-2609.00673».reconstructedAxisDir`,
  `Papers.«arxiv-2609.00673».reconstructedCosAlpha`,
  `Papers.«arxiv-2609.00673».reconstructedAxisDir_spec`,
  `Papers.«arxiv-2609.00673».reconstructedAxisDir_spec_of_helix`:
  reconstruction of the oriented helical direction and acute helix angle $\alpha$.
- `Papers.«arxiv-2609.00673».IsPhaseParametrization`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization`,
  `Papers.«arxiv-2609.00673».exists_frenet_helix_iff_exists_phaseParametrization`,
  `Papers.«arxiv-2609.00673».phaseParametrization_unique_for_direction`,
  `Papers.«arxiv-2609.00673».isPhaseParametrization_unique_of_torsionAngle_ne_pi`,
  `Papers.«arxiv-2609.00673».helicalDirection_unique_of_torsionAngle_ne_pi`,
  `Papers.«arxiv-2609.00673».turningAngle_const_of_all_torsionAngle_eq_pi`,
  `Papers.«arxiv-2609.00673».helicalDirections_infinite_of_all_torsionAngle_eq_pi`,
  `Papers.«arxiv-2609.00673».backtracking_torsionAngle_eq_pi_iff`:
  complete phase characterization, uniqueness off the alternating locus, alternating-locus
  one-parameter nonuniqueness, and backtracking torsion-angle equivalence.

## Source correspondence

- Section 4.1 (`arXiv:2609.00673`):
  - `\label{thm:finite-step}`: `IsFiniteStepCompatible`,
    `isNonOrthogonalDiscreteGeneralHelix_iff_isFiniteStepCompatible`,
    `isNonOrthogonalDiscreteGeneralHelix_of_three`
  - `\label{rem:torsion-hypothesis}`:
    `torsionAngle_ne_zero_of_isNonOrthogonalDiscreteGeneralHelix`,
    `compatible_at_torsionAngle_eq_pi`
  - `\label{cor:axis-reconstruction}`: `reconstructedAxisDir`, `reconstructedCosAlpha`,
    `reconstructedAxisDir_spec`, `reconstructedAxisDir_spec_of_helix`
- Section 4.2 (`arXiv:2609.00673`):
  - `\label{thm:phase-parametrization}` (`\eqref{eq:phase-theta}`, `\eqref{eq:phase-phi}`):
    `IsPhaseParametrization`,
    `isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization`,
    `exists_frenet_helix_iff_exists_phaseParametrization`,
    `phaseParametrization_unique_for_direction`,
    `isPhaseParametrization_unique_of_torsionAngle_ne_pi`,
    `helicalDirection_unique_of_torsionAngle_ne_pi`,
    `turningAngle_const_of_all_torsionAngle_eq_pi`,
    `helicalDirections_infinite_of_all_torsionAngle_eq_pi`
  - `\label{rem:pi-branch}`: `backtracking_torsionAngle_eq_pi_iff`

-/

@[expose] public section

open scoped EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section FiniteStepAndAxisReconstruction

/-- The finite-step quotient compatibility condition: for all $0 \le k \le n - 4$,
$(x_{k+2} + x_{k+1}\cos\phi_{k+1}) / \sin\phi_{k+1} = (x_k + x_{k+1}\cos\phi_k) / \sin\phi_k$. -/
def IsFiniteStepCompatible {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) : Prop :=
  ∀ k : Fin (n - 3),
    finiteStepRightQuotient x φ (rightTorsionIdx k) =
      finiteStepLeftQuotient x φ (leftTorsionIdx k)

/-- Definitional unfolding of `IsFiniteStepCompatible`. -/
lemma isFiniteStepCompatible_def {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) :
    IsFiniteStepCompatible x φ ↔
      ∀ k : Fin (n - 3),
        finiteStepRightQuotient x φ (rightTorsionIdx k) =
          finiteStepLeftQuotient x φ (leftTorsionIdx k) :=
  Iff.rfl

private lemma sin_torsionAngle_ne_zero {n : ℕ} (P : Fin (n + 1) → ℝ³) (j : Fin (n - 2))
    (h0 : torsionAngle P j ≠ 0) (hpi : torsionAngle P j ≠ π) :
    Real.sin (torsionAngle P j) ≠ 0 := by
  have hmem := torsionAngle_mem_Ioc P j
  rcases lt_trichotomy (torsionAngle P j) 0 with hlt | heq | hgt
  · have hpos : 0 < Real.sin (-(torsionAngle P j)) :=
      Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr hlt, by linarith [hmem.1]⟩
    intro hs
    rw [Real.sin_neg, hs, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact absurd heq h0
  · exact (Real.sin_pos_of_mem_Ioo ⟨hgt, lt_of_le_of_ne hmem.2 hpi⟩).ne'

private lemma not_orthogonal_helicalDirection_of_torsionAngle_ne_pi {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {j : Fin (n - 2)}
    (h0 : torsionAngle P j ≠ 0) (hpi : torsionAngle P j ≠ π) {U' : ℝ³} (hU' : ‖U'‖ = 1)
    (hc' : ∀ k : Fin n, ⟪unitEdgeTangent P k, U'⟫ = 0) : False := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  have hsin : Real.sin (torsionAngle P j) ≠ 0 := sin_torsionAngle_ne_zero P j h0 hpi
  have hTprev : ⟪unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)), U'⟫ = 0 :=
    hc' (currEdgeIdx (prevFrameIdx j))
  have hT0 : ⟪unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)), U'⟫ = 0 :=
    hc' (prevEdgeIdx (prevFrameIdx j))
  have hN : ⟪discreteNormal P (prevFrameIdx j), U'⟫ = 0 := by
    rw [prev_unitEdgeTangent_eq hP (prevFrameIdx j), inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hTprev, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hT0
    exact hT0.resolve_left (sin_turningAngle_pos hP (prevFrameIdx j)).ne'
  have hTnext : ⟪unitEdgeTangent P (currEdgeIdx (currFrameIdx j)), U'⟫ = 0 :=
    hc' (currEdgeIdx (currFrameIdx j))
  have hB : ⟪discreteBinormal P (prevFrameIdx j), U'⟫ = 0 := by
    rw [curr_unitEdgeTangent_succ_eq hP j, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hTprev, hN, mul_zero, mul_zero, zero_add,
      zero_add, mul_eq_zero] at hTnext
    exact hTnext.resolve_left (mul_ne_zero (sin_turningAngle_pos hP (currFrameIdx j)).ne' hsin)
  have hexp := hf.eq_inner_smul_add U'
  rw [hTprev, hN, hB, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hexp
  have hU0 : ‖U'‖ = 0 := by rw [hexp, norm_zero]
  linarith

/-- **Torsion-angle remark (part 1)**: in any non-orthogonal discrete general helix satisfying
`IsFrenetPolygonalCurve P`, no torsion angle can vanish ($\phi_j \neq 0$ for every $j$). -/
theorem torsionAngle_ne_zero_of_isNonOrthogonalDiscreteGeneralHelix {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hhel : IsNonOrthogonalDiscreteGeneralHelix P) (j : Fin (n - 2)) :
    torsionAngle P j ≠ 0 := by
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn hP] at hhel
  rcases hhel with ⟨y, hy⟩
  intro h0
  have h1 := (hy j).1
  rw [h0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at h1
  have hx1 := halfTurningTan_pos hP (prevFrameIdx j)
  have hx2 := halfTurningTan_pos hP (currFrameIdx j)
  linarith

/-- **Torsion-angle remark (part 2)**: at any transition with $\phi_j = \pi$, the compatibility
relations reduce without division to equal half-turning tangents, equal turning angles, and
opposite binormal coefficients. -/
theorem compatible_at_torsionAngle_eq_pi {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {y : Fin (n - 1) → ℝ}
    (hy : IsCompatibleBinormalCoeffs P y) {j : Fin (n - 2)} (hpi : torsionAngle P j = π) :
    halfTurningTan P (prevFrameIdx j) = halfTurningTan P (currFrameIdx j) ∧
      turningAngle P (prevFrameIdx j) = turningAngle P (currFrameIdx j) ∧
      y (prevFrameIdx j) = -y (currFrameIdx j) := by
  have hcompat := hy j
  simp only [hpi, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, sub_zero, zero_add] at hcompat
  have hx : halfTurningTan P (prevFrameIdx j) = halfTurningTan P (currFrameIdx j) := by
    linarith [hcompat.1]
  have h1 := turningAngle_mem_Ioo hP (prevFrameIdx j)
  have h2 := turningAngle_mem_Ioo hP (currFrameIdx j)
  have hinj := Real.injOn_tan
    ⟨by linarith [h1.1, Real.pi_pos], div_lt_div_of_pos_right h1.2 two_pos⟩
    ⟨by linarith [h2.1, Real.pi_pos], div_lt_div_of_pos_right h2.2 two_pos⟩ hx
  exact ⟨hx, by linarith, hcompat.2⟩

/-- **Finite-step characterization**: for a Frenet polygonal curve with $n \ge 3$ and
$\phi_j \in (-\pi, \pi] \setminus \{0, \pi\}$, `P` is a non-orthogonal discrete general helix if
and only if `IsFiniteStepCompatible (halfTurningTan P) (torsionAngle P)`. -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_isFiniteStepCompatible {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hφ : ∀ j : Fin (n - 2), torsionAngle P j ≠ 0 ∧ torsionAngle P j ≠ π) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      IsFiniteStepCompatible (halfTurningTan P) (torsionAngle P) := by
  have hn2 : 2 ≤ n := by omega
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn2 hP]
  constructor
  · rintro ⟨y, hy⟩ k
    have hL := hy (leftTorsionIdx k)
    have hR := hy (rightTorsionIdx k)
    have hsL := sin_torsionAngle_ne_zero P (leftTorsionIdx k) (hφ _).1 (hφ _).2
    have hsR := sin_torsionAngle_ne_zero P (rightTorsionIdx k) (hφ _).1 (hφ _).2
    have hyL : y (currFrameIdx (leftTorsionIdx k)) =
        finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) (leftTorsionIdx k) := by
      rw [finiteStepLeftQuotient_def]
      field_simp [hsL]
      linarith [hL.1]
    have hyR : y (prevFrameIdx (rightTorsionIdx k)) =
        finiteStepRightQuotient (halfTurningTan P) (torsionAngle P) (rightTorsionIdx k) := by
      rw [finiteStepRightQuotient_def]
      have hy2 : y (currFrameIdx (rightTorsionIdx k)) =
          (halfTurningTan P (prevFrameIdx (rightTorsionIdx k)) +
            halfTurningTan P (currFrameIdx (rightTorsionIdx k)) *
              Real.cos (torsionAngle P (rightTorsionIdx k))) /
            Real.sin (torsionAngle P (rightTorsionIdx k)) := by
        field_simp [hsR]
        linarith [hR.1]
      rw [hR.2, hy2]
      have htrig := Real.sin_sq_add_cos_sq (torsionAngle P (rightTorsionIdx k))
      field_simp [hsR]
      linear_combination halfTurningTan P (currFrameIdx (rightTorsionIdx k)) * htrig
    rw [← hyR, ← hyL, currFrameIdx_leftTorsionIdx]
  · intro hcompat
    refine ⟨compatibleBinormalCoeff (halfTurningTan P) (torsionAngle P), ?_⟩
    exact isCompatibleRotationSeq_compatibleBinormalCoeff
      (fun j => sin_torsionAngle_ne_zero P j (hφ j).1 (hφ j).2) hcompat

/-- For $n = 3$ (four vertices), the finite-step compatibility condition is vacuous, so every
Frenet polygon with $\phi_0 \notin \{0, \pi\}$ is automatically a non-orthogonal discrete general
helix. -/
theorem isNonOrthogonalDiscreteGeneralHelix_of_three {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P)
    (hφ : torsionAngle P ⟨0, by decide⟩ ≠ 0 ∧ torsionAngle P ⟨0, by decide⟩ ≠ π) :
    IsFiniteStepCompatible (halfTurningTan P) (torsionAngle P) ∧
      IsNonOrthogonalDiscreteGeneralHelix P := by
  have hcompat : IsFiniteStepCompatible (halfTurningTan P) (torsionAngle P) := fun k => Fin.elim0 k
  have hφ' : ∀ j : Fin (3 - 2), torsionAngle P j ≠ 0 ∧ torsionAngle P j ≠ π := fun j => by
    obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (Fin.val_eq_zero j)
    exact hφ
  exact ⟨hcompat,
    (isNonOrthogonalDiscreteGeneralHelix_iff_isFiniteStepCompatible le_rfl hP hφ').mpr hcompat⟩

/-- The reconstructed oriented helical direction
$U_i = (T_i - x_i N_i + y_i B_i) / \sqrt{1 + x_i^2 + y_i^2}$. -/
noncomputable def reconstructedAxisDir {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) : ℝ³ :=
  (√(1 + halfTurningTan P i ^ 2 + y i ^ 2))⁻¹ • conservedFrameVec P y i

/-- Definitional unfolding of `reconstructedAxisDir`. -/
lemma reconstructedAxisDir_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    reconstructedAxisDir P y i =
      (√(1 + halfTurningTan P i ^ 2 + y i ^ 2))⁻¹ • conservedFrameVec P y i :=
  rfl

/-- The reconstructed cosine $\cos \alpha = 1 / \sqrt{1 + x_i^2 + y_i^2}$ of the acute
tangent-direction angle $\alpha$. -/
noncomputable def reconstructedCosAlpha {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) : ℝ :=
  (√(1 + halfTurningTan P i ^ 2 + y i ^ 2))⁻¹

/-- Definitional unfolding of `reconstructedCosAlpha`. -/
lemma reconstructedCosAlpha_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    reconstructedCosAlpha P y i = (√(1 + halfTurningTan P i ^ 2 + y i ^ 2))⁻¹ :=
  rfl

/-- **Helical direction and angle reconstruction**: under the finite-step compatibility
hypotheses with $n \ge 3$ and $y = \mathrm{compatibleBinormalCoeff}(x, \phi)$, the vectors
$Q_i$, `reconstructedAxisDir P y i`, and `reconstructedCosAlpha P y i` are all constant in $i$,
give the unique oriented helical direction $U$ with $\langle T_k, U \rangle > 0$, satisfy
$\cos \alpha = \mathrm{reconstructedCosAlpha}(P, y, i)$ for $\alpha \in (0, \pi/2)$, and match
any helical direction up to sign. -/
theorem reconstructedAxisDir_spec {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P)
    (hφ : ∀ j : Fin (n - 2), torsionAngle P j ≠ 0 ∧ torsionAngle P j ≠ π)
    (hcompat : IsFiniteStepCompatible (halfTurningTan P) (torsionAngle P)) :
    let y := compatibleBinormalCoeff (halfTurningTan P) (torsionAngle P)
    ∃ (Q U : ℝ³) (c α : ℝ),
      Q ≠ 0 ∧ ‖U‖ = 1 ∧ c ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioo 0 (π / 2) ∧
      Real.cos α = c ∧ U = ‖Q‖⁻¹ • Q ∧
      (∀ i : Fin (n - 1),
        conservedFrameVec P y i = Q ∧
        reconstructedAxisDir P y i = U ∧
        reconstructedCosAlpha P y i = c ∧
        Real.arccos (reconstructedCosAlpha P y i) = α) ∧
      (∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) ∧
      ∀ {U' : ℝ³} {c' : ℝ}, ‖U'‖ = 1 → (∀ k : Fin n, ⟪unitEdgeTangent P k, U'⟫ = c') →
        Submodule.span ℝ {U'} = Submodule.span ℝ {Q} ∧ (0 < c' → U' = U) := by
  intro y
  have hy_compat : IsCompatibleBinormalCoeffs P y :=
    isCompatibleRotationSeq_compatibleBinormalCoeff
      (fun j => sin_torsionAngle_ne_zero P j (hφ j).1 (hφ j).2) hcompat
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Q, hQ⟩ := (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn2 hP y).mp hy_compat
  have hQne := conservedFrameVec_ne_zero_of_const hn2 hP hQ
  have hnorm_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQne
  let U : ℝ³ := ‖Q‖⁻¹ • Q
  let c : ℝ := ‖Q‖⁻¹
  let α : ℝ := Real.arccos c
  have hU_norm : ‖U‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hT_const : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c := by
    intro k
    rw [real_inner_smul_right, real_inner_comm,
      inner_conservedFrameVec_eq_one_of_const hn2 hP hQ k, mul_one]
  have hc_lt_one : c < 1 := by
    have habs := abs_helicalConst_lt_one_of_isFrenetPolygonalCurve hn2 hP hU_norm hT_const
    exact (abs_lt.mp habs).2
  have hc_mem : c ∈ Set.Ioo 0 1 := ⟨inv_pos.mpr hnorm_pos, hc_lt_one⟩
  have hα_mem : α ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arccos_pos.mpr hc_lt_one, Real.arccos_lt_pi_div_two.mpr hc_mem.1⟩
  have hcos_α : Real.cos α = c := Real.cos_arccos (by linarith [hc_mem.1]) hc_lt_one.le
  have hsqrt : ∀ i : Fin (n - 1), √(1 + halfTurningTan P i ^ 2 + y i ^ 2) = ‖Q‖ := by
    intro i
    rw [← norm_sq_conservedFrameVec hP y i, hQ i, Real.sqrt_sq hnorm_pos.le]
  refine ⟨Q, U, c, α, hQne, hU_norm, hc_mem, hα_mem, hcos_α, rfl, fun i => ?_, hT_const, ?_⟩
  · refine ⟨hQ i, ?_, ?_, ?_⟩
    · rw [reconstructedAxisDir_def, hsqrt i, hQ i]
    · rw [reconstructedCosAlpha_def, hsqrt i]
    · rw [reconstructedCosAlpha_def, hsqrt i]
  · intro U' c' hU' hc'
    let j0 : Fin (n - 2) := ⟨0, by omega⟩
    have hc'_ne : c' ≠ 0 := by
      intro h0
      rw [h0] at hc'
      exact not_orthogonal_helicalDirection_of_torsionAngle_ne_pi hP (hφ j0).1 (hφ j0).2 hU' hc'
    let y' : Fin (n - 1) → ℝ := fun i => c'⁻¹ * ⟪U', discreteBinormal P i⟫
    have hconst' := (helicalDirection_eq_smul_conservedVector hn2 hP hc'_ne hc').1
    have hy'_compat : IsCompatibleBinormalCoeffs P y' :=
      (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn2 hP y').mpr ⟨c'⁻¹ • U', hconst'⟩
    have hy_eq : y' = y :=
      isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi hP hy'_compat hy_compat (hφ j0).2
    have hQ' : ∀ i : Fin (n - 1), conservedFrameVec P y' i = Q := fun i => by
      rw [hy_eq, hQ i]
    have hQ_eq : c'⁻¹ • U' = Q := by
      have h0 : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn2⟩
      rw [← hconst' h0, hQ' h0]
    have hU'_eq : U' = c' • Q := by rw [← hQ_eq, smul_smul, mul_inv_cancel₀ hc'_ne, one_smul]
    have hspan : Submodule.span ℝ {U'} = Submodule.span ℝ {Q} :=
      ((helicalDirection_eq_smul_conservedVector hn2 hP hc'_ne hc').2 hQ').2
    refine ⟨hspan, fun hc'_pos => ?_⟩
    have hc'_norm : c' * ‖Q‖ = 1 := by
      simpa [hU'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc'_pos] using hU'
    have hc'_eq : c' = c := by
      have h1 : c' * ‖Q‖ = c * ‖Q‖ := by
        simpa [c, inv_mul_cancel₀ hnorm_pos.ne'] using hc'_norm
      exact mul_right_cancel₀ hnorm_pos.ne' h1
    rw [hU'_eq, hc'_eq]

/-- **Helical direction and angle reconstruction (helix form)**: for any non-orthogonal discrete
general helix with $n \ge 3$ and $\phi_j \notin \{0, \pi\}$, `reconstructedAxisDir` and
`reconstructedCosAlpha` recover the unique positive oriented helical direction $U$, acute helix
angle $\alpha$, and one-dimensional axis line $\mathbb{R}Q$. -/
theorem reconstructedAxisDir_spec_of_helix {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P)
    (hφ : ∀ j : Fin (n - 2), torsionAngle P j ≠ 0 ∧ torsionAngle P j ≠ π)
    (hhel : IsNonOrthogonalDiscreteGeneralHelix P) :
    let y := compatibleBinormalCoeff (halfTurningTan P) (torsionAngle P)
    ∃ (Q U : ℝ³) (c α : ℝ),
      Q ≠ 0 ∧ ‖U‖ = 1 ∧ c ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioo 0 (π / 2) ∧
      Real.cos α = c ∧ U = ‖Q‖⁻¹ • Q ∧
      (∀ i : Fin (n - 1),
        conservedFrameVec P y i = Q ∧
        reconstructedAxisDir P y i = U ∧
        reconstructedCosAlpha P y i = c ∧
        Real.arccos (reconstructedCosAlpha P y i) = α) ∧
      (∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) ∧
      ∀ {U' : ℝ³} {c' : ℝ}, ‖U'‖ = 1 → (∀ k : Fin n, ⟪unitEdgeTangent P k, U'⟫ = c') →
        Submodule.span ℝ {U'} = Submodule.span ℝ {Q} ∧ (0 < c' → U' = U) :=
  reconstructedAxisDir_spec hn hP hφ
    ((isNonOrthogonalDiscreteGeneralHelix_iff_isFiniteStepCompatible hn hP hφ).mp hhel)

end FiniteStepAndAxisReconstruction

section PhaseParametrization

/-- Phase parametrization predicate for discrete Frenet data $(\theta, \phi)$:
$\alpha \in (0, \pi/2)$, $\psi_i \in (-\pi/2, \pi/2)$, $\tan(\theta_i/2) = \tan\alpha\cos\psi_i$,
and $\phi_j \equiv \pi - \psi_j - \psi_{j+1} \pmod{2\pi}$. -/
def IsPhaseParametrization {n : ℕ} (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (α : ℝ)
    (ψ : Fin (n - 1) → ℝ) : Prop :=
  α ∈ Set.Ioo 0 (π / 2) ∧
    (∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2)) ∧
    (∀ i : Fin (n - 1), Real.tan (θ i / 2) = Real.tan α * Real.cos (ψ i)) ∧
    (∀ j : Fin (n - 2),
      (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle))

/-- Definitional unfolding of `IsPhaseParametrization`. -/
lemma isPhaseParametrization_def {n : ℕ} (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (α : ℝ)
    (ψ : Fin (n - 1) → ℝ) :
    IsPhaseParametrization θ φ α ψ ↔
      α ∈ Set.Ioo 0 (π / 2) ∧
        (∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2)) ∧
        (∀ i : Fin (n - 1), Real.tan (θ i / 2) = Real.tan α * Real.cos (ψ i)) ∧
        (∀ j : Fin (n - 2),
          (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle)) :=
  Iff.rfl

private lemma cos_sin_angle_eq {φ ψ₁ ψ₂ : ℝ}
    (h : (φ : Real.Angle) = ((π - ψ₁ - ψ₂ : ℝ) : Real.Angle)) :
    Real.cos φ = -Real.cos (ψ₁ + ψ₂) ∧ Real.sin φ = Real.sin (ψ₁ + ψ₂) := by
  have hcos : Real.cos φ = Real.cos (π - (ψ₁ + ψ₂)) := by
    rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe, show π - ψ₁ - ψ₂ = π - (ψ₁ + ψ₂) by ring]
  have hsin : Real.sin φ = Real.sin (π - (ψ₁ + ψ₂)) := by
    rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe, show π - ψ₁ - ψ₂ = π - (ψ₁ + ψ₂) by ring]
  rw [Real.cos_pi_sub] at hcos
  rw [Real.sin_pi_sub] at hsin
  exact ⟨hcos, hsin⟩

private lemma angle_eq_of_cos_sin_pi_sub {φ ψ₁ ψ₂ : ℝ}
    (hcos : Real.cos φ = -Real.cos (ψ₁ + ψ₂)) (hsin : Real.sin φ = Real.sin (ψ₁ + ψ₂)) :
    (φ : Real.Angle) = ((π - ψ₁ - ψ₂ : ℝ) : Real.Angle) := by
  apply Real.Angle.cos_sin_inj
  · rw [show π - ψ₁ - ψ₂ = π - (ψ₁ + ψ₂) by ring, Real.cos_pi_sub, hcos]
  · rw [show π - ψ₁ - ψ₂ = π - (ψ₁ + ψ₂) by ring, Real.sin_pi_sub, hsin]

private lemma isCompatibleRotationSeq_of_phase {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {α : ℝ} {ψ : Fin (n - 1) → ℝ}
    (hx : ∀ i, x i = Real.tan α * Real.cos (ψ i))
    (hφ : ∀ j, (φ j : Real.Angle) =
      ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle)) :
    IsCompatibleRotationSeq x φ (fun i => Real.tan α * Real.sin (ψ i)) := by
  intro j
  obtain ⟨hcos, hsin⟩ := cos_sin_angle_eq (hφ j)
  have hp := hx (prevFrameIdx j)
  have hc := hx (currFrameIdx j)
  rw [hp, hc, hcos, hsin]
  have hsc : Real.sin (ψ (currFrameIdx j)) ^ 2 + Real.cos (ψ (currFrameIdx j)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [Real.cos_add, Real.sin_add]
  refine ⟨?_, ?_⟩
  · linear_combination Real.tan α * Real.cos (ψ (prevFrameIdx j)) * hsc
  · linear_combination -Real.tan α * Real.sin (ψ (prevFrameIdx j)) * hsc

private lemma phase_of_isCompatibleRotationSeq {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {y : Fin (n - 1) → ℝ} (hx_pos : ∀ i : Fin (n - 1), 0 < x i)
    (hy : IsCompatibleRotationSeq x φ y) {r : ℝ} (hr_pos : 0 < r)
    (hr_sq : ∀ i : Fin (n - 1), x i ^ 2 + y i ^ 2 = r ^ 2) :
    let α : ℝ := Real.arctan r
    let ψ : Fin (n - 1) → ℝ := fun i => Complex.arg ⟨x i, y i⟩
    α ∈ Set.Ioo 0 (π / 2) ∧ Real.tan α = r ∧
      (∀ i, ψ i ∈ Set.Ioo (-(π / 2)) (π / 2)) ∧
      (∀ i, x i = Real.tan α * Real.cos (ψ i)) ∧
      (∀ i, y i = Real.tan α * Real.sin (ψ i)) ∧
      (∀ j, (φ j : Real.Angle) =
        ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle)) := by
  intro α ψ
  have hα_pos : 0 < α := Real.arctan_pos.mpr hr_pos
  have hα_lt : α < π / 2 := Real.arctan_lt_pi_div_two r
  have htanα : Real.tan α = r := Real.tan_arctan r
  have hnorm : ∀ i : Fin (n - 1), ‖(⟨x i, y i⟩ : ℂ)‖ = r := fun i => by
    have hsq : ‖(⟨x i, y i⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [← sq] using hr_sq i
    nlinarith [norm_nonneg (⟨x i, y i⟩ : ℂ)]
  have hne : ∀ i : Fin (n - 1), (⟨x i, y i⟩ : ℂ) ≠ 0 := fun i => by
    rw [← norm_ne_zero_iff, hnorm i]
    exact hr_pos.ne'
  have hψ_mem : ∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2) := fun i =>
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hx_pos i)))
  have hx_eq : ∀ i, x i = Real.tan α * Real.cos (ψ i) := fun i => by
    rw [htanα, Complex.cos_arg (hne i), hnorm i]
    field_simp [hr_pos.ne']
  have hy_eq : ∀ i, y i = Real.tan α * Real.sin (ψ i) := fun i => by
    rw [htanα, Complex.sin_arg, hnorm i]
    field_simp [hr_pos.ne']
  have hφ_eq : ∀ j : Fin (n - 2),
      (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle) := by
    intro j
    apply angle_eq_of_cos_sin_pi_sub
    · have h1 := (hy j).1
      have h2 := (hy j).2
      rw [hx_eq (prevFrameIdx j), hx_eq (currFrameIdx j), hy_eq (currFrameIdx j), htanα] at h1
      rw [hx_eq (currFrameIdx j), hy_eq (prevFrameIdx j), hy_eq (currFrameIdx j), htanα] at h2
      rw [Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq (ψ (currFrameIdx j))
      have hmul : r * Real.cos (φ j) = -r * (Real.cos (ψ (prevFrameIdx j)) *
          Real.cos (ψ (currFrameIdx j)) - Real.sin (ψ (prevFrameIdx j)) *
          Real.sin (ψ (currFrameIdx j))) := by
        linear_combination -Real.cos (ψ (currFrameIdx j)) * h1 -
          Real.sin (ψ (currFrameIdx j)) * h2 - r * Real.cos (φ j) * hsc
      exact mul_left_cancel₀ hr_pos.ne' (by linarith)
    · have h1 := (hy j).1
      have h2 := (hy j).2
      rw [hx_eq (prevFrameIdx j), hx_eq (currFrameIdx j), hy_eq (currFrameIdx j), htanα] at h1
      rw [hx_eq (currFrameIdx j), hy_eq (prevFrameIdx j), hy_eq (currFrameIdx j), htanα] at h2
      rw [Real.sin_add]
      have hsc := Real.sin_sq_add_cos_sq (ψ (currFrameIdx j))
      have hmul : r * Real.sin (φ j) = r * (Real.sin (ψ (prevFrameIdx j)) *
          Real.cos (ψ (currFrameIdx j)) + Real.cos (ψ (prevFrameIdx j)) *
          Real.sin (ψ (currFrameIdx j))) := by
        linear_combination Real.sin (ψ (currFrameIdx j)) * h1 -
          Real.cos (ψ (currFrameIdx j)) * h2 - r * Real.sin (φ j) * hsc
      exact mul_left_cancel₀ hr_pos.ne' hmul
  exact ⟨⟨hα_pos, hα_lt⟩, htanα, hψ_mem, hx_eq, hy_eq, hφ_eq⟩

/-- **Complete phase characterization (polygon form)**: a Frenet polygonal curve with $n \ge 3$
is a discrete general helix with non-orthogonal axis if and only if its turning and torsion angles
admit a phase parametrization `IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ`. -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      ∃ α ψ, IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ := by
  have hn2 : 2 ≤ n := by omega
  constructor
  · intro hhel
    obtain ⟨U, hU, c, hc_pos, hc⟩ :=
      exists_positive_helical_direction_of_isNonOrthogonalDiscreteGeneralHelix hhel
    let y : Fin (n - 1) → ℝ := fun i => c⁻¹ * ⟪U, discreteBinormal P i⟫
    have hconst := (helicalDirection_eq_smul_conservedVector hn2 hP hc_pos.ne' hc).1
    have hy_compat : IsCompatibleBinormalCoeffs P y :=
      (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn2 hP y).mpr ⟨c⁻¹ • U, hconst⟩
    have hc_lt_one : c < 1 :=
      (abs_lt.mp (abs_helicalConst_lt_one_of_isFrenetPolygonalCurve hn2 hP hU hc)).2
    let r : ℝ := √(1 - c ^ 2) / c
    have hc2_pos : 0 < 1 - c ^ 2 := sub_pos.mpr (by nlinarith [hc_pos, hc_lt_one])
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hc2_pos) hc_pos
    have hr_sq : ∀ i : Fin (n - 1), halfTurningTan P i ^ 2 + y i ^ 2 = r ^ 2 := by
      intro i
      have hq : ‖conservedFrameVec P y i‖ ^ 2 = ‖c⁻¹ • U‖ ^ 2 := by rw [hconst i]
      rw [norm_sq_conservedFrameVec hP y i, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hc_pos, hU, mul_one] at hq
      have hr2 : r ^ 2 = c⁻¹ ^ 2 - 1 := by
        dsimp [r]
        rw [div_pow, Real.sq_sqrt hc2_pos.le]
        field_simp [hc_pos.ne']
      linarith
    obtain ⟨hα, -, hψ_mem, hx_eq, -, hφ_eq⟩ :=
      phase_of_isCompatibleRotationSeq (halfTurningTan_pos hP) hy_compat hr_pos hr_sq
    exact ⟨Real.arctan r, fun i => Complex.arg ⟨halfTurningTan P i, y i⟩,
      hα, hψ_mem, hx_eq, hφ_eq⟩
  · rintro ⟨α, ψ, -, -, hx_eq, hφ_eq⟩
    rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn2 hP]
    exact ⟨fun i => Real.tan α * Real.sin (ψ i),
      isCompatibleRotationSeq_of_phase hx_eq hφ_eq⟩

/-- **Complete phase characterization (Frenet-data realizability form)**: prescribed Frenet data
`θ : Fin (n - 1) → ℝ` in $(0, \pi)$ and `φ : Fin (n - 2) → ℝ` in $(-\pi, \pi]$ with $n \ge 3$
arise from a non-orthogonal discrete general helix if and only if they admit a phase
parametrization `IsPhaseParametrization θ φ α ψ`. -/
theorem exists_frenet_helix_iff_exists_phaseParametrization {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    (∃ P : Fin (n + 1) → ℝ³,
        IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
          IsNonOrthogonalDiscreteGeneralHelix P) ↔
      ∃ α ψ, IsPhaseParametrization θ φ α ψ := by
  constructor
  · rintro ⟨P, hP, rfl, rfl, hhel⟩
    exact (isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization hn hP).mp hhel
  · rintro ⟨α, ψ, hparam⟩
    let ℓ : Fin n → ℝ := fun _ => 1
    let T₁ : ℝ³ := WithLp.toLp 2 ![1, 0, 0]
    let N₁ : ℝ³ := WithLp.toLp 2 ![0, 1, 0]
    let B₁ : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
    have hf : InnerProductGeometry.IsRightHandedFrame3 T₁ N₁ B₁ := by
      rw [InnerProductGeometry.isRightHandedFrame3_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hsq : ‖T₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [T₁]
        nlinarith [norm_nonneg T₁]
      · have hsq : ‖N₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [N₁]
        nlinarith [norm_nonneg N₁]
      · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        norm_num [T₁, N₁, Fin.sum_univ_three, dotProduct]
      · ext k
        fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
          InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two,
          T₁, N₁, B₁]
    obtain ⟨hP, -, -, hturn, htor, -, -, -⟩ :=
      exists_polygon_of_frenetData (by omega) 0 (fun _ => one_pos) hf hθ hφ
    refine ⟨reconstructPolygon 0 ℓ T₁ N₁ B₁ θ φ, hP, hturn, htor, ?_⟩
    rw [isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization hn hP, hturn, htor]
    exact ⟨α, ψ, hparam⟩

/-- For a fixed oriented helical direction $U$ with $\langle T_k, U \rangle = c > 0$, the phase
parameters $(\alpha, \psi)$ matching $U$ via $\cos\alpha = c$ and
$\tan\alpha\sin\psi_i = c^{-1}\langle U, B_i\rangle$ exist and are uniquely determined by $U$. -/
theorem phaseParametrization_unique_for_direction {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) :
    ∃! p : ℝ × (Fin (n - 1) → ℝ),
      IsPhaseParametrization (turningAngle P) (torsionAngle P) p.1 p.2 ∧
        Real.cos p.1 = c ∧
        ∀ i : Fin (n - 1), Real.tan p.1 * Real.sin (p.2 i) = c⁻¹ * ⟪U, discreteBinormal P i⟫ := by
  have hn2 : 2 ≤ n := by omega
  let y : Fin (n - 1) → ℝ := fun i => c⁻¹ * ⟪U, discreteBinormal P i⟫
  have hconst := (helicalDirection_eq_smul_conservedVector hn2 hP hc_pos.ne' hc).1
  have hy_compat : IsCompatibleBinormalCoeffs P y :=
    (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn2 hP y).mpr ⟨c⁻¹ • U, hconst⟩
  have hc_lt_one : c < 1 :=
    (abs_lt.mp (abs_helicalConst_lt_one_of_isFrenetPolygonalCurve hn2 hP hU hc)).2
  let r : ℝ := √(1 - c ^ 2) / c
  have hc2_pos : 0 < 1 - c ^ 2 := sub_pos.mpr (by nlinarith [hc_pos, hc_lt_one])
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hc2_pos) hc_pos
  have hr_sq : ∀ i : Fin (n - 1), halfTurningTan P i ^ 2 + y i ^ 2 = r ^ 2 := by
    intro i
    have hq : ‖conservedFrameVec P y i‖ ^ 2 = ‖c⁻¹ • U‖ ^ 2 := by rw [hconst i]
    rw [norm_sq_conservedFrameVec hP y i, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hc_pos, hU, mul_one] at hq
    have hr2 : r ^ 2 = c⁻¹ ^ 2 - 1 := by
      dsimp [r]; rw [div_pow, Real.sq_sqrt hc2_pos.le]; field_simp [hc_pos.ne']
    linarith
  obtain ⟨hα, -, hψ_mem, hx_eq, hy_eq, hφ_eq⟩ :=
    phase_of_isCompatibleRotationSeq (halfTurningTan_pos hP) hy_compat hr_pos hr_sq
  let α : ℝ := Real.arctan r
  let ψ : Fin (n - 1) → ℝ := fun i => Complex.arg ⟨halfTurningTan P i, y i⟩
  have hcosα : Real.cos α = c := by
    rw [Real.cos_arctan]
    have h1r : 1 + r ^ 2 = (c⁻¹) ^ 2 := by
      dsimp [r]; rw [div_pow, Real.sq_sqrt hc2_pos.le]; field_simp [hc_pos.ne']; ring
    rw [h1r, Real.sqrt_sq (inv_nonneg.mpr hc_pos.le), div_inv_eq_mul, one_mul]
  refine ⟨(α, ψ), ⟨⟨hα, hψ_mem, hx_eq, hφ_eq⟩, hcosα, fun i => (hy_eq i).symm⟩, ?_⟩
  rintro ⟨α', ψ'⟩ ⟨⟨hα', hψ'_mem, hx', -⟩, hcosα', hy'⟩
  have hα_eq : α' = α := Real.injOn_cos ⟨hα'.1.le, by linarith [hα'.2, Real.pi_pos]⟩
    ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ (hcosα'.trans hcosα.symm)
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  have hψ_eq : ψ' = ψ := by
    ext i
    have hx'' : halfTurningTan P i = Real.tan α * Real.cos (ψ' i) := by
      rw [halfTurningTan_def, hx' i, hα_eq]
    have hy'' : y i = Real.tan α * Real.sin (ψ' i) := by
      dsimp only [y]
      rw [← hy' i, hα_eq]
    have hz : (⟨halfTurningTan P i, y i⟩ : ℂ) =
        (Real.tan α : ℂ) * (Complex.cos (ψ' i) + Complex.sin (ψ' i) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero, hx'']
      · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, add_zero, zero_add, hy'']
    have hmem_ioc : ψ' i ∈ Set.Ioc (-π) π :=
      ⟨by linarith [(hψ'_mem i).1, Real.pi_pos], by linarith [(hψ'_mem i).2, Real.pi_pos]⟩
    have harg := Complex.arg_mul_cos_add_sin_mul_I htan_pos hmem_ioc
    exact ((congrArg Complex.arg hz).trans harg).symm
  exact Prod.ext hα_eq hψ_eq

private lemma compatible_rot_diff_prev_iff_curr {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {y y' : Fin (n - 1) → ℝ} (hy : IsCompatibleRotationSeq x φ y)
    (hy' : IsCompatibleRotationSeq x φ y') (j : Fin (n - 2)) :
    y (prevFrameIdx j) = y' (prevFrameIdx j) ↔ y (currFrameIdx j) = y' (currFrameIdx j) := by
  have h1 : (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.sin (φ j) = 0 := by
    linarith [(hy j).1, (hy' j).1]
  have h2 : y (prevFrameIdx j) - y' (prevFrameIdx j) =
      (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.cos (φ j) := by
    linarith [(hy j).2, (hy' j).2]
  constructor
  · intro hp
    have hcos : (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.cos (φ j) = 0 := by
      linarith [hp, h2]
    have htrig := Real.sin_sq_add_cos_sq (φ j)
    have hsq : y (currFrameIdx j) - y' (currFrameIdx j) = 0 := by
      linear_combination -(y (currFrameIdx j) - y' (currFrameIdx j)) * htrig +
        Real.sin (φ j) * h1 + Real.cos (φ j) * hcos
    linarith
  · intro hc
    have : y (prevFrameIdx j) - y' (prevFrameIdx j) = 0 := by
      rw [hc, sub_self, zero_mul] at h2; exact h2
    linarith

/-- When at least one torsion angle $\phi_{j_0} \neq \pi$, the phase parametrization
$(\alpha, \psi)$ of $(\theta, \phi)$ is unique. -/
theorem isPhaseParametrization_unique_of_torsionAngle_ne_pi {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π)
    {j₀ : Fin (n - 2)} (hφ0 : φ j₀ ≠ π) {α α' : ℝ} {ψ ψ' : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization θ φ α ψ) (hp' : IsPhaseParametrization θ φ α' ψ') :
    α = α' ∧ ψ = ψ' := by
  let x : Fin (n - 1) → ℝ := fun i => Real.tan (θ i / 2)
  have hx_pos : ∀ i, 0 < x i := fun i =>
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos (hθ i).1)
      (div_lt_div_of_pos_right (hθ i).2 two_pos)
  let y : Fin (n - 1) → ℝ := fun i => Real.tan α * Real.sin (ψ i)
  let y' : Fin (n - 1) → ℝ := fun i => Real.tan α' * Real.sin (ψ' i)
  have hy : IsCompatibleRotationSeq x φ y :=
    isCompatibleRotationSeq_of_phase hp.2.2.1 hp.2.2.2
  have hy' : IsCompatibleRotationSeq x φ y' :=
    isCompatibleRotationSeq_of_phase hp'.2.2.1 hp'.2.2.2
  have hsin0 : Real.sin (φ j₀) ≠ 0 := by
    intro hs0
    have hmem := hφ j₀
    have hzero : φ j₀ = 0 := by
      rcases lt_trichotomy (φ j₀) 0 with hlt | heq | hgt
      · have hpos : 0 < Real.sin (-(φ j₀)) :=
          Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr hlt, by linarith [hmem.1]⟩
        rw [Real.sin_neg, hs0, neg_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact heq
      · have hpos : 0 < Real.sin (φ j₀) :=
          Real.sin_pos_of_mem_Ioo ⟨hgt, lt_of_le_of_ne hmem.2 hφ0⟩
        linarith
    have h1 := (hy j₀).1
    rw [hzero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at h1
    linarith [hx_pos (prevFrameIdx j₀), hx_pos (currFrameIdx j₀)]
  have hj0 : y (currFrameIdx j₀) = y' (currFrameIdx j₀) := by
    have hdiff : (y (currFrameIdx j₀) - y' (currFrameIdx j₀)) * Real.sin (φ j₀) = 0 := by
      linarith [(hy j₀).1, (hy' j₀).1]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hsin0
  have heq_right : ∀ (k : ℕ) (hk : k < n - 1), j₀.1 + 1 ≤ k → y ⟨k, hk⟩ = y' ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ hle; omega
    | succ k ih =>
      intro hk hle
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact (show (⟨k + 1, hk⟩ : Fin (n - 1)) = currFrameIdx j₀ from Fin.ext heq.symm) ▸ hj0
      · have hk0 : k < n - 1 := Nat.lt_of_succ_lt hk
        let j : Fin (n - 2) := ⟨k, by omega⟩
        exact (compatible_rot_diff_prev_iff_curr hy hy' j).mp (ih hk0 (by omega))
  have heq_left : ∀ (d : ℕ) (hk : d ≤ j₀.1 + 1),
      ∀ hlt : j₀.1 + 1 - d < n - 1, y ⟨j₀.1 + 1 - d, hlt⟩ = y' ⟨j₀.1 + 1 - d, hlt⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ hlt
      exact (show (⟨j₀.1 + 1 - 0, hlt⟩ : Fin (n - 1)) = currFrameIdx j₀ from rfl) ▸ hj0
    | succ d ih =>
      intro hk hlt
      have hk' : d ≤ j₀.1 + 1 := Nat.le_of_succ_le hk
      have hlt' : j₀.1 + 1 - d < n - 1 := by omega
      let j : Fin (n - 2) := ⟨j₀.1 + 1 - (d + 1), by omega⟩
      have hp_eq : prevFrameIdx j = ⟨j₀.1 + 1 - (d + 1), hlt⟩ := rfl
      have hc_eq : currFrameIdx j = ⟨j₀.1 + 1 - d, hlt'⟩ := by ext; simp [j]; omega
      rw [← hp_eq]
      exact (compatible_rot_diff_prev_iff_curr hy hy' j).mpr (hc_eq ▸ ih hk' hlt')
  have hy_eq : y = y' := by
    ext i
    rcases le_or_gt (j₀.1 + 1) i.1 with hge | hlt
    · exact heq_right i.1 i.2 hge
    · let d := j₀.1 + 1 - i.1
      have hd : d ≤ j₀.1 + 1 := Nat.sub_le _ _
      have hlt' : j₀.1 + 1 - d < n - 1 := by omega
      have hfin : (⟨j₀.1 + 1 - d, hlt'⟩ : Fin (n - 1)) = i := by ext; dsimp [d]; omega
      rw [← hfin]
      exact heq_left d hd hlt'
  have i0 : Fin (n - 1) := ⟨0, by omega⟩
  have htan_sq : Real.tan α ^ 2 = Real.tan α' ^ 2 := by
    have hxy : x i0 ^ 2 + y i0 ^ 2 = x i0 ^ 2 + y' i0 ^ 2 := by rw [hy_eq]
    have hx0 : x i0 = Real.tan α * Real.cos (ψ i0) := hp.2.2.1 i0
    have hx0' : x i0 = Real.tan α' * Real.cos (ψ' i0) := hp'.2.2.1 i0
    have h1 : x i0 ^ 2 + y i0 ^ 2 = Real.tan α ^ 2 := by
      dsimp [y]; rw [hx0]; linear_combination Real.tan α ^ 2 * Real.sin_sq_add_cos_sq (ψ i0)
    have h2 : x i0 ^ 2 + y' i0 ^ 2 = Real.tan α' ^ 2 := by
      dsimp [y']; rw [hx0']; linear_combination Real.tan α' ^ 2 * Real.sin_sq_add_cos_sq (ψ' i0)
    linarith
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hp.1.1 hp.1.2
  have htan_pos' : 0 < Real.tan α' := Real.tan_pos_of_pos_of_lt_pi_div_two hp'.1.1 hp'.1.2
  have htan_eq : Real.tan α = Real.tan α' := by nlinarith
  have hα_eq : α = α' := Real.injOn_tan
    ⟨by linarith [hp.1.1, Real.pi_pos], hp.1.2⟩ ⟨by linarith [hp'.1.1, Real.pi_pos], hp'.1.2⟩
    htan_eq
  refine ⟨hα_eq, funext fun i => ?_⟩
  have hsin_eq : Real.sin (ψ i) = Real.sin (ψ' i) := by
    have hyeq := congrFun hy_eq i
    dsimp [y, y'] at hyeq
    rw [hα_eq] at hyeq
    exact mul_left_cancel₀ htan_pos'.ne' hyeq
  exact Real.injOn_sin
    ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.le⟩ ⟨(hp'.2.1 i).1.le, (hp'.2.1 i).2.le⟩ hsin_eq

/-- When at least one torsion angle $\phi_{j_0} \neq \pi$, any two oriented helical directions
$(U, c)$ and $(U', c')$ with $c, c' > 0$ coincide ($U = U'$ and $c = c'$). -/
theorem helicalDirection_unique_of_torsionAngle_ne_pi {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {j₀ : Fin (n - 2)}
    (hφ0 : torsionAngle P j₀ ≠ π) {U U' : ℝ³} (hU : ‖U‖ = 1) (hU' : ‖U'‖ = 1)
    {c c' : ℝ} (hc_pos : 0 < c) (hc'_pos : 0 < c')
    (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c)
    (hc' : ∀ k : Fin n, ⟪unitEdgeTangent P k, U'⟫ = c') : U = U' ∧ c = c' := by
  let y : Fin (n - 1) → ℝ := fun i => c⁻¹ * ⟪U, discreteBinormal P i⟫
  let y' : Fin (n - 1) → ℝ := fun i => c'⁻¹ * ⟪U', discreteBinormal P i⟫
  have hconst := (helicalDirection_eq_smul_conservedVector hn hP hc_pos.ne' hc).1
  have hconst' := (helicalDirection_eq_smul_conservedVector hn hP hc'_pos.ne' hc').1
  have hy := (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP y).mpr ⟨c⁻¹ • U, hconst⟩
  have hy' :=
    (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP y').mpr ⟨c'⁻¹ • U', hconst'⟩
  have hy_eq := isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi hP hy hy' hφ0
  have i0 : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn⟩
  have hQ1 : conservedFrameVec P y i0 = c⁻¹ • U := hconst i0
  have hQ2 : conservedFrameVec P y' i0 = c'⁻¹ • U' := hconst' i0
  have hQ_eq : c⁻¹ • U = c'⁻¹ • U' := by rw [← hQ1, ← hQ2, hy_eq]
  have hnorm_eq : c⁻¹ = c'⁻¹ := by
    have h := congrArg norm hQ_eq
    simpa [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, abs_of_pos hc'_pos,
      hU, hU'] using h
  have hc_eq : c = c' := inv_inj.mp hnorm_eq
  rw [← hc_eq] at hQ_eq
  have hU_eq : U = U' := smul_right_injective ℝ³ (inv_ne_zero hc_pos.ne') hQ_eq
  exact ⟨hU_eq, hc_eq⟩

private lemma add_eq_zero_of_mem_Ioo_of_angle_eq_zero {a b : ℝ}
    (ha : a ∈ Set.Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h : ((a + b : ℝ) : Real.Angle) = 0) : a + b = 0 := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hk0 : k = 0 := by
    rcases le_or_gt k (-1) with hk1 | hk1
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      nlinarith [ha.1, hb.1, Real.pi_pos]
    · rcases le_or_gt 1 k with hk2 | hk2
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith [ha.2, hb.2, Real.pi_pos]
      · omega
  rw [hk0, Int.cast_zero, mul_zero, sub_zero] at hk
  exact hk

/-- On the fully alternating locus ($\phi_j = \pi$ for all $j$), any phase parametrization forces
a constant turning angle $\theta_{j+1} = \theta_j$. -/
theorem turningAngle_const_of_all_torsionAngle_eq_pi {n : ℕ} {θ : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) {φ : Fin (n - 2) → ℝ}
    (hpi : ∀ j : Fin (n - 2), φ j = π) {α : ℝ} {ψ : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization θ φ α ψ) (j : Fin (n - 2)) :
    θ (currFrameIdx j) = θ (prevFrameIdx j) := by
  obtain ⟨hcos, -⟩ := cos_sin_angle_eq (hp.2.2.2 j)
  rw [hpi j, Real.cos_pi] at hcos
  have hcadd : Real.cos (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) = 1 := by linarith
  have hsum : ψ (prevFrameIdx j) + ψ (currFrameIdx j) = 0 := by
    have h1 := hp.2.1 (prevFrameIdx j)
    have h2 := hp.2.1 (currFrameIdx j)
    have hcos_eq : Real.Angle.cos ((ψ (prevFrameIdx j) + ψ (currFrameIdx j) : ℝ) : Real.Angle) =
        Real.cos 0 := by
      rw [Real.Angle.cos_coe]
      exact hcadd.trans Real.cos_zero.symm
    rcases Real.Angle.cos_eq_real_cos_iff_eq_or_eq_neg.mp hcos_eq with heq | heq
    · rw [Real.Angle.coe_zero] at heq
      exact add_eq_zero_of_mem_Ioo_of_angle_eq_zero h1 h2 heq
    · rw [Real.Angle.coe_zero, neg_zero] at heq
      exact add_eq_zero_of_mem_Ioo_of_angle_eq_zero h1 h2 heq
  have hψ : ψ (currFrameIdx j) = -ψ (prevFrameIdx j) := by linarith
  have hx : Real.tan (θ (currFrameIdx j) / 2) = Real.tan (θ (prevFrameIdx j) / 2) := by
    rw [hp.2.2.1, hp.2.2.1, hψ, Real.cos_neg]
  have h1 := hθ (currFrameIdx j)
  have h2 := hθ (prevFrameIdx j)
  have hinj := Real.injOn_tan
    ⟨by linarith [h1.1, Real.pi_pos], div_lt_div_of_pos_right h1.2 two_pos⟩
    ⟨by linarith [h2.1, Real.pi_pos], div_lt_div_of_pos_right h2.2 two_pos⟩ hx
  linarith

/-- On the fully alternating locus ($\phi_j = \pi$ for every $j$), any non-orthogonal discrete
general helix admits a one-parameter family of distinct positive oriented helical directions
parametrized injectively by $\mathbb{R}$. -/
theorem helicalDirections_infinite_of_all_torsionAngle_eq_pi {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hpi : ∀ j : Fin (n - 2), torsionAngle P j = π)
    (hhel : IsNonOrthogonalDiscreteGeneralHelix P) :
    ∃ f : ℝ → {U : ℝ³ // ‖U‖ = 1 ∧ ∃ c > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c},
      Function.Injective f := by
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn hP] at hhel
  rcases hhel with ⟨y₀, hy₀⟩
  have hx : ∀ j : Fin (n - 2),
      halfTurningTan P (currFrameIdx j) = halfTurningTan P (prevFrameIdx j) :=
    ((isCompatibleBinormalCoeffs_of_all_torsionAngle_eq_pi_iff hpi y₀).mp hy₀).1
  let i0 : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn⟩
  let Q : ℝ → ℝ³ := fun t => conservedFrameVec P (fun i => (-1 : ℝ) ^ i.1 * t) i0
  have hQ : ∀ t (i : Fin (n - 1)),
      conservedFrameVec P (fun m => (-1 : ℝ) ^ m.1 * t) i = Q t := by
    intro t
    obtain ⟨Q', hQ'⟩ := (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP _).mp
      (isCompatibleBinormalCoeffs_alternating_family hpi hx t)
    intro i
    rw [hQ' i, ← hQ' i0]
  let f : ℝ → {U : ℝ³ // ‖U‖ = 1 ∧ ∃ c > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c} :=
    fun t =>
      let hspec := hasHelicalDirection_normalized_conservedVector hn hP (hQ t)
      ⟨‖Q t‖⁻¹ • Q t, hspec.1, ‖Q t‖⁻¹, hspec.2.1, hspec.2.2⟩
  refine ⟨f, fun t₁ t₂ hft => ?_⟩
  have hUeq : (f t₁).1 = (f t₂).1 := congrArg Subtype.val hft
  have hdot : ∀ t, ⟪discreteBinormal P i0, (f t).1⟫ = ‖Q t‖⁻¹ * t := by
    intro t
    dsimp [f, Q]
    rw [real_inner_smul_right, inner_discreteBinormal_conservedFrameVec hP]
    simp [i0]
  have h1 := hdot t₁
  have h2 := hdot t₂
  rw [hUeq] at h1
  have hnorm_sq : ∀ t, ‖Q t‖ ^ 2 = 1 + halfTurningTan P i0 ^ 2 + t ^ 2 := by
    intro t
    dsimp [Q]
    rw [norm_sq_conservedFrameVec hP _ i0]
    simp [i0]
  have hpos_norm : ∀ t, 0 < ‖Q t‖ := fun t =>
    norm_pos_iff.mpr (conservedFrameVec_ne_zero_of_const hn hP (hQ t))
  have hsq : (‖Q t₁‖⁻¹ * t₁) ^ 2 = (‖Q t₂‖⁻¹ * t₂) ^ 2 := by rw [← h1, h2]
  have hcross : t₁ ^ 2 * ‖Q t₂‖ ^ 2 = t₂ ^ 2 * ‖Q t₁‖ ^ 2 := by
    have hp1 : ‖Q t₁‖ ≠ 0 := (hpos_norm t₁).ne'
    have hp2 : ‖Q t₂‖ ≠ 0 := (hpos_norm t₂).ne'
    field_simp [hp1, hp2] at hsq
    linarith
  rw [hnorm_sq t₁, hnorm_sq t₂] at hcross
  have htsq : t₁ ^ 2 = t₂ ^ 2 := by
    have hA : 0 < 1 + halfTurningTan P i0 ^ 2 := by positivity
    nlinarith
  have hnorm_eq : ‖Q t₁‖ = ‖Q t₂‖ := by
    have hsq_eq : ‖Q t₁‖ ^ 2 = ‖Q t₂‖ ^ 2 := by rw [hnorm_sq t₁, hnorm_sq t₂, htsq]
    nlinarith [hpos_norm t₁, hpos_norm t₂]
  rw [hnorm_eq] at h1
  have hmul : ‖Q t₂‖⁻¹ * t₁ = ‖Q t₂‖⁻¹ * t₂ := h1.symm.trans h2
  exact mul_left_cancel₀ (inv_ne_zero (hpos_norm t₂).ne') hmul

/-- **Backtracking torsion-angle remark**: in the phase parametrization setting for a Frenet
polygonal curve $P$, a step has torsion angle $\phi_j = \pi$ if and only if the phases negate
($\psi_{j+1} = -\psi_j$), and if and only if the outgoing and previous incoming tangents coincide
($T_{j+1} = T_{j-1}$). -/
theorem backtracking_torsionAngle_eq_pi_iff {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {α : ℝ} {ψ : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ) (j : Fin (n - 2)) :
    (torsionAngle P j = π ↔ ψ (currFrameIdx j) = -ψ (prevFrameIdx j)) ∧
      (torsionAngle P j = π ↔
        unitEdgeTangent P (currEdgeIdx (currFrameIdx j)) =
          unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j))) := by
  have hphase : torsionAngle P j = π ↔ ψ (currFrameIdx j) = -ψ (prevFrameIdx j) := by
    constructor
    · intro hpi
      have hang := hp.2.2.2 j
      rw [hpi, show (π - ψ (prevFrameIdx j) - ψ (currFrameIdx j)) =
          π - (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) by ring, Real.Angle.coe_sub] at hang
      have hzero : ((ψ (prevFrameIdx j) + ψ (currFrameIdx j) : ℝ) : Real.Angle) = 0 :=
        sub_eq_self.mp hang.symm
      have hsum := add_eq_zero_of_mem_Ioo_of_angle_eq_zero
        (hp.2.1 (prevFrameIdx j)) (hp.2.1 (currFrameIdx j)) hzero
      linarith
    · intro hψ
      have hang := hp.2.2.2 j
      rw [hψ, sub_neg_eq_add, sub_add_cancel] at hang
      have hmem := torsionAngle_mem_Ioc P j
      rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem, hang, Real.Angle.toReal_pi]
  refine ⟨hphase, ⟨fun hpi => ?_, fun hT => ?_⟩⟩
  · have hψ : ψ (currFrameIdx j) = -ψ (prevFrameIdx j) := hphase.mp hpi
    have htan : Real.tan (turningAngle P (currFrameIdx j) / 2) =
        Real.tan (turningAngle P (prevFrameIdx j) / 2) := by
      rw [hp.2.2.1, hp.2.2.1, hψ, Real.cos_neg]
    have h1 := turningAngle_mem_Ioo hP (currFrameIdx j)
    have h2 := turningAngle_mem_Ioo hP (prevFrameIdx j)
    have hinj := Real.injOn_tan
      ⟨by linarith [h1.1, Real.pi_pos], div_lt_div_of_pos_right h1.2 two_pos⟩
      ⟨by linarith [h2.1, Real.pi_pos], div_lt_div_of_pos_right h2.2 two_pos⟩ htan
    have htheta : turningAngle P (currFrameIdx j) = turningAngle P (prevFrameIdx j) := by
      linarith
    exact curr_unitEdgeTangent_succ_eq_prev_of_torsionAngle_eq_pi hP j hpi htheta
  · rw [torsionAngle_eq_pi_iff_discreteBinormal_eq_neg hP j]
    have hcr : InnerProductGeometry.cross3
        (unitEdgeTangent P (prevEdgeIdx (currFrameIdx j)))
        (unitEdgeTangent P (currEdgeIdx (currFrameIdx j))) =
        -InnerProductGeometry.cross3
          (unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)))
          (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))) := by
      rw [prevEdgeIdx_currFrameIdx j, hT, InnerProductGeometry.cross3_anticomm]
    rw [discreteBinormal_def, discreteBinormal_def, hcr, norm_neg, smul_neg]

end PhaseParametrization

end Papers.arxiv_2609_00673
