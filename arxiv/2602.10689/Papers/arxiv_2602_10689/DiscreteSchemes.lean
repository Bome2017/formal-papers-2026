module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10689.CayleyStep
public import Papers.arxiv_2602_10689.DiscreteLaplacian

/-!
# Structure-Preserving Time-Stepping Schemes for the Landau–Lifshitz–Gilbert Equation

Formalization in Lean 4 (under standard Lean axioms) of the Crank–Nicolson semi-discretizations
(Schemes I, II, III), the Gauss–Seidel projection method (GSPM), the undamped and damped
structure-preserving Methods A and B, and the four-stage full LLG structure-preserving method
with unconditional pointwise and multi-step Euclidean norm conservation from Section 3 of Changjian
Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure Preserving Method for
The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`, https://arxiv.org/abs/2602.10689).

## Main declarations

All declarations live in `Papers.«arxiv-2602.10689»`:

- **Preliminary Crank–Nicolson semi-discretizations (Schemes I, II, III)**:
  `IsUndampedCNExplicitLapStep`, `existsUnique_isUndampedCNExplicitLapStep`,
  `dotProduct_self_eq_of_isUndampedCNExplicitLapStep`, `IsUndampedCNImplicitLapStep`,
  `dotProduct_self_eq_of_isUndampedCNImplicitLapStep`, `IsUndampedCNSemiImplicitStep`,
  `isUndampedCNSemiImplicitStep_iff_scalar_system`,
  `existsUnique_isUndampedCNSemiImplicitStep`, `dotProduct_self_eq_of_isUndampedCNSemiImplicitStep`,
  `undampedCNSemiImplicitPredictor`.
- **Gauss–Seidel projection method (GSPM)**:
  `gspmLaplacianSweep`, `gspmResolventSweep`, `gspmLaplacianSweep_eq_gspmResolventSweep`,
  `sphericalProjectVec`, `dotProduct_sphericalProjectVec_self`, `sphericalProjectField`,
  `gspmStep`.
- **Undamped structure-preserving Methods A and B and line 475–479 discrepancy**:
  `gaussSeidelPredictor`, `gaussSeidelPredictorPrinted`, `gaussSeidelPredictor_sub_printed`,
  `undampedPreservingUpdate`, `undampedMethodAStep`, `dotProduct_self_undampedMethodAStep`,
  `undampedMethodBStep`, `dotProduct_self_undampedMethodBStep`, `undampedMethodBStepPrinted`,
  `undampedMethodBStepPrinted_not_norm_preserving`.
- **Damped zero-source preserving step and Methods A and B**:
  `IsDampedPreservingStep`, `dampedPrecessionAxis`,
  `isDampedPreservingStep_iff_isCrankNicolsonPrecessionStep`,
  `isDampedPreservingStep_iff_eq_explicitCayleyMatrix`, `existsUnique_isDampedPreservingStep`,
  `dotProduct_self_eq_of_isDampedPreservingStep`, `dampedMethodAStep`,
  `dotProduct_self_dampedMethodAStep`, `dampedMethodBStep`, `dotProduct_self_dampedMethodBStep`.
- **Four-stage full LLG structure-preserving method and multi-step norm conservation**:
  `fullLLGResolvent`, `fullLLGGaussSeidelPredictor`,
  `fullLLGDampingStep`, `fullLLGDampingStep_eq_iff`, `fullLLGDoubleDiffusionStep`,
  `fullLLGPreservingUpdate`, `dotProduct_self_fullLLGPreservingUpdate`, `fullLLGStep`,
  `dotProduct_self_fullLLGStep`, `gridNormSq_fullLLGStep`, `fullLLGIterate`,
  `dotProduct_self_fullLLGIterate`, `gridNormSq_fullLLGIterate`, `fullLLGStep_const_of_zero_source`.

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`), Section 3
  ("Proposed method"), lines 335–677:
  - Scheme I (`\label{eq-CN_2}`, lines 337–341): `IsUndampedCNExplicitLapStep`.
  - Scheme II (`\label{eq-CN_3}`, lines 342–346): `IsUndampedCNImplicitLapStep`.
  - Scheme III (`\label{eq-CN_4}`, lines 347–385): `IsUndampedCNSemiImplicitStep`,
    `isUndampedCNSemiImplicitStep_iff_scalar_system`, `undampedCNSemiImplicitPredictor`.
  - Gauss–Seidel projection method (lines 387–408): `gspmLaplacianSweep`, `gspmResolventSweep`,
    `gspmLaplacianSweep_eq_gspmResolventSweep`, `gspmStep`.
  - Undamped structure-preserving Method A (lines 410–434) and Method B (lines 453–481):
    `undampedMethodAStep`, `undampedMethodBStep`.
  - Damped Crank–Nicolson step `\label{eq-CN_4-1}` (lines 541–545), damped Method A
    (lines 545–575), and damped Method B (lines 612–646): `IsDampedPreservingStep`,
    `dampedMethodAStep`, `dampedMethodBStep`.
  - Full LLG four-stage structure-preserving method (lines 655–677): `fullLLGResolvent`,
    `fullLLGGaussSeidelPredictor`, `fullLLGDampingStep`, `fullLLGDoubleDiffusionStep`,
    `fullLLGPreservingUpdate`, `fullLLGStep`, `fullLLGIterate`.

## Formalization notes

1. In `arXiv:2602.10689v1`, Section 3 (lines 475–479), the preserving iteration of undamped
   Method B uses the double-diffused iterate `Δ_h m^{*,n+1}` on the left-hand matrix (lines 467–471)
   while retaining `Δ_h \tilde{m}^{n+1}` from Method A on the right-hand vector (lines 475–479).
   `undampedMethodBStepPrinted_not_norm_preserving` gives a concrete `Fin 2` witness where this
   asymmetric formula fails to preserve unit Euclidean length, whereas `undampedMethodBStep`
   (using `Δ_h m^{*,n+1}` on both sides) preserves unit length at every grid node.
2. In lines 415, 458, 550, 617, and 660, the second Gauss–Seidel sweep equation prints
   `\tilde{m}_1^{n+1} \cdot m_3^n` in place of `\tilde{g}_1^{n+1} \cdot m_3^n` (compare GSPM
   line 406); `gaussSeidelPredictor_sub_printed` quantifies the `O(Δt)` difference while both
   variants preserve exact nodal Euclidean norms in the subsequent preserving step.
3. In line 555 (damping step of damped Method A),
   `m_i^{*,n+1} = \tilde{m}_i^{n+1} + a \alpha \Delta t \Delta_h m_i^{*,n+1}` carries a
   typographical coefficient `a` before `\alpha` (compare line 622 where `a = 1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2602_10689

/-! ### 1. Preliminary Crank–Nicolson Semi-Discretizations (Schemes I, II, III) -/

section PreliminarySchemes

variable {V : Type*} [Fintype V]

/-- **Scheme I** (`\label{eq-CN_2}`, line 339): explicit-in-Laplacian Crank–Nicolson discretization
`(mNext - mPrev) / dt = -((mNext + mPrev) / 2) × (L mPrev)` for `m_t = -m × Δm`. -/
def IsUndampedCNExplicitLapStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev mNext : GridField V) : Prop :=
  ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mPrev x) (mPrev x) (mNext x)

theorem isUndampedCNExplicitLapStep_def (L : Matrix V V ℝ) (dt : ℝ) (mPrev mNext : GridField V) :
    IsUndampedCNExplicitLapStep L dt mPrev mNext ↔
      ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mPrev x) (mPrev x) (mNext x) :=
  Iff.rfl

/-- Divided-difference form of Scheme I for `dt ≠ 0`. -/
theorem isUndampedCNExplicitLapStep_iff_div_dt (L : Matrix V V ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (mPrev mNext : GridField V) :
    IsUndampedCNExplicitLapStep L dt mPrev mNext ↔
      ∀ x : V, (1 / dt) • (mNext x - mPrev x) =
        -(((1 / 2 : ℝ) • (mNext x + mPrev x)) ⨯₃ applyGridMatrix L mPrev x) := by
  simp_rw [isUndampedCNExplicitLapStep_def, isCrankNicolsonPrecessionStep_iff_div_dt hdt]

/-- Closed-form Rodrigues–Cayley characterization of Scheme I. -/
theorem isUndampedCNExplicitLapStep_iff_eq_explicitCayleyMatrix (L : Matrix V V ℝ) (dt : ℝ)
    (mPrev mNext : GridField V) :
    IsUndampedCNExplicitLapStep L dt mPrev mNext ↔
      ∀ x : V, mNext x = explicitCayleyMatrix (dt / 2) (applyGridMatrix L mPrev x) *ᵥ mPrev x := by
  simp_rw [isUndampedCNExplicitLapStep_def,
    isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix]

/-- Unconditional existence and uniqueness of the Scheme I update for every `L` and `dt`. -/
theorem existsUnique_isUndampedCNExplicitLapStep (L : Matrix V V ℝ) (dt : ℝ)
    (mPrev : GridField V) :
    ∃! mNext, IsUndampedCNExplicitLapStep L dt mPrev mNext := by
  simp_rw [isUndampedCNExplicitLapStep_iff_eq_explicitCayleyMatrix]
  refine ⟨fun x ↦ explicitCayleyMatrix (dt / 2) (applyGridMatrix L mPrev x) *ᵥ mPrev x,
    fun _ ↦ rfl, fun mNext hm ↦ funext hm⟩

/-- Unconditional pointwise Euclidean norm preservation for Scheme I. -/
theorem dotProduct_self_eq_of_isUndampedCNExplicitLapStep {L : Matrix V V ℝ} {dt : ℝ}
    {mPrev mNext : GridField V} (h : IsUndampedCNExplicitLapStep L dt mPrev mNext) (x : V) :
    mNext x ⬝ᵥ mNext x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isCrankNicolsonPrecessionStep (h x)

/-- Unconditional discrete $L^2$ norm preservation for Scheme I. -/
theorem gridNormSq_eq_of_isUndampedCNExplicitLapStep {L : Matrix V V ℝ} {dt : ℝ}
    {mPrev mNext : GridField V} (h : IsUndampedCNExplicitLapStep L dt mPrev mNext) :
    gridNormSq mNext = gridNormSq mPrev :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_self_eq_of_isUndampedCNExplicitLapStep h x

/-- **Scheme II** (`\label{eq-CN_3}`, line 344): fully implicit Crank–Nicolson discretization
`(mNext - mPrev) / dt = -((mNext + mPrev) / 2) × (L mNext)` for `m_t = -m × Δm`. -/
def IsUndampedCNImplicitLapStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev mNext : GridField V) : Prop :=
  ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mNext x) (mPrev x) (mNext x)

theorem isUndampedCNImplicitLapStep_def (L : Matrix V V ℝ) (dt : ℝ) (mPrev mNext : GridField V) :
    IsUndampedCNImplicitLapStep L dt mPrev mNext ↔
      ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mNext x) (mPrev x) (mNext x) :=
  Iff.rfl

/-- Divided-difference form of Scheme II for `dt ≠ 0`. -/
theorem isUndampedCNImplicitLapStep_iff_div_dt (L : Matrix V V ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (mPrev mNext : GridField V) :
    IsUndampedCNImplicitLapStep L dt mPrev mNext ↔
      ∀ x : V, (1 / dt) • (mNext x - mPrev x) =
        -(((1 / 2 : ℝ) • (mNext x + mPrev x)) ⨯₃ applyGridMatrix L mNext x) := by
  simp_rw [isUndampedCNImplicitLapStep_def, isCrankNicolsonPrecessionStep_iff_div_dt hdt]

/-- Any solution of Scheme II preserves the pointwise Euclidean norm at every grid node. -/
theorem dotProduct_self_eq_of_isUndampedCNImplicitLapStep {L : Matrix V V ℝ} {dt : ℝ}
    {mPrev mNext : GridField V} (h : IsUndampedCNImplicitLapStep L dt mPrev mNext) (x : V) :
    mNext x ⬝ᵥ mNext x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isCrankNicolsonPrecessionStep (h x)

/-- Any solution of Scheme II preserves the discrete $L^2$ norm. -/
theorem gridNormSq_eq_of_isUndampedCNImplicitLapStep {L : Matrix V V ℝ} {dt : ℝ}
    {mPrev mNext : GridField V} (h : IsUndampedCNImplicitLapStep L dt mPrev mNext) :
    gridNormSq mNext = gridNormSq mPrev :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_self_eq_of_isUndampedCNImplicitLapStep h x

/-- **Scheme III** (`\label{eq-CN_4}`, line 349): semi-implicit Crank–Nicolson step using a
predictor `mTilde`: `(mNext - mPrev) / dt = -((mNext + mPrev) / 2) × (L mTilde)`. -/
def IsUndampedCNSemiImplicitStep (L : Matrix V V ℝ) (dt : ℝ)
    (mTilde mPrev mNext : GridField V) : Prop :=
  ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mTilde x) (mPrev x) (mNext x)

theorem isUndampedCNSemiImplicitStep_def (L : Matrix V V ℝ) (dt : ℝ)
    (mTilde mPrev mNext : GridField V) :
    IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext ↔
      ∀ x : V, IsCrankNicolsonPrecessionStep dt (applyGridMatrix L mTilde x) (mPrev x) (mNext x) :=
  Iff.rfl

/-- Divided-difference form of Scheme III for `dt ≠ 0`. -/
theorem isUndampedCNSemiImplicitStep_iff_div_dt (L : Matrix V V ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (mTilde mPrev mNext : GridField V) :
    IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext ↔
      ∀ x : V, (1 / dt) • (mNext x - mPrev x) =
        -(((1 / 2 : ℝ) • (mNext x + mPrev x)) ⨯₃ applyGridMatrix L mTilde x) := by
  simp_rw [isUndampedCNSemiImplicitStep_def, isCrankNicolsonPrecessionStep_iff_div_dt hdt]

/-- Componentwise `3 × 3` nodal linear system characterization of Scheme III (lines 353–367). -/
theorem isUndampedCNSemiImplicitStep_iff_scalar_system (L : Matrix V V ℝ) (dt : ℝ)
    (mTilde mPrev mNext : GridField V) :
    IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext ↔
      ∀ x : V,
        let w := applyGridMatrix L mTilde x
        mNext x 0 + (dt / 2) * w 2 * mNext x 1 - (dt / 2) * w 1 * mNext x 2 =
          mPrev x 0 + (dt / 2) * (w 1 * mPrev x 2 - w 2 * mPrev x 1) ∧
        -(dt / 2) * w 2 * mNext x 0 + mNext x 1 + (dt / 2) * w 0 * mNext x 2 =
          mPrev x 1 + (dt / 2) * (w 2 * mPrev x 0 - w 0 * mPrev x 2) ∧
        (dt / 2) * w 1 * mNext x 0 - (dt / 2) * w 0 * mNext x 1 + mNext x 2 =
          mPrev x 2 + (dt / 2) * (w 0 * mPrev x 1 - w 1 * mPrev x 0) := by
  simp_rw [isUndampedCNSemiImplicitStep_def, isCrankNicolsonPrecessionStep_iff_matrix_eq,
    one_add_half_dt_crossRightMatrix_mulVec_eq_iff]

/-- Closed-form Rodrigues–Cayley characterization of Scheme III. -/
theorem isUndampedCNSemiImplicitStep_iff_eq_explicitCayleyMatrix (L : Matrix V V ℝ) (dt : ℝ)
    (mTilde mPrev mNext : GridField V) :
    IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext ↔
      ∀ x : V, mNext x = explicitCayleyMatrix (dt / 2) (applyGridMatrix L mTilde x) *ᵥ mPrev x := by
  simp_rw [isUndampedCNSemiImplicitStep_def,
    isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix]

/-- Unconditional existence and uniqueness of the Scheme III update for any predictor `mTilde`. -/
theorem existsUnique_isUndampedCNSemiImplicitStep (L : Matrix V V ℝ) (dt : ℝ)
    (mTilde mPrev : GridField V) :
    ∃! mNext, IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext := by
  simp_rw [isUndampedCNSemiImplicitStep_iff_eq_explicitCayleyMatrix]
  refine ⟨fun x ↦ explicitCayleyMatrix (dt / 2) (applyGridMatrix L mTilde x) *ᵥ mPrev x,
    fun _ ↦ rfl, fun mNext hm ↦ funext hm⟩

/-- Unconditional pointwise Euclidean norm preservation for Scheme III. -/
theorem dotProduct_self_eq_of_isUndampedCNSemiImplicitStep {L : Matrix V V ℝ} {dt : ℝ}
    {mTilde mPrev mNext : GridField V} (h : IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext)
    (x : V) :
    mNext x ⬝ᵥ mNext x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isCrankNicolsonPrecessionStep (h x)

/-- Unconditional discrete $L^2$ norm preservation for Scheme III. -/
theorem gridNormSq_eq_of_isUndampedCNSemiImplicitStep {L : Matrix V V ℝ} {dt : ℝ}
    {mTilde mPrev mNext : GridField V} (h : IsUndampedCNSemiImplicitStep L dt mTilde mPrev mNext) :
    gridNormSq mNext = gridNormSq mPrev :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_self_eq_of_isUndampedCNSemiImplicitStep h x

/-- Backward-Euler resolvent predictor `mTilde = (I - k L)⁻¹ mPrev` from line 368. -/
noncomputable def undampedCNSemiImplicitPredictor [DecidableEq V] (L : Matrix V V ℝ) (k : ℝ)
    (mPrev : GridField V) : GridField V :=
  applyResolvent L k mPrev

theorem undampedCNSemiImplicitPredictor_def [DecidableEq V] (L : Matrix V V ℝ) (k : ℝ)
    (mPrev : GridField V) :
    undampedCNSemiImplicitPredictor L k mPrev = applyResolvent L k mPrev :=
  rfl

end PreliminarySchemes

/-! ### 2. Gauss–Seidel Projection Method (GSPM) -/

section GSPM

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Laplacian form of the Gauss–Seidel sweep (lines 389–393):
`m₁* = m₁ + dt (L g₂) m₃ - dt (L g₃) m₂`, then `m₂*` using `g₁* = (I - dt L)⁻¹ m₁*`, then `m₃*`
using `g₁*` and `g₂* = (I - dt L)⁻¹ m₂*`. -/
noncomputable def gspmLaplacianSweep (L : Matrix V V ℝ) (dt : ℝ) (m : GridField V) :
    GridField V :=
  let R := discreteResolvent L dt
  let g2 : V → ℝ := R *ᵥ fun y ↦ m y 1
  let g3 : V → ℝ := R *ᵥ fun y ↦ m y 2
  let m1 : V → ℝ := fun x ↦ m x 0 + dt * (L *ᵥ g2) x * m x 2 - dt * (L *ᵥ g3) x * m x 1
  let g1' : V → ℝ := R *ᵥ m1
  let m2 : V → ℝ := fun x ↦ m x 1 + dt * (L *ᵥ g3) x * m1 x - dt * (L *ᵥ g1') x * m x 2
  let g2' : V → ℝ := R *ᵥ m2
  let m3 : V → ℝ := fun x ↦ m x 2 + dt * (L *ᵥ g1') x * m2 x - dt * (L *ᵥ g2') x * m1 x
  fun x ↦ ![m1 x, m2 x, m3 x]

/-- Simplified resolvent form of the Gauss–Seidel sweep (lines 404–408):
`m₁* = m₁ + g₂ m₃ - g₃ m₂`, `m₂* = m₂ + g₃ m₁* - g₁* m₃`, `m₃* = m₃ + g₁* m₂* - g₂* m₁*`. -/
noncomputable def gspmResolventSweep (L : Matrix V V ℝ) (dt : ℝ) (m : GridField V) :
    GridField V :=
  let R := discreteResolvent L dt
  let g2 : V → ℝ := R *ᵥ fun y ↦ m y 1
  let g3 : V → ℝ := R *ᵥ fun y ↦ m y 2
  let m1 : V → ℝ := fun x ↦ m x 0 + g2 x * m x 2 - g3 x * m x 1
  let g1' : V → ℝ := R *ᵥ m1
  let m2 : V → ℝ := fun x ↦ m x 1 + g3 x * m1 x - g1' x * m x 2
  let g2' : V → ℝ := R *ᵥ m2
  let m3 : V → ℝ := fun x ↦ m x 2 + g1' x * m2 x - g2' x * m1 x
  fun x ↦ ![m1 x, m2 x, m3 x]

private lemma dt_mul_mulVec_discreteResolvent_eq {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : V → ℝ) (x : V) :
    dt * (L *ᵥ (discreteResolvent L dt *ᵥ u)) x = (discreteResolvent L dt *ᵥ u) x - u x := by
  have hrel := congrFun ((discreteResolvent_mulVec_eq_iff hL hdt u _).mp rfl) x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrel
  linarith

private lemma component_laplacian_eq_resolvent {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {dt : ℝ} (hdt : 0 ≤ dt) (m_i u v : V → ℝ) (x : V) :
    m_i x + dt * (L *ᵥ (discreteResolvent L dt *ᵥ u)) x * v x -
        dt * (L *ᵥ (discreteResolvent L dt *ᵥ v)) x * u x =
      m_i x + (discreteResolvent L dt *ᵥ u) x * v x -
        (discreteResolvent L dt *ᵥ v) x * u x := by
  rw [dt_mul_mulVec_discreteResolvent_eq hL hdt u x,
    dt_mul_mulVec_discreteResolvent_eq hL hdt v x]
  ring

/-- Exact algebraic equivalence between the Laplacian form (lines 389–393) and the simplified
resolvent form (lines 404–408) of the Gauss–Seidel sweep for any negative-semidefinite `L` and
`dt ≥ 0`. -/
theorem gspmLaplacianSweep_eq_gspmResolventSweep {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {dt : ℝ} (hdt : 0 ≤ dt) (m : GridField V) :
    gspmLaplacianSweep L dt m = gspmResolventSweep L dt m := by
  let u0 : V → ℝ := fun y ↦ m y 0
  let u1 : V → ℝ := fun y ↦ m y 1
  let u2 : V → ℝ := fun y ↦ m y 2
  let t1_L : V → ℝ := fun x ↦ u0 x + dt * (L *ᵥ (discreteResolvent L dt *ᵥ u1)) x * u2 x -
    dt * (L *ᵥ (discreteResolvent L dt *ᵥ u2)) x * u1 x
  let t1_R : V → ℝ := fun x ↦ u0 x + (discreteResolvent L dt *ᵥ u1) x * u2 x -
    (discreteResolvent L dt *ᵥ u2) x * u1 x
  have h1 : t1_L = t1_R :=
    funext fun x ↦ component_laplacian_eq_resolvent hL hdt u0 u1 u2 x
  let t2_L : V → ℝ := fun x ↦ u1 x + dt * (L *ᵥ (discreteResolvent L dt *ᵥ u2)) x * t1_L x -
    dt * (L *ᵥ (discreteResolvent L dt *ᵥ t1_L)) x * u2 x
  let t2_R : V → ℝ := fun x ↦ u1 x + (discreteResolvent L dt *ᵥ u2) x * t1_R x -
    (discreteResolvent L dt *ᵥ t1_R) x * u2 x
  have h2 : t2_L = t2_R := by
    dsimp only [t2_L, t2_R]
    rw [h1]
    exact funext fun x ↦ component_laplacian_eq_resolvent hL hdt u1 u2 t1_R x
  let t3_L : V → ℝ := fun x ↦ u2 x + dt * (L *ᵥ (discreteResolvent L dt *ᵥ t1_L)) x * t2_L x -
    dt * (L *ᵥ (discreteResolvent L dt *ᵥ t2_L)) x * t1_L x
  let t3_R : V → ℝ := fun x ↦ u2 x + (discreteResolvent L dt *ᵥ t1_R) x * t2_R x -
    (discreteResolvent L dt *ᵥ t2_R) x * t1_R x
  have h3 : t3_L = t3_R := by
    dsimp only [t3_L, t3_R]
    rw [h1, h2]
    exact funext fun x ↦ component_laplacian_eq_resolvent hL hdt u2 t1_R t2_R x
  ext x k
  fin_cases k
  · exact congrFun h1 x
  · exact congrFun h2 x
  · exact congrFun h3 x

/-- Spherical projection `v ↦ v / ‖v‖₂` on `Fin 3 → ℝ` (line 394). -/
noncomputable def sphericalProjectVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (v ⬝ᵥ v)) • v

theorem sphericalProjectVec_def (v : Fin 3 → ℝ) :
    sphericalProjectVec v = (1 / Real.sqrt (v ⬝ᵥ v)) • v :=
  rfl

/-- Every nonzero vector `v : Fin 3 → ℝ` projects onto the Euclidean unit sphere. -/
theorem dotProduct_sphericalProjectVec_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    sphericalProjectVec v ⬝ᵥ sphericalProjectVec v = 1 := by
  have hpos : 0 < v ⬝ᵥ v := by
    have hnn : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact lt_of_le_of_ne hnn fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm)
  rw [sphericalProjectVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsq : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  calc
    1 / Real.sqrt (v ⬝ᵥ v) * (1 / Real.sqrt (v ⬝ᵥ v) * (v ⬝ᵥ v))
      = (v ⬝ᵥ v) / Real.sqrt (v ⬝ᵥ v) ^ 2 := by ring
    _ = 1 := by rw [hsq, div_self hpos.ne']

/-- Pointwise spherical projection of a discrete vector grid field. -/
noncomputable def sphericalProjectField (u : GridField V) : GridField V :=
  fun x ↦ sphericalProjectVec (u x)

/-- One complete step of the Gauss–Seidel projection method (GSPM, lines 387–408). -/
noncomputable def gspmStep (L : Matrix V V ℝ) (dt : ℝ) (m : GridField V) : GridField V :=
  sphericalProjectField (gspmResolventSweep L dt m)

end GSPM

/-! ### 3. Undamped Structure-Preserving Methods A and B -/

section UndampedMethods

variable {V : Type*} [Fintype V]

/-- Crank–Nicolson norm-preserving update driven by a predictor field `mHat`:
`mNext x = explicitCayleyMatrix (dt / 2) (applyGridMatrix L mHat x) *ᵥ mPrev x`. -/
noncomputable def undampedPreservingUpdate (L : Matrix V V ℝ) (dt : ℝ)
    (mHat mPrev : GridField V) : GridField V :=
  fun x ↦ explicitCayleyMatrix (dt / 2) (applyGridMatrix L mHat x) *ᵥ mPrev x

/-- `undampedPreservingUpdate` solves the semi-implicit Crank–Nicolson step (Scheme III). -/
theorem isUndampedCNSemiImplicitStep_undampedPreservingUpdate (L : Matrix V V ℝ) (dt : ℝ)
    (mHat mPrev : GridField V) :
    IsUndampedCNSemiImplicitStep L dt mHat mPrev (undampedPreservingUpdate L dt mHat mPrev) :=
  (isUndampedCNSemiImplicitStep_iff_eq_explicitCayleyMatrix L dt mHat mPrev _).mpr fun _ ↦ rfl

/-- Unconditional pointwise Euclidean norm preservation of `undampedPreservingUpdate`. -/
theorem dotProduct_self_undampedPreservingUpdate (L : Matrix V V ℝ) (dt : ℝ)
    (mHat mPrev : GridField V) (x : V) :
    undampedPreservingUpdate L dt mHat mPrev x ⬝ᵥ undampedPreservingUpdate L dt mHat mPrev x =
      mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isUndampedCNSemiImplicitStep
    (isUndampedCNSemiImplicitStep_undampedPreservingUpdate L dt mHat mPrev) x

/-- Unconditional discrete $L^2$ norm preservation of `undampedPreservingUpdate`. -/
theorem gridNormSq_undampedPreservingUpdate (L : Matrix V V ℝ) (dt : ℝ)
    (mHat mPrev : GridField V) :
    gridNormSq (undampedPreservingUpdate L dt mHat mPrev) = gridNormSq mPrev :=
  gridNormSq_eq_of_isUndampedCNSemiImplicitStep
    (isUndampedCNSemiImplicitStep_undampedPreservingUpdate L dt mHat mPrev)

section WithDecidableEq

variable [DecidableEq V]

/-- Consistent Gauss–Seidel predictor for `m_t = -m × Δm`, coinciding with `gspmResolventSweep`. -/
noncomputable def gaussSeidelPredictor (L : Matrix V V ℝ) (dt : ℝ) (m : GridField V) :
    GridField V :=
  gspmResolventSweep L dt m

/-- Gauss–Seidel predictor as literally printed in lines 413–417 and 456–460, where the second
line uses `\tilde{m}_1^{n+1} \cdot m_3^n` in place of `\tilde{g}_1^{n+1} \cdot m_3^n`. -/
noncomputable def gaussSeidelPredictorPrinted (L : Matrix V V ℝ) (dt : ℝ) (m : GridField V) :
    GridField V :=
  let R := discreteResolvent L dt
  let g2 : V → ℝ := R *ᵥ fun y ↦ m y 1
  let g3 : V → ℝ := R *ᵥ fun y ↦ m y 2
  let m1 : V → ℝ := fun x ↦ m x 0 + g2 x * m x 2 - g3 x * m x 1
  let g1' : V → ℝ := R *ᵥ m1
  let m2 : V → ℝ := fun x ↦ m x 1 + g3 x * m1 x - m1 x * m x 2
  let g2' : V → ℝ := R *ᵥ m2
  let m3 : V → ℝ := fun x ↦ m x 2 + g1' x * m2 x - g2' x * m1 x
  fun x ↦ ![m1 x, m2 x, m3 x]

/-- Exact difference between `gaussSeidelPredictor` and `gaussSeidelPredictorPrinted` in
component 1 (`-dt * (L *ᵥ \tilde{g}_1)_x * m_{x,2}`). -/
theorem gaussSeidelPredictor_sub_printed_one {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {dt : ℝ} (hdt : 0 ≤ dt) (m : GridField V) (x : V) :
    gaussSeidelPredictor L dt m x 1 - gaussSeidelPredictorPrinted L dt m x 1 =
      -(dt * (L *ᵥ (discreteResolvent L dt *ᵥ fun y ↦ gaussSeidelPredictor L dt m y 0)) x *
        m x 2) := by
  simp only [gaussSeidelPredictor, gspmResolventSweep, gaussSeidelPredictorPrinted,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [dt_mul_mulVec_discreteResolvent_eq hL hdt]
  ring

/-- **Structure-preserving Method A without damping** (lines 410–434):
Gauss–Seidel sweep `mTilde` followed by the Crank–Nicolson preserving step driven by `L mTilde`. -/
noncomputable def undampedMethodAStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V) :
    GridField V :=
  undampedPreservingUpdate L dt (gaussSeidelPredictor L dt mPrev) mPrev

/-- Unconditional pointwise Euclidean norm preservation for undamped Method A. -/
theorem dotProduct_self_undampedMethodAStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V)
    (x : V) :
    undampedMethodAStep L dt mPrev x ⬝ᵥ undampedMethodAStep L dt mPrev x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_undampedPreservingUpdate L dt _ mPrev x

/-- Unconditional discrete $L^2$ norm preservation for undamped Method A. -/
theorem gridNormSq_undampedMethodAStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V) :
    gridNormSq (undampedMethodAStep L dt mPrev) = gridNormSq mPrev :=
  gridNormSq_undampedPreservingUpdate L dt _ mPrev

/-- **Structure-preserving Method B without damping** (lines 453–481):
Gauss–Seidel sweep `mTilde`, double-diffusion resolvent `mStar = (I - dt L)⁻¹ mTilde`, and
symmetric Crank–Nicolson preserving step driven by `L mStar`. -/
noncomputable def undampedMethodBStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V) :
    GridField V :=
  let mTilde := gaussSeidelPredictor L dt mPrev
  let mStar := applyResolvent L dt mTilde
  undampedPreservingUpdate L dt mStar mPrev

/-- Unconditional pointwise Euclidean norm preservation for undamped Method B. -/
theorem dotProduct_self_undampedMethodBStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V)
    (x : V) :
    undampedMethodBStep L dt mPrev x ⬝ᵥ undampedMethodBStep L dt mPrev x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_undampedPreservingUpdate L dt _ mPrev x

/-- Unconditional discrete $L^2$ norm preservation for undamped Method B. -/
theorem gridNormSq_undampedMethodBStep (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V) :
    gridNormSq (undampedMethodBStep L dt mPrev) = gridNormSq mPrev :=
  gridNormSq_undampedPreservingUpdate L dt _ mPrev

/-- Asymmetric preserving step as literally printed in lines 466–480, where the left matrix uses
`L mStar` while the right vector uses `L mTilde`. -/
noncomputable def undampedMethodBStepPrinted (L : Matrix V V ℝ) (dt : ℝ) (mPrev : GridField V) :
    GridField V :=
  let mTilde := gaussSeidelPredictorPrinted L dt mPrev
  let mStar := applyResolvent L dt mTilde
  fun x ↦
    (1 + (dt / 2) • crossRightMatrix (applyGridMatrix L mStar x))⁻¹ *ᵥ
      ((1 - (dt / 2) • crossRightMatrix (applyGridMatrix L mTilde x)) *ᵥ mPrev x)

/-- Concrete 1D two-node Neumann-grid witness (`N = 2`, `h = 1`, `dt = 2`) showing that
`undampedMethodBStepPrinted` fails to preserve unit Euclidean length at node `0`, whereas
`undampedMethodBStep` preserves `m x ⬝ᵥ m x = 1` at every node. -/
theorem undampedMethodBStepPrinted_not_norm_preserving :
    let L := neumannLaplacianOp1D 2 1
    let m₀ : GridField (Fin 2) := fun i ↦ if i = 0 then ![0, 0, 1] else ![0, 1, 0]
    (∀ x : Fin 2, m₀ x ⬝ᵥ m₀ x = 1) ∧
      (∀ x : Fin 2, undampedMethodBStep L 2 m₀ x ⬝ᵥ undampedMethodBStep L 2 m₀ x = 1) ∧
      undampedMethodBStepPrinted L 2 m₀ 0 ⬝ᵥ
        undampedMethodBStepPrinted L 2 m₀ 0 ≠ 1 := by
  intro L m₀
  have hm₀ : ∀ x : Fin 2, m₀ x ⬝ᵥ m₀ x = 1 := by
    intro x; fin_cases x <;> norm_num [m₀, dotProduct, Fin.sum_univ_three]
  refine ⟨hm₀, fun x ↦ (dotProduct_self_undampedMethodBStep L 2 m₀ x).trans (hm₀ x), ?_⟩
  have hL_eq : L = !![-1, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [L, neumannLaplacianOp1D_def, Matrix.neumannLaplacian1D_apply]
  have h1sub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • L = !![3, -2; -2, 3] := by
    rw [hL_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hR_eq : discreteResolvent L 2 = !![3 / 5, 2 / 5; 2 / 5, 3 / 5] := by
    rw [discreteResolvent_def, h1sub]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  dsimp only [undampedMethodBStepPrinted, gaussSeidelPredictorPrinted]
  rw [applyResolvent_def, applyGridMatrix_def, inv_one_add_smul_crossRightMatrix, hR_eq, hL_eq]
  norm_num [m₀, invOneAddSmulCrossRightMatrix_def, cayleyScaleFactor_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

end WithDecidableEq

end UndampedMethods

/-! ### 4. Damped Zero-Source Methods A and B (`\label{eq-alpha}`, `\label{eq-CN_4-1}`) -/

section DampedMethods

/-- Pointwise damped Crank–Nicolson preserving relation (`\label{eq-CN_4-1}`, line 543):
`mNext - mPrev = -(dt / 2) • ((mNext + mPrev) × w) -
  α (dt / 2) • ((mNext + mPrev) × (mPrev × w))`. -/
def IsDampedPreservingStep (α dt : ℝ) (w mPrev mNext : Fin 3 → ℝ) : Prop :=
  mNext - mPrev =
    -(dt / 2) • ((mNext + mPrev) ⨯₃ w) -
      (α * (dt / 2)) • ((mNext + mPrev) ⨯₃ (mPrev ⨯₃ w))

theorem isDampedPreservingStep_def (α dt : ℝ) (w mPrev mNext : Fin 3 → ℝ) :
    IsDampedPreservingStep α dt w mPrev mNext ↔
      mNext - mPrev =
        -(dt / 2) • ((mNext + mPrev) ⨯₃ w) -
          (α * (dt / 2)) • ((mNext + mPrev) ⨯₃ (mPrev ⨯₃ w)) :=
  Iff.rfl

/-- Effective precession axis `w + α (mPrev × w)` combining gyromagnetic precession and Gilbert
damping in `IsDampedPreservingStep`. -/
def dampedPrecessionAxis (α : ℝ) (w mPrev : Fin 3 → ℝ) : Fin 3 → ℝ :=
  w + α • (mPrev ⨯₃ w)

theorem dampedPrecessionAxis_def (α : ℝ) (w mPrev : Fin 3 → ℝ) :
    dampedPrecessionAxis α w mPrev = w + α • (mPrev ⨯₃ w) :=
  rfl

@[simp]
theorem dampedPrecessionAxis_zero_alpha (w mPrev : Fin 3 → ℝ) :
    dampedPrecessionAxis 0 w mPrev = w := by
  simp [dampedPrecessionAxis_def]

/-- Exact equivalence between `IsDampedPreservingStep α dt w mPrev mNext` and the undamped
Crank–Nicolson precession step `IsCrankNicolsonPrecessionStep dt (dampedPrecessionAxis α w mPrev)
mPrev mNext`. -/
theorem isDampedPreservingStep_iff_isCrankNicolsonPrecessionStep (α dt : ℝ)
    (w mPrev mNext : Fin 3 → ℝ) :
    IsDampedPreservingStep α dt w mPrev mNext ↔
      IsCrankNicolsonPrecessionStep dt (dampedPrecessionAxis α w mPrev) mPrev mNext := by
  rw [isDampedPreservingStep_def, isCrankNicolsonPrecessionStep_iff, dampedPrecessionAxis_def]
  have hrhs :
      -(dt / 2) • ((mNext + mPrev) ⨯₃ w) -
          (α * (dt / 2)) • ((mNext + mPrev) ⨯₃ (mPrev ⨯₃ w)) =
        -(dt / 2) • ((mNext + mPrev) ⨯₃ (w + α • (mPrev ⨯₃ w))) := by
    ext k
    fin_cases k <;>
      simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      ring
  rw [hrhs]

/-- Divided-difference form of `IsDampedPreservingStep` for `dt ≠ 0` (`\label{eq-CN_4-1}`). -/
theorem isDampedPreservingStep_iff_div_dt (α : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (w mPrev mNext : Fin 3 → ℝ) :
    IsDampedPreservingStep α dt w mPrev mNext ↔
      (1 / dt) • (mNext - mPrev) =
        -(((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ w) -
          α • (((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ (mPrev ⨯₃ w)) := by
  rw [isDampedPreservingStep_iff_isCrankNicolsonPrecessionStep,
    isCrankNicolsonPrecessionStep_iff_div_dt hdt, dampedPrecessionAxis_def]
  have hrhs :
      -(((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ (w + α • (mPrev ⨯₃ w))) =
        -(((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ w) -
          α • (((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ (mPrev ⨯₃ w)) := by
    ext k
    fin_cases k <;>
      simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  rw [hrhs]

/-- Closed-form `3 × 3` Rodrigues–Cayley solution of `IsDampedPreservingStep`. -/
theorem isDampedPreservingStep_iff_eq_explicitCayleyMatrix (α dt : ℝ)
    (w mPrev mNext : Fin 3 → ℝ) :
    IsDampedPreservingStep α dt w mPrev mNext ↔
      mNext = explicitCayleyMatrix (dt / 2) (dampedPrecessionAxis α w mPrev) *ᵥ mPrev :=
  (isDampedPreservingStep_iff_isCrankNicolsonPrecessionStep α dt w mPrev mNext).trans
    (isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix dt _ mPrev mNext)

/-- Unconditional existence and uniqueness of `mNext` satisfying `IsDampedPreservingStep` for all
`α, dt : ℝ` and arbitrary `w, mPrev : Fin 3 → ℝ`. -/
theorem existsUnique_isDampedPreservingStep (α dt : ℝ) (w mPrev : Fin 3 → ℝ) :
    ∃! mNext, IsDampedPreservingStep α dt w mPrev mNext := by
  simp_rw [isDampedPreservingStep_iff_eq_explicitCayleyMatrix]
  exact existsUnique_eq

/-- Unconditional pointwise Euclidean norm preservation for `IsDampedPreservingStep`. -/
theorem dotProduct_self_eq_of_isDampedPreservingStep {α dt : ℝ} {w mPrev mNext : Fin 3 → ℝ}
    (h : IsDampedPreservingStep α dt w mPrev mNext) :
    mNext ⬝ᵥ mNext = mPrev ⬝ᵥ mPrev :=
  dotProduct_self_eq_of_isCrankNicolsonPrecessionStep
    ((isDampedPreservingStep_iff_isCrankNicolsonPrecessionStep α dt w mPrev mNext).mp h)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Structure-preserving Method A with damping** (lines 545–575, with `a = 1` in line 555):
Gauss–Seidel sweep `mTilde`, implicit damping diffusion `mStar = (I - α dt L)⁻¹ mTilde`, and
damped Crank–Nicolson preserving update driven by `L mStar`. -/
noncomputable def dampedMethodAStep (L : Matrix V V ℝ) (α dt : ℝ) (mPrev : GridField V) :
    GridField V :=
  let mTilde := gaussSeidelPredictor L dt mPrev
  let mStar := applyResolvent L (α * dt) mTilde
  fun x ↦
    explicitCayleyMatrix (dt / 2)
        (dampedPrecessionAxis α (applyGridMatrix L mStar x) (mPrev x)) *ᵥ
      mPrev x

/-- Unconditional pointwise Euclidean norm preservation for damped Method A. -/
theorem dotProduct_self_dampedMethodAStep (L : Matrix V V ℝ) (α dt : ℝ) (mPrev : GridField V)
    (x : V) :
    dampedMethodAStep L α dt mPrev x ⬝ᵥ dampedMethodAStep L α dt mPrev x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isDampedPreservingStep
    ((isDampedPreservingStep_iff_eq_explicitCayleyMatrix α dt _ (mPrev x) _).mpr rfl)

/-- **Structure-preserving Method B with damping** (lines 612–646):
Gauss–Seidel sweep `mTilde`, damping diffusion `mStar = (I - α dt L)⁻¹ mTilde`, double diffusion
`mStarStar = (I - dt L)⁻¹ mStar`, and damped Crank–Nicolson preserving update driven by
`L mStarStar`. -/
noncomputable def dampedMethodBStep (L : Matrix V V ℝ) (α dt : ℝ) (mPrev : GridField V) :
    GridField V :=
  let mTilde := gaussSeidelPredictor L dt mPrev
  let mStar := applyResolvent L (α * dt) mTilde
  let mStarStar := applyResolvent L dt mStar
  fun x ↦
    explicitCayleyMatrix (dt / 2)
        (dampedPrecessionAxis α (applyGridMatrix L mStarStar x) (mPrev x)) *ᵥ
      mPrev x

/-- Unconditional pointwise Euclidean norm preservation for damped Method B. -/
theorem dotProduct_self_dampedMethodBStep (L : Matrix V V ℝ) (α dt : ℝ) (mPrev : GridField V)
    (x : V) :
    dampedMethodBStep L α dt mPrev x ⬝ᵥ dampedMethodBStep L α dt mPrev x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isDampedPreservingStep
    ((isDampedPreservingStep_iff_eq_explicitCayleyMatrix α dt _ (mPrev x) _).mpr rfl)

/-- Unconditional discrete $L^2$ norm preservation for damped Method B. -/
theorem gridNormSq_dampedMethodBStep (L : Matrix V V ℝ) (α dt : ℝ) (mPrev : GridField V) :
    gridNormSq (dampedMethodBStep L α dt mPrev) = gridNormSq mPrev :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_self_dampedMethodBStep L α dt mPrev x

end DampedMethods

/-! ### 5. Four-Stage Full LLG Structure-Preserving Method (Lines 655–677) -/

section FullLLGPreserving

variable {V : Type*} [Fintype V]

/-- Stage 4 (preserving iteration, lines 673–676):
explicit Rodrigues–Cayley update solving `IsDampedPreservingStep α dt (ε L mStarStar + fStarStar)`
at every grid node. -/
noncomputable def fullLLGPreservingUpdate (L : Matrix V V ℝ) (α ε dt : ℝ)
    (mStarStar fStarStar mPrev : GridField V) : GridField V :=
  fun x ↦
    let hEff := ε • applyGridMatrix L mStarStar x + fStarStar x
    explicitCayleyMatrix (dt / 2) (dampedPrecessionAxis α hEff (mPrev x)) *ᵥ mPrev x

/-- `fullLLGPreservingUpdate` satisfies the full-LLG preserving relation on line 675 at every
grid node `x : V`. -/
theorem isDampedPreservingStep_fullLLGPreservingUpdate (L : Matrix V V ℝ) (α ε dt : ℝ)
    (mStarStar fStarStar mPrev : GridField V) (x : V) :
    IsDampedPreservingStep α dt (ε • applyGridMatrix L mStarStar x + fStarStar x)
      (mPrev x) (fullLLGPreservingUpdate L α ε dt mStarStar fStarStar mPrev x) :=
  (isDampedPreservingStep_iff_eq_explicitCayleyMatrix α dt _ (mPrev x) _).mpr rfl

/-- Unconditional pointwise Euclidean norm preservation of `fullLLGPreservingUpdate`. -/
theorem dotProduct_self_fullLLGPreservingUpdate (L : Matrix V V ℝ) (α ε dt : ℝ)
    (mStarStar fStarStar mPrev : GridField V) (x : V) :
    fullLLGPreservingUpdate L α ε dt mStarStar fStarStar mPrev x ⬝ᵥ
        fullLLGPreservingUpdate L α ε dt mStarStar fStarStar mPrev x =
      mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_eq_of_isDampedPreservingStep
    (isDampedPreservingStep_fullLLGPreservingUpdate L α ε dt mStarStar fStarStar mPrev x)

end FullLLGPreserving

section FullLLGMethod

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-LLG diffusion resolvent `g = (I - ε dt L)⁻¹ (m + dt f)` from line 663. -/
noncomputable def fullLLGResolvent (L : Matrix V V ℝ) (ε dt : ℝ) (m f : GridField V) :
    GridField V :=
  applyResolvent L (ε * dt) (m + dt • f)

theorem fullLLGResolvent_def (L : Matrix V V ℝ) (ε dt : ℝ) (m f : GridField V) :
    fullLLGResolvent L ε dt m f = applyResolvent L (ε * dt) (m + dt • f) :=
  rfl

/-- Stage 1 (Gauss–Seidel iteration, lines 657–663) for the full LLG equation with source-field
evaluator `src : GridField V → GridField V`. -/
noncomputable def fullLLGGaussSeidelPredictor (L : Matrix V V ℝ)
    (src : GridField V → GridField V) (ε dt : ℝ) (m : GridField V) : GridField V :=
  let f := src m
  let g := fullLLGResolvent L ε dt m f
  let m1 : V → ℝ := fun x ↦ m x 0 + g x 1 * m x 2 - g x 2 * m x 1
  let mTilde1 : GridField V := fun x ↦ ![m1 x, m x 1, m x 2]
  let gTilde1 := fullLLGResolvent L ε dt mTilde1 (src mTilde1)
  let m2 : V → ℝ := fun x ↦ m x 1 + g x 2 * m1 x - gTilde1 x 0 * m x 2
  let mTilde12 : GridField V := fun x ↦ ![m1 x, m2 x, m x 2]
  let gTilde12 := fullLLGResolvent L ε dt mTilde12 (src mTilde12)
  let m3 : V → ℝ := fun x ↦ m x 2 + gTilde12 x 0 * m2 x - gTilde12 x 1 * m1 x
  fun x ↦ ![m1 x, m2 x, m3 x]

/-- Stage 2 (damping iteration, lines 664–668):
`mStar = (I - α ε dt L)⁻¹ (mTilde + α dt fTilde)`, solving
`mStar = mTilde + α dt (ε L mStar + fTilde)`. -/
noncomputable def fullLLGDampingStep (L : Matrix V V ℝ) (α ε dt : ℝ)
    (mTilde fTilde : GridField V) : GridField V :=
  applyResolvent L (α * ε * dt) (mTilde + (α * dt) • fTilde)

/-- Equivalence between `fullLLGDampingStep` and the implicit damping relation on line 666 for
any negative-semidefinite `L` and `0 ≤ α * ε * dt`. -/
theorem fullLLGDampingStep_eq_iff {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    {α ε dt : ℝ} (hη : 0 ≤ α * ε * dt) (mTilde fTilde mStar : GridField V) :
    fullLLGDampingStep L α ε dt mTilde fTilde = mStar ↔
      mStar = mTilde + (α * dt) • (ε • applyGridMatrix L mStar + fTilde) := by
  rw [fullLLGDampingStep, applyResolvent_eq_iff hL hη]
  constructor <;> intro h <;> ext x k <;> have hxk := congrFun (congrFun h x) k <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxk ⊢ <;>
    linarith

/-- Stage 3 (double diffusion iteration, lines 669–672):
`mStarStar = (I - ε dt L)⁻¹ (mStar + fStar)`. -/
noncomputable def fullLLGDoubleDiffusionStep (L : Matrix V V ℝ) (ε dt : ℝ)
    (mStar fStar : GridField V) : GridField V :=
  applyResolvent L (ε * dt) (mStar + fStar)

/-- **Complete one-step full LLG structure-preserving method** (lines 655–677), composing the
Gauss–Seidel predictor, damping iteration, double diffusion iteration, and preserving update. -/
noncomputable def fullLLGStep (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (mPrev : GridField V) : GridField V :=
  let mTilde := fullLLGGaussSeidelPredictor L src ε dt mPrev
  let mStar := fullLLGDampingStep L α ε dt mTilde (src mTilde)
  let mStarStar := fullLLGDoubleDiffusionStep L ε dt mStar (src mStar)
  fullLLGPreservingUpdate L α ε dt mStarStar (src mStarStar) mPrev

/-- **Unconditional single-step pointwise Euclidean norm preservation** for the full LLG
structure-preserving method: `mNext x · mNext x = mPrev x · mPrev x` for every `x : V`, `α`, `ε`,
and `dt`. -/
theorem dotProduct_self_fullLLGStep (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (mPrev : GridField V) (x : V) :
    fullLLGStep L src α ε dt mPrev x ⬝ᵥ fullLLGStep L src α ε dt mPrev x = mPrev x ⬝ᵥ mPrev x :=
  dotProduct_self_fullLLGPreservingUpdate L α ε dt _ _ mPrev x

/-- **Unconditional single-step discrete $L^2$ norm preservation** for the full LLG method. -/
theorem gridNormSq_fullLLGStep (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (mPrev : GridField V) :
    gridNormSq (fullLLGStep L src α ε dt mPrev) = gridNormSq mPrev :=
  Finset.sum_congr rfl fun x _ ↦ dotProduct_self_fullLLGStep L src α ε dt mPrev x

/-- `n`-step time-marching trajectory of the full LLG structure-preserving method starting from
initial grid magnetization `m₀`. -/
noncomputable def fullLLGIterate (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (n : ℕ) (m₀ : GridField V) : GridField V :=
  (fullLLGStep L src α ε dt)^[n] m₀

@[simp]
theorem fullLLGIterate_zero (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (m₀ : GridField V) :
    fullLLGIterate L src α ε dt 0 m₀ = m₀ :=
  rfl

@[simp]
theorem fullLLGIterate_succ (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (n : ℕ) (m₀ : GridField V) :
    fullLLGIterate L src α ε dt (n + 1) m₀ =
      fullLLGStep L src α ε dt (fullLLGIterate L src α ε dt n m₀) :=
  Function.iterate_succ_apply' _ _ _

/-- **Multi-step pointwise unit-sphere invariance**: for any number of steps `n : ℕ` and any step
size `dt : ℝ`, `fullLLGIterate` preserves `m x · m x` identically at every spatial node `x : V`. -/
theorem dotProduct_self_fullLLGIterate (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (n : ℕ) (m₀ : GridField V) (x : V) :
    fullLLGIterate L src α ε dt n m₀ x ⬝ᵥ fullLLGIterate L src α ε dt n m₀ x =
      m₀ x ⬝ᵥ m₀ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [fullLLGIterate_succ, dotProduct_self_fullLLGStep, ih]

/-- **Multi-step discrete $L^2$ norm conservation**: `gridNormSq` is invariant across arbitrary
many steps `n : ℕ` of the full LLG structure-preserving method. -/
theorem gridNormSq_fullLLGIterate (L : Matrix V V ℝ) (src : GridField V → GridField V)
    (α ε dt : ℝ) (n : ℕ) (m₀ : GridField V) :
    gridNormSq (fullLLGIterate L src α ε dt n m₀) = gridNormSq m₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [fullLLGIterate_succ, gridNormSq_fullLLGStep, ih]

/-- **Steady-state invariance**: if `L` is negative semidefinite and annihilates constant grid
vectors (such as `neumannLaplacianOp1D` and `neumannLaplacianOp3D`), `src = 0`, and
`α, ε, dt ≥ 0`, then any spatially uniform magnetization `fun _ ↦ c` is an exact fixed point of
`fullLLGStep`. -/
theorem fullLLGStep_const_of_zero_source {L : Matrix V V ℝ} (hL : IsNegSemidefMatrix L)
    (hLconst : L *ᵥ Function.const V (1 : ℝ) = 0) {α ε dt : ℝ}
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hdt : 0 ≤ dt) (c : Fin 3 → ℝ) :
    fullLLGStep L (fun _ ↦ 0) α ε dt (fun _ ↦ c) = fun _ ↦ c := by
  have hL_apply : ∀ v : Fin 3 → ℝ, applyGridMatrix L (fun _ : V ↦ v) = 0 := by
    intro v; ext x k
    have h1 : (fun _ : V ↦ v k) = v k • Function.const V (1 : ℝ) := by
      ext y; simp
    simp only [applyGridMatrix_apply, h1, Matrix.mulVec_smul, hLconst, Pi.smul_apply,
      Pi.zero_apply, smul_zero]
  have hRes_const : ∀ {η : ℝ} (hη : 0 ≤ η) (v : Fin 3 → ℝ),
      applyResolvent L η (fun _ : V ↦ v) = fun _ : V ↦ v := by
    intro η hη v
    rw [applyResolvent_eq_iff hL hη, hL_apply v, smul_zero, sub_zero]
  have hεdt : 0 ≤ ε * dt := mul_nonneg hε hdt
  have hαεdt : 0 ≤ α * ε * dt := mul_nonneg (mul_nonneg hα hε) hdt
  have hPred : fullLLGGaussSeidelPredictor L (fun _ ↦ 0) ε dt (fun _ ↦ c) = fun _ ↦ c := by
    dsimp only [fullLLGGaussSeidelPredictor, fullLLGResolvent]
    simp only [smul_zero, add_zero, hRes_const hεdt c]
    have hT1 : (fun _ : V ↦ ![c 0 + c 1 * c 2 - c 2 * c 1, c 1, c 2]) = fun _ : V ↦ c := by
      ext x k; fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hT1, hRes_const hεdt c]
    dsimp only
    have hT12 : (fun _ : V ↦
        ![c 0 + c 1 * c 2 - c 2 * c 1,
          c 1 + c 2 * (c 0 + c 1 * c 2 - c 2 * c 1) - c 0 * c 2, c 2]) = fun _ : V ↦ c := by
      ext x k; fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        ring
    rw [hT12, hRes_const hεdt c]
    dsimp only
    ext x k; fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  dsimp only [fullLLGStep, fullLLGDampingStep, fullLLGDoubleDiffusionStep, fullLLGPreservingUpdate]
  simp only [hPred, smul_zero, add_zero, hRes_const hαεdt c, hRes_const hεdt c]
  ext x k
  dsimp only [fullLLGPreservingUpdate]
  rw [congrFun (hL_apply c) x]
  simp [dampedPrecessionAxis_def, explicitCayleyMatrix_zero_right]

end FullLLGMethod

end Papers.arxiv_2602_10689
end
