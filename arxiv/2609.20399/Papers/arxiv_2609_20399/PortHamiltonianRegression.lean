module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Noren Myhr, Sølve Eidnes, J. Nathan
   Kutz, "SIPHy: Sparse identification of port-Hamiltonian systems from noisy data",
   arXiv:2609.20399, https://arxiv.org/abs/2609.20399. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIPHy: Sparse Identification of Port-Hamiltonian Systems and Structural Properties

This module formalizes Sections 3, 5.1, 5.2, and Appendix C of Myhr, Eidnes, and Kutz,
*SIPHy: Sparse identification of port-Hamiltonian systems from noisy data* (`arXiv:2609.20399`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Canonical port-Hamiltonian block structure (Section 3.1)**:
  `Papers.arxiv_2609_20399.canonicalJ`, `Papers.arxiv_2609_20399.canonicalJ_transpose`,
  `Papers.arxiv_2609_20399.diagR`, `Papers.arxiv_2609_20399.diagR_posSemidef_iff`,
  `Papers.arxiv_2609_20399.blockInputG`, `Papers.arxiv_2609_20399.diagInputG`,
  `Papers.arxiv_2609_20399.phVectorField_canonical_inl`,
  `Papers.arxiv_2609_20399.phVectorField_canonical_inr`,
  `Papers.arxiv_2609_20399.dotProduct_gradH_phVectorField_canonical`,
  `Papers.arxiv_2609_20399.H_le_H_of_canonical_input_eq_zero`,
  `Papers.arxiv_2609_20399.H_eq_H_of_canonical_conservative`.
* **Linear regression reformulation & multi-snapshot stacking (Section 3.2, Remark 3.1)**:
  `Papers.arxiv_2609_20399.siphyTheta`,
  `Papers.arxiv_2609_20399.phVectorField_eq_siphyTheta_mulVec`,
  `Papers.arxiv_2609_20399.siphyStackedTheta`, `Papers.arxiv_2609_20399.siphyStackedYDot`,
  `Papers.arxiv_2609_20399.sum_sq_sub_siphyTheta_eq_stacked`,
  `Papers.arxiv_2609_20399.dampingBasisVec`,
  `Papers.arxiv_2609_20399.linearDamping_mulVec_eq_kronecker`.
* **Convexity and passivity of the STLSQ nonnegative refit (Section 3.3)**:
  `Papers.arxiv_2609_20399.stlsqRidgeObj`, `Papers.arxiv_2609_20399.nonnegDampingOrthant`,
  `Papers.arxiv_2609_20399.convexOn_stlsqRidgeObj`,
  `Papers.arxiv_2609_20399.diagR_posSemidef_of_mem_nonnegDampingOrthant`,
  `Papers.arxiv_2609_20399.isMinOn_nonnegDampingOrthant_of_isMinOn_univ`.
* **Mass-spring chain, uniform scaling, and total variance (Sections 5.1, 5.2, Appendix C)**:
  `Papers.arxiv_2609_20399.massSpringStiffness`,
  `Papers.arxiv_2609_20399.dotProduct_massSpringStiffness_mulVec`,
  `Papers.arxiv_2609_20399.massSpringStiffness_posSemidef`,
  `Papers.arxiv_2609_20399.massSpringStiffness_posDef`,
  `Papers.arxiv_2609_20399.isPortHamiltonianTrajectoryOn_uniformScaling_iff`,
  `Papers.arxiv_2609_20399.sampleMean`, `Papers.arxiv_2609_20399.totalVariance`,
  `Papers.arxiv_2609_20399.totalVariance_add_const`,
  `Papers.arxiv_2609_20399.totalVariance_linearIsometryEquiv`.

## Source correspondence

* `main.tex`, Section 3.1 (`\eqref{eq:port_hamiltonian}`,
  lines 270–286): `canonicalJ`, `canonicalJ_transpose`, `diagR`, `diagR_posSemidef_iff`,
  `blockInputG`, `diagInputG`, `dotProduct_gradH_phVectorField_canonical`,
  `H_le_H_of_canonical_input_eq_zero`, `H_eq_H_of_canonical_conservative`.
* `main.tex`, Section 3.2 (`\eqref{eq:phs_sindy}`,
  lines 301–374): `phVectorField_canonical_inl`, `phVectorField_canonical_inr`,
  `phVectorField_canonical_inr_of_qdot`, `siphyTheta`, `phVectorField_eq_siphyTheta_mulVec`,
  `siphyStackedTheta`, `siphyStackedYDot`, `sum_sq_sub_siphyTheta_eq_stacked`,
  `stacked_residual_eq_zero_of_ph`.
* `main.tex`, Remark 3.1 (lines 375–407):
  `dampingBasisVec`, `linearDamping_mulVec_eq_kronecker`.
* `main.tex`, Section 3.3 (`\eqref{eq:refit}`, Algorithm 1,
  lines 410–462): `stlsqRidgeObj`, `nonnegDampingOrthant`, `convexOn_stlsqRidgeObj`,
  `convex_nonnegDampingOrthant`, `diagR_posSemidef_of_mem_nonnegDampingOrthant`,
  `isMinOn_nonnegDampingOrthant_of_isMinOn_univ`.
* `main.tex`, Section 5.1 (`\label{subsec:msd_chain_2n}`,
  lines 749–776): `massSpringStiffness`, `massSpringStiffness_isSymm`,
  `dotProduct_massSpringStiffness_mulVec`, `massSpringStiffness_posSemidef`,
  `massSpringStiffness_posDef`, `massSpringHamiltonian`, `massSpringBoundaryInput`,
  `isPortHamiltonian_massSpring`.
* `main.tex`, Section 5.2 (line 866):
  `hasFDerivAt_rescaledHamiltonian`, `isPortHamiltonian_uniformScaling`,
  `isPortHamiltonianTrajectoryOn_uniformScaling_iff`.
* `main.tex`, Appendix C (`\eqref{eq:total_variance}`,
  lines 1043–1056): `sampleMean`, `totalVariance`, `totalVariance_nonneg`,
  `sampleMean_add_const`, `totalVariance_add_const`,
  `sampleMean_linearIsometryEquiv`, `totalVariance_linearIsometryEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2609_20399

/-! ### Section 3.1: Canonical Port-Hamiltonian Block Structure -/

section CanonicalPH

/-- Canonical symplectic interconnection matrix `J = [[0, I_d], [-I_d, 0]]` on `Fin d ⊕ Fin d`. -/
def canonicalJ (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional formula for `canonicalJ`. -/
theorem canonicalJ_def (d : ℕ) :
    canonicalJ d = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- Skew-symmetry of the canonical interconnection matrix `(canonicalJ d)ᵀ = -canonicalJ d`. -/
theorem canonicalJ_transpose (d : ℕ) : (canonicalJ d)ᵀ = -canonicalJ d := by
  simp [canonicalJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Block-diagonal dissipation matrix `diag(0, diag(r))` acting only on momentum coordinates. -/
def diagR {d : ℕ} (r : Fin d → ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.diagonal r)

/-- Definitional formula for `diagR`. -/
theorem diagR_def {d : ℕ} (r : Fin d → ℝ) :
    diagR r = Matrix.fromBlocks 0 0 0 (Matrix.diagonal r) := rfl

/-- Zero damping coefficients yield the zero matrix. -/
theorem diagR_zero (d : ℕ) : diagR (0 : Fin d → ℝ) = 0 := by
  ext (i | i) (j | j) <;> simp [diagR_def]

private lemma sum_dotProduct_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (v₁ w₁ : n₁ → ℝ) (v₂ w₂ : n₂ → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ Sum.elim w₁ w₂ = v₁ ⬝ᵥ w₁ + v₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- `diagR r` is positive semidefinite if and only if every damping coefficient `r i` is
nonnegative. -/
theorem diagR_posSemidef_iff {d : ℕ} (r : Fin d → ℝ) :
    (diagR r).PosSemidef ↔ ∀ i, 0 ≤ r i := by
  constructor
  · intro h i
    have hq := h.dotProduct_mulVec_nonneg (Sum.elim 0 (Pi.single i 1))
    simp only [star_trivial] at hq
    have heval :
        (Sum.elim (0 : Fin d → ℝ) (Pi.single i 1)) ⬝ᵥ
          (diagR r *ᵥ Sum.elim 0 (Pi.single i 1)) = r i := by
      rw [diagR_def, Matrix.fromBlocks_mulVec, sum_dotProduct_eq]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Matrix.mulVec_diagonal,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_comp_inr]
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hne ↦ ?_).trans ?_
      · simp [Pi.single_eq_of_ne hne]
      · simp only [Pi.single_eq_same, mul_one, one_mul]
    linarith
  · intro hr
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, diagR_def,
        Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose]
    · simp only [star_trivial]
      have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
      rw [hx, diagR_def, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, sum_dotProduct_eq]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact Finset.sum_nonneg fun i _ ↦ by
        have hsq : x (Sum.inr i) * (r i * x (Sum.inr i)) = r i * (x (Sum.inr i)) ^ 2 := by ring
        rw [hsq]
        exact mul_nonneg (hr i) (sq_nonneg _)

/-- Input matrix `fromRows 0 G` applying actuation exclusively to the momentum equations. -/
def blockInputG {d : ℕ} {m : Type*} (G : Matrix (Fin d) m ℝ) : Matrix (Fin d ⊕ Fin d) m ℝ :=
  Matrix.fromRows 0 G

/-- Definitional formula for `blockInputG`. -/
theorem blockInputG_def {d : ℕ} {m : Type*} (G : Matrix (Fin d) m ℝ) :
    blockInputG G = Matrix.fromRows 0 G := rfl

/-- Diagonal momentum input matrix `fromRows 0 (Matrix.diagonal g)`. -/
def diagInputG {d : ℕ} (g : Fin d → ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  blockInputG (Matrix.diagonal g)

/-- Definitional formula for `diagInputG`. -/
theorem diagInputG_def {d : ℕ} (g : Fin d → ℝ) :
    diagInputG g = blockInputG (Matrix.diagonal g) := rfl

/-- Position component (`Sum.inl i`) of the canonical port-Hamiltonian vector field equals
`∇_p H(q, p)_i`. -/
@[simp, grind =]
theorem phVectorField_canonical_inl {d : ℕ} {m : Type*} [Fintype m]
    (r : Fin d → ℝ) (G : Matrix (Fin d) m ℝ) (gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q p : Fin d → ℝ) (u : m → ℝ) (i : Fin d) :
    Dynamics.phVectorField (canonicalJ d) (diagR r) (blockInputG G) gradH (Sum.elim q p) u
      (Sum.inl i) = (gradH (Sum.elim q p)) (Sum.inr i) := by
  simp [Dynamics.phVectorField_def, canonicalJ_def, diagR_def, blockInputG_def,
    Matrix.sub_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]

/-- Momentum component (`Sum.inr i`) of the canonical port-Hamiltonian vector field equals
`-∇_q H(q, p)_i - r_i * ∇_p H(q, p)_i + (G *ᵥ u)_i`. -/
@[simp, grind =]
theorem phVectorField_canonical_inr {d : ℕ} {m : Type*} [Fintype m]
    (r : Fin d → ℝ) (G : Matrix (Fin d) m ℝ) (gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q p : Fin d → ℝ) (u : m → ℝ) (i : Fin d) :
    Dynamics.phVectorField (canonicalJ d) (diagR r) (blockInputG G) gradH (Sum.elim q p) u
      (Sum.inr i) =
      -(gradH (Sum.elim q p)) (Sum.inl i) - r i * (gradH (Sum.elim q p)) (Sum.inr i) +
        (G *ᵥ u) i := by
  rw [Dynamics.phVectorField_def, Matrix.sub_mulVec]
  simp [canonicalJ_def, diagR_def, blockInputG_def, Matrix.fromBlocks_mulVec,
    Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
    sub_eq_add_neg]

/-- Substituting `qdot = ∇_p H(q, p)` rewrites the momentum equation in terms of `qdot`. -/
theorem phVectorField_canonical_inr_of_qdot {d : ℕ} {m : Type*} [Fintype m]
    (r : Fin d → ℝ) (G : Matrix (Fin d) m ℝ) (gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q p qdot : Fin d → ℝ) (hqdot : qdot = fun i ↦ gradH (Sum.elim q p) (Sum.inr i))
    (u : m → ℝ) (i : Fin d) :
    Dynamics.phVectorField (canonicalJ d) (diagR r) (blockInputG G) gradH (Sum.elim q p) u
      (Sum.inr i) =
      -(gradH (Sum.elim q p)) (Sum.inl i) - r i * qdot i + (G *ᵥ u) i := by
  rw [phVectorField_canonical_inr, hqdot]

/-- Pointwise power balance along the canonical port-Hamiltonian vector field. -/
theorem dotProduct_gradH_phVectorField_canonical {d : ℕ} {m : Type*} [Fintype m]
    (r : Fin d → ℝ) (G : Matrix (Fin d) m ℝ) (gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q p : Fin d → ℝ) (u : m → ℝ) :
    gradH (Sum.elim q p) ⬝ᵥ
      Dynamics.phVectorField (canonicalJ d) (diagR r) (blockInputG G) gradH (Sum.elim q p) u =
      (Gᵀ *ᵥ (fun i ↦ gradH (Sum.elim q p) (Sum.inr i))) ⬝ᵥ u -
        ∑ i : Fin d, r i * (gradH (Sum.elim q p) (Sum.inr i)) ^ 2 := by
  rw [Dynamics.dotProduct_gradH_phVectorField (canonicalJ_transpose d) (blockInputG G) gradH
    (Sum.elim q p) u, Dynamics.phOutput_def]
  have hsplit : gradH (Sum.elim q p) =
      Sum.elim (fun i ↦ gradH (Sum.elim q p) (Sum.inl i))
        (fun i ↦ gradH (Sum.elim q p) (Sum.inr i)) := by
    ext (i | i) <;> rfl
  have hout : (blockInputG G)ᵀ *ᵥ gradH (Sum.elim q p) =
      Gᵀ *ᵥ (fun i ↦ gradH (Sum.elim q p) (Sum.inr i)) := by
    conv_lhs => rw [hsplit]
    ext j
    simp [blockInputG_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hdiss : gradH (Sum.elim q p) ⬝ᵥ diagR r *ᵥ gradH (Sum.elim q p) =
      ∑ i : Fin d, r i * (gradH (Sum.elim q p) (Sum.inr i)) ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [diagR_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, sum_dotProduct_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hout, hdiss]

/-- Unforced energy dissipation (`H(y(t₁)) ≤ H(y(t₀))`) for `r i ≥ 0` and `u = 0`. -/
theorem H_le_H_of_canonical_input_eq_zero {d : ℕ} {m : Type*} [Fintype m]
    {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) (G : Matrix (Fin d) m ℝ)
    {H : (Fin d ⊕ Fin d → ℝ) → ℝ} {gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ)}
    {y : ℝ → Fin d ⊕ Fin d → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hHnonneg : ∀ x, 0 ≤ H x)
    (htraj : Dynamics.IsPortHamiltonianTrajectoryOn (canonicalJ d) (diagR r) (blockInputG G)
      gradH y u (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u t = 0)
    (hdiss : IntervalIntegrable
      (fun t ↦ gradH (y t) ⬝ᵥ diagR r *ᵥ gradH (y t)) MeasureTheory.volume t₀ t₁) :
    H (y t₁) ≤ H (y t₀) := by
  have hPH : Dynamics.IsPortHamiltonian (canonicalJ d) (diagR r) H gradH := by
    rw [Dynamics.isPortHamiltonian_iff]
    exact ⟨canonicalJ_transpose d, (diagR_posSemidef_iff r).mpr hr, hH, hHnonneg⟩
  exact Dynamics.H_le_H_of_input_eq_zero ht hPH htraj hu hdiss

/-- Energy conservation (`H(y(t₁)) = H(y(t₀))`) in the conservative zero-input case `r = 0`,
`u = 0`. -/
theorem H_eq_H_of_canonical_conservative {d : ℕ} {m : Type*} [Fintype m]
    (G : Matrix (Fin d) m ℝ)
    {H : (Fin d ⊕ Fin d → ℝ) → ℝ} {gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ)}
    {y : ℝ → Fin d ⊕ Fin d → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hHnonneg : ∀ x, 0 ≤ H x)
    (htraj : Dynamics.IsPortHamiltonianTrajectoryOn (canonicalJ d) (diagR 0) (blockInputG G)
      gradH y u (Set.uIcc t₀ t₁))
    (hu : ∀ t ∈ Set.uIcc t₀ t₁, u t = 0) :
    H (y t₁) = H (y t₀) := by
  rw [Dynamics.isPortHamiltonianTrajectoryOn_iff] at htraj
  have htraj0 : Dynamics.IsPortHamiltonianTrajectoryOn (canonicalJ d) 0
      (0 : Matrix (Fin d ⊕ Fin d) m ℝ) gradH y u (Set.uIcc t₀ t₁) := by
    rw [Dynamics.isPortHamiltonianTrajectoryOn_iff]
    intro t ht
    have hstep := htraj t ht
    have hvf : Dynamics.phVectorField (canonicalJ d) (diagR 0) (blockInputG G) gradH (y t) (u t) =
        Dynamics.phVectorField (canonicalJ d) 0 (0 : Matrix (Fin d ⊕ Fin d) m ℝ)
          gradH (y t) (u t) := by
      simp [Dynamics.phVectorField_def, diagR_zero, hu t ht]
    rwa [hvf] at hstep
  have hPH0 : Dynamics.IsPortHamiltonian (canonicalJ d) 0 H gradH := by
    rw [Dynamics.isPortHamiltonian_iff]
    exact ⟨canonicalJ_transpose d, Matrix.PosSemidef.zero, hH, hHnonneg⟩
  exact Dynamics.H_eq_H_of_conservative hPH0 htraj0

end CanonicalPH

/-! ### Section 3.2 & Remark 3.1: Linear Regression Library and Stacking -/

section SiphyRegression

/-- Single-snapshot SIPHy feature library matrix
`Θ(q, p, qdot, u) = [[Jp, 0, 0], [-Jq, -diag(qdot), diag(u)]]`. -/
def siphyTheta {d p : ℕ} (Jp Jq : Matrix (Fin d) (Fin p) ℝ) (qdot u : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin p ⊕ (Fin d ⊕ Fin d)) ℝ :=
  Matrix.fromBlocks Jp 0 (-Jq) (Matrix.fromCols (-Matrix.diagonal qdot) (Matrix.diagonal u))

/-- Definitional formula for `siphyTheta`. -/
theorem siphyTheta_def {d p : ℕ} (Jp Jq : Matrix (Fin d) (Fin p) ℝ) (qdot u : Fin d → ℝ) :
    siphyTheta Jp Jq qdot u =
      Matrix.fromBlocks Jp 0 (-Jq)
        (Matrix.fromCols (-Matrix.diagonal qdot) (Matrix.diagonal u)) := rfl

/-- Linear factorization of the port-Hamiltonian vector field in terms of `siphyTheta` and
the combined parameter vector `w = [c; r; g]`. -/
theorem phVectorField_eq_siphyTheta_mulVec {d p : ℕ}
    (Jp Jq : Matrix (Fin d) (Fin p) ℝ) (gradH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q₀ p₀ r g u : Fin d → ℝ) (c : Fin p → ℝ)
    (hgrad : gradH (Sum.elim q₀ p₀) = Sum.elim (Jq *ᵥ c) (Jp *ᵥ c)) :
    Dynamics.phVectorField (canonicalJ d) (diagR r) (diagInputG g) gradH (Sum.elim q₀ p₀) u =
      siphyTheta Jp Jq (Jp *ᵥ c) u *ᵥ Sum.elim c (Sum.elim r g) := by
  ext (i | i)
  · simp [Dynamics.phVectorField_def, canonicalJ_def, diagR_def, diagInputG_def,
      blockInputG_def, siphyTheta_def, Matrix.sub_mulVec, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, hgrad]
  · simp only [diagInputG_def, phVectorField_canonical_inr, hgrad, Sum.elim_inl, Sum.elim_inr,
      Matrix.mulVec_diagonal, siphyTheta_def, Matrix.fromBlocks_mulVec,
      Matrix.fromCols_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring

/-- Multi-snapshot stacked feature matrix over `m` time samples. -/
def siphyStackedTheta {m d p : ℕ} (Jp Jq : Fin m → Matrix (Fin d) (Fin p) ℝ)
    (qdot u : Fin m → Fin d → ℝ) :
    Matrix (Fin m × (Fin d ⊕ Fin d)) (Fin p ⊕ (Fin d ⊕ Fin d)) ℝ :=
  fun k j ↦ siphyTheta (Jp k.1) (Jq k.1) (qdot k.1) (u k.1) k.2 j

/-- Multi-snapshot stacked state derivative vector over `m` time samples. -/
def siphyStackedYDot {m d : ℕ} (ydot : Fin m → Fin d ⊕ Fin d → ℝ) :
    Fin m × (Fin d ⊕ Fin d) → ℝ :=
  fun k ↦ ydot k.1 k.2

/-- Evaluating `siphyStackedTheta *ᵥ w` at `(i, idx)` matches single-snapshot evaluation at `i`. -/
@[simp, grind =]
theorem siphyStackedTheta_mulVec_apply {m d p : ℕ}
    (Jp Jq : Fin m → Matrix (Fin d) (Fin p) ℝ) (qdot u : Fin m → Fin d → ℝ)
    (w : Fin p ⊕ (Fin d ⊕ Fin d) → ℝ) (i : Fin m) (idx : Fin d ⊕ Fin d) :
    (siphyStackedTheta Jp Jq qdot u *ᵥ w) (i, idx) =
      (siphyTheta (Jp i) (Jq i) (qdot i) (u i) *ᵥ w) idx := rfl

/-- Equivalence between the double-sum residual over snapshots and coordinates and the stacked
least-squares objective `\eqref{eq:phs_sindy}`. -/
theorem sum_sq_sub_siphyTheta_eq_stacked {m d p : ℕ}
    (Jp Jq : Fin m → Matrix (Fin d) (Fin p) ℝ) (qdot u : Fin m → Fin d → ℝ)
    (ydot : Fin m → Fin d ⊕ Fin d → ℝ) (w : Fin p ⊕ (Fin d ⊕ Fin d) → ℝ) :
    (∑ i : Fin m, ∑ idx : Fin d ⊕ Fin d,
        (ydot i idx - (siphyTheta (Jp i) (Jq i) (qdot i) (u i) *ᵥ w) idx) ^ 2) =
      ∑ k : Fin m × (Fin d ⊕ Fin d),
        (siphyStackedYDot ydot k - (siphyStackedTheta Jp Jq qdot u *ᵥ w) k) ^ 2 := by
  rw [Fintype.sum_prod_type]
  rfl

/-- Zero stacked residual when every snapshot satisfies the port-Hamiltonian ODE with
`w = [c; r; g]`. -/
theorem stacked_residual_eq_zero_of_ph {m d p : ℕ}
    (Jp Jq : Fin m → Matrix (Fin d) (Fin p) ℝ)
    (gradH : Fin m → (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (q_traj p_traj qdot u : Fin m → Fin d → ℝ)
    (ydot : Fin m → Fin d ⊕ Fin d → ℝ) (c : Fin p → ℝ) (r g : Fin d → ℝ)
    (hgrad : ∀ i, gradH i (Sum.elim (q_traj i) (p_traj i)) = Sum.elim (Jq i *ᵥ c) (Jp i *ᵥ c))
    (hqdot : ∀ i, qdot i = Jp i *ᵥ c)
    (hydot : ∀ i, ydot i =
      Dynamics.phVectorField (canonicalJ d) (diagR r) (diagInputG g) (gradH i)
        (Sum.elim (q_traj i) (p_traj i)) (u i)) :
    ∑ k : Fin m × (Fin d ⊕ Fin d),
      (siphyStackedYDot ydot k -
        (siphyStackedTheta Jp Jq qdot u *ᵥ Sum.elim c (Sum.elim r g)) k) ^ 2 = 0 := by
  rw [← sum_sq_sub_siphyTheta_eq_stacked]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
  have hsnap := phVectorField_eq_siphyTheta_mulVec (Jp i) (Jq i) (gradH i)
    (q_traj i) (p_traj i) r g (u i) c (hgrad i)
  rw [hydot i, hqdot i, hsnap, sub_self, sq, zero_mul]

/-- Vectorized stacking `[vec(R^{(1)})ᵀ ... vec(R^{(M)})ᵀ]ᵀ` of basis dissipation matrices
`R_basis : Fin M → Matrix (Fin d) (Fin d) ℝ` (column-major entry `(j, i) ↦ R_basis ℓ i j`). -/
def dampingBasisVec {M d : ℕ} (R_basis : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    Fin M × (Fin d × Fin d) → ℝ :=
  fun ⟨ℓ, j, i⟩ ↦ R_basis ℓ i j

/-- Kronecker-product factorization of parameterized matrix dissipation (Remark 3.1):
`((∑ ℓ, ψ ℓ • R_basis ℓ) *ᵥ qdot) i` is linear in `dampingBasisVec R_basis` via
`replicateRow (Fin 1) qdot ⊗ₖ I_d`. -/
theorem linearDamping_mulVec_eq_kronecker {M d : ℕ}
    (R_basis : Fin M → Matrix (Fin d) (Fin d) ℝ) (ψ : Fin M → ℝ) (qdot : Fin d → ℝ) (i : Fin d) :
    ((∑ ℓ, ψ ℓ • R_basis ℓ) *ᵥ qdot) i =
      ∑ x : Fin M × (Fin d × Fin d),
        ψ x.1 *
          ((Matrix.replicateRow (Fin 1) qdot ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (0, i) x.2) *
          dampingBasisVec R_basis x := by
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.kronecker_apply, Matrix.replicateRow_apply, Matrix.one_apply, dampingBasisVec]
  have hsingle :
      (∑ i' : Fin d, ψ ℓ * (qdot j * (if i = i' then 1 else 0)) * R_basis ℓ i' j) =
        ψ ℓ * (qdot j * 1) * R_basis ℓ i j := by
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hne ↦ ?_).trans ?_
    · simp [Ne.symm hne]
    · simp
  rw [hsingle]
  ring

end SiphyRegression

/-! ### Section 3.3: Convexity and Passivity of the Nonnegative STLSQ Refit -/

section STLSQRefit

/-- Ridge-regularized least-squares objective `‖ydot - Θ w‖₂² + α ‖w‖₂²` from `\eqref{eq:refit}`. -/
def stlsqRidgeObj {M P : Type*} [Fintype M] [Fintype P]
    (Θ : Matrix M P ℝ) (ydot : M → ℝ) (α : ℝ) (w : P → ℝ) : ℝ :=
  ∑ i, (ydot i - (Θ *ᵥ w) i) ^ 2 + α * ∑ j, (w j) ^ 2

/-- Definitional formula for `stlsqRidgeObj`. -/
theorem stlsqRidgeObj_def {M P : Type*} [Fintype M] [Fintype P]
    (Θ : Matrix M P ℝ) (ydot : M → ℝ) (α : ℝ) (w : P → ℝ) :
    stlsqRidgeObj Θ ydot α w = ∑ i, (ydot i - (Θ *ᵥ w) i) ^ 2 + α * ∑ j, (w j) ^ 2 := rfl

/-- Nonnegative damping orthant `{w | ∀ i : Fin d, 0 ≤ w (Sum.inr (Sum.inl i))}`. -/
def nonnegDampingOrthant (p d : ℕ) : Set (Fin p ⊕ (Fin d ⊕ Fin d) → ℝ) :=
  {w | ∀ i : Fin d, 0 ≤ w (Sum.inr (Sum.inl i))}

/-- Convexity of the nonnegative damping orthant. -/
theorem convex_nonnegDampingOrthant (p d : ℕ) : Convex ℝ (nonnegDampingOrthant p d) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hw₁ i)) (mul_nonneg hb (hw₂ i))

private lemma sq_convex_comb (u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Convexity of the ridge-regularized least-squares objective `stlsqRidgeObj Θ ydot α` for
`0 ≤ α`. -/
theorem convexOn_stlsqRidgeObj {M P : Type*} [Fintype M] [Fintype P]
    (Θ : Matrix M P ℝ) (ydot : M → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (stlsqRidgeObj Θ ydot α) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  have hres : ∑ i : M, (ydot i - (Θ *ᵥ (a • w₁ + b • w₂)) i) ^ 2 ≤
      a * (∑ i : M, (ydot i - (Θ *ᵥ w₁) i) ^ 2) +
        b * (∑ i : M, (ydot i - (Θ *ᵥ w₂) i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have haff : ydot i - (Θ *ᵥ (a • w₁ + b • w₂)) i =
        a * (ydot i - (Θ *ᵥ w₁) i) + b * (ydot i - (Θ *ᵥ w₂) i) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ydot i - (a * (Θ *ᵥ w₁) i + b * (Θ *ᵥ w₂) i)
          = (a + b) * ydot i - (a * (Θ *ᵥ w₁) i + b * (Θ *ᵥ w₂) i) := by rw [hab, one_mul]
        _ = a * (ydot i - (Θ *ᵥ w₁) i) + b * (ydot i - (Θ *ᵥ w₂) i) := by ring
    rw [haff]
    exact sq_convex_comb _ _ a b ha hb hab
  have hreg : α * ∑ j : P, ((a • w₁ + b • w₂) j) ^ 2 ≤
      a * (α * ∑ j : P, (w₁ j) ^ 2) + b * (α * ∑ j : P, (w₂ j) ^ 2) := by
    have hr1 : a * (α * ∑ j : P, (w₁ j) ^ 2) = ∑ j : P, a * (α * (w₁ j) ^ 2) := by
      simp only [Finset.mul_sum]
    have hr2 : b * (α * ∑ j : P, (w₂ j) ^ 2) = ∑ j : P, b * (α * (w₂ j) ^ 2) := by
      simp only [Finset.mul_sum]
    rw [Finset.mul_sum, hr1, hr2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq := sq_convex_comb (w₁ j) (w₂ j) a b ha hb hab
    calc α * (a * w₁ j + b * w₂ j) ^ 2
        ≤ α * (a * (w₁ j) ^ 2 + b * (w₂ j) ^ 2) := mul_le_mul_of_nonneg_left hsq hα
      _ = a * (α * (w₁ j) ^ 2) + b * (α * (w₂ j) ^ 2) := by ring
  calc stlsqRidgeObj Θ ydot α (a • w₁ + b • w₂)
      = ∑ i : M, (ydot i - (Θ *ᵥ (a • w₁ + b • w₂)) i) ^ 2 +
          α * ∑ j : P, ((a • w₁ + b • w₂) j) ^ 2 := rfl
    _ ≤ (a * ∑ i : M, (ydot i - (Θ *ᵥ w₁) i) ^ 2 +
          b * ∑ i : M, (ydot i - (Θ *ᵥ w₂) i) ^ 2) +
        (a * (α * ∑ j : P, (w₁ j) ^ 2) +
          b * (α * ∑ j : P, (w₂ j) ^ 2)) := add_le_add hres hreg
    _ = a * stlsqRidgeObj Θ ydot α w₁ + b * stlsqRidgeObj Θ ydot α w₂ := by
        simp only [stlsqRidgeObj_def]; ring

/-- Any parameter vector `w ∈ nonnegDampingOrthant p d` induces a positive semidefinite
dissipation matrix `diagR r`. -/
theorem diagR_posSemidef_of_mem_nonnegDampingOrthant {p d : ℕ}
    {w : Fin p ⊕ (Fin d ⊕ Fin d) → ℝ} (hw : w ∈ nonnegDampingOrthant p d) :
    (diagR (fun i ↦ w (Sum.inr (Sum.inl i)))).PosSemidef :=
  (diagR_posSemidef_iff _).mpr hw

/-- An unconstrained minimizer of `stlsqRidgeObj` that already lies in `nonnegDampingOrthant`
is automatically a constrained minimizer on `nonnegDampingOrthant` (leaving nonnegative STLSQ
solutions unchanged). -/
theorem isMinOn_nonnegDampingOrthant_of_isMinOn_univ {M : Type*} [Fintype M] {p d : ℕ}
    {Θ : Matrix M (Fin p ⊕ (Fin d ⊕ Fin d)) ℝ} {ydot : M → ℝ} {α : ℝ}
    {w : Fin p ⊕ (Fin d ⊕ Fin d) → ℝ}
    (hmin : IsMinOn (stlsqRidgeObj Θ ydot α) Set.univ w)
    (_hw : w ∈ nonnegDampingOrthant p d) :
    IsMinOn (stlsqRidgeObj Θ ydot α) (nonnegDampingOrthant p d) w :=
  fun w' _ ↦ hmin (Set.mem_univ w')

end STLSQRefit

/-! ### Sections 5.1, 5.2, and Appendix C: Mass-Spring Chain, Uniform Scaling, Total Variance -/

section MassSpringAndScaling

/-- Tridiagonal stiffness matrix `K` of a `d`-mass spring chain anchored to a left wall with
spring constants `k : Fin d → ℝ` (Section 5.1). -/
def massSpringStiffness {d : ℕ} (k : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    if i = j then k i + (if h : i.1 + 1 < d then k ⟨i.1 + 1, h⟩ else 0)
    else if j.1 = i.1 + 1 then -k j
    else if i.1 = j.1 + 1 then -k i
    else 0

/-- Symmetry of the mass-spring stiffness matrix
`(massSpringStiffness k)ᵀ = massSpringStiffness k`. -/
theorem massSpringStiffness_isSymm {d : ℕ} (k : Fin d → ℝ) :
    (massSpringStiffness k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, massSpringStiffness]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]
    by_cases h1 : i.1 = j.1 + 1
    · have h2 : ¬ (j.1 = i.1 + 1) := by omega
      simp only [h2, ite_false]
    · by_cases h2 : j.1 = i.1 + 1
      · simp only [h1, ite_false]
      · simp only [h1, h2, ite_false]

private lemma massSpringStiffness_castSucc_castSucc {d : ℕ} (k : Fin (d + 2) → ℝ)
    (i j : Fin (d + 1)) :
    massSpringStiffness k i.castSucc j.castSucc =
      massSpringStiffness (fun m : Fin (d + 1) ↦ k m.castSucc) i j +
        if i = Fin.last d ∧ j = Fin.last d then k (Fin.last (d + 1)) else 0 := by
  simp only [massSpringStiffness, Fin.castSucc_inj, Fin.val_castSucc]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, and_self]
    by_cases hlast : i = Fin.last d
    · rw [hlast]
      have h1 : ¬ ((Fin.last d).1 + 1 < d + 1) := by simp
      have h2 : (Fin.last d).1 + 1 < d + 2 := by simp
      simp only [h1, h2, dite_false, dite_true, ite_true, add_zero]
      have hidx : (⟨(Fin.last d).1 + 1, h2⟩ : Fin (d + 2)) = Fin.last (d + 1) := by
        ext; simp
      rw [hidx]
    · have hlt : i.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hlast (Fin.ext h))
      have h1 : i.1 + 1 < d + 1 := by omega
      have h2 : i.1 + 1 < d + 2 := by omega
      simp only [hlast, h1, h2, ite_false, dite_true, add_zero]
      rfl
  · have hnot : ¬ (i = Fin.last d ∧ j = Fin.last d) := fun h ↦ hij (h.1.trans h.2.symm)
    simp only [hij, hnot, ite_false, add_zero]

private lemma massSpringStiffness_castSucc_last {d : ℕ} (k : Fin (d + 2) → ℝ) (i : Fin (d + 1)) :
    massSpringStiffness k i.castSucc (Fin.last (d + 1)) =
      if i = Fin.last d then -k (Fin.last (d + 1)) else 0 := by
  have hne : i.castSucc ≠ Fin.last (d + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
  simp only [massSpringStiffness, hne, ite_false, Fin.val_last, Fin.val_castSucc]
  by_cases hi : i = Fin.last d
  · rw [hi]; simp
  · have hne1 : ¬ (d + 1 = i.1 + 1) := fun h ↦ hi (Fin.ext (by simp; omega))
    have hne3 : ¬ (i.1 = d + 1 + 1) := by omega
    simp only [hi, hne1, hne3, ite_false]

private lemma massSpringStiffness_last_castSucc {d : ℕ} (k : Fin (d + 2) → ℝ) (j : Fin (d + 1)) :
    massSpringStiffness k (Fin.last (d + 1)) j.castSucc =
      if j = Fin.last d then -k (Fin.last (d + 1)) else 0 := by
  have hsym := congrFun (congrFun (massSpringStiffness_isSymm k) j.castSucc) (Fin.last (d + 1))
  have hsym' : massSpringStiffness k (Fin.last (d + 1)) j.castSucc =
      massSpringStiffness k j.castSucc (Fin.last (d + 1)) := by
    simpa only [Matrix.transpose_apply] using hsym
  exact hsym'.trans (massSpringStiffness_castSucc_last k j)

private lemma massSpringStiffness_succ_d (d : ℕ) (k : Fin (d + 1) → ℝ) (q : Fin (d + 1) → ℝ) :
    q ⬝ᵥ (massSpringStiffness k *ᵥ q) =
      k ⟨0, Nat.zero_lt_succ d⟩ * (q ⟨0, Nat.zero_lt_succ d⟩) ^ 2 +
        ∑ i : Fin d, k i.succ * (q i.succ - q i.castSucc) ^ 2 := by
  induction d with
  | zero =>
    simp [dotProduct, Matrix.mulVec, massSpringStiffness]
    ring
  | succ d ih =>
    let k' : Fin (d + 1) → ℝ := fun i ↦ k i.castSucc
    let q' : Fin (d + 1) → ℝ := fun i ↦ q i.castSucc
    have hih := ih k' q'
    simp only [dotProduct, Matrix.mulVec] at hih ⊢
    conv_lhs =>
      rw [Fin.sum_univ_castSucc]
      arg 1
      arg 2
      ext i
      rw [Fin.sum_univ_castSucc]
    conv_lhs =>
      arg 2
      arg 2
      rw [Fin.sum_univ_castSucc]
    simp_rw [massSpringStiffness_castSucc_castSucc, massSpringStiffness_castSucc_last,
      massSpringStiffness_last_castSucc]
    have hdiag : massSpringStiffness k (Fin.last (d + 1)) (Fin.last (d + 1)) =
        k (Fin.last (d + 1)) := by
      simp [massSpringStiffness]
    rw [hdiag]
    have h1 : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 1),
          (massSpringStiffness k' i j +
            if i = Fin.last d ∧ j = Fin.last d then k (Fin.last (d + 1)) else 0) * q j.castSucc) =
        (∑ j : Fin (d + 1), massSpringStiffness k' i j * q' j) +
          if i = Fin.last d then k (Fin.last (d + 1)) * q (Fin.last d).castSucc else 0 := by
      intro i
      have htail : (∑ j : Fin (d + 1),
          (if i = Fin.last d ∧ j = Fin.last d then k (Fin.last (d + 1)) else 0) * q j.castSucc) =
          if i = Fin.last d then k (Fin.last (d + 1)) * q (Fin.last d).castSucc else 0 := by
        by_cases hi : i = Fin.last d
        · rw [hi, Finset.sum_eq_single_of_mem (Fin.last d) (Finset.mem_univ _)]
          · simp
          · intro j _ hne; simp [hne]
        · simp only [hi, false_and, ite_false, zero_mul, Finset.sum_const_zero]
      rw [← htail, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [k', q']; ring
    have h2 : (∑ i : Fin (d + 1),
        q i.castSucc *
          ((∑ j : Fin (d + 1),
              (massSpringStiffness k' i j +
                if i = Fin.last d ∧ j = Fin.last d then k (Fin.last (d + 1)) else 0) *
                q j.castSucc) +
            (if i = Fin.last d then -k (Fin.last (d + 1)) else 0) * q (Fin.last (d + 1)))) =
        (∑ i : Fin (d + 1), q' i * ∑ j : Fin (d + 1), massSpringStiffness k' i j * q' j) +
          k (Fin.last (d + 1)) * (q (Fin.last d).castSucc) ^ 2 -
          k (Fin.last (d + 1)) * q (Fin.last d).castSucc * q (Fin.last (d + 1)) := by
      have hterm : ∀ i : Fin (d + 1),
          q i.castSucc *
            ((∑ j : Fin (d + 1),
                (massSpringStiffness k' i j +
                  if i = Fin.last d ∧ j = Fin.last d then k (Fin.last (d + 1)) else 0) *
                  q j.castSucc) +
              (if i = Fin.last d then -k (Fin.last (d + 1)) else 0) * q (Fin.last (d + 1))) =
          q' i * (∑ j : Fin (d + 1), massSpringStiffness k' i j * q' j) +
            if i = Fin.last d then
              k (Fin.last (d + 1)) * (q (Fin.last d).castSucc) ^ 2 -
                k (Fin.last (d + 1)) * q (Fin.last d).castSucc * q (Fin.last (d + 1))
            else 0 := by
        intro i
        rw [h1 i]
        by_cases hi : i = Fin.last d
        · rw [hi]; simp only [ite_true, q']; ring
        · simp only [hi, ite_false, q']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have h3 : (∑ j : Fin (d + 1),
        (if j = Fin.last d then -k (Fin.last (d + 1)) else 0) * q j.castSucc) =
        -k (Fin.last (d + 1)) * q (Fin.last d).castSucc := by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h2, h3, hih, Fin.sum_univ_castSucc, Fin.succ_last]
    have h0 : k' ⟨0, Nat.zero_lt_succ d⟩ * (q' ⟨0, Nat.zero_lt_succ d⟩) ^ 2 =
        k ⟨0, Nat.zero_lt_succ (d + 1)⟩ * (q ⟨0, Nat.zero_lt_succ (d + 1)⟩) ^ 2 := rfl
    have hsum : (∑ i : Fin d, k' i.succ * (q' i.succ - q' i.castSucc) ^ 2) =
        ∑ i : Fin d, k i.castSucc.succ * (q i.castSucc.succ - q i.castSucc.castSucc) ^ 2 := rfl
    rw [h0, hsum]
    ring

/-- Sum-of-squares potential energy identity for the mass-spring chain:
`q ⬝ᵥ K q = k_0 q_0^2 + ∑_{i=0}^{d-2} k_{i+1} (q_{i+1} - q_i)^2`. -/
theorem dotProduct_massSpringStiffness_mulVec {d : ℕ} (k : Fin d → ℝ) (q : Fin d → ℝ) :
    q ⬝ᵥ (massSpringStiffness k *ᵥ q) =
      (if h : 0 < d then k ⟨0, h⟩ * (q ⟨0, h⟩) ^ 2 else 0) +
        ∑ i : Fin (d - 1),
          k ⟨i.1 + 1, by omega⟩ * (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩) ^ 2 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [massSpringStiffness_succ_d d k q]
    simp only [Nat.zero_lt_succ, dite_true]
    congr 1

/-- Positive semidefiniteness of `massSpringStiffness k` for nonnegative spring constants
`∀ i, 0 ≤ k i`. -/
theorem massSpringStiffness_posSemidef {d : ℕ} {k : Fin d → ℝ} (hk : ∀ i, 0 ≤ k i) :
    (massSpringStiffness k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun q ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact massSpringStiffness_isSymm k
  · simp only [star_trivial]
    rw [dotProduct_massSpringStiffness_mulVec]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk _) (sq_nonneg _))
    split_ifs with h
    · exact mul_nonneg (hk _) (sq_nonneg _)
    · exact le_rfl

/-- Strict positive definiteness of `massSpringStiffness k` for strictly positive spring constants
`∀ i, 0 < k i`. -/
theorem massSpringStiffness_posDef {d : ℕ} {k : Fin d → ℝ} (hk : ∀ i, 0 < k i) :
    (massSpringStiffness k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun q hq ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact massSpringStiffness_isSymm k
  · simp only [star_trivial]
    have hnonneg :=
      (massSpringStiffness_posSemidef (fun i ↦ le_of_lt (hk i))).dotProduct_mulVec_nonneg q
    simp only [star_trivial] at hnonneg
    refine lt_of_le_of_ne hnonneg fun heq ↦ hq ?_
    rw [dotProduct_massSpringStiffness_mulVec] at heq
    have hterm1 : (if h : 0 < d then k ⟨0, h⟩ * (q ⟨0, h⟩) ^ 2 else 0) = 0 := by
      have h1 : 0 ≤ if h : 0 < d then k ⟨0, h⟩ * (q ⟨0, h⟩) ^ 2 else 0 := by
        split_ifs with h
        · exact mul_nonneg (le_of_lt (hk _)) (sq_nonneg _)
        · exact le_rfl
      have h2 : 0 ≤ ∑ i : Fin (d - 1),
          k ⟨i.1 + 1, by omega⟩ * (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hk _)) (sq_nonneg _)
      linarith
    have hterm2 : ∑ i : Fin (d - 1),
        k ⟨i.1 + 1, by omega⟩ * (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩) ^ 2 = 0 := by
      linarith
    have hdiff : ∀ i : Fin (d - 1),
        k ⟨i.1 + 1, by omega⟩ * (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩) ^ 2 = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (le_of_lt (hk _)) (sq_nonneg _)).mp hterm2 i (Finset.mem_univ i)
    ext ⟨m, hm⟩
    induction m with
    | zero =>
      have hd : 0 < d := hm
      simp only [hd, dite_true, mul_eq_zero, sq_eq_zero_iff] at hterm1
      exact hterm1.resolve_left (ne_of_gt (hk ⟨0, hd⟩))
    | succ m ih =>
      have hstep := hdiff ⟨m, by omega⟩
      simp only [mul_eq_zero, sq_eq_zero_iff] at hstep
      have hsub := hstep.resolve_left (ne_of_gt (hk ⟨m + 1, hm⟩))
      have hprev := ih (by omega)
      simp only [Pi.zero_apply] at hprev ⊢
      linarith

/-- Quadratic mechanical Hamiltonian `H(q, p) = (1/2) pᵀ M⁻¹ p + (1/2) qᵀ K q` of the
mass-spring chain (Section 5.1). -/
noncomputable def massSpringHamiltonian {d : ℕ} (invM k : Fin d → ℝ) (q p : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ (Matrix.diagonal invM *ᵥ p)) +
    (1 / 2 : ℝ) * (q ⬝ᵥ (massSpringStiffness k *ᵥ q))

/-- Boundary actuation vector `G = e_d = [0, ..., 0, 1]ᵀ` acting on the final mass (Section 5.1). -/
def massSpringBoundaryInput (d : ℕ) : Matrix (Fin (d + 1)) (Fin 1) ℝ :=
  fun i _ ↦ if i = Fin.last d then 1 else 0

/-- The mass-spring chain with nonnegative friction, inverse masses, and spring constants forms
a valid port-Hamiltonian system. -/
theorem isPortHamiltonian_massSpring {d : ℕ} {r invM k : Fin d → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hM : ∀ i, 0 ≤ invM i) (hk : ∀ i, 0 ≤ k i) :
    Dynamics.IsPortHamiltonian (canonicalJ d) (diagR r)
      (fun x ↦ massSpringHamiltonian invM k (x ∘ Sum.inl) (x ∘ Sum.inr))
      (fun x ↦ Sum.elim (massSpringStiffness k *ᵥ (x ∘ Sum.inl))
        (Matrix.diagonal invM *ᵥ (x ∘ Sum.inr))) := by
  rw [Dynamics.isPortHamiltonian_iff]
  refine ⟨canonicalJ_transpose d, (diagR_posSemidef_iff r).mpr hr, fun x ↦ ?_, fun x ↦ ?_⟩
  · let p₁ : (Fin d ⊕ Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p₂ : (Fin d ⊕ Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hK := (Dynamics.hasFDerivAt_quadraticForm (massSpringStiffness_isSymm k)
      (x ∘ Sum.inl)).comp x p₁.hasFDerivAt
    have hMinv := (Dynamics.hasFDerivAt_quadraticForm (Matrix.diagonal_transpose invM)
      (x ∘ Sum.inr)).comp x p₂.hasFDerivAt
    refine (hMinv.fun_add hK).congr_fderiv ?_
    ext h
    have hh : h = Sum.elim (h ∘ Sum.inl) (h ∘ Sum.inr) := by ext (i | i) <;> rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply]
    change (Matrix.diagonal invM *ᵥ (x ∘ Sum.inr)) ⬝ᵥ (h ∘ Sum.inr) +
      (massSpringStiffness k *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (h ∘ Sum.inl) =
      Sum.elim (massSpringStiffness k *ᵥ (x ∘ Sum.inl))
        (Matrix.diagonal invM *ᵥ (x ∘ Sum.inr)) ⬝ᵥ h
    conv_rhs => rw [hh, sum_dotProduct_eq]
    ring
  · have hposM : (Matrix.diagonal invM).PosSemidef := Matrix.PosSemidef.diagonal hM
    have hp : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (Matrix.diagonal invM *ᵥ (x ∘ Sum.inr)) := by
      simpa only [star_trivial] using hposM.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have hq : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (massSpringStiffness k *ᵥ (x ∘ Sum.inl)) := by
      simpa only [star_trivial] using (massSpringStiffness_posSemidef hk).dotProduct_mulVec_nonneg
        (x ∘ Sum.inl)
    simp only [massSpringHamiltonian]
    linarith

/-- Chain rule for uniform coordinate scaling `H̃(ỹ) = (s⁻¹)^2 * H(s • ỹ)` with `s ≠ 0`
(Section 5.2, line 866). -/
theorem hasFDerivAt_rescaledHamiltonian {n : Type*} [Fintype n]
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {s : ℝ} (hs : s ≠ 0) (ytilde : n → ℝ)
    (hH : HasFDerivAt H (Dynamics.dotProductCLM (gradH (s • ytilde))) (s • ytilde)) :
    HasFDerivAt (fun z ↦ (s⁻¹) ^ 2 * H (s • z))
      (Dynamics.dotProductCLM ((s⁻¹) • gradH (s • ytilde))) ytilde := by
  have hsmul : HasFDerivAt (fun z : n → ℝ ↦ s • z)
      (s • ContinuousLinearMap.id ℝ (n → ℝ)) ytilde :=
    (hasFDerivAt_id ytilde).const_smul s
  have hcomp := (hH.comp ytilde hsmul).const_smul ((s⁻¹) ^ 2)
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Dynamics.dotProductCLM_apply, smul_eq_mul, dotProduct_smul,
    smul_dotProduct]
  field_simp [hs]

/-- Uniform coordinate scaling preserves the `IsPortHamiltonian` structure (Section 5.2). -/
theorem isPortHamiltonian_uniformScaling {n : Type*} [Fintype n]
    {J R : Matrix n n ℝ} {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {s : ℝ} (hs : s ≠ 0) (hPH : Dynamics.IsPortHamiltonian J R H gradH) :
    Dynamics.IsPortHamiltonian J R
      (fun z ↦ (s⁻¹) ^ 2 * H (s • z))
      (fun z ↦ (s⁻¹) • gradH (s • z)) := by
  rw [Dynamics.isPortHamiltonian_iff] at hPH ⊢
  exact ⟨hPH.1, hPH.2.1, fun z ↦ hasFDerivAt_rescaledHamiltonian hs z (hPH.2.2.1 (s • z)),
    fun z ↦ mul_nonneg (sq_nonneg _) (hPH.2.2.2 (s • z))⟩

/-- Equivalence of port-Hamiltonian trajectories under uniform coordinate scaling `y(t) = s • ỹ(t)`
(`s ≠ 0`) with rescaled gradient `∇H̃(ỹ) = s⁻¹ • ∇H(s • ỹ)` and input matrix `s⁻¹ • G`
(Section 5.2, line 866). -/
theorem isPortHamiltonianTrajectoryOn_uniformScaling_iff {m n : Type*} [Fintype m] [Fintype n]
    (J R : Matrix n n ℝ) (G : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (ytilde : ℝ → n → ℝ) (u : ℝ → m → ℝ) (I : Set ℝ) {s : ℝ} (hs : s ≠ 0) :
    Dynamics.IsPortHamiltonianTrajectoryOn J R G gradH (fun t ↦ s • ytilde t) u I ↔
      Dynamics.IsPortHamiltonianTrajectoryOn J R ((s⁻¹) • G)
        (fun z ↦ (s⁻¹) • gradH (s • z)) ytilde u I := by
  rw [Dynamics.isPortHamiltonianTrajectoryOn_iff, Dynamics.isPortHamiltonianTrajectoryOn_iff]
  have hvf : ∀ t, Dynamics.phVectorField J R G gradH (s • ytilde t) (u t) =
      s • Dynamics.phVectorField J R ((s⁻¹) • G)
        (fun z ↦ (s⁻¹) • gradH (s • z)) (ytilde t) (u t) := by
    intro t
    simp only [Dynamics.phVectorField_def, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_add,
      smul_smul, mul_inv_cancel₀ hs, one_smul]
  constructor
  · intro h t ht
    have hd := (h t ht).const_smul (s⁻¹)
    have hfun : (s⁻¹ • fun t ↦ s • ytilde t) = ytilde := funext fun t ↦ by
      simp [smul_smul, inv_mul_cancel₀ hs]
    have hclm :
        s⁻¹ • ContinuousLinearMap.toSpanSingleton ℝ
          (Dynamics.phVectorField J R G gradH (s • ytilde t) (u t)) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (Dynamics.phVectorField J R ((s⁻¹) • G)
            (fun z ↦ (s⁻¹) • gradH (s • z)) (ytilde t) (u t)) := by
      ext x
      simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, hvf t, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hs]
    rwa [hfun, hclm] at hd
  · intro h t ht
    have hd := (h t ht).const_smul s
    have hclm :
        s • ContinuousLinearMap.toSpanSingleton ℝ
          (Dynamics.phVectorField J R ((s⁻¹) • G)
            (fun z ↦ (s⁻¹) • gradH (s • z)) (ytilde t) (u t)) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (Dynamics.phVectorField J R G gradH (s • ytilde t) (u t)) := by
      ext x
      simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, hvf t, one_smul]
    rwa [hclm] at hd

/-- Empirical sample mean `ȳ = (1 / N) • ∑_{i=1}^N y_i`
(Appendix C, `\eqref{eq:total_variance}`). -/
noncomputable def sampleMean {N n : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, y i

/-- Total variance `σ_y^2 = tr(Σ_y) = (1 / N) ∑_{i=1}^N ‖y_i - ȳ‖₂²`
(Appendix C, `\eqref{eq:total_variance}`). -/
noncomputable def totalVariance {N n : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - sampleMean y‖ ^ 2

/-- Nonnegativity of the empirical total variance. -/
theorem totalVariance_nonneg {N n : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ totalVariance y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Translation equivariance of the sample mean for `0 < N`. -/
theorem sampleMean_add_const {N n : ℕ} (hN : 0 < N)
    (y : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    sampleMean (fun i ↦ y i + v) = sampleMean y + v := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [sampleMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ N v, smul_smul, one_div_mul_cancel hN0, one_smul]

/-- Translation invariance of the total variance (`\eqref{eq:total_variance}`) for `0 < N`. -/
theorem totalVariance_add_const {N n : ℕ} (hN : 0 < N)
    (y : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    totalVariance (fun i ↦ y i + v) = totalVariance y := by
  simp only [totalVariance, sampleMean_add_const hN, add_sub_add_right_eq_sub]

/-- Orthogonal equivariance of the sample mean under a linear isometry `Q`. -/
theorem sampleMean_linearIsometryEquiv {N n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    sampleMean (fun i ↦ Q (y i)) = Q (sampleMean y) := by
  simp only [sampleMean, map_smul, map_sum]

/-- Orthogonal invariance of the total variance (`\eqref{eq:total_variance}`) under a linear
isometry `Q`. -/
theorem totalVariance_linearIsometryEquiv {N n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    totalVariance (fun i ↦ Q (y i)) = totalVariance y := by
  simp only [totalVariance, sampleMean_linearIsometryEquiv, ← map_sub,
    LinearIsometryEquiv.norm_map]

end MassSpringAndScaling

end Papers.arxiv_2609_20399
