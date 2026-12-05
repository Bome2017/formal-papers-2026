module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.PolySpace
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Cell Design Matrices and Polynomial Projection Operators

Formalizes the `ℓ_∞` norm on `EuclideanSpace ℝ (Fin d)`, the polynomial design matrix `Φ(U)`,
Gram matrix `G = Φᵀ Φ`, orthogonal projection `P = Φ G⁻¹ Φᵀ`, residual annihilator `R = I - P`,
pair contrast `d_e = e_r - e_s`, projected pair norm squared `v_e = d_eᵀ R d_e = 2 - Δψᵀ G⁻¹ Δψ`,
spectral and `v_e` lower bounds from `q × q` unisolvent submatrices, and continuity/measurability
of all matrix operators (`eq:cell-projections`, `m.tex:1266--1279`).

## Main declarations

* `Papers.«arxiv-2609.08783».linfNorm`: `ℓ_∞` norm on `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2609.08783».designMatrix`, `gramMatrix`, `projMatrix`, `residMatrix`:
  matrix constructions `Φ, G, P, R` for arbitrary basis evaluations `U : Fin m → E^d`.
* `Papers.«arxiv-2609.08783».minGramEig`, `scaledGramMinEig`: minimum eigenvalue `λ_min(G)`
  and normalized minimum eigenvalue `λ_min(G / m)`.
* `Papers.«arxiv-2609.08783».pairContrast`, `pairResidNormSq`, `pairResidNormSq_eq_two_sub`:
  pair contrast `d_e`, projected norm squared `v_e`, and `v_e = 2 - Δψᵀ G⁻¹ Δψ`.
* `Papers.«arxiv-2609.08783».minGramEig_ge_of_submatrix`,
  `Papers.«arxiv-2609.08783».pairResidNormSq_ge_of_submatrix`: spectral and `v_e` bounds from
  an injective `q`-point unisolvent subconfiguration (`m.tex:1266--1279`).

## Source correspondence

* `m.tex`, Section 3.2 (`eq:cell-projections`, lines 470--517), Appendix A.1 (`m.tex:1175--1187`),
  and Appendix A.2 (`m.tex:1260--1279`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2609_08783

/-! ### 1. `ℓ_∞` norm on `EuclideanSpace ℝ (Fin d)` -/

/-- The `ℓ_∞` norm `‖x‖_∞ = max_j |x j|` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x.ofLp‖

lemma linfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : linfNorm x = ‖x.ofLp‖ := by rfl

lemma linfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm x :=
  norm_nonneg _

lemma linfNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    linfNorm x ≤ r ↔ ∀ j : Fin d, |x j| ≤ r := by
  rw [linfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

lemma abs_apply_le_linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x j| ≤ linfNorm x := by
  rw [linfNorm_def]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp j

lemma linfNorm_sub_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    linfNorm (u - v) = linfNorm (v - u) := by
  rw [linfNorm_def, linfNorm_def, show (u - v).ofLp = -(v - u).ofLp by ext j; simp, norm_neg]

lemma norm_le_sqrt_mul_linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * linfNorm x := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin d, ‖x j‖ ^ 2 ≤ (d : ℝ) * linfNorm x ^ 2 := by
    calc
      ∑ j : Fin d, ‖x j‖ ^ 2 ≤ ∑ _j : Fin d, linfNorm x ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_linfNorm x j) 2
      _ = (d : ℝ) * linfNorm x ^ 2 := by simp
  calc
    Real.sqrt (∑ j : Fin d, ‖x j‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * linfNorm x ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * linfNorm x := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (linfNorm_nonneg x)]

lemma continuous_linfNorm (d : ℕ) : Continuous (linfNorm (d := d)) :=
  continuous_norm.comp (PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ)

lemma measurable_linfNorm (d : ℕ) : Measurable (linfNorm (d := d)) :=
  (continuous_linfNorm d).measurable

/-! ### 2. Design, Gram, projection, and residual matrices for `U : Fin m → E^d` -/

/-- Basis evaluation matrix `Φ(U) ∈ ℝ^{m × q}` with rows `ψ(U_k)ᵀ` (`m.tex:471`). -/
noncomputable def designMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin q) ℝ :=
  fun k c => (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) (U k)

/-- Gram matrix `G(U) = Φ(U)ᵀ Φ(U) ∈ ℝ^{q × q}` (`eq:cell-projections`). -/
noncomputable def gramMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin q) (Fin q) ℝ :=
  (designMatrix ψ U)ᵀ * designMatrix ψ U

/-- Orthogonal projection matrix `P(U) = Φ(U) G(U)⁻¹ Φ(U)ᵀ ∈ ℝ^{m × m}` (`eq:cell-projections`). -/
noncomputable def projMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  designMatrix ψ U * (gramMatrix ψ U)⁻¹ * (designMatrix ψ U)ᵀ

/-- Residual projection matrix `R(U) = I_m - P(U) ∈ ℝ^{m × m}` (`eq:cell-projections`). -/
noncomputable def residMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  1 - projMatrix ψ U

/-- Difference of basis evaluation vectors `Δψ(u, v) = ψ(u) - ψ(v) ∈ ℝ^q`. -/
noncomputable def deltaBasis {d ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (u v : EuclideanSpace ℝ (Fin d)) : Fin q → ℝ :=
  fun c => (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) u - (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) v

/-- Pair contrast vector `d_e = e_r - e_s ∈ ℝ^m` (`m.tex:506`). -/
def pairContrast {m : ℕ} (r s : Fin m) : Fin m → ℝ :=
  Pi.single r 1 - Pi.single s 1

/-- Projected close-pair squared norm `v_e = d_eᵀ R(U) d_e` (`eq:cell-projections`). -/
noncomputable def pairResidNormSq {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (r s : Fin m) : ℝ :=
  pairContrast r s ⬝ᵥ (residMatrix ψ U *ᵥ pairContrast r s)

lemma designMatrix_apply {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) (c : Fin q) :
    designMatrix ψ U k c = (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) (U k) := by rfl

lemma gramMatrix_def {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) :
    gramMatrix ψ U = (designMatrix ψ U)ᵀ * designMatrix ψ U := by rfl

lemma projMatrix_def {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) :
    projMatrix ψ U = designMatrix ψ U * (gramMatrix ψ U)⁻¹ * (designMatrix ψ U)ᵀ := by rfl

lemma residMatrix_def {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) :
    residMatrix ψ U = 1 - projMatrix ψ U := by rfl

lemma deltaBasis_apply {d ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (u v : EuclideanSpace ℝ (Fin d)) (c : Fin q) :
    deltaBasis ψ u v c =
      (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) u - (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) v := by rfl

lemma pairContrast_def {m : ℕ} (r s : Fin m) :
    pairContrast r s = Pi.single r 1 - Pi.single s 1 := by rfl

lemma pairResidNormSq_def {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (r s : Fin m) :
    pairResidNormSq ψ U r s = pairContrast r s ⬝ᵥ (residMatrix ψ U *ᵥ pairContrast r s) := by
  rfl

lemma gramMatrix_posSemidef {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : (gramMatrix ψ U).PosSemidef := by
  rw [gramMatrix_def]
  exact Matrix.posSemidef_transpose_mul_self (designMatrix ψ U)

lemma gramMatrix_isHermitian {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : (gramMatrix ψ U).IsHermitian :=
  (gramMatrix_posSemidef ψ U).isHermitian

lemma gramMatrix_isSymm {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : (gramMatrix ψ U).IsSymm :=
  (gramMatrix_isHermitian ψ U).eq

/-- Minimum eigenvalue `λ_min(G(U))` (defaulting to `0` if `q = 0`). -/
noncomputable def minGramEig {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hq : 0 < q then
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    (gramMatrix_isHermitian ψ U).minEigenvalue
  else 0

/-- Scaled minimum Gram eigenvalue `λ_min(G(U) / m) = λ_min(G(U)) / m` (`0` if `m = 0`). -/
noncomputable def scaledGramMinEig {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if m = 0 then 0 else minGramEig ψ U / (m : ℝ)

lemma minGramEig_eq {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) [Nonempty (Fin q)] :
    minGramEig ψ U = (gramMatrix_isHermitian ψ U).minEigenvalue := by
  simp [minGramEig, hq]

lemma minGramEig_eq_zero {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : ¬ 0 < q) :
    minGramEig ψ U = 0 := by
  simp [minGramEig, hq]

lemma minGramEig_nonneg {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : 0 ≤ minGramEig ψ U := by
  by_cases hq : 0 < q
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    rw [minGramEig_eq ψ U hq]
    exact (gramMatrix_isHermitian ψ U).posSemidef_iff_minEigenvalue_nonneg.mp
      (gramMatrix_posSemidef ψ U)
  · simp [minGramEig, hq]

lemma scaledGramMinEig_eq {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hm : 0 < m) :
    scaledGramMinEig ψ U = minGramEig ψ U / (m : ℝ) := by
  simp [scaledGramMinEig, hm.ne']

lemma scaledGramMinEig_eq_zero {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hm : m = 0) :
    scaledGramMinEig ψ U = 0 := by
  simp [scaledGramMinEig, hm]

lemma scaledGramMinEig_nonneg {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : 0 ≤ scaledGramMinEig ψ U := by
  by_cases hm : m = 0
  · simp [scaledGramMinEig, hm]
  · rw [scaledGramMinEig_eq ψ U (Nat.pos_of_ne_zero hm)]
    exact div_nonneg (minGramEig_nonneg ψ U) (Nat.cast_nonneg m)

lemma gramMatrix_posDef_of_minGramEig_pos {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hpos : 0 < minGramEig ψ U) :
    (gramMatrix ψ U).PosDef := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [minGramEig_eq ψ U hq] at hpos
  exact (gramMatrix_isHermitian ψ U).posDef_iff_minEigenvalue_pos.mpr hpos

lemma gramMatrix_posDef_of_scaledGramMinEig_pos {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hm : 0 < m)
    (hpos : 0 < scaledGramMinEig ψ U) : (gramMatrix ψ U).PosDef := by
  rw [scaledGramMinEig_eq ψ U hm] at hpos
  have hmin : 0 < minGramEig ψ U := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact (div_pos_iff_of_pos_right hm_pos).mp hpos
  exact gramMatrix_posDef_of_minGramEig_pos ψ U hq hmin

lemma dotProduct_gramMatrix_inv_le {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hpos : 0 < minGramEig ψ U)
    (v : Fin q → ℝ) :
    v ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ v) ≤ (minGramEig ψ U)⁻¹ * (v ⬝ᵥ v) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have hG : (gramMatrix ψ U).PosDef := gramMatrix_posDef_of_minGramEig_pos ψ U hq hpos
  rw [minGramEig_eq ψ U hq]
  exact (hG.inv_dotProduct_bounds v).2

section OperatorNorm
open scoped Matrix.Norms.L2Operator

lemma norm_gramMatrix_inv_le {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hq : 0 < q) (hpos : 0 < minGramEig ψ U) :
    ‖(gramMatrix ψ U)⁻¹‖ ≤ (minGramEig ψ U)⁻¹ := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have hG : (gramMatrix ψ U).PosDef := gramMatrix_posDef_of_minGramEig_pos ψ U hq hpos
  rw [minGramEig_eq ψ U hq]
  exact hG.l2_opNorm_inv_eq_inv_minEigenvalue.le

end OperatorNorm

lemma projMatrix_isSymm {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : (projMatrix ψ U).IsSymm := by
  have hG_inv_sym : (gramMatrix ψ U)⁻¹ᵀ = (gramMatrix ψ U)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (gramMatrix_isSymm ψ U).eq]
  rw [Matrix.IsSymm, projMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hG_inv_sym, Matrix.mul_assoc]

lemma residMatrix_isSymm {d ℓ m q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) : (residMatrix ψ U).IsSymm := by
  rw [Matrix.IsSymm, residMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    (projMatrix_isSymm ψ U).eq]

lemma projMatrix_mul_designMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    projMatrix ψ U * designMatrix ψ U = designMatrix ψ U := by
  have hdet : IsUnit (gramMatrix ψ U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [projMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    show (designMatrix ψ U)ᵀ * designMatrix ψ U = gramMatrix ψ U from rfl,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

lemma designMatrix_transpose_mul_projMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    (designMatrix ψ U)ᵀ * projMatrix ψ U = (designMatrix ψ U)ᵀ := by
  have h := congrArg Matrix.transpose (projMatrix_mul_designMatrix ψ U hG)
  rwa [Matrix.transpose_mul, (projMatrix_isSymm ψ U).eq] at h

lemma residMatrix_mul_designMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    residMatrix ψ U * designMatrix ψ U = 0 := by
  rw [residMatrix_def, Matrix.sub_mul, Matrix.one_mul, projMatrix_mul_designMatrix ψ U hG, sub_self]

lemma designMatrix_transpose_mul_residMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    (designMatrix ψ U)ᵀ * residMatrix ψ U = 0 := by
  rw [residMatrix_def, Matrix.mul_sub, Matrix.mul_one,
    designMatrix_transpose_mul_projMatrix ψ U hG, sub_self]

lemma residMatrix_mulVec_poly_eq_zero {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ polyDegLeSubmodule d ℓ) :
    residMatrix ψ U *ᵥ (fun k => p (U k)) = 0 := by
  obtain ⟨c, hc⟩ := mem_polyDegLeSubmodule_exists_coord ψ hp
  have hvec : (fun k => p (U k)) = designMatrix ψ U *ᵥ c := by
    ext k
    simp [Matrix.mulVec, dotProduct, designMatrix_apply, hc (U k), mul_comm]
  rw [hvec, Matrix.mulVec_mulVec, residMatrix_mul_designMatrix ψ U hG, Matrix.zero_mulVec]

lemma projMatrix_mul_self {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    projMatrix ψ U * projMatrix ψ U = projMatrix ψ U := by
  calc
    projMatrix ψ U * projMatrix ψ U
        = (projMatrix ψ U * designMatrix ψ U) * ((gramMatrix ψ U)⁻¹ * (designMatrix ψ U)ᵀ) := by
          rw [projMatrix_def]; simp only [Matrix.mul_assoc]
    _ = designMatrix ψ U * ((gramMatrix ψ U)⁻¹ * (designMatrix ψ U)ᵀ) := by
          rw [projMatrix_mul_designMatrix ψ U hG]
    _ = projMatrix ψ U := by rw [projMatrix_def, Matrix.mul_assoc]

lemma residMatrix_mul_self {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    residMatrix ψ U * residMatrix ψ U = residMatrix ψ U := by
  simp only [residMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    projMatrix_mul_self ψ U hG]
  abel

lemma residMatrix_posSemidef {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) :
    (residMatrix ψ U).PosSemidef := by
  have hid : (residMatrix ψ U)ᵀ * residMatrix ψ U = residMatrix ψ U := by
    rw [(residMatrix_isSymm ψ U).eq, residMatrix_mul_self ψ U hG]
  rw [← hid]
  exact Matrix.posSemidef_transpose_mul_self _

lemma dotProduct_residMatrix_eq_normSq {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef)
    (a : Fin m → ℝ) :
    a ⬝ᵥ (residMatrix ψ U *ᵥ a) = (residMatrix ψ U *ᵥ a) ⬝ᵥ (residMatrix ψ U *ᵥ a) := by
  calc
    a ⬝ᵥ (residMatrix ψ U *ᵥ a)
        = a ⬝ᵥ ((residMatrix ψ U * residMatrix ψ U) *ᵥ a) := by
          rw [residMatrix_mul_self ψ U hG]
    _ = a ⬝ᵥ (residMatrix ψ U *ᵥ (residMatrix ψ U *ᵥ a)) := by
          rw [Matrix.mulVec_mulVec]
    _ = (a ᵥ* residMatrix ψ U) ⬝ᵥ (residMatrix ψ U *ᵥ a) := by
          rw [Matrix.dotProduct_mulVec]
    _ = ((residMatrix ψ U)ᵀ *ᵥ a) ⬝ᵥ (residMatrix ψ U *ᵥ a) := by
          rw [← Matrix.mulVec_transpose]
    _ = (residMatrix ψ U *ᵥ a) ⬝ᵥ (residMatrix ψ U *ᵥ a) := by
          rw [(residMatrix_isSymm ψ U).eq]

lemma pairResidNormSq_nonneg {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef) (r s : Fin m) :
    0 ≤ pairResidNormSq ψ U r s := by
  rw [pairResidNormSq_def, dotProduct_residMatrix_eq_normSq ψ U hG]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma designMatrix_transpose_mulVec_pairContrast {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (r s : Fin m) :
    (designMatrix ψ U)ᵀ *ᵥ pairContrast r s = deltaBasis ψ (U r) (U s) := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pairContrast_def,
    Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    designMatrix_apply, deltaBasis_apply]
  simp [Finset.sum_ite_eq']

/-- Explicit identity `v_e = 2 - Δψ_eᵀ G_Q⁻¹ Δψ_e` for distinct indices `r ≠ s`
(`m.tex:1273`). -/
theorem pairResidNormSq_eq_two_sub {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) {r s : Fin m} (hrs : r ≠ s) :
    pairResidNormSq ψ U r s =
      2 - deltaBasis ψ (U r) (U s) ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ deltaBasis ψ (U r) (U s)) := by
  have hd_dot : pairContrast r s ⬝ᵥ pairContrast r s = 2 := by
    simp only [pairContrast_def, dotProduct, Pi.sub_apply, Pi.single_apply]
    have hsum : ∀ i : Fin m,
        ((if i = r then (1 : ℝ) else 0) - if i = s then 1 else 0) *
          ((if i = r then 1 else 0) - if i = s then 1 else 0) =
        (if i = r then (1 : ℝ) else 0) + if i = s then 1 else 0 := by
      intro i
      by_cases hir : i = r
      · subst hir; simp [hrs]
      · by_cases his : i = s
        · subst his; simp [Ne.symm hrs]
        · simp [hir, his]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
    ring
  have hproj : pairContrast r s ⬝ᵥ (projMatrix ψ U *ᵥ pairContrast r s) =
      deltaBasis ψ (U r) (U s) ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ deltaBasis ψ (U r) (U s)) := by
    calc
      pairContrast r s ⬝ᵥ (projMatrix ψ U *ᵥ pairContrast r s)
          = pairContrast r s ⬝ᵥ
              (designMatrix ψ U *ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ
                ((designMatrix ψ U)ᵀ *ᵥ pairContrast r s))) := by
            rw [projMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = ((designMatrix ψ U)ᵀ *ᵥ pairContrast r s) ⬝ᵥ
            ((gramMatrix ψ U)⁻¹ *ᵥ ((designMatrix ψ U)ᵀ *ᵥ pairContrast r s)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = deltaBasis ψ (U r) (U s) ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ deltaBasis ψ (U r) (U s)) := by
          rw [designMatrix_transpose_mulVec_pairContrast]
  rw [pairResidNormSq_def, residMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    dotProduct_sub, hd_dot, hproj]

lemma pairResidNormSq_le_two {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hG : (gramMatrix ψ U).PosDef)
    {r s : Fin m} (hrs : r ≠ s) :
    pairResidNormSq ψ U r s ≤ 2 := by
  rw [pairResidNormSq_eq_two_sub ψ U hrs]
  have hpsd : ((gramMatrix ψ U)⁻¹).PosSemidef := hG.inv.posSemidef
  have hnn : 0 ≤ deltaBasis ψ (U r) (U s) ⬝ᵥ
      ((gramMatrix ψ U)⁻¹ *ᵥ deltaBasis ψ (U r) (U s)) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec).mp hpsd
    simpa using h.2 (deltaBasis ψ (U r) (U s))
  linarith

/-! ### 3. Submatrix Gram lower bound and certificate bounds (`m.tex:1266--1279`) -/

/-- If `S : Fin q → Fin m` is injective and `V = Φ(U ∘ S)`, then
`λ_min(Vᵀ V) ≤ λ_min(G(U))` (`m.tex:1266--1268`). -/
theorem minGramEig_ge_of_submatrix {d ℓ m q : ℕ} (hq : 0 < q) [Nonempty (Fin q)]
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) {S : Fin q → Fin m} (hS : Function.Injective S) :
    (gramMatrix_isHermitian ψ (U ∘ S)).minEigenvalue ≤ minGramEig ψ U := by
  rw [minGramEig_eq ψ U hq]
  let Gsub : Matrix (Fin q) (Fin q) ℝ := gramMatrix ψ (U ∘ S)
  let D : Matrix (Fin q) (Fin q) ℝ := gramMatrix ψ U - Gsub
  have hD_sym : D.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, (gramMatrix_isSymm ψ U).eq,
      (gramMatrix_isSymm ψ (U ∘ S)).eq]
  have hD_herm : D.IsHermitian := hD_sym
  have hD_quad : ∀ x : Fin q → ℝ, 0 ≤ x ⬝ᵥ (D *ᵥ x) := by
    intro x
    have hquad_gen : ∀ (k : ℕ) (W : Fin k → EuclideanSpace ℝ (Fin d)),
        x ⬝ᵥ (gramMatrix ψ W *ᵥ x) = ∑ i : Fin k, (designMatrix ψ W *ᵥ x) i ^ 2 := by
      intro k W
      calc
        x ⬝ᵥ (((designMatrix ψ W)ᵀ * designMatrix ψ W) *ᵥ x)
            = x ⬝ᵥ ((designMatrix ψ W)ᵀ *ᵥ (designMatrix ψ W *ᵥ x)) := by
              rw [Matrix.mulVec_mulVec]
        _ = (designMatrix ψ W *ᵥ x) ⬝ᵥ (designMatrix ψ W *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ i : Fin k, (designMatrix ψ W *ᵥ x) i ^ 2 := by
              simp [dotProduct, sq]
    have hsub : x ⬝ᵥ (D *ᵥ x) =
        x ⬝ᵥ (gramMatrix ψ U *ᵥ x) - x ⬝ᵥ (Gsub *ᵥ x) := by
      simp [D, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub, hquad_gen m U, hquad_gen q (U ∘ S)]
    have hsum_img : (∑ i : Fin q, (designMatrix ψ (U ∘ S) *ᵥ x) i ^ 2) =
        ∑ k ∈ Finset.univ.image S, (designMatrix ψ U *ᵥ x) k ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => hS hab)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (designMatrix ψ (U ∘ S) *ᵥ x) i = (designMatrix ψ U *ᵥ x) (S i) := by
        simp [Matrix.mulVec, dotProduct, designMatrix_apply]
      rw [heq]
    rw [hsum_img, sub_nonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hD_psd : D.PosSemidef := (Matrix.posSemidef_iff_dotProduct_mulVec).mpr
    ⟨hD_herm, fun x => by simpa using hD_quad x⟩
  have hD_min : 0 ≤ hD_herm.minEigenvalue :=
    hD_herm.posSemidef_iff_minEigenvalue_nonneg.mp hD_psd
  have hadd := (gramMatrix_isHermitian ψ (U ∘ S)).le_minEigenvalue_add hD_herm
  have hEq : gramMatrix ψ (U ∘ S) + D = gramMatrix ψ U := add_sub_cancel Gsub (gramMatrix ψ U)
  rw [((gramMatrix_isHermitian ψ (U ∘ S)).add hD_herm).minEigenvalue_congr hEq
    (gramMatrix_isHermitian ψ U)] at hadd
  linarith

theorem scaledGramMinEig_ge_of_submatrix {d ℓ m q : ℕ} (hq : 0 < q) [Nonempty (Fin q)]
    (hm : 0 < m) (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) {S : Fin q → Fin m} (hS : Function.Injective S)
    {η : ℝ} (hη : η ^ 2 ≤ (gramMatrix_isHermitian ψ (U ∘ S)).minEigenvalue) :
    η ^ 2 / (m : ℝ) ≤ scaledGramMinEig ψ U := by
  rw [scaledGramMinEig_eq ψ U hm]
  exact div_le_div_of_nonneg_right (hη.trans (minGramEig_ge_of_submatrix hq ψ U hS))
    (Nat.cast_nonneg m)

/-- Uniform `v_e ≥ 2 - ‖Δψ_e‖₂² / η²` lower bound on cells with a `q`-point unisolvent
submatrix (`m.tex:1273--1278`). -/
theorem pairResidNormSq_ge_of_submatrix {d ℓ m q : ℕ} (hq : 0 < q) [Nonempty (Fin q)]
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) {S : Fin q → Fin m} (hS : Function.Injective S)
    {η : ℝ} (hη_pos : 0 < η)
    (hη : η ^ 2 ≤ (gramMatrix_isHermitian ψ (U ∘ S)).minEigenvalue)
    {r s : Fin m} (hrs : r ≠ s) :
    2 - (deltaBasis ψ (U r) (U s) ⬝ᵥ deltaBasis ψ (U r) (U s)) / η ^ 2 ≤
      pairResidNormSq ψ U r s := by
  have hmin : η ^ 2 ≤ minGramEig ψ U := hη.trans (minGramEig_ge_of_submatrix hq ψ U hS)
  have hmin_pos : 0 < minGramEig ψ U := lt_of_lt_of_le (sq_pos_of_pos hη_pos) hmin
  have hinv := dotProduct_gramMatrix_inv_le ψ U hq hmin_pos (deltaBasis ψ (U r) (U s))
  have hinv_le : (minGramEig ψ U)⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hη_pos) hmin
  have hdot_nn : 0 ≤ deltaBasis ψ (U r) (U s) ⬝ᵥ deltaBasis ψ (U r) (U s) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [pairResidNormSq_eq_two_sub ψ U hrs, div_eq_mul_inv, mul_comm _ (η ^ 2)⁻¹]
  linarith [hinv.trans (mul_le_mul_of_nonneg_right hinv_le hdot_nn)]

/-! ### 4. Continuity and measurability of matrix operators -/

lemma continuous_designMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Continuous (fun U : Fin m → EuclideanSpace ℝ (Fin d) => designMatrix ψ U) := by
  refine continuous_matrix fun k c => ?_
  have hcd := (contDiff_of_mem_polyDegLeSubmodule (ψ c).2).continuous
  exact hcd.comp (continuous_apply k)

lemma continuous_gramMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Continuous (fun U : Fin m → EuclideanSpace ℝ (Fin d) => gramMatrix ψ U) := by
  have hc : Continuous (fun U : Fin m → EuclideanSpace ℝ (Fin d) => designMatrix ψ U) :=
    continuous_designMatrix ψ
  simpa only [gramMatrix_def] using hc.matrix_transpose.matrix_mul hc

lemma continuous_minGramEig {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Continuous (fun U : Fin m → EuclideanSpace ℝ (Fin d) => minGramEig ψ U) := by
  by_cases hq : 0 < q
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    rw [Metric.continuous_iff]
    intro U ε hε
    have hcont : Continuous (fun V : Fin m → EuclideanSpace ℝ (Fin d) =>
        fun p : Fin q × Fin q => gramMatrix ψ V p.1 p.2) :=
      continuous_pi fun p => (continuous_gramMatrix ψ).matrix_elem p.1 p.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont U (ε / (2 * (q : ℝ)))
      (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun V hVU => ?_⟩
    have hspec := (gramMatrix_isHermitian ψ V).abs_minEigenvalue_sub_le_of_entry_le
      (gramMatrix_isHermitian ψ U) (ε := ε / (2 * (q : ℝ))) fun i j => ?_
    · rw [minGramEig_eq ψ V hq, minGramEig_eq ψ U hq]
      refine lt_of_le_of_lt hspec ?_
      rw [Fintype.card_fin]
      calc
        (q : ℝ) * (ε / (2 * (q : ℝ))) = ε / 2 := by
          field_simp [(Nat.cast_pos.mpr hq).ne']
        _ < ε := half_lt_self hε
    · have hij : dist (gramMatrix ψ V i j) (gramMatrix ψ U i j) < ε / (2 * (q : ℝ)) :=
        (dist_le_pi_dist _ _ (i, j)).trans_lt (hball V hVU)
      simpa [Real.dist_eq] using hij.le
  · simp only [minGramEig, hq, ↓reduceDIte]
    exact continuous_const

lemma continuous_scaledGramMinEig {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Continuous (fun U : Fin m → EuclideanSpace ℝ (Fin d) => scaledGramMinEig ψ U) := by
  by_cases hm : m = 0
  · simp only [scaledGramMinEig, hm, ↓reduceIte]
    exact continuous_const
  · simp_rw [scaledGramMinEig_eq _ _ (Nat.pos_of_ne_zero hm)]
    exact (continuous_minGramEig ψ).div_const _

lemma measurable_gramMatrix_inv {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => (gramMatrix ψ U)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp (continuous_gramMatrix ψ).measurable

lemma measurable_projMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => projMatrix ψ U) := by
  have hm_design : Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => designMatrix ψ U) :=
    (continuous_designMatrix ψ).measurable
  have hm_t : Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => (designMatrix ψ U)ᵀ) :=
    (continuous_designMatrix ψ).matrix_transpose.measurable
  have hm_left : Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) =>
      designMatrix ψ U * (gramMatrix ψ U)⁻¹) :=
    TauCeti.measurable_matrix_mul.comp (hm_design.prodMk (measurable_gramMatrix_inv ψ))
  simp only [projMatrix_def]
  exact TauCeti.measurable_matrix_mul.comp (hm_left.prodMk hm_t)

lemma measurable_residMatrix {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => residMatrix ψ U) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [residMatrix_def, Matrix.sub_apply]
  exact measurable_const.sub ((measurable_projMatrix ψ).eval_matrix (i := i) (j := j))

lemma measurable_pairResidNormSq {d ℓ m q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r s : Fin m) :
    Measurable (fun U : Fin m → EuclideanSpace ℝ (Fin d) => pairResidNormSq ψ U r s) := by
  simp only [pairResidNormSq_def, dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul ?_
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  exact ((measurable_residMatrix ψ).eval_matrix (i := i) (j := j)).mul measurable_const

end Papers.arxiv_2609_08783
