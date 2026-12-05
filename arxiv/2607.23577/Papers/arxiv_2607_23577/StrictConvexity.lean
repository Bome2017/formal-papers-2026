module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Local Strict Convexity of Mglasso (Theorem 1)

Gershgorin and Weyl spectral bounds on the support-restricted $\epsilon$-sup-norm ball
$\mathcal{B}_{\infty, E}^+(\epsilon)$, the local strict-convexity threshold
$K(\Omega^0, L_1, \epsilon, d)$, second-derivative estimates along line segments for both the
negative log-determinant and the relative-heterogeneity penalty, and Theorem 1: local strict
convexity and minimizer uniqueness of the Mglasso objective `mglassoObj` (`arXiv:2607.23577v1`),
proved under standard Lean axioms.

## Main declarations

- **Spectral bounds (`(34)-(38)`)**: `isHermitian_l2_opNorm_le_lInfOpNorm`,
  `maxEigenvalue_le_of_supNormSupportPosDefBall`, `trace_sqrt_inv_mul_sqrt_inv_sq_eq`,
  `frobeniusNormSq_sqrt_inv_mul_sqrt_inv_ge`.
- **Threshold constant & line derivatives (`(39)-(45)`)**: `localStrictConvexConst`,
  `localStrictConvexConst_def`, `localStrictConvexConst_pos`,
  `strictConvexOn_of_hasDerivWithinAt2_pos`, `deriv2_neg_log_det_line_eq`,
  `deriv2_neg_log_det_line_ge`.
- **Theorem 1**: `strictConvexOn_mglassoObj_supNormSupportPosDefBall`,
  `eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall`.

## Source correspondence (`main2.tex`)

- `\label{Theorem 1}`, `\label{(33)}`–`\label{(45)}`: `isHermitian_l2_opNorm_le_lInfOpNorm`,
  `maxEigenvalue_le_of_supNormSupportPosDefBall`, `frobeniusNormSq_sqrt_inv_mul_sqrt_inv_ge`,
  `localStrictConvexConst`, `localStrictConvexConst_pos`, `deriv2_neg_log_det_line_eq`,
  `strictConvexOn_mglassoObj_supNormSupportPosDefBall`,
  `eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall`.

## Formalization notes

In line with `main2.tex`'s assumption that the support $E$ is identified prior to local
optimization, `strictConvexOn_mglassoObj_supNormSupportPosDefBall` restricts the neighborhood
`((32))` to `supNormSupportPosDefBall Ω₀ E ε` (see `Papers/arxiv_2607_23577/README.md`,
`## Formalization Notes`, for the accompanying witnesses in `ErrataWitnesses`). Additionally,
`localStrictConvexConst` guards an empty edge set `E` by returning `0`, while under
`HasCommonSupport Ω₀ E` and `HasEigenvalueBounds Ω₀ L₁` on nonempty `V` and `ι`, `E` is nonempty
and `localStrictConvexConst Ω₀ E L₁ ε > 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_23577

/-! ### 1. Gershgorin and Weyl Spectral Bounds `(34)-(38)` -/

section SpectralBounds

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Every real Hermitian matrix satisfies `‖A‖₂ ≤ ‖A‖_∞` via Gershgorin row-disk localization
of its orthonormal eigenbasis. -/
theorem isHermitian_l2_opNorm_le_lInfOpNorm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ‖A‖ ≤ lInfOpNorm A := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (lInfOpNorm_nonneg A)).mpr fun k ↦ ?_
  have hne : (hA.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hA.eigenvectorBasis.norm_eq_one k
    rw [show hA.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨i, hi⟩ :=
    Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul (hA.mulVec_eigenvectorBasis k) hne
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hi
  have hrow : ∑ j : V, |A i j| ≤ lInfOpNorm A := ((lInfOpNorm_le_iff A).mp le_rfl).2 i
  have hadd : |hA.eigenvalues k| ≤ ‖hA.eigenvalues k - A i i‖ + |A i i| := by
    simpa only [Real.norm_eq_abs, sub_add_cancel] using
      abs_add_le (hA.eigenvalues k - A i i) (A i i)
  have hsum : (∑ j ∈ Finset.univ.erase i, |A i j|) + |A i i| = ∑ j : V, |A i j| := by
    rw [add_comm]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ |A i j|) (Finset.mem_univ i)
  calc |hA.eigenvalues k| ≤ ‖hA.eigenvalues k - A i i‖ + |A i i| := hadd
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + |A i i| := add_le_add hi le_rfl
    _ = ∑ j : V, |A i j| := by simpa only [Real.norm_eq_abs] using hsum
    _ ≤ lInfOpNorm A := hrow

/-- On `supNormSupportPosDefBall Ω₀ E ε` under `HasCommonSupport` and `HasEigenvalueBounds`,
every matrix `Ω l` satisfies `Λ_max(Ω l) ≤ L₁⁻¹ + d * ε`. -/
theorem maxEigenvalue_le_of_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω₀ Ω : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hΩball : Ω ∈ supNormSupportPosDefBall Ω₀ E ε) (l : ι) (hΩ : (Ω l).IsHermitian) :
    hΩ.maxEigenvalue ≤ L₁⁻¹ + (maxRowCard E : ℝ) * ε := by
  obtain ⟨hΩ₀, _, hmax₀⟩ := heig.2 l
  obtain ⟨_, hsuppΩ, hball⟩ := (mem_supNormSupportPosDefBall_iff).mp hΩball
  have hdiff_supp : HasSupportIn (Ω l - Ω₀ l) E := by
    rw [hasSupportIn_iff]
    intro i j hij
    have h1 : Ω l i j = 0 := (hasSupportIn_iff _ _).mp (hsuppΩ l) i j hij
    have h2 : Ω₀ l i j = 0 := not_not.mp (((hasCommonSupport_iff _ _).mp hsupp l i j).not.mp hij)
    simp [Matrix.sub_apply, h1, h2]
  have hweyl := (abs_le.mp (hΩ.abs_maxEigenvalue_sub_le_l2_opNorm hΩ₀)).2
  have hl2 : ‖Ω l - Ω₀ l‖ ≤ lInfOpNorm (Ω l - Ω₀ l) :=
    isHermitian_l2_opNorm_le_lInfOpNorm (hΩ.sub hΩ₀)
  have hrow := lInfOpNorm_le_maxRowCard_mul_entryMaxNorm hdiff_supp
  have hentry : (maxRowCard E : ℝ) * Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ (maxRowCard E : ℝ) * ε :=
    mul_le_mul_of_nonneg_left ((mem_supNormBall_iff).mp hball l) (Nat.cast_nonneg _)
  linarith

/-- Trace identity relating `(Ω⁻¹^(1/2) * U * Ω⁻¹^(1/2)) ^ 2` to `Ω⁻¹ * U * Ω⁻¹ * U`. -/
theorem trace_sqrt_inv_mul_sqrt_inv_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : Matrix V V ℝ} (hΩ : Ω.PosDef) (U : Matrix V V ℝ) :
    ((CFC.sqrt Ω⁻¹ * U * CFC.sqrt Ω⁻¹) * (CFC.sqrt Ω⁻¹ * U * CFC.sqrt Ω⁻¹)).trace =
      (Ω⁻¹ * U * Ω⁻¹ * U).trace := by
  rw [hΩ.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self U,
    Matrix.trace_mul_comm (U * Ω⁻¹ * U) Ω⁻¹]
  simp only [Matrix.mul_assoc]

private lemma frobeniusNormSq_sqrt_inv_mul_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω : Matrix V V ℝ} (hΩ : Ω.PosDef) {C : ℝ}
    (hmax : hΩ.isHermitian.maxEigenvalue ≤ C) (A : Matrix V V ℝ) :
    C⁻¹ * frobeniusNormSq A ≤ frobeniusNormSq (CFC.sqrt Ω⁻¹ * A) := by
  let R : Matrix V V ℝ := CFC.sqrt Ω⁻¹
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω⁻¹)).isHermitian
  have hRT : Rᵀ = R := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm
  have hR_sq : R * R = Ω⁻¹ := CFC.sqrt_mul_sqrt_self Ω⁻¹ hΩ.inv.posSemidef.nonneg
  have hmax_pos : 0 < hΩ.isHermitian.maxEigenvalue :=
    hΩ.minEigenvalue_pos.trans_le hΩ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hinv_le : C⁻¹ ≤ hΩ.inv.isHermitian.minEigenvalue := by
    rw [hΩ.minEigenvalue_inv]; exact inv_anti₀ hmax_pos hmax
  have hcol : ∀ j : V, C⁻¹ * ∑ i : V, A i j ^ 2 ≤ ∑ i : V, (R * A) i j ^ 2 := fun j ↦ by
    let v : V → ℝ := fun i ↦ A i j
    have hsum_sq : (∑ i : V, (R * A) i j ^ 2) = v ⬝ᵥ Ω⁻¹ *ᵥ v := by
      have hmulv : ∀ i : V, (R * A) i j = (R *ᵥ v) i := fun i ↦ by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
      calc ∑ i : V, (R * A) i j ^ 2 = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by simp [dotProduct, sq, hmulv]
        _ = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ v)) := (Matrix.dotProduct_mulVec v Rᵀ (R *ᵥ v)).symm
        _ = v ⬝ᵥ (Ω⁻¹ *ᵥ v) := by rw [hRT, Matrix.mulVec_mulVec, hR_sq]
    have hquad := hΩ.inv.isHermitian.minEigenvalue_mul_dotProduct_le v
    have hdot : v ⬝ᵥ v = ∑ i : V, A i j ^ 2 := by simp [dotProduct, sq, v]
    have hdot_nn : 0 ≤ v ⬝ᵥ v := by rw [hdot]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hsum_sq, ← hdot]; exact (mul_le_mul_of_nonneg_right hinv_le hdot_nn).trans hquad
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm, Finset.mul_sum]
  calc ∑ j : V, C⁻¹ * ∑ i : V, A i j ^ 2
      ≤ ∑ j : V, ∑ i : V, (R * A) i j ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ∑ i : V, ∑ j : V, (R * A) i j ^ 2 := Finset.sum_comm

private lemma frobeniusNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq Mᵀ = frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]; rfl

/-- Curvature lower bound `(37)` for the negative log-determinant Hessian quadratic form. -/
theorem frobeniusNormSq_sqrt_inv_mul_sqrt_inv_ge {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω U : Matrix V V ℝ} (hΩ : Ω.PosDef) {C : ℝ} (hC : 0 < C)
    (hmax : hΩ.isHermitian.maxEigenvalue ≤ C) (hU : U.IsHermitian) :
    C⁻¹ ^ 2 * frobeniusNormSq U ≤
      ((CFC.sqrt Ω⁻¹ * U * CFC.sqrt Ω⁻¹) * (CFC.sqrt Ω⁻¹ * U * CFC.sqrt Ω⁻¹)).trace := by
  let R : Matrix V V ℝ := CFC.sqrt Ω⁻¹
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω⁻¹)).isHermitian
  have hRT : Rᵀ = R := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm
  have hUT : Uᵀ = U := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  rw [← frobeniusNormSq_eq_trace_sq (Matrix.isHermitian_sqrt_mul_mul_sqrt Ω⁻¹ hU)]
  have h1 := frobeniusNormSq_sqrt_inv_mul_ge hΩ hmax (U * R)
  have h2 := frobeniusNormSq_sqrt_inv_mul_ge hΩ hmax U
  have hT_eq : frobeniusNormSq (U * R) = frobeniusNormSq (R * U) := by
    rw [← frobeniusNormSq_transpose (U * R), Matrix.transpose_mul, hRT, hUT]
  calc C⁻¹ ^ 2 * frobeniusNormSq U = C⁻¹ * (C⁻¹ * frobeniusNormSq U) := by ring
    _ ≤ C⁻¹ * frobeniusNormSq (R * U) := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hC).le
    _ = C⁻¹ * frobeniusNormSq (U * R) := by rw [hT_eq]
    _ ≤ frobeniusNormSq (R * (U * R)) := h1
    _ = frobeniusNormSq (R * U * R) := by rw [Matrix.mul_assoc]

end SpectralBounds

/-! ### 2. Local Strict-Convexity Threshold Constant `(45)` -/

section LocalStrictConvexConst

variable {V ι : Type*}

/-- Local strict-convexity threshold constant
`K(Ω₀, L₁, ε, d) = (min_{(i,j) ∈ E} |mean Ω₀ i j| - ε)^4 /`
`(16 max_{(i,j)} (max_l |Ω₀ l i j| + ε)^2) * (L₁⁻¹ + d ε)⁻²`.
Returns `0` when `E` is empty. -/
def localStrictConvexConst [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (L₁ ε : ℝ) : ℝ :=
  if hE : E.Nonempty then
    (E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) - ε) ^ 4 /
      (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
        (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2) *
      (L₁⁻¹ + (maxRowCard E : ℝ) * ε)⁻¹ ^ 2
  else 0

/-- Definitional expansion of `localStrictConvexConst`. -/
lemma localStrictConvexConst_def [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (L₁ ε : ℝ) :
    localStrictConvexConst Ω₀ E L₁ ε =
      if hE : E.Nonempty then
        (E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) - ε) ^ 4 /
          (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
            (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2) *
          (L₁⁻¹ + (maxRowCard E : ℝ) * ε)⁻¹ ^ 2
      else 0 := rfl

private lemma nonempty_support_of_hasCommonSupport_posDef [Nonempty V] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀) : E.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  exact ⟨(i₀, i₀), ((hasCommonSupport_iff Ω₀ E).mp hsupp l₀ i₀ i₀).mpr (hpd l₀).diag_pos.ne'⟩

private lemma maxEntrySup_pos [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {ε : ℝ} (hpd : ArePosDef Ω₀) (hε : 0 ≤ ε) :
    0 < Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  have hdiag : 0 < |Ω₀ l₀ i₀ i₀| + ε := by
    linarith [(hpd l₀).diag_pos (i := i₀), le_abs_self (Ω₀ l₀ i₀ i₀)]
  have hl : |Ω₀ l₀ i₀ i₀| + ε ≤
      Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l i₀ i₀|) + ε :=
    add_le_add (Finset.le_sup' (fun l : ι ↦ |Ω₀ l i₀ i₀|) (Finset.mem_univ l₀)) le_rfl
  exact (pow_pos (hdiag.trans_le hl) 2).trans_le (Finset.le_sup' (fun p : V × V ↦
    (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2)
    (Finset.mem_univ (i₀, i₀)))

/-- Under `HasCommonSupport`, `HasEigenvalueBounds`, `0 ≤ ε`, and `∀ p ∈ E, ε < |meanMat Ω₀ p|`,
`localStrictConvexConst Ω₀ E L₁ ε` is strictly positive. -/
theorem localStrictConvexConst_pos [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁) (hε : 0 ≤ ε)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|) :
    0 < localStrictConvexConst Ω₀ E L₁ ε := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_support_of_hasCommonSupport_posDef hsupp hpd
  rw [localStrictConvexConst_def]; split_ifs
  have hnum : 0 < E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) - ε :=
    sub_pos.mpr ((Finset.lt_inf'_iff hE).mpr hmin)
  have hsup_pos := maxEntrySup_pos hpd hε
  have hC_pos : 0 < L₁⁻¹ + (maxRowCard E : ℝ) * ε :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr heig.1) (mul_nonneg (Nat.cast_nonneg _) hε)
  positivity

private lemma eps_nonneg_of_mem_supNormSupportPosDefBall [Fintype V] [Nonempty ι]
    {Ω₀ Ω : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hΩ : Ω ∈ supNormSupportPosDefBall Ω₀ E ε) : 0 ≤ ε := by
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  exact (Matrix.entryMaxNorm_nonneg (Ω l₀ - Ω₀ l₀)).trans
    ((mem_supNormBall_iff).mp ((mem_supNormSupportPosDefBall_iff).mp hΩ).2.2 l₀)

private lemma abs_meanMat_sub_le_of_mem_supNormBall [Fintype V] [Fintype ι] [Nonempty ι]
    {Ω₀ Ω : ι → Matrix V V ℝ} {ε : ℝ} (hΩ : Ω ∈ supNormBall Ω₀ ε) (i j : V) :
    |meanMat Ω i j - meanMat Ω₀ i j| ≤ ε := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_nn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := (inv_pos.mpr hcard_pos).le
  rw [show meanMat Ω i j - meanMat Ω₀ i j = (meanMat Ω - meanMat Ω₀) i j from rfl,
    ← meanMat_sub Ω Ω₀, meanMat_apply, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  calc (Fintype.card ι : ℝ)⁻¹ * |∑ l : ι, (Ω l - Ω₀ l) i j|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, |(Ω l - Ω₀ l) i j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, Matrix.entryMaxNorm (Ω l - Ω₀ l) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ Matrix.abs_entry_le_entryMaxNorm _ i j) hinv_nn
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _l : ι, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ (mem_supNormBall_iff).mp hΩ l)
          hinv_nn
    _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']

private lemma meanMat_lower_of_mem_supNormSupportPosDefBall [Fintype V] [Fintype ι] [Nonempty ι]
    {Ω₀ Ω : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hΩ : Ω ∈ supNormSupportPosDefBall Ω₀ E ε) {p : V × V} (hp : p ∈ E) :
    0 < |meanMat Ω₀ p.1 p.2| - ε ∧ |meanMat Ω₀ p.1 p.2| - ε ≤ |meanMat Ω p.1 p.2| := by
  have hdiff := abs_meanMat_sub_le_of_mem_supNormBall
    ((mem_supNormSupportPosDefBall_iff).mp hΩ).2.2 p.1 p.2
  have htri : |meanMat Ω₀ p.1 p.2| - |meanMat Ω p.1 p.2| ≤
      |meanMat Ω p.1 p.2 - meanMat Ω₀ p.1 p.2| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  exact ⟨sub_pos.mpr (hmin p hp), by linarith⟩

end LocalStrictConvexConst

/-! ### 3. 1D Line Derivatives and Hessian Bounds `(39)-(43)` -/

section LineConvexityCalculus

open Filter Topology
open scoped MatrixOrder

/-- Second-derivative test for strict convexity using `HasDerivWithinAt` on `interior D`. -/
theorem strictConvexOn_of_hasDerivWithinAt2_pos {D : Set ℝ} (hD : Convex ℝ D)
    {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x)
    (hf'' : ∀ x ∈ interior D, HasDerivWithinAt f' (f'' x) (interior D) x)
    (hf''₀ : ∀ x ∈ interior D, 0 < f'' x) :
    StrictConvexOn ℝ D f := by
  have hEq : (interior D).EqOn (deriv f) f' := deriv_eqOn isOpen_interior hf'
  refine strictConvexOn_of_deriv2_pos hD hf fun x hx ↦ ?_
  have hderiv2 : deriv (deriv f) x = f'' x :=
    deriv_eqOn isOpen_interior (fun y hy ↦ (hf'' y hy).congr hEq (hEq hy)) hx
  change 0 < deriv (deriv f) x
  rw [hderiv2]; exact hf''₀ x hx

private lemma ones_hadamard_eq {V : Type*} (M : Matrix V V ℝ) :
    Matrix.of (fun _ _ : V ↦ (1 : ℝ)) ⊙ M = M := by
  ext i j; simp [Matrix.hadamard_apply]

private lemma hasDerivAt_neg_log_det_line_second {V : Type*} [Fintype V] [DecidableEq V]
    {A U : Matrix V V ℝ} (hU : U.IsHermitian)
    (hpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (A + s • U).PosDef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (A + s • U).det)
      (deriv (fun s : ℝ ↦ -Real.log (A + s • U).det) t) t ∧
      HasDerivAt (deriv (fun s : ℝ ↦ -Real.log (A + s • U).det))
        (((CFC.sqrt (A + t • U)⁻¹ * U * CFC.sqrt (A + t • U)⁻¹) ^ 2).trace) t := by
  let onesMat : Matrix V V ℝ := Matrix.of (fun _ _ ↦ 1)
  let B : Matrix V V ℝ := A + t • U
  have hB_ones : (onesMat ⊙ B).PosDef := (ones_hadamard_eq B).symm ▸ hpos t ht
  have hU_ones : (onesMat ⊙ U).IsHermitian := (ones_hadamard_eq U).symm ▸ hU
  let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (onesMat ⊙ B)⁻¹ hU_ones).eigenvalues
  let f : ℝ → ℝ := fun s ↦ -Real.log (A + s • U).det
  let g : ℝ → ℝ := fun r ↦ -∑ i : V, lam i / (1 + r * lam i)
  have hshift : ∀ s : ℝ, onesMat ⊙ (B + (s - t) • U) = A + s • U := fun s ↦ by
    rw [ones_hadamard_eq]; ext i j; simp [B]; ring
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g (s - t)) s := fun s hs ↦ by
    have hBs : (onesMat ⊙ (B + (s - t) • U)).PosDef := by rw [hshift s]; exact hpos s hs
    have hsub : HasDerivAt (fun x : ℝ ↦ x - t) 1 s := by
      simpa using (hasDerivAt_id s).sub_const t
    have hcomp := (hasDerivAt_neg_log_det_hadamard_line hB_ones hU_ones hBs).comp s hsub
    have hfn : ((fun r ↦ -Real.log (onesMat ⊙ (B + r • U)).det) ∘ fun x : ℝ ↦ x - t) = f := by
      ext s'; simp [f, hshift s']
    rw [hfn] at hcomp; simpa only [mul_one, g] using hcomp
  have hf_diff : HasDerivAt f (deriv f t) t := (hf_deriv t ht).differentiableAt.hasDerivAt
  have hderiv_eq : ∀ᶠ s in 𝓝 t, deriv f s = g (s - t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact (hf_deriv s hs).deriv
  have hB0 : (onesMat ⊙ (B + (0 : ℝ) • U)).PosDef := by
    simpa only [zero_smul, add_zero] using hB_ones
  have hg0 : HasDerivAt g (∑ i : V, lam i ^ 2) 0 := by
    simpa only [zero_mul, add_zero, one_pow, div_one] using
      hasDerivAt_deriv_neg_log_det_hadamard_line hB_ones hU_ones hB0
  have hsub_t : HasDerivAt (fun x : ℝ ↦ x - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hg_comp := hg0.comp_of_eq t hsub_t (sub_self t).symm
  rw [mul_one] at hg_comp
  have hM_eq : CFC.sqrt (onesMat ⊙ B)⁻¹ * (onesMat ⊙ U) * CFC.sqrt (onesMat ⊙ B)⁻¹ =
      CFC.sqrt B⁻¹ * U * CFC.sqrt B⁻¹ := by rw [ones_hadamard_eq B, ones_hadamard_eq U]
  have htrace : ((CFC.sqrt B⁻¹ * U * CFC.sqrt B⁻¹) ^ 2).trace = ∑ i : V, lam i ^ 2 :=
    (congrArg (fun M : Matrix V V ℝ ↦ (M ^ 2).trace) hM_eq.symm).trans
      ((Matrix.isHermitian_sqrt_mul_mul_sqrt (onesMat ⊙ B)⁻¹
        hU_ones).trace_pow_eq_sum_eigenvalues_pow 2)
  refine ⟨hf_diff, ?_⟩; rw [htrace]; exact hg_comp.congr_of_eventuallyEq hderiv_eq

/-- Exact second directional derivative of `s ↦ -Real.log (A + s • U).det` along `(0, 1)`. -/
theorem deriv2_neg_log_det_line_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A U : Matrix V V ℝ} (hU : U.IsHermitian)
    (hpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (A + s • U).PosDef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv^[2] (fun s : ℝ ↦ -Real.log (A + s • U).det) t =
      ((CFC.sqrt (A + t • U)⁻¹ * U * CFC.sqrt (A + t • U)⁻¹) ^ 2).trace :=
  (hasDerivAt_neg_log_det_line_second hU hpos ht).2.deriv

private lemma mem_line_supNormSupportPosDefBall {V ι : Type*} [Fintype V]
    {Ω₀ Ω₁ Ω₂ : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hΩ₁ : Ω₁ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hΩ₂ : Ω₂ ∈ supNormSupportPosDefBall Ω₀ E ε) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Ω₁ + t • (Ω₂ - Ω₁) ∈ supNormSupportPosDefBall Ω₀ E ε := by
  have hcomb : Ω₁ + t • (Ω₂ - Ω₁) = (1 - t) • Ω₁ + t • Ω₂ := by
    ext l i j; simp; ring
  rw [hcomb]
  exact convex_supNormSupportPosDefBall Ω₀ E ε hΩ₁ hΩ₂ (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)

/-- Lower bound `(37)` for the second directional derivative of `-log det` on
`supNormSupportPosDefBall Ω₀ E ε`. -/
theorem deriv2_neg_log_det_line_ge {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω₀ Ω₁ Ω₂ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hΩ₁ : Ω₁ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hΩ₂ : Ω₂ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (l : ι) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let U := Ω₂ l - Ω₁ l
    (L₁⁻¹ + (maxRowCard E : ℝ) * ε)⁻¹ ^ 2 * frobeniusNormSq U ≤
      deriv^[2] (fun s : ℝ ↦ -Real.log (Ω₁ l + s • U).det) t := by
  intro U
  have hline_ball : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Ω₁ + s • (Ω₂ - Ω₁) ∈ supNormSupportPosDefBall Ω₀ E ε := fun s hs ↦
    mem_line_supNormSupportPosDefBall hΩ₁ hΩ₂ (Set.Ioo_subset_Icc_self hs)
  have hpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (Ω₁ l + s • U).PosDef := fun s hs ↦
    ((mem_supNormSupportPosDefBall_iff).mp (hline_ball s hs)).1 l
  have hU_herm : U.IsHermitian :=
    (((mem_supNormSupportPosDefBall_iff).mp hΩ₂).1 l).isHermitian.sub
      (((mem_supNormSupportPosDefBall_iff).mp hΩ₁).1 l).isHermitian
  rw [deriv2_neg_log_det_line_eq hU_herm hpos ht]; conv_rhs => rw [pow_two]
  have hΩt_ball := hline_ball t ht
  have hΩt_pd : (Ω₁ l + t • U).PosDef := hpos t ht
  have hmax_le := maxEigenvalue_le_of_supNormSupportPosDefBall hsupp heig hΩt_ball l
    hΩt_pd.isHermitian
  have hC_pos : 0 < L₁⁻¹ + (maxRowCard E : ℝ) * ε :=
    (hΩt_pd.minEigenvalue_pos.trans_le hΩt_pd.isHermitian.minEigenvalue_le_maxEigenvalue).trans_le
      hmax_le
  exact frobeniusNormSq_sqrt_inv_mul_sqrt_inv_ge hΩt_pd hC_pos hmax_le hU_herm

private lemma sum_sq_div_mean_eq {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hm : (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, x l ≠ 0) :
    (∑ l : ι, (x l - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2 /
      ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2) =
      (Fintype.card ι : ℝ) ^ 2 * ((∑ l : ι, x l ^ 2) / (∑ l : ι, x l) ^ 2) -
        (Fintype.card ι : ℝ) := by
  let L : ℝ := Fintype.card ι
  let mbar : ℝ := L⁻¹ * ∑ l : ι, x l
  have hL : L ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (∑ l : ι, x l) ≠ 0 := fun h0 ↦ hm (by simp [h0])
  calc ∑ l : ι, (x l - mbar) ^ 2 / mbar ^ 2
      = (∑ l : ι, (x l - mbar) ^ 2) / mbar ^ 2 := (Finset.sum_div _ _ _).symm
    _ = (∑ l : ι, (x l ^ 2 - 2 * mbar * x l + mbar ^ 2)) / mbar ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ((∑ l : ι, x l ^ 2) - 2 * mbar * (∑ l : ι, x l) + L * mbar ^ 2) / mbar ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L]
    _ = L ^ 2 * ((∑ l : ι, x l ^ 2) / (∑ l : ι, x l) ^ 2) - L := by
        dsimp only [mbar]
        field_simp [hL, hs]
        ring

private def hetEntryFun {ι : Type*} [Fintype ι] (m u : ι → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ 2 *
    ((∑ l : ι, (m l + t * u l) ^ 2) / (∑ l : ι, (m l + t * u l)) ^ 2) - Fintype.card ι

private def hetEntryDeriv1 {ι : Type*} [Fintype ι] (m u : ι → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ 2 *
    (2 * ((∑ l : ι, (m l + t * u l) * u l) * (∑ l : ι, (m l + t * u l)) -
      (∑ l : ι, u l) * (∑ l : ι, (m l + t * u l) ^ 2)) /
      (∑ l : ι, (m l + t * u l)) ^ 3)

private def hetEntryDeriv2 {ι : Type*} [Fintype ι] (x u : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ 2 *
    (2 * (∑ l : ι, u l ^ 2) / (∑ l : ι, x l) ^ 2 -
      8 * (∑ l : ι, u l) * (∑ l : ι, x l * u l) / (∑ l : ι, x l) ^ 3 +
      6 * (∑ l : ι, u l) ^ 2 * (∑ l : ι, x l ^ 2) / (∑ l : ι, x l) ^ 4)

private lemma hasDerivAt_hetEntry_and_deriv2 {ι : Type*} [Fintype ι] [Nonempty ι]
    (m u : ι → ℝ) {t : ℝ} (hs : ∑ l : ι, (m l + t * u l) ≠ 0) :
    HasDerivAt (hetEntryFun m u) (hetEntryDeriv1 m u t) t ∧
      HasDerivAt (hetEntryDeriv1 m u) (hetEntryDeriv2 (fun l ↦ m l + t * u l) u) t := by
  let L : ℝ := Fintype.card ι
  let a : ℝ → ℝ := fun r ↦ ∑ l : ι, (m l + r * u l) ^ 2
  let b : ℝ → ℝ := fun r ↦ ∑ l : ι, (m l + r * u l) * u l
  let c : ℝ := ∑ l : ι, u l ^ 2
  let s : ℝ → ℝ := fun r ↦ ∑ l : ι, (m l + r * u l)
  let r : ℝ := ∑ l : ι, u l
  have hx : ∀ l : ι, ∀ τ : ℝ, HasDerivAt (fun z : ℝ ↦ m l + z * u l) (u l) τ := fun l τ ↦ by
    simpa using ((hasDerivAt_id τ).mul_const (u l)).const_add (m l)
  have ha : ∀ τ : ℝ, HasDerivAt a (2 * b τ) τ := fun τ ↦ by
    have hsum : HasDerivAt a (∑ l : ι, 2 * (m l + τ * u l) ^ 1 * u l) τ :=
      HasDerivAt.fun_sum fun l _ ↦ by simpa using (hx l τ).fun_pow 2
    refine hsum.congr_deriv ?_
    simp only [pow_one, mul_assoc, ← Finset.mul_sum, b]
  have hb : HasDerivAt b c t := by
    have hsum : HasDerivAt b (∑ l : ι, u l * u l) t :=
      HasDerivAt.fun_sum fun l _ ↦ by simpa using (hx l t).mul_const (u l)
    exact hsum.congr_deriv (Finset.sum_congr rfl fun l _ ↦ (sq (u l)).symm)
  have hs_deriv : ∀ τ : ℝ, HasDerivAt s r τ := fun τ ↦ HasDerivAt.fun_sum fun l _ ↦ hx l τ
  have hs2 : HasDerivAt (fun τ ↦ s τ ^ 2) (2 * s t * r) t := by
    simpa [pow_one, mul_assoc] using (hs_deriv t).fun_pow 2
  have h1 : HasDerivAt (hetEntryFun m u) (hetEntryDeriv1 m u t) t := by
    refine ((((ha t).div hs2 (pow_ne_zero 2 hs)).const_mul (L ^ 2)).sub_const L).congr_deriv ?_
    dsimp only [hetEntryDeriv1, L, a, b, s, r]
    field_simp [hs]
  have hN : HasDerivAt (fun τ ↦ b τ * s τ - r * a τ) (c * s t - r * b t) t :=
    ((hb.mul (hs_deriv t)).sub ((ha t).const_mul r)).congr_deriv (by ring)
  have hs3 : HasDerivAt (fun τ ↦ s τ ^ 3) (3 * s t ^ 2 * r) t := by
    simpa [mul_assoc] using (hs_deriv t).fun_pow 3
  have hf'_eq : hetEntryDeriv1 m u = fun τ ↦ (2 * L ^ 2) * ((b τ * s τ - r * a τ) / s τ ^ 3) := by
    ext τ; dsimp only [hetEntryDeriv1]; ring
  have h2 : HasDerivAt (hetEntryDeriv1 m u) (hetEntryDeriv2 (fun l ↦ m l + t * u l) u) t := by
    rw [hf'_eq]
    refine ((hN.div hs3 (pow_ne_zero 3 hs)).const_mul (2 * L ^ 2)).congr_deriv ?_
    dsimp only [hetEntryDeriv2, L, a, b, c, s, r]; field_simp [hs]; ring
  exact ⟨h1, h2⟩

private lemma abs_hetEntryDeriv2_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x u : ι → ℝ) {M mlow : ℝ} (hM : 0 ≤ M) (hmlow : 0 < mlow)
    (hx : ∀ l, |x l| ≤ M)
    (hmbar : mlow ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, x l|) :
    |hetEntryDeriv2 x u| ≤ 16 * (M ^ 2 / mlow ^ 4) * ∑ l : ι, u l ^ 2 := by
  dsimp only [hetEntryDeriv2]
  let L : ℝ := Fintype.card ι
  let s : ℝ := ∑ l : ι, x l
  let r : ℝ := ∑ l : ι, u l
  let a : ℝ := ∑ l : ι, x l ^ 2
  let b : ℝ := ∑ l : ι, x l * u l
  let c : ℝ := ∑ l : ι, u l ^ 2
  have hL_pos : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let mbar : ℝ := L⁻¹ * s
  have hmbar_pos : 0 < |mbar| := hmlow.trans_le hmbar
  have hmbar_ne : mbar ≠ 0 := abs_pos.mp hmbar_pos
  have hs_eq : s = L * mbar := by simp [mbar, mul_inv_cancel_left₀ hL_ne]
  have hmbar_le : |mbar| ≤ M := by
    calc |mbar| = L⁻¹ * |s| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
      _ ≤ L⁻¹ * ∑ l : ι, |x l| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hL_pos).le
      _ ≤ L⁻¹ * ∑ _l : ι, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hx l) (inv_pos.mpr hL_pos).le
      _ = M := by simp [Finset.sum_const, nsmul_eq_mul, hL_ne, L]
  have hmbar_sq : mbar ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs mbar]; exact pow_le_pow_left₀ (abs_nonneg _) hmbar_le 2
  have ha_le : a ≤ L * M ^ 2 := by
    calc a = ∑ l : ι, |x l| ^ 2 := Finset.sum_congr rfl fun l _ ↦ (sq_abs (x l)).symm
      _ ≤ ∑ _l : ι, M ^ 2 := Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hx l) 2
      _ = L * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, L]
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr_sq : r ^ 2 ≤ L * c := by
    simpa [r, c, L] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) u
  have hb_sq : b ^ 2 ≤ a * c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x u
  have hrb_abs : |r * b| ≤ L * M * c := by
    have hsq : (r * b) ^ 2 ≤ (L * M * c) ^ 2 := by
      calc (r * b) ^ 2 = r ^ 2 * b ^ 2 := by ring
        _ ≤ (L * c) * ((L * M ^ 2) * c) :=
            mul_le_mul hr_sq (hb_sq.trans (mul_le_mul_of_nonneg_right ha_le hc_nn))
              (sq_nonneg _) (mul_nonneg hL_pos.le hc_nn)
        _ = (L * M * c) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have hr2a_le : r ^ 2 * a ≤ L ^ 2 * M ^ 2 * c :=
    (mul_le_mul hr_sq ha_le ha_nn (mul_nonneg hL_pos.le hc_nn)).trans_eq (by ring)
  have hid : L ^ 2 * (2 * c / s ^ 2 - 8 * r * b / s ^ 3 + 6 * r ^ 2 * a / s ^ 4) =
      (2 * mbar ^ 2 * c - 8 * (r * b / L) * mbar + 6 * (r ^ 2 * a / L ^ 2)) / mbar ^ 4 := by
    rw [hs_eq]; field_simp [hL_ne, hmbar_ne]
  have hmbar4_pos : 0 < mbar ^ 4 := Even.pow_pos (by decide) hmbar_ne
  have hm4_le : mlow ^ 4 ≤ mbar ^ 4 := by
    have hpow := pow_le_pow_left₀ hmlow.le hmbar 4
    rwa [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) mbar)] at hpow
  have hnum_abs : |2 * mbar ^ 2 * c - 8 * (r * b / L) * mbar + 6 * (r ^ 2 * a / L ^ 2)| ≤
      16 * M ^ 2 * c := by
    have htri1 := abs_add_le (2 * mbar ^ 2 * c - 8 * (r * b / L) * mbar) (6 * (r ^ 2 * a / L ^ 2))
    have htri2 := abs_sub (2 * mbar ^ 2 * c) (8 * (r * b / L) * mbar)
    have hterm1 : |2 * mbar ^ 2 * c| ≤ 2 * M ^ 2 * c := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hc_nn)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmbar_sq (by norm_num)) hc_nn
    have hterm2 : |8 * (r * b / L) * mbar| ≤ 8 * M ^ 2 * c := by
      calc |8 * (r * b / L) * mbar| = 8 * (|r * b| / L) * |mbar| := by
            simp only [abs_mul, abs_div, abs_of_pos hL_pos, Nat.abs_ofNat]
        _ ≤ 8 * ((L * M * c) / L) * M := mul_le_mul (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hrb_abs hL_pos.le) (by norm_num))
            hmbar_le (abs_nonneg _) (by positivity)
        _ = 8 * M ^ 2 * c := by field_simp [hL_ne]
    have hterm3 : |6 * (r ^ 2 * a / L ^ 2)| ≤ 6 * M ^ 2 * c := by
      rw [abs_of_nonneg (by positivity)]
      calc 6 * (r ^ 2 * a / L ^ 2) ≤ 6 * ((L ^ 2 * M ^ 2 * c) / L ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr2a_le (sq_nonneg _))
              (by norm_num)
        _ = 6 * M ^ 2 * c := by field_simp [hL_ne]
    linarith
  rw [hid, abs_div, abs_of_pos hmbar4_pos]
  exact ((div_le_div_of_nonneg_right hnum_abs hmbar4_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hmlow 4) hm4_le)).trans_eq (by ring)

end LineConvexityCalculus

/-! ### 4. Local Strict Convexity of Mglasso (Theorem 1) -/

section MainTheorem

open Filter Topology
open scoped MatrixOrder

private lemma eq_of_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hminx : IsMinOn f s x) (hminy : IsMinOn f s y) : x = y := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ s :=
    hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hlt := hf.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hxle : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hminx hmid
  have hyle : f y ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hminy hmid
  simp only [smul_eq_mul] at hlt
  linarith

private lemma convexOn_linear_plus_offDiagL1Norm {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (S : ι → Matrix V V ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (ι → Matrix V V ℝ))
      (fun Ω ↦ (∑ l : ι, (S l * Ω l).trace) + lam * offDiagL1Norm (meanMat Ω)) := by
  refine ⟨convex_univ, fun Ω₁ _ Ω₂ _ a b ha hb hab ↦ ?_⟩
  have htr : (∑ l : ι, (S l * (a • Ω₁ + b • Ω₂) l).trace) =
      a * (∑ l : ι, (S l * Ω₁ l).trace) + b * (∑ l : ι, (S l * Ω₂ l).trace) := by
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmean : meanMat (a • Ω₁ + b • Ω₂) = a • meanMat Ω₁ + b • meanMat Ω₂ := by
    ext i j; simp [meanMat_apply, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring
  have hl1 : offDiagL1Norm (a • meanMat Ω₁ + b • meanMat Ω₂) ≤
      a * offDiagL1Norm (meanMat Ω₁) + b * offDiagL1Norm (meanMat Ω₂) := by
    rw [offDiagL1Norm_eq_sum, offDiagL1Norm_eq_sum, offDiagL1Norm_eq_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · simp
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  dsimp only; simp only [smul_eq_mul]; rw [htr, hmean]; nlinarith

private lemma strictCore_line_deriv2_pos {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ Ω₁ Ω₂ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ ε mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hmu_nonneg : 0 ≤ mu) (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε)
    (hΩ₁ : Ω₁ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hΩ₂ : Ω₂ ∈ supNormSupportPosDefBall Ω₀ E ε) (hne : Ω₁ ≠ Ω₂)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let U := Ω₂ - Ω₁
    0 < (∑ l : ι, ((CFC.sqrt (Ω₁ l + t • U l)⁻¹ * U l *
        CFC.sqrt (Ω₁ l + t • U l)⁻¹) ^ 2).trace) +
      mu * ∑ p ∈ E, hetEntryDeriv2 (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2)
        (fun l ↦ U l p.1 p.2) := by
  intro U
  have hε := eps_nonneg_of_mem_supNormSupportPosDefBall hΩ₁
  have hpd₀ := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_support_of_hasCommonSupport_posDef hsupp hpd₀
  have hΩt := mem_line_supNormSupportPosDefBall hΩ₁ hΩ₂ (Set.Ioo_subset_Icc_self ht)
  have hU_herm : ∀ l : ι, (U l).IsHermitian := fun l ↦
    (((mem_supNormSupportPosDefBall_iff).mp hΩ₂).1 l).isHermitian.sub
      (((mem_supNormSupportPosDefBall_iff).mp hΩ₁).1 l).isHermitian
  let Msup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun q : V × V ↦
    (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l q.1 q.2|) + ε) ^ 2
  let mmin : ℝ := E.inf' hE (fun q ↦ |meanMat Ω₀ q.1 q.2|)
  let C : ℝ := L₁⁻¹ + (maxRowCard E : ℝ) * ε
  have hK_eq : localStrictConvexConst Ω₀ E L₁ ε = (mmin - ε) ^ 4 / (16 * Msup) * C⁻¹ ^ 2 := by
    rw [localStrictConvexConst_def]; split_ifs; rfl
  have hmmin_pos : 0 < mmin - ε := sub_pos.mpr ((Finset.lt_inf'_iff hE).mpr hmin)
  have hMsup_pos : 0 < Msup := maxEntrySup_pos hpd₀ hε
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr heig.1) (mul_nonneg (Nat.cast_nonneg _) hε)
  have hgap_pos : 0 < C⁻¹ ^ 2 - 16 * mu * (Msup / (mmin - ε) ^ 4) := by
    rw [hK_eq] at hmu_lt
    have hpos_fac : 0 < 16 * Msup / (mmin - ε) ^ 4 := by positivity
    have hmul : 16 * mu * (Msup / (mmin - ε) ^ 4) < C⁻¹ ^ 2 :=
      ((mul_lt_mul_of_pos_right hmu_lt hpos_fac).trans_eq' (by ring)).trans_eq
        (by field_simp [hmmin_pos.ne', hMsup_pos.ne'])
    linarith
  have hFrob_pos : 0 < ∑ l : ι, frobeniusNormSq (U l) := by
    obtain ⟨l₁, hl₁⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne.symm)
    have hl1_pos : 0 < frobeniusNormSq (U l₁) := lt_of_le_of_ne (frobeniusNormSq_nonneg _)
      (fun h0 ↦ hl₁ ((frobeniusNormSq_eq_zero_iff (U l₁)).mp h0.symm))
    exact hl1_pos.trans_le (Finset.single_le_sum (fun l _ ↦ frobeniusNormSq_nonneg (U l))
      (Finset.mem_univ l₁))
  have hlog_ge : C⁻¹ ^ 2 * ∑ l : ι, frobeniusNormSq (U l) ≤
      ∑ l : ι, ((CFC.sqrt (Ω₁ l + t • U l)⁻¹ * U l *
        CFC.sqrt (Ω₁ l + t • U l)⁻¹) ^ 2).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hΩtl_pd : (Ω₁ l + t • U l).PosDef := ((mem_supNormSupportPosDefBall_iff).mp hΩt).1 l
    have hmax_l :=
      maxEigenvalue_le_of_supNormSupportPosDefBall hsupp heig hΩt l hΩtl_pd.isHermitian
    conv_rhs => rw [pow_two]
    exact frobeniusNormSq_sqrt_inv_mul_sqrt_inv_ge hΩtl_pd hC_pos hmax_l (hU_herm l)
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  have hsum_abs : |∑ p ∈ E, hetEntryDeriv2 (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2)
      (fun l ↦ U l p.1 p.2)| ≤
      ∑ p ∈ E, 16 * (Msup / (mmin - ε) ^ 4) * ∑ l : ι, U l p.1 p.2 ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    let Mp := Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε
    have hMp_nn : 0 ≤ Mp := add_nonneg ((abs_nonneg (Ω₀ l₀ p.1 p.2)).trans
      ((Finset.sup'_le_iff Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|)).1
        le_rfl l₀ (Finset.mem_univ l₀))) hε
    have hx_le : ∀ l : ι, |Ω₁ l p.1 p.2 + t * U l p.1 p.2| ≤ Mp := fun l ↦ by
      have hball := (mem_supNormBall_iff).mp ((mem_supNormSupportPosDefBall_iff).mp hΩt).2.2 l
      have hent := (Matrix.abs_entry_le_entryMaxNorm ((Ω₁ + t • U) l - Ω₀ l) p.1 p.2).trans hball
      have htri : |(Ω₁ + t • U) l p.1 p.2| ≤ |Ω₀ l p.1 p.2| + ε := by
        have hdiff := abs_sub_abs_le_abs_sub ((Ω₁ + t • U) l p.1 p.2) (Ω₀ l p.1 p.2)
        simp only [Matrix.sub_apply] at hent; linarith
      simpa [U] using htri.trans (add_le_add
        ((Finset.sup'_le_iff Finset.univ_nonempty (fun l' : ι ↦ |Ω₀ l' p.1 p.2|)).1
          le_rfl l (Finset.mem_univ l)) le_rfl)
    have hm_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, (Ω₁ l p.1 p.2 + t * U l p.1 p.2) =
        meanMat (Ω₁ + t • U) p.1 p.2 := by
      rw [meanMat_apply]; exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by simp [U])
    have hm_ge : mmin - ε ≤
        |(Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, (Ω₁ l p.1 p.2 + t * U l p.1 p.2)| := by
      rw [hm_eq]
      exact (sub_le_sub_right ((Finset.le_inf'_iff hE _).1 le_rfl p hp) ε).trans
        (meanMat_lower_of_mem_supNormSupportPosDefBall hmin hΩt hp).2
    have hMp_sq : Mp ^ 2 ≤ Msup :=
      (Finset.sup'_le_iff Finset.univ_nonempty (fun q : V × V ↦
        (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l q.1 q.2|) + ε) ^ 2)).1
        le_rfl p (Finset.mem_univ p)
    have hcs := abs_hetEntryDeriv2_le (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2)
      (fun l ↦ U l p.1 p.2) hMp_nn hmmin_pos hx_le hm_ge
    exact hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hMp_sq (pow_pos hmmin_pos 4).le) (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum_c : (∑ p ∈ E, 16 * (Msup / (mmin - ε) ^ 4) * ∑ l : ι, U l p.1 p.2 ^ 2) ≤
      16 * (Msup / (mmin - ε) ^ 4) * ∑ l : ι, frobeniusNormSq (U l) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
    rw [frobeniusNormSq_def, ← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ ↦ sq_nonneg _)
  have hpen_le : |mu * ∑ p ∈ E, hetEntryDeriv2 (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2)
      (fun l ↦ U l p.1 p.2)| ≤
      16 * mu * (Msup / (mmin - ε) ^ 4) * ∑ l : ι, frobeniusNormSq (U l) := by
    rw [abs_mul, abs_of_nonneg hmu_nonneg]
    exact (mul_le_mul_of_nonneg_left (hsum_abs.trans hsum_c) hmu_nonneg).trans_eq (by ring)
  calc (0 : ℝ) < (C⁻¹ ^ 2 - 16 * mu * (Msup / (mmin - ε) ^ 4)) *
        ∑ l : ι, frobeniusNormSq (U l) := mul_pos hgap_pos hFrob_pos
    _ = C⁻¹ ^ 2 * ∑ l : ι, frobeniusNormSq (U l) +
        (-(16 * mu * (Msup / (mmin - ε) ^ 4) * ∑ l : ι, frobeniusNormSq (U l))) := by ring
    _ ≤ _ := add_le_add hlog_ge (abs_le.mp hpen_le).1

private lemma strictConvexOn_strictCore_line {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ ε mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hmu_nonneg : 0 ≤ mu) (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε)
    {Ω₁ Ω₂ : ι → Matrix V V ℝ}
    (hΩ₁ : Ω₁ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hΩ₂ : Ω₂ ∈ supNormSupportPosDefBall Ω₀ E ε) (hne : Ω₁ ≠ Ω₂) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t ↦
      (∑ l : ι, -Real.log ((Ω₁ + t • (Ω₂ - Ω₁)) l).det) +
        mu * ∑ l : ι, ∑ p ∈ E,
          ((Ω₁ + t • (Ω₂ - Ω₁)) l p.1 p.2 - meanMat (Ω₁ + t • (Ω₂ - Ω₁)) p.1 p.2) ^ 2 /
            meanMat (Ω₁ + t • (Ω₂ - Ω₁)) p.1 p.2 ^ 2 := by
  let U : ι → Matrix V V ℝ := Ω₂ - Ω₁
  have hline_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω₁ + t • U ∈ supNormSupportPosDefBall Ω₀ E ε :=
    fun _ ht ↦ mem_line_supNormSupportPosDefBall hΩ₁ hΩ₂ ht
  have hU_herm : ∀ l : ι, (U l).IsHermitian := fun l ↦
    (((mem_supNormSupportPosDefBall_iff).mp hΩ₂).1 l).isHermitian.sub
      (((mem_supNormSupportPosDefBall_iff).mp hΩ₁).1 l).isHermitian
  let phi : ℝ → ℝ := fun t ↦ (∑ l : ι, -Real.log (Ω₁ l + t • U l).det) +
    mu * ∑ p ∈ E, hetEntryFun (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2) t
  have hs_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ E,
      ∑ l : ι, (Ω₁ l p.1 p.2 + t * U l p.1 p.2) ≠ 0 := fun t ht p hp h0 ↦ by
    have hlow := meanMat_lower_of_mem_supNormSupportPosDefBall hmin (hline_mem t ht) hp
    have hm0 : meanMat (Ω₁ + t • U) p.1 p.2 = 0 := by
      rw [meanMat_apply, show (∑ l : ι, (Ω₁ + t • U) l p.1 p.2) = 0 by simpa using h0, mul_zero]
    rw [hm0, abs_zero] at hlow; linarith
  have hphi_cont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add (continuousOn_finsetSum Finset.univ fun l _ ↦ ?_)
      (ContinuousOn.const_smul (continuousOn_finsetSum E fun p hp ↦ ?_) mu)
    · have hdet_cont : Continuous (fun s : ℝ ↦ (Ω₁ l + s • U l).det) :=
        (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
      exact (hdet_cont.continuousOn.log fun t ht ↦
        (((mem_supNormSupportPosDefBall_iff).mp (hline_mem t ht)).1 l).det_pos.ne').neg
    · refine (ContinuousOn.const_smul (ContinuousOn.div ?_ ?_
        (fun t ht ↦ pow_ne_zero 2 (hs_ne t ht p hp))) ((Fintype.card ι : ℝ) ^ 2)).sub
        continuousOn_const
      · exact continuousOn_finsetSum Finset.univ fun l _ ↦
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2
      · exact (continuousOn_finsetSum Finset.univ fun l _ ↦
          continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2
  let phi' : ℝ → ℝ := fun t ↦ (∑ l : ι, deriv (fun s : ℝ ↦ -Real.log (Ω₁ l + s • U l).det) t) +
    mu * ∑ p ∈ E, hetEntryDeriv1 (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2) t
  let phi'' : ℝ → ℝ := fun t ↦
    (∑ l : ι, ((CFC.sqrt (Ω₁ l + t • U l)⁻¹ * U l * CFC.sqrt (Ω₁ l + t • U l)⁻¹) ^ 2).trace) +
      mu * ∑ p ∈ E, hetEntryDeriv2 (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2)
        (fun l ↦ U l p.1 p.2)
  have hphi_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) phi := by
    refine strictConvexOn_of_hasDerivWithinAt2_pos (f' := phi') (f'' := phi'')
      (convex_Icc 0 1) hphi_cont ?_ ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ ∑ l : ι, -Real.log (Ω₁ l + s • U l).det) _ t :=
        HasDerivAt.fun_sum fun l _ ↦ (hasDerivAt_neg_log_det_line_second (hU_herm l)
          (fun s hs ↦ ((mem_supNormSupportPosDefBall_iff).mp
            (hline_mem s (Set.Ioo_subset_Icc_self hs))).1 l) ht).1
      have h2 : HasDerivAt (fun s : ℝ ↦ ∑ p ∈ E,
          hetEntryFun (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2) s) _ t :=
        HasDerivAt.fun_sum fun p hp ↦ (hasDerivAt_hetEntry_and_deriv2
          (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2)
          (hs_ne t (Set.Ioo_subset_Icc_self ht) p hp)).1
      exact (h1.add (h2.const_mul mu)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦
          ∑ l : ι, deriv (fun r : ℝ ↦ -Real.log (Ω₁ l + r • U l).det) s) _ t :=
        HasDerivAt.fun_sum fun l _ ↦ (hasDerivAt_neg_log_det_line_second (hU_herm l)
          (fun s hs ↦ ((mem_supNormSupportPosDefBall_iff).mp
            (hline_mem s (Set.Ioo_subset_Icc_self hs))).1 l) ht).2
      have h2 : HasDerivAt (fun s : ℝ ↦ ∑ p ∈ E,
          hetEntryDeriv1 (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2) s) _ t :=
        HasDerivAt.fun_sum fun p hp ↦ (hasDerivAt_hetEntry_and_deriv2
          (fun l ↦ Ω₁ l p.1 p.2) (fun l ↦ U l p.1 p.2)
          (hs_ne t (Set.Ioo_subset_Icc_self ht) p hp)).2
      exact (h1.add (h2.const_mul mu)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact strictCore_line_deriv2_pos hsupp heig hmin hmu_nonneg hmu_lt hΩ₁ hΩ₂ hne ht
  refine hphi_strict.congr fun t ht ↦ ?_
  dsimp only [phi, hetEntryFun]
  congr 1; refine congrArg (mu * ·) ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hm_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, (Ω₁ l p.1 p.2 + t * U l p.1 p.2) =
      meanMat (Ω₁ + t • U) p.1 p.2 := by
    rw [meanMat_apply]; exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by simp [U])
  have hm_ne : meanMat (Ω₁ + t • U) p.1 p.2 ≠ 0 :=
    have hlow := meanMat_lower_of_mem_supNormSupportPosDefBall hmin (hline_mem t ht) hp
    abs_pos.mp (hlow.1.trans_le hlow.2)
  rw [← sum_sq_div_mean_eq (fun l ↦ Ω₁ l p.1 p.2 + t * U l p.1 p.2) (by rwa [hm_eq])]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hm_eq]; simp [U]

/-- **Theorem 1** (`\label{Theorem 1}`, `main2.tex:334-345`):
Under shared support (`HasCommonSupport`), bounded eigenvalues (`HasEigenvalueBounds`), and
minimal average signal separation `ε < |meanMat Ω₀ i j|` on `E`, whenever `0 ≤ lam`, `0 ≤ mu`,
and `mu < localStrictConvexConst Ω₀ E L₁ ε`, the unfactored Mglasso objective
`mglassoObj S lam mu` is strictly convex on `supNormSupportPosDefBall Ω₀ E ε`. -/
theorem strictConvexOn_mglassoObj_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ ε lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu_nonneg : 0 ≤ mu)
    (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε) :
    StrictConvexOn ℝ (supNormSupportPosDefBall Ω₀ E ε) (mglassoObj S lam mu) := by
  let B := supNormSupportPosDefBall Ω₀ E ε
  have hB_conv : Convex ℝ B := convex_supNormSupportPosDefBall Ω₀ E ε
  let strictCore : (ι → Matrix V V ℝ) → ℝ := fun Ω ↦
    (∑ l : ι, -Real.log (Ω l).det) +
      mu * ∑ l : ι, ∑ p ∈ E,
        (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2
  let linPart : (ι → Matrix V V ℝ) → ℝ := fun Ω ↦
    (∑ l : ι, (S l * Ω l).trace) + lam * offDiagL1Norm (meanMat Ω)
  have hmglasso_eq : ∀ Ω ∈ B, mglassoObj S lam mu Ω = strictCore Ω + linPart Ω := by
    intro Ω hΩ
    have hsuppΩ := ((mem_supNormSupportPosDefBall_iff).mp hΩ).2.1
    have hmeanΩ : ∀ p ∈ E, meanMat Ω p.1 p.2 ≠ 0 := fun p hp ↦
      have hlow := meanMat_lower_of_mem_supNormSupportPosDefBall hmin hΩ hp
      abs_pos.mp (hlow.1.trans_le hlow.2)
    rw [mglassoObj_eq_sum_on_support S lam mu hsuppΩ hmeanΩ]
    dsimp only [strictCore, linPart]; simp only [Finset.sum_add_distrib]; ring
  have hlin_conv : ConvexOn ℝ B linPart :=
    (convexOn_linear_plus_offDiagL1Norm S hlam).subset (Set.subset_univ B) hB_conv
  have hstrict_core : StrictConvexOn ℝ B strictCore := by
    refine ⟨hB_conv, fun Ω₁ hΩ₁ Ω₂ hΩ₂ hne a b ha hb hab ↦ ?_⟩
    have hline := strictConvexOn_strictCore_line hsupp heig hmin hmu_nonneg hmu_lt hΩ₁ hΩ₂ hne
    have hcomb : Ω₁ + b • (Ω₂ - Ω₁) = a • Ω₁ + b • Ω₂ := by
      ext l i j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      calc Ω₁ l i j + b * (Ω₂ l i j - Ω₁ l i j) = (1 - b) * Ω₁ l i j + b * Ω₂ l i j := by ring
        _ = a * Ω₁ l i j + b * Ω₂ l i j := by rw [show 1 - b = a by linarith]
    have hlt := hline.2 (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab
    simpa only [strictCore, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero,
      one_smul, show Ω₁ + (Ω₂ - Ω₁) = Ω₂ by ext l i j; simp, hcomb] using hlt
  exact (hstrict_core.add_convexOn hlin_conv).congr fun Ω hΩ ↦ (hmglasso_eq Ω hΩ).symm

/-- **Uniqueness corollary of Theorem 1**: any two minimizers of `mglassoObj S lam mu` inside
`supNormSupportPosDefBall Ω₀ E ε` are equal under the hypotheses of Theorem 1. -/
theorem eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ ε lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu_nonneg : 0 ≤ mu)
    (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε)
    {Ω₁ Ω₂ : ι → Matrix V V ℝ}
    (hΩ₁ : Ω₁ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hΩ₂ : Ω₂ ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hmin₁ : IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ω₁)
    (hmin₂ : IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ω₂) :
    Ω₁ = Ω₂ :=
  eq_of_isMinOn_of_strictConvexOn
    (strictConvexOn_mglassoObj_supNormSupportPosDefBall S hsupp heig hmin hlam hmu_nonneg hmu_lt)
    hΩ₁ hΩ₂ hmin₁ hmin₂

end MainTheorem

end Papers.arxiv_2607_23577
