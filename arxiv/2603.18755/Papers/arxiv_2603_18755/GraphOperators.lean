module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Landi, A. Scaravelli, M. C. Tesi, C.
   Testa, "Spreading of pathological proteins through brain networks: a case study for
   Alzheimers disease", arXiv:2603.18755 (v1), https://arxiv.org/abs/2603.18755v1, DOI:
   https://doi.org/10.3934/mbe.2026024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Diffusion Laplacians and Spectral Graph Convolution (`arXiv:2603.18755v1`, Sections 2–3)

This module formalizes the weighted graph diffusion Laplacians and spectral graph convolution
operators appearing in the macroscopic Alzheimer's disease $A\beta$–$\tau$ propagation model of
Landi, Scaravelli, Tesi, and Testa (`arXiv:2603.18755v1`):

1. **PSD vs. NSD weighted graph Laplacians**: the Shuman-style positive semidefinite out-Laplacian
   `psdWeightedLaplacian` ($D - W$, used in $-\gamma_1 L_{A\beta} \mathbf{u}_1$ and
   $-\gamma_2 L_{A\beta} \mathbf{u}_2$), the Grigor'yan-style negative semidefinite out-Laplacian
   `nsdWeightedLaplacian` ($W - D$, required in $+\gamma_3 L_\tau \mathbf{w}$), Dirichlet
   quadratic-form identities and definiteness on `EuclideanSpace ℝ V`, Metzler and matrix
   exponential positivity invariance, continuous linear map wrappers `psdLaplacianCLM` and
   `nsdLaplacianCLM`, and the Erratum 1 counterexample on $K_2$.
2. **Graph Fourier transform and spectral graph convolution**: orthogonal eigenbasis graph Fourier
   transform `graphFourier` and inverse `graphInvFourier`, isometric equivalence
   `graphFourierEquiv`, Hadamard product `vecHadamard`, spectral graph convolution `graphConv` and
   `graphConvCLM`, Plancherel/Parseval inner-product identities and spectral/$\ell^2$ norm bounds,
   the eigenbasis relation `IsLaplacianEigenbasis` with canonical realization
   `standardLaplacianBasis`, commutativity `toEuclideanLin_graphConv_comm`, and the Erratum 3
   eigenvector-sign ambiguity counterexample on $K_2$.

## Main declarations

- `Papers.arxiv_2603_18755.psdWeightedLaplacian`,
  `Papers.arxiv_2603_18755.nsdWeightedLaplacian`,
  `Papers.arxiv_2603_18755.psdLaplacianCLM`,
  `Papers.arxiv_2603_18755.nsdLaplacianCLM`
- `Papers.arxiv_2603_18755.inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet`,
  `Papers.arxiv_2603_18755.inner_toEuclideanLin_psdWeightedLaplacian_nonneg`,
  `Papers.arxiv_2603_18755.inner_toEuclideanLin_nsdWeightedLaplacian_eq_neg_dirichlet`,
  `Papers.arxiv_2603_18755.inner_toEuclideanLin_nsdWeightedLaplacian_nonpos`
- `Papers.arxiv_2603_18755.isMetzler_nsdWeightedLaplacian`,
  `Papers.arxiv_2603_18755.isMetzler_smul_nsdWeightedLaplacian`,
  `Papers.arxiv_2603_18755.isMetzler_neg_smul_psdWeightedLaplacian`,
  `Papers.arxiv_2603_18755.exp_smul_nsdWeightedLaplacian_mulVec_nonneg`
- `Papers.arxiv_2603_18755.erratum_shuman_psd_breaks_metzler_and_positivity`
- `Papers.arxiv_2603_18755.graphFourier`, `Papers.arxiv_2603_18755.graphInvFourier`,
  `Papers.arxiv_2603_18755.graphFourierEquiv`, `Papers.arxiv_2603_18755.vecHadamard`,
  `Papers.arxiv_2603_18755.graphConv`, `Papers.arxiv_2603_18755.graphConvCLM`
- `Papers.arxiv_2603_18755.inner_graphConv`,
  `Papers.arxiv_2603_18755.graphConv_symm_inner`,
  `Papers.arxiv_2603_18755.inner_graphConv_self`,
  `Papers.arxiv_2603_18755.norm_graphConv_le_sup_mul`,
  `Papers.arxiv_2603_18755.norm_graphConv_le`,
  `Papers.arxiv_2603_18755.abs_inner_graphConv_self_le_sup`,
  `Papers.arxiv_2603_18755.abs_inner_graphConv_self_le`
- `Papers.arxiv_2603_18755.IsLaplacianEigenbasis`,
  `Papers.arxiv_2603_18755.standardLaplacianBasis`,
  `Papers.arxiv_2603_18755.isLaplacianEigenbasis_standardLaplacianBasis`,
  `Papers.arxiv_2603_18755.graphFourier_toEuclideanLin`,
  `Papers.arxiv_2603_18755.toEuclideanLin_graphConv_comm`
- `Papers.arxiv_2603_18755.erratum_graphConv_column_sign_ambiguity`

## Source correspondence

`main_arxiv_2.tex` (Sections 2–3):
- `\eqref{eq:u1}`–`\eqref{eq:u2}` (lines 180–186), dissipative $A\beta$ diffusion
  $-\gamma_1 L_{A\beta} \mathbf{u}_1$ and $-\gamma_2 L_{A\beta} \mathbf{u}_2$:
  `psdWeightedLaplacian`, `psdLaplacianCLM`,
  `inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet`,
  `inner_toEuclideanLin_psdWeightedLaplacian_nonneg`,
  `isMetzler_neg_smul_psdWeightedLaplacian`.
- `\eqref{eq:w}` & `\eqref{eq:diff}` (lines 190, 206–209), $\tau$ diffusion
  $+\gamma_3 L_\tau \mathbf{w}$: `nsdWeightedLaplacian`, `nsdLaplacianCLM`,
  `inner_toEuclideanLin_nsdWeightedLaplacian_eq_neg_dirichlet`,
  `inner_toEuclideanLin_nsdWeightedLaplacian_nonpos`, `isMetzler_nsdWeightedLaplacian`,
  `isMetzler_smul_nsdWeightedLaplacian`, `exp_smul_nsdWeightedLaplacian_mulVec_nonneg`.
- `\eqref{eq:conv}` (lines 211–220), lines 260, 309, 446–448, graph Fourier transform and spectral
  graph convolution $K[\mathbf{w}] = U(\hat{\mathbf{k}}_\tau \odot \hat{\mathbf{w}})$:
  `graphFourier`, `graphInvFourier`, `graphFourierEquiv`, `vecHadamard`, `graphConv`,
  `graphConvCLM`, `IsLaplacianEigenbasis`, `standardLaplacianBasis`,
  `toEuclideanLin_graphConv_comm`.

## Formalization Notes

- **Erratum 1 (PSD vs. NSD graph Laplacian sign mismatch)**: `\eqref{eq:u1}`–`\eqref{eq:u2}` write
  $-\gamma_i L_{A\beta}\mathbf{u}_i$ (requiring Shuman's PSD Laplacian $D - W$), whereas
  `\eqref{eq:w}` and `\eqref{eq:diff}` write $+\gamma_3 L_\tau \mathbf{w}$ (requiring Grigor'yan's
  NSD Laplacian $W - D$). Adopting the PSD Laplacian $D - W$ in $+\gamma_3 L_\tau \mathbf{w}$
  fails the Metzler property, breaks exponential positivity invariance, and reverses dissipation
  (`erratum_shuman_psd_breaks_metzler_and_positivity`).
- **Erratum 3 (Eigenvector sign ambiguity in spectral graph convolution)**: `\eqref{eq:conv}`
  (lines 212–216, 260, 309, 446–448) treats the eigenbasis matrix $U$ as uniquely determined by the
  graph Laplacian, whereas flipping the sign of a single column of $U$ preserves orthogonality and
  `IsLaplacianEigenbasis` while reversing the sign of `graphConv` on constant signals
  (`erratum_graphConv_column_sign_ambiguity`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18755

open scoped Matrix RealInnerProductSpace

/-! ### 1. PSD vs. NSD Weighted Graph Laplacians -/

section WeightedLaplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shuman-convention positive semidefinite weighted out-Laplacian `D - W` for dissipative terms
`-γ L u`. -/
def psdWeightedLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := W.outLaplacian

/-- Grigor'yan-convention negative semidefinite weighted out-Laplacian `W - D` for dissipative
terms `+γ L w`. -/
def nsdWeightedLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := -W.outLaplacian

/-- Definitional expansion of `psdWeightedLaplacian`. -/
theorem psdWeightedLaplacian_def (W : Matrix V V ℝ) :
    psdWeightedLaplacian W = W.outLaplacian := rfl

/-- Definitional expansion of `nsdWeightedLaplacian`. -/
theorem nsdWeightedLaplacian_def (W : Matrix V V ℝ) :
    nsdWeightedLaplacian W = -W.outLaplacian := rfl

/-- Entrywise formula for `psdWeightedLaplacian`. -/
@[simp, grind =] theorem psdWeightedLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    psdWeightedLaplacian W i j = (if i = j then W.outWeight i else 0) - W i j :=
  W.outLaplacian_apply i j

/-- Entrywise formula for `nsdWeightedLaplacian`. -/
@[simp, grind =] theorem nsdWeightedLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    nsdWeightedLaplacian W i j = W i j - (if i = j then W.outWeight i else 0) := by
  rw [nsdWeightedLaplacian_def, Matrix.neg_apply, W.outLaplacian_apply, neg_sub]

/-- Relation between the NSD and PSD weighted graph Laplacians. -/
theorem nsdWeightedLaplacian_eq_neg_psdWeightedLaplacian (W : Matrix V V ℝ) :
    nsdWeightedLaplacian W = -psdWeightedLaplacian W := rfl

/-- Symmetry characterization for `psdWeightedLaplacian`. -/
theorem isSymm_psdWeightedLaplacian_iff (W : Matrix V V ℝ) :
    (psdWeightedLaplacian W).IsSymm ↔ W.IsSymm :=
  Matrix.isSymm_outLaplacian_iff W

/-- Symmetry characterization for `nsdWeightedLaplacian`. -/
theorem isSymm_nsdWeightedLaplacian_iff (W : Matrix V V ℝ) :
    (nsdWeightedLaplacian W).IsSymm ↔ W.IsSymm := by
  rw [nsdWeightedLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg, neg_inj]
  exact Matrix.isSymm_outLaplacian_iff W

/-- Hermiticity characterization for `psdWeightedLaplacian` over `ℝ`. -/
theorem isHermitian_psdWeightedLaplacian_iff (W : Matrix V V ℝ) :
    (psdWeightedLaplacian W).IsHermitian ↔ W.IsSymm := by
  rw [Matrix.isHermitian_iff_isSymm, isSymm_psdWeightedLaplacian_iff]

/-- Hermiticity characterization for `nsdWeightedLaplacian` over `ℝ`. -/
theorem isHermitian_nsdWeightedLaplacian_iff (W : Matrix V V ℝ) :
    (nsdWeightedLaplacian W).IsHermitian ↔ W.IsSymm := by
  rw [Matrix.isHermitian_iff_isSymm, isSymm_nsdWeightedLaplacian_iff]

/-- Dirichlet quadratic-form identity for `psdWeightedLaplacian` on `EuclideanSpace ℝ V` when `W`
is weight-balanced. -/
theorem inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanLin (psdWeightedLaplacian W) x, x⟫ =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, psdWeightedLaplacian_def]
  exact Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal x.ofLp

/-- Positive semidefiniteness of `psdWeightedLaplacian` on `EuclideanSpace ℝ V` for a nonnegative
weight-balanced matrix `W`. -/
theorem inner_toEuclideanLin_psdWeightedLaplacian_nonneg {W : Matrix V V ℝ}
    (hnn : W.IsNonnegWeightMatrix) (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    0 ≤ ⟪Matrix.toEuclideanLin (psdWeightedLaplacian W) x, x⟫ := by
  rw [inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet hbal x]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _)

/-- Negative Dirichlet quadratic-form identity for `nsdWeightedLaplacian` on `EuclideanSpace ℝ V`
when `W` is weight-balanced. -/
theorem inner_toEuclideanLin_nsdWeightedLaplacian_eq_neg_dirichlet {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanLin (nsdWeightedLaplacian W) x, x⟫ =
      -((2 : ℝ)⁻¹ * ∑ i, ∑ j, W i j * (x i - x j) ^ 2) := by
  rw [nsdWeightedLaplacian_eq_neg_psdWeightedLaplacian, map_neg, LinearMap.neg_apply,
    inner_neg_left, inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet hbal x]

/-- Negative semidefiniteness (dissipativity) of `nsdWeightedLaplacian` on `EuclideanSpace ℝ V`
for a nonnegative weight-balanced matrix `W`. -/
theorem inner_toEuclideanLin_nsdWeightedLaplacian_nonpos {W : Matrix V V ℝ}
    (hnn : W.IsNonnegWeightMatrix) (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanLin (nsdWeightedLaplacian W) x, x⟫ ≤ 0 := by
  rw [inner_toEuclideanLin_nsdWeightedLaplacian_eq_neg_dirichlet hbal x, neg_nonpos]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _)

/-- Any matrix with nonnegative off-diagonal entries has a Metzler NSD out-Laplacian. -/
theorem isMetzler_nsdWeightedLaplacian {W : Matrix V V ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    (nsdWeightedLaplacian W).IsMetzler :=
  Matrix.isMetzler_iff.mpr fun i j hij ↦ by simp [hij, hW i j hij]

/-- Nonnegative scalar multiples of `nsdWeightedLaplacian W` are Metzler whenever `W` has
nonnegative off-diagonal entries. -/
theorem isMetzler_smul_nsdWeightedLaplacian {W : Matrix V V ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j)
    {γ : ℝ} (hγ : 0 ≤ γ) : (γ • nsdWeightedLaplacian W).IsMetzler :=
  (isMetzler_nsdWeightedLaplacian hW).smul hγ

/-- Negated nonnegative scalar multiples of `psdWeightedLaplacian W` are Metzler whenever `W` has
nonnegative off-diagonal entries. -/
theorem isMetzler_neg_smul_psdWeightedLaplacian {W : Matrix V V ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {γ : ℝ} (hγ : 0 ≤ γ) :
    (-(γ • psdWeightedLaplacian W)).IsMetzler := by
  rw [← smul_neg, ← nsdWeightedLaplacian_eq_neg_psdWeightedLaplacian]
  exact isMetzler_smul_nsdWeightedLaplacian hW hγ

/-- The matrix exponential semigroup generated by `nsdWeightedLaplacian W` preserves the
nonnegative orthant for all `t ≥ 0` whenever `W` has nonnegative off-diagonal entries. -/
theorem exp_smul_nsdWeightedLaplacian_mulVec_nonneg {W : Matrix V V ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {t : ℝ} (ht : 0 ≤ t) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : V) :
    0 ≤ (NormedSpace.exp (t • nsdWeightedLaplacian W) *ᵥ x) i :=
  (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg (nsdWeightedLaplacian W)).mp
    (isMetzler_nsdWeightedLaplacian hW) t ht x hx i

/-- Continuous linear map on `EuclideanSpace ℝ V` induced by `psdWeightedLaplacian W`. -/
noncomputable def psdLaplacianCLM (W : Matrix V V ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (Matrix.toEuclideanLin (psdWeightedLaplacian W)).toContinuousLinearMap

/-- Continuous linear map on `EuclideanSpace ℝ V` induced by `nsdWeightedLaplacian W`. -/
noncomputable def nsdLaplacianCLM (W : Matrix V V ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (Matrix.toEuclideanLin (nsdWeightedLaplacian W)).toContinuousLinearMap

/-- Definitional expansion of `psdLaplacianCLM`. -/
theorem psdLaplacianCLM_def (W : Matrix V V ℝ) :
    psdLaplacianCLM W = (Matrix.toEuclideanLin (psdWeightedLaplacian W)).toContinuousLinearMap :=
  rfl

/-- Definitional expansion of `nsdLaplacianCLM`. -/
theorem nsdLaplacianCLM_def (W : Matrix V V ℝ) :
    nsdLaplacianCLM W = (Matrix.toEuclideanLin (nsdWeightedLaplacian W)).toContinuousLinearMap :=
  rfl

/-- Evaluation of `psdLaplacianCLM W` on a Euclidean vector. -/
@[simp, grind =] theorem psdLaplacianCLM_apply (W : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    psdLaplacianCLM W x = Matrix.toEuclideanLin (psdWeightedLaplacian W) x := rfl

/-- Evaluation of `nsdLaplacianCLM W` on a Euclidean vector. -/
@[simp, grind =] theorem nsdLaplacianCLM_apply (W : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    nsdLaplacianCLM W x = Matrix.toEuclideanLin (nsdWeightedLaplacian W) x := rfl

/-- `nsdLaplacianCLM W` is the negative of `psdLaplacianCLM W`. -/
theorem nsdLaplacianCLM_eq_neg (W : Matrix V V ℝ) :
    nsdLaplacianCLM W = -psdLaplacianCLM W := by
  ext x i
  simp [nsdWeightedLaplacian_eq_neg_psdWeightedLaplacian]

/-- Nonnegativity of the quadratic form of `psdLaplacianCLM W` for a nonnegative weight-balanced
matrix `W`. -/
theorem inner_psdLaplacianCLM_nonneg {W : Matrix V V ℝ} (hnn : W.IsNonnegWeightMatrix)
    (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    0 ≤ ⟪psdLaplacianCLM W x, x⟫ :=
  inner_toEuclideanLin_psdWeightedLaplacian_nonneg hnn hbal x

/-- Dissipativity of `nsdLaplacianCLM W` for a nonnegative weight-balanced matrix `W`. -/
theorem inner_nsdLaplacianCLM_nonpos {W : Matrix V V ℝ} (hnn : W.IsNonnegWeightMatrix)
    (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    ⟪nsdLaplacianCLM W x, x⟫ ≤ 0 :=
  inner_toEuclideanLin_nsdWeightedLaplacian_nonpos hnn hbal x

/-- **Erratum 1 counterexample (`K_2`)**: Shuman's PSD out-Laplacian `D - W` on the unit
complete graph `K_2` is nonnegative and symmetric, yet fails the Metzler condition, maps the
nonnegative vector `![0, 1]` to a strictly negative `0`-coordinate `-1`, produces a strictly
negative `0`-coordinate in `NormedSpace.exp (t • psdWeightedLaplacian W) *ᵥ ![0, 1]` for `t = 1`,
and has strictly positive quadratic form `4` on `![1, -1]`. -/
theorem erratum_shuman_psd_breaks_metzler_and_positivity :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    W.IsNonnegWeightMatrix ∧ W.IsSymm ∧ ¬ (psdWeightedLaplacian W).IsMetzler ∧
      (psdWeightedLaplacian W *ᵥ ![0, 1]) 0 = -1 ∧
      (psdWeightedLaplacian W *ᵥ ![0, 1]) 0 < 0 ∧
      (∃ t : ℝ, 0 ≤ t ∧ (NormedSpace.exp (t • psdWeightedLaplacian W) *ᵥ ![0, 1]) 0 < 0) ∧
      ⟪psdLaplacianCLM W (WithLp.toLp 2 ![1, -1]), WithLp.toLp 2 ![1, -1]⟫ = 4 ∧
      0 < ⟪psdLaplacianCLM W (WithLp.toLp 2 ![1, -1]), WithLp.toLp 2 ![1, -1]⟫ := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hnn : W.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hsym : W.IsSymm := Matrix.ext fun i j ↦ by
    simp only [W, Matrix.transpose_apply, Matrix.of_apply, ne_comm]
  have hnotM : ¬ (psdWeightedLaplacian W).IsMetzler := by
    intro hM
    have h01 := hM 0 1 (by decide)
    simp [W] at h01
    norm_num at h01
  have hmul0 : (psdWeightedLaplacian W *ᵥ ![0, 1]) 0 = -1 := by
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.outWeight_def]
  have hmul0_lt : (psdWeightedLaplacian W *ᵥ ![0, 1]) 0 < 0 := by linarith
  have hexp : ∃ t : ℝ, 0 ≤ t ∧ (NormedSpace.exp (t • psdWeightedLaplacian W) *ᵥ ![0, 1]) 0 < 0 := by
    refine ⟨1, zero_le_one, ?_⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2⁻¹ else -(2⁻¹)
    have hL : psdWeightedLaplacian W = (2 : ℝ) • P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, P, Matrix.outWeight_def, Fin.sum_univ_two]
    have hP2 : P * P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPpow : ∀ k : ℕ, P ^ (k + 1) = P := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hP2]
    let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ ((k.factorial : ℚ)⁻¹) • ((2 : ℝ) • P) ^ k
    have hF0 : F 0 = 1 := by simp [F]
    have hFsucc : ∀ (k : ℕ) (i j : Fin 2),
        F (k + 1) i j = ((2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * P i j := by
      intro k i j
      simp only [F, smul_pow, hPpow k, Matrix.smul_apply, Rat.smul_def, smul_eq_mul,
        Rat.cast_inv, Rat.cast_natCast]
      ring
    have hsum_real : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (Real.exp 2 - 1) := by
      have h0 : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp 2) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial 2).hasSum
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa using h0
    have hsum_entry : ∀ i j : Fin 2,
        HasSum (fun k : ℕ ↦ F (k + 1) i j) ((Real.exp 2 - 1) * P i j) := by
      intro i j
      simpa only [← hFsucc] using hsum_real.mul_right (P i j)
    have hsum_full : ∀ i j : Fin 2,
        HasSum (fun k : ℕ ↦ F k i j) ((1 + (Real.exp 2 - 1) • P) i j) := by
      intro i j
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      have hsub : (1 + (Real.exp 2 - 1) • P) i j - F 0 i j = (Real.exp 2 - 1) * P i j := by
        rw [hF0]
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hsub]
      exact hsum_entry i j
    have hF : HasSum F (1 + (Real.exp 2 - 1) • P) := by
      change HasSum (fun k i j ↦ F k i j) ((1 + (Real.exp 2 - 1) • P : Matrix (Fin 2) (Fin 2) ℝ) :
        Fin 2 → Fin 2 → ℝ)
      exact Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ hsum_full i j
    have hexp_eq : NormedSpace.exp ((1 : ℝ) • psdWeightedLaplacian W) =
        1 + (Real.exp 2 - 1) • P := by
      rw [one_smul, hL, NormedSpace.exp_eq_tsum_rat]
      exact hF.tsum_eq
    rw [hexp_eq]
    have hval : ((1 + (Real.exp 2 - 1) • P) *ᵥ ![0, 1]) 0 = (1 - Real.exp 2) / 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
      norm_num
      ring
    rw [hval]
    have hexp2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hinner : ⟪psdLaplacianCLM W (WithLp.toLp 2 ![1, -1]), WithLp.toLp 2 ![1, -1]⟫ = 4 := by
    rw [psdLaplacianCLM_apply,
      inner_toEuclideanLin_psdWeightedLaplacian_eq_dirichlet hsym.isWeightBalanced]
    simp [W, Fin.sum_univ_two]
    norm_num
  exact ⟨hnn, hsym, hnotM, hmul0, hmul0_lt, hexp, hinner, by linarith⟩

end WeightedLaplacians

/-! ### 2. Hadamard Product, Graph Fourier Transform, and Spectral Convolution -/

section VecHadamard

variable {V : Type*}

/-- Entrywise Hadamard product `a ⊙ b` of two vectors in `EuclideanSpace ℝ V`. -/
def vecHadamard (a b : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun m ↦ a m * b m)

/-- Definitional expansion of `vecHadamard`. -/
theorem vecHadamard_def (a b : EuclideanSpace ℝ V) :
    vecHadamard a b = WithLp.toLp 2 (fun m ↦ a m * b m) := rfl

/-- Coordinatewise evaluation of `vecHadamard`. -/
@[simp, grind =] theorem vecHadamard_apply (a b : EuclideanSpace ℝ V) (m : V) :
    vecHadamard a b m = a m * b m := rfl

/-- Commutativity of `vecHadamard`. -/
theorem vecHadamard_comm (a b : EuclideanSpace ℝ V) : vecHadamard a b = vecHadamard b a := by
  ext m; simp [mul_comm]

/-- Associativity of `vecHadamard`. -/
theorem vecHadamard_assoc (a b c : EuclideanSpace ℝ V) :
    vecHadamard (vecHadamard a b) c = vecHadamard a (vecHadamard b c) := by
  ext m; simp [mul_assoc]

/-- Right additivity of `vecHadamard`. -/
theorem vecHadamard_add_right (a b c : EuclideanSpace ℝ V) :
    vecHadamard a (b + c) = vecHadamard a b + vecHadamard a c := by
  ext m; simp [mul_add]

/-- Left additivity of `vecHadamard`. -/
theorem vecHadamard_add_left (a b c : EuclideanSpace ℝ V) :
    vecHadamard (a + b) c = vecHadamard a c + vecHadamard b c := by
  ext m; simp [add_mul]

/-- Right scalar homogeneity of `vecHadamard`. -/
theorem vecHadamard_smul_right (r : ℝ) (a b : EuclideanSpace ℝ V) :
    vecHadamard a (r • b) = r • vecHadamard a b := by
  ext m; simp [mul_left_comm]

/-- Left scalar homogeneity of `vecHadamard`. -/
theorem vecHadamard_smul_left (r : ℝ) (a b : EuclideanSpace ℝ V) :
    vecHadamard (r • a) b = r • vecHadamard a b := by
  ext m; simp [mul_assoc]

/-- Right zero annihilation for `vecHadamard`. -/
@[simp] theorem vecHadamard_zero_right (a : EuclideanSpace ℝ V) : vecHadamard a 0 = 0 := by
  ext m; simp

/-- Left zero annihilation for `vecHadamard`. -/
@[simp] theorem vecHadamard_zero_left (b : EuclideanSpace ℝ V) : vecHadamard 0 b = 0 := by
  ext m; simp

/-- Spectral-multiplier norm bound for `vecHadamard`: `‖a ⊙ b‖ ≤ (max_m |a m|) * ‖b‖`. -/
theorem norm_vecHadamard_le_sup_mul [Fintype V] [Nonempty V] (a b : EuclideanSpace ℝ V) :
    ‖vecHadamard a b‖ ≤ (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |a m|) * ‖b‖ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun m ↦ |a m|
  have hM : 0 ≤ M := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun m ↦ |a m|) (Finset.mem_univ (Classical.arbitrary V)))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hm : |a m| ≤ M := Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_univ m)
  have hm_sq : (a m) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (a m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [vecHadamard_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)

/-- Euclidean `ℓ²`-product norm bound for `vecHadamard`: `‖a ⊙ b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_vecHadamard_le_mul [Fintype V] (a b : EuclideanSpace ℝ V) :
    ‖vecHadamard a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hm : (a m) ^ 2 ≤ ∑ k, (a k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (a k)) (Finset.mem_univ m)
  rw [vecHadamard_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

end VecHadamard

section GraphFourierAndConv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Forward graph Fourier transform `x ↦ U^* x` with respect to an orthogonal matrix
`U : Matrix.unitaryGroup V ℝ`. -/
noncomputable def graphFourier (U : Matrix.unitaryGroup V ℝ) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 ((star (U : Matrix V V ℝ)) *ᵥ x.ofLp)

/-- Inverse graph Fourier transform `y ↦ U y` with respect to an orthogonal matrix
`U : Matrix.unitaryGroup V ℝ`. -/
noncomputable def graphInvFourier (U : Matrix.unitaryGroup V ℝ) (y : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 ((U : Matrix V V ℝ) *ᵥ y.ofLp)

/-- Definitional formula for `graphFourier`. -/
theorem graphFourier_def (U : Matrix.unitaryGroup V ℝ) (x : EuclideanSpace ℝ V) :
    graphFourier U x = WithLp.toLp 2 ((star (U : Matrix V V ℝ)) *ᵥ x.ofLp) := rfl

/-- Definitional formula for `graphInvFourier`. -/
theorem graphInvFourier_def (U : Matrix.unitaryGroup V ℝ) (y : EuclideanSpace ℝ V) :
    graphInvFourier U y = WithLp.toLp 2 ((U : Matrix V V ℝ) *ᵥ y.ofLp) := rfl

/-- Coordinatewise formula for `graphFourier U x`. -/
@[simp, grind =] theorem graphFourier_apply (U : Matrix.unitaryGroup V ℝ) (x : EuclideanSpace ℝ V)
    (m : V) : graphFourier U x m = ∑ i, (U : Matrix V V ℝ) i m * x i := by
  simp [graphFourier_def, Matrix.mulVec, dotProduct]

/-- Coordinatewise formula for `graphInvFourier U y`. -/
@[simp, grind =] theorem graphInvFourier_apply (U : Matrix.unitaryGroup V ℝ)
    (y : EuclideanSpace ℝ V) (i : V) :
    graphInvFourier U y i = ∑ m, (U : Matrix V V ℝ) i m * y m := by
  simp [graphInvFourier_def, Matrix.mulVec, dotProduct]

/-- Left inversion: `graphInvFourier U (graphFourier U x) = x`. -/
@[simp] theorem graphInvFourier_graphFourier (U : Matrix.unitaryGroup V ℝ)
    (x : EuclideanSpace ℝ V) : graphInvFourier U (graphFourier U x) = x := by
  rw [graphInvFourier_def, graphFourier_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Right inversion: `graphFourier U (graphInvFourier U y) = y`. -/
@[simp] theorem graphFourier_graphInvFourier (U : Matrix.unitaryGroup V ℝ)
    (y : EuclideanSpace ℝ V) : graphFourier U (graphInvFourier U y) = y := by
  rw [graphFourier_def, graphInvFourier_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Plancherel inner-product invariance for `graphFourier`: `⟪U^* x, U^* y⟫ = ⟪x, y⟫`. -/
theorem inner_graphFourier (U : Matrix.unitaryGroup V ℝ) (x y : EuclideanSpace ℝ V) :
    ⟪graphFourier U x, graphFourier U y⟫ = ⟪x, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [graphFourier_def, WithLp.ofLp_toLp]
  rw [Matrix.star_mulVec]
  have hstar : ((star (U : Matrix V V ℝ))ᴴ : Matrix V V ℝ) = (U : Matrix V V ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact star_star (U : Matrix V V ℝ)
  rw [hstar, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_mulVec, dotProduct_comm]

/-- Parseval norm invariance for `graphFourier`: `‖U^* x‖ = ‖x‖`. -/
theorem norm_graphFourier (U : Matrix.unitaryGroup V ℝ) (x : EuclideanSpace ℝ V) :
    ‖graphFourier U x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_graphFourier]

/-- Graph Fourier transform as a linear isometric equivalence on `EuclideanSpace ℝ V`. -/
noncomputable def graphFourierEquiv (U : Matrix.unitaryGroup V ℝ) :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ V where
  toFun := graphFourier U
  invFun := graphInvFourier U
  left_inv := graphInvFourier_graphFourier U
  right_inv := graphFourier_graphInvFourier U
  map_add' x y := by
    rw [graphFourier_def, graphFourier_def, graphFourier_def, WithLp.ofLp_add, Matrix.mulVec_add,
      WithLp.toLp_add]
  map_smul' c x := by
    rw [graphFourier_def, graphFourier_def, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
      RingHom.id_apply]
  norm_map' := norm_graphFourier U

/-- Definitional coercion of `graphFourierEquiv U` to `graphFourier U`. -/
theorem graphFourierEquiv_def (U : Matrix.unitaryGroup V ℝ) :
    (graphFourierEquiv U : EuclideanSpace ℝ V → EuclideanSpace ℝ V) = graphFourier U := rfl

/-- Evaluation of `graphFourierEquiv U` equals `graphFourier U`. -/
@[simp, grind =] theorem graphFourierEquiv_apply (U : Matrix.unitaryGroup V ℝ)
    (x : EuclideanSpace ℝ V) : graphFourierEquiv U x = graphFourier U x := rfl

/-- Inverse evaluation of `graphFourierEquiv U` equals `graphInvFourier U`. -/
@[simp, grind =] theorem graphFourierEquiv_symm_apply (U : Matrix.unitaryGroup V ℝ)
    (y : EuclideanSpace ℝ V) : (graphFourierEquiv U).symm y = graphInvFourier U y := rfl

/-- Additivity of the forward graph Fourier transform. -/
theorem graphFourier_add (U : Matrix.unitaryGroup V ℝ) (x y : EuclideanSpace ℝ V) :
    graphFourier U (x + y) = graphFourier U x + graphFourier U y :=
  (graphFourierEquiv U).map_add x y

/-- Scalar homogeneity of the forward graph Fourier transform. -/
theorem graphFourier_smul (U : Matrix.unitaryGroup V ℝ) (c : ℝ) (x : EuclideanSpace ℝ V) :
    graphFourier U (c • x) = c • graphFourier U x :=
  (graphFourierEquiv U).map_smul c x

/-- Zero preservation of the forward graph Fourier transform. -/
@[simp] theorem graphFourier_zero (U : Matrix.unitaryGroup V ℝ) : graphFourier U 0 = 0 :=
  (graphFourierEquiv U).map_zero

/-- Spectral graph convolution `k * w = U ((U^* k) ⊙ (U^* w))` with respect to orthogonal matrix
`U : Matrix.unitaryGroup V ℝ`. -/
noncomputable def graphConv (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  graphInvFourier U (vecHadamard (graphFourier U k) (graphFourier U w))

/-- Definitional formula for `graphConv`. -/
theorem graphConv_def (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    graphConv U k w = graphInvFourier U (vecHadamard (graphFourier U k) (graphFourier U w)) := rfl

/-- Graph Fourier transform turns spectral convolution into Hadamard multiplication. -/
@[simp] theorem graphFourier_graphConv (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    graphFourier U (graphConv U k w) = vecHadamard (graphFourier U k) (graphFourier U w) := by
  rw [graphConv_def, graphFourier_graphInvFourier]

/-- Commutativity of spectral graph convolution: `graphConv U k w = graphConv U w k`. -/
theorem graphConv_comm (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    graphConv U k w = graphConv U w k := by
  rw [graphConv_def, vecHadamard_comm, ← graphConv_def]

/-- Right additivity of spectral graph convolution. -/
theorem graphConv_add_right (U : Matrix.unitaryGroup V ℝ) (k w₁ w₂ : EuclideanSpace ℝ V) :
    graphConv U k (w₁ + w₂) = graphConv U k w₁ + graphConv U k w₂ := by
  apply (graphFourierEquiv U).injective
  simp only [graphFourierEquiv_apply, graphFourier_graphConv, graphFourier_add,
    vecHadamard_add_right]

/-- Left additivity of spectral graph convolution. -/
theorem graphConv_add_left (U : Matrix.unitaryGroup V ℝ) (k₁ k₂ w : EuclideanSpace ℝ V) :
    graphConv U (k₁ + k₂) w = graphConv U k₁ w + graphConv U k₂ w := by
  rw [graphConv_comm U (k₁ + k₂) w, graphConv_add_right, graphConv_comm U w k₁,
    graphConv_comm U w k₂]

/-- Right scalar homogeneity of spectral graph convolution. -/
theorem graphConv_smul_right (U : Matrix.unitaryGroup V ℝ) (c : ℝ) (k w : EuclideanSpace ℝ V) :
    graphConv U k (c • w) = c • graphConv U k w := by
  apply (graphFourierEquiv U).injective
  simp only [graphFourierEquiv_apply, graphFourier_graphConv, graphFourier_smul,
    vecHadamard_smul_right]

/-- Left scalar homogeneity of spectral graph convolution. -/
theorem graphConv_smul_left (U : Matrix.unitaryGroup V ℝ) (c : ℝ) (k w : EuclideanSpace ℝ V) :
    graphConv U (c • k) w = c • graphConv U k w := by
  rw [graphConv_comm U (c • k) w, graphConv_smul_right, graphConv_comm U w k]

/-- Right zero annihilation for `graphConv`. -/
@[simp] theorem graphConv_zero_right (U : Matrix.unitaryGroup V ℝ) (k : EuclideanSpace ℝ V) :
    graphConv U k 0 = 0 := by
  apply (graphFourierEquiv U).injective
  simp only [graphFourierEquiv_apply, graphFourier_graphConv, graphFourier_zero,
    vecHadamard_zero_right]

/-- Left zero annihilation for `graphConv`. -/
@[simp] theorem graphConv_zero_left (U : Matrix.unitaryGroup V ℝ) (w : EuclideanSpace ℝ V) :
    graphConv U 0 w = 0 := by
  rw [graphConv_comm, graphConv_zero_right]

/-- Spectral graph convolution with kernel `k` as a continuous linear operator on
`EuclideanSpace ℝ V`. -/
noncomputable def graphConvCLM (U : Matrix.unitaryGroup V ℝ) (k : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap
    { toFun := graphConv U k
      map_add' := graphConv_add_right U k
      map_smul' := fun c w ↦ graphConv_smul_right U c k w }

/-- Definitional coercion of `graphConvCLM U k` to `graphConv U k`. -/
theorem graphConvCLM_def (U : Matrix.unitaryGroup V ℝ) (k : EuclideanSpace ℝ V) :
    (graphConvCLM U k : EuclideanSpace ℝ V → EuclideanSpace ℝ V) = graphConv U k := rfl

/-- Evaluation of `graphConvCLM U k` on `w`. -/
@[simp, grind =] theorem graphConvCLM_apply (U : Matrix.unitaryGroup V ℝ)
    (k w : EuclideanSpace ℝ V) : graphConvCLM U k w = graphConv U k w := rfl

/-- Spectral Plancherel formula for the inner product of a graph convolution against `v`. -/
theorem inner_graphConv (U : Matrix.unitaryGroup V ℝ) (k w v : EuclideanSpace ℝ V) :
    ⟪graphConv U k w, v⟫ = ∑ m, graphFourier U k m * graphFourier U w m * graphFourier U v m := by
  rw [← inner_graphFourier U, graphFourier_graphConv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [vecHadamard_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Self-adjointness of spectral graph convolution with real kernel `k`:
`⟪graphConv U k w, v⟫ = ⟪w, graphConv U k v⟫`. -/
theorem graphConv_symm_inner (U : Matrix.unitaryGroup V ℝ) (k w v : EuclideanSpace ℝ V) :
    ⟪graphConv U k w, v⟫ = ⟪w, graphConv U k v⟫ := by
  rw [inner_graphConv, real_inner_comm, inner_graphConv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Spectral quadratic form of graph convolution:
`⟪graphConv U k w, w⟫ = ∑ m, graphFourier U k m * (graphFourier U w m) ^ 2`. -/
theorem inner_graphConv_self (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    ⟪graphConv U k w, w⟫ = ∑ m : V, graphFourier U k m * (graphFourier U w m) ^ 2 := by
  rw [inner_graphConv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Spectral-multiplier `ℓ²` operator bound for `graphConv`:
`‖graphConv U k w‖ ≤ (max_m |graphFourier U k m|) * ‖w‖`. -/
theorem norm_graphConv_le_sup_mul [Nonempty V] (U : Matrix.unitaryGroup V ℝ)
    (k w : EuclideanSpace ℝ V) :
    ‖graphConv U k w‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |graphFourier U k m|) * ‖w‖ := by
  rw [← norm_graphFourier U (graphConv U k w), graphFourier_graphConv, ← norm_graphFourier U w]
  exact norm_vecHadamard_le_sup_mul (graphFourier U k) (graphFourier U w)

/-- Euclidean `ℓ²`-product bound for `graphConv`: `‖graphConv U k w‖ ≤ ‖k‖ * ‖w‖`. -/
theorem norm_graphConv_le (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    ‖graphConv U k w‖ ≤ ‖k‖ * ‖w‖ := by
  rw [← norm_graphFourier U (graphConv U k w), graphFourier_graphConv,
    ← norm_graphFourier U k, ← norm_graphFourier U w]
  exact norm_vecHadamard_le_mul (graphFourier U k) (graphFourier U w)

/-- Spectral-multiplier quadratic-form bound for `graphConv`:
`|⟪graphConv U k w, w⟫| ≤ (max_m |graphFourier U k m|) * ‖w‖ ^ 2`. -/
theorem abs_inner_graphConv_self_le_sup [Nonempty V] (U : Matrix.unitaryGroup V ℝ)
    (k w : EuclideanSpace ℝ V) :
    |⟪graphConv U k w, w⟫| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |graphFourier U k m|) * ‖w‖ ^ 2 := by
  calc
    |⟪graphConv U k w, w⟫| ≤ ‖graphConv U k w‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ((Finset.univ.sup' Finset.univ_nonempty fun m ↦ |graphFourier U k m|) * ‖w‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (norm_graphConv_le_sup_mul U k w) (norm_nonneg w)
    _ = (Finset.univ.sup' Finset.univ_nonempty fun m ↦ |graphFourier U k m|) * ‖w‖ ^ 2 := by
      ring

/-- Euclidean quadratic-form bound for `graphConv`: `|⟪graphConv U k w, w⟫| ≤ ‖k‖ * ‖w‖ ^ 2`. -/
theorem abs_inner_graphConv_self_le (U : Matrix.unitaryGroup V ℝ) (k w : EuclideanSpace ℝ V) :
    |⟪graphConv U k w, w⟫| ≤ ‖k‖ * ‖w‖ ^ 2 := by
  calc
    |⟪graphConv U k w, w⟫| ≤ ‖graphConv U k w‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖k‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (norm_graphConv_le U k w) (norm_nonneg w)
    _ = ‖k‖ * ‖w‖ ^ 2 := by ring

end GraphFourierAndConv

/-! ### 3. Laplacian Eigenbases, Commutation, and Eigenvector-Sign Ambiguity -/

section EigenbasisAndCommutation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that the columns of the orthogonal matrix `U : Matrix.unitaryGroup V ℝ`
are eigenvectors of `L` with corresponding eigenvalues `μ : V → ℝ`. -/
def IsLaplacianEigenbasis (L : Matrix V V ℝ) (U : Matrix.unitaryGroup V ℝ) (μ : V → ℝ) : Prop :=
  ∀ m : V, L *ᵥ (fun i ↦ (U : Matrix V V ℝ) i m) = μ m • (fun i ↦ (U : Matrix V V ℝ) i m)

/-- Definitional expansion of `IsLaplacianEigenbasis`. -/
theorem isLaplacianEigenbasis_def (L : Matrix V V ℝ) (U : Matrix.unitaryGroup V ℝ) (μ : V → ℝ) :
    IsLaplacianEigenbasis L U μ ↔
      ∀ m : V, L *ᵥ (fun i ↦ (U : Matrix V V ℝ) i m) = μ m • (fun i ↦ (U : Matrix V V ℝ) i m) :=
  Iff.rfl

/-- Column-eigenvector characterization of `IsLaplacianEigenbasis`. -/
@[grind =] theorem isLaplacianEigenbasis_iff {L : Matrix V V ℝ} {U : Matrix.unitaryGroup V ℝ}
    {μ : V → ℝ} :
    IsLaplacianEigenbasis L U μ ↔
      ∀ m : V, L *ᵥ (fun i ↦ (U : Matrix V V ℝ) i m) = μ m • (fun i ↦ (U : Matrix V V ℝ) i m) :=
  Iff.rfl

/-- Unitary diagonalization characterization of `IsLaplacianEigenbasis`:
`U^* L U = diagonal μ`. -/
theorem isLaplacianEigenbasis_iff_diagonal (L : Matrix V V ℝ) (U : Matrix.unitaryGroup V ℝ)
    (μ : V → ℝ) :
    IsLaplacianEigenbasis L U μ ↔
      (star (U : Matrix V V ℝ)) * L * (U : Matrix V V ℝ) = Matrix.diagonal μ := by
  have hcol : IsLaplacianEigenbasis L U μ ↔
      L * (U : Matrix V V ℝ) = (U : Matrix V V ℝ) * Matrix.diagonal μ := by
    rw [isLaplacianEigenbasis_iff]
    constructor
    · intro h
      ext i m
      have him := congrFun (h m) i
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at him
      rw [him, mul_comm]
    · intro h m
      ext i
      have him := congrFun (congrFun h i) m
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at him
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [him, mul_comm]
  rw [hcol]
  constructor
  · intro h
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mul]
  · intro h
    calc
      L * (U : Matrix V V ℝ) = 1 * (L * (U : Matrix V V ℝ)) := (Matrix.one_mul _).symm
      _ = ((U : Matrix V V ℝ) * star (U : Matrix V V ℝ)) * (L * (U : Matrix V V ℝ)) := by
        rw [Matrix.mem_unitaryGroup_iff.mp U.2]
      _ = (U : Matrix V V ℝ) * ((star (U : Matrix V V ℝ)) * L * (U : Matrix V V ℝ)) := by
        simp only [Matrix.mul_assoc]
      _ = (U : Matrix V V ℝ) * Matrix.diagonal μ := by rw [h]

/-- Canonical orthogonal eigenvector matrix of a real Hermitian matrix `L`. -/
noncomputable def standardLaplacianBasis {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    Matrix.unitaryGroup V ℝ :=
  hL.eigenvectorUnitary

/-- Definitional formula for `standardLaplacianBasis`. -/
theorem standardLaplacianBasis_def {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    standardLaplacianBasis hL = hL.eigenvectorUnitary := rfl

/-- Entrywise evaluation of `standardLaplacianBasis hL`. -/
@[simp, grind =] theorem standardLaplacianBasis_apply {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (i j : V) : (standardLaplacianBasis hL : Matrix V V ℝ) i j = hL.eigenvectorBasis j i := rfl

/-- The canonical eigenbasis `standardLaplacianBasis hL` satisfies `IsLaplacianEigenbasis` with
eigenvalues `hL.eigenvalues`. -/
theorem isLaplacianEigenbasis_standardLaplacianBasis {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    IsLaplacianEigenbasis L (standardLaplacianBasis hL) hL.eigenvalues := by
  rw [isLaplacianEigenbasis_iff_diagonal, standardLaplacianBasis_def]
  have hdiag := hL.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hdiag

/-- In an eigenbasis `U` of `L`, `Matrix.toEuclideanLin L` acts on graph Fourier coefficients by
pointwise multiplication with `μ`. -/
theorem graphFourier_toEuclideanLin {L : Matrix V V ℝ} {U : Matrix.unitaryGroup V ℝ} {μ : V → ℝ}
    (hLU : IsLaplacianEigenbasis L U μ) (x : EuclideanSpace ℝ V) :
    graphFourier U (Matrix.toEuclideanLin L x) =
      vecHadamard (WithLp.toLp 2 μ) (graphFourier U x) := by
  have hdiag : (star (U : Matrix V V ℝ)) * L * (U : Matrix V V ℝ) = Matrix.diagonal μ :=
    (isLaplacianEigenbasis_iff_diagonal L U μ).mp hLU
  rw [graphFourier_def, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  have hvec : (star (U : Matrix V V ℝ)) *ᵥ (L *ᵥ x.ofLp) =
      Matrix.diagonal μ *ᵥ (graphFourier U x).ofLp := by
    rw [← hdiag, graphFourier_def, WithLp.ofLp_toLp]
    calc
      (star (U : Matrix V V ℝ)) *ᵥ (L *ᵥ x.ofLp)
          = ((star (U : Matrix V V ℝ) * L) * 1) *ᵥ x.ofLp := by
        rw [Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = ((star (U : Matrix V V ℝ) * L) * ((U : Matrix V V ℝ) * star (U : Matrix V V ℝ))) *ᵥ
          x.ofLp := by
        rw [Matrix.mem_unitaryGroup_iff.mp U.2]
      _ = (star (U : Matrix V V ℝ) * L * (U : Matrix V V ℝ)) *ᵥ
          ((star (U : Matrix V V ℝ)) *ᵥ x.ofLp) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hvec]
  ext m
  simp [Matrix.mulVec_diagonal]

/-- Any spectral graph convolution `graphConv U k` in an eigenbasis of `L` commutes with
`Matrix.toEuclideanLin L`. -/
theorem toEuclideanLin_graphConv_comm {L : Matrix V V ℝ} {U : Matrix.unitaryGroup V ℝ}
    {μ : V → ℝ} (hLU : IsLaplacianEigenbasis L U μ) (k w : EuclideanSpace ℝ V) :
    Matrix.toEuclideanLin L (graphConv U k w) = graphConv U k (Matrix.toEuclideanLin L w) := by
  apply (graphFourierEquiv U).injective
  simp only [graphFourierEquiv_apply, graphFourier_toEuclideanLin hLU, graphFourier_graphConv]
  rw [← vecHadamard_assoc, vecHadamard_comm (WithLp.toLp 2 μ) (graphFourier U k),
    vecHadamard_assoc]

/-- **Erratum 3 counterexample (`K_2`)**: two distinct orthogonal matrices `U_pos` and `U_neg`
(differing only by the sign of column `0`) both belong to `Matrix.unitaryGroup (Fin 2) ℝ` and both
diagonalize the `K_2` PSD Laplacian `L` with eigenvalues `μ = ![0, 2]`, yet on
`k = w = WithLp.toLp 2 ![1, 1]` they produce opposite convolutions
`graphConv U_neg k w = -graphConv U_pos k w` with distinct `0`-coordinates. -/
theorem erratum_graphConv_column_sign_ambiguity :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := psdWeightedLaplacian W
    let μ : Fin 2 → ℝ := ![0, 2]
    let Apos : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
    let Aneg : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then -(Apos i 0) else Apos i 1
    ∃ hpos : Apos ∈ Matrix.unitaryGroup (Fin 2) ℝ,
      ∃ hneg : Aneg ∈ Matrix.unitaryGroup (Fin 2) ℝ,
        let U_pos : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Apos, hpos⟩
        let U_neg : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Aneg, hneg⟩
        let k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
        let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
        IsLaplacianEigenbasis L U_pos μ ∧ IsLaplacianEigenbasis L U_neg μ ∧
          graphConv U_neg k w = -graphConv U_pos k w ∧
          graphConv U_pos k w 0 ≠ graphConv U_neg k w 0 := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let L : Matrix (Fin 2) (Fin 2) ℝ := psdWeightedLaplacian W
  let μ : Fin 2 → ℝ := ![0, 2]
  let Apos : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  let Aneg : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then -(Apos i 0) else Apos i 1
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hsq_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    simpa [pow_two] using hsq
  have hpos_mem : Apos ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Apos, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hsq_mul]
    norm_num
  have hneg_mem : Aneg ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [Aneg, Apos, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hsq_mul]
    norm_num
  refine ⟨hpos_mem, hneg_mem, ?_⟩
  let U_pos : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Apos, hpos_mem⟩
  let U_neg : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Aneg, hneg_mem⟩
  let k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hbasis_pos : IsLaplacianEigenbasis L U_pos μ :=
    isLaplacianEigenbasis_iff.mpr fun m ↦ by
      ext i
      fin_cases m <;> fin_cases i
      all_goals
        simp [L, W, U_pos, Apos, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.outWeight_def]
      all_goals ring
  have hbasis_neg : IsLaplacianEigenbasis L U_neg μ :=
    isLaplacianEigenbasis_iff.mpr fun m ↦ by
      ext i
      fin_cases m <;> fin_cases i
      all_goals
        simp [L, W, U_neg, Aneg, Apos, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.outWeight_def]
      all_goals ring
  have hconv_pos : ∀ i : Fin 2, graphConv U_pos k k i = (Real.sqrt 2)⁻¹ * 2 := fun i ↦ by
    fin_cases i <;>
      · simp [graphConv_def, U_pos, Apos, k, Fin.sum_univ_two]
        ring_nf
        rw [hsq]
        norm_num
  have hconv_neg : ∀ i : Fin 2, graphConv U_neg k k i = -((Real.sqrt 2)⁻¹ * 2) := fun i ↦ by
    fin_cases i <;>
      · simp [graphConv_def, U_neg, Aneg, Apos, k, Fin.sum_univ_two]
        ring_nf
        rw [hsq]
        norm_num
  have hopp : graphConv U_neg k k = -graphConv U_pos k k := by
    ext i
    rw [PiLp.neg_apply, hconv_neg i, hconv_pos i]
  have hne0 : graphConv U_pos k k 0 ≠ graphConv U_neg k k 0 := by
    rw [hconv_pos 0, hconv_neg 0]
    have hpos_val : 0 < (Real.sqrt 2)⁻¹ * 2 := by positivity
    linarith
  exact ⟨hbasis_pos, hbasis_neg, hopp, hne0⟩

end EigenbasisAndCommutation

end Papers.arxiv_2603_18755
