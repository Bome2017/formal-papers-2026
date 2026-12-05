/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.CoordinateDiffeomorphism

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Pulled-Back Operators and Exact Pullback Identities (`Section 6, Step 3`)

Formalizes the radial clamping map `clampThin`, row-assembly map `rowsToThinMatrix`, pulled-back
Bellman–Isaacs coefficients `hatSigma`, `hatB`, `hatC`, `hatF` and oblique boundary data
`hatGamma`, `hatBeta`, and the exact second-order PDE and boundary operator pullback identities
for `arXiv:2604.05578v1` (Section 6, Step 3: `\eqref{hat-gamma-beta}`–`\eqref{hat_beta}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Radial Clamping and Matrix Row Assembly -/

section PullbackDefinitions

private lemma rowVecToThin_fst {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).fst = r := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_snd {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).snd = s := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_fst_snd {N : ℕ} (z : ThinVec N) : rowVecToThin z.fst z.snd = z := by
  rw [rowVecToThin_apply]; exact WithLp.ofLp_injective 2 rfl
private lemma thinVec_ext {N : ℕ} {z w : ThinVec N} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) :
    z = w := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Radial clamping `z ↦ (z.fst, projIcc (-r) r z.snd)` onto `ℝ^N × [-r, r]`. -/
def clampThin {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : ThinVec N) : ThinVec N :=
  rowVecToThin z.fst (Set.projIcc (-r) r (neg_le_self hr) z.snd)

/-- Unfolding equality for `clampThin`. -/
theorem clampThin_def {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : ThinVec N) : clampThin r hr z =
    rowVecToThin z.fst (Set.projIcc (-r) r (neg_le_self hr) z.snd) := by rw [clampThin]

@[simp, grind =] theorem clampThin_apply {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : ThinVec N) :
    clampThin r hr z =
      rowVecToThin z.fst (Set.projIcc (-r) r (neg_le_self hr) z.snd) := by rw [clampThin]

/-- `clampThin` is the identity on the strip `|z.snd| ≤ r`. -/
theorem clampThin_eq_self {N : ℕ} {r : ℝ} (hr : 0 ≤ r) {z : ThinVec N} (hz : |z.snd| ≤ r) :
    clampThin r hr z = z := by
  rw [clampThin_apply, Set.projIcc_of_mem (neg_le_self hr) (abs_le.mp hz), rowVecToThin_fst_snd]

/-- `clampThin` always lands in the closed strip `ℝ^N × [-r, r]`. -/
theorem clampThin_mem_strip {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : ThinVec N) :
    clampThin r hr z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r) := by
  rw [mem_thinProd_iff, clampThin_apply, rowVecToThin_snd]
  exact ⟨trivial, (Set.projIcc (-r) r (neg_le_self hr) z.snd).2⟩

/-- `clampThin` never increases vertical magnitude. -/
theorem abs_clampThin_snd_le {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : ThinVec N) :
    |(clampThin r hr z).snd| ≤ |z.snd| := by
  have h0 := (LipschitzWith.projIcc (neg_le_self hr)).dist_le_mul z.snd 0
  rw [Set.projIcc_of_mem (neg_le_self hr) ⟨neg_nonpos.mpr hr, hr⟩] at h0
  simpa [clampThin_apply, rowVecToThin_snd, Subtype.dist_eq, Real.dist_eq] using h0

/-- `clampThin` is `1`-Lipschitz on `ThinVec N`. -/
theorem norm_clampThin_sub_le {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (z z' : ThinVec N) :
    ‖clampThin r hr z - clampThin r hr z'‖ ≤ ‖z - z'‖ := by
  let d := (Set.projIcc (-r) r (neg_le_self hr) z.snd : ℝ) -
    Set.projIcc (-r) r (neg_le_self hr) z'.snd
  have hp : |d| ≤ |z.snd - z'.snd| := by simpa [d, Subtype.dist_eq, Real.dist_eq] using
    (LipschitzWith.projIcc (neg_le_self hr)).dist_le_mul z.snd z'.snd
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), thinVec_ext (z := clampThin r hr z -
    clampThin r hr z') (w := rowVecToThin (z.fst - z'.fst) d) (by simp) (by simp [d]),
    norm_sq_rowVecToThin, ← rowVecToThin_fst_snd (z - z'), norm_sq_rowVecToThin,
    show (z - z').fst = z.fst - z'.fst by simp, show (z - z').snd = z.snd - z'.snd by simp]
  nlinarith [sq_abs d, sq_abs (z.snd - z'.snd), pow_le_pow_left₀ (abs_nonneg _) hp 2]

/-- Assembles `k` row vectors in `ThinVec N` into a `k × (N + 1)` matrix via
`thinSplitEquiv N`. -/
def rowsToThinMatrix {N k : ℕ} (rows : Fin k → ThinVec N) : Matrix (Fin k) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ ((thinSplitEquiv N).symm (rows i)).ofLp j

/-- Unfolding equality for `rowsToThinMatrix`. -/
theorem rowsToThinMatrix_def {N k : ℕ} (rows : Fin k → ThinVec N) : rowsToThinMatrix rows =
    Matrix.of fun i j ↦ ((thinSplitEquiv N).symm (rows i)).ofLp j := by rw [rowsToThinMatrix]

@[simp, grind =] theorem rowsToThinMatrix_apply {N k : ℕ} (rows : Fin k → ThinVec N)
    (i : Fin k) (j : Fin (N + 1)) : rowsToThinMatrix rows i j =
      ((thinSplitEquiv N).symm (rows i)).ofLp j := by rw [rowsToThinMatrix]; rfl

/-- Recovering the `i`-th row of `rowsToThinMatrix rows` via `thinSplitEquiv N`. -/
theorem thinSplitEquiv_rowsToThinMatrix_row {N k : ℕ} (rows : Fin k → ThinVec N) (i : Fin k) :
    thinSplitEquiv N (WithLp.toLp 2 (rowsToThinMatrix rows i)) = rows i := by
  rw [show WithLp.toLp 2 (rowsToThinMatrix rows i) = (thinSplitEquiv N).symm (rows i) from
    WithLp.ofLp_injective 2 (funext fun j ↦ rowsToThinMatrix_apply rows i j),
    LinearIsometryEquiv.apply_symm_apply]

/-- Linearity of `rowsToThinMatrix` under subtraction. -/
theorem rowsToThinMatrix_sub {N k : ℕ} (r₁ r₂ : Fin k → ThinVec N) :
    rowsToThinMatrix r₁ - rowsToThinMatrix r₂ = rowsToThinMatrix (fun i ↦ r₁ i - r₂ i) := by
  ext i j; simp [map_sub]

/-- Linearity of `rowsToThinMatrix` under addition. -/
theorem rowsToThinMatrix_add {N k : ℕ} (r₁ r₂ : Fin k → ThinVec N) :
    rowsToThinMatrix r₁ + rowsToThinMatrix r₂ = rowsToThinMatrix (fun i ↦ r₁ i + r₂ i) := by
  ext i j; simp [map_add]

/-- Row difference compatibility with `thinSplitEquiv N`. -/
theorem thinRow_sub {N k : ℕ} (A B : Matrix (Fin k) (Fin (N + 1)) ℝ) (i : Fin k) :
    thinSplitEquiv N (WithLp.toLp 2 (A i)) - thinSplitEquiv N (WithLp.toLp 2 (B i)) =
      thinSplitEquiv N (WithLp.toLp 2 ((A - B) i)) := by rw [← map_sub]; rfl

/-- Each row's Euclidean norm is bounded by the matrix Frobenius norm. -/
theorem norm_row_le_frobenius {N k : ℕ} (A : Matrix (Fin k) (Fin (N + 1)) ℝ) (i : Fin k) :
    ‖thinSplitEquiv N (WithLp.toLp 2 (A i))‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sum_norm_sq_row_eq_frobenius (σ := A)]
  exact Finset.single_le_sum (f := fun r : Fin k ↦ ‖thinSplitEquiv N (WithLp.toLp 2 (A r))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Frobenius norm bound for rowwise action of a continuous linear map `T`. -/
theorem norm_rowsToThinMatrix_comp_le {N k : ℕ} (T : ThinVec N →L[ℝ] ThinVec N)
    (σ : Matrix (Fin k) (Fin (N + 1)) ℝ) :
    ‖rowsToThinMatrix fun i ↦ T (thinSplitEquiv N (WithLp.toLp 2 (σ i)))‖ ≤ ‖T‖ * ‖σ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg σ)),
    ← sum_norm_sq_row_eq_frobenius]; simp_rw [thinSplitEquiv_rowsToThinMatrix_row]
  refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2).trans_eq
    (by simp_rw [mul_pow, ← Finset.mul_sum, sum_norm_sq_row_eq_frobenius])

/-! ### Section 2: Pulled-Back Coefficients and Exact Pullback Identities -/

/-- Pulled-back diffusion matrix `\hat σ_{λμ}(z)` (clamped to `|z'.snd| ≤ r`). -/
def hatSigma {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ) (hr : 0 ≤ r)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (lam : L) (mu : M)
    (z : ThinVec N) : Matrix (Fin k) (Fin (N + 1)) ℝ :=
  let Pz := coordTwistMap γ (clampThin r hr z)
  rowsToThinMatrix fun i ↦
    fderiv ℝ (coordUntwistMap γ r₀) Pz (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i)))

/-- Unfolding equality for `hatSigma`. -/
theorem hatSigma_def {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ)
    (hr : 0 ≤ r) (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (lam : L) (mu : M)
    (z : ThinVec N) : hatSigma γ r₀ r hr σ lam mu z = let Pz := coordTwistMap γ (clampThin r hr z)
      rowsToThinMatrix fun i ↦ fderiv ℝ (coordUntwistMap γ r₀) Pz
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i))) := by rw [hatSigma]

@[simp, grind =] theorem hatSigma_apply {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N)
    (r₀ r : ℝ) (hr : 0 ≤ r) (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (lam : L) (mu : M) (z : ThinVec N) :
    hatSigma γ r₀ r hr σ lam mu z = let Pz := coordTwistMap γ (clampThin r hr z)
      rowsToThinMatrix fun i ↦ fderiv ℝ (coordUntwistMap γ r₀) Pz
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i))) := by rw [hatSigma]

/-- Pulled-back drift vector `\hat b_{λμ}(z)` with second-order Itô correction (clamped). -/
def hatB {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ) (hr : 0 ≤ r)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (lam : L) (mu : M) (z : ThinVec N) : ThinVec N :=
  let Pz := coordTwistMap γ (clampThin r hr z); let Q := coordUntwistMap γ r₀
  fderiv ℝ Q Pz (b lam mu Pz) + ∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) Pz
    (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i)))
    (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i)))

/-- Unfolding equality for `hatB`. -/
theorem hatB_def {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ)
    (hr : 0 ≤ r) (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (lam : L) (mu : M) (z : ThinVec N) :
    hatB γ r₀ r hr σ b lam mu z = let Pz := coordTwistMap γ (clampThin r hr z)
      let Q := coordUntwistMap γ r₀; fderiv ℝ Q Pz (b lam mu Pz) + ∑ i : Fin k,
        fderiv ℝ (fderiv ℝ Q) Pz (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i)))
          (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i))) := by rw [hatB]

@[simp, grind =] theorem hatB_apply {N k : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N)
    (r₀ r : ℝ) (hr : 0 ≤ r) (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (lam : L) (mu : M) (z : ThinVec N) :
    hatB γ r₀ r hr σ b lam mu z = let Pz := coordTwistMap γ (clampThin r hr z)
      let Q := coordUntwistMap γ r₀; fderiv ℝ Q Pz (b lam mu Pz) + ∑ i : Fin k,
        fderiv ℝ (fderiv ℝ Q) Pz (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i)))
          (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu Pz i))) := by rw [hatB]

/-- Pulled-back zeroth-order coefficient `\hat c_{λμ}(z) = c_{λμ}(P(z'))` (clamped). -/
def hatC {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (c : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) : ℝ :=
  c lam mu (coordTwistMap γ (clampThin r hr z))

/-- Unfolding equality for `hatC`. -/
theorem hatC_def {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (c : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) :
    hatC γ r hr c lam mu z = c lam mu (coordTwistMap γ (clampThin r hr z)) := by rw [hatC]

@[simp, grind =] theorem hatC_apply {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N)
    (r : ℝ) (hr : 0 ≤ r) (c : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) :
    hatC γ r hr c lam mu z = c lam mu (coordTwistMap γ (clampThin r hr z)) := by rw [hatC]

/-- Pulled-back source term `\hat f_{λμ}(z) = f_{λμ}(P(z'))` (clamped). -/
def hatF {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (f : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) : ℝ :=
  f lam mu (coordTwistMap γ (clampThin r hr z))

/-- Unfolding equality for `hatF`. -/
theorem hatF_def {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (f : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) :
    hatF γ r hr f lam mu z = f lam mu (coordTwistMap γ (clampThin r hr z)) := by rw [hatF]

@[simp, grind =] theorem hatF_apply {N : ℕ} {L M : Type*} (γ : SpatialVec N → SpatialVec N)
    (r : ℝ) (hr : 0 ≤ r) (f : L → M → ThinVec N → ℝ) (lam : L) (mu : M) (z : ThinVec N) :
    hatF γ r hr f lam mu z = f lam mu (coordTwistMap γ (clampThin r hr z)) := by rw [hatF]

/-- Pulled-back oblique direction `\hat γ^±(z)` with normal component set to `sgn`. -/
def hatGamma {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ) (hr : 0 ≤ r)
    (γb : ThinVec N → ThinVec N) (sgn : ℝ) (z : ThinVec N) : ThinVec N :=
  let Pz := coordTwistMap γ (clampThin r hr z)
  rowVecToThin (fderiv ℝ (coordUntwistMap γ r₀) Pz (γb Pz)).fst sgn

/-- Unfolding equality for `hatGamma`. -/
theorem hatGamma_def {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ) (hr : 0 ≤ r)
    (γb : ThinVec N → ThinVec N) (sgn : ℝ) (z : ThinVec N) :
    hatGamma γ r₀ r hr γb sgn z = let Pz := coordTwistMap γ (clampThin r hr z)
      rowVecToThin (fderiv ℝ (coordUntwistMap γ r₀) Pz (γb Pz)).fst sgn := by rw [hatGamma]

@[simp, grind =] theorem hatGamma_apply {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r₀ r : ℝ)
    (hr : 0 ≤ r) (γb : ThinVec N → ThinVec N) (sgn : ℝ) (z : ThinVec N) :
    hatGamma γ r₀ r hr γb sgn z = let Pz := coordTwistMap γ (clampThin r hr z)
      rowVecToThin (fderiv ℝ (coordUntwistMap γ r₀) Pz (γb Pz)).fst sgn := by rw [hatGamma]

/-- Pulled-back oblique boundary inhomogeneity `\hat β^±(z) = β^±(P(z'))` (clamped). -/
def hatBeta {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (βb : ThinVec N → ℝ) (z : ThinVec N) : ℝ := βb (coordTwistMap γ (clampThin r hr z))

/-- Unfolding equality for `hatBeta`. -/
theorem hatBeta_def {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r : ℝ) (hr : 0 ≤ r)
    (βb : ThinVec N → ℝ) (z : ThinVec N) :
    hatBeta γ r hr βb z = βb (coordTwistMap γ (clampThin r hr z)) := by rw [hatBeta]

@[simp, grind =] theorem hatBeta_apply {N : ℕ} (γ : SpatialVec N → SpatialVec N) (r : ℝ)
    (hr : 0 ≤ r) (βb : ThinVec N → ℝ) (z : ThinVec N) :
    hatBeta γ r hr βb z = βb (coordTwistMap γ (clampThin r hr z)) := by rw [hatBeta]

/-- Openness of the thin strip `ℝ^N × (-r₀, r₀)`. -/
theorem isOpen_thinStrip {N : ℕ} (r₀ : ℝ) :
    IsOpen (thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀)) :=
  thinProd_def _ _ ▸ (isOpen_univ.prod isOpen_Ioo).preimage
    (WithLp.prod_continuous_ofLp 2 (SpatialVec N) ℝ)

/-- Convexity of the closed thin strip `ℝ^N × [-r, r]`. -/
theorem convex_thinStrip {N : ℕ} (r : ℝ) :
    Convex ℝ (thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) := fun _ hx _ hy _ _ ha hb hab ↦
  mem_thinProd_iff.mpr ⟨trivial, convex_Icc (-r) r (mem_thinProd_iff.mp hx).2
    (mem_thinProd_iff.mp hy).2 ha hb hab⟩

/-- Inclusion of `ℝ^N × [-r, r]` in `ℝ^N × (-r₀, r₀)` when `r < r₀`. -/
theorem mem_thinStrip_Ioo {N : ℕ} {r₀ r : ℝ} (hrr₀ : r < r₀) {z : ThinVec N}
    (hz : z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) :
    z ∈ thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀) :=
  mem_thinProd_iff.mpr ⟨trivial, Icc_subset_Ioo (neg_lt_neg hrr₀) hrr₀ (mem_thinProd_iff.mp hz).2⟩

private lemma fderiv_coordUntwistMap_snd {N : ℕ} {γ : SpatialVec N → SpatialVec N} {r₀ : ℝ}
    {x : ThinVec N} (hQ : DifferentiableAt ℝ (coordUntwistMap γ r₀) x) (v : ThinVec N) :
    (fderiv ℝ (coordUntwistMap γ r₀) x v).snd = v.snd :=
  congrArg (fun L : ThinVec N →L[ℝ] ℝ ↦ L v)
    (((WithLp.sndL 2 ℝ (SpatialVec N) ℝ).hasFDerivAt.comp x hQ.hasFDerivAt).unique
      ((WithLp.sndL 2 ℝ (SpatialVec N) ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ coordUntwistMap_snd γ r₀ w)))

/-- Chain-rule inverse identity `DP(z) DQ(P(z)) u = u` on the strip `ℝ^N × (-r₀, r₀)`. -/
theorem fderiv_coordTwistMap_comp_untwist {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ r₀ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) {z : ThinVec N}
    (hz : z ∈ thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀)) (u : ThinVec N) :
    coordTwistDeriv γ z (fderiv ℝ (coordUntwistMap γ r₀) (coordTwistMap γ z) u) = u := by
  obtain ⟨-, hQ_cd, hinv, -⟩ := coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  have hdγ := hγ.differentiable (by norm_num)
  have hPz : coordTwistMap γ z ∈ thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀) :=
    mem_thinProd_iff.mpr ⟨trivial, by simpa using (mem_thinProd_iff.mp hz).2⟩
  have hev : (fun w ↦ coordTwistMap γ (coordUntwistMap γ r₀ w)) =ᶠ[𝓝 (coordTwistMap γ z)] id :=
    Filter.eventually_of_mem ((isOpen_thinStrip r₀).mem_nhds hPz) fun w hw ↦ (hinv w hw).1
  have hcomp := fderiv_comp (coordTwistMap γ z)
    (by rw [(hinv z hz).2]; exact (hasFDerivAt_coordTwistMap (hdγ z.fst)).differentiableAt)
    ((hQ_cd.contDiffAt ((isOpen_thinStrip r₀).mem_nhds hPz)).differentiableAt (by norm_num))
  change fderiv ℝ (fun w ↦ coordTwistMap γ (coordUntwistMap γ r₀ w)) _ = _ at hcomp
  rw [hev.fderiv_eq, fderiv_id, (hinv z hz).2, fderiv_coordTwistMap (hdγ z.fst)] at hcomp
  exact congrArg (fun L : ThinVec N →L[ℝ] ThinVec N ↦ L u) hcomp.symm

private lemma inner_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v : E) : ⟪v, ∇ f x⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

private lemma strip_pullback_at {N : ℕ} {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ)
    {M_γ r₀ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1)
    (hr₀ : r₀ * M_γ ≤ 1 / 2) {z : ThinVec N} (hz : |z.snd| ≤ r) :
    clampThin r hr.le z = z ∧ coordUntwistMap γ r₀ (coordTwistMap γ z) = z ∧
      ContDiffAt ℝ 2 (coordUntwistMap γ r₀) (coordTwistMap γ z) :=
  ⟨clampThin_eq_self hr.le hz, coordUntwistMap_coordTwistMap (hγ.differentiable (by norm_num))
    hM₁ hr₀ (hz.trans hrr₀.le), (coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1
    hr₀).2.1.contDiffAt ((isOpen_thinStrip r₀).mem_nhds (mem_thinProd_iff.mpr
      ⟨trivial, by simpa using abs_lt.mp (hz.trans_lt hrr₀)⟩))⟩

/-- Exact pullback identity `\hat F(D²w, Dw, w, z) = F(D²(w ∘ Q), D(w ∘ Q), w ∘ Q, P(z))` for
`bellmanIsaacsOp` whenever `|z.snd| ≤ r` and `w` is `C²` at `z`. -/
theorem hatBellmanIsaacsOp_eq_pullback {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    {w : ThinVec N → ℝ} {z : ThinVec N} (hz : |z.snd| ≤ r) (hw : ContDiffAt ℝ 2 w z) :
    let P := coordTwistMap γ; let Q := coordUntwistMap γ r₀
    bellmanIsaacsOp (hatSigma γ r₀ r hr.le σ) (hatB γ r₀ r hr.le σ b) (hatC γ r hr.le c)
      (hatF γ r hr.le f) z (w z) (∇ w z) (TauCeti.hessianOperator w z) =
    bellmanIsaacsOp σ b c f (P z) ((w ∘ Q) (P z)) (∇ (w ∘ Q) (P z))
      (TauCeti.hessianOperator (w ∘ Q) (P z)) := by
  intro P Q; obtain ⟨hclamp, hQPz, hQ_at⟩ := strip_pullback_at hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀ hz
  have hw_at : ContDiffAt ℝ 2 w (Q (P z)) := by dsimp only [P, Q]; rwa [hQPz]
  have hgrad (u : ThinVec N) : ⟪u, ∇ (w ∘ Q) (P z)⟫_ℝ = ⟪fderiv ℝ Q (P z) u, ∇ w z⟫_ℝ := by
    rw [inner_gradient_eq, inner_gradient_eq, fderiv_comp (P z)
      (hw_at.differentiableAt (by norm_num)) (hQ_at.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]; dsimp only [P, Q]; rw [hQPz]
  rw [bellmanIsaacsOp_def, bellmanIsaacsOp_def]
  refine congrArg sInf (congrArg Set.range (funext fun lam ↦
    congrArg sSup (congrArg Set.range (funext fun mu ↦ ?_))))
  rw [bellmanIsaacsOpTerm_def, bellmanIsaacsOpTerm_def, hatSigma_apply, hatB_apply, hatC_apply,
    hatF_apply, hclamp]; dsimp only [Function.comp_apply, P, Q]; rw [hQPz]
  let row i := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (coordTwistMap γ z) i))
  have htr : matrixTraceThinOp ((rowsToThinMatrix fun i ↦ fderiv ℝ Q (P z) (row i))ᵀ *
        rowsToThinMatrix fun i ↦ fderiv ℝ Q (P z) (row i)) (TauCeti.hessianOperator w z) +
      ⟪∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P z) (row i) (row i), ∇ w z⟫_ℝ =
      matrixTraceThinOp ((σ lam mu (P z))ᵀ * σ lam mu (P z))
        (TauCeti.hessianOperator (w ∘ Q) (P z)) := by
    rw [matrixTraceThinOp_transpose_mul, matrixTraceThinOp_transpose_mul, sum_inner,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [thinSplitEquiv_rowsToThinMatrix_row]
    rw [TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left,
      TauCeti.fderiv_fderiv_comp_apply hw_at hQ_at, inner_gradient_eq]
    dsimp only [row, P, Q]; rw [hQPz]
  dsimp only [row, P, Q] at htr; rw [inner_add_left]; linarith [htr, hgrad (b lam mu (P z))]

/-- Pullback identity `⟪hatGamma ..., ∇ w z⟫_ℝ - hatBeta ... = ⟪γb (P z), ∇ (w ∘ Q) (P z)⟫_ℝ -`
`βb (P z)` for `|z.snd| ≤ r`, `(γb (P z)).snd = sgn`, and `w` differentiable at `z`. -/
theorem hatGamma_inner_grad_eq_pullback {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) (γb : ThinVec N → ThinVec N) (βb : ThinVec N → ℝ)
    (sgn : ℝ) {w : ThinVec N → ℝ} {z : ThinVec N} (hz : |z.snd| ≤ r)
    (hsgn : (γb (coordTwistMap γ z)).snd = sgn) (hw : DifferentiableAt ℝ w z) :
    let P := coordTwistMap γ; let Q := coordUntwistMap γ r₀
    ⟪hatGamma γ r₀ r hr.le γb sgn z, ∇ w z⟫_ℝ - hatBeta γ r hr.le βb z =
      ⟪γb (P z), ∇ (w ∘ Q) (P z)⟫_ℝ - βb (P z) := by
  intro P Q; obtain ⟨hclamp, hQPz, hQ_at⟩ := strip_pullback_at hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀ hz
  have hQ_d := hQ_at.differentiableAt (by norm_num)
  have hw_at : DifferentiableAt ℝ w (Q (P z)) := by dsimp only [P, Q]; rwa [hQPz]
  have hhat : hatGamma γ r₀ r hr.le γb sgn z = fderiv ℝ Q (P z) (γb (P z)) := by
    rw [hatGamma_apply, hclamp]; refine thinVec_ext (rowVecToThin_fst _ _) ?_
    rw [rowVecToThin_snd, fderiv_coordUntwistMap_snd hQ_d, hsgn]
  rw [hhat, hatBeta_apply, hclamp, inner_gradient_eq, inner_gradient_eq,
    fderiv_comp (P z) hw_at hQ_d, ContinuousLinearMap.comp_apply]; dsimp only [P, Q]; rw [hQPz]

end PullbackDefinitions

end Papers.arxiv_2604_05578
