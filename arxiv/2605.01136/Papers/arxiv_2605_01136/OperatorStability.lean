module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2605_01136.MatrixNorms
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Operator Stability and Polynomial Graph Filters under Spectral Sparsification

This module formalizes $\varepsilon$-spectral graph sparsifiers, scaled graph Laplacians and
empirical spectral distortion, the telescoping matrix-power and operator-difference bounds
(Lemmas 1–2), polynomial graph-filter stability (Theorem 1), the multilayer polynomial-filter
GNN forward recursion (Equations (2)–(3)), and a concrete non-degenerate 3-node combinatorial
graph-Laplacian spectral-sparsifier witness from Sanjukta Krishnagopal, *Spectral Graph
Sparsification Preserves Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2605.01136».IsSpectralSparsifier`:
  the $\varepsilon$-spectral sparsifier relation
  $(1 - \varepsilon) L \preceq \widetilde{L} \preceq (1 + \varepsilon) L$ with
  $0 < \varepsilon < 1$ in the Loewner positive-semidefinite order.
* `Papers.«arxiv-2605.01136».scaledLaplacian`,
  `Papers.«arxiv-2605.01136».empiricalSpectralDistortion`,
  `Papers.«arxiv-2605.01136».isSpectralSparsifier_of_rayleigh_bounds`:
  scaled graph operator $\bar{L} = L / \|L\|_2$ and empirical spectral distortion
  $\varepsilon_{\mathrm{emp}} = \max\{1 - \lambda_{\min}, \lambda_{\max} - 1\}$.
* `Papers.«arxiv-2605.01136».matrix_pow_sub_pow` and
  `Papers.«arxiv-2605.01136».opNorm_pow_sub_pow_le`:
  the telescoping matrix-power identity (Lemma 1) and power-difference bound.
* `Papers.«arxiv-2605.01136».opNorm_sub_le_of_posSemidef_sandwich` and
  `Papers.«arxiv-2605.01136».opNorm_sub_le_of_isSpectralSparsifier`:
  the spectral operator-difference bound $\|L - \widetilde{L}\|_2 \le \varepsilon B_L$ (Lemma 2).
* `Papers.«arxiv-2605.01136».polyFilter`, `Papers.«arxiv-2605.01136».polyStabilityConst`,
  `Papers.«arxiv-2605.01136».polyNormBound`, and `Papers.«arxiv-2605.01136».poly_filter_stability`:
  polynomial graph filters $p(L)$ and perturbation stability $\|p(L) - p(\widetilde{L})\|_2 \le
  C_p \varepsilon$ (Theorem 1).
* `Papers.«arxiv-2605.01136».gnnHidden` and `Papers.«arxiv-2605.01136».gnnFinal`:
  the multilayer polynomial-filter GNN forward propagation recursion and final node embedding.
* `Papers.«arxiv-2605.01136».syntheticFilterPoly`,
  `Papers.«arxiv-2605.01136».witnessLaplacian`,
  `Papers.«arxiv-2605.01136».witnessLaplacian_eq_lapMatrix_top`, and
  `Papers.«arxiv-2605.01136».witnessSparsifier`:
  the quadratic graph filter $p(x) = 1 - 0.6 x + 0.15 x^2$ and a concrete 3-node weighted
  combinatorial graph Laplacian (identified with `(⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ`) with
  its $(1/4)$-spectral sparsifier.

## Source correspondence

* Section 2.1, Equation (1) (`\label{eq:spectral_sparsifier}`): `IsSpectralSparsifier`,
  `isSpectralSparsifier_iff_matrixOrder`.
* Section 2.1, Equations (2)–(3) (`\label{eq:gnn_forward}`, `\label{eq:sparse_gnn_forward}`):
  `gnnHidden`, `gnnFinal`.
* Section 2.2, Theorem 1 (`\label{thm:poly_stability}`) and Appendix A.2
  (`\label{app:poly_stability}`): `polyFilter`, `polyStabilityConst`, `poly_filter_stability`,
  `poly_filter_stability_deg`.
* Section 3.2 and Appendix B.2–B.3 (`\label{app:impl}`, `\label{app:sparsifier}`):
  `scaledLaplacian`, `syntheticFilterPoly`, `empiricalSpectralDistortion`,
  `isSpectralSparsifier_of_rayleigh_bounds`, `witness_poly_filter_stability`.
* Appendix A.1, Lemma 1 (`\label{lem:telescoping}`): `matrix_pow_sub_pow`,
  `opNorm_pow_sub_pow_le`.
* Appendix A.1, Lemma 2 (`\label{lem:operator_diff}`): `opNorm_sub_le_of_posSemidef_sandwich`,
  `opNorm_sub_le_of_isSpectralSparsifier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### $\varepsilon$-Spectral Sparsifiers, Scaled Laplacians, and Empirical Spectral Distortion -/

/-- A matrix `Ltilde` is an `ε`-spectral sparsifier of `L` if `0 < ε < 1` and
`(1 - ε) • L ≤ Ltilde ≤ (1 + ε) • L` in the Loewner positive-semidefinite order. -/
def IsSpectralSparsifier {V : Type*} (L Ltilde : Matrix V V ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ (Ltilde - (1 - ε) • L).PosSemidef ∧ ((1 + ε) • L - Ltilde).PosSemidef

/-- Definitional expansion of `IsSpectralSparsifier`. -/
theorem isSpectralSparsifier_def {V : Type*} (L Ltilde : Matrix V V ℝ) (ε : ℝ) :
    IsSpectralSparsifier L Ltilde ε =
      (0 < ε ∧ ε < 1 ∧
        (Ltilde - (1 - ε) • L).PosSemidef ∧ ((1 + ε) • L - Ltilde).PosSemidef) := by
  rfl

/-- Characterization of `IsSpectralSparsifier` in terms of `Matrix.PosSemidef`. -/
@[simp, grind =]
theorem isSpectralSparsifier_iff {V : Type*} {L Ltilde : Matrix V V ℝ} {ε : ℝ} :
    IsSpectralSparsifier L Ltilde ε ↔
      0 < ε ∧ ε < 1 ∧
        (Ltilde - (1 - ε) • L).PosSemidef ∧ ((1 + ε) • L - Ltilde).PosSemidef := by
  rfl

open scoped MatrixOrder in
/-- Characterization of `IsSpectralSparsifier` in the Loewner matrix order (`MatrixOrder`). -/
theorem isSpectralSparsifier_iff_matrixOrder {V : Type*} {L Ltilde : Matrix V V ℝ} {ε : ℝ} :
    IsSpectralSparsifier L Ltilde ε ↔
      0 < ε ∧ ε < 1 ∧ (1 - ε) • L ≤ Ltilde ∧ Ltilde ≤ (1 + ε) • L := by
  rfl

namespace IsSpectralSparsifier

variable {V : Type*} {L Ltilde : Matrix V V ℝ} {ε : ℝ}

/-- The sparsification parameter `ε` of a spectral sparsifier is strictly positive. -/
theorem eps_pos (h : IsSpectralSparsifier L Ltilde ε) : 0 < ε := h.1

/-- The sparsification parameter `ε` of a spectral sparsifier is strictly less than `1`. -/
theorem eps_lt_one (h : IsSpectralSparsifier L Ltilde ε) : ε < 1 := h.2.1

/-- The sparsification parameter `ε` of a spectral sparsifier is nonnegative. -/
theorem eps_nonneg (h : IsSpectralSparsifier L Ltilde ε) : 0 ≤ ε := h.1.le

/-- The lower Loewner bound `(1 - ε) • L ≤ Ltilde` as positive semidefiniteness of the
difference. -/
theorem sub_one_sub_smul_posSemidef (h : IsSpectralSparsifier L Ltilde ε) :
    (Ltilde - (1 - ε) • L).PosSemidef := h.2.2.1

/-- The upper Loewner bound `Ltilde ≤ (1 + ε) • L` as positive semidefiniteness of the
difference. -/
theorem one_add_smul_sub_posSemidef (h : IsSpectralSparsifier L Ltilde ε) :
    ((1 + ε) • L - Ltilde).PosSemidef := h.2.2.2

/-- Any `ε`-spectral sparsifier of a positive-semidefinite operator `L` is itself positive
semidefinite. -/
theorem posSemidef_right (hL : L.PosSemidef) (h : IsSpectralSparsifier L Ltilde ε) :
    Ltilde.PosSemidef := by
  have h1 : ((1 - ε) • L).PosSemidef := hL.smul (sub_nonneg.mpr h.eps_lt_one.le)
  simpa only [sub_add_cancel] using h.sub_one_sub_smul_posSemidef.add h1

/-- Any `ε`-spectral sparsifier of a positive-semidefinite operator `L` is symmetric
(Hermitian). -/
theorem isHermitian_right (hL : L.PosSemidef) (h : IsSpectralSparsifier L Ltilde ε) :
    Ltilde.IsHermitian := (h.posSemidef_right hL).isHermitian

/-- For an `ε`-spectral sparsifier of a positive-semidefinite operator `L`, the perturbation
`Ltilde - L` is symmetric (Hermitian). -/
theorem isHermitian_sub (hL : L.PosSemidef) (h : IsSpectralSparsifier L Ltilde ε) :
    (Ltilde - L).IsHermitian := (h.isHermitian_right hL).sub hL.isHermitian

end IsSpectralSparsifier

/-- The scaled graph operator `L̄ = (‖L‖₂)⁻¹ • L` used in the synthetic validation setup
(Section 3.2 and Appendix B.2). -/
def scaledLaplacian {V : Type*} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) : Matrix V V ℝ :=
  (opNorm L)⁻¹ • L

/-- Definitional unfolding of `scaledLaplacian`. -/
theorem scaledLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) :
    scaledLaplacian L = (opNorm L)⁻¹ • L := by
  rfl

/-- For any nonzero matrix `L`, the scaled operator `L / ‖L‖₂` has unit Euclidean operator norm. -/
theorem opNorm_scaledLaplacian_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L ≠ 0) :
    opNorm (scaledLaplacian L) = 1 := by
  have hpos : 0 < opNorm L := opNorm_pos_of_ne_zero hL
  rw [scaledLaplacian_def, opNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Scaling both `L` and its `ε`-spectral sparsifier `Ltilde` by the common positive factor
`(‖L‖₂)⁻¹` preserves the `ε`-spectral sparsifier relation. -/
theorem isSpectralSparsifier_scaled {V : Type*} [Fintype V] [DecidableEq V]
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (hsp : IsSpectralSparsifier L Ltilde ε) :
    IsSpectralSparsifier (scaledLaplacian L) ((opNorm L)⁻¹ • Ltilde) ε := by
  have hinv : 0 ≤ (opNorm L)⁻¹ := inv_nonneg.mpr (opNorm_nonneg L)
  refine ⟨hsp.eps_pos, hsp.eps_lt_one, ?_, ?_⟩
  · have h1 : (opNorm L)⁻¹ • Ltilde - (1 - ε) • scaledLaplacian L =
        (opNorm L)⁻¹ • (Ltilde - (1 - ε) • L) := by
      rw [scaledLaplacian_def, smul_sub, smul_comm]
    rw [h1]
    exact hsp.sub_one_sub_smul_posSemidef.smul hinv
  · have h2 : (1 + ε) • scaledLaplacian L - (opNorm L)⁻¹ • Ltilde =
        (opNorm L)⁻¹ • ((1 + ε) • L - Ltilde) := by
      rw [scaledLaplacian_def, smul_sub, smul_comm]
    rw [h2]
    exact hsp.one_add_smul_sub_posSemidef.smul hinv

/-- The empirical spectral distortion `ε_emp = max(1 - lam_min, lam_max - 1)` associated with
extremal generalized Rayleigh quotients `lam_min` and `lam_max` (Section 3.2 and Appendix B.3). -/
def empiricalSpectralDistortion (lam_min lam_max : ℝ) : ℝ :=
  max (1 - lam_min) (lam_max - 1)

/-- Definitional unfolding of `empiricalSpectralDistortion`. -/
theorem empiricalSpectralDistortion_def (lam_min lam_max : ℝ) :
    empiricalSpectralDistortion lam_min lam_max = max (1 - lam_min) (lam_max - 1) := by
  rfl

/-- Whenever `lam_min ≤ lam_max`, the empirical spectral distortion `ε_emp` is nonnegative. -/
theorem empiricalSpectralDistortion_nonneg {lam_min lam_max : ℝ} (h : lam_min ≤ lam_max) :
    0 ≤ empiricalSpectralDistortion lam_min lam_max := by
  rw [empiricalSpectralDistortion_def]
  by_cases h1 : lam_min ≤ 1
  · exact le_max_of_le_left (sub_nonneg.mpr h1)
  · exact le_max_of_le_right (by linarith)

/-- Connecting empirical spectral distortion on the orthogonal complement of the all-ones vector
to `IsSpectralSparsifier`: if `L, Ltilde` are positive semidefinite Laplacians annihilating the
all-ones vector, `lam_min * (xᵀ L x) ≤ xᵀ Ltilde x ≤ lam_max * (xᵀ L x)` for all `x ⊥ 1`, and
`0 < ε_emp < 1`, then `Ltilde` is an `ε_emp`-spectral sparsifier of `L`. -/
theorem isSpectralSparsifier_of_rayleigh_bounds {V : Type*} [Fintype V] [Nonempty V]
    {L Ltilde : Matrix V V ℝ} {lam_min lam_max : ℝ}
    (hL : L.PosSemidef) (hLtilde : Ltilde.PosSemidef)
    (hL1 : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (hLtilde1 : Ltilde *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hray : ∀ x : V → ℝ, ∑ i : V, x i = 0 →
      lam_min * (x ⬝ᵥ (L *ᵥ x)) ≤ x ⬝ᵥ (Ltilde *ᵥ x) ∧
        x ⬝ᵥ (Ltilde *ᵥ x) ≤ lam_max * (x ⬝ᵥ (L *ᵥ x)))
    (hpos : 0 < empiricalSpectralDistortion lam_min lam_max)
    (hlt : empiricalSpectralDistortion lam_min lam_max < 1) :
    IsSpectralSparsifier L Ltilde (empiricalSpectralDistortion lam_min lam_max) := by
  set ε := empiricalSpectralDistortion lam_min lam_max
  have hlo_lam : 1 - ε ≤ lam_min := by
    have h1 : 1 - lam_min ≤ ε := le_max_left _ _
    linarith
  have hhi_lam : lam_max ≤ 1 + ε := by
    have h2 : lam_max - 1 ≤ ε := le_max_right _ _
    linarith
  have hquad_shift : ∀ (M : Matrix V V ℝ), M.IsHermitian → M *ᵥ (fun _ ↦ (1 : ℝ)) = 0 →
      ∀ (y : V → ℝ) (c : ℝ),
        let x : V → ℝ := fun i ↦ y i - c
        y ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (M *ᵥ x) := by
    intro M hM hM1 y c x
    have hsymm : Mᵀ = M := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    have hy : y = x + c • (fun _ : V ↦ (1 : ℝ)) := by
      ext i; simp [x]
    have hMc : M *ᵥ (c • (fun _ : V ↦ (1 : ℝ))) = 0 := by
      rw [mulVec_smul, hM1, smul_zero]
    have hMx : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm, hM1, dotProduct_zero]
    rw [hy, mulVec_add, hMc, add_zero, add_dotProduct, smul_dotProduct, hMx, smul_zero, add_zero]
  have hquad_bounds : ∀ y : V → ℝ,
      (1 - ε) * (y ⬝ᵥ (L *ᵥ y)) ≤ y ⬝ᵥ (Ltilde *ᵥ y) ∧
        y ⬝ᵥ (Ltilde *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ (L *ᵥ y)) := by
    intro y
    let c : ℝ := (∑ i : V, y i) / (Fintype.card V : ℝ)
    let x : V → ℝ := fun i ↦ y i - c
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hx_sum : ∑ i : V, x i = 0 := by
      simp only [x, c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
      ring
    have hLy : y ⬝ᵥ (L *ᵥ y) = x ⬝ᵥ (L *ᵥ x) := hquad_shift L hL.isHermitian hL1 y c
    have hLty : y ⬝ᵥ (Ltilde *ᵥ y) = x ⬝ᵥ (Ltilde *ᵥ x) :=
      hquad_shift Ltilde hLtilde.isHermitian hLtilde1 y c
    have hLx_nonneg : 0 ≤ x ⬝ᵥ (L *ᵥ x) := by
      simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg x
    obtain ⟨hl, hu⟩ := hray x hx_sum
    rw [hLy, hLty]
    exact ⟨(mul_le_mul_of_nonneg_right hlo_lam hLx_nonneg).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hhi_lam hLx_nonneg)⟩
  have hH_smul : ∀ c : ℝ, (c • L).IsHermitian := fun c ↦ by
    change (c • L)ᴴ = c • L
    rw [Matrix.conjTranspose_smul, star_trivial, hL.isHermitian.eq]
  refine ⟨hpos, hlt, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hLtilde.isHermitian.sub (hH_smul (1 - ε))) fun y ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [(hquad_bounds y).1]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH_smul (1 + ε)).sub hLtilde.isHermitian) fun y ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [(hquad_bounds y).2]

/-! ### Auxiliary Bounds: Telescoping Matrix Powers (Lemma 1) and Operator Difference (Lemma 2) -/

/-- Telescoping identity for matrix powers (Appendix A.1, Lemma 1):
`A ^ r - B ^ r = ∑ j ∈ Finset.range r, A ^ (r - 1 - j) * (A - B) * B ^ j`. -/
theorem matrix_pow_sub_pow {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) (r : ℕ) :
    A ^ r - B ^ r = ∑ j ∈ Finset.range r, A ^ (r - 1 - j) * (A - B) * B ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hlast : A ^ (r + 1 - 1 - r) * (A - B) * B ^ r = (A - B) * B ^ r := by simp
    have hsum :
        ∑ j ∈ Finset.range r, A ^ (r + 1 - 1 - j) * (A - B) * B ^ j =
          A * ∑ j ∈ Finset.range r, A ^ (r - 1 - j) * (A - B) * B ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < r := Finset.mem_range.mp hj
      have hexp : r + 1 - 1 - j = (r - 1 - j) + 1 := by omega
      simp only [hexp, pow_succ', Matrix.mul_assoc]
    rw [hlast, hsum, ← ih]
    calc
      A ^ (r + 1) - B ^ (r + 1)
        = A * A ^ r - A * B ^ r + (A * B ^ r - B * B ^ r) := by
          rw [pow_succ', pow_succ']; abel
      _ = A * (A ^ r - B ^ r) + (A - B) * B ^ r := by
          rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Operator-norm bound for the difference of `r`-th matrix powers under a common operator-norm
bound `B_L`: `‖A^r - B^r‖₂ ≤ r B_L^{r-1} ‖A - B‖₂`. -/
theorem opNorm_pow_sub_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} {B_L : ℝ} (hA : opNorm A ≤ B_L) (hB : opNorm B ≤ B_L)
    (r : ℕ) :
    opNorm (A ^ r - B ^ r) ≤ (r : ℝ) * B_L ^ (r - 1) * opNorm (A - B) := by
  have hBL : 0 ≤ B_L := (opNorm_nonneg A).trans hA
  rw [matrix_pow_sub_pow A B r]
  refine (opNorm_sum_le (Finset.range r) _).trans ?_
  calc
    ∑ j ∈ Finset.range r, opNorm (A ^ (r - 1 - j) * (A - B) * B ^ j)
      ≤ ∑ _j ∈ Finset.range r, B_L ^ (r - 1) * opNorm (A - B) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j < r := Finset.mem_range.mp hj
        have h1 : opNorm (A ^ (r - 1 - j)) ≤ B_L ^ (r - 1 - j) :=
          (opNorm_pow_le A (r - 1 - j)).trans (pow_le_pow_left₀ (opNorm_nonneg A) hA _)
        have h2 : opNorm (B ^ j) ≤ B_L ^ j :=
          (opNorm_pow_le B j).trans (pow_le_pow_left₀ (opNorm_nonneg B) hB _)
        calc
          opNorm (A ^ (r - 1 - j) * (A - B) * B ^ j)
            ≤ opNorm (A ^ (r - 1 - j) * (A - B)) * opNorm (B ^ j) :=
              opNorm_mul_le _ _
          _ ≤ (opNorm (A ^ (r - 1 - j)) * opNorm (A - B)) * opNorm (B ^ j) :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
          _ ≤ (B_L ^ (r - 1 - j) * opNorm (A - B)) * B_L ^ j := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right h1 (opNorm_nonneg _)) h2 (opNorm_nonneg _)
                (mul_nonneg (pow_nonneg hBL _) (opNorm_nonneg _))
          _ = (B_L ^ (r - 1 - j) * B_L ^ j) * opNorm (A - B) := by ring
          _ = B_L ^ (r - 1) * opNorm (A - B) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ = (r : ℝ) * B_L ^ (r - 1) * opNorm (A - B) := by
        simp [mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- If `(1 - ε) • L ≤ Ltilde ≤ (1 + ε) • L` in the positive-semidefinite order for a
positive-semidefinite operator `L` with `‖L‖₂ ≤ B_L` and `0 ≤ ε`, then
`‖L - Ltilde‖₂ ≤ ε B_L` (Appendix A.1, Lemma 2). -/
theorem opNorm_sub_le_of_posSemidef_sandwich {V : Type*} [Fintype V] [DecidableEq V]
    {L Ltilde : Matrix V V ℝ} {ε B_L : ℝ} (hL : L.PosSemidef) (hε : 0 ≤ ε)
    (hlo : (Ltilde - (1 - ε) • L).PosSemidef) (hhi : ((1 + ε) • L - Ltilde).PosSemidef)
    (hBL : opNorm L ≤ B_L) :
    opNorm (L - Ltilde) ≤ ε * B_L := by
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  let D : Matrix V V ℝ := Ltilde - L
  have hD_lo : Ltilde - (1 - ε) • L = D + ε • L := by
    dsimp only [D]
    rw [sub_smul, one_smul]
    abel
  have hD_hi : (1 + ε) • L - Ltilde = ε • L - D := by
    dsimp only [D]
    rw [add_smul, one_smul]
    abel
  have hD : D.IsHermitian := by
    have h1 : (D + ε • L).IsHermitian := hD_lo ▸ hlo.isHermitian
    have h2 : (ε • L).IsHermitian := (hL.smul hε).isHermitian
    simpa only [add_sub_cancel_right] using h1.sub h2
  rw [opNorm_sub_comm L Ltilde, opNorm_def]
  change ‖D‖ ≤ ε * B_L
  rw [hD.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε hBL_nonneg)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  let v : EuclideanSpace ℝ V := hD.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hD.eigenvectorBasis.norm_eq_one i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hinner : ⟪v, v⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hinner
  have hDv : v.ofLp ⬝ᵥ (D *ᵥ v.ofLp) = hD.eigenvalues i := by
    rw [hD.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hLv_le : v.ofLp ⬝ᵥ (L *ᵥ v.ofLp) ≤ B_L := by
    have hinner : v.ofLp ⬝ᵥ (L *ᵥ v.ofLp) = ⟪v, toEuclideanCLM (𝕜 := ℝ) L v⟫_ℝ :=
      (Matrix.inner_toEuclideanCLM L v v).symm
    rw [hinner]
    calc
      ⟪v, toEuclideanCLM (𝕜 := ℝ) L v⟫_ℝ
        ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) L v‖ := real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖toEuclideanCLM (𝕜 := ℝ) L‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ = opNorm L := by
        rw [hv_norm, one_mul, mul_one, Matrix.l2_opNorm_toEuclideanCLM, opNorm_def]
      _ ≤ B_L := hBL
  have hlo_v : -(ε * (v.ofLp ⬝ᵥ (L *ᵥ v.ofLp))) ≤ hD.eigenvalues i := by
    have h0 := (hD_lo ▸ hlo).dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hDv] at h0
    linarith
  have hhi_v : hD.eigenvalues i ≤ ε * (v.ofLp ⬝ᵥ (L *ᵥ v.ofLp)) := by
    have h0 := (hD_hi ▸ hhi).dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hDv] at h0
    linarith
  exact (abs_le.mpr ⟨hlo_v, hhi_v⟩).trans (mul_le_mul_of_nonneg_left hLv_le hε)

/-- Operator-norm difference bound for an `ε`-spectral sparsifier (Appendix A.1, Lemma 2):
if `L` is positive semidefinite, `Ltilde` is an `ε`-spectral sparsifier of `L`, and
`‖L‖₂ ≤ B_L`, then `‖L - Ltilde‖₂ ≤ ε B_L`. -/
theorem opNorm_sub_le_of_isSpectralSparsifier {V : Type*} [Fintype V] [DecidableEq V]
    {L Ltilde : Matrix V V ℝ} {ε B_L : ℝ} (hL : L.PosSemidef)
    (hsp : IsSpectralSparsifier L Ltilde ε) (hBL : opNorm L ≤ B_L) :
    opNorm (L - Ltilde) ≤ ε * B_L :=
  opNorm_sub_le_of_posSemidef_sandwich hL hsp.eps_nonneg
    hsp.sub_one_sub_smul_posSemidef hsp.one_add_smul_sub_posSemidef hBL

/-! ### Polynomial Graph Filters and Operator Stability (Theorem 1) -/

/-- The polynomial graph filter `p(L) = ∑_{r=0}^d a_r L^r` associated with a real polynomial `p`
and a square graph operator `L`. -/
def polyFilter {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L : Matrix V V ℝ) : Matrix V V ℝ :=
  Polynomial.aeval L p

/-- Definitional unfolding of `polyFilter` as `Polynomial.aeval L p`. -/
theorem polyFilter_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L : Matrix V V ℝ) :
    polyFilter p L = Polynomial.aeval L p := by
  rfl

/-- Explicit sum expansion of `polyFilter p L` over `Finset.range (p.natDegree + 1)`. -/
theorem polyFilter_eq_sum_range {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L : Matrix V V ℝ) :
    polyFilter p L = ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r • L ^ r := by
  rw [polyFilter_def, Polynomial.aeval_eq_sum_range]

/-- Explicit sum expansion of `polyFilter p L` up to any degree bound `d` with `p.natDegree ≤ d`. -/
theorem polyFilter_eq_sum_range_of_natDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L : Matrix V V ℝ) {d : ℕ} (hd : p.natDegree ≤ d) :
    polyFilter p L = ∑ r ∈ Finset.range (d + 1), p.coeff r • L ^ r := by
  rw [polyFilter_def, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]

/-- Transposition commutes with polynomial filtering: `(p(L))ᵀ = p(Lᵀ)`. -/
@[simp, grind =]
theorem polyFilter_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L : Matrix V V ℝ) :
    (polyFilter p L)ᵀ = polyFilter p Lᵀ := by
  rw [polyFilter_eq_sum_range, polyFilter_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

/-- If `L` is symmetric (Hermitian), then `p(L)` is symmetric: `(p(L))ᵀ = p(L)`. -/
theorem polyFilter_transpose_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    (polyFilter p L)ᵀ = polyFilter p L := by
  have hsymm : Lᵀ = L := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hL
  rw [polyFilter_transpose, hsymm]

/-- The polynomial filter stability constant `C_p = ∑_{r=1}^{\mathrm{deg}(p)} |a_r| r B_L^r`. -/
def polyStabilityConst (p : Polynomial ℝ) (B_L : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 p.natDegree, |p.coeff r| * (r : ℝ) * B_L ^ r

/-- The polynomial filter stability constant truncated at an explicit degree upper bound `d`:
`C_{p, d} = ∑_{r=1}^d |a_r| r B_L^r`. -/
def polyStabilityConstDeg (p : Polynomial ℝ) (d : ℕ) (B_L : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 d, |p.coeff r| * (r : ℝ) * B_L ^ r

/-- When `p.natDegree ≤ d`, the degree-`d` stability constant agrees with `polyStabilityConst`. -/
theorem polyStabilityConstDeg_eq_of_natDegree_le (p : Polynomial ℝ) {d : ℕ}
    (hd : p.natDegree ≤ d) (B_L : ℝ) :
    polyStabilityConstDeg p d B_L = polyStabilityConst p B_L := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hd) fun r hr hnot ↦ ?_
  have hgt : p.natDegree < r := by
    rw [Finset.mem_Icc] at hr hnot
    omega
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- The polynomial stability constant `C_p` is nonnegative whenever `0 ≤ B_L`. -/
theorem polyStabilityConst_nonneg (p : Polynomial ℝ) {B_L : ℝ} (hBL : 0 ≤ B_L) :
    0 ≤ polyStabilityConst p B_L :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hBL _)

/-- The polynomial operator-norm upper bound `M_p = ∑_{r=0}^{\mathrm{deg}(p)} |a_r| B_L^r`. -/
def polyNormBound (p : Polynomial ℝ) (B_L : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (p.natDegree + 1), |p.coeff r| * B_L ^ r

/-- Definitional unfolding of `polyNormBound`. -/
theorem polyNormBound_def (p : Polynomial ℝ) (B_L : ℝ) :
    polyNormBound p B_L = ∑ r ∈ Finset.range (p.natDegree + 1), |p.coeff r| * B_L ^ r := by
  rfl

/-- The polynomial operator-norm bound `M_p` is nonnegative whenever `0 ≤ B_L`. -/
theorem polyNormBound_nonneg (p : Polynomial ℝ) {B_L : ℝ} (hBL : 0 ≤ B_L) :
    0 ≤ polyNormBound p B_L :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hBL _)

/-- If `‖L‖₂ ≤ B_L`, then the polynomial filter `p(L)` satisfies
`‖p(L)‖₂ ≤ ∑_{r=0}^{\mathrm{deg}(p)} |a_r| B_L^r`. -/
theorem opNorm_polyFilter_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) {L : Matrix V V ℝ} {B_L : ℝ} (hBL : opNorm L ≤ B_L) :
    opNorm (polyFilter p L) ≤ polyNormBound p B_L := by
  rw [polyFilter_eq_sum_range, polyNormBound]
  refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [opNorm_smul]
  exact mul_le_mul_of_nonneg_left
    ((opNorm_pow_le L r).trans (pow_le_pow_left₀ (opNorm_nonneg L) hBL r)) (abs_nonneg _)

/-- Difference of polynomial filters expressed over `Finset.Icc 1 d` when `p.natDegree ≤ d`
(the constant `r = 0` term cancels). -/
theorem polyFilter_sub_polyFilter_eq_sum_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) (L Ltilde : Matrix V V ℝ) {d : ℕ} (hd : p.natDegree ≤ d) :
    polyFilter p L - polyFilter p Ltilde =
      ∑ r ∈ Finset.Icc 1 d, p.coeff r • (L ^ r - Ltilde ^ r) := by
  rw [polyFilter_eq_sum_range_of_natDegree_le p L hd,
    polyFilter_eq_sum_range_of_natDegree_le p Ltilde hd, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, sub_self, smul_zero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h; omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Polynomial filter stability up to degree `d` (Section 2.2, Theorem 1):
if `p.natDegree ≤ d`, `L` is positive semidefinite, `Ltilde` is an `ε`-spectral sparsifier of `L`,
and `‖L‖₂, ‖Ltilde‖₂ ≤ B_L`, then
`‖p(L) - p(Ltilde)‖₂ ≤ (∑_{r=1}^d |a_r| r B_L^r) ε`. -/
theorem poly_filter_stability_deg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree ≤ d)
    {L Ltilde : Matrix V V ℝ} {ε B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) :
    opNorm (polyFilter p L - polyFilter p Ltilde) ≤ polyStabilityConstDeg p d B_L * ε := by
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  have hdiff : opNorm (L - Ltilde) ≤ ε * B_L :=
    opNorm_sub_le_of_isSpectralSparsifier hL hsp hBL
  rw [polyFilter_sub_polyFilter_eq_sum_Icc p L Ltilde hd, polyStabilityConstDeg, Finset.sum_mul]
  refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [opNorm_smul]
  have hpow : opNorm (L ^ r - Ltilde ^ r) ≤ (r : ℝ) * B_L ^ r * ε := by
    calc
      opNorm (L ^ r - Ltilde ^ r)
        ≤ (r : ℝ) * B_L ^ (r - 1) * opNorm (L - Ltilde) :=
          opNorm_pow_sub_pow_le hBL hBLtilde r
      _ ≤ (r : ℝ) * B_L ^ (r - 1) * (ε * B_L) :=
          mul_le_mul_of_nonneg_left hdiff
            (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hBL_nonneg _))
      _ = (r : ℝ) * (B_L ^ (r - 1) * B_L) * ε := by ring
      _ = (r : ℝ) * B_L ^ r * ε := by rw [← pow_succ, Nat.sub_add_cancel hr1]
  calc
    |p.coeff r| * opNorm (L ^ r - Ltilde ^ r)
      ≤ |p.coeff r| * ((r : ℝ) * B_L ^ r * ε) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = |p.coeff r| * (r : ℝ) * B_L ^ r * ε := by ring

/-- Polynomial filter stability (Section 2.2, Theorem 1):
if `L` is positive semidefinite, `Ltilde` is an `ε`-spectral sparsifier of `L`, and
`‖L‖₂, ‖Ltilde‖₂ ≤ B_L`, then
`‖p(L) - p(Ltilde)‖₂ ≤ C_p ε` where `C_p = ∑_{r=1}^{\mathrm{deg}(p)} |a_r| r B_L^r`. -/
theorem poly_filter_stability {V : Type*} [Fintype V] [DecidableEq V]
    (p : Polynomial ℝ) {L Ltilde : Matrix V V ℝ} {ε B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) :
    opNorm (polyFilter p L - polyFilter p Ltilde) ≤ polyStabilityConst p B_L * ε := by
  simpa only [polyStabilityConstDeg_eq_of_natDegree_le p le_rfl B_L] using
    poly_filter_stability_deg p le_rfl hL hsp hBL hBLtilde

/-! ### Multilayer Polynomial-Filter GNN Architecture -/

/-- Hidden representation at layer `k` of a multilayer polynomial-filter graph neural network:
`H^{(0)} = X` and `H^{(k+1)} = σ_k(p_k(L) H^{(k)} W_k)` (Section 2.1, Equations (2)–(3)). -/
def gnnHidden {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) :
    ∀ k : ℕ, Matrix V (Fin (d k)) ℝ
  | 0 => X
  | k + 1 => (polyFilter (p k) L * gnnHidden d p σ W L X k * W k).map (σ k)

/-- At layer `0`, the GNN hidden representation equals the input feature matrix `X`. -/
@[simp, grind =]
theorem gnnHidden_zero {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) :
    gnnHidden d p σ W L X 0 = X := by
  rfl

/-- At layer `k + 1`, the GNN hidden representation applies the entrywise nonlinearity `σ k` to
`p_k(L) H^{(k)} W_k`. -/
@[simp, grind =]
theorem gnnHidden_succ {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (k : ℕ) :
    gnnHidden d p σ W L X (k + 1) =
      (polyFilter (p k) L * gnnHidden d p σ W L X k * W k).map (σ k) := by
  rfl

/-- The final node-embedding matrix `Z = H^{(K)}` of a `K`-layer polynomial-filter GNN. -/
def gnnFinal {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ)
    (K : ℕ) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) :
    Matrix V (Fin (d K)) ℝ :=
  gnnHidden d p σ W L X K

/-- Definitional unfolding of `gnnFinal` as `gnnHidden` at depth `K`. -/
theorem gnnFinal_def {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ)
    (K : ℕ) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) :
    gnnFinal d p σ W K L X = gnnHidden d p σ W L X K := by
  rfl

/-! ### Synthetic Quadratic Filter and Concrete 3-Node Graph Laplacian Witness -/

/-- The quadratic polynomial graph filter `p(x) = 1 - (3/5) x + (3/20) x^2 = 1 - 0.6 x + 0.15 x^2`
used in the paper's controlled synthetic validation experiments (Section 3.2 and Appendix B.2). -/
def syntheticFilterPoly : Polynomial ℝ :=
  1 - (3 / 5 : ℝ) • Polynomial.X + (3 / 20 : ℝ) • Polynomial.X ^ 2

/-- Definitional unfolding of `syntheticFilterPoly`. -/
theorem syntheticFilterPoly_def :
    syntheticFilterPoly = 1 - (3 / 5 : ℝ) • Polynomial.X + (3 / 20 : ℝ) • Polynomial.X ^ 2 := by
  rfl

/-- Evaluation of `syntheticFilterPoly` on a square matrix `L` gives
`1 - (3/5) • L + (3/20) • L^2`. -/
theorem polyFilter_syntheticFilterPoly {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) :
    polyFilter syntheticFilterPoly L = 1 - (3 / 5 : ℝ) • L + (3 / 20 : ℝ) • L ^ 2 := by
  simp [polyFilter, syntheticFilterPoly]

/-- Rank-one single-edge combinatorial Laplacian `(e_u - e_v)(e_u - e_v)ᵀ` on `Fin 3`. -/
def edgeLaplacian (u v : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (Pi.single u 1 - Pi.single v 1) (Pi.single u 1 - Pi.single v 1)

/-- Definitional unfolding of `edgeLaplacian`. -/
theorem edgeLaplacian_def (u v : Fin 3) :
    edgeLaplacian u v =
      Matrix.vecMulVec (Pi.single u 1 - Pi.single v 1) (Pi.single u 1 - Pi.single v 1) := by
  rfl

/-- Every single-edge Laplacian is positive semidefinite. -/
theorem edgeLaplacian_posSemidef (u v : Fin 3) : (edgeLaplacian u v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [edgeLaplacian, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hquad : x ⬝ᵥ (edgeLaplacian u v *ᵥ x) = (x u - x v) ^ 2 := by
      simp only [edgeLaplacian, Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
        dotProduct_sub, sub_dotProduct, dotProduct_single, single_dotProduct, mul_one, one_mul]
      ring
    simpa only [star_trivial, hquad] using sq_nonneg (x u - x v)

/-- Every single-edge Laplacian annihilates the constant all-ones vector. -/
theorem edgeLaplacian_mulVec_one (u v : Fin 3) :
    edgeLaplacian u v *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  ext i
  simp [edgeLaplacian, Matrix.vecMulVec_mulVec, sub_dotProduct, single_dotProduct]

/-- Combinatorial graph Laplacian of the 3-node complete graph `K_3` with unit edge weights:
`L = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]`. -/
def witnessLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  edgeLaplacian 0 1 + edgeLaplacian 1 2 + edgeLaplacian 0 2

/-- Definitional unfolding of `witnessLaplacian`. -/
theorem witnessLaplacian_def :
    witnessLaplacian = edgeLaplacian 0 1 + edgeLaplacian 1 2 + edgeLaplacian 0 2 := by
  rfl

/-- Explicit matrix entries of `witnessLaplacian`. -/
theorem witnessLaplacian_eq :
    witnessLaplacian =
      Matrix.of ![![(2 : ℝ), -1, -1], ![-1, 2, -1], ![-1, -1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessLaplacian, edgeLaplacian, Matrix.vecMulVec_apply] <;>
    norm_num

/-- `witnessLaplacian` equals the combinatorial Laplacian `(⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ`
from Mathlib. -/
theorem witnessLaplacian_eq_lapMatrix_top :
    witnessLaplacian = (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessLaplacian, edgeLaplacian, Matrix.vecMulVec_apply,
      SimpleGraph.lapMatrix_top, Matrix.ofNat_apply] <;>
    norm_num

/-- Weighted 3-node graph Laplacian obtained by reweighting the edges of `K_3` to `(5/4, 3/4, 1)`,
yielding a genuine `(1/4)`-spectral sparsifier of `witnessLaplacian`. -/
def witnessSparsifier : Matrix (Fin 3) (Fin 3) ℝ :=
  (5 / 4 : ℝ) • edgeLaplacian 0 1 + (3 / 4 : ℝ) • edgeLaplacian 1 2 + edgeLaplacian 0 2

/-- Definitional unfolding of `witnessSparsifier`. -/
theorem witnessSparsifier_def :
    witnessSparsifier =
      (5 / 4 : ℝ) • edgeLaplacian 0 1 + (3 / 4 : ℝ) • edgeLaplacian 1 2 + edgeLaplacian 0 2 := by
  rfl

/-- Explicit matrix entries of `witnessSparsifier`. -/
theorem witnessSparsifier_eq :
    witnessSparsifier =
      Matrix.of ![![(9 / 4 : ℝ), -(5 / 4), -1], ![-(5 / 4), 2, -(3 / 4)], ![-1, -(3 / 4),
        7 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessSparsifier, edgeLaplacian, Matrix.vecMulVec_apply] <;>
    norm_num

/-- `witnessLaplacian` annihilates the all-ones vector (zero row sums). -/
theorem witnessLaplacian_mulVec_one :
    witnessLaplacian *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  simp [witnessLaplacian, add_mulVec, edgeLaplacian_mulVec_one]

/-- `witnessSparsifier` annihilates the all-ones vector (zero row sums). -/
theorem witnessSparsifier_mulVec_one :
    witnessSparsifier *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  simp [witnessSparsifier, add_mulVec, smul_mulVec, edgeLaplacian_mulVec_one]

/-- The witness graph Laplacian and its weighted spectral sparsifier are distinct matrices. -/
theorem witnessLaplacian_ne_witnessSparsifier :
    witnessLaplacian ≠ witnessSparsifier := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessLaplacian, witnessSparsifier, edgeLaplacian, Matrix.vecMulVec_apply] at h01
  norm_num at h01

/-- The witness graph Laplacian `witnessLaplacian` is positive semidefinite. -/
theorem witnessLaplacian_posSemidef : witnessLaplacian.PosSemidef :=
  ((edgeLaplacian_posSemidef 0 1).add (edgeLaplacian_posSemidef 1 2)).add
    (edgeLaplacian_posSemidef 0 2)

/-- `witnessSparsifier` is a `(1/4)`-spectral sparsifier of `witnessLaplacian`. -/
theorem witness_isSpectralSparsifier :
    IsSpectralSparsifier witnessLaplacian witnessSparsifier (1 / 4 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hlo : witnessSparsifier - (1 - (1 / 4 : ℝ)) • witnessLaplacian =
        (1 / 2 : ℝ) • edgeLaplacian 0 1 + (1 / 4 : ℝ) • edgeLaplacian 0 2 := by
      ext i j
      simp [witnessLaplacian, witnessSparsifier]
      ring
    rw [hlo]
    exact ((edgeLaplacian_posSemidef 0 1).smul (by norm_num)).add
      ((edgeLaplacian_posSemidef 0 2).smul (by norm_num))
  · have hhi : (1 + (1 / 4 : ℝ)) • witnessLaplacian - witnessSparsifier =
        (1 / 2 : ℝ) • edgeLaplacian 1 2 + (1 / 4 : ℝ) • edgeLaplacian 0 2 := by
      ext i j
      simp [witnessLaplacian, witnessSparsifier]
      ring
    rw [hhi]
    exact ((edgeLaplacian_posSemidef 1 2).smul (by norm_num)).add
      ((edgeLaplacian_posSemidef 0 2).smul (by norm_num))

/-- The Euclidean operator norm of `witnessLaplacian` is at most `5`. -/
theorem opNorm_witnessLaplacian_le : opNorm witnessLaplacian ≤ 5 := by
  refine (opNorm_le_frobNorm witnessLaplacian).trans ?_
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
  rw [frobNorm_sq_eq_sum]
  simp [Fin.sum_univ_three, witnessLaplacian, edgeLaplacian, Matrix.vecMulVec_apply]
  norm_num

/-- The Euclidean operator norm of `witnessSparsifier` is at most `5`. -/
theorem opNorm_witnessSparsifier_le : opNorm witnessSparsifier ≤ 5 := by
  refine (opNorm_le_frobNorm witnessSparsifier).trans ?_
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
  rw [frobNorm_sq_eq_sum]
  simp [Fin.sum_univ_three, witnessSparsifier, edgeLaplacian, Matrix.vecMulVec_apply]
  norm_num

/-- Non-vacuous instantiation of `poly_filter_stability` on the 3-node combinatorial graph
Laplacian witness pair and `syntheticFilterPoly`. -/
theorem witness_poly_filter_stability :
    opNorm (polyFilter syntheticFilterPoly witnessLaplacian -
        polyFilter syntheticFilterPoly witnessSparsifier) ≤
      polyStabilityConst syntheticFilterPoly 5 * (1 / 4 : ℝ) :=
  poly_filter_stability syntheticFilterPoly witnessLaplacian_posSemidef
    witness_isSpectralSparsifier opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le

end Papers.arxiv_2605_01136
