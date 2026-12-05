module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_05065.VariationalTheory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Minimal Sharpness, SGD Solutions, and Theorem 1 for Deep Linear Networks

Building on the variational theory in `Papers.arxiv-2602.05065.VariationalTheory`, this module
formalizes Lemma 3, Lemma 4, and Theorem 1 of Xu, Beneventano, Chuang, and Ziyin, *Does SGD Seek
Flatness or Sharpness? An Exactly Solvable Model* (`arXiv:2602.05065v1`), under standard Lean
axioms:

- **Lemma 3** (`lemma_min_sharpness_ge`, `lemma_min_sharpness_achieved`,
  `lemma_min_sharpness_eq_iff`): lower bound, explicit construction, and full cut-factorization
  characterization of minimal sharpness.
- **Lemma 4** (`lemma_deep_linear_fluctuation_ge`, `lemma_deep_linear_achieved`,
  `lemma_deep_linear_characterization`, `lemma_deep_linear_eq_weights_of_bottleneck`): exact
  solution of the minimal-fluctuation problem proved from first principles, together with the
  nullspace non-uniqueness erratum witness for over-parameterized hidden widths
  (`lemma_deep_linear_nullspace_nonunique`).
- **Theorem 1** (`popLinearNetLoss`, `linearNetLoss_second_deriv_trace_layer`,
  `linearNet_hessian_trace_eq_sharpness`, `theorem_main_sharpness`,
  `theorem_main_hessian_spectrum_invariant`, `theorem_main_min_sharpness`,
  `minSharpnessFormula_le_sgdSharpnessFormula`): Hessian trace identity, closed-form SGD sharpness,
  Hessian spectrum invariance across all minimal-fluctuation global minima, and global minimal
  sharpness.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Theorem 1 (`main.tex:318-334`, proof `main.tex:623-670`), Lemma 3 (`main.tex:673-762`),
  and Lemma 4 (`main.tex:829-844`).

## Formalization Notes

- **Lemma 4 over-parameterized non-uniqueness** (`lemma_deep_linear_nullspace_nonunique`):
  Lemma 4 (`main.tex:831-843`) writes `W_i = U_i Σ_i U_{i-1}ᵀ` for all minimizers of gradient
  fluctuation when hidden widths satisfy `dims m > r`; when `D = 3` and `dims 1, dims 2 > r`,
  adding a rank-1 nullspace perturbation `α • N` (`α ≠ 0`) to `W₁` preserves `networkMap`,
  `linearNetFluctuation`, `linearNetSharpness`, and `hessianQuadForm` identically while leaving the
  product representation `sgdSolutionWeights`. Exact individual-weight uniqueness holds when
  `dims m = r` (`lemma_deep_linear_eq_weights_of_bottleneck`), while suffix/prefix products remain
  unique at every width `≥ r` (`lemma_deep_linear_characterization`).
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Section 4: Lemma 3 (Minimal Sharpness) -/

/-- Lemma 3 (lower bound, `main.tex:673-715`): for any `D ≥ 2` and `networkMap W = V`,
`minSharpnessFormula D V Sx ≤ linearNetSharpness W Sx`. -/
theorem lemma_min_sharpness_ge {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosSemidef) (hSx_tr : 0 < Sx.trace) (hdims : 0 < dims D)
    (hW : networkMap W = V) :
    minSharpnessFormula D V Sx ≤ linearNetSharpness W Sx := by
  rw [minSharpnessFormula_def, ← weightedTraceSum_transformBoundaryWeights_sharpness hD W hSx]
  have hnet : networkMap (transformBoundaryWeights hD 1 (CFC.sqrt Sx) W) = V * CFC.sqrt Sx := by
    rw [networkMap_transformBoundaryWeights, hW, Matrix.one_mul]
  rw [← hnet]
  exact weightedTraceSum_ge hD _ (Nat.cast_pos.mpr hdims) hSx_tr

/-- Lemma 3 (achieving weights, `main.tex:686-694`): `minSharpnessWeights` achieves
`networkMap = V` and exact minimal sharpness `minSharpnessFormula D V Sx`. -/
theorem lemma_min_sharpness_achieved {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    {U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ}
    (hSx : Sx.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : V * CFC.sqrt Sx = L * Matrix.diagonal σ * R)
    (hU : ∀ m, 1 ≤ m → m < D → (U m)ᵀ * U m = 1) :
    networkMap (minSharpnessWeights hD Sx L σ R U) = V ∧
      linearNetSharpness (minSharpnessWeights hD Sx L σ R U) Sx = minSharpnessFormula D V Sx := by
  have hdD : 0 < dims D := pos_of_orthonormal_cols hL
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  obtain ⟨hnet_bal, hsum_bal⟩ :=
    balancedWeights_achieves_min hD (Nat.cast_pos.mpr hdD) hSx_tr hL hR hσ hU
  refine ⟨?_, ?_⟩
  · rw [minSharpnessWeights_def, networkMap_transformBoundaryWeights, Matrix.one_mul, hnet_bal,
      ← hSVD, Matrix.mul_assoc, posDef_sqrt_mul_inv hSx, Matrix.mul_one]
  · rw [← weightedTraceSum_transformBoundaryWeights_sharpness hD _ hSx.posSemidef,
      minSharpnessWeights_def,
      transformBoundaryWeights_inv_cancel hD (Matrix.one_mul 1) (posDef_sqrt_inv_mul hSx),
      hsum_bal, minSharpnessFormula_def, nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD]

/-- Lemma 3 (exact equality characterization): characterizes every interior suffix and prefix
product of any minimal-sharpness solution (`networkMap W = V`). -/
theorem lemma_min_sharpness_eq_iff {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : V * CFC.sqrt Sx = L * Matrix.diagonal σ * R) (hW : networkMap W = V) :
    linearNetSharpness W Sx = minSharpnessFormula D V Sx ↔
      ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmD : m < D),
        ∃ U : Matrix (Fin (dims m)) (Fin r) ℝ, Uᵀ * U = 1 ∧
          suffixProdAux W m (Nat.le_of_lt hmD) =
            (balancedScale D (∑ i : Fin r, σ i) (dims D : ℝ) Sx.trace m) ^ (-(1 / 2 : ℝ)) •
              (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) ∧
          prefixProdAux W m (Nat.le_of_lt hmD) =
            (balancedScale D (∑ i : Fin r, σ i) (dims D : ℝ) Sx.trace m) ^ ((1 / 2 : ℝ)) •
              (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R * (CFC.sqrt Sx)⁻¹) := by
  have hdD : 0 < dims D := pos_of_orthonormal_cols hL
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  rw [← weightedTraceSum_transformBoundaryWeights_sharpness hD W hSx.posSemidef,
    minSharpnessFormula_def, nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD]
  have hnet : networkMap (transformBoundaryWeights hD 1 (CFC.sqrt Sx) W) =
      L * Matrix.diagonal σ * R := by
    rw [networkMap_transformBoundaryWeights, Matrix.one_mul, hW, hSVD]
  rw [weightedTraceSum_eq_iff hD (Nat.cast_pos.mpr hdD) hSx_tr hL hR hσ hnet]
  refine forall₃_congr fun m hm1 hmD ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  rw [suffixProdAux_transformBoundaryWeights hD 1 (CFC.sqrt Sx) W m hm1 hmD, Matrix.one_mul,
    prefixProdAux_transformBoundaryWeights hD 1 (CFC.sqrt Sx) W m hm1 hmD]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc prefixProdAux W m (Nat.le_of_lt hmD)
        = (prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹ := by
            rw [Matrix.mul_assoc, posDef_sqrt_mul_inv hSx, Matrix.mul_one]
      _ = _ := by rw [h, Matrix.smul_mul]
  · rw [h, Matrix.smul_mul, Matrix.mul_assoc, posDef_sqrt_inv_mul hSx, Matrix.mul_one]

/-! ### Section 5: Orthonormal frames, Lemma 4, and nullspace non-uniqueness -/

private def stdFrame (d r : ℕ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private lemma stdFrame_transpose_mul_self {d r : ℕ} (hr : r ≤ d) :
    (stdFrame d r)ᵀ * stdFrame d r = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stdFrame, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨j₁.val, by omega⟩]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · have hv : j₁.val ≠ j₂.val := fun hv ↦ h (Fin.ext hv)
      simp [hv, Matrix.one_apply_ne h]
  · intro k _ hne
    have hv : k.val ≠ j₁.val := fun hv ↦ hne (Fin.ext hv)
    simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_orthogonal_extension {d r : ℕ} (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    ∃ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ O * stdFrame d r = U := by
  let s : Set (Fin d) := {k | k.val < r}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦
    if h : k.val < r then WithLp.toLp 2 (fun i ↦ U i ⟨k.val, h⟩) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a.val < r := ha
    have hb' : b.val < r := hb
    simp only [Set.domRestrict_apply, v, ha', hb', ↓reduceDIte, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    have hdot : (∑ i : Fin d, U i ⟨b.val, hb'⟩ * U i ⟨a.val, ha'⟩) =
        (Uᵀ * U) ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hdot, hU]
    by_cases hab : (⟨a, ha⟩ : s) = ⟨b, hb⟩
    · have heq : a = b := congrArg Subtype.val hab
      subst heq; simp [hab]
    · have hne : (⟨a.val, ha'⟩ : Fin r) ≠ ⟨b.val, hb'⟩ := fun h ↦
        have hv : a.val = b.val := congrArg (Fin.val : Fin r → ℕ) h
        hab (Subtype.ext (Fin.ext hv))
      simp [hab, Matrix.one_apply_ne hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let O : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hO : Oᵀ * O = 1 := by
    ext j₁ j₂
    have horth := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at horth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply]
    simpa [mul_comm] using horth
  refine ⟨O, hO, mul_eq_one_comm.mp hO, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, stdFrame, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
  · simp only [↓reduceIte, mul_one, O, Matrix.of_apply]
    have hmem : (⟨j.val, by omega⟩ : Fin d) ∈ s := j.isLt
    rw [hb ⟨j.val, by omega⟩ hmem]; simp [v, j.isLt]
  · intro k _ hne
    have hv' : k.val ≠ j.val := fun hv' ↦ hne (Fin.ext hv')
    simp [hv']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_orthogonal_map {d r : ℕ} (hr : r ≤ d)
    {U U' : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q * U = U' := by
  obtain ⟨O, hO1, hO2, hOU⟩ := exists_orthogonal_extension hr hU
  obtain ⟨O', hO'1, hO'2, hO'U'⟩ := exists_orthogonal_extension hr hU'
  refine ⟨O' * Oᵀ, ?_, ?_, ?_⟩
  · calc (O' * Oᵀ)ᵀ * (O' * Oᵀ) = O * (O'ᵀ * O') * Oᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hO'1, Matrix.mul_one, hO2]
  · calc (O' * Oᵀ) * (O' * Oᵀ)ᵀ = O' * (Oᵀ * O) * O'ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hO1, Matrix.mul_one, hO'2]
  · rw [← hOU, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O, hO1, Matrix.one_mul, hO'U']

private lemma rank_pos_of_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < M.rank := by
  obtain ⟨L, R', σ, _, _, _, hSVD⟩ := Matrix.exists_compactSVD_pos M
  by_contra h
  have hr0 : M.rank = 0 := by omega
  apply hM; rw [hSVD]; ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact absurd k.isLt (by omega)

/-- Lemma 4 (lower bound, `main.tex:829-844`): for any `D ≥ 2` and `networkMap W = V`,
`linearNetFluctuation W Sx Seps` is bounded below by the exact variational minimum. -/
theorem lemma_deep_linear_fluctuation_ge {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    (hSx : Sx.PosSemidef) (hSeps : Seps.PosSemidef)
    (hSx_tr : 0 < Sx.trace) (hSeps_tr : 0 < Seps.trace) (hW : networkMap W = V) :
    (D : ℝ) * (Matrix.nuclearNorm (effectiveTeacher V Sx Seps)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) ≤
      linearNetFluctuation W Sx Seps := by
  rw [← weightedTraceSum_transformBoundaryWeights_fluctuation hD W hSx hSeps]
  have hnet : networkMap (transformBoundaryWeights hD (CFC.sqrt Seps) (CFC.sqrt Sx) W) =
      effectiveTeacher V Sx Seps := by
    rw [networkMap_transformBoundaryWeights, hW, effectiveTeacher_def]
  rw [← hnet]; exact weightedTraceSum_ge hD _ hSeps_tr hSx_tr

/-- Lemma 4 (achieving weights, `eq:solution`): `sgdSolutionWeights` satisfies `networkMap = V`
and attains the exact minimal gradient fluctuation. -/
theorem lemma_deep_linear_achieved {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    {U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1)
    (hσ : ∀ i, 0 < σ i) (hSVD : effectiveTeacher V Sx Seps = L * Matrix.diagonal σ * R)
    (hU : ∀ m, 1 ≤ m → m < D → (U m)ᵀ * U m = 1) :
    networkMap (sgdSolutionWeights hD Sx Seps L σ R U) = V ∧
      linearNetFluctuation (sgdSolutionWeights hD Sx Seps L σ R U) Sx Seps =
        (D : ℝ) *
          (Matrix.nuclearNorm (effectiveTeacher V Sx Seps)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by
  have hSeps_tr : 0 < Seps.trace := posDef_trace_pos (pos_of_orthonormal_cols hL) hSeps
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  obtain ⟨hnet_bal, hsum_bal⟩ := balancedWeights_achieves_min hD hSeps_tr hSx_tr hL hR hσ hU
  refine ⟨?_, ?_⟩
  · rw [sgdSolutionWeights_def, networkMap_transformBoundaryWeights, hnet_bal, ← hSVD,
      effectiveTeacher_def]
    calc (CFC.sqrt Seps)⁻¹ * (CFC.sqrt Seps * V * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹
        = ((CFC.sqrt Seps)⁻¹ * CFC.sqrt Seps) * V * (CFC.sqrt Sx * (CFC.sqrt Sx)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = V := by rw [posDef_sqrt_inv_mul hSeps, posDef_sqrt_mul_inv hSx, Matrix.one_mul,
            Matrix.mul_one]
  · rw [← weightedTraceSum_transformBoundaryWeights_fluctuation hD _
        hSx.posSemidef hSeps.posSemidef,
      sgdSolutionWeights_def,
      transformBoundaryWeights_inv_cancel hD (posDef_sqrt_mul_inv hSeps) (posDef_sqrt_inv_mul hSx),
      hsum_bal, nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD]

/-- Lemma 4 (exact suffix/prefix characterization at every minimizer of `linearNetFluctuation`
over `{W | networkMap W = V}`). Proved from first principles without external axioms. -/
theorem lemma_deep_linear_characterization {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)]
    {dims : ℕ → ℕ} {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1)
    (hσ : ∀ i, 0 < σ i) (hSVD : effectiveTeacher V Sx Seps = L * Matrix.diagonal σ * R)
    (hwidth : ∀ m, 1 ≤ m → m < D → r ≤ dims m) (hW : networkMap W = V)
    (hmin : ∀ W' : WeightTuple D dims, networkMap W' = V →
      linearNetFluctuation W Sx Seps ≤ linearNetFluctuation W' Sx Seps) :
    ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmD : m < D),
      ∃ U : Matrix (Fin (dims m)) (Fin r) ℝ, Uᵀ * U = 1 ∧
        suffixProdAux W m (Nat.le_of_lt hmD) =
          (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace m) ^ (-(1 / 2 : ℝ)) •
            ((CFC.sqrt Seps)⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) ∧
        prefixProdAux W m (Nat.le_of_lt hmD) =
          (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace m) ^ ((1 / 2 : ℝ)) •
            (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R * (CFC.sqrt Sx)⁻¹) := by
  have hSeps_tr : 0 < Seps.trace := posDef_trace_pos (pos_of_orthonormal_cols hL) hSeps
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  obtain ⟨hnet0, hfluc0⟩ := lemma_deep_linear_achieved hD hSx hSeps hL hR hσ hSVD
    (U := fun k ↦ stdFrame (dims k) r)
    (fun m hm1 hmD ↦ stdFrame_transpose_mul_self (hwidth m hm1 hmD))
  have hge := lemma_deep_linear_fluctuation_ge hD hSx.posSemidef hSeps.posSemidef hSx_tr hSeps_tr hW
  have hfluc_eq : linearNetFluctuation W Sx Seps =
      (D : ℝ) * (∑ i : Fin r, σ i) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by
    have hle := hmin _ hnet0; rw [hfluc0] at hle
    rw [← nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD]
    exact le_antisymm hle hge
  rw [← weightedTraceSum_transformBoundaryWeights_fluctuation hD W hSx.posSemidef hSeps.posSemidef]
    at hfluc_eq
  have hnet : networkMap (transformBoundaryWeights hD (CFC.sqrt Seps) (CFC.sqrt Sx) W) =
      L * Matrix.diagonal σ * R := by
    rw [networkMap_transformBoundaryWeights, hW, ← effectiveTeacher_def, hSVD]
  have hcut := (weightedTraceSum_eq_iff hD hSeps_tr hSx_tr hL hR hσ hnet).mp hfluc_eq
  intro m hm1 hmD
  obtain ⟨U, hU, hsuff, hpref⟩ := hcut m hm1 hmD
  rw [suffixProdAux_transformBoundaryWeights hD _ _ W m hm1 hmD] at hsuff
  rw [prefixProdAux_transformBoundaryWeights hD _ _ W m hm1 hmD] at hpref
  refine ⟨U, hU, ?_, ?_⟩
  · calc suffixProdAux W m (Nat.le_of_lt hmD)
        = (CFC.sqrt Seps)⁻¹ * (CFC.sqrt Seps * suffixProdAux W m (Nat.le_of_lt hmD)) := by
            rw [← Matrix.mul_assoc, posDef_sqrt_inv_mul hSeps, Matrix.one_mul]
      _ = _ := by rw [hsuff, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  · calc prefixProdAux W m (Nat.le_of_lt hmD)
        = (prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹ := by
            rw [Matrix.mul_assoc, posDef_sqrt_mul_inv hSx, Matrix.mul_one]
      _ = _ := by rw [hpref, Matrix.smul_mul]

/-- Lemma 4 (exact individual-weight uniqueness at bottleneck width `dims m = r`): when every
hidden layer has exact width `r = rank(V')`, every minimizer of `linearNetFluctuation` equals
`sgdSolutionWeights` for some orthonormal frames `U`. -/
theorem lemma_deep_linear_eq_weights_of_bottleneck {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)]
    {dims : ℕ → ℕ} {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1)
    (hσ : ∀ i, 0 < σ i) (hSVD : effectiveTeacher V Sx Seps = L * Matrix.diagonal σ * R)
    (hbottle : ∀ m, 1 ≤ m → m < D → dims m = r) (hW : networkMap W = V)
    (hmin : ∀ W' : WeightTuple D dims, networkMap W' = V →
      linearNetFluctuation W Sx Seps ≤ linearNetFluctuation W' Sx Seps) :
    ∃ U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ,
      (∀ m, 1 ≤ m → m < D → (U m)ᵀ * U m = 1) ∧ W = sgdSolutionWeights hD Sx Seps L σ R U := by
  have hchar := lemma_deep_linear_characterization hD hSx hSeps hL hR hσ hSVD
    (fun m hm1 hmD ↦ le_of_eq (hbottle m hm1 hmD).symm) hW hmin
  classical
  let U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ := fun k ↦
    if h : 1 ≤ k ∧ k < D then (hchar k h.1 h.2).choose else 0
  have hU_prop : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D), (U m)ᵀ * U m = 1 ∧
      suffixProdAux W m (Nat.le_of_lt hmD) =
        (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace m) ^ (-(1 / 2 : ℝ)) •
          ((CFC.sqrt Seps)⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U m)ᵀ) ∧
      prefixProdAux W m (Nat.le_of_lt hmD) =
        (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace m) ^ ((1 / 2 : ℝ)) •
          (U m * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R * (CFC.sqrt Sx)⁻¹) :=
    fun m hm1 hmD ↦ by
      have hspec := (hchar m hm1 hmD).choose_spec
      simpa [U, hm1, hmD] using hspec
  have hSeps_tr : 0 < Seps.trace := posDef_trace_pos (pos_of_orthonormal_cols hL) hSeps
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  have hs : 0 < ∑ i : Fin r, σ i := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  refine ⟨U, fun m hm1 hmD ↦ (hU_prop m hm1 hmD).1, ?_⟩
  funext k
  by_cases hk0 : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, sgdSolutionWeights_def,
      transformBoundaryWeights_zero, balancedWeights_zero,
      ← balancedScale_rpow_half_one hs hSeps_tr hSx_tr, Matrix.smul_mul]
    have h1 := (hU_prop 1 le_rfl (by omega)).2.2
    simpa [prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one] using h1
  · by_cases hkD : k.val + 1 = D
    · rw [show k = ⟨D - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      apply castRows_injective (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
      rw [← suffixProdAux_last_pred (by omega : 1 ≤ D) W,
        (hU_prop (D - 1) (by omega) (by omega)).2.1,
        sgdSolutionWeights_def, transformBoundaryWeights_last, balancedWeights_last,
        ← balancedScale_rpow_neg_half_last hD hs hSeps_tr hSx_tr, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    · have hk1 : 1 ≤ k.val := by omega
      have hk1D : k.val + 1 < D := by omega
      have hp1 := (hU_prop (k.val + 1) (by omega) hk1D).2.2
      have hp0 := (hU_prop k.val hk1 k.isLt).2.2
      have hstep : prefixProdAux W (k.val + 1) (Nat.le_of_lt hk1D) =
          W k * prefixProdAux W k.val (Nat.le_of_lt k.isLt) := by
        rw [prefixProdAux_succ]
      rw [hp1, hp0, Matrix.mul_smul] at hstep
      let Dinv := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
      have hD_cancel : Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Dinv = 1 := by
        simp only [Dinv, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hσ i)).ne']
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      have hmulR := congrArg (fun M ↦ M * CFC.sqrt Sx * Rᵀ * Dinv) hstep
      simp only [Matrix.smul_mul, Matrix.mul_assoc, posDef_sqrt_inv_mul hSx,
        Matrix.mul_one] at hmulR
      rw [← Matrix.mul_assoc R Rᵀ, hR, Matrix.one_mul, hD_cancel, Matrix.mul_one] at hmulR
      have hck_pos :
          0 < (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace k.val) ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (balancedScale_pos D hs hSeps_tr hSx_tr k.val) _
      have hmid_eq :
          (balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace (k.val + 1)) ^ (1 / 2 : ℝ) *
          ((balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace k.val) ^ (1 / 2 : ℝ))⁻¹ =
          (∑ i : Fin r, σ i) ^ ((1 : ℝ) / (D : ℝ)) *
            (Seps.trace * Sx.trace) ^ (-(1 : ℝ) / (2 * (D : ℝ))) := by
        rw [← balancedScale_cMid_mul_half hD hs hSeps_tr hSx_tr k.val,
          mul_inv_cancel_right₀ hck_pos.ne']
      have hWU : W k * U k.val =
          ((∑ i : Fin r, σ i) ^ ((1 : ℝ) / (D : ℝ)) *
            (Seps.trace * Sx.trace) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) • U (k.val + 1) := by
        have hsc := congrArg (fun M ↦
          ((balancedScale D (∑ i : Fin r, σ i) Seps.trace Sx.trace k.val) ^
            (1 / 2 : ℝ))⁻¹ • M) hmulR
        simp only [smul_smul, inv_mul_cancel₀ hck_pos.ne', one_smul, Matrix.mul_one] at hsc
        rw [← hsc, mul_comm, hmid_eq]
      have hUU : U k.val * (U k.val)ᵀ = 1 := by
        have hsq : ∀ {d : ℕ} (hd : d = r) (M : Matrix (Fin d) (Fin r) ℝ),
            Mᵀ * M = 1 → M * Mᵀ = 1 := by rintro d rfl M hM; exact mul_eq_one_comm.mp hM
        exact hsq (hbottle k.val hk1 k.isLt) (U k.val) (hU_prop k.val hk1 k.isLt).1
      have hfin := congrArg (fun M ↦ M * (U k.val)ᵀ) hWU
      simp only [Matrix.mul_assoc, hUU, Matrix.mul_one, Matrix.smul_mul] at hfin
      rw [hfin, show k = ⟨k.val, k.isLt⟩ from rfl, sgdSolutionWeights_def,
        transformBoundaryWeights_mid hD _ _ _ k.val hk1 hk1D,
        balancedWeights_mid hD _ _ _ _ _ _ k.val hk1 hk1D]

/-- Erratum witness for Lemma 4 (`main.tex:831-843`): when `D = 3` and hidden widths strictly
exceed `r` (`r < dims 1`, `r < dims 2`), adding any multiple `α • N` in the nullspace to the
middle weight `W₁` preserves `networkMap`, `linearNetFluctuation`, `linearNetSharpness`, and
`hessianQuadForm` identically, while leaving the form `sgdSolutionWeights` for all `α ≠ 0`. -/
theorem lemma_deep_linear_nullspace_nonunique {r : ℕ} [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {V : Matrix (Fin (dims 3)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims 3)) (Fin (dims 3)) ℝ}
    {L : Matrix (Fin (dims 3)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    {U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1)
    (hσ : ∀ i, 0 < σ i) (hSVD : effectiveTeacher V Sx Seps = L * Matrix.diagonal σ * R)
    (hr1 : r < dims 1) (hr2 : r < dims 2)
    (hU1 : (U 1)ᵀ * U 1 = 1) (hU2 : (U 2)ᵀ * U 2 = 1) :
    let hD : 2 ≤ 3 := by decide
    let W₀ := sgdSolutionWeights hD Sx Seps L σ R U
    ∃ N : Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ, N ≠ 0 ∧ ∀ α : ℝ,
      let Wα := Function.update W₀ ⟨1, by decide⟩ (W₀ ⟨1, by decide⟩ + α • N)
      networkMap Wα = V ∧
      linearNetFluctuation Wα Sx Seps = linearNetFluctuation W₀ Sx Seps ∧
      linearNetSharpness Wα Sx = linearNetSharpness W₀ Sx ∧
      (∀ Δ : WeightTuple 3 dims, hessianQuadForm Wα Sx Δ = hessianQuadForm W₀ Sx Δ) ∧
      (α ≠ 0 → ∀ U' : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ,
        (U' 1)ᵀ * U' 1 = 1 → (U' 2)ᵀ * U' 2 = 1 →
        Wα ≠ sgdSolutionWeights hD Sx Seps L σ R U') := by
  intro hD W₀
  obtain ⟨O₁, hO₁, _, hO₁U⟩ := exists_orthogonal_extension (le_of_lt hr1) hU1
  obtain ⟨O₂, hO₂, _, hO₂U⟩ := exists_orthogonal_extension (le_of_lt hr2) hU2
  let v₁ : Fin (dims 1) → ℝ := fun i ↦ O₁ i ⟨r, hr1⟩
  let v₂ : Fin (dims 2) → ℝ := fun i ↦ O₂ i ⟨r, hr2⟩
  let N : Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ := Matrix.vecMulVec v₂ v₁
  have hv₁_norm : ∑ i : Fin (dims 1), (v₁ i) ^ 2 = 1 := by
    have h := congrArg (fun M ↦ M ⟨r, hr1⟩ ⟨r, hr1⟩) hO₁
    simpa [Matrix.mul_apply, v₁, sq] using h
  have hv₂_norm : ∑ i : Fin (dims 2), (v₂ i) ^ 2 = 1 := by
    have h := congrArg (fun M ↦ M ⟨r, hr2⟩ ⟨r, hr2⟩) hO₂
    simpa [Matrix.mul_apply, v₂, sq] using h
  have hN_tr : (Nᵀ * N).trace = 1 := by
    rw [trace_transpose_mul_self_eq_sum]
    simp only [N, Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, hv₁_norm, mul_one, hv₂_norm]
  have hN_ne : N ≠ 0 := fun h0 ↦ by rw [h0] at hN_tr; simp at hN_tr
  have hNU1 : N * U 1 = 0 := by
    ext i j
    have horth : ∑ k : Fin (dims 1), O₁ k ⟨r, hr1⟩ * O₁ k ⟨j.val, by omega⟩ = 0 := by
      have h := congrArg (fun M ↦ M ⟨r, hr1⟩ ⟨j.val, by omega⟩) hO₁
      have hne : (⟨r, hr1⟩ : Fin (dims 1)) ≠ ⟨j.val, by omega⟩ := fun heq ↦
        absurd (congrArg Fin.val heq) (by dsimp; omega)
      simpa [Matrix.mul_apply, Matrix.one_apply_ne hne] using h
    have hUj : ∀ k : Fin (dims 1), U 1 k j = O₁ k ⟨j.val, by omega⟩ := fun k ↦ by
      rw [← hO₁U]; simp only [Matrix.mul_apply, stdFrame, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp
      · intro l _ hne; have : l.val ≠ j.val := fun hv ↦ hne (Fin.ext hv); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.mul_apply, N, Matrix.vecMulVec_apply, Matrix.zero_apply, hUj, mul_assoc,
      ← Finset.mul_sum, v₁, horth, mul_zero]
  have hU2N : (U 2)ᵀ * N = 0 := by
    ext j i
    have horth : ∑ k : Fin (dims 2), O₂ k ⟨j.val, by omega⟩ * O₂ k ⟨r, hr2⟩ = 0 := by
      have h := congrArg (fun M ↦ M ⟨j.val, by omega⟩ ⟨r, hr2⟩) hO₂
      have hne : (⟨j.val, by omega⟩ : Fin (dims 2)) ≠ ⟨r, hr2⟩ := fun heq ↦
        absurd (congrArg Fin.val heq) (by dsimp; omega)
      simpa [Matrix.mul_apply, Matrix.one_apply_ne hne] using h
    have hUj : ∀ k : Fin (dims 2), U 2 k j = O₂ k ⟨j.val, by omega⟩ := fun k ↦ by
      rw [← hO₂U]; simp only [Matrix.mul_apply, stdFrame, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp
      · intro l _ hne; have : l.val ≠ j.val := fun hv ↦ hne (Fin.ext hv); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.vecMulVec_apply,
      Matrix.zero_apply, hUj, ← mul_assoc, ← Finset.sum_mul, v₂, horth, zero_mul]
  have hW₀_net : networkMap W₀ = V :=
    (lemma_deep_linear_achieved hD hSx hSeps hL hR hσ hSVD (fun m hm1 hmD ↦ by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> assumption)).1
  let k0 : Fin 3 := ⟨0, by decide⟩
  let k1 : Fin 3 := ⟨1, by decide⟩
  let k2 : Fin 3 := ⟨2, by decide⟩
  have hNW0 : N * W₀ k0 = 0 := by
    simp only [W₀, k0, sgdSolutionWeights_def, transformBoundaryWeights_zero, balancedWeights_zero,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hNU1, Matrix.zero_mul, smul_zero]
  have hW2N : W₀ k2 * N = 0 := by
    have hlast := transformBoundaryWeights_last hD (CFC.sqrt Seps)⁻¹ (CFC.sqrt Sx)⁻¹
      (balancedWeights hD Seps.trace Sx.trace L σ R U)
    rw [balancedWeights_last] at hlast
    rw [Subsingleton.elim (congrArg dims (Nat.sub_add_cancel (by decide : 1 ≤ 3))) rfl,
      castRows_rfl] at hlast
    rw [← sgdSolutionWeights_def] at hlast
    have hW2 : W₀ k2 = (CFC.sqrt Seps)⁻¹ *
        (((∑ i : Fin r, σ i) ^ (-((3 : ℝ) - 2) / (2 * (3 : ℝ))) *
          Seps.trace ^ (((3 : ℝ) - 1) / (2 * (3 : ℝ))) *
          Sx.trace ^ (-(1 : ℝ) / (2 * (3 : ℝ)))) •
          (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U 2)ᵀ)) := by
      simpa [W₀, k2] using hlast
    rw [hW2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, hU2N, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, smul_zero]
  refine ⟨N, hN_ne, fun α ↦ ?_⟩
  intro Wα
  have hWα0 : Wα k0 = W₀ k0 := Function.update_of_ne (by decide) _ _
  have hWα1 : Wα k1 = W₀ k1 + α • N := Function.update_self k1 _ W₀
  have hWα2 : Wα k2 = W₀ k2 := Function.update_of_ne (by decide) _ _
  have hpref : ∀ k : Fin 3, prefixProd Wα k = prefixProd W₀ k := fun k ↦ by
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [prefixProd_zero, prefixProd_zero]
    · simp only [prefixProd_def, prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one]
      exact hWα0
    · simp only [prefixProd_def, prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one]
      change Wα k1 * Wα k0 = W₀ k1 * W₀ k0
      rw [hWα1, hWα0, Matrix.add_mul, Matrix.smul_mul, hNW0, smul_zero, add_zero]
  have hsuff : ∀ k : Fin 3, suffixProd Wα k = suffixProd W₀ k := fun k ↦ by
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [suffixProd_def, suffixProdAux_lt Wα (by decide : 1 < 3),
        suffixProdAux_lt Wα (by decide : 2 < 3), suffixProdAux_self, Matrix.one_mul,
        suffixProd_def, suffixProdAux_lt W₀ (by decide : 1 < 3),
        suffixProdAux_lt W₀ (by decide : 2 < 3), suffixProdAux_self, Matrix.one_mul]
      change Wα k2 * Wα k1 = W₀ k2 * W₀ k1
      rw [hWα2, hWα1, Matrix.mul_add, Matrix.mul_smul, hW2N, smul_zero, add_zero]
    · rw [suffixProd_def, suffixProdAux_lt Wα (by decide : 2 < 3), suffixProdAux_self,
        Matrix.one_mul, suffixProd_def, suffixProdAux_lt W₀ (by decide : 2 < 3),
        suffixProdAux_self, Matrix.one_mul]
      exact hWα2
    · rw [suffixProd_def, suffixProdAux_self, suffixProd_def, suffixProdAux_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := suffixProd_mul_weight_mul_prefixProd Wα k2
    have h2 := suffixProd_mul_weight_mul_prefixProd W₀ k2
    rw [← h1, ← hW₀_net, ← h2, hsuff k2, hpref k2, hWα2]
  · simp only [linearNetFluctuation_def, hsuff, hpref]
  · simp only [linearNetSharpness_def, hsuff, hpref]
  · intro Δ; simp only [hessianQuadForm_def, hsuff, hpref]
  · intro hα U' hU'1 hU'2 heq
    have hW1_eq : Wα k1 = sgdSolutionWeights hD Sx Seps L σ R U' k1 := congrFun heq k1
    let c : ℝ := (∑ i : Fin r, σ i) ^ ((1 : ℝ) / (3 : ℝ)) *
      (Seps.trace * Sx.trace) ^ (-(1 : ℝ) / (2 * (3 : ℝ)))
    have hW0_1 : W₀ k1 = c • (U 2 * (U 1)ᵀ) := by
      dsimp only [W₀, k1, c]
      rw [sgdSolutionWeights_def,
        transformBoundaryWeights_mid hD _ _ _ 1 (by decide) (by decide),
        balancedWeights_mid hD _ _ _ _ _ _ 1 (by decide) (by decide)]
      norm_num
    have hW'_1 : sgdSolutionWeights hD Sx Seps L σ R U' k1 = c • (U' 2 * (U' 1)ᵀ) := by
      dsimp only [k1, c]
      rw [sgdSolutionWeights_def,
        transformBoundaryWeights_mid hD _ _ _ 1 (by decide) (by decide),
        balancedWeights_mid hD _ _ _ _ _ _ 1 (by decide) (by decide)]
      norm_num
    have htr_orth : (W₀ k1)ᵀ * N = 0 := by
      rw [hW0_1, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.smul_mul, Matrix.mul_assoc, hU2N, Matrix.mul_zero, smul_zero]
    have htr_orth' : Nᵀ * W₀ k1 = 0 := by
      rw [← Matrix.transpose_transpose (Nᵀ * W₀ k1), Matrix.transpose_mul,
        Matrix.transpose_transpose, htr_orth, Matrix.transpose_zero]
    have hcross1 : ((W₀ k1)ᵀ * (α • N)).trace = 0 := by
      rw [Matrix.mul_smul, htr_orth, smul_zero, Matrix.trace_zero]
    have hcross2 : ((α • N)ᵀ * W₀ k1).trace = 0 := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, htr_orth', smul_zero, Matrix.trace_zero]
    have hNα : ((α • N)ᵀ * (α • N)).trace = α ^ 2 := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        hN_tr, smul_eq_mul, mul_one, ← sq]
    have htr_form :
        ∀ (A : Matrix (Fin (dims 2)) (Fin r) ℝ) (B : Matrix (Fin (dims 1)) (Fin r) ℝ),
          Aᵀ * A = 1 → Bᵀ * B = 1 → ((A * Bᵀ)ᵀ * (A * Bᵀ)).trace = (r : ℝ) := fun A B hA hB ↦ by
      have : (A * Bᵀ)ᵀ * (A * Bᵀ) = B * Bᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Aᵀ A, hA, Matrix.one_mul]
      rw [this, Matrix.trace_mul_comm, hB, Matrix.trace_one, Fintype.card_fin]
    have hLHS : ((Wα k1)ᵀ * Wα k1).trace = c ^ 2 * (r : ℝ) + α ^ 2 := by
      have hupd : Wα k1 = W₀ k1 + α • N := Function.update_self k1 _ W₀
      rw [hupd, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross1, hcross2, hNα,
        hW0_1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, htr_form (U 2) (U 1) hU2 hU1, smul_eq_mul, ← sq]
      ring
    have hRHS : ((sgdSolutionWeights hD Sx Seps L σ R U' k1)ᵀ *
        sgdSolutionWeights hD Sx Seps L σ R U' k1).trace = c ^ 2 * (r : ℝ) := by
      rw [hW'_1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, htr_form (U' 2) (U' 1) hU'2 hU'1, smul_eq_mul, ← sq]
    have htr_eq := congrArg (fun M ↦ (Mᵀ * M).trace) hW1_eq
    rw [hLHS, hRHS] at htr_eq
    nlinarith [sq_pos_of_ne_zero hα]

/-! ### Section 6: Theorem 1 (Hessian trace, SGD sharpness, spectrum invariance, and minimum) -/

/-- Population MSE loss `(1/2) ‖(networkMap W - V) √Sx‖_F²` for a deep linear network. -/
noncomputable def popLinearNetLoss {D : ℕ} {dims : ℕ → ℕ}
    (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (W : WeightTuple D dims) : ℝ :=
  (1 / 2 : ℝ) * (((networkMap W - V) * CFC.sqrt Sx)ᵀ * ((networkMap W - V) * CFC.sqrt Sx)).trace

lemma popLinearNetLoss_def {D : ℕ} {dims : ℕ → ℕ}
    (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (W : WeightTuple D dims) :
    popLinearNetLoss V Sx W =
      (1 / 2 : ℝ) * (((networkMap W - V) * CFC.sqrt Sx)ᵀ *
        ((networkMap W - V) * CFC.sqrt Sx)).trace := by rfl

private lemma deriv_deriv_quad (a b c : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a + b * t + (1 / 2 : ℝ) * c * t ^ 2)) 0 = c := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ a + b * x + (1 / 2 : ℝ) * c * x ^ 2) (b + c * t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ a + b * x) (0 + b * 1) t :=
        (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)
      simp only [zero_add, mul_one] at h1
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * c * x ^ 2) (c * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * c)
        convert hp using 1; ring
      exact h1.add h2
  have hfun : deriv (fun x : ℝ ↦ a + b * x + (1 / 2 : ℝ) * c * x ^ 2) = fun t ↦ b + c * t :=
    funext fun t ↦ (hd1 t).deriv
  rw [hfun]
  have hd2 : HasDerivAt (fun t : ℝ ↦ b + c * t) (0 + c * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) b).add ((hasDerivAt_id (0 : ℝ)).const_mul c)
  simp only [zero_add, mul_one] at hd2
  exact hd2.deriv

private lemma networkMap_updateLayer {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (k : Fin D) (M : Matrix (Fin (dims (k.val + 1))) (Fin (dims k.val)) ℝ) :
    networkMap (Function.update W k M) = suffixProd W k * M * prefixProd W k := by
  rw [← suffixProd_mul_weight_mul_prefixProd (Function.update W k M) k, Function.update_self]
  refine congrArg₂ (· * ·) (congrArg (· * M) ?_) ?_
  · rw [suffixProd_def, suffixProd_def]
    exact suffixProdAux_congr (k.val + 1) k.isLt fun j hj ↦
      Function.update_of_ne (fun h ↦ by subst h; omega) _ _
  · rw [prefixProd_def, prefixProd_def]
    exact prefixProdAux_congr k.val (Nat.le_of_lt k.isLt) fun j hj ↦
      Function.update_of_ne (fun h ↦ by subst h; omega) _ _

private lemma mul_single_mul_apply {m p q n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (i : Fin p) (j : Fin q) (a : Fin m) (b : Fin n) :
    (A * Matrix.single i j (1 : ℝ) * C) a b = A a i * C j b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hne
    have : ∑ k : Fin p, A a k * Matrix.single i j (1 : ℝ) k l = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hne.symm]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_single_mul_trace {m p q n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) :
    ∑ i : Fin p, ∑ j : Fin q,
        ((A * Matrix.single i j (1 : ℝ) * C)ᵀ * (A * Matrix.single i j (1 : ℝ) * C)).trace =
      (Aᵀ * A).trace * (C * Cᵀ).trace := by
  have hterm : ∀ i j,
      ((A * Matrix.single i j (1 : ℝ) * C)ᵀ * (A * Matrix.single i j (1 : ℝ) * C)).trace =
        (∑ a : Fin m, (A a i) ^ 2) * (∑ b : Fin n, (C j b) ^ 2) := fun i j ↦ by
    rw [trace_transpose_mul_self_eq_sum]
    simp only [mul_single_mul_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Matrix.trace_mul_comm C Cᵀ, trace_transpose_mul_self_eq_sum A,
    trace_transpose_mul_self_eq_sum C, Finset.sum_comm (f := fun i a ↦ (A a i) ^ 2)]

/-- Theorem 1, Step 1 (single-sample per-layer Hessian trace, eq. 629 of `main.tex`): the sum of
second diagonal derivatives of `linearNetLoss x y` with respect to entries of layer `W_k` equals
`Tr(A_kᵀ A_k) Tr(B_k x xᵀ B_kᵀ)`. -/
theorem linearNetLoss_second_deriv_trace_layer {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin (dims D))) (k : Fin D) :
    ∑ i : Fin (dims (k.val + 1)), ∑ j : Fin (dims k.val),
        deriv (deriv (fun t : ℝ ↦ linearNetLoss x y
          (Function.update W k (W k + t • Matrix.single i j (1 : ℝ))))) 0 =
      ((suffixProd W k)ᵀ * suffixProd W k).trace *
        (prefixProd W k * Matrix.vecMulVec x.ofLp x.ofLp * (prefixProd W k)ᵀ).trace := by
  have hderiv : ∀ i j,
      deriv (deriv (fun t : ℝ ↦ linearNetLoss x y
        (Function.update W k (W k + t • Matrix.single i j (1 : ℝ))))) 0 =
        ‖(suffixProd W k * Matrix.single i j (1 : ℝ) * prefixProd W k).toEuclideanLin x‖ ^ 2 := by
    intro i j
    set r := y - (networkMap W).toEuclideanLin x
    set v := (suffixProd W k * Matrix.single i j (1 : ℝ) * prefixProd W k).toEuclideanLin x
    have hfun : (fun t : ℝ ↦ linearNetLoss x y
        (Function.update W k (W k + t • Matrix.single i j (1 : ℝ)))) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * ‖r‖ ^ 2 + (-@inner ℝ _ _ r v) * t +
          (1 / 2 : ℝ) * ‖v‖ ^ 2 * t ^ 2 := by
      funext t
      rw [linearNetLoss_def, networkMap_updateLayer, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, suffixProd_mul_weight_mul_prefixProd]
      have hlin : (networkMap W + t • (suffixProd W k * Matrix.single i j (1 : ℝ) *
          prefixProd W k)).toEuclideanLin x = (networkMap W).toEuclideanLin x + t • v := by
        simp [v, map_add, map_smul]
      rw [hlin, ← sub_sub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right]; ring
    rw [hfun]; exact deriv_deriv_quad _ _ _
  simp only [hderiv]
  let X : Matrix (Fin (dims 0)) (Fin 1) ℝ := Matrix.of fun a _ ↦ x.ofLp a
  have hnorm : ∀ i j,
      ‖(suffixProd W k * Matrix.single i j (1 : ℝ) * prefixProd W k).toEuclideanLin x‖ ^ 2 =
        ((suffixProd W k * Matrix.single i j (1 : ℝ) * (prefixProd W k * X))ᵀ *
          (suffixProd W k * Matrix.single i j (1 : ℝ) *
            (prefixProd W k * X))).trace := fun i j ↦ by
    rw [EuclideanSpace.norm_sq_eq, trace_transpose_mul_self_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    congr 1
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, X, Matrix.of_apply]
  simp only [hnorm, sum_single_mul_trace]
  congr 1
  have hXX : X * Xᵀ = Matrix.vecMulVec x.ofLp x.ofLp := by
    ext a b; simp [Matrix.mul_apply, X, Matrix.vecMulVec_apply]
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (prefixProd W k) X Xᵀ, hXX]

/-- Theorem 1, Step 1 (population Hessian trace = `linearNetSharpness`, eq. 634 of `main.tex`):
at any global minimum `networkMap W = V`, the sum of diagonal second derivatives of the population
MSE loss over all weight entries equals `linearNetSharpness W Sx`. -/
theorem linearNet_hessian_trace_eq_sharpness {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosSemidef) (hW : networkMap W = V) :
    ∑ k : Fin D, ∑ i : Fin (dims (k.val + 1)), ∑ j : Fin (dims k.val),
        deriv (deriv (fun t : ℝ ↦ popLinearNetLoss V Sx
          (Function.update W k (W k + t • Matrix.single i j (1 : ℝ))))) 0 =
      linearNetSharpness W Sx := by
  rw [linearNetSharpness_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hderiv : ∀ i j,
      deriv (deriv (fun t : ℝ ↦ popLinearNetLoss V Sx
        (Function.update W k (W k + t • Matrix.single i j (1 : ℝ))))) 0 =
        ((suffixProd W k * Matrix.single i j (1 : ℝ) * (prefixProd W k * CFC.sqrt Sx))ᵀ *
          (suffixProd W k * Matrix.single i j (1 : ℝ) *
            (prefixProd W k * CFC.sqrt Sx))).trace := by
    intro i j
    set M := suffixProd W k * Matrix.single i j (1 : ℝ) * (prefixProd W k * CFC.sqrt Sx)
    have hfun : (fun t : ℝ ↦ popLinearNetLoss V Sx
        (Function.update W k (W k + t • Matrix.single i j (1 : ℝ)))) =
        fun t : ℝ ↦ 0 + 0 * t + (1 / 2 : ℝ) * (Mᵀ * M).trace * t ^ 2 := by
      funext t
      rw [popLinearNetLoss_def, networkMap_updateLayer, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, suffixProd_mul_weight_mul_prefixProd, hW,
        add_sub_cancel_left, Matrix.smul_mul,
        Matrix.mul_assoc (suffixProd W k * Matrix.single i j (1 : ℝ)), Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      change (1 / 2 : ℝ) * (t * t * (Mᵀ * M).trace) = _; ring
    rw [hfun]; exact deriv_deriv_quad 0 0 _
  simp only [hderiv, sum_single_mul_trace]
  congr 1
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (prefixProd W k) (CFC.sqrt Sx) (CFC.sqrt Sx)ᵀ, hSx.sqrt_mul_transpose_sqrt]

/-- Theorem 1, Step 2 (`theo:main`, eq. 323 of `main.tex`): at every global minimizer `W` of the
gradient fluctuation `linearNetFluctuation · Sx Seps` on `{W | networkMap W = V}`, the sharpness
equals the closed-form value `sgdSharpnessFormula D V Sx Seps`. -/
theorem theorem_main_sharpness {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {W : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hV' : effectiveTeacher V Sx Seps ≠ 0)
    (hwidth : ∀ m, 1 ≤ m → m < D → (effectiveTeacher V Sx Seps).rank ≤ dims m)
    (hW : networkMap W = V)
    (hmin : ∀ W' : WeightTuple D dims, networkMap W' = V →
      linearNetFluctuation W Sx Seps ≤ linearNetFluctuation W' Sx Seps) :
    linearNetSharpness W Sx = sgdSharpnessFormula D V Sx Seps := by
  set V' := effectiveTeacher V Sx Seps
  obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos V'
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  have : Nonempty (Fin V'.rank) := ⟨⟨0, rank_pos_of_ne_zero hV'⟩⟩
  have hchar := lemma_deep_linear_characterization hD hSx hSeps hL hR hσ hSVD hwidth hW hmin
  set s := ∑ i, σ i
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have hSeps_tr : 0 < Seps.trace := posDef_trace_pos (pos_of_orthonormal_cols hL) hSeps
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  have hnn : Matrix.nuclearNorm V' = s := nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD
  have hsqrtV' : CFC.sqrt (V' * V'ᵀ) = L * Matrix.diagonal σ * Lᵀ :=
    sqrt_mul_transpose_of_svd hL hR (fun i ↦ (hσ i).le) hSVD
  set q := (Seps⁻¹ * CFC.sqrt (V' * V'ᵀ)).trace
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) = Matrix.diagonal σ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hσ i).le
  have hA_tr : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ * suffixProdAux W m (Nat.le_of_lt hmD)).trace =
        (balancedScale D s Seps.trace Sx.trace m)⁻¹ * q := fun m hm1 hmD ↦ by
    obtain ⟨U, hU, hA, _⟩ := hchar m hm1 hmD
    have hc := balancedScale_pos D hs hSeps_tr hSx_tr m
    have hpow : (balancedScale D s Seps.trace Sx.trace m) ^ (-(1 / 2 : ℝ)) *
        (balancedScale D s Seps.trace Sx.trace m) ^ (-(1 / 2 : ℝ)) =
        (balancedScale D s Seps.trace Sx.trace m)⁻¹ := by
      rw [← Real.rpow_add hc]; norm_num [Real.rpow_neg_one]
    rw [hA]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hmat : ((CFC.sqrt Seps)⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ)ᵀ *
        ((CFC.sqrt Seps)⁻¹ * L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) =
        U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Lᵀ * Seps⁻¹ * L *
          Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        sqrt_inv_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Seps)⁻¹ (CFC.sqrt Seps)⁻¹,
        posDef_sqrt_inv_mul_sqrt_inv hSeps]
    rw [hmat, Matrix.trace_mul_comm]
    have hcyc : (Uᵀ * (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Lᵀ * Seps⁻¹ * L *
        Matrix.diagonal (fun i ↦ Real.sqrt (σ i)))).trace = q := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sqrt (σ i))) Lᵀ,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sqrt (σ i)))
          (Matrix.diagonal (fun i ↦ Real.sqrt (σ i))), hdiag,
        ← Matrix.mul_assoc L (Matrix.diagonal σ) Lᵀ, ← hsqrtV']
    exact hcyc
  have hB_tr : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      (prefixProdAux W m (Nat.le_of_lt hmD) * Sx *
        (prefixProdAux W m (Nat.le_of_lt hmD))ᵀ).trace =
        balancedScale D s Seps.trace Sx.trace m * s := fun m hm1 hmD ↦ by
    obtain ⟨U, hU, _, hB⟩ := hchar m hm1 hmD
    have h1 : prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx =
        (balancedScale D s Seps.trace Sx.trace m) ^ (1 / 2 : ℝ) •
          (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R'ᵀ) := by
      rw [hB, Matrix.smul_mul, Matrix.mul_assoc, posDef_sqrt_inv_mul hSx, Matrix.mul_one]
    have h2 : (prefixProdAux W m (Nat.le_of_lt hmD) * Sx *
        (prefixProdAux W m (Nat.le_of_lt hmD))ᵀ).trace =
        ((prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx)ᵀ *
          (prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx)).trace := by
      rw [← Matrix.trace_mul_comm (prefixProdAux W m (Nat.le_of_lt hmD) * CFC.sqrt Sx)]; congr 1
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Sx) (CFC.sqrt Sx)ᵀ, hSx.posSemidef.sqrt_mul_transpose_sqrt]
    rw [h2, h1]
    exact trace_svd_right_factor (balancedScale_pos D hs hSeps_tr hSx_tr m) hU hR
      (fun i ↦ (hσ i).le)
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hcoeff : ∀ (a : ℝ), a * s =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) →
      a = s ^ (((D : ℝ) - 2) / (D : ℝ)) * (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by
    intro a ha
    have hpow : s ^ (((D : ℝ) - 2) / (D : ℝ)) * s = s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) := by
      calc s ^ (((D : ℝ) - 2) / (D : ℝ)) * s = s ^ (((D : ℝ) - 2) / (D : ℝ)) * s ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = s ^ ((((D : ℝ) - 2) / (D : ℝ)) + 1) := (Real.rpow_add hs _ _).symm
        _ = s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) := by congr 1; field_simp [hD0]; ring
    exact mul_right_cancel₀ hs.ne' (by rw [ha, ← hpow]; ring)
  rw [linearNetSharpness_def, sgdSharpnessFormula_def]
  let last : Fin D := ⟨D - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast_term : ((suffixProd W last)ᵀ * suffixProd W last).trace *
      (prefixProd W last * Sx * (prefixProd W last)ᵀ).trace =
      (dims D : ℝ) * s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        (Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ))) := by
    have hA1 : ((suffixProd W last)ᵀ * suffixProd W last).trace = (dims D : ℝ) := by
      have := suffixProd_last_trace W 1 (k := last) (by simp [last]; omega)
      simpa [Matrix.trace_one, Fintype.card_fin] using this
    rw [hA1, prefixProd_def, hB_tr (D - 1) (by omega) (by omega)]
    have hbc := balancedScale_last_mul_cL hD hs hSeps_tr hSx_tr
    have hSeps_div : (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace =
        Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ)) := by
      rw [Real.mul_rpow hSeps_tr.le hSx_tr.le]
      have hpow : Seps.trace ^ ((1 : ℝ) / (D : ℝ)) * Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ)) =
          Seps.trace := by
        rw [← Real.rpow_add hSeps_tr, show (1 : ℝ) / (D : ℝ) + ((D : ℝ) - 1) / (D : ℝ) = 1 by
          field_simp [hD0]; ring, Real.rpow_one]
      field_simp [hSeps_tr.ne', (Real.rpow_pos_of_pos hSeps_tr _).ne']; linarith
    have hprod : balancedScale D s Seps.trace Sx.trace (D - 1) * s =
        s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (Sx.trace ^ ((1 : ℝ) / (D : ℝ)) / Seps.trace ^ (((D : ℝ) - 1) / (D : ℝ))) := by
      rw [← hSeps_div, ← mul_div_assoc, eq_div_iff hSeps_tr.ne']; linarith
    rw [hprod]; ring
  have hrest_term : ∀ k ∈ Finset.univ.erase last,
      ((suffixProd W k)ᵀ * suffixProd W k).trace *
        (prefixProd W k * Sx * (prefixProd W k)ᵀ).trace =
      s ^ (((D : ℝ) - 2) / (D : ℝ)) * (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) * q := by
    intro k hk
    have hkD : k.val + 1 < D := by
      have : k.val ≠ D - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h); omega
    rw [suffixProd_def, hA_tr (k.val + 1) (by omega) hkD]
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, prefixProd_zero]; simp only [Matrix.one_mul,
        Matrix.transpose_one, Matrix.mul_one]
      have h1 : (balancedScale D s Seps.trace Sx.trace 1)⁻¹ * Sx.trace =
          s ^ (((D : ℝ) - 2) / (D : ℝ)) * (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) :=
        hcoeff _ (by linarith [balancedScale_inv_mul_cR hD hs hSeps_tr hSx_tr])
      calc (balancedScale D s Seps.trace Sx.trace 1)⁻¹ * q * Sx.trace
          = ((balancedScale D s Seps.trace Sx.trace 1)⁻¹ * Sx.trace) * q := by ring
        _ = _ := by rw [h1]
    · rw [prefixProd_def, hB_tr k.val (by omega) k.isLt]
      have h1 : (balancedScale D s Seps.trace Sx.trace (k.val + 1))⁻¹ *
          balancedScale D s Seps.trace Sx.trace k.val * s =
          s ^ (((D : ℝ) - 2) / (D : ℝ)) * (Seps.trace * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) :=
        hcoeff _ (by linarith [balancedScale_step hD hs hSeps_tr hSx_tr k.val])
      calc (balancedScale D s Seps.trace Sx.trace (k.val + 1))⁻¹ * q *
            (balancedScale D s Seps.trace Sx.trace k.val * s)
          = ((balancedScale D s Seps.trace Sx.trace (k.val + 1))⁻¹ *
              balancedScale D s Seps.trace Sx.trace k.val * s) * q := by ring
        _ = _ := by rw [h1]
  rw [hlast_term, Finset.sum_congr rfl hrest_term, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  dsimp only; rw [hnn]; ring

/-- Theorem 1, Step 3 (`theo:main`, `main.tex:667-670`): for any two global minimizers `W, W'` of
`linearNetFluctuation · Sx Seps` on `{W | networkMap W = V}`, there exists a linear isometry `T`
on `WeightTuple D dims` preserving `weightNormSq` and conjugating `hessianQuadForm W' Sx` to
`hessianQuadForm W Sx`. -/
theorem theorem_main_hessian_spectrum_invariant {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {W W' : WeightTuple D dims} {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hV' : effectiveTeacher V Sx Seps ≠ 0)
    (hwidth : ∀ m, 1 ≤ m → m < D → (effectiveTeacher V Sx Seps).rank ≤ dims m)
    (hW : networkMap W = V)
    (hminW : ∀ W₀ : WeightTuple D dims, networkMap W₀ = V →
      linearNetFluctuation W Sx Seps ≤ linearNetFluctuation W₀ Sx Seps)
    (hW' : networkMap W' = V)
    (hminW' : ∀ W₀ : WeightTuple D dims, networkMap W₀ = V →
      linearNetFluctuation W' Sx Seps ≤ linearNetFluctuation W₀ Sx Seps) :
    ∃ T : WeightTuple D dims ≃ₗ[ℝ] WeightTuple D dims,
      (∀ Δ : WeightTuple D dims, weightNormSq (T Δ) = weightNormSq Δ) ∧
      (∀ Δ : WeightTuple D dims, hessianQuadForm W' Sx (T Δ) = hessianQuadForm W Sx Δ) := by
  set V' := effectiveTeacher V Sx Seps
  obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos V'
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  have : Nonempty (Fin V'.rank) := ⟨⟨0, rank_pos_of_ne_zero hV'⟩⟩
  have hcharW := lemma_deep_linear_characterization hD hSx hSeps hL hR hσ hSVD hwidth hW hminW
  have hcharW' := lemma_deep_linear_characterization hD hSx hSeps hL hR hσ hSVD hwidth hW' hminW'
  classical
  have hexQ : ∀ m : ℕ, ∃ Q : Matrix (Fin (dims m)) (Fin (dims m)) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      (∀ (hm1 : 1 ≤ m) (hmD : m < D),
        suffixProdAux W' m (Nat.le_of_lt hmD) * Q = suffixProdAux W m (Nat.le_of_lt hmD) ∧
        Qᵀ * prefixProdAux W' m (Nat.le_of_lt hmD) = prefixProdAux W m (Nat.le_of_lt hmD)) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m < D
    · obtain ⟨U, hU, hsW, hpW⟩ := hcharW m hm.1 hm.2
      obtain ⟨U', hU', hsW', hpW'⟩ := hcharW' m hm.1 hm.2
      obtain ⟨Q, hQ1, hQ2, hQU⟩ := exists_orthogonal_map (hwidth m hm.1 hm.2) hU hU'
      refine ⟨Q, hQ1, hQ2, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · have hUQ : U'ᵀ * Q = Uᵀ := by
          rw [← hQU, Matrix.transpose_mul, Matrix.mul_assoc, hQ1, Matrix.mul_one]
        rw [hsW', hsW, Matrix.smul_mul]
        simp only [Matrix.mul_assoc, hUQ]
      · rw [hpW', hpW, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← hQU, ← Matrix.mul_assoc Qᵀ Q, hQ1, Matrix.one_mul]
    · exact ⟨1, by simp, by simp, fun hm1 hmD ↦ absurd ⟨hm1, hmD⟩ hm⟩
  let Q : (m : ℕ) → Matrix (Fin (dims m)) (Fin (dims m)) ℝ := fun m ↦ (hexQ m).choose
  have hQ1 : ∀ m, (Q m)ᵀ * Q m = 1 := fun m ↦ (hexQ m).choose_spec.1
  have hQ2 : ∀ m, Q m * (Q m)ᵀ = 1 := fun m ↦ (hexQ m).choose_spec.2.1
  have hQsuff : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      suffixProdAux W' m (Nat.le_of_lt hmD) * Q m = suffixProdAux W m (Nat.le_of_lt hmD) :=
    fun m hm1 hmD ↦ ((hexQ m).choose_spec.2.2 hm1 hmD).1
  have hQpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      (Q m)ᵀ * prefixProdAux W' m (Nat.le_of_lt hmD) = prefixProdAux W m (Nat.le_of_lt hmD) :=
    fun m hm1 hmD ↦ ((hexQ m).choose_spec.2.2 hm1 hmD).2
  let Q' : (m : ℕ) → Matrix (Fin (dims m)) (Fin (dims m)) ℝ := fun m ↦
    if 1 ≤ m ∧ m < D then Q m else 1
  have hQ'1 : ∀ m, (Q' m)ᵀ * Q' m = 1 := fun m ↦ by
    dsimp only [Q']; split_ifs
    · exact hQ1 m
    · simp
  have hQ'2 : ∀ m, Q' m * (Q' m)ᵀ = 1 := fun m ↦ by
    dsimp only [Q']; split_ifs
    · exact hQ2 m
    · simp
  let T : WeightTuple D dims ≃ₗ[ℝ] WeightTuple D dims :=
    { toFun := fun Δ k ↦ Q' (k.val + 1) * Δ k * (Q' k.val)ᵀ
      invFun := fun Δ k ↦ (Q' (k.val + 1))ᵀ * Δ k * Q' k.val
      map_add' := fun Δ₁ Δ₂ ↦ by funext k; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Δ ↦ by funext k; simp [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun Δ ↦ by
        funext k; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Q' (k.val + 1))ᵀ (Q' (k.val + 1)), hQ'1, Matrix.one_mul,
          hQ'1, Matrix.mul_one]
      right_inv := fun Δ ↦ by
        funext k; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Q' (k.val + 1)) (Q' (k.val + 1))ᵀ, hQ'2, Matrix.one_mul,
          hQ'2, Matrix.mul_one] }
  refine ⟨T, fun Δ ↦ ?_, fun Δ ↦ ?_⟩
  · rw [weightNormSq_def, weightNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Q' (k.val + 1) * Δ k * (Q' k.val)ᵀ)ᵀ * (Q' (k.val + 1) * Δ k * (Q' k.val)ᵀ)).trace =
      ((Δ k)ᵀ * Δ k).trace
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q' (k.val + 1))ᵀ (Q' (k.val + 1)), hQ'1, Matrix.one_mul,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [hQ'1, Matrix.mul_one]
  · rw [hessianQuadForm_def, hessianQuadForm_def]
    suffices hJ :
        (∑ k : Fin D, suffixProd W' k * (T Δ k) * prefixProd W' k * CFC.sqrt Sx) =
          ∑ k : Fin D, suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx by
      dsimp only
      rw [hJ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change suffixProd W' k * (Q' (k.val + 1) * Δ k * (Q' k.val)ᵀ) * prefixProd W' k * CFC.sqrt Sx =
      suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx
    have hA : suffixProd W' k * Q' (k.val + 1) = suffixProd W k := by
      by_cases hkD : k.val + 1 = D
      · have hnot : ¬(1 ≤ k.val + 1 ∧ k.val + 1 < D) := by omega
        simp only [Q', hnot, ↓reduceIte, Matrix.mul_one]
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
        rw [show k = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext (by dsimp; omega), suffixProd_last,
          suffixProd_last]
      · have hmem : 1 ≤ k.val + 1 ∧ k.val + 1 < D := ⟨by omega, by omega⟩
        simp only [Q', hmem, and_self, ↓reduceIte, suffixProd_def]
        exact hQsuff (k.val + 1) hmem.1 hmem.2
    have hB : (Q' k.val)ᵀ * prefixProd W' k = prefixProd W k := by
      by_cases hk0 : k.val = 0
      · have hnot : ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) < D) := by omega
        simp only [Q', hk0, hnot, ↓reduceIte, Matrix.transpose_one, Matrix.one_mul]
        rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, prefixProd_zero, prefixProd_zero]
      · have hmem : 1 ≤ k.val ∧ k.val < D := ⟨by omega, k.isLt⟩
        simp only [Q', hmem, and_self, ↓reduceIte, prefixProd_def]
        exact hQpref k.val hmem.1 hmem.2
    calc suffixProd W' k * (Q' (k.val + 1) * Δ k * (Q' k.val)ᵀ) * prefixProd W' k * CFC.sqrt Sx
        = (suffixProd W' k * Q' (k.val + 1)) * Δ k * ((Q' k.val)ᵀ * prefixProd W' k) *
            CFC.sqrt Sx := by simp only [Matrix.mul_assoc]
      _ = suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx := by rw [hA, hB]

/-- Theorem 1, Step 4 (`theo:main`, eq. 329 of `main.tex`): `minSharpnessFormula D V Sx` is the
exact global minimum of `linearNetSharpness · Sx` over `{W | networkMap W = V}`. -/
theorem theorem_main_min_sharpness {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    (hSx : Sx.PosDef) (hdims0 : 0 < dims 0) (hdimsD : 0 < dims D)
    (hwidth : ∀ m, 1 ≤ m → m < D → (V * CFC.sqrt Sx).rank ≤ dims m) :
    (∀ W : WeightTuple D dims, networkMap W = V →
      minSharpnessFormula D V Sx ≤ linearNetSharpness W Sx) ∧
    (∃ W : WeightTuple D dims, networkMap W = V ∧
      linearNetSharpness W Sx = minSharpnessFormula D V Sx) := by
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos hdims0 hSx
  refine ⟨fun W hW ↦ lemma_min_sharpness_ge hD hSx.posSemidef hSx_tr hdimsD hW, ?_⟩
  by_cases hV : V * CFC.sqrt Sx = 0
  · have hV0 : V = 0 := by
      calc V = (V * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹ := by
            rw [Matrix.mul_assoc, posDef_sqrt_mul_inv hSx, Matrix.mul_one]
        _ = 0 := by rw [hV, Matrix.zero_mul]
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · rw [hV0, prefixProdAux_last (by omega : 1 ≤ D)]
      have hcast0 : castRows (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
          (0 : Matrix (Fin (dims (D - 1 + 1))) (Fin (dims (D - 1))) ℝ) = 0 := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
        simp [castRows_rfl]
      rw [hcast0, Matrix.zero_mul]
    · have hexp : 2 * ((D : ℝ) - 1) / (D : ℝ) ≠ 0 := by
        have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          linarith
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        positivity
      rw [minSharpnessFormula_def, hV, Matrix.nuclearNorm_zero, Real.zero_rpow hexp, mul_zero,
        zero_mul, linearNetSharpness_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k.val = 0
      · have hk1D : k.val + 1 < D := by omega
        have hs0 : suffixProd (fun _ ↦ 0 : WeightTuple D dims) k = 0 := by
          rw [suffixProd_def, suffixProdAux_lt _ hk1D, Matrix.mul_zero]
        rw [hs0]; simp
      · have hp0 : prefixProd (fun _ ↦ 0 : WeightTuple D dims) k = 0 := by
          rw [prefixProd_def]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have : prefixProdAux (fun _ ↦ 0 : WeightTuple D dims) (m + 1) (by omega) = 0 := by
            rw [prefixProdAux_succ, Matrix.zero_mul]
          have hcongr : ∀ {a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) (hab : a = b),
              prefixProdAux (fun _ ↦ 0 : WeightTuple D dims) b hb = 0 →
              prefixProdAux (fun _ ↦ 0 : WeightTuple D dims) a ha = 0 := by
            rintro a _ ha hb rfl h0; exact h0
          exact hcongr _ _ hm this
        rw [hp0]; simp
  · obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos (V * CFC.sqrt Sx)
    have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
    have : Nonempty (Fin (V * CFC.sqrt Sx).rank) := ⟨⟨0, rank_pos_of_ne_zero hV⟩⟩
    exact ⟨minSharpnessWeights hD Sx L σ R'ᵀ (fun k ↦ stdFrame (dims k) _),
      lemma_min_sharpness_achieved hD hSx hL hR hσ hSVD
        (fun m hm1 hmD ↦ stdFrame_transpose_mul_self (hwidth m hm1 hmD))⟩

/-- Immediate corollary of Theorem 1: the minimal sharpness `T_min` never exceeds the SGD sharpness
`T(θ)` (`minSharpnessFormula D V Sx ≤ sgdSharpnessFormula D V Sx Seps`). -/
theorem minSharpnessFormula_le_sgdSharpnessFormula {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ}
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    (hSx : Sx.PosDef) (hSeps : Seps.PosDef) (hV' : effectiveTeacher V Sx Seps ≠ 0)
    (hwidth : ∀ m, 1 ≤ m → m < D → (effectiveTeacher V Sx Seps).rank ≤ dims m) :
    minSharpnessFormula D V Sx ≤ sgdSharpnessFormula D V Sx Seps := by
  obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos (effectiveTeacher V Sx Seps)
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  have : Nonempty (Fin (effectiveTeacher V Sx Seps).rank) := ⟨⟨0, rank_pos_of_ne_zero hV'⟩⟩
  have hdimsD : 0 < dims D := pos_of_orthonormal_cols hL
  have hSx_tr : 0 < Sx.trace := posDef_trace_pos (pos_of_orthonormal_rows hR) hSx
  have hSeps_tr : 0 < Seps.trace := posDef_trace_pos hdimsD hSeps
  obtain ⟨hnet, hfluc⟩ := lemma_deep_linear_achieved hD hSx hSeps hL hR hσ hSVD
    (U := fun k ↦ stdFrame (dims k) _)
    (fun m hm1 hmD ↦ stdFrame_transpose_mul_self (hwidth m hm1 hmD))
  have hmin : ∀ W' : WeightTuple D dims, networkMap W' = V →
      linearNetFluctuation (sgdSolutionWeights hD Sx Seps L σ R'ᵀ
        (fun k ↦ stdFrame (dims k) _)) Sx Seps ≤ linearNetFluctuation W' Sx Seps := fun W' hW' ↦ by
    rw [hfluc]
    exact lemma_deep_linear_fluctuation_ge hD hSx.posSemidef hSeps.posSemidef hSx_tr hSeps_tr hW'
  rw [← theorem_main_sharpness hD hSx hSeps hV' hwidth hnet hmin]
  exact lemma_min_sharpness_ge hD hSx.posSemidef hSx_tr hdimsD hnet

end Papers.arxiv_2602_05065

end
