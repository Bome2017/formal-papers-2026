module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.FactorConstruction
public import Papers.arxiv_2605_12756.CirculantSymmetry

/-!
# Symmetry Transfer I: Cyclic-Shift Symmetry and Circulant Geometry

Formalization of the cyclic-shift symmetry transfer theorem (`\label{thm:single_block_cyclic}`) of
`arXiv:2605.12756`: for a circulant target distribution matrix `Y = circulantTargetMatrix y` with
nonuniform base distribution `y : Fin m → ℝ`, `m ≤ d`, and `HasActiveConstraints Y E_W E_H d`,
every global minimizer `(WStar, HStar)` satisfies:

1. `ZStar := WStar * HStar` is circulant with generating vector `zStar` solving the reduced convex
   problem minimizing `z ↦ crossEntropyLoss (Finset.univ.softmax z) y` over the convex DFT `ℓ₁`
   ball `{z : Fin m → ℝ | dftL1Norm z ≤ √(E_W * E_H)}`.
2. `WStar * WStarᵀ = √(E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ)` and
   `HStarᵀ * HStar = √(E_H / E_W) • CFC.sqrt (ZStar * ZStarᵀ)`, where `CFC.sqrt (ZStar * ZStarᵀ)`
   is circulant.
3. Conversely, every reduced convex minimizer lifts to a global minimizer with circulant logit
   matrix, establishing equivalence between the original nonconvex problem, the circulant-restricted
   problem, and the reduced convex problem.

## Main declarations

- **DFT `ℓ₁`-norm and convex constraint**: `dftL1Norm`, `dftL1Norm_def`,
  `dftL1Norm_eq_nuclearNorm_circulant`, `dftL1Norm_nonneg`, `dftL1Norm_smul`,
  `dftL1Norm_add_le`, `convexOn_dftL1Norm`, `convex_dftL1Ball`.
- **Cyclic reduction and lifting**: `layerPeeledObj_circulantTarget_eq_sum`,
  `layerPeeledObj_circulantTarget_circulant`, `circulantAverage_eq_circulant_aligned_mean`,
  `exists_circulant_obj_le_of_isFeasiblePair`, `exists_isGlobalMinimizer_circulant_of_reduced`.
- **Main theorem & equivalences**: `optimal_embeddings_cyclic`,
  `isGlobalMinimizer_iff_circulant_reduced`, `isGlobalMinimizer_iff_circulant_restricted`.
- **Witnesses**: `dftL1Norm_fin2_witness`, `optimal_embeddings_cyclic_fin3_witness`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):
- `\label{eq:prob_original}`, `\label{eq:prob_circulant}`:
  `isGlobalMinimizer_iff_circulant_restricted`.
- `\label{thm:single_block_cyclic}` (Steps 1–5 and convex reduction): `dftL1Norm`,
  `convex_dftL1Ball`, `optimal_embeddings_cyclic`,
  `exists_isGlobalMinimizer_circulant_of_reduced`, `isGlobalMinimizer_iff_circulant_reduced`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. DFT `ℓ₁`-Norm and Convex Feasibility Ball -/

section DftL1Norm

/-- The DFT `ℓ₁`-norm
$\sum_{k=0}^{m-1} \left|\sum_{l=0}^{m-1} z_l e^{-2\pi \mathrm{i} k l / m}\right|$
of a real vector `z : Fin m → ℝ`, coinciding with `nuclearNorm (Matrix.circulant z)`. -/
noncomputable def dftL1Norm {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m,
    ‖∑ l : Fin m,
      (z l : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)‖

/-- Definitional expansion of `dftL1Norm`. -/
lemma dftL1Norm_def {m : ℕ} (z : Fin m → ℝ) :
    dftL1Norm z =
      ∑ k : Fin m,
        ‖∑ l : Fin m,
          (z l : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / m)‖ :=
  rfl

/-- `dftL1Norm z` equals `nuclearNorm (Matrix.circulant z)`. -/
theorem dftL1Norm_eq_nuclearNorm_circulant {m : ℕ} (z : Fin m → ℝ) :
    dftL1Norm z = nuclearNorm (Matrix.circulant z) := by
  rw [dftL1Norm_def, nuclearNorm_circulant]

/-- `dftL1Norm` is always nonnegative. -/
theorem dftL1Norm_nonneg {m : ℕ} (z : Fin m → ℝ) : 0 ≤ dftL1Norm z := by
  rw [dftL1Norm_eq_nuclearNorm_circulant]
  exact nuclearNorm_nonneg _

/-- Absolute homogeneity of `dftL1Norm`. -/
theorem dftL1Norm_smul {m : ℕ} (c : ℝ) (z : Fin m → ℝ) :
    dftL1Norm (c • z) = |c| * dftL1Norm z := by
  rw [dftL1Norm_eq_nuclearNorm_circulant, dftL1Norm_eq_nuclearNorm_circulant,
    Matrix.circulant_smul, nuclearNorm_smul]

/-- Triangle inequality for `dftL1Norm`. -/
theorem dftL1Norm_add_le {m : ℕ} (z₁ z₂ : Fin m → ℝ) :
    dftL1Norm (z₁ + z₂) ≤ dftL1Norm z₁ + dftL1Norm z₂ := by
  rw [dftL1Norm_eq_nuclearNorm_circulant, dftL1Norm_eq_nuclearNorm_circulant,
    dftL1Norm_eq_nuclearNorm_circulant, Matrix.circulant_add]
  exact nuclearNorm_add_le _ _

/-- `dftL1Norm` is convex on `Fin m → ℝ`. -/
theorem convexOn_dftL1Norm (m : ℕ) :
    ConvexOn ℝ (Set.univ : Set (Fin m → ℝ)) dftL1Norm := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ ?_⟩
  refine (dftL1Norm_add_le (a • z₁) (b • z₂)).trans_eq ?_
  rw [dftL1Norm_smul, dftL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  rfl

/-- The DFT `ℓ₁` ball `{z : Fin m → ℝ | dftL1Norm z ≤ B}` is convex for every `B : ℝ`. -/
theorem convex_dftL1Ball {m : ℕ} (B : ℝ) :
    Convex ℝ {z : Fin m → ℝ | dftL1Norm z ≤ B} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  calc
    dftL1Norm (a • z₁ + b • z₂)
        ≤ dftL1Norm (a • z₁) + dftL1Norm (b • z₂) := dftL1Norm_add_le _ _
    _ = a * dftL1Norm z₁ + b * dftL1Norm z₂ := by
          rw [dftL1Norm_smul, dftL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * B + b * B :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = B := by rw [← add_mul, hab, one_mul]

end DftL1Norm

/-! ### 2. Cyclic Symmetrization and Reduced Convex Lifting -/

section CyclicReduction

/-- Evaluating `layerPeeledObj (circulantTargetMatrix y) W H` via the inversely aligned columns
`fun i ↦ (W * H) (i + j) j`. -/
theorem layerPeeledObj_circulantTarget_eq_sum {m d : ℕ} (y : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin m) ℝ) :
    layerPeeledObj (circulantTargetMatrix y) W H =
      ∑ j : Fin m, ceSoftmaxFun y (fun i ↦ (W * H) (i + j) j) := by
  rw [layerPeeledObj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : NeZero m := ⟨j.pos.ne'⟩
  have hcol : (fun i ↦ softmaxCols (W * H) i j) =
      Finset.univ.softmax ((fun i ↦ (W * H) (i + j) j) ∘ Equiv.subRight j) := by
    ext i
    rw [softmaxCols_apply]
    congr 1
    ext k
    simp [Equiv.subRight_apply]
  have htar : (fun i ↦ circulantTargetMatrix y i j) = y ∘ Equiv.subRight j := by
    ext i
    simp [circulantTargetMatrix_apply, Equiv.subRight_apply]
  rw [hcol, htar, crossEntropyLoss_softmax_comp_equiv]
  rfl

/-- When `W * H = Matrix.circulant z`, `layerPeeledObj (circulantTargetMatrix y) W H` simplifies to
`(m : ℝ) * crossEntropyLoss (Finset.univ.softmax z) y`. -/
theorem layerPeeledObj_circulantTarget_circulant {m d : ℕ} (y z : Fin m → ℝ)
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hWH : W * H = Matrix.circulant z) :
    layerPeeledObj (circulantTargetMatrix y) W H =
      (m : ℝ) * crossEntropyLoss (Finset.univ.softmax z) y := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [layerPeeledObj_def]
  · have : NeZero m := ⟨hm⟩
    rw [layerPeeledObj_circulantTarget_eq_sum, hWH]
    simp only [Matrix.circulant_apply, add_sub_cancel_right, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rfl

/-- `circulantAverage Z` equals `Matrix.circulant` of the average aligned column
`(m : ℝ)⁻¹ • ∑ j : Fin m, fun i ↦ Z (i + j) j`. -/
theorem circulantAverage_eq_circulant_aligned_mean {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    circulantAverage Z =
      Matrix.circulant ((m : ℝ)⁻¹ • ∑ j : Fin m, fun i ↦ Z (i + j) j) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim _ _
  · have hm_nz : NeZero m := ⟨hm⟩
    ext i j
    rw [circulantAverage_apply, Matrix.circulant_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.subLeft j) _ _ fun t ↦ ?_
    simp only [Equiv.subLeft_apply]
    rw [show i - t = i - j + (j - t) by abel]

/-- Steps 1–2 symmetrization bound: for any feasible `(W, H)` and simplex weight `y`, the mean
aligned logit vector `zBar` satisfies `dftL1Norm zBar ≤ √(E_W * E_H)` and has no larger objective
than `(W, H)`. -/
theorem exists_circulant_obj_le_of_isFeasiblePair {m d : ℕ} {y : Fin m → ℝ}
    (hy : Finset.univ.IsSimplexWeightOn y) {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) :
    ∃ zBar : Fin m → ℝ,
      dftL1Norm zBar ≤ Real.sqrt (E_W * E_H) ∧
      (m : ℝ) * crossEntropyLoss (Finset.univ.softmax zBar) y ≤
        layerPeeledObj (circulantTargetMatrix y) W H := by
  obtain ⟨i₀, _⟩ := hy.nonempty
  have hm_pos : 0 < m := i₀.pos
  let Z : Matrix (Fin m) (Fin m) ℝ := W * H
  let z : Fin m → Fin m → ℝ := fun j i ↦ Z (i + j) j
  let zBar : Fin m → ℝ := (m : ℝ)⁻¹ • ∑ j : Fin m, z j
  refine ⟨zBar, ?_, ?_⟩
  · have hprod_sq : ‖W‖ ^ 2 * ‖H‖ ^ 2 ≤ E_W * E_H :=
      mul_le_mul hfeas.1 hfeas.2 (sq_nonneg _) (le_trans (sq_nonneg _) hfeas.1)
    have hprod_le : ‖W‖ * ‖H‖ ≤ Real.sqrt (E_W * E_H) := by
      have hsq := Real.sqrt_le_sqrt hprod_sq
      rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsq
    calc
      dftL1Norm zBar = nuclearNorm (Matrix.circulant zBar) :=
        dftL1Norm_eq_nuclearNorm_circulant zBar
      _ = nuclearNorm (circulantAverage Z) := by
            rw [circulantAverage_eq_circulant_aligned_mean Z]
      _ ≤ nuclearNorm Z := nuclearNorm_circulantAverage_le Z
      _ ≤ ‖W‖ * ‖H‖ := nuclearNorm_mul_le_frobenius W H
      _ ≤ Real.sqrt (E_W * E_H) := hprod_le
  · rw [layerPeeledObj_circulantTarget_eq_sum]
    simpa only [ceSoftmaxFun_def, crossEntropyLoss_def] using
      mul_ceSoftmaxFun_average_le_sum hm_pos hm_pos hy.2 z

/-- Lifting any solution `zStar` of the reduced convex problem (`dftL1Norm z ≤ √(E_W * E_H)`) to a
global minimizer `(W, H)` of the original layer-peeled problem with `W * H = Matrix.circulant zStar`
and objective `(m : ℝ) * crossEntropyLoss (Finset.univ.softmax zStar) y`. -/
theorem exists_isGlobalMinimizer_circulant_of_reduced {m d : ℕ} {y : Fin m → ℝ}
    (hy : Finset.univ.IsSimplexWeightOn y) (hmd : m ≤ d)
    {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H) {zStar : Fin m → ℝ}
    (hz_feas : dftL1Norm zStar ≤ Real.sqrt (E_W * E_H))
    (hz_min : ∀ z : Fin m → ℝ, dftL1Norm z ≤ Real.sqrt (E_W * E_H) →
      crossEntropyLoss (Finset.univ.softmax zStar) y ≤
        crossEntropyLoss (Finset.univ.softmax z) y) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin m) ℝ),
      IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H W H ∧
      W * H = Matrix.circulant zStar ∧
      layerPeeledObj (circulantTargetMatrix y) W H =
        (m : ℝ) * crossEntropyLoss (Finset.univ.softmax zStar) y := by
  have hnn : nuclearNorm (Matrix.circulant zStar) ≤ Real.sqrt (E_W * E_H) := by
    rwa [← dftL1Norm_eq_nuclearNorm_circulant]
  obtain ⟨W, H, hfeas, hWH⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows (Matrix.circulant zStar) hmd hEW hEH hnn
  have hobj : layerPeeledObj (circulantTargetMatrix y) W H =
      (m : ℝ) * crossEntropyLoss (Finset.univ.softmax zStar) y :=
    layerPeeledObj_circulantTarget_circulant y zStar hWH
  refine ⟨W, H, ⟨hfeas, fun W' H' hfeas' ↦ ?_⟩, hWH, hobj⟩
  obtain ⟨zBar, hzBar_feas, hzBar_le⟩ := exists_circulant_obj_le_of_isFeasiblePair hy hfeas'
  have hce := mul_le_mul_of_nonneg_left (hz_min zBar hzBar_feas) (Nat.cast_nonneg m)
  linarith

end CyclicReduction

/-! ### 3. Main Theorem (`\label{thm:single_block_cyclic}`) and Equivalences -/

section MainTheorem

private lemma isCirculant_of_isGlobalMinimizer_circulantTarget {m d : ℕ} {y : Fin m → ℝ}
    (hy : IsNonuniformDist y) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H WStar HStar) :
    ∃ zStar : Fin m → ℝ, WStar * HStar = Matrix.circulant zStar := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega) (two_le_of_isNonuniformDist hy)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hEW : 0 < E_W := hact.1
  have hEH : 0 < E_H := hact.2.1
  let ZStar : Matrix (Fin m) (Fin m) ℝ := WStar * HStar
  let z : Fin m → Fin m → ℝ := fun j i ↦ ZStar (i + j) j
  let zBar : Fin m → ℝ := (m : ℝ)⁻¹ • ∑ j : Fin m, z j
  have hprod_le : nuclearNorm ZStar ≤ Real.sqrt (E_W * E_H) := by
    have hsq : ‖WStar‖ ^ 2 * ‖HStar‖ ^ 2 ≤ E_W * E_H :=
      mul_le_mul hmin.1.1 hmin.1.2 (sq_nonneg _) (le_trans (sq_nonneg _) hmin.1.1)
    have hnorm : ‖WStar‖ * ‖HStar‖ ≤ Real.sqrt (E_W * E_H) := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    exact (nuclearNorm_mul_le_frobenius WStar HStar).trans hnorm
  have hZbar_nn : nuclearNorm (Matrix.circulant zBar) ≤ Real.sqrt (E_W * E_H) := by
    rw [← circulantAverage_eq_circulant_aligned_mean ZStar]
    exact (nuclearNorm_circulantAverage_le ZStar).trans hprod_le
  obtain ⟨Wtilde, Htilde, hfeas_tilde, hWH_tilde⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows (Matrix.circulant zBar) hmd hEW hEH hZbar_nn
  have hjensen :
      (m : ℝ) * ceSoftmaxFun y zBar ≤ ∑ j : Fin m, ceSoftmaxFun y (z j) :=
    mul_ceSoftmaxFun_average_le_sum hm_pos hm_pos hy.1.2 z
  have hobj_tilde :
      layerPeeledObj (circulantTargetMatrix y) Wtilde Htilde = (m : ℝ) * ceSoftmaxFun y zBar := by
    rw [layerPeeledObj_circulantTarget_circulant y zBar hWH_tilde]; rfl
  have hobj_star :
      layerPeeledObj (circulantTargetMatrix y) WStar HStar = ∑ j : Fin m, ceSoftmaxFun y (z j) :=
    layerPeeledObj_circulantTarget_eq_sum y WStar HStar
  have hle_min : layerPeeledObj (circulantTargetMatrix y) WStar HStar ≤
      layerPeeledObj (circulantTargetMatrix y) Wtilde Htilde := hmin.2 Wtilde Htilde hfeas_tilde
  have heq_jensen :
      ∑ j : Fin m, ceSoftmaxFun y (z j) = (m : ℝ) * ceSoftmaxFun y zBar := by
    linarith
  obtain ⟨z₀, hz₀_mem, hshift⟩ :=
    eq_add_const_of_sum_ceSoftmaxFun_eq hm_pos hm_pos hy.1.2 z heq_jensen
  choose β hβ using hshift
  have hZ_decomp : ZStar = Matrix.circulant z₀ + Matrix.vecMulVec (fun _ ↦ 1) β := by
    ext i j
    have hzj := congrFun (hβ j) (i - j)
    simp only [z, sub_add_cancel, Pi.add_apply] at hzj
    rw [hzj, Matrix.add_apply, Matrix.circulant_apply, Matrix.vecMulVec_apply, one_mul]
  have hβ_zero : β = 0 := by
    by_contra hβ_ne
    have hN_sum : ∀ j : Fin m, ∑ i : Fin m, Matrix.circulant z₀ i j = 0 := fun j ↦ by
      simp only [Matrix.circulant_apply]
      rw [Fintype.sum_equiv (Equiv.subRight j) (fun i ↦ z₀ (i - j)) z₀ fun _ ↦ rfl]
      exact mem_zeroSumSubspace_iff.mp hz₀_mem
    have hlt_nn : nuclearNorm (Matrix.circulant z₀) < nuclearNorm ZStar := by
      rw [hZ_decomp]
      exact nuclearNorm_lt_nuclearNorm_add_const_vecMulVec hm_pos hN_sum hβ_ne
    have hrank_N : (Matrix.circulant z₀).rank ≤ d :=
      le_trans (by simpa using (Matrix.circulant z₀).rank_le_card_height) hmd
    obtain ⟨W', H', hWH', hW'lt, hH'lt⟩ :=
      exists_feasiblePair_of_nuclearNorm_lt (Matrix.circulant z₀) hrank_N hEW hEH
        (hlt_nn.trans_le hprod_le)
    have hobj' : layerPeeledObj (circulantTargetMatrix y) W' H' =
        layerPeeledObj (circulantTargetMatrix y) WStar HStar := by
      rw [layerPeeledObj_circulantTarget_circulant y z₀ hWH', hobj_star]
      have hterm (j : Fin m) : ceSoftmaxFun y (z j) = ceSoftmaxFun y z₀ := by
        rw [hβ j]; exact ceSoftmaxFun_add_const_vec y z₀ (β j)
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl
    have hmin' : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H W' H' :=
      ⟨⟨hW'lt.le, hH'lt.le⟩, fun W'' H'' h'' ↦ hobj'.symm ▸ hmin.2 W'' H'' h''⟩
    have hsat := (hact.2.2 W' H' hmin').1
    linarith
  refine ⟨z₀, ?_⟩
  change ZStar = Matrix.circulant z₀
  rw [hZ_decomp, hβ_zero]
  ext i j
  simp

private lemma gram_factors_of_active_isGlobalMinimizer {m d : ℕ} {y : Fin m → ℝ}
    (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H WStar HStar)
    {zStar : Fin m → ℝ} (hcirc : WStar * HStar = Matrix.circulant zStar) :
    WStar * WStarᵀ = Real.sqrt (E_W / E_H) • CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ) ∧
      HStarᵀ * HStar = Real.sqrt (E_H / E_W) • CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ) ∧
      IsCirculantMatrix (CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ)) := by
  have hEW : 0 < E_W := hact.1
  have hEH : 0 < E_H := hact.2.1
  obtain ⟨hW_sq, hH_sq⟩ := hact.2.2 WStar HStar hmin
  have hW_ne : WStar ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at hW_sq; linarith
  have hH_ne : HStar ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at hH_sq; linarith
  have hW_norm : ‖WStar‖ = Real.sqrt E_W := by
    rw [← hW_sq, Real.sqrt_sq (norm_nonneg _)]
  have hH_norm : ‖HStar‖ = Real.sqrt E_H := by
    rw [← hH_sq, Real.sqrt_sq (norm_nonneg _)]
  have hprod_norm : ‖WStar‖ * ‖HStar‖ = Real.sqrt (E_W * E_H) := by
    rw [hW_norm, hH_norm, ← Real.sqrt_mul hEW.le]
  let ZStar : Matrix (Fin m) (Fin m) ℝ := WStar * HStar
  have hnn_eq_prod : nuclearNorm ZStar = ‖WStar‖ * ‖HStar‖ := by
    refine le_antisymm (nuclearNorm_mul_le_frobenius WStar HStar) ?_
    by_contra hlt
    push Not at hlt
    rw [hprod_norm] at hlt
    have hrank : ZStar.rank ≤ d :=
      le_trans (by simpa using ZStar.rank_le_card_height) hmd
    obtain ⟨W', H', hWH', hW'lt, hH'lt⟩ :=
      exists_feasiblePair_of_nuclearNorm_lt ZStar hrank hEW hEH hlt
    have hobj' : layerPeeledObj (circulantTargetMatrix y) W' H' =
        layerPeeledObj (circulantTargetMatrix y) WStar HStar :=
      layerPeeledObj_eq_of_mul_eq _ hWH'
    have hmin' : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H W' H' :=
      ⟨⟨hW'lt.le, hH'lt.le⟩, fun W'' H'' h'' ↦ hobj'.symm ▸ hmin.2 W'' H'' h''⟩
    have hsat := (hact.2.2 W' H' hmin').1
    linarith
  obtain ⟨U₀, V₀, Q, σW, σH, k, hk, hU₀, hV₀, hQ, hσH_pos, hσW, hW_eq, hH_eq, hWH_eq⟩ :=
    exists_compactSVD_of_nuclearNorm_mul_eq_frobenius hW_ne hH_ne hnn_eq_prod
  have hWWt : WStar * WStarᵀ = U₀ * Matrix.diagonal (fun i ↦ σW i * σW i) * U₀ᵀ := by
    have h1 : WStar * WStarᵀ =
        U₀ * (Matrix.diagonal σW * (Qᵀ * Q) * Matrix.diagonal σW) * U₀ᵀ := by
      conv_lhs => rw [hW_eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [h1, hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hHtH : HStarᵀ * HStar = V₀ * Matrix.diagonal (fun i ↦ σH i * σH i) * V₀ᵀ := by
    have h1 : HStarᵀ * HStar =
        V₀ * (Matrix.diagonal σH * (Qᵀ * Q) * Matrix.diagonal σH) * V₀ᵀ := by
      conv_lhs => rw [hH_eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [h1, hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have htrW : E_W = ∑ i : Fin ZStar.rank, σW i * σW i := by
    calc
      E_W = ‖WStar‖ ^ 2 := hW_sq.symm
      _ = (WStar * WStarᵀ).trace := by
            rw [← Matrix.frobeniusBilin_self_eq_norm_sq,
              Matrix.frobeniusBilin_eq_trace_mul_transpose]
      _ = (U₀ᵀ * (U₀ * Matrix.diagonal (fun i ↦ σW i * σW i))).trace := by
            rw [hWWt, Matrix.trace_mul_comm]
      _ = ∑ i : Fin ZStar.rank, σW i * σW i := by
            rw [← Matrix.mul_assoc, hU₀, Matrix.one_mul, Matrix.trace_diagonal]
  have htrH : E_H = ∑ i : Fin ZStar.rank, σH i * σH i := by
    calc
      E_H = ‖HStar‖ ^ 2 := hH_sq.symm
      _ = (HStarᵀ * HStar).trace := by
            rw [← Matrix.frobeniusBilin_self_eq_norm_sq,
              Matrix.frobeniusBilin_eq_trace_transpose_mul]
      _ = (V₀ᵀ * (V₀ * Matrix.diagonal (fun i ↦ σH i * σH i))).trace := by
            rw [hHtH, Matrix.trace_mul_comm]
      _ = ∑ i : Fin ZStar.rank, σH i * σH i := by
            rw [← Matrix.mul_assoc, hV₀, Matrix.one_mul, Matrix.trace_diagonal]
  have hk_sq : k ^ 2 = E_W / E_H := by
    have hmul : E_W = k ^ 2 * E_H := by
      rw [htrW, htrH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσW i]
      ring
    exact eq_div_of_mul_eq hEH.ne' hmul.symm
  have hk_eq : k = Real.sqrt (E_W / E_H) := by
    rw [← hk_sq, Real.sqrt_sq hk.le]
  have hk_inv_eq : k⁻¹ = Real.sqrt (E_H / E_W) := by
    rw [hk_eq, ← Real.sqrt_inv, inv_div]
  let σ : Fin ZStar.rank → ℝ := fun i ↦ σW i * σH i
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦
    mul_nonneg (hσW i ▸ mul_nonneg hk.le (hσH_pos i).le) (hσH_pos i).le
  have hdiagW : Matrix.diagonal (fun i ↦ σW i * σW i) = k • Matrix.diagonal σ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [σ, hσW]; ring
    · simp [hij]
  have hdiagH : Matrix.diagonal (fun i ↦ σH i * σH i) = k⁻¹ • Matrix.diagonal σ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, σ, hσW]
      rw [← mul_assoc, inv_mul_cancel_left₀ hk.ne']
    · simp [hij]
  have hsym := svd_factor_symmetry_compact (Z := ZStar) ⟨zStar, hcirc⟩ hU₀ hV₀ hσ_nn hWH_eq
  refine ⟨?_, ?_, hsym.2.2.2⟩
  · rw [hWWt, hdiagW, Matrix.mul_smul, Matrix.smul_mul, ← hk_eq, hsym.2.1]
  · rw [hHtH, hdiagH, Matrix.mul_smul, Matrix.smul_mul, ← hk_inv_eq, hsym.2.2.1]

/-- **Optimal Embeddings for the Cyclic-Shift Group** (`\label{thm:single_block_cyclic}`): for
`m ≤ d`, a nonuniform distribution `y : Fin m → ℝ`, and `HasActiveConstraints` on
`Y = circulantTargetMatrix y`, every global minimizer `(WStar, HStar)` has a circulant logit
product `ZStar := WStar * HStar` whose first column `zStar` solves the reduced convex DFT `ℓ₁`
program, and the Gram matrices satisfy
`WStar * WStarᵀ = √(E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ)` and
`HStarᵀ * HStar = √(E_H / E_W) • CFC.sqrt (ZStar * ZStarᵀ)` with `CFC.sqrt (ZStar * ZStarᵀ)`
circulant. -/
theorem optimal_embeddings_cyclic {m d : ℕ} {y : Fin m → ℝ} (hy : IsNonuniformDist y)
    (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H WStar HStar) :
    let ZStar := WStar * HStar
    ∃ zStar : Fin m → ℝ,
      ZStar = Matrix.circulant zStar ∧
      (∀ j : Fin m, (fun i ↦ ZStar i j) = (shiftPermMatrix m ^ j.1) *ᵥ zStar) ∧
      (dftL1Norm zStar ≤ Real.sqrt (E_W * E_H) ∧
        ∀ z : Fin m → ℝ, dftL1Norm z ≤ Real.sqrt (E_W * E_H) →
          crossEntropyLoss (Finset.univ.softmax zStar) y ≤
            crossEntropyLoss (Finset.univ.softmax z) y) ∧
      WStar * WStarᵀ = Real.sqrt (E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ) ∧
      HStarᵀ * HStar = Real.sqrt (E_H / E_W) • CFC.sqrt (ZStar * ZStarᵀ) ∧
      IsCirculantMatrix (CFC.sqrt (ZStar * ZStarᵀ)) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega) (two_le_of_isNonuniformDist hy)
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hEW : 0 < E_W := hact.1
  have hEH : 0 < E_H := hact.2.1
  obtain ⟨zStar, hzStar⟩ := isCirculant_of_isGlobalMinimizer_circulantTarget hy hmd hact hmin
  have hcols : ∀ j : Fin m, (fun i ↦ (WStar * HStar) i j) = (shiftPermMatrix m ^ j.1) *ᵥ zStar :=
    fun j ↦ by
      rw [hzStar, shiftPermMatrix_pow_val_mulVec]
      rfl
  have hzStar_feas : dftL1Norm zStar ≤ Real.sqrt (E_W * E_H) := by
    have hsq : ‖WStar‖ ^ 2 * ‖HStar‖ ^ 2 ≤ E_W * E_H :=
      mul_le_mul hmin.1.1 hmin.1.2 (sq_nonneg _) (le_trans (sq_nonneg _) hmin.1.1)
    have hnorm : ‖WStar‖ * ‖HStar‖ ≤ Real.sqrt (E_W * E_H) := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    rw [dftL1Norm_eq_nuclearNorm_circulant, ← hzStar]
    exact (nuclearNorm_mul_le_frobenius WStar HStar).trans hnorm
  have hzStar_opt : ∀ z : Fin m → ℝ, dftL1Norm z ≤ Real.sqrt (E_W * E_H) →
      crossEntropyLoss (Finset.univ.softmax zStar) y ≤
        crossEntropyLoss (Finset.univ.softmax z) y := by
    intro z hz
    rw [dftL1Norm_eq_nuclearNorm_circulant] at hz
    obtain ⟨W', H', hfeas', hWH'⟩ :=
      exists_feasiblePair_of_nuclearNorm_le_of_le_rows (Matrix.circulant z) hmd hEW hEH hz
    have hle := hmin.2 W' H' hfeas'
    rw [layerPeeledObj_circulantTarget_circulant y zStar hzStar,
      layerPeeledObj_circulantTarget_circulant y z hWH'] at hle
    exact le_of_mul_le_mul_left hle hmR_pos
  obtain ⟨hWWt, hHtH, hcirc_sqrt⟩ :=
    gram_factors_of_active_isGlobalMinimizer hmd hact hmin hzStar
  exact ⟨zStar, hzStar, hcols, ⟨hzStar_feas, hzStar_opt⟩, hWWt, hHtH, hcirc_sqrt⟩

/-- **Equivalence with the reduced convex problem**: under `IsNonuniformDist y`, `m ≤ d`, and
`HasActiveConstraints`, `(W, H)` is a global minimizer of the original nonconvex problem if and
only if it is feasible and `W * H = Matrix.circulant zStar` for a minimizer `zStar` of the reduced
convex DFT `ℓ₁` program. -/
theorem isGlobalMinimizer_iff_circulant_reduced {m d : ℕ} {y : Fin m → ℝ}
    (hy : IsNonuniformDist y) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin m) ℝ) :
    IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H W H ↔
      IsFeasiblePair E_W E_H W H ∧
      ∃ zStar : Fin m → ℝ,
        W * H = Matrix.circulant zStar ∧
        dftL1Norm zStar ≤ Real.sqrt (E_W * E_H) ∧
        ∀ z : Fin m → ℝ, dftL1Norm z ≤ Real.sqrt (E_W * E_H) →
          crossEntropyLoss (Finset.univ.softmax zStar) y ≤
            crossEntropyLoss (Finset.univ.softmax z) y := by
  constructor
  · intro hmin
    obtain ⟨zStar, hzStar, -, hred, -⟩ := optimal_embeddings_cyclic hy hmd hact hmin
    exact ⟨hmin.1, zStar, hzStar, hred.1, hred.2⟩
  · rintro ⟨hfeas, zStar, hWH, -, hz_min⟩
    refine ⟨hfeas, fun W' H' hfeas' ↦ ?_⟩
    obtain ⟨zBar, hzBar_feas, hzBar_le⟩ := exists_circulant_obj_le_of_isFeasiblePair hy.1 hfeas'
    rw [layerPeeledObj_circulantTarget_circulant y zStar hWH]
    have hce := mul_le_mul_of_nonneg_left (hz_min zBar hzBar_feas) (Nat.cast_nonneg m)
    linarith

/-- **Coincidence of original and circulant-restricted minimizer sets** (`\label{eq:prob_original}`
and `\label{eq:prob_circulant}`): under `IsNonuniformDist y`, `m ≤ d`, and `HasActiveConstraints`,
`(W, H)` is a global minimizer of the original problem iff it is feasible, `W * H` is circulant,
and it minimizes the objective among all feasible pairs with circulant product. -/
theorem isGlobalMinimizer_iff_circulant_restricted {m d : ℕ} {y : Fin m → ℝ}
    (hy : IsNonuniformDist y) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin m) ℝ) :
    IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H W H ↔
      IsFeasiblePair E_W E_H W H ∧ IsCirculantMatrix (W * H) ∧
      ∀ (W' : Matrix (Fin m) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin m) ℝ),
        IsFeasiblePair E_W E_H W' H' → IsCirculantMatrix (W' * H') →
          layerPeeledObj (circulantTargetMatrix y) W H ≤
            layerPeeledObj (circulantTargetMatrix y) W' H' := by
  constructor
  · intro hmin
    obtain ⟨zStar, hzStar, -⟩ := optimal_embeddings_cyclic hy hmd hact hmin
    exact ⟨hmin.1, ⟨zStar, hzStar⟩, fun W' H' hfeas' _ ↦ hmin.2 W' H' hfeas'⟩
  · rintro ⟨hfeas, -, hmin_circ⟩
    refine ⟨hfeas, fun W' H' hfeas' ↦ ?_⟩
    obtain ⟨zBar, hzBar_feas, hzBar_le⟩ := exists_circulant_obj_le_of_isFeasiblePair hy.1 hfeas'
    rw [dftL1Norm_eq_nuclearNorm_circulant] at hzBar_feas
    obtain ⟨W'', H'', hfeas'', hWH''⟩ := exists_feasiblePair_of_nuclearNorm_le_of_le_rows
      (Matrix.circulant zBar) hmd hact.1 hact.2.1 hzBar_feas
    have hle := hmin_circ W'' H'' hfeas'' ⟨zBar, hWH''⟩
    rw [layerPeeledObj_circulantTarget_circulant y zBar hWH''] at hle
    linarith

end MainTheorem

/-! ### 4. Intended-Domain Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- Exact benchmark for `dftL1Norm` on `Fin 2`: `dftL1Norm ![(1 : ℝ), 0] = 2` and
`dftL1Norm (0 : Fin 2 → ℝ) = 0`. -/
theorem dftL1Norm_fin2_witness :
    dftL1Norm ![(1 : ℝ), 0] = 2 ∧ dftL1Norm (0 : Fin 2 → ℝ) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [dftL1Norm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, Fin.val_zero, mul_zero,
      Nat.cast_zero, zero_div, Complex.exp_zero, mul_one, norm_one]
    norm_num
  · rw [dftL1Norm_eq_nuclearNorm_circulant, Matrix.circulant_zero, nuclearNorm_zero]

/-- Intended-domain non-vacuity witness for `optimal_embeddings_cyclic` on `m = 3`, `d = 3`,
`E_W = 1`, `E_H = 1`, and `y = ![2/3, 1/3, 0]`: all hypotheses hold simultaneously, and an optimal
pair `(WStar, HStar)` exists with circulant `ZStar = WStar * HStar` and circulant Gram matrices. -/
theorem optimal_embeddings_cyclic_fin3_witness :
    let y : Fin 3 → ℝ := ![(2 : ℝ) / 3, 1 / 3, 0]
    ∃ (WStar : Matrix (Fin 3) (Fin 3) ℝ) (HStar : Matrix (Fin 3) (Fin 3) ℝ)
      (zStar : Fin 3 → ℝ),
      IsNonuniformDist y ∧
      HasActiveConstraints (circulantTargetMatrix y) 1 1 3 ∧
      IsGlobalMinimizer (circulantTargetMatrix y) 1 1 WStar HStar ∧
      WStar * HStar = Matrix.circulant zStar ∧
      dftL1Norm zStar ≤ 1 ∧
      WStar * WStarᵀ = CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ) ∧
      HStarᵀ * HStar = CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ) ∧
      IsCirculantMatrix (CFC.sqrt ((WStar * HStar) * (WStar * HStar)ᵀ)) := by
  let y : Fin 3 → ℝ := ![(2 : ℝ) / 3, 1 / 3, 0]
  have hy : IsNonuniformDist y := by
    refine ⟨⟨fun i _ ↦ ?_, ?_⟩, ⟨0, 2, by norm_num [y]⟩⟩
    · fin_cases i <;> norm_num [y]
    · simp [y, Fin.sum_univ_three]; norm_num
  have hY_cols :
      ∀ j : Fin 3, Finset.univ.IsSimplexWeightOn (fun i ↦ circulantTargetMatrix y i j) :=
    fun j ↦ ⟨fun i _ ↦ hy.1.1 (i - j) (Finset.mem_univ _), by
      simpa only [circulantTargetMatrix_apply, Equiv.subRight_apply] using
        (Fintype.sum_equiv (Equiv.subRight j) _ _ fun _ ↦ rfl).trans hy.1.2⟩
  have hnr : IsNonRealizable (circulantTargetMatrix y) 1 1 3 :=
    isNonRealizable_of_exists_entry_le_zero ⟨2, 0, by simp [y, circulantTargetMatrix_apply]⟩ 1 1 3
  have hact : HasActiveConstraints (circulantTargetMatrix y) 1 1 3 :=
    hasActiveConstraints_of_isNonRealizable le_rfl hY_cols one_pos one_pos hnr
  obtain ⟨WStar, HStar, hmin⟩ :=
    exists_isGlobalMinimizer 3 (circulantTargetMatrix y) zero_le_one zero_le_one
  obtain ⟨zStar, hzStar, -, hred, hWWt, hHtH, hcirc_sqrt⟩ :=
    optimal_embeddings_cyclic hy le_rfl hact hmin
  simp only [mul_one, div_one, Real.sqrt_one, one_smul] at hred hWWt hHtH
  exact ⟨WStar, HStar, zStar, hy, hact, hmin, hzStar, hred.1, hWWt, hHtH, hcirc_sqrt⟩

end Witnesses

end Papers.arxiv_2605_12756
