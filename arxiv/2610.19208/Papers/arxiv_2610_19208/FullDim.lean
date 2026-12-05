module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nora Serdyukova, "Pointwise minimax lower bounds under a multi-index constraint: the price of an
unknown orientation", arXiv:2610.19208 (v1, 2026-10-13), https://arxiv.org/abs/2610.19208v1.
Original paper copyright (c) 2026 Nora Serdyukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_19208.Construction

/-!
# Full-Dimension Anisotropic Multi-Index Minimax Lower Bound (`arXiv:2610.19208v1`)

This module formalizes the full-dimension anisotropic minimax lower bound and
its Section 3.4 proof from Nora Serdyukova, *"Pointwise minimax lower bounds under a multi-index
constraint: the price of an unknown orientation"* (`arXiv:2610.19208v1`). Whenever $d \ge 2$ and
$\boldsymbol{\beta} \in (0, \infty)^d$ has at least two distinct smoothness components, the
pointwise $L^r$ ($r \ge 1$) minimax risk over the square multi-index class
$\mathbb{F}_{d, d}(\boldsymbol{\beta}, L)$ is bounded from below by a positive constant multiple
of $\psi_n(\gamma, L) = L^{1/(2\gamma+1)} (n^{-1} \ln n)^{\gamma/(2\gamma+1)}$ with constant
independent of $n$ and $L$.

## Main declarations

- `fullDimRotMatrix`,
  `fullDimRotMatrix_mem_stiefelMatrices`: orthogonal $d \times d$ matrix
  rotating the $(0, 1)$-plane by `angleGrid N j` while fixing coordinates $k \ge 2$, together with
  orthonormal-row membership in `stiefelMatrices d d`.
- `pointwise_minimaxERisk_lower_bound_of_eq`: extended-real $L^r$ pointwise
  minimax lower bound over `multiIndexClass d d β L` under `2 ≤ d`, `∀ k, 0 < β k`,
  `∃ i j, β i ≠ β j`, `1 ≤ r`, `HasPositiveNoiseDensity`, `HasNoiseRatioBound`, and
  `HasBoundedProjectedDensities`.
- `pointwise_minimaxRisk_lower_bound_of_eq`: real-valued Bochner $L^r$
  corollary over any nonempty measurable estimator class `Estim` with uniform $L^r$-integrability
  and bounded worst-case risk, preserving the same $\kappa > 0$ independent of $n$, $L$, and
  `Estim`.
- `pointwise_minimax_lower_bound_eq_gaussian_witness`,
  `pointwise_minimax_lower_bound_eq_gaussian_witness_two`: concrete
  intended-domain witnesses instantiating the full-dimension lower bound at standard multivariate
  Gaussian design `stdGaussian (EuclideanSpace ℝ (Fin d))` and standard normal noise
  `gaussianReal 0 1`, including an explicit $d = 2$, $\boldsymbol{\beta} = (1/2, 2)$
  specialization discharging all assumptions jointly.

## Source correspondence

From `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`):

- Section 2, `\label{th:m=d}`:
  `pointwise_minimaxERisk_lower_bound_of_eq`,
  `pointwise_minimaxRisk_lower_bound_of_eq`,
  `pointwise_minimax_lower_bound_eq_gaussian_witness`,
  `pointwise_minimax_lower_bound_eq_gaussian_witness_two`.
- Section 3.4 (full-dimension planar-rotation construction):
  `fullDimRotMatrix`,
  `fullDimRotMatrix_mem_stiefelMatrices`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_19208


/-! ### 1. Planar rotation matrices in `stiefelMatrices d d` -/

section RotationMatrices

/-- Orthogonal $d \times d$ matrix rotating the $(0, 1)$-coordinate plane by `angleGrid N j`
while acting as the identity on all coordinates `k ≥ 2` (Section 3.4). -/
noncomputable def fullDimRotMatrix (d N : ℕ) (j : Fin N) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c : Fin d ↦
    if (r : ℕ) = 0 then
      if (c : ℕ) = 0 then Real.cos (angleGrid N j)
      else if (c : ℕ) = 1 then Real.sin (angleGrid N j)
      else 0
    else if (r : ℕ) = 1 then
      if (c : ℕ) = 0 then -Real.sin (angleGrid N j)
      else if (c : ℕ) = 1 then Real.cos (angleGrid N j)
      else 0
    else
      if r = c then 1 else 0

/-- Definitional unfolding of `fullDimRotMatrix`. -/
lemma fullDimRotMatrix_def (d N : ℕ) (j : Fin N) :
    fullDimRotMatrix d N j =
      Matrix.of fun r c : Fin d ↦
        if (r : ℕ) = 0 then
          if (c : ℕ) = 0 then Real.cos (angleGrid N j)
          else if (c : ℕ) = 1 then Real.sin (angleGrid N j)
          else 0
        else if (r : ℕ) = 1 then
          if (c : ℕ) = 0 then -Real.sin (angleGrid N j)
          else if (c : ℕ) = 1 then Real.cos (angleGrid N j)
          else 0
        else
          if r = c then 1 else 0 := rfl

/-- For `2 ≤ d`, `fullDimRotMatrix d N j` has orthonormal rows (`∈ stiefelMatrices d d`). -/
theorem fullDimRotMatrix_mem_stiefelMatrices {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (j : Fin N) :
    fullDimRotMatrix d N j ∈ stiefelMatrices d d := by
  rw [mem_stiefelMatrices_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let V := fullDimRotMatrix d N j
  let c := Real.cos (angleGrid N j)
  let s := Real.sin (angleGrid N j)
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by simp [Fin.ext_iff, e0, e1]
  let S₂ : Finset (Fin d) := {e0, e1}
  have hsum_pair : ∀ f : Fin d → ℝ, (∀ m, m ≠ e0 → m ≠ e1 → f m = 0) →
      ∑ m : Fin d, f m = f e0 + f e1 := fun f hf ↦ by
    calc ∑ m : Fin d, f m
        = ∑ m ∈ S₂, f m :=
          (Finset.sum_subset (Finset.subset_univ S₂) fun m _ hm ↦ by
            simp only [S₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            exact hf m hm.1 hm.2).symm
      _ = f e0 + f e1 := Finset.sum_pair he01
  change ∑ m : Fin d, V i m * V k m = if i = k then 1 else 0
  by_cases hi0 : (i : ℕ) = 0
  · have hpair := hsum_pair (fun m ↦ V i m * V k m) fun m hm0 hm1 ↦ by
      have hm0' : (m : ℕ) ≠ 0 := fun h ↦ hm0 (Fin.ext h)
      have hm1' : (m : ℕ) ≠ 1 := fun h ↦ hm1 (Fin.ext h)
      have hVim : V i m = 0 := by simp [V, fullDimRotMatrix_def, hi0, hm0', hm1']
      rw [hVim, zero_mul]
    rw [hpair]
    have hVe0 : V i e0 = c := by simp [V, fullDimRotMatrix_def, hi0, e0, c]
    have hVe1 : V i e1 = s := by simp [V, fullDimRotMatrix_def, hi0, e1, s]
    rw [hVe0, hVe1]
    by_cases hk0 : (k : ℕ) = 0
    · have hik : i = k := Fin.ext (hi0.trans hk0.symm)
      have hke0 : V k e0 = c := by simp [V, fullDimRotMatrix_def, hk0, e0, c]
      have hke1 : V k e1 = s := by simp [V, fullDimRotMatrix_def, hk0, e1, s]
      simp [hik, hke0, hke1]
      simpa [sq] using Real.cos_sq_add_sin_sq (angleGrid N j)
    · by_cases hk1 : (k : ℕ) = 1
      · have hik : i ≠ k := fun h ↦ by subst h; omega
        have hke0 : V k e0 = -s := by simp [V, fullDimRotMatrix_def, hk1, e0, s]
        have hke1 : V k e1 = c := by simp [V, fullDimRotMatrix_def, hk1, e1, c]
        simp [hik, hke0, hke1]
        ring
      · have hik : i ≠ k := fun h ↦ by subst h; exact hk0 hi0
        have hke0 : V k e0 = 0 := by
          have hne : k ≠ e0 := fun h ↦ hk0 (congrArg Fin.val h)
          simp [V, fullDimRotMatrix_def, hk0, hk1, hne]
        have hke1 : V k e1 = 0 := by
          have hne : k ≠ e1 := fun h ↦ hk1 (congrArg Fin.val h)
          simp [V, fullDimRotMatrix_def, hk0, hk1, hne]
        simp [hik, hke0, hke1]
  · by_cases hi1 : (i : ℕ) = 1
    · have hpair := hsum_pair (fun m ↦ V i m * V k m) fun m hm0 hm1 ↦ by
        have hm0' : (m : ℕ) ≠ 0 := fun h ↦ hm0 (Fin.ext h)
        have hm1' : (m : ℕ) ≠ 1 := fun h ↦ hm1 (Fin.ext h)
        have hVim : V i m = 0 := by simp [V, fullDimRotMatrix_def, hi1, hm0', hm1']
        rw [hVim, zero_mul]
      rw [hpair]
      have hVe0 : V i e0 = -s := by simp [V, fullDimRotMatrix_def, hi1, e0, s]
      have hVe1 : V i e1 = c := by simp [V, fullDimRotMatrix_def, hi1, e1, c]
      rw [hVe0, hVe1]
      by_cases hk0 : (k : ℕ) = 0
      · have hik : i ≠ k := fun h ↦ by subst h; exact hi0 hk0
        have hke0 : V k e0 = c := by simp [V, fullDimRotMatrix_def, hk0, e0, c]
        have hke1 : V k e1 = s := by simp [V, fullDimRotMatrix_def, hk0, e1, s]
        simp [hik, hke0, hke1]
        ring
      · by_cases hk1 : (k : ℕ) = 1
        · have hik : i = k := Fin.ext (hi1.trans hk1.symm)
          have hke0 : V k e0 = -s := by simp [V, fullDimRotMatrix_def, hk1, e0, s]
          have hke1 : V k e1 = c := by simp [V, fullDimRotMatrix_def, hk1, e1, c]
          simp [hik, hke0, hke1]
          have htrig := Real.cos_sq_add_sin_sq (angleGrid N j)
          linear_combination htrig
        · have hik : i ≠ k := fun h ↦ by subst h; exact hk1 hi1
          have hke0 : V k e0 = 0 := by
            have hne : k ≠ e0 := fun h ↦ hk0 (congrArg Fin.val h)
            simp [V, fullDimRotMatrix_def, hk0, hk1, hne]
          have hke1 : V k e1 = 0 := by
            have hne : k ≠ e1 := fun h ↦ hk1 (congrArg Fin.val h)
            simp [V, fullDimRotMatrix_def, hk0, hk1, hne]
          simp [hik, hke0, hke1]
    · have hrow : ∀ m : Fin d, V i m = if i = m then 1 else 0 := fun m ↦ by
        simp [V, fullDimRotMatrix_def, hi0, hi1]
      have hsum_V : ∑ m : Fin d, V i m * V k m = V k i := by simp [hrow]
      rw [hsum_V]
      by_cases hk0 : (k : ℕ) = 0
      · have hik : i ≠ k := fun h ↦ by subst h; exact hi0 hk0
        have hne0 : (i : ℕ) ≠ 0 := hi0
        have hne1 : (i : ℕ) ≠ 1 := hi1
        simp [V, fullDimRotMatrix_def, hk0, hne0, hne1, hik]
      · by_cases hk1 : (k : ℕ) = 1
        · have hik : i ≠ k := fun h ↦ by subst h; exact hi1 hk1
          have hne0 : (i : ℕ) ≠ 0 := hi0
          have hne1 : (i : ℕ) ≠ 1 := hi1
          simp [V, fullDimRotMatrix_def, hk1, hne0, hne1, hik]
        · have hVki : V k i = if k = i then 1 else 0 := by
            simp [V, fullDimRotMatrix_def, hk0, hk1]
          simp [hVki, eq_comm]

private lemma toEuclideanLin_fullDimRotMatrix_apply_of_two_le {d N : ℕ} (j : Fin N)
    (y : EuclideanSpace ℝ (Fin d)) {r : Fin d} (hr : 2 ≤ (r : ℕ)) :
    Matrix.toEuclideanLin (fullDimRotMatrix d N j) y r = y r := by
  change ∑ c : Fin d, fullDimRotMatrix d N j r c * y.ofLp c = y.ofLp r
  have hr0 : (r : ℕ) ≠ 0 := by omega
  have hr1 : (r : ℕ) ≠ 1 := by omega
  have hrow : ∀ c : Fin d, fullDimRotMatrix d N j r c = if r = c then 1 else 0 := fun c ↦ by
    simp [fullDimRotMatrix_def, hr0, hr1]
  simp [hrow]

end RotationMatrices

/-! ### 2. Cross-moment bound and ordered case (`β 0 < β 1`) -/

section OrderedCase

private noncomputable def fullDimCrossMatrix (d N : ℕ) (i j : Fin N) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c : Fin d ↦
    if (r : ℕ) = 0 then
      if (c : ℕ) = 0 then Real.cos (angleGrid N j)
      else if (c : ℕ) = 1 then Real.sin (angleGrid N j)
      else 0
    else if (r : ℕ) = 1 then
      if (c : ℕ) = 0 then Real.cos (angleGrid N i)
      else if (c : ℕ) = 1 then Real.sin (angleGrid N i)
      else 0
    else
      if r = c then 1 else 0

private def fullDimBlockEquiv (d : ℕ) (hd : 2 ≤ d) :
    (Fin 2 × Fin 1) ⊕ Fin (d - 2) ≃ Fin d where
  toFun
    | Sum.inl (a, _) => ⟨a.1, lt_of_lt_of_le a.2 hd⟩
    | Sum.inr r => ⟨r.1 + 2, by omega⟩
  invFun k :=
    if hk : (k : ℕ) < 2 then Sum.inl (⟨k.1, hk⟩, 0)
    else Sum.inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with ⟨a, b⟩ | r
    · have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      simp [a.2]
    · simp [show ¬ r.1 + 2 < 2 by omega]
  right_inv k := by
    by_cases hk : (k : ℕ) < 2
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext
      dsimp
      omega

private lemma abs_det_fullDimCrossMatrix {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (i j : Fin N) :
    |(fullDimCrossMatrix d N i j).det| = |Real.sin (angleGrid N i - angleGrid N j)| := by
  let e := fullDimBlockEquiv d hd
  let M := fullDimCrossMatrix d N i j
  let cj := Real.cos (angleGrid N j)
  let sj := Real.sin (angleGrid N j)
  let ci := Real.cos (angleGrid N i)
  let si := Real.sin (angleGrid N i)
  have hsub : M.submatrix e e =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 1 ↦ !![cj, sj; ci, si]) 0 0 1 := by
    ext r c
    rcases r with ⟨a, b⟩ | r <;> rcases c with ⟨a', b'⟩ | c
    · have hb : b = 0 := Subsingleton.elim b 0
      have hb' : b' = 0 := Subsingleton.elim b' 0
      subst hb hb'
      fin_cases a <;> fin_cases a' <;>
        simp [M, fullDimCrossMatrix, e, fullDimBlockEquiv, cj, sj, ci, si]
    · have he_r : (e (Sum.inl (a, b))).1 = a.1 := rfl
      have he_c : (e (Sum.inr c)).1 = c.1 + 2 := rfl
      have hne : e (Sum.inl (a, b)) ≠ e (Sum.inr c) := fun h ↦ by
        have hv := congrArg Fin.val h
        omega
      have hc0 : (e (Sum.inr c) : ℕ) ≠ 0 := by omega
      have hc1 : (e (Sum.inr c) : ℕ) ≠ 1 := by omega
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      dsimp only [M, fullDimCrossMatrix]
      rw [Matrix.of_apply]
      fin_cases a
      · simp [hc0, hc1]
      · simp [hc0, hc1]
    · have he_r : (e (Sum.inr r)).1 = r.1 + 2 := rfl
      have he_c : (e (Sum.inl (a', b'))).1 = a'.1 := rfl
      have hne : e (Sum.inr r) ≠ e (Sum.inl (a', b')) := fun h ↦ by
        have hv := congrArg Fin.val h
        omega
      have hr0 : (e (Sum.inr r) : ℕ) ≠ 0 := by omega
      have hr1 : (e (Sum.inr r) : ℕ) ≠ 1 := by omega
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      dsimp only [M, fullDimCrossMatrix]
      rw [Matrix.of_apply]
      simp [hr0, hr1, hne]
    · have he_r : (e (Sum.inr r)).1 = r.1 + 2 := rfl
      have he_c : (e (Sum.inr c)).1 = c.1 + 2 := rfl
      have hr0 : (e (Sum.inr r) : ℕ) ≠ 0 := by omega
      have hr1 : (e (Sum.inr r) : ℕ) ≠ 1 := by omega
      have heq : (e (Sum.inr r) = e (Sum.inr c)) ↔ r = c := by
        simp [Fin.ext_iff]
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      dsimp only [M, fullDimCrossMatrix]
      rw [Matrix.of_apply]
      simp [hr0, hr1, heq]
  have hdet := abs_det_fromBlocks_twoBlockDiag e e hsub
  rw [pow_one] at hdet
  rw [hdet]
  congr 1
  rw [Real.sin_sub]
  dsimp only [cj, sj, ci, si]
  ring

private lemma toEuclideanLin_fullDimCrossMatrix {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (i j : Fin N)
    (y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) y ⟨0, by omega⟩ =
        Matrix.toEuclideanLin (fullDimRotMatrix d N j) y ⟨0, by omega⟩) ∧
      (Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) y ⟨1, by omega⟩ =
        Matrix.toEuclideanLin (fullDimRotMatrix d N i) y ⟨0, by omega⟩) ∧
      (∀ r : Fin d, 2 ≤ (r : ℕ) →
        Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) y r =
          Matrix.toEuclideanLin (fullDimRotMatrix d N j) y r) := by
  refine ⟨?_, ?_, fun r hr ↦ ?_⟩
  · change ∑ c : Fin d, fullDimCrossMatrix d N i j ⟨0, by omega⟩ c * y.ofLp c =
        ∑ c : Fin d, fullDimRotMatrix d N j ⟨0, by omega⟩ c * y.ofLp c
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [fullDimCrossMatrix, fullDimRotMatrix_def]
  · change ∑ c : Fin d, fullDimCrossMatrix d N i j ⟨1, by omega⟩ c * y.ofLp c =
        ∑ c : Fin d, fullDimRotMatrix d N i ⟨0, by omega⟩ c * y.ofLp c
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [fullDimCrossMatrix, fullDimRotMatrix_def]
  · rw [toEuclideanLin_fullDimRotMatrix_apply_of_two_le j y hr]
    change ∑ c : Fin d, fullDimCrossMatrix d N i j r c * y.ofLp c = y.ofLp r
    have hr0 : (r : ℕ) ≠ 0 := by omega
    have hr1 : (r : ℕ) ≠ 1 := by omega
    have hrow : ∀ c : Fin d, fullDimCrossMatrix d N i j r c = if r = c then 1 else 0 :=
      fun c ↦ by simp [fullDimCrossMatrix, hr0, hr1]
    simp [hrow]

private lemma pointwise_abs_mul_scaledRegressionHyp_le {d : ℕ} (hd : 2 ≤ d)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (t : EuclideanSpace ℝ (Fin d)) (N : ℕ) (i j : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    let h : Fin d → ℝ := fun k ↦ δ ^ constrAK β k
    let s : Fin d → ℝ := fun r ↦ if (r : ℕ) = 1 then h ⟨0, by omega⟩ else h r
    |scaledRegressionHyp β hβ L δ t (fullDimRotMatrix d N i) x *
      scaledRegressionHyp β hβ L δ t (fullDimRotMatrix d N j) x| ≤
      (L * δ ^ constrA β * bumpCoeff β hβ) ^ 2 *
        ∏ r : Fin d,
          |stdBump (Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) (x - t) r / s r)| := by
  intro h s
  let idx0 : Fin d := ⟨0, by omega⟩
  let idx1 : Fin d := ⟨1, by omega⟩
  have hVi_eq := scaledRegressionHyp_eq_productBump_sub β hβ L δ t (fullDimRotMatrix d N i) x
  have hVj_eq := scaledRegressionHyp_eq_productBump_sub β hβ L δ t (fullDimRotMatrix d N j) x
  rw [hVi_eq, hVj_eq, productBump_def, productBump_def]
  have hunit : ∀ u : ℝ, 0 ≤ |stdBump u| ∧ |stdBump u| ≤ 1 := fun u ↦
    ⟨abs_nonneg _, by rw [abs_of_nonneg (stdBump_nonneg u)]; exact stdBump_le_one u⟩
  have hpi : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      |∏ k : Fin d, stdBump (Matrix.toEuclideanLin M (x - t) k / h k)| =
        ∏ k : Fin d, |stdBump (Matrix.toEuclideanLin M (x - t) k / h k)| := fun M ↦
    Finset.abs_prod Finset.univ fun k ↦ stdBump (Matrix.toEuclideanLin M (x - t) k / h k)
  have hi_le :
      ∏ k : Fin d, |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) k / h k)| ≤
        |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) idx0 / h idx0)| := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) k / h k)|)
      (Finset.mem_univ idx0)]
    refine mul_le_of_le_one_right (hunit _).1 ?_
    exact Finset.prod_le_one₀ (fun k _ ↦ (hunit _).1) (fun k _ ↦ (hunit _).2)
  have hj_le :
      ∏ k : Fin d, |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)| ≤
        ∏ k ∈ Finset.univ.erase idx1,
          |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)| := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)|)
      (Finset.mem_univ idx1)]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (hunit _).1) (hunit _).2
  have hprod_mul :
      (∏ k : Fin d, |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) k / h k)|) *
        (∏ k : Fin d, |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)|) ≤
      |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) idx0 / h idx0)| *
        ∏ k ∈ Finset.univ.erase idx1,
          |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)| :=
    mul_le_mul hi_le hj_le (Finset.prod_nonneg fun _ _ ↦ (hunit _).1) (hunit _).1
  have hM := toEuclideanLin_fullDimCrossMatrix hd N i j (x - t)
  have hmatch_rhs :
      |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) idx0 / h idx0)| *
        ∏ k ∈ Finset.univ.erase idx1,
          |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)| =
      ∏ r : Fin d,
        |stdBump (Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) (x - t) r / s r)| := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r ↦ |stdBump (Matrix.toEuclideanLin (fullDimCrossMatrix d N i j) (x - t) r / s r)|)
      (Finset.mem_univ idx1)]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hs1 : s idx1 = h idx0 := by simp [s, idx1, idx0]
      rw [hs1, hM.2.1]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_ne1 : r ≠ idx1 := Finset.ne_of_mem_erase hr
      have hr_val_ne1 : (r : ℕ) ≠ 1 := fun hv ↦ hr_ne1 (Fin.ext hv)
      have hsr : s r = h r := by simp [s, hr_val_ne1]
      rw [hsr]
      by_cases hr0 : (r : ℕ) = 0
      · have hr_eq0 : r = idx0 := Fin.ext hr0
        subst hr_eq0
        rw [hM.1]
      · have hr2 : 2 ≤ (r : ℕ) := by omega
        rw [hM.2.2 r hr2]
  have hsimp :
      |(L * δ ^ constrA β * (bumpCoeff β hβ *
          ∏ k : Fin d, stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) k / h k))) *
        (L * δ ^ constrA β * (bumpCoeff β hβ *
          ∏ k : Fin d, stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)))| =
      (L * δ ^ constrA β * bumpCoeff β hβ) ^ 2 *
        ((∏ k : Fin d, |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N i) (x - t) k / h k)|) *
          (∏ k : Fin d,
            |stdBump (Matrix.toEuclideanLin (fullDimRotMatrix d N j) (x - t) k / h k)|)) := by
    simp_rw [abs_mul, abs_of_nonneg hL, abs_of_nonneg (Real.rpow_nonneg hδ _),
      abs_of_nonneg (bumpCoeff_pos β hβ).le, hpi]
    ring
  rw [hsimp, ← hmatch_rhs]
  exact mul_le_mul_of_nonneg_left hprod_mul (sq_nonneg _)

private lemma prod_shift_scale_eq {d : ℕ} (hd : 2 ≤ d) (β : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let h : Fin d → ℝ := fun k ↦ δ ^ constrAK β k
    let s : Fin d → ℝ := fun r ↦ if (r : ℕ) = 1 then h ⟨0, by omega⟩ else h r
    ∏ r : Fin d, s r =
      (∏ k : Fin d, h k) * δ ^ (constrAK β ⟨0, by omega⟩ - constrAK β ⟨1, by omega⟩) := by
  intro h s
  let idx0 : Fin d := ⟨0, by omega⟩
  let idx1 : Fin d := ⟨1, by omega⟩
  have hh1_pos : 0 < h idx1 := Real.rpow_pos_of_pos hδ _
  have hs1 : s idx1 = h idx0 := by simp [s, idx1, idx0]
  have hs_erase : ∏ r ∈ Finset.univ.erase idx1, s r = ∏ r ∈ Finset.univ.erase idx1, h r := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_ne1 : (r : ℕ) ≠ 1 := fun hv ↦ Finset.ne_of_mem_erase hr (Fin.ext hv)
    simp [s, hr_ne1]
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ idx1), hs1, hs_erase]
  have hprod_h : ∏ k : Fin d, h k = h idx1 * ∏ k ∈ Finset.univ.erase idx1, h k :=
    (Finset.mul_prod_erase Finset.univ h (Finset.mem_univ idx1)).symm
  have hdiv : h idx0 / h idx1 = δ ^ (constrAK β idx0 - constrAK β idx1) := by
    dsimp only [h]
    exact (Real.rpow_sub hδ (constrAK β idx0) (constrAK β idx1)).symm
  rw [← hdiv, hprod_h]
  field_simp [hh1_pos.ne']

private lemma tendsto_rpow_neg_mul_log_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p) * (Real.log n) ^ q) atTop (𝓝 0) := by
  let r : ℝ := p / q
  have hr : 0 < r := div_pos hp hq
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hrpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ r) ^ q) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const hq.le).tendsto 0 |>.comp hlog
    rw [Real.zero_rpow hq.ne'] at h
    exact h
  have hnat : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ r) ^ q) atTop (𝓝 0) :=
    hrpow.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos hn1).le
  have hnr_nn : 0 ≤ (n : ℝ) ^ r := Real.rpow_nonneg hn0.le _
  rw [Real.div_rpow hlog_nn hnr_nn, ← Real.rpow_mul hn0.le,
    show r * q = p by dsimp only [r]; field_simp [hq.ne'],
    div_eq_mul_inv, ← Real.rpow_neg hn0.le, mul_comm]

private theorem pointwise_minimaxERisk_lower_bound_of_lt {d : ℕ} (hd : 2 ≤ d)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hlt : β ⟨0, by omega⟩ < β ⟨1, by omega⟩)
    {r : ℝ} (hr : 1 ≤ r) (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q 𝔤 : ℝ}
    (hp : HasPositiveNoiseDensity με p) (hnoise : HasNoiseRatioBound p q Q)
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d β L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  have hm : 1 ≤ d := by omega
  have hQ : 0 < Q := hnoise.2.1
  have h𝔤 : 0 < 𝔤 := hdesign.1
  let idx0 : Fin d := ⟨0, by omega⟩
  let idx1 : Fin d := ⟨1, by omega⟩
  have ha_pos : 0 < constrA β := constrA_pos hm hβ
  have ha01_lt : constrAK β idx1 < constrAK β idx0 := by
    rw [constrAK_def, constrAK_def]
    exact div_lt_div_of_pos_left ha_pos (hβ idx0) hlt
  let Δa : ℝ := constrAK β idx0 - constrAK β idx1
  have hΔa_pos : 0 < Δa := sub_pos.mpr ha01_lt
  let b : ℝ := Δa / 4
  have hb : 0 < b := by positivity
  let 𝔞 : ℝ := constrScaleParam b Q 𝔤 β hβ
  have h𝔞 : 0 < 𝔞 := constrScaleParam_pos hb hQ h𝔤 β hβ
  let V : (n : ℕ) → Fin (Nat.floor ((n : ℝ) ^ b)) → Matrix (Fin d) (Fin d) ℝ :=
    fun n j ↦ fullDimRotMatrix d (Nat.floor ((n : ℝ) ^ b)) j
  have hV : ∀ᶠ n in atTop, ∀ j, V n j ∈ stiefelMatrices d d :=
    Eventually.of_forall fun n j ↦ fullDimRotMatrix_mem_stiefelMatrices hd _ j
  refine minimax_erisk_ge_of_cross_moment_tendsto hm le_rfl hβ hr t μX με hp hnoise hdesign
    hb V hV fun {L} hL ↦ ?_
  let C₂ : ℝ := (Real.pi / 2) * bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ d
  let u : ℕ → ℝ := fun n ↦
    C₂ * 𝔞 ^ 2 * (𝔞 / L) ^ Δa * (n : ℝ) ^ (-(Δa / 4)) * (Real.log n) ^ (1 + Δa / 2)
  refine ⟨u, ?_, ?_⟩
  · have hlim := tendsto_rpow_neg_mul_log_rpow
      (show 0 < Δa / 4 by positivity) (show 0 < 1 + Δa / 2 by positivity)
    have hmul : Tendsto (fun n : ℕ ↦
        (C₂ * 𝔞 ^ 2 * (𝔞 / L) ^ Δa) * ((n : ℝ) ^ (-(Δa / 4)) * (Real.log n) ^ (1 + Δa / 2)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using hlim.const_mul (C₂ * 𝔞 ^ 2 * (𝔞 / L) ^ Δa)
    exact hmul.congr fun n ↦ by dsimp only [u]; ring
  · have hlim_nb : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b) atTop atTop :=
      (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, hlim_nb.eventually_ge_atTop 1] with n hn2 hnb1
    set N : ℕ := Nat.floor ((n : ℝ) ^ b)
    intro i j hij
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hnb1)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    set δ : ℝ := constrDelta 𝔞 L n
    have hδ_pos : 0 < δ := constrDelta_pos h𝔞 hL hn2
    let h : Fin d → ℝ := fun k ↦ δ ^ constrAK β k
    let s : Fin d → ℝ := fun r ↦ if (r : ℕ) = 1 then h idx0 else h r
    have hs_pos : ∀ r, 0 < s r := fun r ↦ by
      dsimp only [s, h]
      split_ifs <;> exact Real.rpow_pos_of_pos hδ_pos _
    let M : Matrix (Fin d) (Fin d) ℝ := fullDimCrossMatrix d N i j
    have hM_abs : |M.det| = |Real.sin (angleGrid N i - angleGrid N j)| :=
      abs_det_fullDimCrossMatrix hd N i j
    have hM_det : M.det ≠ 0 := by
      rw [← abs_ne_zero, hM_abs]
      exact (abs_sin_angleGrid_sub_pos hN1 hij).ne'
    let H : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∏ r : Fin d, |stdBump (v r / s r)|
    have hH_cont : Continuous H := by
      have hc := stdBump.continuous
      fun_prop
    have hH_meas : Measurable H := hH_cont.measurable
    have hH_int := integral_abs_stdBump_div_prod hs_pos
    let K : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ H (Matrix.toEuclideanLin M (x - t))
    have hK_meas : Measurable K :=
      hH_meas.comp ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
        (measurable_id.sub_const t))
    have hK_nn : ∀ x, 0 ≤ K x := fun x ↦ Finset.prod_nonneg fun r _ ↦ abs_nonneg _
    have hK_vol := integral_comp_toEuclideanLin_sub hM_det t hH_meas hH_int.1
    have hK_mu := integral_le_of_hasBoundedProjectedDensities hm hdesign hK_meas hK_nn hK_vol.1
    let pref : ℝ := (L * δ ^ constrA β * bumpCoeff β hβ) ^ 2
    have hpt : ∀ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
          scaledRegressionHyp β hβ L δ t (V n j) x| ≤ pref * K x := fun x ↦
      pointwise_abs_mul_scaledRegressionHyp_le hd hβ hL.le hδ_pos.le t N i j x
    have hint_le : ∫ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
          scaledRegressionHyp β hβ L δ t (V n j) x| ∂μX ≤
        pref * ∫ x, K x ∂μX := by
      have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hK_mu.1.const_mul pref) (ae_of_all _ hpt)
      exact h1.trans_eq (integral_const_mul pref K)
    have hinv_det : |M.det|⁻¹ ≤ (Real.pi / 2) * N := by
      have hjord := two_div_pi_N_le_abs_sin_angleGrid_sub hN1 hij
      rw [← hM_abs] at hjord
      have hpos_lhs : 0 < 2 / (Real.pi * N) := div_pos two_pos (mul_pos Real.pi_pos hN_pos)
      calc |M.det|⁻¹ ≤ (2 / (Real.pi * N))⁻¹ := inv_anti₀ hpos_lhs hjord
        _ = (Real.pi / 2) * N := by field_simp
    have hprod_s : ∏ r : Fin d, s r = (∏ k : Fin d, h k) * δ ^ Δa :=
      prod_shift_scale_eq hd β hδ_pos
    have hK_bound : ∫ x, K x ∂μX ≤
        𝔤 * ((Real.pi / 2) * N) * ((∫ u : ℝ, |stdBump u|) ^ d * ((∏ k : Fin d, h k) * δ ^ Δa)) := by
      have hI_nn : 0 ≤ (∫ u : ℝ, |stdBump u|) ^ d * ∏ r : Fin d, s r :=
        mul_nonneg (pow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
          (Finset.prod_nonneg fun r _ ↦ (hs_pos r).le)
      calc ∫ x, K x ∂μX
          ≤ 𝔤 * ∫ x, K x := hK_mu.2
        _ = 𝔤 * (|M.det|⁻¹ * ∫ v, H v) := by rw [hK_vol.2]
        _ = 𝔤 * (|M.det|⁻¹ * ((∫ u : ℝ, |stdBump u|) ^ d * ∏ r : Fin d, s r)) := by
            rw [hH_int.2]
        _ ≤ 𝔤 * (((Real.pi / 2) * N) * ((∫ u : ℝ, |stdBump u|) ^ d * ∏ r : Fin d, s r)) := by
            gcongr
        _ = 𝔤 * ((Real.pi / 2) * N) *
              ((∫ u : ℝ, |stdBump u|) ^ d * ((∏ k : Fin d, h k) * δ ^ Δa)) := by
            rw [hprod_s]; ring
    have hL2A2h : pref * ∏ k : Fin d, h k =
        bumpCoeff β hβ ^ 2 * (𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)) := by
      calc pref * ∏ k : Fin d, h k
          = bumpCoeff β hβ ^ 2 * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin d, δ ^ constrAK β k) := by
            dsimp only [pref, h]; ring
        _ = bumpCoeff β hβ ^ 2 * (𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)) := by
            rw [eq_L2A2h hm hβ h𝔞 hL hn2]
    have hδ_pow : δ ^ Δa =
        (𝔞 / L) ^ Δa * (n : ℝ) ^ (-(Δa / 2)) * (Real.log n) ^ (Δa / 2) := by
      have hrate_pos : 0 < (n : ℝ)⁻¹ * Real.log n := mul_pos (inv_pos.mpr hn_pos) hlog_pos
      have haL_pos : 0 < 𝔞 / L := div_pos h𝔞 hL
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ)⁻¹ * Real.log n) := Real.sqrt_pos.mpr hrate_pos
      have hδ_eq : δ = (𝔞 / L) * Real.sqrt ((n : ℝ)⁻¹ * Real.log n) := by
        dsimp only [δ]
        rw [constrDelta_def, div_eq_mul_inv]
      rw [hδ_eq, Real.mul_rpow haL_pos.le hsqrt_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hrate_pos.le, Real.mul_rpow (inv_pos.mpr hn_pos).le hlog_pos.le,
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      have hexp1 : (1 / 2 : ℝ) * Δa = Δa / 2 := by ring
      rw [hexp1, mul_assoc]
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ b := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hnb_comb : (n : ℝ) ^ b * (n : ℝ) ^ (-(Δa / 2)) = (n : ℝ) ^ (-(Δa / 4)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [b]
      ring
    have hlog_comb : Real.log n * (Real.log n) ^ (Δa / 2) = (Real.log n) ^ (1 + Δa / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hlog_pos]
    calc (n : ℝ) * ∫ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
          scaledRegressionHyp β hβ L δ t (V n j) x| ∂μX
        ≤ (n : ℝ) * (pref * ∫ x, K x ∂μX) := mul_le_mul_of_nonneg_left hint_le hn_pos.le
      _ ≤ (n : ℝ) * (pref * (𝔤 * ((Real.pi / 2) * N) *
            ((∫ u : ℝ, |stdBump u|) ^ d * ((∏ k : Fin d, h k) * δ ^ Δa)))) := by
          gcongr
      _ = (Real.pi / 2) * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ d * N *
            ((n : ℝ) * (pref * ∏ k : Fin d, h k)) * δ ^ Δa := by ring
      _ = (Real.pi / 2) * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ d * N *
            ((n : ℝ) * (bumpCoeff β hβ ^ 2 * (𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)))) * δ ^ Δa := by
          rw [hL2A2h]
      _ = C₂ * 𝔞 ^ 2 * N * ((n : ℝ) * (n : ℝ)⁻¹ * Real.log n) * δ ^ Δa := by
          dsimp only [C₂]; ring
      _ = C₂ * 𝔞 ^ 2 * N * Real.log n * δ ^ Δa := by
          rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
      _ ≤ C₂ * 𝔞 ^ 2 * (n : ℝ) ^ b * Real.log n * δ ^ Δa := by
          have hC2_nn : 0 ≤ C₂ := by
            dsimp only [C₂]
            positivity
          gcongr
      _ = C₂ * 𝔞 ^ 2 * (𝔞 / L) ^ Δa * ((n : ℝ) ^ b * (n : ℝ) ^ (-(Δa / 2))) *
            (Real.log n * (Real.log n) ^ (Δa / 2)) := by
          rw [hδ_pow]; ring
      _ = u n := by rw [hnb_comb, hlog_comb]

end OrderedCase

/-! ### 3. Full-dimension anisotropic minimax lower bound (`th:m=d`) -/

section MainTheorem

/-- **Full-dimension anisotropic multi-index minimax lower bound (`th:m=d`)**: when `2 ≤ d`,
`∀ k, 0 < β k`, and `β` has at least two distinct components (`∃ i j, β i ≠ β j`), the pointwise
$L^r$ (`1 ≤ r`) extended-real minimax risk over `multiIndexClass d d β L` is
bounded below by `κ * multiIndexMinimaxRate n (harmonicSmoothness β) L` for all large `n`, with
`κ > 0` independent of `n` and `L`. -/
theorem pointwise_minimaxERisk_lower_bound_of_eq {d : ℕ} (hd : 2 ≤ d)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k) (hdist : ∃ i j : Fin d, β i ≠ β j)
    {r : ℝ} (hr : 1 ≤ r) (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q 𝔤 : ℝ}
    (hp : HasPositiveNoiseDensity με p) (hnoise : HasNoiseRatioBound p q Q)
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d β L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  obtain ⟨i₀, j₀, hne⟩ := hdist
  obtain ⟨i₁, j₁, hij_lt⟩ : ∃ i₁ j₁ : Fin d, β i₁ < β j₁ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i₀, j₀, h⟩
    · exact ⟨j₀, i₀, h⟩
  have hij_ne : i₁ ≠ j₁ := fun h ↦ by subst h; exact lt_irrefl _ hij_lt
  let idx0 : Fin d := ⟨0, by omega⟩
  let idx1 : Fin d := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by simp [Fin.ext_iff, idx0, idx1]
  let σ₀ : Equiv.Perm (Fin d) := Equiv.swap idx0 i₁
  let σ : Equiv.Perm (Fin d) := σ₀ * Equiv.swap idx1 (σ₀.symm j₁)
  have hσ0 : σ idx0 = i₁ := by
    have h0_ne_symm : idx0 ≠ σ₀.symm j₁ := fun heq ↦ by
      have h1 : σ₀ idx0 = j₁ := by
        simpa [σ₀] using congrArg σ₀ heq
      have h2 : σ₀ idx0 = i₁ := Equiv.swap_apply_left idx0 i₁
      exact hij_ne (h2.symm.trans h1)
    change σ₀ ((Equiv.swap idx1 (σ₀.symm j₁)) idx0) = i₁
    rw [Equiv.swap_apply_of_ne_of_ne h01 h0_ne_symm]
    exact Equiv.swap_apply_left idx0 i₁
  have hσ1 : σ idx1 = j₁ := by
    change σ₀ ((Equiv.swap idx1 (σ₀.symm j₁)) idx1) = j₁
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let β' : Fin d → ℝ := β ∘ σ
  have hβ' : ∀ k, 0 < β' k := fun k ↦ hβ (σ k)
  have hlt' : β' idx0 < β' idx1 := by
    simpa [β', hσ0, hσ1] using hij_lt
  obtain ⟨κ, hκ, hbound⟩ := pointwise_minimaxERisk_lower_bound_of_lt hd hβ' hlt' hr t hp hnoise
    hdesign
  refine ⟨κ, hκ, fun {L} hL ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hbound hL
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hperm := hN₀ n hn
  rwa [harmonicSmoothness_comp_perm σ β, multiIndexClass_comp_perm σ β L] at hperm

/-- **Real-valued $L^r$ minimax lower bound (`th:m=d`)**: over any nonempty measurable estimator
class `Estim` satisfying uniform $L^r$-integrability (`hint`) and bounded worst-case risk (`hbdd`),
the real-valued pointwise $L^r$ minimax risk over `multiIndexClass d d β L` is
bounded below by `κ * multiIndexMinimaxRate n (harmonicSmoothness β) L` for all large `n`, with
the same `κ > 0` independent of `n`, `L`, and `Estim`. -/
theorem pointwise_minimaxRisk_lower_bound_of_eq {d : ℕ} (hd : 2 ≤ d)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k) (hdist : ∃ i j : Fin d, β i ≠ β j)
    {r : ℝ} (hr : 1 ≤ r) (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q 𝔤 : ℝ}
    (hp : HasPositiveNoiseDensity με p) (hnoise : HasNoiseRatioBound p q Q)
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {Estim : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)},
        Estim.Nonempty →
        (∀ Fhat ∈ Estim, Measurable Fhat) →
        (∀ Fhat ∈ Estim, ∀ F ∈ multiIndexClass d d β L,
          Integrable (fun ω ↦ dist (Fhat ω) (F t) ^ r)
            (regressionSampleLaw n F μX με)) →
        (∀ Fhat ∈ Estim, BddAbove (Set.range fun F : multiIndexClass d d β L ↦
          pointwiseRegressionRisk n r t μX με Fhat F.1)) →
        κ * multiIndexMinimaxRate n (harmonicSmoothness β) L ≤
          ⨅ Fhat : Estim, ⨆ F : multiIndexClass d d β L,
            pointwiseRegressionRisk n r t μX με Fhat.1 F.1 := by
  obtain ⟨κ, hκ, hbound⟩ := pointwise_minimaxERisk_lower_bound_of_eq hd hβ hdist hr t hp hnoise
    hdesign
  refine ⟨κ, hκ, fun {L} hL ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hbound hL
  refine ⟨N₀, fun n hn {Estim} hEstim hmeas hint hbdd ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have _ : Nonempty Estim := hEstim.to_subtype
  refine le_ciInf fun Fhat ↦ ?_
  let Fhat_m : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat} :=
    ⟨Fhat.1, hmeas Fhat.1 Fhat.2⟩
  have h_erisk : ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
      ⨆ F : multiIndexClass d d β L,
        pointwiseRegressionERisk n r t μX με Fhat.1 F.1 :=
    (hN₀ n hn).trans (ciInf_le (OrderBot.bddBelow _) Fhat_m)
  have h_sup :
      (⨆ F : multiIndexClass d d β L,
        pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
      ENNReal.ofReal (⨆ F : multiIndexClass d d β L,
        pointwiseRegressionRisk n r t μX με Fhat.1 F.1) := by
    refine iSup_le fun F ↦ ?_
    rw [← ofReal_pointwiseRegressionRisk_eq n hr_pos t μX με Fhat.1 F.1
      (hint Fhat.1 Fhat.2 F.1 F.2)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup (hbdd Fhat.1 Fhat.2) F)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ multiIndexClass d d β L :=
    zero_mem_multiIndexClass le_rfl hL.le
  have hrhs_nn : 0 ≤ ⨆ F : multiIndexClass d d β L,
      pointwiseRegressionRisk n r t μX με Fhat.1 F.1 := by
    refine le_ciSup_of_le (hbdd Fhat.1 Fhat.2) ⟨0, h0_mem⟩ ?_
    rw [pointwiseRegressionRisk_def, estimatorLpRisk_def]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) _
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (h_erisk.trans h_sup)

end MainTheorem

/-! ### 4. Concrete Gaussian intended-domain witnesses -/

section Witnesses

/-- Concrete Gaussian instantiation of the full-dimension anisotropic minimax lower bound: for
standard multivariate Gaussian design `stdGaussian (EuclideanSpace ℝ (Fin d))` and standard normal
noise `gaussianReal 0 1`, `pointwise_minimaxERisk_lower_bound_of_eq` holds whenever `2 ≤ d`,
`∀ k, 0 < β k`, `∃ i j, β i ≠ β j`, and `1 ≤ r`. -/
theorem pointwise_minimax_lower_bound_eq_gaussian_witness {d : ℕ} (hd : 2 ≤ d)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k) (hdist : ∃ i j : Fin d, β i ≠ β j)
    {r : ℝ} (hr : 1 ≤ r) (t : EuclideanSpace ℝ (Fin d)) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d β L,
            pointwiseRegressionERisk n r t
              (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) Fhat.1 F.1 :=
  pointwise_minimaxERisk_lower_bound_of_eq hd hβ hdist hr t
    hasPositiveNoiseDensity_gaussianReal_zero_one
    hasNoiseRatioBound_gaussianPDFReal_zero_one
    (hasBoundedProjectedDensities_stdGaussian d)

/-- Explicit 2D non-vacuity specialization of `pointwise_minimax_lower_bound_eq_gaussian_witness`
at `d = 2` and `β = ![1 / 2, 2]`, proving all assumptions of the full-dimension minimax lower
bound hold jointly. -/
theorem pointwise_minimax_lower_bound_eq_gaussian_witness_two {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal
          (κ * multiIndexMinimaxRate n (harmonicSmoothness (![1 / 2, 2] : Fin 2 → ℝ)) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass 2 2 (![1 / 2, 2] : Fin 2 → ℝ) L,
            pointwiseRegressionERisk n r t
              (stdGaussian (EuclideanSpace ℝ (Fin 2))) (gaussianReal 0 1) Fhat.1 F.1 :=
  pointwise_minimax_lower_bound_eq_gaussian_witness (by norm_num)
    (fun k ↦ by fin_cases k <;> norm_num) ⟨0, 1, by norm_num⟩ hr t

end Witnesses


end Papers.arxiv_2610_19208
