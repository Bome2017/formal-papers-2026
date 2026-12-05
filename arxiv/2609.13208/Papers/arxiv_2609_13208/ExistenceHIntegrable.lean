module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Raj Acharya, "H-integrable solutions
   to 2d dimensional canonical systems", arXiv:2609.13208, https://arxiv.org/abs/2609.13208.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13208.GronwallAndIdentities

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Existence of Nontrivial $H$-Integrable Solutions in the Upper Half-Plane

Formalizes Lemma 2.4 and Theorem 2.5 of
`arXiv:2609.13208`:

- `rayleighFuncR`, `continuous_rayleighFuncR`, and `exists_isMinOn_sphere_rayleighFuncR`:
  continuity and attainment of the minimum on the unit sphere $\mathbb{B} = \{v : \|v\| = 1\}$
  of the finite-horizon Rayleigh quadratic form $\varphi_R(v) = \mathrm{Re}\langle v,
  Q_R v\rangle$ (Lemma 2.4).
- `lambdaMinR`, `lambdaMinR_nonneg`, `lambdaMinR_le_rayleighFuncR`, and
  `exists_unit_rayleighFuncR_eq_lambdaMinR`: minimal unit-sphere Rayleigh value
  $\lambda_{\min}(R) = \min_{\|v\| = 1} \varphi_R(v)$ and realization by a unit minimizer.
- `lambdaMinR_le_inv_two_mul_im`: uniform upper bound
  $\lambda_{\min}(R) \le (2 \mathrm{Im}\, z)^{-1}$ for all $R > 0$ when
  $\mathrm{Im}\, z > 0$, obtained by evaluating the integrated symplectic Lagrange identity
  $Y(R)^* J Y(R) - J = 2i \mathrm{Im}(z)\, Q_R$ on the unit vector
  $v_R = \|Y(R)^{-1} x_0\|^{-1} Y(R)^{-1} x_0$ where $J x_0 = -i x_0$.
- `exists_nontrivial_hIntegrable_solution` and `hIntegrableSubspace_ne_bot`: compactness
  extraction of a unit limit vector $v_\infty$ from minimizers $v_n$ at $R = n + 1$, dominated
  convergence on finite intervals $(0, T]$, and monotone extension to $(0, \infty)$ yielding a
  nontrivial $H$-integrable solution $u(t) = Y(t, z) v_\infty$ and $\mathcal{S} \ne \{0\}$
  (Theorem 2.5).

## Main declarations

- `Papers.arxiv_2609_13208.rayleighFuncR`, `Papers.arxiv_2609_13208.continuous_rayleighFuncR`,
  `Papers.arxiv_2609_13208.exists_isMinOn_sphere_rayleighFuncR`
- `Papers.arxiv_2609_13208.lambdaMinR`, `Papers.arxiv_2609_13208.lambdaMinR_nonneg`,
  `Papers.arxiv_2609_13208.lambdaMinR_le_rayleighFuncR`,
  `Papers.arxiv_2609_13208.exists_unit_rayleighFuncR_eq_lambdaMinR`
- `Papers.arxiv_2609_13208.lambdaMinR_le_inv_two_mul_im`
- `Papers.arxiv_2609_13208.exists_nontrivial_hIntegrable_solution`,
  `Papers.arxiv_2609_13208.hIntegrableSubspace_ne_bot`

## Source correspondence

- `main.tex` (`arXiv:2609.13208`):
  - Lemma 2.4 `\label{lem:minimizers}` (lines 164–176): `rayleighFuncR`,
    `continuous_rayleighFuncR`, `exists_isMinOn_sphere_rayleighFuncR`, `lambdaMinR`,
    `exists_unit_rayleighFuncR_eq_lambdaMinR`.
  - Theorem 2.5 `\label{HIS}` (lines 177–276): `lambdaMinR_le_inv_two_mul_im`,
    `exists_nontrivial_hIntegrable_solution`, `hIntegrableSubspace_ne_bot`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_13208

open Filter MeasureTheory Set Submodule
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Lemma 2.4: Rayleigh Quadratic Form and Unit-Sphere Minimizers -/

section RayleighMinimizers

variable {d : ℕ}

/-- The finite-horizon Rayleigh quadratic form
`φ_R(v) = Re ⟪v, Q_R v⟫ = ∫_0^R (Y(t, z) v)^* H(t) (Y(t, z) v) dt`. -/
@[expose] noncomputable def rayleighFuncR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) (v : StateSpace d) : ℝ :=
  RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ

/-- Unfolding lemma for `rayleighFuncR`. -/
theorem rayleighFuncR_def [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) (v : StateSpace d) :
    rayleighFuncR hH z R v =
      RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ := rfl

/-- For each `R : ℝ`, `v ↦ rayleighFuncR hH z R v` is continuous on `StateSpace d`. -/
theorem continuous_rayleighFuncR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) :
    Continuous (rayleighFuncR hH z R) := by
  have hlin : Continuous (Matrix.toEuclideanLin (gramMatrixR hH z R)) :=
    (Matrix.toEuclideanLin (gramMatrixR hH z R)).continuous_of_finiteDimensional
  exact RCLike.continuous_re.comp (Continuous.inner (𝕜 := ℂ) continuous_id hlin)

/-- For every `R ≥ 0` and `v : StateSpace d`, `0 ≤ rayleighFuncR hH z R v`. -/
theorem rayleighFuncR_nonneg [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (v : StateSpace d) :
    0 ≤ rayleighFuncR hH z R v := by
  rw [rayleighFuncR_def, re_inner_toEuclideanLin_gramMatrixR hH z hR v,
    intervalIntegral.integral_of_le hR]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  have hsub_Ici : Ioc (0 : ℝ) R ⊆ Ici 0 := fun _ h ↦ h.1.le
  have hae_psd : ∀ᵐ t ∂volume.restrict (Ioc 0 R), (H t).PosSemidef :=
    ae_mono (Measure.restrict_mono hsub_Ici le_rfl) hH.ae_posSemidef
  filter_upwards [hae_psd] with t hpsd
  exact hEnergyDensity_nonneg_of_posSemidef hpsd _

/-- **Lemma 2.4**: for every `R : ℝ`, `rayleighFuncR hH z R` attains
its minimum on the unit sphere `Metric.sphere (0 : StateSpace d) 1`. -/
theorem exists_isMinOn_sphere_rayleighFuncR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) :
    ∃ v ∈ Metric.sphere (0 : StateSpace d) 1,
      IsMinOn (rayleighFuncR hH z R) (Metric.sphere (0 : StateSpace d) 1) v := by
  have : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, NeZero.pos d⟩⟩
  exact (isCompact_sphere (0 : StateSpace d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (continuous_rayleighFuncR hH z R).continuousOn

/-- The minimal unit-sphere Rayleigh value `λ_min(R) = inf_{‖v‖ = 1} φ_R(v)`. -/
noncomputable def lambdaMinR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) : ℝ :=
  sInf (rayleighFuncR hH z R '' Metric.sphere (0 : StateSpace d) 1)

/-- For every unit vector `v`, `lambdaMinR hH z R ≤ rayleighFuncR hH z R v`. -/
theorem lambdaMinR_le_rayleighFuncR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) {v : StateSpace d} (hv : ‖v‖ = 1) :
    lambdaMinR hH z R ≤ rayleighFuncR hH z R v := by
  have hv_mem : v ∈ Metric.sphere (0 : StateSpace d) 1 := by simp [hv]
  have hbdd : BddBelow (rayleighFuncR hH z R '' Metric.sphere (0 : StateSpace d) 1) :=
    ((isCompact_sphere (0 : StateSpace d) 1).image (continuous_rayleighFuncR hH z R)).bddBelow
  exact csInf_le hbdd (mem_image_of_mem _ hv_mem)

/-- For every `R ≥ 0`, `0 ≤ lambdaMinR hH z R`. -/
theorem lambdaMinR_nonneg [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ lambdaMinR hH z R := by
  obtain ⟨v, hv_mem, _⟩ := exists_isMinOn_sphere_rayleighFuncR hH z R
  have hne : (rayleighFuncR hH z R '' Metric.sphere (0 : StateSpace d) 1).Nonempty :=
    ⟨rayleighFuncR hH z R v, mem_image_of_mem _ hv_mem⟩
  refine le_csInf hne ?_
  rintro _ ⟨w, _, rfl⟩
  exact rayleighFuncR_nonneg hH z hR w

/-- Existence of a unit minimizer realizing `lambdaMinR hH z R`. -/
theorem exists_unit_rayleighFuncR_eq_lambdaMinR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) :
    ∃ v : StateSpace d, ‖v‖ = 1 ∧ rayleighFuncR hH z R v = lambdaMinR hH z R := by
  obtain ⟨v, hv_mem, hv_min⟩ := exists_isMinOn_sphere_rayleighFuncR hH z R
  have hv_norm : ‖v‖ = 1 := by simpa using hv_mem
  refine ⟨v, hv_norm, le_antisymm ?_ (lambdaMinR_le_rayleighFuncR hH z R hv_norm)⟩
  have hne : (rayleighFuncR hH z R '' Metric.sphere (0 : StateSpace d) 1).Nonempty :=
    ⟨rayleighFuncR hH z R v, mem_image_of_mem _ hv_mem⟩
  refine le_csInf hne ?_
  rintro _ ⟨w, hw_mem, rfl⟩
  exact hv_min hw_mem

end RayleighMinimizers

/-! ### Uniform Upper Bound on $\lambda_{\min}(R)$ in the Upper Half-Plane -/

section UniformRayleighBound

variable {d : ℕ}

private noncomputable def testBasisVec (d : ℕ) [NeZero d] : StateSpace d :=
  EuclideanSpace.single (Sum.inl (0 : Fin d)) (1 : ℂ)

private noncomputable def testComplexVec (d : ℕ) [NeZero d] : StateSpace d :=
  testBasisVec d + Complex.I • Matrix.toEuclideanLin (J d) (testBasisVec d)

private lemma toEuclideanLin_J_testBasisVec (d : ℕ) [NeZero d] :
    Matrix.toEuclideanLin (J d) (testBasisVec d) =
      -EuclideanSpace.single (Sum.inr (0 : Fin d)) (1 : ℂ) := by
  ext k
  change (J d *ᵥ (Pi.single (Sum.inl (0 : Fin d)) (1 : ℂ) : Fin d ⊕ Fin d → ℂ)) k =
    -((Pi.single (Sum.inr (0 : Fin d)) (1 : ℂ) : Fin d ⊕ Fin d → ℂ) k)
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases k with k | k
  · simp [J_def, Matrix.fromBlocks]
  · by_cases hk : k = 0
    · subst hk; simp [J_def, Matrix.fromBlocks]
    · simp [J_def, Matrix.fromBlocks, hk]

private lemma toEuclideanLin_J_testComplexVec (d : ℕ) [NeZero d] :
    Matrix.toEuclideanLin (J d) (testComplexVec d) = (-Complex.I) • testComplexVec d := by
  have hJJ : Matrix.toEuclideanLin (J d) (Matrix.toEuclideanLin (J d) (testBasisVec d)) =
      -testBasisVec d := by
    ext k
    change (J d *ᵥ (J d *ᵥ (testBasisVec d).ofLp)) k = -(testBasisVec d).ofLp k
    rw [Matrix.mulVec_mulVec, J_mul_J, Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  simp only [testComplexVec, map_add, map_smul, hJJ, smul_add, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]
  module

private lemma norm_sq_testComplexVec (d : ℕ) [NeZero d] :
    ‖testComplexVec d‖ ^ 2 = 2 := by
  let i₀ : Fin d ⊕ Fin d := Sum.inl (0 : Fin d)
  let j₀ : Fin d ⊕ Fin d := Sum.inr (0 : Fin d)
  have h1 : testComplexVec d =
      EuclideanSpace.single i₀ (1 : ℂ) - Complex.I • EuclideanSpace.single j₀ (1 : ℂ) := by
    rw [testComplexVec, toEuclideanLin_J_testBasisVec, testBasisVec, smul_neg, sub_eq_add_neg]
  have horth : ⟪EuclideanSpace.single i₀ (1 : ℂ),
      Complex.I • EuclideanSpace.single j₀ (1 : ℂ)⟫_ℂ = 0 := by
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    change Complex.I * dotProduct
      (Pi.single (M := fun _ : Fin d ⊕ Fin d ↦ ℂ) j₀ (1 : ℂ))
      (star (Pi.single (M := fun _ : Fin d ⊕ Fin d ↦ ℂ) i₀ (1 : ℂ))) = 0
    simp only [dotProduct, Pi.star_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_of_ne (Sum.inl_ne_inr (a := (0 : Fin d)) (b := (0 : Fin d))),
        zero_mul, mul_zero]
    · intro j _ hj
      rw [Pi.single_eq_of_ne (M := fun _ : Fin d ⊕ Fin d ↦ ℂ) hj, star_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hsingle_norm : ∀ idx : Fin d ⊕ Fin d, ‖EuclideanSpace.single idx (1 : ℂ)‖ = 1 := by
    intro idx
    have hsq_c : (‖EuclideanSpace.single idx (1 : ℂ)‖ : ℂ) ^ 2 = 1 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (EuclideanSpace.single idx (1 : ℂ))
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      change dotProduct
        (Pi.single (M := fun _ : Fin d ⊕ Fin d ↦ ℂ) idx (1 : ℂ))
        (star (Pi.single (M := fun _ : Fin d ⊕ Fin d ↦ ℂ) idx (1 : ℂ))) =
        (‖EuclideanSpace.single idx (1 : ℂ)‖ : ℂ) ^ 2 at h1
      rw [← h1]
      simp [dotProduct, Pi.single_apply]
    have hsq : ‖EuclideanSpace.single idx (1 : ℂ)‖ ^ 2 = 1 := by exact_mod_cast hsq_c
    nlinarith [norm_nonneg (EuclideanSpace.single idx (1 : ℂ))]
  have hnorm1 : ‖EuclideanSpace.single i₀ (1 : ℂ)‖ = 1 := hsingle_norm i₀
  have hnorm2 : ‖Complex.I • EuclideanSpace.single j₀ (1 : ℂ)‖ = 1 := by
    rw [norm_smul, Complex.norm_I, one_mul, hsingle_norm j₀]
  rw [h1, norm_sub_sq (𝕜 := ℂ), horth, map_zero, hnorm1, hnorm2]
  norm_num

private lemma inner_toEuclideanLin_J_testComplexVec (d : ℕ) [NeZero d] :
    ⟪testComplexVec d, Matrix.toEuclideanLin (J d) (testComplexVec d)⟫_ℂ = -2 * Complex.I := by
  rw [toEuclideanLin_J_testComplexVec, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hnorm : (‖testComplexVec d‖ : ℂ) ^ 2 = 2 := by
    exact_mod_cast norm_sq_testComplexVec d
  change -Complex.I * ((‖testComplexVec d‖ : ℂ) ^ 2) = -2 * Complex.I
  rw [hnorm]
  ring

/-- **Uniform Rayleigh upper bound**: for `0 < Im(z)` and `0 < R`,
`lambdaMinR hH z R ≤ (2 * z.im)⁻¹`. -/
theorem lambdaMinR_le_inv_two_mul_im [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {z : ℂ} (hz : 0 < z.im) {R : ℝ} (hR : 0 < R) :
    lambdaMinR hH z R ≤ (2 * z.im)⁻¹ := by
  have hx₀_ne : testComplexVec d ≠ 0 := by
    intro h0
    have hsq := norm_sq_testComplexVec d
    rw [h0, norm_zero] at hsq
    norm_num at hsq
  have hY_unit : IsUnit (fundMatrix hH z R) := isUnit_fundMatrix hH z hR.le
  obtain ⟨uY, huY⟩ := hY_unit
  let Yinv : Mat2d d := (uY⁻¹ : Units (Mat2d d))
  have hY_mul_Yinv : fundMatrix hH z R * Yinv = 1 := by
    rw [← huY]
    exact uY.mul_inv
  let w : StateSpace d := Matrix.toEuclideanLin Yinv (testComplexVec d)
  have hYw : Matrix.toEuclideanLin (fundMatrix hH z R) w = testComplexVec d := by
    ext k
    have hmul : (fundMatrix hH z R * Yinv) *ᵥ (testComplexVec d).ofLp =
        (1 : Mat2d d) *ᵥ (testComplexVec d).ofLp := by
      rw [hY_mul_Yinv]
    have hmul_k := congr_fun hmul k
    simpa [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hmul_k
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hx₀_ne
    rw [← hYw, hw0, map_zero]
  have hsmul_coe : ∀ (r : ℝ) (x : StateSpace d), r • x = (r : ℂ) • x := by
    intro r x
    ext k
    simp [Complex.real_smul]
  let v : StateSpace d := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hYv : Matrix.toEuclideanLin (fundMatrix hH z R) v = ‖w‖⁻¹ • testComplexVec d := by
    rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from hsmul_coe ‖w‖⁻¹ w, map_smul, hYw,
      ← hsmul_coe ‖w‖⁻¹ (testComplexVec d)]
  have hid := congrArg (fun A : Mat2d d ↦ ⟪v, Matrix.toEuclideanLin A v⟫_ℂ)
    (conjTranspose_fundMatrix_mul_J_mul_sub hH z hR.le)
  have hlhs : ⟪v, Matrix.toEuclideanLin
      ((fundMatrix hH z R)ᴴ * J d * fundMatrix hH z R - J d) v⟫_ℂ =
      ⟪Matrix.toEuclideanLin (fundMatrix hH z R) v,
        Matrix.toEuclideanLin (J d) (Matrix.toEuclideanLin (fundMatrix hH z R) v)⟫_ℂ -
        ⟪v, Matrix.toEuclideanLin (J d) v⟫_ℂ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_toEuclideanLin_conjTranspose_mul_mul]
  have hrhs : ⟪v, Matrix.toEuclideanLin
      ((2 * Complex.I * (z.im : ℂ)) • gramMatrixR hH z R) v⟫_ℂ =
      (2 * Complex.I * (z.im : ℂ)) * ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ := by
    have h1 : Matrix.toEuclideanLin ((2 * Complex.I * (z.im : ℂ)) • gramMatrixR hH z R) v =
        (2 * Complex.I * (z.im : ℂ)) • Matrix.toEuclideanLin (gramMatrixR hH z R) v := by
      ext k; simp [Matrix.toEuclideanLin]
    rw [h1, inner_smul_right]
  have hJ_smul : Matrix.toEuclideanLin (J d) (‖w‖⁻¹ • testComplexVec d) =
      ((‖w‖⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanLin (J d) (testComplexVec d) := by
    rw [hsmul_coe ‖w‖⁻¹ (testComplexVec d), map_smul]
  rw [hlhs, hrhs, hYv, hJ_smul, hsmul_coe ‖w‖⁻¹ (testComplexVec d),
    inner_smul_left, inner_smul_right, inner_toEuclideanLin_J_testComplexVec] at hid
  have hHerm_Q : (gramMatrixR hH z R).IsHermitian := isHermitian_gramMatrixR hH z hR.le
  have hQ_real : ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ =
      (rayleighFuncR hH z R v : ℂ) := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm_Q
    have hconj : starRingEnd ℂ ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ =
        ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ := by
      have h1 := hsym v v
      rw [← inner_conj_symm] at h1
      simpa [Complex.star_def] using h1
    have him : (⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj
    apply Complex.ext
    · simp [rayleighFuncR_def]
    · simp [him]
  rw [hQ_real] at hid
  have him_eq := congrArg Complex.im hid
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_im, Complex.neg_re, mul_zero, zero_mul,
    zero_add, mul_one, neg_zero] at him_eq
  norm_num at him_eq
  have hJv_bound : |(⟪v, Matrix.toEuclideanLin (J d) v⟫_ℂ).im| ≤ 1 := by
    calc |(⟪v, Matrix.toEuclideanLin (J d) v⟫_ℂ).im|
      _ ≤ ‖⟪v, Matrix.toEuclideanLin (J d) v⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (J d) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖J d‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((J d).l2_opNorm_mulVec v) (norm_nonneg v)
      _ ≤ 1 * (1 * 1) := by
          rw [hv_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (l2_opNorm_J_le_one d) zero_le_one) zero_le_one
      _ = 1 := by ring
  have him_ge : -1 ≤ (⟪v, Matrix.toEuclideanLin (J d) v⟫_ℂ).im := (abs_le.mp hJv_bound).1
  have hsq_nonneg : 0 ≤ ‖w‖⁻¹ * (‖w‖⁻¹ * 2) := by positivity
  have hprod_le : 2 * z.im * rayleighFuncR hH z R v ≤ 1 := by linarith
  have h2z_pos : 0 < 2 * z.im := by linarith
  have hray_le : rayleighFuncR hH z R v ≤ (2 * z.im)⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀' h2z_pos).mpr hprod_le
  exact (lambdaMinR_le_rayleighFuncR hH z R hv_norm).trans hray_le

end UniformRayleighBound

/-! ### Theorem 2.5: Existence of Nontrivial $H$-Integrable Solutions -/

section ExistenceHIntegrable

variable {d : ℕ}

private noncomputable def toEuclideanRCLM (A : Mat2d d) : StateSpace d →L[ℝ] StateSpace d :=
  ((Matrix.toEuclideanLin A).restrictScalars ℝ).toContinuousLinearMap

private lemma toEuclideanRCLM_apply (A : Mat2d d) (x : StateSpace d) :
    toEuclideanRCLM A x = Matrix.toEuclideanLin A x := rfl

private lemma continuous_toEuclideanRCLM_mat (d : ℕ) :
    Continuous (fun A : Mat2d d ↦ toEuclideanRCLM A) := by
  let opOfMat : Mat2d d →ₗ[ℝ] (StateSpace d →L[ℝ] StateSpace d) :=
    { toFun := toEuclideanRCLM
      map_add' := fun A B ↦ by ext x; simp [toEuclideanRCLM_apply, map_add]
      map_smul' := fun r A ↦ by
        ext x i
        simp [toEuclideanRCLM_apply, Matrix.toEuclideanLin, Matrix.smul_mulVec] }
  exact opOfMat.continuous_of_finiteDimensional

private noncomputable def energyQuadFormMat (d : ℕ) (p : Mat2d d × StateSpace d) : ℝ :=
  RCLike.re ⟪p.2, toEuclideanRCLM p.1 p.2⟫_ℂ

private lemma continuous_energyQuadFormMat (d : ℕ) : Continuous (energyQuadFormMat d) := by
  have h1 : Continuous (fun p : Mat2d d × StateSpace d ↦ toEuclideanRCLM p.1 p.2) :=
    ((continuous_toEuclideanRCLM_mat d).comp continuous_fst).clm_apply continuous_snd
  exact RCLike.continuous_re.comp (Continuous.inner (𝕜 := ℂ) continuous_snd h1)

private lemma aestronglyMeasurable_hEnergyDensity_Ioc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (T : ℝ) (c : StateSpace d) :
    AEStronglyMeasurable (hEnergyDensity H (solOfVec hH z c)) (volume.restrict (Ioc 0 T)) := by
  have h1 : hEnergyDensity H (solOfVec hH z c) =
      fun t ↦ energyQuadFormMat d (H t, solOfVec hH z c t) := by
    funext t
    rfl
  rw [h1]
  have hsub_Ici : Ioc (0 : ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1.le
  have hH_ioc : AEStronglyMeasurable H (volume.restrict (Ioc 0 T)) :=
    hH.aeStronglyMeasurable.mono_measure (Measure.restrict_mono hsub_Ici le_rfl)
  have hsol_cont : ContinuousOn (solOfVec hH z c) (Ioc 0 T) :=
    (isCanonicalSolution_solOfVec hH z c).1.mono hsub_Ici
  exact (continuous_energyQuadFormMat d).comp_aestronglyMeasurable
    (hH_ioc.prodMk (hsol_cont.aestronglyMeasurable measurableSet_Ioc))

private lemma norm_hEnergyDensity_solOfVec_le [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {T K : ℝ}
    (hY : ∀ t ∈ Icc 0 T, ‖fundMatrix hH z t‖ ≤ K)
    (c : StateSpace d) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ‖hEnergyDensity H (solOfVec hH z c) t‖ ≤ (K * ‖c‖) ^ 2 * ‖H t‖ := by
  have ht_icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hsol_norm : ‖solOfVec hH z c t‖ ≤ K * ‖c‖ := by
    calc ‖solOfVec hH z c t‖
      _ = ‖Matrix.toEuclideanLin (fundMatrix hH z t) c‖ := rfl
      _ ≤ ‖fundMatrix hH z t‖ * ‖c‖ := (fundMatrix hH z t).l2_opNorm_mulVec c
      _ ≤ K * ‖c‖ := mul_le_mul_of_nonneg_right (hY t ht_icc) (norm_nonneg c)
  have hinner_norm : ‖⟪solOfVec hH z c t, Matrix.toEuclideanLin (H t) (solOfVec hH z c t)⟫_ℂ‖ ≤
      ‖solOfVec hH z c t‖ ^ 2 * ‖H t‖ := by
    calc ‖⟪solOfVec hH z c t, Matrix.toEuclideanLin (H t) (solOfVec hH z c t)⟫_ℂ‖
      _ ≤ ‖solOfVec hH z c t‖ * ‖Matrix.toEuclideanLin (H t) (solOfVec hH z c t)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖solOfVec hH z c t‖ * (‖H t‖ * ‖solOfVec hH z c t‖) :=
          mul_le_mul_of_nonneg_left
            ((H t).l2_opNorm_mulVec (solOfVec hH z c t)) (norm_nonneg (solOfVec hH z c t))
      _ = ‖solOfVec hH z c t‖ ^ 2 * ‖H t‖ := by ring
  calc ‖hEnergyDensity H (solOfVec hH z c) t‖
    _ = |RCLike.re ⟪solOfVec hH z c t,
          Matrix.toEuclideanLin (H t) (solOfVec hH z c t)⟫_ℂ| := Real.norm_eq_abs _
    _ ≤ ‖⟪solOfVec hH z c t, Matrix.toEuclideanLin (H t) (solOfVec hH z c t)⟫_ℂ‖ :=
        RCLike.abs_re_le_norm _
    _ ≤ ‖solOfVec hH z c t‖ ^ 2 * ‖H t‖ := hinner_norm
    _ ≤ (K * ‖c‖) ^ 2 * ‖H t‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsol_norm 2) (norm_nonneg _)

private lemma integrableOn_hEnergyDensity_Ioc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {T : ℝ} (hT : 0 < T) (c : StateSpace d) :
    IntegrableOn (hEnergyDensity H (solOfVec hH z c)) (Ioc 0 T) := by
  obtain ⟨C_T, _, M_T, _, hY⟩ := exists_constants_norm_fundMatrix_le hH z hT
  have hint_H : IntegrableOn (fun t ↦ ((C_T * Real.exp M_T) * ‖c‖) ^ 2 * ‖H t‖) (Ioc 0 T) :=
    ((hH.integrableOn_Icc T).norm.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).const_mul _
  refine hint_H.mono' (aestronglyMeasurable_hEnergyDensity_Ioc hH z T c) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact norm_hEnergyDensity_solOfVec_le hH z hY c ht

private lemma continuous_hEnergyDensity_solOfVec_eval [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (t : ℝ) :
    Continuous (fun c : StateSpace d ↦ hEnergyDensity H (solOfVec hH z c) t) := by
  have hY : Continuous (fun c : StateSpace d ↦ solOfVec hH z c t) :=
    (Matrix.toEuclideanLin (fundMatrix hH z t)).continuous_of_finiteDimensional
  have hHY : Continuous (fun c : StateSpace d ↦ Matrix.toEuclideanLin (H t) (solOfVec hH z c t)) :=
    (Matrix.toEuclideanLin (H t)).continuous_of_finiteDimensional.comp hY
  exact RCLike.continuous_re.comp (Continuous.inner (𝕜 := ℂ) hY hHY)

/-- **Theorem 2.5**: for every `z : ℂ` in the upper half-plane (`0 < z.im`),
the trace-normed canonical system `J u'(t) = z H(t) u(t)` admits a nontrivial $H$-integrable
solution `u` on `[0, ∞)` (with `‖u(0)‖ = 1`). -/
theorem exists_nontrivial_hIntegrable_solution [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {z : ℂ} (hz : 0 < z.im) :
    ∃ u : ℝ → StateSpace d,
      IsCanonicalSolution H z u ∧ IsHIntegrable H u ∧ u 0 ≠ 0 ∧ u ≠ 0 := by
  choose v hv_norm hv_min using fun n : ℕ ↦
    exists_unit_rayleighFuncR_eq_lambdaMinR hH z ((n : ℝ) + 1)
  have hv_mem : ∀ n : ℕ, v n ∈ Metric.sphere (0 : StateSpace d) 1 := fun n ↦ by simp [hv_norm n]
  obtain ⟨v_inf, hv_inf_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : StateSpace d) 1).tendsto_subseq hv_mem
  have hv_inf_norm : ‖v_inf‖ = 1 := by simpa using hv_inf_mem
  have hv_inf_ne : v_inf ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_inf_norm
    norm_num at hv_inf_norm
  have hT_bound : ∀ {T : ℝ}, 0 < T →
      ∫ t in Ioc 0 T, hEnergyDensity H (solOfVec hH z v_inf) t ≤ (2 * z.im)⁻¹ := by
    intro T hT
    obtain ⟨C_T, _, M_T, _, hY_bound⟩ := exists_constants_norm_fundMatrix_le hH z hT
    let K : ℝ := C_T * Real.exp M_T
    have hdom_int : Integrable (fun t ↦ K ^ 2 * ‖H t‖) (volume.restrict (Ioc 0 T)) :=
      ((hH.integrableOn_Icc T).norm.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).const_mul (K ^ 2)
    have htendsto_int : Tendsto
        (fun n : ℕ ↦ ∫ t in Ioc 0 T, hEnergyDensity H (solOfVec hH z (v (φ n))) t)
        atTop (𝓝 (∫ t in Ioc 0 T, hEnergyDensity H (solOfVec hH z v_inf) t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ K ^ 2 * ‖H t‖)
        (Eventually.of_forall fun n ↦ aestronglyMeasurable_hEnergyDensity_Ioc hH z T (v (φ n)))
        (Eventually.of_forall fun n ↦ ?_)
        hdom_int
        (Eventually.of_forall fun t ↦
          ((continuous_hEnergyDensity_solOfVec_eval hH z t).tendsto v_inf).comp hφ_lim)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 := norm_hEnergyDensity_solOfVec_le hH z hY_bound (v (φ n)) ht
      simpa [hv_norm (φ n)] using h1
    have hev_le : ∀ᶠ n : ℕ in atTop,
        ∫ t in Ioc 0 T, hEnergyDensity H (solOfVec hH z (v (φ n))) t ≤ (2 * z.im)⁻¹ := by
      rw [eventually_atTop]
      refine ⟨⌈T⌉₊, fun n hn ↦ ?_⟩
      have hTn : T ≤ (φ n : ℝ) + 1 := by
        have h1 : T ≤ (n : ℝ) := Nat.le_of_ceil_le hn
        have h2 : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
        linarith
      have hRn_pos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      calc ∫ t in Ioc 0 T, hEnergyDensity H (solOfVec hH z (v (φ n))) t
        _ = ∫ t in (0 : ℝ)..T, hEnergyDensity H (solOfVec hH z (v (φ n))) t :=
            (intervalIntegral.integral_of_le hT.le).symm
        _ = rayleighFuncR hH z T (v (φ n)) :=
            (re_inner_toEuclideanLin_gramMatrixR hH z hT.le (v (φ n))).symm
        _ ≤ rayleighFuncR hH z ((φ n : ℝ) + 1) (v (φ n)) :=
            gramMatrixR_mono hH z hT.le hTn (v (φ n))
        _ = lambdaMinR hH z ((φ n : ℝ) + 1) := hv_min (φ n)
        _ ≤ (2 * z.im)⁻¹ := lambdaMinR_le_inv_two_mul_im hH hz hRn_pos
    exact le_of_tendsto htendsto_int hev_le
  have hint_inf : IsHIntegrable H (solOfVec hH z v_inf) := by
    change IntegrableOn (hEnergyDensity H (solOfVec hH z v_inf)) (Ioi 0)
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((2 * z.im)⁻¹) 0 (b := fun k : ℕ ↦ (k : ℝ) + 1)
      (fun k : ℕ ↦ integrableOn_hEnergyDensity_Ioc hH z (by positivity) v_inf)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hRk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [intervalIntegral.integral_of_le (a := 0) (b := (k : ℝ) + 1) hRk.le]
    have hae_nn : ∀ᵐ t ∂volume.restrict (Ioc 0 ((k : ℝ) + 1)),
        0 ≤ hEnergyDensity H (solOfVec hH z v_inf) t := by
      have hsub_Ici : Ioc (0 : ℝ) ((k : ℝ) + 1) ⊆ Ici 0 := fun _ h ↦ h.1.le
      have hae_psd : ∀ᵐ t ∂volume.restrict (Ioc 0 ((k : ℝ) + 1)), (H t).PosSemidef :=
        ae_mono (Measure.restrict_mono hsub_Ici le_rfl) hH.ae_posSemidef
      filter_upwards [hae_psd] with t hpsd
      exact hEnergyDensity_nonneg_of_posSemidef hpsd _
    have hcongr : (∫ t in Ioc 0 ((k : ℝ) + 1), ‖hEnergyDensity H (solOfVec hH z v_inf) t‖) =
        ∫ t in Ioc 0 ((k : ℝ) + 1), hEnergyDensity H (solOfVec hH z v_inf) t := by
      refine integral_congr_ae ?_
      filter_upwards [hae_nn] with t ht
      exact Real.norm_of_nonneg ht
    rw [hcongr]
    exact hT_bound hRk
  refine ⟨solOfVec hH z v_inf, isCanonicalSolution_solOfVec hH z v_inf, hint_inf, ?_, ?_⟩
  · simpa [solOfVec_zero] using hv_inf_ne
  · intro hu0
    apply hv_inf_ne
    have h0 := congr_fun hu0 0
    simpa [solOfVec_zero] using h0

/-- **Theorem 2.5 (subspace form)**: for every `z : ℂ` in the upper half-plane (`0 < z.im`),
the $H$-integrable initial-value subspace `hIntegrableSubspace hH z` is nontrivial (`≠ ⊥`). -/
theorem hIntegrableSubspace_ne_bot [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {z : ℂ} (hz : 0 < z.im) :
    hIntegrableSubspace hH z ≠ ⊥ := by
  obtain ⟨u, hu_sol, hu_int, hu0, _⟩ := exists_nontrivial_hIntegrable_solution hH hz
  intro hbot
  have hmem : u 0 ∈ hIntegrableSubspace hH z := by
    rw [mem_hIntegrableSubspace_iff]
    have heq : EqOn u (solOfVec hH z (u 0)) (Ioi 0) :=
      (eqOn_solOfVec_of_isCanonicalSolution hH z hu_sol).mono Ioi_subset_Ici_self
    exact hu_int.congr_fun
      (fun t ht ↦ by simp only [hEnergyDensity_apply, heq ht]) measurableSet_Ioi
  rw [hbot, Submodule.mem_bot] at hmem
  exact hu0 hmem

end ExistenceHIntegrable

end Papers.arxiv_2609_13208
