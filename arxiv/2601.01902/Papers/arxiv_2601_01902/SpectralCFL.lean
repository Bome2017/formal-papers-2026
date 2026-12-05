module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2601_01902.DiscreteOperators

/-!
# Fourier Symbol, Numerical Wave Speed, DFT Diagonalization, and Maxwell Block Operators

Supplementary Fourier symbol, numerical wave-speed, discrete Fourier diagonalization on `ZMod N`,
and skew-Hermitian semi-discrete Maxwell block-operator analysis for the skew-adjoint periodic
convolution stencils of Section 2.2 (`\eqref{eq:stencil}`–`\eqref{eq:semidiscrete}`) of Victory C.
Obieke and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from
Noisy Data for Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).

## Main declarations

* **Fourier symbol**: `Papers.arxiv_2601_01902.stencilSymbol`,
  `Papers.arxiv_2601_01902.continuous_stencilSymbol`,
  `Papers.arxiv_2601_01902.stencilSymbol_periodic`,
  `Papers.arxiv_2601_01902.stencilSymbol_zero_stencil`,
  `Papers.arxiv_2601_01902.star_stencilSymbol`, and for `IsSkewStencil w`:
  `Papers.arxiv_2601_01902.stencilSymbol_skew_eq_two_I_mul_sum_sin`,
  `Papers.arxiv_2601_01902.stencilSymbol_re_eq_zero`,
  `Papers.arxiv_2601_01902.stencilSymbol_neg`, and
  `Papers.arxiv_2601_01902.star_stencilSymbol_eq_neg`.
* **Numerical wave speed**: `Papers.arxiv_2601_01902.maxWaveSpeed`,
  `Papers.arxiv_2601_01902.maxWaveSpeed_nonneg`,
  `Papers.arxiv_2601_01902.norm_stencilSymbol_le_maxWaveSpeed`,
  `Papers.arxiv_2601_01902.exists_isMaxOn_norm_stencilSymbol`,
  `Papers.arxiv_2601_01902.maxWaveSpeed_le_sum_abs`,
  `Papers.arxiv_2601_01902.stencilSymbol_centeredDiffStencil`, and
  `Papers.arxiv_2601_01902.maxWaveSpeed_centeredDiffStencil`.
* **DFT diagonalization of periodic convolution**: `Papers.arxiv_2601_01902.modeAngle`,
  `Papers.arxiv_2601_01902.convOpℂ`, `Papers.arxiv_2601_01902.convMatrixℂ`,
  `Papers.arxiv_2601_01902.dft_convOpℂ_eq_stencilSymbol_mul`, and
  `Papers.arxiv_2601_01902.unitaryDFT_convOpℂ_eq_stencilSymbol_mul`.
* **Maxwell block matrices and $2 \times 2$ Fourier blocks**:
  `Papers.arxiv_2601_01902.maxwellBlockMatrix`,
  `Papers.arxiv_2601_01902.transpose_maxwellBlockMatrix_eq_neg`,
  `Papers.arxiv_2601_01902.maxwellFourierBlock`,
  `Papers.arxiv_2601_01902.isSkewHermitian_maxwellFourierBlock`,
  `Papers.arxiv_2601_01902.maxwellFourierBlock_eigen_pos`,
  `Papers.arxiv_2601_01902.maxwellFourierBlock_eigen_neg`,
  `Papers.arxiv_2601_01902.det_sub_maxwellFourierBlock`, and
  `Papers.arxiv_2601_01902.maxwellFourierBlock_eigen_imag`.

## Source correspondence

* Supplementary Fourier and spectral analysis for Section 2.2 (`sec:stencils`,
  `\eqref{eq:stencil}`–`\eqref{eq:semidiscrete}`):
  * Stencil Fourier symbol and DFT diagonalization: `stencilSymbol`,
    `stencilSymbol_skew_eq_two_I_mul_sum_sin`, `stencilSymbol_re_eq_zero`, `stencilSymbol_neg`,
    `dft_convOpℂ_eq_stencilSymbol_mul`, `unitaryDFT_convOpℂ_eq_stencilSymbol_mul`.
  * Block semi-discrete Maxwell operator (`\eqref{eq:semidiscrete}`) and purely imaginary modal
    eigenvalues (`\lambda(\theta) = \pm \mathrm{i} |\mu(\theta)|`): `maxwellBlockMatrix`,
    `transpose_maxwellBlockMatrix_eq_neg`, `maxwellFourierBlock`,
    `isSkewHermitian_maxwellFourierBlock`, `maxwellFourierBlock_eigen_pos`,
    `maxwellFourierBlock_eigen_neg`, `maxwellFourierBlock_eigen_imag`,
    `det_sub_maxwellFourierBlock`.
  * Maximal numerical wave speed and centered-difference benchmark: `maxWaveSpeed`,
    `exists_isMaxOn_norm_stencilSymbol`, `stencilSymbol_centeredDiffStencil`,
    `maxWaveSpeed_centeredDiffStencil`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix ZMod

/-! ### Fourier Symbol of a Periodic Convolution Stencil -/

section FourierSymbol

/-- Continuous Fourier symbol `\mu(\theta) = \sum_{k=-R}^R w_k e^{\mathrm{i} k \theta}` of a
stencil `w : StencilIdx R → ℝ`. -/
noncomputable def stencilSymbol {R : ℕ} (w : StencilIdx R → ℝ) (θ : ℝ) : ℂ :=
  ∑ k : StencilIdx R, (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ))

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.stencilSymbol`. -/
theorem stencilSymbol_def {R : ℕ} (w : StencilIdx R → ℝ) :
    stencilSymbol w =
      fun θ : ℝ ↦ ∑ k : StencilIdx R, (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ)) :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.stencilSymbol`. -/
@[simp, grind =]
theorem stencilSymbol_apply {R : ℕ} (w : StencilIdx R → ℝ) (θ : ℝ) :
    stencilSymbol w θ =
      ∑ k : StencilIdx R, (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ)) :=
  by rfl

/-- Continuity of `stencilSymbol w : ℝ → ℂ` for any stencil `w`. -/
theorem continuous_stencilSymbol {R : ℕ} (w : StencilIdx R → ℝ) :
    Continuous (stencilSymbol w) := by
  rw [stencilSymbol_def]
  suffices ∀ s : Finset (StencilIdx R),
      Continuous (fun θ : ℝ ↦ ∑ k ∈ s, (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ)))
    from this Finset.univ
  intro s; classical
  refine Finset.induction_on s continuous_const fun k s hk ih ↦ ?_
  have hterm : Continuous (fun θ : ℝ ↦
      (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ))) :=
    Continuous.mul continuous_const
      (Complex.continuous_exp.comp (Continuous.mul continuous_const Complex.continuous_ofReal))
  have heq : (fun θ : ℝ ↦
      ∑ j ∈ insert k s, (w j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) =
      (fun θ : ℝ ↦ (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ))) +
        (fun θ : ℝ ↦ ∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) :=
    funext fun _ ↦ Finset.sum_insert hk
  rw [heq]
  exact hterm.add ih

/-- `2\pi`-periodicity of `stencilSymbol w`. -/
theorem stencilSymbol_periodic {R : ℕ} (w : StencilIdx R → ℝ) (θ : ℝ) :
    stencilSymbol w (θ + 2 * Real.pi) = stencilSymbol w θ := by
  simp only [stencilSymbol_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have harg : Complex.I * (k.1 : ℂ) * ((θ : ℂ) + 2 * ↑Real.pi) =
      Complex.I * (k.1 : ℂ) * (θ : ℂ) + (k.1 : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- The Fourier symbol of the zero stencil vanishes identically. -/
theorem stencilSymbol_zero_stencil (R : ℕ) (θ : ℝ) :
    stencilSymbol (0 : StencilIdx R → ℝ) θ = 0 := by simp [stencilSymbol_apply]

/-- Complex conjugation of `stencilSymbol w θ` flips the sign of `θ` for any real stencil `w`. -/
theorem star_stencilSymbol {R : ℕ} (w : StencilIdx R → ℝ) (θ : ℝ) :
    star (stencilSymbol w θ) = stencilSymbol w (-θ) := by
  simp only [stencilSymbol_apply, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_intCast, Complex.conj_I, Complex.ofReal_neg]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2; ring

/-- Oddness of `stencilSymbol w` (`\mu(-\theta) = -\mu(\theta)`) when `IsSkewStencil w`. -/
theorem stencilSymbol_neg {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (θ : ℝ) :
    stencilSymbol w (-θ) = -stencilSymbol w θ := by
  rw [stencilSymbol_apply, stencilSymbol_apply, ← Finset.sum_neg_distrib]
  refine (Equiv.sum_comp (stencilNegEquiv R)
    (fun k : StencilIdx R ↦
      (w k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * ((-θ : ℝ) : ℂ)))).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stencilNegEquiv_apply, coe_stencilNeg, hw.neg_apply, Complex.ofReal_neg,
    Complex.ofReal_neg, Int.cast_neg]
  ring_nf

/-- For a skew-symmetric stencil, `stencilSymbol w 0 = 0`. -/
theorem stencilSymbol_zero_angle {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) :
    stencilSymbol w 0 = 0 := by
  have h := stencilSymbol_neg hw 0; rw [neg_zero] at h; exact CharZero.eq_neg_self_iff.mp h

/-- Conjugate skew-symmetry `star (stencilSymbol w θ) = -stencilSymbol w θ` for `IsSkewStencil w`.
-/
theorem star_stencilSymbol_eq_neg {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    (θ : ℝ) : star (stencilSymbol w θ) = -stencilSymbol w θ := by
  rw [star_stencilSymbol, stencilSymbol_neg hw]

private def stencilSignSplitEquiv (R : ℕ) : Option (Fin R ⊕ Fin R) ≃ StencilIdx R where
  toFun
    | none => stencilZero
    | some (Sum.inl k) => stencilOfNat ((k : ℕ) + 1) k.isLt
    | some (Sum.inr k) => stencilNegNat ((k : ℕ) + 1) k.isLt
  invFun ℓ :=
    if h0 : ℓ.1 = 0 then none
    else if hpos : 0 < ℓ.1 then
      some (Sum.inl ⟨ℓ.1.natAbs - 1, by have := stencilIdx_natAbs_le ℓ; omega⟩)
    else
      some (Sum.inr ⟨ℓ.1.natAbs - 1, by have := stencilIdx_natAbs_le ℓ; omega⟩)
  left_inv x := by
    rcases x with _ | (k | k)
    · dsimp only
      have h0 : ((stencilZero : StencilIdx R) : ℤ) = 0 := coe_stencilZero R
      simp only [h0, ↓reduceDIte]
    · dsimp only
      have hkne : (stencilOfNat ((k : ℕ) + 1) k.isLt : ℤ) ≠ 0 := by rw [coe_stencilOfNat]; omega
      have hkpos : 0 < (stencilOfNat ((k : ℕ) + 1) k.isLt : ℤ) := by rw [coe_stencilOfNat]; omega
      simp only [hkne, ↓reduceDIte, hkpos]
      exact congrArg (some ∘ Sum.inl) (Fin.ext (by simp only [coe_stencilOfNat]; omega))
    · dsimp only
      have hkne : (stencilNegNat ((k : ℕ) + 1) k.isLt : ℤ) ≠ 0 := by rw [coe_stencilNegNat]; omega
      have hknot : ¬ 0 < (stencilNegNat ((k : ℕ) + 1) k.isLt : ℤ) := by
        rw [coe_stencilNegNat]; omega
      simp only [hkne, ↓reduceDIte, hknot]
      exact congrArg (some ∘ Sum.inr) (Fin.ext (by simp only [coe_stencilNegNat]; omega))
  right_inv ℓ := by
    by_cases h0 : ℓ.1 = 0
    · dsimp only; simp only [h0, ↓reduceDIte]; ext; exact coe_stencilZero R ▸ h0.symm
    · by_cases hpos : 0 < ℓ.1
      · dsimp only; simp only [h0, hpos, ↓reduceDIte]; ext; rw [coe_stencilOfNat]; omega
      · dsimp only; simp only [h0, hpos, ↓reduceDIte]; ext; rw [coe_stencilNegNat]; omega

private lemma sum_stencilIdx_split {R : ℕ} {M : Type*} [AddCommMonoid M] (f : StencilIdx R → M) :
    (∑ ℓ : StencilIdx R, f ℓ) = f stencilZero +
      (∑ k : Fin R, f (stencilOfNat ((k : ℕ) + 1) k.isLt)) +
      (∑ k : Fin R, f (stencilNegNat ((k : ℕ) + 1) k.isLt)) := by
  rw [← Equiv.sum_comp (stencilSignSplitEquiv R)]
  exact (Fintype.sum_option _).trans (by rw [Fintype.sum_sum_type, add_assoc]; rfl)

/-- Explicit sine-series representation `\mu(\theta) = 2\mathrm{i} \sum_{k=1}^R w_k \sin(k\theta)`
of `stencilSymbol w θ` for any skew-symmetric stencil `w`. -/
theorem stencilSymbol_skew_eq_two_I_mul_sum_sin {R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) (θ : ℝ) :
    stencilSymbol w θ = 2 * Complex.I *
      ((∑ k : Fin R, w (stencilOfNat ((k : ℕ) + 1) k.isLt) *
        Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
  have hw0 : w stencilZero = 0 := by
    have h0 : w stencilZero = -w stencilZero := by
      simpa using (isSkewStencil_iff w).mp hw stencilZero
    linarith
  have hwk_fn : ∀ k : Fin R,
      w (stencilNegNat ((k : ℕ) + 1) k.isLt) = -w (stencilOfNat ((k : ℕ) + 1) k.isLt) := by
    intro k
    simpa [← stencilNeg_stencilOfNat] using
      (isSkewStencil_iff w).mp hw (stencilOfNat ((k : ℕ) + 1) k.isLt)
  rw [stencilSymbol_apply, sum_stencilIdx_split, hw0, Complex.ofReal_zero, zero_mul,
    zero_add, ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwk := hwk_fn k
  let x : ℝ := (((k : ℕ) + 1 : ℕ) : ℝ) * θ
  have hp : Complex.I * ((stencilOfNat ((k : ℕ) + 1) k.isLt : ℤ) : ℂ) * (θ : ℂ) =
      (x : ℂ) * Complex.I := by rw [coe_stencilOfNat]; dsimp [x]; push_cast; ring
  have hm : Complex.I * ((stencilNegNat ((k : ℕ) + 1) k.isLt : ℤ) : ℂ) * (θ : ℂ) =
      ((-x : ℝ) : ℂ) * Complex.I := by rw [coe_stencilNegNat]; dsimp [x]; push_cast; ring
  rw [hwk, Complex.ofReal_neg, hp, hm, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
  dsimp [x]; ring

/-- Every skew-symmetric stencil has purely imaginary Fourier symbol: `(stencilSymbol w θ).re = 0`.
-/
theorem stencilSymbol_re_eq_zero {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    (θ : ℝ) : (stencilSymbol w θ).re = 0 := by
  let S : ℝ := ∑ k : Fin R,
    w (stencilOfNat ((k : ℕ) + 1) k.isLt) * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * θ)
  have h : stencilSymbol w θ = 2 * Complex.I * (S : ℂ) :=
    stencilSymbol_skew_eq_two_I_mul_sum_sin hw θ
  rw [h]; simp

/-- Imaginary part of `stencilSymbol w θ` for a skew-symmetric stencil `w`. -/
theorem stencilSymbol_im_eq_two_mul_sum_sin {R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) (θ : ℝ) :
    (stencilSymbol w θ).im = 2 * ∑ k : Fin R,
      w (stencilOfNat ((k : ℕ) + 1) k.isLt) * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * θ) := by
  let S : ℝ := ∑ k : Fin R,
    w (stencilOfNat ((k : ℕ) + 1) k.isLt) * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * θ)
  have h : stencilSymbol w θ = 2 * Complex.I * (S : ℂ) :=
    stencilSymbol_skew_eq_two_I_mul_sum_sin hw θ
  conv_lhs => rw [h]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  dsimp [S]; ring

end FourierSymbol

/-! ### Numerical Wave Speed and Centered-Difference Benchmark -/

section WaveSpeed

/-- Maximal numerical wave speed `c_{\max} = \sup_{\theta \in [-\pi, \pi]} |\mu(\theta)|` of a
stencil `w : StencilIdx R → ℝ`. -/
noncomputable def maxWaveSpeed {R : ℕ} (w : StencilIdx R → ℝ) : ℝ :=
  sSup ((fun θ ↦ ‖stencilSymbol w θ‖) '' Set.Icc (-Real.pi) Real.pi)

/-- Definitional characterization of `Papers.arxiv_2601_01902.maxWaveSpeed`. -/
theorem maxWaveSpeed_def {R : ℕ} (w : StencilIdx R → ℝ) :
    maxWaveSpeed w = sSup ((fun θ ↦ ‖stencilSymbol w θ‖) '' Set.Icc (-Real.pi) Real.pi) :=
  by rfl

private lemma bddAbove_image_norm_stencilSymbol {R : ℕ} (w : StencilIdx R → ℝ) :
    BddAbove ((fun θ ↦ ‖stencilSymbol w θ‖) '' Set.Icc (-Real.pi) Real.pi) :=
  (isCompact_Icc.image (continuous_stencilSymbol w).norm).bddAbove

private lemma nonempty_Icc_neg_pi_pi : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
  Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])

/-- The zero stencil has `maxWaveSpeed` equal to `0`. -/
@[simp, grind =]
theorem maxWaveSpeed_zero_stencil (R : ℕ) : maxWaveSpeed (0 : StencilIdx R → ℝ) = 0 := by
  rw [maxWaveSpeed_def]
  have himg : ((fun θ ↦ ‖stencilSymbol (0 : StencilIdx R → ℝ) θ‖) '' Set.Icc (-Real.pi) Real.pi) =
      {0} := by
    ext y
    simp only [Set.mem_image, stencilSymbol_zero_stencil, norm_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      hy.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Upper bound `‖stencilSymbol w θ‖ ≤ maxWaveSpeed w` for `θ ∈ Set.Icc (-Real.pi) Real.pi`. -/
theorem norm_stencilSymbol_le_maxWaveSpeed_of_mem_Icc {R : ℕ} (w : StencilIdx R → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖stencilSymbol w θ‖ ≤ maxWaveSpeed w :=
  le_csSup (bddAbove_image_norm_stencilSymbol w) ⟨θ, hθ, rfl⟩

/-- Global upper bound `‖stencilSymbol w θ‖ ≤ maxWaveSpeed w` for all `θ : ℝ`, extending from
`[-\pi, \pi]` to `ℝ` by `2\pi`-periodicity. -/
theorem norm_stencilSymbol_le_maxWaveSpeed {R : ℕ} (w : StencilIdx R → ℝ) (θ : ℝ) :
    ‖stencilSymbol w θ‖ ≤ maxWaveSpeed w := by
  have hp : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ₀_mem : θ₀ ∈ Set.Icc (-Real.pi) Real.pi := by
    have hle : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hlt : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ hp).mp hle
    have h2 : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
    exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hper : Function.Periodic (stencilSymbol w) (2 * Real.pi) := stencilSymbol_periodic w
  have heq : stencilSymbol w θ = stencilSymbol w θ₀ := by
    have hθ : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    rw [hθ]
    simpa [mul_comm] using hper.int_mul k θ₀
  rw [heq]
  exact norm_stencilSymbol_le_maxWaveSpeed_of_mem_Icc w hθ₀_mem

/-- Nonnegativity of `maxWaveSpeed w` for every stencil `w`. -/
theorem maxWaveSpeed_nonneg {R : ℕ} (w : StencilIdx R → ℝ) : 0 ≤ maxWaveSpeed w :=
  le_trans (norm_nonneg _) (norm_stencilSymbol_le_maxWaveSpeed w 0)

/-- Attainment of `maxWaveSpeed w` on the compact interval `[-\pi, \pi]`: there exists
`θ₀ ∈ Set.Icc (-Real.pi) Real.pi` maximizing `‖stencilSymbol w ·‖` and satisfying
`‖stencilSymbol w θ₀‖ = maxWaveSpeed w`. -/
theorem exists_isMaxOn_norm_stencilSymbol {R : ℕ} (w : StencilIdx R → ℝ) :
    ∃ θ₀ ∈ Set.Icc (-Real.pi) Real.pi,
      IsMaxOn (fun θ ↦ ‖stencilSymbol w θ‖) (Set.Icc (-Real.pi) Real.pi) θ₀ ∧
        ‖stencilSymbol w θ₀‖ = maxWaveSpeed w := by
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn nonempty_Icc_neg_pi_pi
    (continuous_stencilSymbol w).norm.continuousOn
  refine ⟨θ₀, hθ₀, hmax, le_antisymm (norm_stencilSymbol_le_maxWaveSpeed_of_mem_Icc w hθ₀) ?_⟩
  rw [maxWaveSpeed_def]
  exact csSup_le (nonempty_Icc_neg_pi_pi.image _) fun _ ⟨θ, hθ, hy⟩ ↦ hy ▸ hmax hθ

/-- Triangle-inequality bound `maxWaveSpeed w ≤ ∑ k, |w k|`. -/
theorem maxWaveSpeed_le_sum_abs {R : ℕ} (w : StencilIdx R → ℝ) :
    maxWaveSpeed w ≤ ∑ k : StencilIdx R, |w k| := by
  obtain ⟨θ₀, -, -, hval⟩ := exists_isMaxOn_norm_stencilSymbol w
  rw [← hval, stencilSymbol_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (k.1 : ℂ) * (θ₀ : ℂ))‖ = 1 := by
    have harg : Complex.I * (k.1 : ℂ) * (θ₀ : ℂ) = (((k.1 : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]

/-- Fourier symbol of the second-order centered-difference stencil `centeredDiffStencil dx`:
`stencilSymbol (centeredDiffStencil dx) θ = \mathrm{i} (\sin \theta / \Delta x)`. -/
theorem stencilSymbol_centeredDiffStencil (dx θ : ℝ) :
    stencilSymbol (centeredDiffStencil dx) θ = Complex.I * ((Real.sin θ / dx : ℝ) : ℂ) := by
  rw [stencilSymbol_skew_eq_two_I_mul_sum_sin (isSkewStencil_centeredDiffStencil dx) θ,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.zero_add, Nat.cast_one, one_mul, centeredDiffStencil_apply,
    coe_stencilOfNat, Int.cast_one]
  by_cases hdx : dx = 0
  · simp [hdx]
  · have hdxℂ : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
    push_cast; field_simp [hdxℂ]

/-- Exact maximal wave speed of `centeredDiffStencil dx`: `maxWaveSpeed (centeredDiffStencil dx) =
|dx|⁻¹`, recovering `c_{\max} = (\Delta x)^{-1}`. -/
theorem maxWaveSpeed_centeredDiffStencil (dx : ℝ) :
    maxWaveSpeed (centeredDiffStencil dx) = |dx|⁻¹ := by
  by_cases hdx : dx = 0
  · subst hdx
    have hzero : centeredDiffStencil 0 = 0 := by ext ℓ; simp
    rw [hzero, maxWaveSpeed_zero_stencil, abs_zero, inv_zero]
  · refine le_antisymm ?_ ?_
    · obtain ⟨θ₀, -, -, hval⟩ := exists_isMaxOn_norm_stencilSymbol (centeredDiffStencil dx)
      rw [← hval, stencilSymbol_centeredDiffStencil, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one θ₀) (abs_nonneg dx)
    · have hmem : Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hle := norm_stencilSymbol_le_maxWaveSpeed_of_mem_Icc (centeredDiffStencil dx) hmem
      rwa [stencilSymbol_centeredDiffStencil, Real.sin_pi_div_two, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, one_div] at hle

end WaveSpeed

/-! ### Discrete Fourier Diagonalization of Periodic Convolution -/

section DFTDiagonalization

/-- Discrete wavenumber angle `\theta_m = 2 \pi m / N` associated with Fourier mode `m : ZMod N`.
-/
noncomputable def modeAngle (N : ℕ) (m : ZMod N) : ℝ :=
  2 * Real.pi * (m.val : ℝ) / (N : ℝ)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.modeAngle`. -/
theorem modeAngle_def (N : ℕ) :
    modeAngle N = fun m ↦ 2 * Real.pi * (m.val : ℝ) / (N : ℝ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.modeAngle`. -/
@[simp, grind =]
theorem modeAngle_apply (N : ℕ) (m : ZMod N) :
    modeAngle N m = 2 * Real.pi * (m.val : ℝ) / (N : ℝ) := by rfl

/-- The zeroth Fourier mode has angle `0`. -/
theorem modeAngle_zero (N : ℕ) : modeAngle N 0 = 0 := by
  simp [modeAngle_apply, ZMod.val_zero]

/-- Complex-valued periodic convolution operator `(convOpℂ w u)_i = ∑_{ℓ=-R}^R w_ℓ u_{i+ℓ}` as a
`ℂ`-linear endomorphism of `ZMod N → ℂ`. -/
def convOpℂ {N R : ℕ} (w : StencilIdx R → ℝ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun u i := ∑ ℓ : StencilIdx R, (w ℓ : ℂ) * u (i + stencilIdxToZMod N ℓ)
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Definitional characterization of `Papers.arxiv_2601_01902.convOpℂ`. -/
theorem convOpℂ_def {N R : ℕ} (w : StencilIdx R → ℝ) (u : ZMod N → ℂ) (i : ZMod N) :
    convOpℂ w u i = ∑ ℓ : StencilIdx R, (w ℓ : ℂ) * u (i + stencilIdxToZMod N ℓ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.convOpℂ`. -/
@[simp, grind =]
theorem convOpℂ_apply {N R : ℕ} (w : StencilIdx R → ℝ) (u : ZMod N → ℂ) (i : ZMod N) :
    convOpℂ w u i = ∑ ℓ : StencilIdx R, (w ℓ : ℂ) * u (i + stencilIdxToZMod N ℓ) := by rfl

/-- The complex convolution operator of the zero stencil is zero. -/
@[simp, grind =]
theorem convOpℂ_zero (N R : ℕ) : convOpℂ (N := N) (0 : StencilIdx R → ℝ) = 0 := by
  ext u i; simp

/-- Compatibility of `convOpℂ` with real-valued grid functions coerced to `ℂ`. -/
theorem convOpℂ_ofReal {N R : ℕ} (w : StencilIdx R → ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    convOpℂ w (fun j ↦ (u j : ℂ)) i = (convOp w u i : ℂ) := by
  simp [convOpℂ_apply, convOp_apply]

/-- Explicit complex `N × N` matrix representation of `convOpℂ w` on `ZMod N`. -/
def convMatrixℂ {N R : ℕ} (w : StencilIdx R → ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j ↦ ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then (w ℓ : ℂ) else 0

/-- Definitional characterization of `Papers.arxiv_2601_01902.convMatrixℂ`. -/
theorem convMatrixℂ_def {N R : ℕ} (w : StencilIdx R → ℝ) :
    convMatrixℂ (N := N) w = Matrix.of fun i j ↦
      ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then (w ℓ : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2601_01902.convMatrixℂ`. -/
@[simp, grind =]
theorem convMatrixℂ_apply {N R : ℕ} (w : StencilIdx R → ℝ) (i j : ZMod N) :
    convMatrixℂ w i j =
      ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then (w ℓ : ℂ) else 0 := by rfl

/-- `convMatrixℂ w` equals `convMatrix w` entrywise coerced from `ℝ` to `ℂ`. -/
theorem convMatrixℂ_eq_map_convMatrix {N R : ℕ} (w : StencilIdx R → ℝ) :
    convMatrixℂ (N := N) w = (convMatrix (N := N) w).map Complex.ofRealHom := by
  ext i j
  simp only [convMatrixℂ_apply, Matrix.map_apply, convMatrix_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp

/-- Matrix-vector action of `convMatrixℂ w` coincides with `convOpℂ w`. -/
@[simp, grind =]
theorem convMatrixℂ_mulVec {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ) (u : ZMod N → ℂ) :
    convMatrixℂ w *ᵥ u = convOpℂ w u := by
  ext i
  rw [Matrix.mulVec, dotProduct, convOpℂ_apply]
  simp_rw [convMatrixℂ_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsub (j : ZMod N) : (if stencilIdxToZMod N ℓ = j - i then (w ℓ : ℂ) else 0) * u j =
      if j = i + stencilIdxToZMod N ℓ then (w ℓ : ℂ) * u j else 0 := by
    have heq : (stencilIdxToZMod N ℓ = j - i) ↔ (j = i + stencilIdxToZMod N ℓ) :=
      ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦ by rw [h, add_sub_cancel_left]⟩
    simp only [heq]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_ite_eq']
  simp

/-- Skew-Hermitian property `(convMatrixℂ w)ᴴ = -convMatrixℂ w` for `IsSkewStencil w`. -/
theorem conjTranspose_convMatrixℂ_eq_neg_of_isSkewStencil {N R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) :
    (convMatrixℂ (N := N) w)ᴴ = -convMatrixℂ (N := N) w := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, convMatrixℂ_eq_map_convMatrix,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  have hent := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℝ ↦ M i j)
    (transpose_convMatrix_eq_neg_of_isSkewStencil (N := N) hw)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hent
  exact_mod_cast hent

private lemma stdAddChar_stencilIdx_mul_eq_exp_modeAngle {N R : ℕ} [NeZero N]
    (ℓ : StencilIdx R) (m : ZMod N) :
    ZMod.stdAddChar (stencilIdxToZMod N ℓ * m) =
      Complex.exp (Complex.I * (ℓ.1 : ℂ) * (modeAngle N m : ℂ)) := by
  have hm : m = (((m.val : ℕ) : ℤ) : ZMod N) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hprod : stencilIdxToZMod N ℓ * m = ((ℓ.1 * (m.val : ℤ) : ℤ) : ZMod N) := by
    conv_lhs => rw [stencilIdxToZMod_apply, hm, ← Int.cast_mul]
  rw [hprod, ZMod.stdAddChar_coe]
  congr 1
  simp only [modeAngle_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast]
  ring

/-- Exact DFT diagonalization of periodic convolution: for every `[NeZero N]`, stencil `w`, grid
function `u : ZMod N → ℂ`, and Fourier mode `m : ZMod N`,
`ZMod.dft (convOpℂ w u) m = stencilSymbol w (modeAngle N m) * ZMod.dft u m`. -/
theorem dft_convOpℂ_eq_stencilSymbol_mul {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ)
    (u : ZMod N → ℂ) (m : ZMod N) :
    ZMod.dft (convOpℂ w u) m = stencilSymbol w (modeAngle N m) * ZMod.dft u m := by
  have hconv : convOpℂ w u =
      ∑ ℓ : StencilIdx R, (w ℓ : ℂ) • ZMod.cyclicTranslate (-stencilIdxToZMod N ℓ) u := by
    ext i
    simp only [convOpℂ_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ZMod.cyclicTranslate_apply, sub_neg_eq_add]
  rw [hconv, map_sum, Finset.sum_apply, stencilSymbol_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft_cyclicTranslate, smul_eq_mul,
    neg_mul, neg_neg, stdAddChar_stencilIdx_mul_eq_exp_modeAngle]
  ring

/-- Exact unitary-DFT diagonalization of `convOpℂ w` on `EuclideanSpace ℂ (ZMod N)`. -/
theorem unitaryDFT_convOpℂ_eq_stencilSymbol_mul {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ)
    (u : EuclideanSpace ℂ (ZMod N)) (m : ZMod N) :
    ZMod.unitaryDFT N (WithLp.toLp 2 (convOpℂ w (WithLp.ofLp u))) m =
      stencilSymbol w (modeAngle N m) * ZMod.unitaryDFT N u m := by
  rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, dft_convOpℂ_eq_stencilSymbol_mul,
    ZMod.unitaryDFT_apply]
  ring

end DFTDiagonalization

/-! ### Maxwell Block Matrices and 2×2 Modal Fourier Blocks -/

section MaxwellBlocks

/-- Semi-discrete Maxwell block matrix `\begin{bmatrix} 0 & D \\ D & 0 \end{bmatrix}`
representing `\partial_t H = D E`, `\partial_t E = D H` (`\eqref{eq:semidiscrete}`) on
the stacked state `Sum.elim H E : ZMod N ⊕ ZMod N → ℝ`. -/
def maxwellBlockMatrix {N : ℕ} (D : Matrix (ZMod N) (ZMod N) ℝ) :
    Matrix (ZMod N ⊕ ZMod N) (ZMod N ⊕ ZMod N) ℝ :=
  Matrix.fromBlocks 0 D D 0

/-- Definitional characterization of `Papers.arxiv_2601_01902.maxwellBlockMatrix`. -/
theorem maxwellBlockMatrix_def {N : ℕ} (D : Matrix (ZMod N) (ZMod N) ℝ) :
    maxwellBlockMatrix D = Matrix.fromBlocks 0 D D 0 := by rfl

/-- Action of `maxwellBlockMatrix D` on a stacked electromagnetic state `Sum.elim H E`. -/
@[simp, grind =]
theorem maxwellBlockMatrix_mulVec_elim {N : ℕ} [NeZero N] (D : Matrix (ZMod N) (ZMod N) ℝ)
    (H E : ZMod N → ℝ) :
    maxwellBlockMatrix D *ᵥ Sum.elim H E = Sum.elim (D *ᵥ E) (D *ᵥ H) := by
  rw [maxwellBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp

/-- Skew-symmetry of `maxwellBlockMatrix D`: if `Dᵀ = -D`, then
`(maxwellBlockMatrix D)ᵀ = -maxwellBlockMatrix D`. -/
theorem transpose_maxwellBlockMatrix_eq_neg {N : ℕ} {D : Matrix (ZMod N) (ZMod N) ℝ}
    (hD : Dᵀ = -D) :
    (maxwellBlockMatrix D)ᵀ = -maxwellBlockMatrix D := by
  rw [maxwellBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hD,
    Matrix.fromBlocks_neg, neg_zero]

/-- Modal $2 \times 2$ Fourier block `\begin{bmatrix} 0 & \mu \\ \mu & 0 \end{bmatrix}` of the
semi-discrete Maxwell operator `maxwellBlockMatrix` at Fourier symbol `\mu`. -/
def maxwellFourierBlock (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, μ], ![μ, 0]]

/-- Definitional characterization of `Papers.arxiv_2601_01902.maxwellFourierBlock`. -/
theorem maxwellFourierBlock_def (μ : ℂ) :
    maxwellFourierBlock μ = Matrix.of ![![0, μ], ![μ, 0]] := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2601_01902.maxwellFourierBlock`. -/
@[simp, grind =]
theorem maxwellFourierBlock_apply (μ : ℂ) (i j : Fin 2) :
    maxwellFourierBlock μ i j = ![![0, μ], ![μ, 0]] i j := by rfl

private lemma conj_eq_neg_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    starRingEnd ℂ z = -z := by
  apply Complex.ext <;> simp [hz]

/-- Skew-Hermitian property `(maxwellFourierBlock μ)ᴴ = -maxwellFourierBlock μ` whenever
`μ.re = 0`. -/
theorem isSkewHermitian_maxwellFourierBlock {μ : ℂ} (hμ : μ.re = 0) :
    (maxwellFourierBlock μ)ᴴ = -maxwellFourierBlock μ := by
  have hconj : star μ = -μ := conj_eq_neg_of_re_eq_zero hμ
  ext i j; fin_cases i <;> fin_cases j <;> simp [maxwellFourierBlock_apply, hconj]

/-- Symmetric mode `![1, 1]` is an eigenvector of `maxwellFourierBlock μ` with eigenvalue `μ`. -/
theorem maxwellFourierBlock_eigen_pos (μ : ℂ) :
    maxwellFourierBlock μ *ᵥ ![1, 1] = μ • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, maxwellFourierBlock_apply]

/-- Antisymmetric mode `![1, -1]` is an eigenvector of `maxwellFourierBlock μ` with eigenvalue
`-μ`. -/
theorem maxwellFourierBlock_eigen_neg (μ : ℂ) :
    maxwellFourierBlock μ *ᵥ ![1, -1] = (-μ) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, maxwellFourierBlock_apply]

/-- Characteristic determinant `det (lam • 1 - maxwellFourierBlock μ) = lam ^ 2 - μ ^ 2`. -/
theorem det_sub_maxwellFourierBlock (lam μ : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - maxwellFourierBlock μ).det = lam ^ 2 - μ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ite_true,
    smul_eq_mul, mul_one, maxwellFourierBlock_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero,
    zero_sub]
  ring

/-- When `μ.re = 0`, the eigenvalues `{μ, -μ}` of `maxwellFourierBlock μ` coincide with the purely
imaginary pair `{\mathrm{i} ‖μ‖, -\mathrm{i} ‖μ‖}` (`\lambda(\theta) = \pm \mathrm{i}
|\mu(\theta)|`), with explicit nonzero eigenvectors in `Fin 2 → ℂ`. -/
theorem maxwellFourierBlock_eigen_imag {μ : ℂ} (hμ : μ.re = 0) :
    ({μ, -μ} : Set ℂ) = {Complex.I * (‖μ‖ : ℂ), -(Complex.I * (‖μ‖ : ℂ))} ∧
      ∃ v₁ v₂ : Fin 2 → ℂ,
        v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
          maxwellFourierBlock μ *ᵥ v₁ = (Complex.I * (‖μ‖ : ℂ)) • v₁ ∧
          maxwellFourierBlock μ *ᵥ v₂ = (-(Complex.I * (‖μ‖ : ℂ))) • v₂ := by
  let y : ℝ := μ.im
  have hμim : μ = Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [hμ, y]
  have hnorm : ‖μ‖ = |y| := by
    rw [hμim, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hv11 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hv1m : (![1, -1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  rcases le_total 0 y with hnonneg | hnonpos
  · have heq : μ = Complex.I * (‖μ‖ : ℂ) := by rw [hnorm, abs_of_nonneg hnonneg, ← hμim]
    exact ⟨by conv_lhs => rw [heq], ![1, 1], ![1, -1], hv11, hv1m,
      (maxwellFourierBlock_eigen_pos μ).trans (by rw [← heq]),
      (maxwellFourierBlock_eigen_neg μ).trans (by rw [← heq])⟩
  · have heq : μ = -(Complex.I * (‖μ‖ : ℂ)) := by
      rw [hnorm, abs_of_nonpos hnonpos, Complex.ofReal_neg, mul_neg, ← hμim, neg_neg]
    have hm : -μ = Complex.I * (‖μ‖ : ℂ) := by conv_lhs => rw [heq]; rw [neg_neg]
    refine ⟨?_, ![1, -1], ![1, 1], hv1m, hv11,
      (maxwellFourierBlock_eigen_neg μ).trans (by rw [← hm]),
      (maxwellFourierBlock_eigen_pos μ).trans (by rw [← heq])⟩
    conv_lhs => rw [heq, neg_neg]
    exact Set.pair_comm _ _

end MaxwellBlocks

end Papers.arxiv_2601_01902
