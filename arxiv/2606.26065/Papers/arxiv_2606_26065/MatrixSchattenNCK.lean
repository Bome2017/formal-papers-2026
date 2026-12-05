module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Papers.arxiv_2606_26065.WickDecoupling

import PaperLib.Analysis.GammaRadonifying.RealKhintchine
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real Gaussian Noncommutative Khintchine and Matrix Block Schatten Identities

Formalizes the real-Gaussian matrix noncommutative Khintchine (NCK) inequality and block matrix
Schatten-norm identities used as the matrix engine for the finite-rank four-flattening bound in
`arXiv:2606.26065` ("Localized Centered Second-Chaos Operators"):

1. Complexification of product real Gaussians (`γ[ι] × γ[ι]`) to the standard complex Gaussian on
   `EuclideanSpace ℝ (ι × Fin 2)` and the real-Gaussian vector Schatten NCK upper bound (`r ≥ 2`)
   via Jensen's inequality on the imaginary block.
2. Invariance of real matrix Schatten norms under complex embedding `A ↦ A.map Complex.ofReal`,
   off-diagonal and diagonal block padding identities, and the identities
   `‖Mᴴ * M‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2` and `‖M * Mᴴ‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2`.
3. The real-Gaussian matrix NCK inequality `rpow_integral_realMatrixGauss_sum_le` bounding
   `(∫ ‖∑ i, g_i A_i‖_{𝔖_r}^r dγ)^{1/r}` by
   `√2 √(⌊r/2⌋ + 1) (‖∑ i, A_iᴴ A_i‖_{𝔖_{r/2}}^{1/2} + ‖∑ i, A_i A_iᴴ‖_{𝔖_{r/2}}^{1/2})`.

## Main declarations

* `Papers.arxiv_2606_26065.schattenNorm_half_conjTranspose_mul_self`:
  `‖Mᴴ * M‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2` for `2 ≤ r` and real matrices `M`.
* `Papers.arxiv_2606_26065.schattenNorm_half_mul_conjTranspose_self`:
  `‖M * Mᴴ‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2` for `2 ≤ r` and real matrices `M`.
* `Papers.arxiv_2606_26065.rpow_integral_realMatrixGauss_sum_le`:
  real-Gaussian matrix noncommutative Khintchine upper bound for `2 ≤ r`.

## Source correspondence

Supports the proof of Theorem `\label{thm:four-abstract}` (`\eqref{eq:abstract-bound}`) in
Section 2.1 of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_26065

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

private lemma hasLaw_complexify_stdGaussian (ι : Type*) [Fintype ι] :
    HasLaw (fun p : (ι → ℝ) × (ι → ℝ) ↦
        WithLp.toLp 2 (fun q : ι × Fin 2 ↦ if q.2 = 0 then p.1 q.1 else p.2 q.1))
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) (γ[ι].prod γ[ι]) := by
  classical
  let Ψ : (ι → ℝ) × (ι → ℝ) → EuclideanSpace ℝ (ι × Fin 2) := fun p ↦
    WithLp.toLp 2 (fun q : ι × Fin 2 ↦ if q.2 = 0 then p.1 q.1 else p.2 q.1)
  have hΨ_meas : Measurable Ψ :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q ↦ by
      by_cases hq : q.2 = 0
      · simp only [hq, ↓reduceIte]; exact (measurable_pi_apply q.1).comp measurable_fst
      · simp only [hq, ↓reduceIte]; exact (measurable_pi_apply q.1).comp measurable_snd)
  refine ⟨hΨ_meas.aemeasurable, ?_⟩
  rw [← Measure.map_id (μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2)))]
  refine map_eq_of_linear_gaussianReal hΨ_meas measurable_id fun L ↦ ?_
  let a : ι → ℝ := fun i ↦ L (EuclideanSpace.single (i, 0) 1)
  let b : ι → ℝ := fun i ↦ L (EuclideanSpace.single (i, 1) 1)
  have hL_eval (w : EuclideanSpace ℝ (ι × Fin 2)) :
      L w = ∑ i : ι, a i * w (i, 0) + ∑ i : ι, b i * w (i, 1) := by
    have hdecomp : w = ∑ q : ι × Fin 2, w q • EuclideanSpace.single q 1 := by
      ext q; rw [WithLp.ofLp_sum]; simp [Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; simp [a, b, map_smul, smul_eq_mul, mul_comm]
  have hemp := (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : ι ⊕ ι ↦ (gaussianReal 0 1 : Measure ℝ))).symm
  let ab : EuclideanSpace ℝ (ι × Fin 2) :=
    WithLp.toLp 2 (fun q : ι × Fin 2 ↦ if q.2 = 0 then a q.1 else b q.1)
  have hL_std : stdGaussianLinearObservable (EuclideanSpace ℝ (ι × Fin 2)) ab = ⇑L := by
    ext w
    rw [stdGaussianLinearObservable_apply, PiLp.inner_apply, Fintype.sum_prod_type, hL_eval w,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; simp [ab, mul_comm]
  have hnorm_std : ‖ab‖₊ ^ 2 = ∑ k : ι ⊕ ι, ‖Sum.elim a b k‖₊ ^ 2 := by
    apply NNReal.coe_injective; push_cast
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; simp [ab, Real.norm_eq_abs, sq_abs]
  refine ⟨∑ k : ι ⊕ ι, ‖Sum.elim a b k‖₊ ^ 2, ?_, ?_⟩
  · refine ((hasLaw_linear_pi_gaussianReal (Sum.elim a b)).fun_comp hemp.hasLaw).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [hL_eval, Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi]
  · have hstd := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ (ι × Fin 2))).hasLaw ab
    rwa [hL_std, hnorm_std] at hstd

private lemma rpow_integral_realGauss_sum_le {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {r : ℝ} (hr : 2 ≤ r) (x : ι → TauCeti.SchattenEnd ℂ V r (by linarith)) :
    let hr1 : 1 ≤ r := by linarith
    (∫ g : ι → ℝ, ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r ∂γ[ι]) ^ (1 / r) ≤
      √2 * √((Nat.floor (r / 2) : ℝ) + 1) *
        max ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
              (TauCeti.colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
            ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
              (TauCeti.rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal := by
  classical
  intro hr1
  have hr_pos : 0 < r := by linarith
  have hr_ge_one : 1 ≤ r := by linarith
  let μ_c := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let Ψ : (ι → ℝ) × (ι → ℝ) → EuclideanSpace ℝ (ι × Fin 2) := fun p ↦
    WithLp.toLp 2 (fun q : ι × Fin 2 ↦ if q.2 = 0 then p.1 q.1 else p.2 q.1)
  have hΨ_law := hasLaw_complexify_stdGaussian ι
  let F : (ι → ℝ) → (ι → ℝ) → TauCeti.SchattenEnd ℂ V r hr1 := fun g g' ↦
    ∑ i : ι, (((g i : ℂ) + Complex.I * (g' i : ℂ)) / √2) • x i
  have hΨ_circ (g g' : ι → ℝ) : (∑ i : ι, TauCeti.circGauss (Ψ (g, g')) i • x i) = F g g' :=
    Finset.sum_congr rfl fun i _ ↦ by simp [TauCeti.circGauss_def, Ψ]
  have hcirc_memLp : MemLp (fun w : EuclideanSpace ℝ (ι × Fin 2) ↦
      ∑ i : ι, TauCeti.circGauss w i • x i) (ENNReal.ofReal r) μ_c :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (x i)).comp_memLp'
        (TauCeti.memLp_circGauss i (ENNReal.ofReal r) ENNReal.ofReal_ne_top)
  have hcirc_int : Integrable (fun w : EuclideanSpace ℝ (ι × Fin 2) ↦
      ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r) μ_c := by
    simpa [ENNReal.toReal_ofReal hr_pos.le] using
      hcirc_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
  have hF_int_prod : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ ‖F p.1 p.2‖ ^ r)
      (γ[ι].prod γ[ι]) := by
    have hcomp : (fun p : (ι → ℝ) × (ι → ℝ) ↦ ‖F p.1 p.2‖ ^ r) =
        (fun w : EuclideanSpace ℝ (ι × Fin 2) ↦
          ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r) ∘ Ψ := by
      ext ⟨g, g'⟩; simp [hΨ_circ]
    rw [hcomp]
    have h1 := hcirc_int
    dsimp only [μ_c] at h1
    rw [← hΨ_law.map_eq] at h1
    exact h1.comp_aemeasurable hΨ_law.aemeasurable
  have hgi_mem (i : ι) : MemLp (fun g : ι → ℝ ↦ g i) (ENNReal.ofReal r) γ[ι] :=
    ((isIsonormalProcess_pi_gaussianReal ι).memLp (EuclideanSpace.single i 1)
      ENNReal.ofReal_ne_top).ae_eq (Filter.Eventually.of_forall fun g ↦ by simp)
  have hgi_int (i : ι) : Integrable (fun g : ι → ℝ ↦ g i) γ[ι] :=
    ((isIsonormalProcess_pi_gaussianReal ι).integrable (EuclideanSpace.single i 1)).congr
      (Filter.Eventually.of_forall fun g ↦ by simp)
  let L_im (i : ι) : ℝ →L[ℝ] TauCeti.SchattenEnd ℂ V r hr1 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((Complex.I / √2) : ℂ) • x i)
  have hterm_eq (g : ι → ℝ) (i : ι) :
      (fun g' : ι → ℝ ↦ (((g i : ℂ) + Complex.I * (g' i : ℂ)) / √2) • x i) =
        fun g' ↦ (((g i : ℂ) / √2) • x i) + L_im i (g' i) := by
    ext g'
    simp only [L_im, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [← Complex.coe_smul (g' i), smul_smul, ← add_smul]
    congr 2; rw [add_div, mul_div_assoc', mul_comm (g' i : ℂ)]
  have hslice_term_int (g : ι → ℝ) (i : ι) :
      Integrable (fun g' : ι → ℝ ↦ (((g i : ℂ) + Complex.I * (g' i : ℂ)) / √2) • x i) γ[ι] := by
    rw [hterm_eq g i]; exact (integrable_const _).add ((L_im i).integrable_comp (hgi_int i))
  have hslice_eval (g : ι → ℝ) :
      (∫ g' : ι → ℝ, F g g' ∂γ[ι]) = ∑ i : ι, (((g i : ℂ) / √2) • x i) := by
    dsimp only [F]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hslice_term_int g i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm_eq g i, integral_add (integrable_const _) ((L_im i).integrable_comp (hgi_int i)),
      integral_const, probReal_univ, one_smul, (L_im i).integral_comp_comm (hgi_int i)]
    have hzero : (∫ g' : ι → ℝ, g' i ∂γ[ι]) = 0 := by
      simpa using
        (isIsonormalProcess_pi_gaussianReal ι).integral_eq_zero (EuclideanSpace.single i 1)
    rw [hzero, map_zero, add_zero]
  have hslice_memLp (g : ι → ℝ) : MemLp (fun g' : ι → ℝ ↦ F g g') (ENNReal.ofReal r) γ[ι] :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      rw [hterm_eq g i]; exact (memLp_const _).add ((L_im i).comp_memLp' (hgi_mem i))
  have hslice_int_rpow (g : ι → ℝ) : Integrable (fun g' : ι → ℝ ↦ ‖F g g'‖ ^ r) γ[ι] := by
    simpa [ENNReal.toReal_ofReal hr_pos.le] using
      (hslice_memLp g).integrable_norm_rpow (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
  have hpointwise (g : ι → ℝ) :
      ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r ≤ (√2) ^ r * ∫ g' : ι → ℝ, ‖F g g'‖ ^ r ∂γ[ι] := by
    have hscale : (∑ i : ι, (g i : ℂ) • x i) =
        (√2 : ℂ) • ∑ i : ι, (((g i : ℂ) / √2) • x i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (by norm_num)))]
    have hnorm_half : ‖∑ i : ι, (((g i : ℂ) / √2) • x i)‖ ≤ ∫ g' : ι → ℝ, ‖F g g'‖ ∂γ[ι] := by
      rw [← hslice_eval g]; exact norm_integral_le_integral_norm _
    have hjensen : (∫ g' : ι → ℝ, ‖F g g'‖ ∂γ[ι]) ^ r ≤ ∫ g' : ι → ℝ, ‖F g g'‖ ^ r ∂γ[ι] :=
      (convexOn_rpow hr_ge_one).map_integral_le
        (Real.continuous_rpow_const hr_pos.le).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_finsetSum Finset.univ fun i _ ↦ hslice_term_int g i).norm
        (hslice_int_rpow g)
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    gcongr
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_half hr_pos.le).trans hjensen
  have hreal_mem : MemLp (fun g : ι → ℝ ↦ ∑ i : ι, (g i : ℂ) • x i) (ENNReal.ofReal r) γ[ι] :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      let L_i : ℝ →L[ℝ] TauCeti.SchattenEnd ℂ V r hr1 :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (x i)
      have heq : (fun g : ι → ℝ ↦ (g i : ℂ) • x i) = L_i ∘ fun g ↦ g i := by ext g; simp [L_i]
      rw [heq]; exact L_i.comp_memLp' (hgi_mem i)
  have hreal_int : Integrable (fun g : ι → ℝ ↦ ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r) γ[ι] := by
    simpa [ENNReal.toReal_ofReal hr_pos.le] using
      hreal_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
  have hint_bound :
      (∫ g : ι → ℝ, ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r ∂γ[ι]) ≤
        (√2) ^ r * ∫ w, ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r ∂μ_c := by
    calc (∫ g : ι → ℝ, ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r ∂γ[ι])
        ≤ ∫ g : ι → ℝ, (√2) ^ r * ∫ g' : ι → ℝ, ‖F g g'‖ ^ r ∂γ[ι] ∂γ[ι] :=
          integral_mono hreal_int (hF_int_prod.integral_prod_left.const_mul _) hpointwise
      _ = (√2) ^ r * ∫ p : (ι → ℝ) × (ι → ℝ), ‖F p.1 p.2‖ ^ r ∂(γ[ι].prod γ[ι]) := by
          rw [integral_const_mul, ← MeasureTheory.integral_prod _ hF_int_prod]
      _ = (√2) ^ r * ∫ w, ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r ∂μ_c := by
          congr 1
          have hcomp : (fun p : (ι → ℝ) × (ι → ℝ) ↦ ‖F p.1 p.2‖ ^ r) =
              (fun w : EuclideanSpace ℝ (ι × Fin 2) ↦
                ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r) ∘ Ψ := by
            ext ⟨g, g'⟩; simp [hΨ_circ]
          rw [hcomp, ← hΨ_law.integral_comp (f := fun w : EuclideanSpace ℝ (ι × Fin 2) ↦
            ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r) hcirc_int.aestronglyMeasurable]
  calc (∫ g : ι → ℝ, ‖∑ i : ι, (g i : ℂ) • x i‖ ^ r ∂γ[ι]) ^ (1 / r)
      ≤ ((√2) ^ r * ∫ w, ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r ∂μ_c) ^ (1 / r) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
          hint_bound (one_div_pos.2 hr_pos).le
    _ = √2 * (∫ w, ‖∑ i : ι, TauCeti.circGauss w i • x i‖ ^ r ∂μ_c) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) r)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r),
          ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    _ ≤ √2 * (√((Nat.floor (r / 2) : ℝ) + 1) *
          max ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
                (TauCeti.colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
              ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
                (TauCeti.rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal) := by
        gcongr
        exact TauCeti.nck_ge_two_rpow_upper hr x
    _ = _ := by ring

private lemma matrix_schattenNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (r : ℝ) (A : Matrix m n ℝ) :
    Matrix.schattenNorm r (A.map Complex.ofReal) = Matrix.schattenNorm r A := by
  classical
  open scoped Matrix in
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.schattenNorm_def]
  have : Nonempty (Fin (Fintype.card n)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  simp only [Matrix.schattenNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  let P : Matrix n n ℝ := Aᴴ * A
  have hP : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let bC_vec : Fin (Fintype.card n) → EuclideanSpace ℂ n := fun i ↦
    WithLp.toLp 2 (fun j ↦ (b i j : ℂ))
  have hbC_ortho : Orthonormal ℂ bC_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : @inner ℝ _ _ (b i) (b j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    have hinner : @inner ℂ _ _ (bC_vec i) (bC_vec j) = (@inner ℝ _ _ (b i) (b j) : ℂ) := by
      simp [bC_vec, PiLp.inner_apply, mul_comm]
    rw [hinner, hij]; split_ifs <;> simp
  let bC_basis := basisOfOrthonormalOfCardEqFinrank hbC_ortho (by simp)
  let bC : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
    bC_basis.toOrthonormalBasis (by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact hbC_ortho)
  have hbC_apply (i : Fin (Fintype.card n)) : bC i = bC_vec i := by
    simp [bC, bC_basis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hanti : Antitone fun i : Fin (Fintype.card n) ↦ hP.isHermitian.eigenvalues₀ i :=
    hP.isHermitian.eigenvalues₀_antitone
  have hb_eig (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b i) =
        hP.isHermitian.eigenvalues₀ i • b i := by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hmul : Aᴴ.toEuclideanLin (A.toEuclideanLin (b i)) = (Aᴴ * A).toEuclideanLin (b i) := by
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hmul]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hbC_eig (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint (A.map Complex.ofReal).toEuclideanLin ∘ₗ
        (A.map Complex.ofReal).toEuclideanLin) (bC i) =
        (hP.isHermitian.eigenvalues₀ i : ℂ) • bC i := by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hmul : (A.map Complex.ofReal)ᴴ.toEuclideanLin
        ((A.map Complex.ofReal).toEuclideanLin (bC i)) =
        ((Aᴴ * A).map Complex.ofReal).toEuclideanLin (bC i) := by
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul, star_trivial]
      rw [Finset.sum_comm]
    rw [hmul]
    ext j
    have hrow : ∑ x, ((Aᴴ * A) j x : ℂ) * ((b i).ofLp x : ℂ) =
        (hT.eigenvalues finrank_euclideanSpace i : ℂ) * ((b i).ofLp j : ℂ) := by
      exact_mod_cast congr_arg (fun z : EuclideanSpace ℝ n ↦ z j)
        (hT.apply_eigenvectorBasis finrank_euclideanSpace i)
    simpa [hbC_apply, bC_vec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.IsHermitian.eigenvalues₀] using hrow
  have hsq1 :=
    A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb_eig k
  have hsq2 :=
    (A.map Complex.ofReal).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      bC hanti hbC_eig k
  exact (sq_eq_sq₀ ((A.map Complex.ofReal).toEuclideanLin.singularValues_nonneg _)
    (A.toEuclideanLin.singularValues_nonneg _)).mp (hsq2.trans hsq1.symm)

private def padMat {p q : Type*} (A : Matrix p q ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ :=
  Matrix.fromBlocks 0 A 0 0

private def sumInlCLM (p q : Type*) [Fintype p] [Fintype q] :
    EuclideanSpace ℂ p →L[ℂ] EuclideanSpace ℂ (p ⊕ q) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim x 0)
      map_add' := fun x y ↦ by ext i; cases i <;> simp
      map_smul' := fun c x ↦ by ext i; cases i <;> simp }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [EuclideanSpace.norm_sq_eq]

private def sumInrCLM (p q : Type*) [Fintype p] [Fintype q] :
    EuclideanSpace ℂ q →L[ℂ] EuclideanSpace ℂ (p ⊕ q) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (Sum.elim 0 y)
      map_add' := fun x y ↦ by ext i; cases i <;> simp
      map_smul' := fun c x ↦ by ext i; cases i <;> simp }
    1 fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [EuclideanSpace.norm_sq_eq]

private lemma norm_sumInlCLM_le (p q : Type*) [Fintype p] [Fintype q] : ‖sumInlCLM p q‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_sumInrCLM_le (p q : Type*) [Fintype p] [Fintype q] : ‖sumInrCLM p q‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma adjoint_sumInlCLM_apply {p q : Type*} [Fintype p] [Fintype q]
    (z : EuclideanSpace ℂ (p ⊕ q)) (i : p) :
    (ContinuousLinearMap.adjoint (sumInlCLM p q) z) i = z (Sum.inl i) := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (sumInlCLM p q)
    (EuclideanSpace.single i 1) z
  simpa [sumInlCLM, EuclideanSpace.inner_single_left, PiLp.inner_apply,
    Fintype.sum_sum_type] using h

private lemma adjoint_sumInrCLM_apply {p q : Type*} [Fintype p] [Fintype q]
    (z : EuclideanSpace ℂ (p ⊕ q)) (j : q) :
    (ContinuousLinearMap.adjoint (sumInrCLM p q) z) j = z (Sum.inr j) := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (sumInrCLM p q)
    (EuclideanSpace.single j 1) z
  simpa [sumInrCLM, EuclideanSpace.inner_single_left, PiLp.inner_apply,
    Fintype.sum_sum_type] using h

private lemma adjoint_toContinuousLinearMap_matrix {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (M : Matrix p q ℂ) :
    ContinuousLinearMap.adjoint M.toEuclideanLin.toContinuousLinearMap =
      (Matrix.conjTranspose M).toEuclideanLin.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_right, LinearMap.coe_toContinuousLinearMap',
    ← LinearMap.adjoint_inner_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma comp_toEuclideanLin_matrix {p q s : Type*} [Fintype q] [Fintype s]
    [DecidableEq q] [DecidableEq s] (A : Matrix p q ℂ) (B : Matrix q s ℂ) :
    A.toEuclideanLin.comp B.toEuclideanLin = (A * B).toEuclideanLin := by
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

section BlockSchatten
universe u

private lemma matrix_schattenNorm_sandwich {E F G H : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℝ} (hr1 : 1 ≤ r) (T : F →L[ℂ] G) (L : G →L[ℂ] H) (R : E →L[ℂ] F)
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge (L ∘L T ∘L R) ≤
      (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T := by
  have h1 := (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge_comp_left_le L (T ∘L R)
  have h2 := (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge_comp_right_le T R
  have hL' : ‖L‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast hL
  have hR' : ‖R‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast hR
  calc (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge (L ∘L T ∘L R)
      ≤ ‖L‖ₑ * ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T * ‖R‖ₑ) :=
        h1.trans (by gcongr)
    _ ≤ 1 * ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T * 1) := by gcongr
    _ = (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T := by simp

private lemma matrix_schattenNorm_eq_of_isometry {p q p' q' : Type u}
    [Fintype p] [Fintype q] [Fintype p'] [Fintype q']
    [DecidableEq q] [DecidableEq q']
    {r : ℝ} (hr1 : 1 ≤ r) (M : Matrix p' q' ℂ) (A : Matrix p q ℂ)
    (L : EuclideanSpace ℂ p →L[ℂ] EuclideanSpace ℂ p')
    (R : EuclideanSpace ℂ q →L[ℂ] EuclideanSpace ℂ q')
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (h1 : M.toEuclideanLin.toContinuousLinearMap =
      L ∘L A.toEuclideanLin.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint R)
    (h2 : A.toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.adjoint L ∘L M.toEuclideanLin.toContinuousLinearMap ∘L R) :
    Matrix.schattenNorm r M = Matrix.schattenNorm r A := by
  classical
  have hg1 := h1 ▸ matrix_schattenNorm_sandwich hr1 A.toEuclideanLin.toContinuousLinearMap
    L (ContinuousLinearMap.adjoint R) hL
    (by simpa [ContinuousLinearMap.adjoint.norm_map] using hR)
  have hg2 := h2 ▸ matrix_schattenNorm_sandwich hr1 M.toEuclideanLin.toContinuousLinearMap
    (ContinuousLinearMap.adjoint L) R
    (by simpa [ContinuousLinearMap.adjoint.norm_map] using hL) hR
  rw [TauCeti.schatten_gauge_toEuclideanLin, TauCeti.schatten_gauge_toEuclideanLin] at hg1 hg2
  exact (ENNReal.ofReal_eq_ofReal_iff (Matrix.schattenNorm_nonneg r _)
    (Matrix.schattenNorm_nonneg r _)).mp (le_antisymm hg1 hg2)

private lemma matrix_schattenNorm_fromBlocks_offDiag {p q : Type u} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {r : ℝ} (hr1 : 1 ≤ r) (A : Matrix p q ℂ) :
    Matrix.schattenNorm r (padMat A) = Matrix.schattenNorm r A := by
  refine matrix_schattenNorm_eq_of_isometry hr1 (padMat A) A (sumInlCLM p q) (sumInrCLM p q)
    (norm_sumInlCLM_le p q) (norm_sumInrCLM_le p q) ?_ ?_
  · ext z i
    simp only [ContinuousLinearMap.comp_apply]
    cases i with
    | inl i =>
      simp [padMat, sumInlCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjoint_sumInrCLM_apply]
    | inr j =>
      simp [padMat, sumInlCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · ext y i
    simp only [ContinuousLinearMap.comp_apply, adjoint_sumInlCLM_apply]
    simp [padMat, sumInrCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma matrix_schattenNorm_fromBlocks_botRight {p q : Type u} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {r : ℝ} (hr1 : 1 ≤ r) (B : Matrix q q ℂ) :
    Matrix.schattenNorm r (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B) =
      Matrix.schattenNorm r B := by
  refine matrix_schattenNorm_eq_of_isometry hr1 (Matrix.fromBlocks 0 0 0 B) B
    (sumInrCLM p q) (sumInrCLM p q) (norm_sumInrCLM_le p q) (norm_sumInrCLM_le p q) ?_ ?_
  · ext z i
    simp only [ContinuousLinearMap.comp_apply]
    cases i with
    | inl i =>
      simp [sumInrCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr j =>
      change (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B).toEuclideanLin.toContinuousLinearMap z
          (Sum.inr j) =
        (B.toEuclideanLin.toContinuousLinearMap
          (ContinuousLinearMap.adjoint (sumInrCLM p q) z)) j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, adjoint_sumInrCLM_apply]
  · ext y j
    simp only [ContinuousLinearMap.comp_apply, adjoint_sumInrCLM_apply]
    simp [sumInrCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma matrix_schattenNorm_fromBlocks_topLeft {p q : Type u} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {r : ℝ} (hr1 : 1 ≤ r) (C : Matrix p p ℂ) :
    Matrix.schattenNorm r (Matrix.fromBlocks C 0 0 (0 : Matrix q q ℂ)) =
      Matrix.schattenNorm r C := by
  refine matrix_schattenNorm_eq_of_isometry hr1 (Matrix.fromBlocks C 0 0 0) C
    (sumInlCLM p q) (sumInlCLM p q) (norm_sumInlCLM_le p q) (norm_sumInlCLM_le p q) ?_ ?_
  · ext z i
    simp only [ContinuousLinearMap.comp_apply]
    cases i with
    | inl i =>
      change (Matrix.fromBlocks C 0 0 (0 : Matrix q q ℂ)).toEuclideanLin.toContinuousLinearMap z
          (Sum.inl i) =
        (C.toEuclideanLin.toContinuousLinearMap
          (ContinuousLinearMap.adjoint (sumInlCLM p q) z)) i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, adjoint_sumInlCLM_apply]
    | inr j =>
      simp [sumInlCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · ext x i
    simp only [ContinuousLinearMap.comp_apply, adjoint_sumInlCLM_apply]
    simp [sumInlCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- For `2 ≤ r` and a real matrix `M`, `‖Mᴴ * M‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2`. -/
lemma schattenNorm_half_conjTranspose_mul_self {p q : Type u} [Fintype p] [Fintype q]
    [DecidableEq q] {r : ℝ} (hr : 2 ≤ r) (M : Matrix p q ℝ) :
    Matrix.schattenNorm (r / 2) (Matrix.conjTranspose M * M) = Matrix.schattenNorm r M ^ 2 := by
  classical
  open scoped Matrix in
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 1 ≤ r / 2 := by linarith
  have h2r : 2 * (r / 2) = r := by ring
  let MC : Matrix p q ℂ := M.map Complex.ofReal
  have hMC_prod : MCᴴ * MC = (Mᴴ * M).map Complex.ofReal := by
    ext j k; simp [MC, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ENNReal.ofReal (Matrix.schattenNorm (r / 2) (Mᴴ * M)) =
      ENNReal.ofReal (Matrix.schattenNorm r M ^ 2) := by
    calc ENNReal.ofReal (Matrix.schattenNorm (r / 2) (Mᴴ * M))
        = ENNReal.ofReal (Matrix.schattenNorm (r / 2) (MCᴴ * MC)) := by
          rw [hMC_prod, matrix_schattenNorm_map_ofReal]
      _ = (TauCeti.OperatorIdealFamily.schatten ℂ (r / 2) hr2).gauge
            (MCᴴ * MC).toEuclideanLin.toContinuousLinearMap :=
          (TauCeti.schatten_gauge_toEuclideanLin (r / 2) hr2 _).symm
      _ = (TauCeti.OperatorIdealFamily.schatten ℂ (r / 2) hr2).gauge
            ((ContinuousLinearMap.adjoint MC.toEuclideanLin.toContinuousLinearMap).comp
              MC.toEuclideanLin.toContinuousLinearMap) := by
          rw [adjoint_toContinuousLinearMap_matrix]
          change (TauCeti.OperatorIdealFamily.schatten ℂ (r / 2) hr2).gauge
            (LinearMap.toContinuousLinearMap (MCᴴ * MC).toEuclideanLin) =
            (TauCeti.OperatorIdealFamily.schatten ℂ (r / 2) hr2).gauge
              (LinearMap.toContinuousLinearMap (MCᴴ.toEuclideanLin.comp MC.toEuclideanLin))
          rw [comp_toEuclideanLin_matrix]
      _ = ((TauCeti.OperatorIdealFamily.schatten ℂ (2 * (r / 2)) (by linarith)).gauge
            MC.toEuclideanLin.toContinuousLinearMap) ^ 2 :=
          TauCeti.gauge_schatten_adjoint_comp_self (r / 2) hr2 _
      _ = ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
            MC.toEuclideanLin.toContinuousLinearMap) ^ 2 := by simp only [h2r]
      _ = ENNReal.ofReal (Matrix.schattenNorm r MC) ^ 2 := by
          rw [TauCeti.schatten_gauge_toEuclideanLin]
      _ = ENNReal.ofReal (Matrix.schattenNorm r M ^ 2) := by
          rw [matrix_schattenNorm_map_ofReal, ENNReal.ofReal_pow (Matrix.schattenNorm_nonneg r M) 2]
  exact (ENNReal.ofReal_eq_ofReal_iff (Matrix.schattenNorm_nonneg _ _) (sq_nonneg _)).mp h1

/-- For `2 ≤ r` and a real matrix `M`, `‖M * Mᴴ‖_{𝔖_{r/2}} = ‖M‖_{𝔖_r}^2`. -/
lemma schattenNorm_half_mul_conjTranspose_self {p q : Type u} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {r : ℝ} (hr : 2 ≤ r) (M : Matrix p q ℝ) :
    Matrix.schattenNorm (r / 2) (M * Matrix.conjTranspose M) = Matrix.schattenNorm r M ^ 2 := by
  open scoped Matrix in
  have hr_pos : 0 < r := by linarith
  have h := schattenNorm_half_conjTranspose_mul_self hr Mᴴ
  rwa [Matrix.conjTranspose_conjTranspose, Matrix.schattenNorm_conjTranspose hr_pos] at h

/-- **Real-Gaussian matrix noncommutative Khintchine upper bound** (`2 ≤ r`):
`(∫ ‖∑ i, g_i A_i‖_{𝔖_r}^r dγ)^{1/r} ≤
  √2 √(⌊r/2⌋ + 1) (‖∑ i, A_iᴴ A_i‖_{𝔖_{r/2}}^{1/2} + ‖∑ i, A_i A_iᴴ‖_{𝔖_{r/2}}^{1/2})`. -/
lemma rpow_integral_realMatrixGauss_sum_le {ι p q : Type u} [Fintype ι] [Fintype p]
    [Fintype q] [DecidableEq p] [DecidableEq q] {r : ℝ} (hr : 2 ≤ r)
    (A : ι → Matrix p q ℝ) :
    (∫ g : ι → ℝ, Matrix.schattenNorm r (∑ i : ι, g i • A i) ^ r ∂γ[ι]) ^ (1 / r) ≤
      √2 * √((Nat.floor (r / 2) : ℝ) + 1) *
        ((Matrix.schattenNorm (r / 2) (∑ i : ι, Matrix.conjTranspose (A i) * A i)) ^
            (1 / 2 : ℝ) +
          (Matrix.schattenNorm (r / 2) (∑ i : ι, A i * Matrix.conjTranspose (A i))) ^
            (1 / 2 : ℝ)) := by
  open scoped Matrix in
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 1 ≤ r / 2 := by linarith
  let x : ι → TauCeti.SchattenEnd ℂ (EuclideanSpace ℂ (p ⊕ q)) r hr1 := fun i ↦
    TauCeti.schattenSpaceOfMatrix r hr1 (padMat ((A i).map Complex.ofReal))
  have hx_sum (g : ι → ℝ) :
      ‖∑ i : ι, (g i : ℂ) • x i‖ = Matrix.schattenNorm r (∑ i : ι, g i • A i) := by
    have hmap : (∑ i : ι, (g i : ℂ) • x i) =
        TauCeti.schattenSpaceOfMatrix r hr1
          (padMat ((∑ i : ι, g i • A i).map Complex.ofReal)) := by
      simp only [x, ← map_smul, ← map_sum]
      congr 1; ext u v; cases u <;> cases v <;> simp [padMat, Matrix.sum_apply, Matrix.map_apply]
    rw [hmap, TauCeti.norm_schattenSpaceOfMatrix,
      matrix_schattenNorm_fromBlocks_offDiag hr1, matrix_schattenNorm_map_ofReal]
  have hgauge_rpow {m' n' : Type u} [Fintype m'] [Fintype n'] [DecidableEq n']
      (T : EuclideanSpace ℂ (p ⊕ q) →L[ℂ] EuclideanSpace ℂ (p ⊕ q)) (X : Matrix m' n' ℝ)
      (hsq : (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T ^ 2 =
        ENNReal.ofReal (Matrix.schattenNorm (r / 2) X)) :
      ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T).toReal =
        (Matrix.schattenNorm (r / 2) X) ^ (1 / 2 : ℝ) := by
    have hfin : (TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T ≠ ⊤ := by
      intro htop; rw [htop] at hsq; simp at hsq
    have hreal : ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge T).toReal ^ 2 =
        Matrix.schattenNorm (r / 2) X := by
      simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg _ _)] using
        congr_arg ENNReal.toReal hsq
    rw [← hreal, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
  have hcol :
      ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
        (TauCeti.colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal =
        (Matrix.schattenNorm (r / 2) (∑ i : ι, (A i)ᴴ * A i)) ^ (1 / 2 : ℝ) := by
    refine hgauge_rpow _ (∑ i : ι, (A i)ᴴ * A i) ?_
    have hsq := TauCeti.gauge_schatten_colSquare_sq hr (fun i ↦ (x i).toContinuousLinearMap)
    have hsum_op : (∑ i : ι, (ContinuousLinearMap.adjoint (x i).toContinuousLinearMap).comp
        (x i).toContinuousLinearMap) =
        (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0
          ((∑ i : ι, (A i)ᴴ * A i).map Complex.ofReal)).toEuclideanLin.toContinuousLinearMap := by
      have hterm (i : ι) :
          (ContinuousLinearMap.adjoint (x i).toContinuousLinearMap).comp
            (x i).toContinuousLinearMap =
            (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0
              (((A i)ᴴ * A i).map Complex.ofReal)).toEuclideanLin.toContinuousLinearMap := by
        dsimp only [x]
        rw [TauCeti.toContinuousLinearMap_schattenSpaceOfMatrix,
          adjoint_toContinuousLinearMap_matrix]
        change LinearMap.toContinuousLinearMap
          ((padMat ((A i).map Complex.ofReal))ᴴ.toEuclideanLin.comp
            (padMat ((A i).map Complex.ofReal)).toEuclideanLin) = _
        rw [comp_toEuclideanLin_matrix]
        congr 2
        simp only [padMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
        congr 2; ext j k; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [hterm]
      rw [← map_sum, ← map_sum]
      congr 2; ext a b; cases a <;> cases b <;> simp [Matrix.sum_apply, Matrix.map_apply]
    rwa [hsum_op, TauCeti.schatten_gauge_toEuclideanLin,
      matrix_schattenNorm_fromBlocks_botRight hr2, matrix_schattenNorm_map_ofReal] at hsq
  have hrow :
      ((TauCeti.OperatorIdealFamily.schatten ℂ r hr1).gauge
        (TauCeti.rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal =
        (Matrix.schattenNorm (r / 2) (∑ i : ι, A i * (A i)ᴴ)) ^ (1 / 2 : ℝ) := by
    refine hgauge_rpow _ (∑ i : ι, A i * (A i)ᴴ) ?_
    have hsq := TauCeti.gauge_schatten_rowSquare_sq hr (fun i ↦ (x i).toContinuousLinearMap)
    have hsum_op : (∑ i : ι, (x i).toContinuousLinearMap.comp
        (ContinuousLinearMap.adjoint (x i).toContinuousLinearMap)) =
        (Matrix.fromBlocks ((∑ i : ι, A i * (A i)ᴴ).map Complex.ofReal)
          0 0 (0 : Matrix q q ℂ)).toEuclideanLin.toContinuousLinearMap := by
      have hterm (i : ι) :
          (x i).toContinuousLinearMap.comp
            (ContinuousLinearMap.adjoint (x i).toContinuousLinearMap) =
            (Matrix.fromBlocks (((A i) * (A i)ᴴ).map Complex.ofReal)
              0 0 (0 : Matrix q q ℂ)).toEuclideanLin.toContinuousLinearMap := by
        dsimp only [x]
        rw [TauCeti.toContinuousLinearMap_schattenSpaceOfMatrix,
          adjoint_toContinuousLinearMap_matrix]
        change LinearMap.toContinuousLinearMap
          ((padMat ((A i).map Complex.ofReal)).toEuclideanLin.comp
            (padMat ((A i).map Complex.ofReal))ᴴ.toEuclideanLin) = _
        rw [comp_toEuclideanLin_matrix]
        congr 2
        simp only [padMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        congr 2; ext j k; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [hterm]
      rw [← map_sum, ← map_sum]
      congr 2; ext a b; cases a <;> cases b <;> simp [Matrix.sum_apply, Matrix.map_apply]
    rwa [hsum_op, TauCeti.schatten_gauge_toEuclideanLin,
      matrix_schattenNorm_fromBlocks_topLeft hr2, matrix_schattenNorm_map_ofReal] at hsq
  have hbase := rpow_integral_realGauss_sum_le hr x
  dsimp only at hbase
  simp_rw [hx_sum] at hbase
  rw [hcol, hrow] at hbase
  refine hbase.trans ?_
  gcongr
  exact max_le_add_of_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
    (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _)

end BlockSchatten

end Papers.arxiv_2606_26065
