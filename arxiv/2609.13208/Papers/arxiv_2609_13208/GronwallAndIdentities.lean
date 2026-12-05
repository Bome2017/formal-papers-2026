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

public import Papers.arxiv_2609_13208.Defs

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Integral Grönwall Inequality, Exponential Bounds, Gram Matrices, and Lagrange Identities

Formalizes Section 2 preliminaries of `arXiv:2609.13208` (Lemmas 2.1–2.3 and Equation (2.12)):

- `gronwall_integral_of_monotoneOn`: repaired integral Grönwall inequality on `[a, b]` when the
  inhomogeneous term `v` is monotone nondecreasing (see `README.md#formalization-notes` for why
  monotonicity is
  necessary).
- `norm_fundMatrix_le_exp_integral`, `norm_fundMatrix_le_exp_norm_mul`, and
  `exists_constants_norm_fundMatrix_le`: exponential upper bounds on `‖Y(t, z)‖` on `[0, R]`
  (Lemma 2.2).
- `gramMatrixR`, `isHermitian_gramMatrixR`, `posSemidef_gramMatrixR`,
  `re_inner_toEuclideanLin_gramMatrixR`, and `gramMatrixR_mono`: the finite-horizon Hermitian
  positive-semidefinite Gramian $Q_R = \int_0^R Y(t, z)^* H(t) Y(t, z)\,dt$ (Lemma 2.2).
- `ae_hasDerivAt_conjTranspose_fundMatrix_mul_J_mul` and
  `conjTranspose_fundMatrix_mul_J_mul_sub`: the symplectic derivative and integrated Lagrange
  identities $\frac{d}{dt}(Y(t)^* J Y(t)) = 2i \mathrm{Im}(z)\, Y(t)^* H(t) Y(t)$ and
  $Y(R)^* J Y(R) - J = 2i \mathrm{Im}(z)\, Q_R$ (Lemma 2.3).
- `lagrange_identity_solOfVec`, `integrableOn_inner_H_solOfVec_of_isHIntegrable`, and
  `exists_tendsto_inner_J_solOfVec_of_isHIntegrable`: vector Lagrange identity, Cauchy–Schwarz
  $H$-inner product integrability, and asymptotic symplectic limit along $H$-integrable
  solutions (Equation (2.12)).

## Main declarations

- `Papers.arxiv_2609_13208.gronwall_integral_of_monotoneOn`
- `Papers.arxiv_2609_13208.norm_fundMatrix_le_exp_integral`
- `Papers.arxiv_2609_13208.exists_constants_norm_fundMatrix_le`
- `Papers.arxiv_2609_13208.gramMatrixR`, `Papers.arxiv_2609_13208.isHermitian_gramMatrixR`,
  `Papers.arxiv_2609_13208.posSemidef_gramMatrixR`,
  `Papers.arxiv_2609_13208.re_inner_toEuclideanLin_gramMatrixR`
- `Papers.arxiv_2609_13208.ae_hasDerivAt_conjTranspose_fundMatrix_mul_J_mul`,
  `Papers.arxiv_2609_13208.conjTranspose_fundMatrix_mul_J_mul_sub`
- `Papers.arxiv_2609_13208.lagrange_identity_solOfVec`,
  `Papers.arxiv_2609_13208.exists_tendsto_inner_J_solOfVec_of_isHIntegrable`

## Source correspondence

- `main.tex` (`arXiv:2609.13208`):
  - Lemma 2.1 (lines 112–122): `gronwall_integral_of_monotoneOn`.
  - Lemma 2.2 `\label{QR}` (lines 127–147): `norm_fundMatrix_le_exp_integral`,
    `exists_constants_norm_fundMatrix_le`, `gramMatrixR`, `isHermitian_gramMatrixR`,
    `posSemidef_gramMatrixR`.
  - Lemma 2.3 `\label{lem:keyid}` (lines 149–162):
    `ae_hasDerivAt_conjTranspose_fundMatrix_mul_J_mul`, `conjTranspose_fundMatrix_mul_J_mul_sub`.
  - Equation `\eqref{eq 2.12}` and lines 284–290: `lagrange_identity_solOfVec`,
    `integrableOn_inner_H_solOfVec_of_isHIntegrable`,
    `exists_tendsto_inner_J_solOfVec_of_isHIntegrable`.

## Formalization Notes

- Lemma 2.1 (`main.tex:112-122`) omits monotonicity (`MonotoneOn v (Icc a b)`) on `v`; see
  `README.md#formalization-notes` and `Papers/arxiv_2609_13208/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2609_13208

open Filter MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Helper for Quadratic Forms -/

section QuadHelper

private lemma star_mulVec_dotProduct {d : ℕ} (A : Mat2d d) (u v : Fin d ⊕ Fin d → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem inner_toEuclideanLin_conjTranspose_mul_mul {d : ℕ} (Y M : Mat2d d) (x y : StateSpace d) :
    ⟪x, Matrix.toEuclideanLin (Yᴴ * M * Y) y⟫_ℂ =
      ⟪Matrix.toEuclideanLin Y x, Matrix.toEuclideanLin M (Matrix.toEuclideanLin Y y)⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec]
  rw [dotProduct_comm ((Yᴴ * M * Y) *ᵥ y.ofLp), dotProduct_comm ((M * Y) *ᵥ y.ofLp),
    Matrix.mul_assoc Yᴴ M Y, ← Matrix.mulVec_mulVec]
  exact (star_mulVec_dotProduct Y x.ofLp ((M * Y) *ᵥ y.ofLp)).symm

end QuadHelper

/-! ### Lemma 2.1: Integral Grönwall Inequality -/

section Gronwall

/-- **Repaired Lemma 2.1 (Integral Grönwall inequality)**: if `u` is continuous on `[a, b]`,
`α ∈ L¹([a, b])` is a.e. nonnegative, `v` is monotone nondecreasing on `[a, b]`, and
`u(t) ≤ v(t) + ∫_a^t α(s) u(s) ds` for all `t ∈ [a, b]`, then
`u(t) ≤ v(t) exp(∫_a^t α(s) ds)` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_of_monotoneOn {u α v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hα : IntegrableOn α (Icc a b))
    (hα₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ α t)
    (hv : MonotoneOn v (Icc a b))
    (hle : ∀ t ∈ Icc a b, u t ≤ v t + ∫ s in a..t, α s * u s) :
    ∀ t ∈ Icc a b, u t ≤ v t * Real.exp (∫ s in a..t, α s) := by
  intro t₀ ht₀
  have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hle_const : ∀ t ∈ Icc a t₀, u t ≤ v t₀ + ∫ s in a..t, α s * u s := by
    intro t ht
    have hvt : v t ≤ v t₀ := hv (hsub ht) ht₀ ht.2
    linarith [hle t (hsub ht)]
  exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hu.mono hsub)
    (hα.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hα₀)
    hle_const t₀ ⟨ht₀.1, le_rfl⟩

end Gronwall

/-! ### Lemma 2.2: Exponential Bounds and Finite-Horizon Gram Matrix $Q_R$ -/

section ExponentialBoundsAndGram

variable {d : ℕ}

private lemma integrableOn_norm_H {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ ‖H s‖) (Icc a b) := by
  rcases le_or_gt a b with _ | hba
  · exact IntegrableOn.mono_set (hH.integrableOn_Icc b).norm (Icc_subset_Icc_left ha)
  · simp [Icc_eq_empty_of_lt hba]

private lemma integrableOn_generator_mul_fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) :
    IntegrableOn (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s) (Icc 0 R) := by
  let leftJ : Mat2d d →L[ℝ] Mat2d d := (LinearMap.mul ℝ (Mat2d d) (J d)).toContinuousLinearMap
  have hgen : IntegrableOn (fun s ↦ -z • (J d * H s)) (Icc 0 R) :=
    (leftJ.integrable_comp (hH.integrableOn_Icc R)).smul (-z)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_fundMatrix hH z).mono Icc_subset_Ici_self)
  refine (hgen.norm.mul_const (max M 0)).mono'
    (hgen.aestronglyMeasurable.mul
      (((continuousOn_fundMatrix hH z).mono Icc_subset_Ici_self).aestronglyMeasurable
        measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

/-- **Lemma 2.2 (exponential bound)**: for every `t ≥ 0`,
`‖Y(t, z)‖ ≤ exp(|z| ‖J‖ ∫_0^t ‖H(s)‖ ds)`. -/
theorem norm_fundMatrix_le_exp_integral [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fundMatrix hH z t‖ ≤ Real.exp (‖z‖ * ‖J d‖ * ∫ s in (0 : ℝ)..t, ‖H s‖) := by
  let α : ℝ → ℝ := fun s ↦ ‖z‖ * ‖J d‖ * ‖H s‖
  have hα_int : IntegrableOn α (Icc 0 t) :=
    (integrableOn_norm_H hH le_rfl).const_mul (‖z‖ * ‖J d‖)
  have hα_nn : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ α s :=
    ae_of_all _ fun s ↦ by positivity
  have hcont : ContinuousOn (fun r ↦ ‖fundMatrix hH z r‖) (Icc 0 t) :=
    continuous_norm.comp_continuousOn ((continuousOn_fundMatrix hH z).mono Icc_subset_Ici_self)
  have hle : ∀ r ∈ Icc 0 t,
      ‖fundMatrix hH z r‖ ≤ 1 + ∫ s in (0 : ℝ)..r, α s * ‖fundMatrix hH z s‖ := by
    intro r hr
    have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hgen_i : IntervalIntegrable (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((integrableOn_generator_mul_fundMatrix hH z t).mono_set hsub)
    have hdom_cont : ContinuousOn (fun r' ↦ ‖fundMatrix hH z r'‖) (Icc 0 r) :=
      hcont.mono hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdom_cont
    have hdom_int : IntervalIntegrable (fun s ↦ α s * ‖fundMatrix hH z s‖) volume 0 r := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
      refine ((hα_int.mono_set hsub).mul_const (max M 0)).mono'
        ((hα_int.mono_set hsub).aestronglyMeasurable.mul
          (hdom_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      have hMs : ‖fundMatrix hH z s‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM s hs
      exact mul_le_mul_of_nonneg_left (hMs.trans (le_max_left M 0)) (by positivity)
    have hpt : ∀ᵐ s, s ∈ Ioc 0 r →
        ‖(-z • (J d * H s)) * fundMatrix hH z s‖ ≤ α s * ‖fundMatrix hH z s‖ := by
      refine ae_of_all _ fun s _ ↦ ?_
      calc ‖(-z • (J d * H s)) * fundMatrix hH z s‖
        _ ≤ ‖-z • (J d * H s)‖ * ‖fundMatrix hH z s‖ := norm_mul_le _ _
        _ ≤ (‖z‖ * (‖J d‖ * ‖H s‖)) * ‖fundMatrix hH z s‖ := by
            rw [neg_smul, norm_neg, norm_smul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg z)) (norm_nonneg _)
        _ = α s * ‖fundMatrix hH z s‖ := by simp only [α]; ring
    calc ‖fundMatrix hH z r‖
      _ = ‖1 + ∫ s in (0 : ℝ)..r, (-z • (J d * H s)) * fundMatrix hH z s‖ := by
          rw [fundMatrix_eq_add_intervalIntegral hH z hr.1]
      _ ≤ ‖(1 : Mat2d d)‖ + ‖∫ s in (0 : ℝ)..r, (-z • (J d * H s)) * fundMatrix hH z s‖ :=
          norm_add_le _ _
      _ ≤ 1 + ∫ s in (0 : ℝ)..r, α s * ‖fundMatrix hH z s‖ := by
          gcongr
          · exact Matrix.l2_opNorm_one_le
          · exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hdom_int
  have hgr := gronwall_integral_of_monotoneOn hcont hα_int hα_nn monotoneOn_const hle t ⟨ht, le_rfl⟩
  rw [one_mul, intervalIntegral.integral_const_mul] at hgr
  exact hgr

/-- Uniform exponential growth bound `‖Y(t, z)‖ ≤ exp(‖z‖ * t)` for a trace-normed Hamiltonian. -/
theorem norm_fundMatrix_le_exp_norm_mul [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fundMatrix hH z t‖ ≤ Real.exp (‖z‖ * t) := by
  have hint_le : (∫ s in (0 : ℝ)..t, ‖H s‖) ≤ t := by
    rw [intervalIntegral.integral_of_le ht]
    have h1 : (∫ s in Ioc 0 t, ‖H s‖) ≤ ∫ _ in Ioc 0 t, (1 : ℝ) :=
      integral_mono_ae
        ((integrableOn_norm_H hH le_rfl).mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          (hH.ae_l2_opNorm_le_one_Icc t))
    have hvol : (∫ _ in Ioc 0 t, (1 : ℝ)) = t := by
      simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht]
    linarith [h1, hvol]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖H s‖ := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  calc ‖fundMatrix hH z t‖
    _ ≤ Real.exp (‖z‖ * ‖J d‖ * ∫ s in (0 : ℝ)..t, ‖H s‖) :=
        norm_fundMatrix_le_exp_integral hH z ht
    _ ≤ Real.exp (‖z‖ * 1 * t) := by
        gcongr
        exact l2_opNorm_J_le_one d
    _ = Real.exp (‖z‖ * t) := by ring_nf

/-- **Lemma 2.2 (uniform bound on `[0, R]`)**: for every `R > 0`, there exist constants
`C_R > 0` and `M_R > 0` such that `‖Y(t, z)‖ ≤ C_R * exp(M_R)` for all `t ∈ [0, R]`. -/
theorem exists_constants_norm_fundMatrix_le [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ C_R > 0, ∃ M_R > 0, ∀ t ∈ Icc 0 R, ‖fundMatrix hH z t‖ ≤ C_R * Real.exp M_R := by
  refine ⟨1, zero_lt_one, ‖z‖ * ‖J d‖ * (∫ s in (0 : ℝ)..R, ‖H s‖) + 1, ?_, ?_⟩
  · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..R, ‖H s‖ := by
      rw [intervalIntegral.integral_of_le hR.le]
      exact integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  · intro t ht
    rw [one_mul]
    have hint_le : (∫ s in (0 : ℝ)..t, ‖H s‖) ≤ ∫ s in (0 : ℝ)..R, ‖H s‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr (integrableOn_norm_H hH le_rfl))
    have hcoeff_nn : 0 ≤ ‖z‖ * ‖J d‖ := by positivity
    have hmul_le : ‖z‖ * ‖J d‖ * (∫ s in (0 : ℝ)..t, ‖H s‖) ≤
        ‖z‖ * ‖J d‖ * (∫ s in (0 : ℝ)..R, ‖H s‖) + 1 := by
      nlinarith
    exact (norm_fundMatrix_le_exp_integral hH z ht.1).trans (Real.exp_le_exp.mpr hmul_le)

/-- The finite-horizon Gramian matrix $Q_R = \int_0^R Y(t, z)^* H(t) Y(t, z)\,dt$. -/
noncomputable def gramMatrixR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) : Mat2d d :=
  ∫ t in (0 : ℝ)..R, (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t

private noncomputable def conjTransposeRCLM : Mat2d d →L[ℝ] Mat2d d :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := fun r A ↦ by
       ext i j
       simp } : Mat2d d →ₗ[ℝ] Mat2d d).toContinuousLinearMap

private lemma conjTransposeRCLM_apply (A : Mat2d d) :
    conjTransposeRCLM A = Aᴴ := rfl

/-- On every compact interval `[0, R]`, `t ↦ Y(t, z)^* H(t) Y(t, z)` is integrable. -/
theorem integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (R : ℝ) :
    IntegrableOn (fun t ↦ (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) (Icc 0 R) := by
  have hY_cont : ContinuousOn (fundMatrix hH z) (Icc 0 R) :=
    (continuousOn_fundMatrix hH z).mono Icc_subset_Ici_self
  have hYH_cont : ContinuousOn (fun t ↦ (fundMatrix hH z t)ᴴ) (Icc 0 R) :=
    (conjTransposeRCLM (d := d)).continuous.comp_continuousOn hY_cont
  have hae : AEStronglyMeasurable
      (fun t ↦ (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) (volume.restrict (Icc 0 R)) := by
    have h1 : AEStronglyMeasurable (fun t ↦ (fundMatrix hH z t)ᴴ * H t)
        (volume.restrict (Icc 0 R)) :=
      (hYH_cont.aestronglyMeasurable measurableSet_Icc).mul
        ((hH.integrableOn_Icc R).aestronglyMeasurable)
    exact h1.mul (hY_cont.aestronglyMeasurable measurableSet_Icc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  have hY_norm_eq : ∀ t, ‖(fundMatrix hH z t)ᴴ‖ = ‖fundMatrix hH z t‖ :=
    fun t ↦ Matrix.l2_opNorm_conjTranspose (fundMatrix hH z t)
  refine ((hH.integrableOn_Icc R).norm.mul_const (max M 0 ^ 2)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hMt : ‖fundMatrix hH z t‖ ≤ M := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM t ht
  have hYt : ‖fundMatrix hH z t‖ ≤ max M 0 := hMt.trans (le_max_left M 0)
  calc ‖(fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t‖
    _ ≤ ‖(fundMatrix hH z t)ᴴ * H t‖ * ‖fundMatrix hH z t‖ := norm_mul_le _ _
    _ ≤ (‖(fundMatrix hH z t)ᴴ‖ * ‖H t‖) * ‖fundMatrix hH z t‖ := by
        gcongr; exact norm_mul_le _ _
    _ = ‖H t‖ * ‖fundMatrix hH z t‖ ^ 2 := by rw [hY_norm_eq]; ring
    _ ≤ ‖H t‖ * max M 0 ^ 2 := by gcongr

/-- **Lemma 2.2 (`Q_R` Hermitian)**: for every `R ≥ 0`, `gramMatrixR hH z R` is Hermitian. -/
theorem isHermitian_gramMatrixR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (gramMatrixR hH z R).IsHermitian := by
  have hint : IntervalIntegrable
      (fun t ↦ (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R)
  rw [Matrix.IsHermitian, gramMatrixR]
  have hcomm := (conjTransposeRCLM (d := d)).intervalIntegral_comp_comm hint
  simp only [conjTransposeRCLM_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hR, ← ae_restrict_iff' measurableSet_Ioc]
  have hsub_Ici : Ioc (0 : ℝ) R ⊆ Ici 0 := fun _ h ↦ h.1.le
  have hae_psd : ∀ᵐ t ∂volume.restrict (Ioc 0 R), (H t).PosSemidef :=
    ae_mono (Measure.restrict_mono hsub_Ici le_rfl) hH.ae_posSemidef
  filter_upwards [hae_psd] with t hpsd
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hpsd.isHermitian.eq]

private noncomputable def reQuadEvalCLM (v : StateSpace d) : Mat2d d →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ RCLike.re ⟪v, Matrix.toEuclideanLin A v⟫_ℂ
     map_add' := fun A B ↦ by simp [map_add, inner_add_right]
     map_smul' := fun r A ↦ by
       have h1 : Matrix.toEuclideanLin (r • A) v = (r : ℂ) • Matrix.toEuclideanLin A v := by
         ext i; simp [Matrix.toEuclideanLin, Matrix.smul_mulVec]
       change RCLike.re ⟪v, Matrix.toEuclideanLin (r • A) v⟫_ℂ =
         r * RCLike.re ⟪v, Matrix.toEuclideanLin A v⟫_ℂ
       rw [h1, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
       rfl } : Mat2d d →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma reQuadEvalCLM_apply (v : StateSpace d) (A : Mat2d d) :
    reQuadEvalCLM v A = RCLike.re ⟪v, Matrix.toEuclideanLin A v⟫_ℂ := rfl

/-- Quadratic form identity `Re ⟪v, Q_R v⟫ = ∫_0^R (Y(t) v)^* H(t) (Y(t) v) dt`. -/
theorem re_inner_toEuclideanLin_gramMatrixR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (v : StateSpace d) :
    RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ =
      ∫ t in (0 : ℝ)..R, hEnergyDensity H (solOfVec hH z v) t := by
  have hint : IntervalIntegrable
      (fun t ↦ (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R)
  have hcomm := (reQuadEvalCLM v).intervalIntegral_comp_comm hint
  change reQuadEvalCLM v (gramMatrixR hH z R) = _
  rw [gramMatrixR, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [reQuadEvalCLM_apply, inner_toEuclideanLin_conjTranspose_mul_mul]
  rfl

/-- **Lemma 2.2 (`Q_R` positive semidefinite)**: for every `R ≥ 0`, `gramMatrixR hH z R` is
positive semidefinite. -/
theorem posSemidef_gramMatrixR [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (gramMatrixR hH z R).PosSemidef := by
  have hHerm := isHermitian_gramMatrixR hH z hR
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  let v : StateSpace d := (EuclideanSpace.equiv (Fin d ⊕ Fin d) ℂ).symm x
  have h_re : (star x ⬝ᵥ (gramMatrixR hH z R *ᵥ x)).re =
      RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [Matrix.toEuclideanLin, v]
  have h_im : (star x ⬝ᵥ (gramMatrixR hH z R *ᵥ x)).im = 0 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
    have hinner_eq : star x ⬝ᵥ (gramMatrixR hH z R *ᵥ x) =
        ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R) v⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [Matrix.toEuclideanLin, v]
    rw [hinner_eq, ← Complex.conj_eq_iff_im, inner_conj_symm, hsym v v]
  rw [Complex.nonneg_iff, h_re, h_im, re_inner_toEuclideanLin_gramMatrixR hH z hR v,
    intervalIntegral.integral_of_le hR]
  refine ⟨MeasureTheory.integral_nonneg_of_ae ?_, rfl⟩
  have hsub_Ici : Ioc (0 : ℝ) R ⊆ Ici 0 := fun _ h ↦ h.1.le
  have hae_psd : ∀ᵐ t ∂volume.restrict (Ioc 0 R), (H t).PosSemidef :=
    ae_mono (Measure.restrict_mono hsub_Ici le_rfl) hH.ae_posSemidef
  filter_upwards [hae_psd] with t hpsd
  exact hEnergyDensity_nonneg_of_posSemidef hpsd _

/-- Monotonicity of `v^* Q_R v` in `R ≥ 0`. -/
theorem gramMatrixR_mono [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (v : StateSpace d) :
    RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R₁) v⟫_ℂ ≤
      RCLike.re ⟪v, Matrix.toEuclideanLin (gramMatrixR hH z R₂) v⟫_ℂ := by
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR₁₂
  rw [re_inner_toEuclideanLin_gramMatrixR hH z hR₁ v,
    re_inner_toEuclideanLin_gramMatrixR hH z hR₂ v]
  have hint₂ : IntegrableOn (hEnergyDensity H (solOfVec hH z v)) (Icc 0 R₂) := by
    have hcomp := (reQuadEvalCLM v).integrable_comp
      (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R₂)
    refine IntegrableOn.congr_fun hcomp (fun t _ ↦ ?_) measurableSet_Icc
    change reQuadEvalCLM v ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) =
      hEnergyDensity H (solOfVec hH z v) t
    rw [reQuadEvalCLM_apply, inner_toEuclideanLin_conjTranspose_mul_mul]
    rfl
  have hae_nn_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 R₂),
      0 ≤ hEnergyDensity H (solOfVec hH z v) t := by
    have hae_psd : ∀ᵐ t ∂volume.restrict (Icc 0 R₂), (H t).PosSemidef :=
      ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hH.ae_posSemidef
    filter_upwards [hae_psd] with t hpsd
    exact hEnergyDensity_nonneg_of_posSemidef hpsd _
  have hae_nn : ∀ᵐ t ∂volume.restrict (Ioc 0 R₂),
      0 ≤ hEnergyDensity H (solOfVec hH z v) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_nn_Icc
  exact intervalIntegral.integral_mono_interval le_rfl hR₁ hR₁₂ hae_nn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hR₂).mpr hint₂)

end ExponentialBoundsAndGram

/-! ### Lemma 2.3: Symplectic Derivative and Integrated Lagrange Identity -/

section SymplecticIdentity

variable {d : ℕ}

private lemma symplectic_generator_identity {B : Mat2d d} (hB : B.IsHermitian) (z : ℂ)
    (Y : Mat2d d) :
    ((-z • (J d * B)) * Y)ᴴ * J d * Y + Yᴴ * J d * ((-z • (J d * B)) * Y) =
      (2 * Complex.I * (z.im : ℂ)) • (Yᴴ * B * Y) := by
  have hJB : (J d * B)ᴴ = -(B * J d) := by
    rw [Matrix.conjTranspose_mul, J_conjTranspose, hB.eq, Matrix.mul_neg]
  have h1 : ((-z • (J d * B)) * Y)ᴴ * J d * Y = (-star z) • (Yᴴ * B * Y) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hJB, star_neg, neg_smul,
      smul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc Yᴴ (B * J d) (J d), Matrix.mul_assoc B (J d) (J d), J_mul_J,
      Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, smul_neg, ← neg_smul]
  have h2 : Yᴴ * J d * ((-z • (J d * B)) * Y) = z • (Yᴴ * B * Y) := by
    rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (J d) B Y, ← Matrix.mul_assoc (Yᴴ * J d) (J d) (B * Y),
      Matrix.mul_assoc Yᴴ (J d) (J d), J_mul_J, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      smul_neg, neg_neg, ← Matrix.mul_assoc Yᴴ B Y]
  rw [h1, h2, ← add_smul]
  congr 1
  apply Complex.ext
  · simp
  · simp [RCLike.star_def]; ring

private lemma ac_and_ae_hasDerivAt_fundMatrix_Icc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (fundMatrix hH z) 0 R ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 R),
        HasDerivAt (fundMatrix hH z) ((-z • (J d * H t)) * fundMatrix hH z t) t := by
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hR
    (integrableOn_generator_mul_fundMatrix hH z R)]
  intro t ht
  rw [fundMatrix_zero, fundMatrix_eq_add_intervalIntegral hH z ht.1]

private lemma ac_and_ae_hasDerivAt_conjTranspose_fundMatrix_Icc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (fun t ↦ (fundMatrix hH z t)ᴴ) 0 R ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 R),
        HasDerivAt (fun s ↦ (fundMatrix hH z s)ᴴ)
          (((-z • (J d * H t)) * fundMatrix hH z t)ᴴ) t := by
  have hg_int : IntegrableOn (fun s ↦ ((-z • (J d * H s)) * fundMatrix hH z s)ᴴ) (Icc 0 R) :=
    (conjTransposeRCLM (d := d)).integrable_comp (integrableOn_generator_mul_fundMatrix hH z R)
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hR hg_int]
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right ht.2
  have hgen_i : IntervalIntegrable (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_generator_mul_fundMatrix hH z R).mono_set hsub)
  have hcomm := (conjTransposeRCLM (d := d)).intervalIntegral_comp_comm hgen_i
  simp only [conjTransposeRCLM_apply] at hcomm
  calc (fundMatrix hH z t)ᴴ
    _ = (1 + ∫ s in (0 : ℝ)..t, (-z • (J d * H s)) * fundMatrix hH z s)ᴴ := by
        rw [fundMatrix_eq_add_intervalIntegral hH z ht.1]
    _ = (fundMatrix hH z 0)ᴴ +
          ∫ s in (0 : ℝ)..t, ((-z • (J d * H s)) * fundMatrix hH z s)ᴴ := by
        rw [fundMatrix_zero, Matrix.conjTranspose_add, hcomm]

private noncomputable def entryCLM (i j : Fin d ⊕ Fin d) : Mat2d d →L[ℝ] ℂ :=
  ({ toFun := fun A ↦ A i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Mat2d d →ₗ[ℝ] ℂ).toContinuousLinearMap

private noncomputable def smulSingleCLM (i j : Fin d ⊕ Fin d) : ℂ →L[ℝ] Mat2d d :=
  ({ toFun := fun c ↦ c • Matrix.single i j (1 : ℂ)
     map_add' := fun a b ↦ add_smul a b _
     map_smul' := fun r a ↦ by
       simp only [RingHom.id_apply]
       exact smul_assoc r a (Matrix.single i j (1 : ℂ)) } :
    ℂ →ₗ[ℝ] Mat2d d).toContinuousLinearMap

private noncomputable def smulMatCLM (c : ℂ) : Mat2d d →L[ℝ] Mat2d d :=
  ({ toFun := fun A ↦ c • A
     map_add' := fun A B ↦ smul_add c A B
     map_smul' := fun r A ↦ by
       simp only [RingHom.id_apply]
       exact smul_comm c r A } : Mat2d d →ₗ[ℝ] Mat2d d).toContinuousLinearMap

private noncomputable def mulICLM : ℝ →L[ℝ] ℂ :=
  ({ toFun := fun y ↦ (y : ℂ) * Complex.I
     map_add' := fun a b ↦ by push_cast; ring
     map_smul' := fun r a ↦ by simp [mul_assoc] } : ℝ →ₗ[ℝ] ℂ).toContinuousLinearMap

private lemma ac_complex_mul {u v : ℝ → ℂ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ u t * v t) a b := by
  have hu_re : AbsolutelyContinuousOnInterval (fun t ↦ (u t).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have hu_im : AbsolutelyContinuousOnInterval (fun t ↦ (u t).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have hv_re : AbsolutelyContinuousOnInterval (fun t ↦ (v t).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have hv_im : AbsolutelyContinuousOnInterval (fun t ↦ (v t).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have hre : AbsolutelyContinuousOnInterval
      (fun t ↦ (u t).re * (v t).re - (u t).im * (v t).im) a b :=
    (hu_re.mul hv_re).sub (hu_im.mul hv_im)
  have him : AbsolutelyContinuousOnInterval
      (fun t ↦ (u t).re * (v t).im + (u t).im * (v t).re) a b :=
    (hu_re.mul hv_im).add (hu_im.mul hv_re)
  have hsum : (fun t ↦ u t * v t) = fun t ↦
      Complex.ofRealCLM ((u t).re * (v t).re - (u t).im * (v t).im) +
        mulICLM ((u t).re * (v t).im + (u t).im * (v t).re) := by
    funext t
    apply Complex.ext <;> simp [mulICLM]
  rw [hsum]
  exact (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hre).add
    (mulICLM.lipschitzWith.comp_absolutelyContinuousOnInterval him)

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ k ∈ s, AbsolutelyContinuousOnInterval (f k) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ k ∈ s, f k t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert k s' hk ih =>
      have heq : (fun t ↦ ∑ m ∈ insert k s', f m t) = fun t ↦ f k t + ∑ m ∈ s', f m t := by
        ext t; simp [Finset.sum_insert hk]
      rw [heq]
      exact (hf k (Finset.mem_insert_self k s')).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma ac_mat_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Mat2d d} {a b : ℝ}
    (hf : ∀ k ∈ s, AbsolutelyContinuousOnInterval (f k) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ k ∈ s, f k t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : Mat2d d)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert k s' hk ih =>
      have heq : (fun t ↦ ∑ m ∈ insert k s', f m t) = fun t ↦ f k t + ∑ m ∈ s', f m t := by
        ext t; simp [Finset.sum_insert hk]
      rw [heq]
      exact (hf k (Finset.mem_insert_self k s')).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma entry_mul_J_mul_eq_sum (A B : Mat2d d) (i j : Fin d ⊕ Fin d) :
    (A * J d * B) i j = ∑ l, ∑ k, (A i k * J d k l) * B l j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]

private lemma mat_eq_sum_single (A : Mat2d d) :
    A = ∑ i, ∑ j, (A i j) • Matrix.single i j (1 : ℂ) := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma ac_conjTranspose_mul_J_mul_entry {f g : ℝ → Mat2d d} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (i j : Fin d ⊕ Fin d) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t * J d * g t) i j) a b := by
  have hf_entry : ∀ l m, AbsolutelyContinuousOnInterval (fun t ↦ f t l m) a b :=
    fun l m ↦ (entryCLM l m).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hg_entry : ∀ l m, AbsolutelyContinuousOnInterval (fun t ↦ g t l m) a b :=
    fun l m ↦ (entryCLM l m).lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have hsum_eq : (fun t ↦ (f t * J d * g t) i j) =
      fun t ↦ ∑ l, ∑ k, (f t i k * J d k l) * g t l j := by
    funext t
    exact entry_mul_J_mul_eq_sum (f t) (g t) i j
  rw [hsum_eq]
  refine ac_finset_sum (f := fun l t ↦ ∑ k, (f t i k * J d k l) * g t l j) Finset.univ fun l _ ↦
    ac_finset_sum (f := fun k t ↦ (f t i k * J d k l) * g t l j) Finset.univ fun k _ ↦ ?_
  have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ J d k l) a b :=
    (LipschitzWith.const (J d k l)).lipschitzOnWith.absolutelyContinuousOnInterval
  exact ac_complex_mul (ac_complex_mul (hf_entry i k) hc_ac) (hg_entry l j)

private lemma ac_conjTranspose_mul_J_mul {f g : ℝ → Mat2d d} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t * J d * g t) a b := by
  classical
  have hdecomp : (fun t ↦ f t * J d * g t) =
      fun t ↦ ∑ i, ∑ j, ((f t * J d * g t) i j) • Matrix.single i j (1 : ℂ) := by
    funext t
    exact mat_eq_sum_single (f t * J d * g t)
  rw [hdecomp]
  refine ac_mat_finset_sum
    (f := fun i t ↦ ∑ j, ((f t * J d * g t) i j) • Matrix.single i j (1 : ℂ))
    Finset.univ fun i _ ↦
    ac_mat_finset_sum
      (f := fun j t ↦ ((f t * J d * g t) i j) • Matrix.single i j (1 : ℂ))
      Finset.univ fun j _ ↦ ?_
  exact (smulSingleCLM i j).lipschitzWith.comp_absolutelyContinuousOnInterval
    (ac_conjTranspose_mul_J_mul_entry hf hg i j)

private lemma hasDerivAt_mul_J_mul {f g : ℝ → Mat2d d} {f' g' : Mat2d d} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * J d * g s) (f' * J d * g t + f t * J d * g') t := by
  classical
  have hentry : ∀ i j, HasDerivAt (fun s ↦ (f s * J d * g s) i j)
      ((f' * J d * g t + f t * J d * g') i j) t := by
    intro i j
    have hsum_eq : (fun s ↦ (f s * J d * g s) i j) =
        fun s ↦ ∑ l, ∑ k, (f s i k * J d k l) * g s l j := by
      funext s
      exact entry_mul_J_mul_eq_sum (f s) (g s) i j
    have hterm : ∀ l k, HasDerivAt
        (fun s ↦ (f s i k * J d k l) * g s l j)
        ((f' i k * J d k l) * g t l j + (f t i k * J d k l) * g' l j) t := by
      intro l k
      have h1 : HasDerivAt (fun s ↦ f s i k) (f' i k) t :=
        (entryCLM i k).hasFDerivAt.comp_hasDerivAt t hf
      have h2 : HasDerivAt (fun s ↦ g s l j) (g' l j) t :=
        (entryCLM l j).hasFDerivAt.comp_hasDerivAt t hg
      exact (h1.mul_const (J d k l)).mul h2
    have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm l k
    rw [hsum_eq]
    refine hsum.congr_deriv ?_
    rw [Matrix.add_apply, entry_mul_J_mul_eq_sum, entry_mul_J_mul_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  have hdecomp : (fun s ↦ f s * J d * g s) =
      fun s ↦ ∑ i, ∑ j, ((f s * J d * g s) i j) • Matrix.single i j (1 : ℂ) := by
    funext s
    exact mat_eq_sum_single (f s * J d * g s)
  rw [hdecomp]
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hentry i j).smul_const (Matrix.single i j (1 : ℂ))
  refine hsum.congr_deriv ?_
  exact (mat_eq_sum_single (f' * J d * g t + f t * J d * g')).symm

private lemma ac_and_ae_hasDerivAt_symplecticGram_Icc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval
        (fun t ↦ (fundMatrix hH z t)ᴴ * J d * fundMatrix hH z t) 0 R ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 R),
        HasDerivAt (fun s ↦ (fundMatrix hH z s)ᴴ * J d * fundMatrix hH z s)
          ((2 * Complex.I * (z.im : ℂ)) •
            ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t)) t := by
  obtain ⟨hY_ac, hY_d⟩ := ac_and_ae_hasDerivAt_fundMatrix_Icc hH z hR
  obtain ⟨hYH_ac, hYH_d⟩ := ac_and_ae_hasDerivAt_conjTranspose_fundMatrix_Icc hH z hR
  refine ⟨ac_conjTranspose_mul_J_mul hYH_ac hY_ac, ?_⟩
  have hae_psd : ∀ᵐ t ∂volume.restrict (Icc 0 R), (H t).PosSemidef :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hH.ae_posSemidef
  filter_upwards [hY_d, hYH_d, hae_psd] with t htY htYH hpsd
  have hprod := hasDerivAt_mul_J_mul htYH htY
  rwa [symplectic_generator_identity hpsd.isHermitian z (fundMatrix hH z t)] at hprod

/-- **Lemma 2.3 (differential form, Eq. (2.4))**: for almost every `t ≥ 0`,
`d/dt (Y(t)^* J Y(t)) = 2i Im(z) Y(t)^* H(t) Y(t)`. -/
theorem ae_hasDerivAt_conjTranspose_fundMatrix_mul_J_mul [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      HasDerivAt (fun s ↦ (fundMatrix hH z s)ᴴ * J d * fundMatrix hH z s)
        ((2 * Complex.I * (z.im : ℂ)) •
          ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t)) t := by
  have hunion : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, ht, by linarith⟩
  rw [hunion, ae_restrict_iUnion_iff]
  intro n
  exact (ac_and_ae_hasDerivAt_symplecticGram_Icc hH z (by positivity)).2

/-- **Lemma 2.3 (integrated form, Eq. (2.5))**: for every `R ≥ 0`,
`Y(R, z)^* J Y(R, z) - J = 2i Im(z) Q_R`. -/
theorem conjTranspose_fundMatrix_mul_J_mul_sub [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (fundMatrix hH z R)ᴴ * J d * fundMatrix hH z R - J d =
      (2 * Complex.I * (z.im : ℂ)) • gramMatrixR hH z R := by
  have hint_mat : IntegrableOn
      (fun t ↦ (2 * Complex.I * (z.im : ℂ)) •
        ((fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t)) (Icc 0 R) :=
    (smulMatCLM (2 * Complex.I * (z.im : ℂ))).integrable_comp
      (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R)
  have hiff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ (fundMatrix hH z t)ᴴ * J d * fundMatrix hH z t) hR hint_mat
  have heq_R := (hiff.mp (ac_and_ae_hasDerivAt_symplecticGram_Icc hH z hR)) R ⟨hR, le_rfl⟩
  rw [fundMatrix_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    intervalIntegral.integral_smul] at heq_R
  change (fundMatrix hH z R)ᴴ * J d * fundMatrix hH z R =
    J d + (2 * Complex.I * (z.im : ℂ)) • gramMatrixR hH z R at heq_R
  exact sub_eq_of_eq_add' heq_R

private noncomputable def sesqEvalCLM (c₁ c₂ : StateSpace d) : Mat2d d →L[ℝ] ℂ :=
  ({ toFun := fun A ↦ ⟪c₁, Matrix.toEuclideanLin A c₂⟫_ℂ
     map_add' := fun A B ↦ by simp [map_add, inner_add_right]
     map_smul' := fun r A ↦ by
       have h1 : Matrix.toEuclideanLin (r • A) c₂ = (r : ℂ) • Matrix.toEuclideanLin A c₂ := by
         ext i; simp [Matrix.toEuclideanLin, Matrix.smul_mulVec]
       change ⟪c₁, Matrix.toEuclideanLin (r • A) c₂⟫_ℂ =
         (r : ℂ) * ⟪c₁, Matrix.toEuclideanLin A c₂⟫_ℂ
       rw [h1, inner_smul_right] } : Mat2d d →ₗ[ℝ] ℂ).toContinuousLinearMap

private lemma sesqEvalCLM_apply (c₁ c₂ : StateSpace d) (A : Mat2d d) :
    sesqEvalCLM c₁ c₂ A = ⟪c₁, Matrix.toEuclideanLin A c₂⟫_ℂ := rfl

/-- **Vector Lagrange identity (Eq. (2.12))**: for every `R ≥ 0` and any `c₁, c₂ : StateSpace d`,
`⟪Y(R) c₁, J Y(R) c₂⟫ - ⟪c₁, J c₂⟫ = (z - z̄) ∫_0^R ⟪Y(t) c₁, H(t) Y(t) c₂⟫ dt`. -/
theorem lagrange_identity_solOfVec [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (c₁ c₂ : StateSpace d) :
    ⟪solOfVec hH z c₁ R, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ R)⟫_ℂ -
        ⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ =
      (z - star z) * ∫ t in (0 : ℝ)..R,
        ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ := by
  have hint : IntervalIntegrable
      (fun t ↦ (fundMatrix hH z t)ᴴ * H t * fundMatrix hH z t) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (integrableOn_conjTranspose_fundMatrix_mul_H_mul_fundMatrix hH z R)
  have hcomm := (sesqEvalCLM c₁ c₂).intervalIntegral_comp_comm hint
  have hkey := congrArg (sesqEvalCLM c₁ c₂) (conjTranspose_fundMatrix_mul_J_mul_sub hH z hR)
  have hz : 2 * Complex.I * (z.im : ℂ) = z - star z := by
    apply Complex.ext
    · simp
    · simp [RCLike.star_def]; ring
  have hlhs : sesqEvalCLM c₁ c₂ ((fundMatrix hH z R)ᴴ * J d * fundMatrix hH z R - J d) =
      ⟪solOfVec hH z c₁ R, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ R)⟫_ℂ -
        ⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ := by
    rw [map_sub, sesqEvalCLM_apply, sesqEvalCLM_apply,
      inner_toEuclideanLin_conjTranspose_mul_mul]
    rfl
  have hrhs : sesqEvalCLM c₁ c₂ ((2 * Complex.I * (z.im : ℂ)) • gramMatrixR hH z R) =
      (z - star z) * ∫ t in (0 : ℝ)..R,
        ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ := by
    have hsmul : ∀ (w : ℂ) (A : Mat2d d), sesqEvalCLM c₁ c₂ (w • A) = w * sesqEvalCLM c₁ c₂ A := by
      intro w A
      rw [sesqEvalCLM_apply, sesqEvalCLM_apply]
      have h1 : Matrix.toEuclideanLin (w • A) c₂ = w • Matrix.toEuclideanLin A c₂ := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [h1, inner_smul_right]
    rw [hz, hsmul, gramMatrixR, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sesqEvalCLM_apply, inner_toEuclideanLin_conjTranspose_mul_mul]
    rfl
  rw [← hlhs, ← hrhs, hkey]

private lemma norm_inner_H_le_geometric_mean {B : Mat2d d} (hB : B.PosSemidef)
    (x y : StateSpace d) :
    ‖⟪x, Matrix.toEuclideanLin B y⟫_ℂ‖ ≤
      (RCLike.re ⟪x, Matrix.toEuclideanLin B x⟫_ℂ +
        RCLike.re ⟪y, Matrix.toEuclideanLin B y⟫_ℂ) / 2 := by
  have hpsd_form : ∀ (a : ℂ) (u v : StateSpace d),
      0 ≤ RCLike.re ⟪u + a • v, Matrix.toEuclideanLin B (u + a • v)⟫_ℂ :=
    fun a u v ↦ hEnergyDensity_nonneg_of_posSemidef hB (u + a • v)
  have hsym : ⟪y, Matrix.toEuclideanLin B x⟫_ℂ = star ⟪x, Matrix.toEuclideanLin B y⟫_ℂ := by
    have h1 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    rw [← inner_conj_symm, h1 x y]
    rfl
  set w := ⟪x, Matrix.toEuclideanLin B y⟫_ℂ
  by_cases hw : w = 0
  · simp only [hw, norm_zero]
    have hx := hEnergyDensity_nonneg_of_posSemidef hB x
    have hy := hEnergyDensity_nonneg_of_posSemidef hB y
    linarith
  · set a : ℂ := -(star w / (‖w‖ : ℂ))
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_neg, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]
    have ha_mul : a * w = -((‖w‖ : ℂ)) := by
      simp only [a, neg_mul]
      congr 1
      rw [div_mul_eq_mul_div, mul_comm (star w) w, ← starRingEnd_apply,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [norm_ne_zero_iff.mpr hw]
    have h0 := hpsd_form a x y
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right] at h0
    rw [mul_add, map_add, mul_left_comm a (starRingEnd ℂ a)] at h0
    have hterm1 : RCLike.re (a * ⟪x, Matrix.toEuclideanLin B y⟫_ℂ) = -‖w‖ := by
      have h1 : a * ⟪x, Matrix.toEuclideanLin B y⟫_ℂ = -((‖w‖ : ℂ)) := ha_mul
      rw [h1]
      simp
    have hterm2 : RCLike.re (starRingEnd ℂ a * ⟪y, Matrix.toEuclideanLin B x⟫_ℂ) = -‖w‖ := by
      have h1 : starRingEnd ℂ a * ⟪y, Matrix.toEuclideanLin B x⟫_ℂ = star (a * w) := by
        rw [hsym, ← RCLike.star_def, star_mul, mul_comm]
      rw [h1, ha_mul]
      simp
    have hdiag : RCLike.re (starRingEnd ℂ a * (a * ⟪y, Matrix.toEuclideanLin B y⟫_ℂ)) =
        RCLike.re ⟪y, Matrix.toEuclideanLin B y⟫_ℂ := by
      rw [← mul_assoc, mul_comm (starRingEnd ℂ a) a, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ha_norm, one_pow, Complex.ofReal_one, one_mul]
    linarith [h0, hterm1, hterm2, hdiag]

private noncomputable def toEuclideanℝCLM' (A : Mat2d d) :
    StateSpace d →L[ℝ] StateSpace d :=
  ((Matrix.toEuclideanLin A).restrictScalars ℝ).toContinuousLinearMap

private lemma continuous_toEuclideanℝCLM' :
    Continuous (fun A : Mat2d d ↦ toEuclideanℝCLM' A) := by
  let opOfMat : Mat2d d →ₗ[ℝ] (StateSpace d →L[ℝ] StateSpace d) :=
    { toFun := toEuclideanℝCLM'
      map_add' := fun A B ↦ by ext; simp [toEuclideanℝCLM', map_add]
      map_smul' := fun r A ↦ by
        ext x i; simp [toEuclideanℝCLM', Matrix.toEuclideanLin, Matrix.smul_mulVec] }
  exact opOfMat.continuous_of_finiteDimensional

private noncomputable def sesqQuadForm (p : (Mat2d d × StateSpace d) × StateSpace d) : ℂ :=
  ⟪p.1.2, toEuclideanℝCLM' p.1.1 p.2⟫_ℂ

private lemma continuous_sesqQuadForm : Continuous (sesqQuadForm (d := d)) := by
  have h1 : Continuous (fun p : (Mat2d d × StateSpace d) × StateSpace d ↦
      toEuclideanℝCLM' p.1.1 p.2) :=
    ((continuous_toEuclideanℝCLM' (d := d)).comp (continuous_fst.comp continuous_fst)).clm_apply
      continuous_snd
  exact Continuous.inner (𝕜 := ℂ) (continuous_snd.comp continuous_fst) h1

/-- **Cauchy–Schwarz $H$-inner product integrability**: if `c₁, c₂ ∈ hIntegrableSubspace hH z`,
then `t ↦ ⟪Y(t) c₁, H(t) Y(t) c₂⟫` is integrable on `(0, ∞)`. -/
theorem integrableOn_inner_H_solOfVec_of_isHIntegrable [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {c₁ c₂ : StateSpace d}
    (hc₁ : c₁ ∈ hIntegrableSubspace hH z) (hc₂ : c₂ ∈ hIntegrableSubspace hH z) :
    IntegrableOn
      (fun t ↦ ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ)
      (Ioi 0) := by
  have hc₁' : IntegrableOn (hEnergyDensity H (solOfVec hH z c₁)) (Ioi 0) :=
    (mem_hIntegrableSubspace_iff hH z c₁).mp hc₁
  have hc₂' : IntegrableOn (hEnergyDensity H (solOfVec hH z c₂)) (Ioi 0) :=
    (mem_hIntegrableSubspace_iff hH z c₂).mp hc₂
  have hae : AEStronglyMeasurable
      (fun t ↦ ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ)
      (volume.restrict (Ioi 0)) := by
    have heq : (fun t ↦ ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ) =
        fun t ↦ sesqQuadForm ((H t, solOfVec hH z c₁ t), solOfVec hH z c₂ t) := rfl
    rw [heq]
    have hH_oi : AEStronglyMeasurable H (volume.restrict (Ioi 0)) :=
      hH.aeStronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
    have h1_cont : ContinuousOn (solOfVec hH z c₁) (Ioi 0) :=
      (isCanonicalSolution_solOfVec hH z c₁).1.mono Ioi_subset_Ici_self
    have h2_cont : ContinuousOn (solOfVec hH z c₂) (Ioi 0) :=
      (isCanonicalSolution_solOfVec hH z c₂).1.mono Ioi_subset_Ici_self
    have htriple : AEStronglyMeasurable
        (fun t ↦ ((H t, solOfVec hH z c₁ t), solOfVec hH z c₂ t)) (volume.restrict (Ioi 0)) :=
      (hH_oi.prodMk (h1_cont.aestronglyMeasurable measurableSet_Ioi)).prodMk
        (h2_cont.aestronglyMeasurable measurableSet_Ioi)
    exact (continuous_sesqQuadForm (d := d)).comp_aestronglyMeasurable htriple
  refine ((hc₁'.add hc₂').div_const 2).mono' hae ?_
  filter_upwards [ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hH.ae_posSemidef]
    with t hpsd
  exact norm_inner_H_le_geometric_mean hpsd _ _

private lemma tendsto_intervalIntegral_Ioi_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun N : ℝ ↦ ∫ t in (0 : ℝ)..N, g t) atTop (𝓝 (∫ t in Ioi 0, g t)) := by
  have htend : Tendsto (fun N : ℝ ↦ ∫ t in Ioi 0, (Ioc 0 N).indicator g t)
      atTop (𝓝 (∫ t in Ioi 0, g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖g t‖) ?_ ?_ hg.norm ?_
    · refine Eventually.of_forall fun N ↦ ?_
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioc
    · refine Eventually.of_forall fun N ↦ ae_of_all _ fun t ↦ ?_
      exact norm_indicator_le_norm_self g t
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with N hN
      simp [Set.indicator_of_mem (show t ∈ Ioc 0 N from ⟨ht, hN⟩)]
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  rw [intervalIntegral.integral_of_le hN,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

/-- **Existence of the boundary symplectic limit**: for any `c₁, c₂ ∈ hIntegrableSubspace hH z`,
`lim_{N → ∞} ⟪Y(N) c₁, J Y(N) c₂⟫` exists in `ℂ`. -/
theorem exists_tendsto_inner_J_solOfVec_of_isHIntegrable [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {c₁ c₂ : StateSpace d}
    (hc₁ : c₁ ∈ hIntegrableSubspace hH z) (hc₂ : c₂ ∈ hIntegrableSubspace hH z) :
    ∃ L : ℂ, Tendsto
      (fun N : ℝ ↦ ⟪solOfVec hH z c₁ N, Matrix.toEuclideanLin (J d) (solOfVec hH z c₂ N)⟫_ℂ)
      atTop (𝓝 L) := by
  let g : ℝ → ℂ := fun t ↦ ⟪solOfVec hH z c₁ t, Matrix.toEuclideanLin (H t) (solOfVec hH z c₂ t)⟫_ℂ
  have hg : IntegrableOn g (Ioi 0) := integrableOn_inner_H_solOfVec_of_isHIntegrable hH z hc₁ hc₂
  refine ⟨⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ + (z - star z) * ∫ t in Ioi 0, g t, ?_⟩
  have htend_int : Tendsto (fun N : ℝ ↦ ∫ t in (0 : ℝ)..N, g t) atTop (𝓝 (∫ t in Ioi 0, g t)) :=
    tendsto_intervalIntegral_Ioi_of_integrableOn hg
  have htend_rhs : Tendsto
      (fun N : ℝ ↦ ⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ + (z - star z) * ∫ t in (0 : ℝ)..N, g t)
      atTop (𝓝 (⟪c₁, Matrix.toEuclideanLin (J d) c₂⟫_ℂ + (z - star z) * ∫ t in Ioi 0, g t)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul htend_int)
  refine htend_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have hlag := lagrange_identity_solOfVec hH z hN c₁ c₂
  linear_combination -hlag

end SymplecticIdentity

end Papers.arxiv_2609_13208
