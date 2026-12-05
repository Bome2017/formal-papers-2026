module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24518.CorrelationMatrices
public import Papers.arxiv_2607_24518.FactorRegularVariation

/-!
# Tail Pairwise Dependence Matrix, Factor Gram Structure, and Empirical Estimators

This module formalizes the population Tail Pairwise Dependence Matrix (TPDM) over
`EuclideanSpace ℝ n`, its symmetry, entrywise non-negativity, quadratic-form identity and positive
semidefiniteness, Sibuya–Schlather asymptotic independence characterization, unit-diagonal trace and
Frobenius norm bounds, the discrete linear factor model TPDM for general $\alpha$ and the exact
Gram matrix identity $\Sigma_{A\bm{Z}} = A A^\top$ at $\alpha = 2$ with its unit-diagonal
normalized SymNMF population target, and the empirical exceedance angular measure
$\hat{\mathcal{H}}$, unnormalized empirical TPDM $\tilde{\Sigma}_{\bm{X}}$, and normalized
empirical TPDM $\hat{\Sigma}_{\bm{X}}$ with rank ceiling $\le n_{\mathrm{exc}}$ from Sections
3.3, 3.4, 3.5, 4.2,
and Appendix B of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and Roman Yokunda Enzmann, *"Low-Rank
Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization"*
(`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24518».tpdm`: population TPDM
  $(\Sigma_{\bm{X}})_{iq} = \int_{\mathbb{S}_+^{n-1}} w_i w_q \, d\mathcal{H}(\bm{w})$ on
  `Measure (EuclideanSpace ℝ n)`, with `tpdm_isSymm`, `tpdm_nonneg_of_support_nonneg`,
  `isEntrywiseNonneg_tpdm_of_support_sphere`, `tpdm_quadForm_eq_integral_sq`, `posSemidef_tpdm`,
  `tpdm_eq_zero_iff`, `tpdm_eq_zero_iff_of_support_sphere`, `tpdm_trace_eq_card_of_unitDiag`, and
  `card_le_frobeniusNormSq_tpdm_of_unitDiag`.
* `Papers.«arxiv-2607.24518».tpdm_factorAngularMeasure_apply`,
  `Papers.«arxiv-2607.24518».tpdm_factorAngularMeasure_eq_weighted_gram`,
  `Papers.«arxiv-2607.24518».tpdm_factorAngularMeasure_two`,
  `Papers.«arxiv-2607.24518».tpdm_factorAngularMeasure_diag_pos`, and
  `Papers.«arxiv-2607.24518».unitDiagNormalize_tpdm_factorAngularMeasure_two`: factor-model TPDM
  for general $\alpha$, exact Gram identity $\Sigma_{A\bm{Z}} = A A^\top$ at $\alpha = 2$, and
  exact zero-loss SymNMF recovery of $D^{-1/2} A$ for the unit-diagonal normalized population
  target.
* `Papers.«arxiv-2607.24518».exceedanceSubtype`, `Papers.«arxiv-2607.24518».exceedanceMatrix`,
  `Papers.«arxiv-2607.24518».exceedanceRow_mem_posOrthantSphere`,
  `Papers.«arxiv-2607.24518».empiricalNormalizedCountMeasure`,
  `Papers.«arxiv-2607.24518».empiricalAngularMeasure`,
  `Papers.«arxiv-2607.24518».empiricalTPDM`, and `Papers.«arxiv-2607.24518».normEmpiricalTPDM`:
  exceedance angular extraction, empirical angular measure $\hat{\mathcal{H}}_{\bm{X}} = n \hat{N}$,
  unnormalized and normalized empirical TPDMs $\tilde{\Sigma}_{\bm{X}}$ and $\hat{\Sigma}_{\bm{X}}$,
  and rank bounds $\mathrm{rank}(\hat{\Sigma}_{\bm{X}}) \le \mathrm{rank}(\tilde{\Sigma}_{\bm{X}})
  \le n_{\mathrm{exc}}$.

## Source correspondence

* Section 3.3 (`\label{tpdm}`, lines 363–403): `tpdm`, `tpdm_isSymm`,
  `tpdm_nonneg_of_support_nonneg`, `isEntrywiseNonneg_tpdm_of_support_sphere`,
  `tpdm_quadForm_eq_integral_sq`, `posSemidef_tpdm`, `tpdm_eq_zero_iff`,
  `tpdm_eq_zero_iff_of_support_sphere`, `tpdm_trace_eq_card_of_unitDiag`,
  `card_le_frobeniusNormSq_tpdm_of_unitDiag`, `tpdm_factorAngularMeasure_apply`,
  `tpdm_factorAngularMeasure_eq_weighted_gram`, `tpdm_factorAngularMeasure_two`,
  `tpdm_factorAngularMeasure_diag_pos`, `unitDiagNormalize_tpdm_factorAngularMeasure_two`.
* Section 3.4 (`\label{estimation}`, lines 404–427): `exceedanceSubtype`, `exceedanceMatrix`,
  `exceedanceRow_mem_posOrthantSphere`, `empiricalNormalizedCountMeasure`,
  `empiricalAngularMeasure`, `empiricalAngularMeasure_eq_card_smul`,
  `empiricalAngularMeasure_support_sphere`, `empiricalTPDM`, `tpdm_empiricalAngularMeasure`,
  `empiricalTPDM_isSymm`, `isEntrywiseNonneg_empiricalTPDM`, `posSemidef_empiricalTPDM`,
  `empiricalTPDM_trace`, `empiricalTPDM_rank_le`, `normEmpiricalTPDM`,
  `normEmpiricalTPDM_isSymm`, `isEntrywiseNonneg_normEmpiricalTPDM`,
  `posSemidef_normEmpiricalTPDM`, `normEmpiricalTPDM_diag`, `normEmpiricalTPDM_trace`,
  `normEmpiricalTPDM_rank_le`, `normEmpiricalTPDM_rank_eq_empiricalTPDM`.
* Section 3.5 (`\label{decompositions}`, lines 429–432), Section 4.2 (`\label{snmf:spectral}`,
  lines 534–536), and Appendix B (`\label{app:matrices}`, lines 1190–1192):
  `unitDiagNormalize_tpdm_factorAngularMeasure_two`, `empiricalTPDM_rank_le`,
  `normEmpiricalTPDM_rank_le`, `normEmpiricalTPDM_rank_eq_empiricalTPDM`.
-/

public section

namespace Papers.arxiv_2607_24518

open Filter Function Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

/-! ## 1. Population TPDM on `EuclideanSpace ℝ n` -/

/-- Population Tail Pairwise Dependence Matrix (TPDM)
$\Sigma_{\bm{X}} = \bigl(\int_{\mathbb{S}_+^{n-1}} w_i w_q \, d\mathcal{H}(\bm{w})\bigr)_{i,q}$
associated with an angular measure $\mathcal{H}$ on `EuclideanSpace ℝ n`. -/
noncomputable def tpdm {n : Type*} (H : Measure (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  Matrix.of fun i q ↦ ∫ w, w i * w q ∂H

/-- Definitional formula for `tpdm`. -/
theorem tpdm_def {n : Type*} (H : Measure (EuclideanSpace ℝ n)) :
    tpdm H = Matrix.of fun i q ↦ ∫ w, w i * w q ∂H := by
  rfl

/-- Pointwise entry formula for `tpdm`. -/
@[simp, grind =]
theorem tpdm_apply {n : Type*} (H : Measure (EuclideanSpace ℝ n)) (i q : n) :
    tpdm H i q = ∫ w, w i * w q ∂H := by
  rfl

/-- Symmetry of the population TPDM: $(\Sigma_{\bm{X}})_{iq} = (\Sigma_{\bm{X}})_{qi}$. -/
theorem tpdm_isSymm {n : Type*} (H : Measure (EuclideanSpace ℝ n)) :
    (tpdm H).IsSymm := by
  ext i q
  simp only [Matrix.transpose_apply, tpdm_apply]
  congr 1
  ext w
  ring

/-- Entrywise non-negativity of the TPDM when the angular measure $\mathcal{H}$ is concentrated on
the non-negative orthant $\mathbb{R}_+^n$. -/
theorem tpdm_nonneg_of_support_nonneg {n : Type*} {H : Measure (EuclideanSpace ℝ n)}
    (hH : H {w | ¬ ∀ r, 0 ≤ w r} = 0) (i q : n) :
    0 ≤ tpdm H i q := by
  rw [tpdm_apply]
  apply integral_nonneg_of_ae
  filter_upwards [ae_iff.mpr hH] with w hw
  exact mul_nonneg (hw i) (hw q)

/-- Entrywise non-negativity of `tpdm H` whenever $\mathcal{H}$ is concentrated on the
positive-orthant unit sphere $\mathbb{S}_+^{n-1}$. -/
theorem isEntrywiseNonneg_tpdm_of_support_sphere {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} (hH : H (posOrthantSphere n)ᶜ = 0) :
    (tpdm H).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i q
  refine tpdm_nonneg_of_support_nonneg (measure_mono_null ?_ hH) i q
  intro w hw hmem
  exact hw (mem_posOrthantSphere_iff.mp hmem).1

/-- Quadratic form identity $\bm{v}^\top \Sigma_{\bm{X}} \bm{v} =
\int (\sum_i v_i w_i)^2 \, d\mathcal{H}(\bm{w})$ for the TPDM. -/
theorem tpdm_quadForm_eq_integral_sq {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)}
    (h_int : ∀ i q, Integrable (fun w : EuclideanSpace ℝ n ↦ w i * w q) H) (v : n → ℝ) :
    v ⬝ᵥ (tpdm H *ᵥ v) = ∫ w, (∑ i, v i * w i) ^ 2 ∂H := by
  have h_sq : (fun w : EuclideanSpace ℝ n ↦ (∑ i, v i * w i) ^ 2) =
      fun w : EuclideanSpace ℝ n ↦ ∑ i, ∑ q, (v i * v q) * (w i * w q) := by
    ext w
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [h_sq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun q _ ↦ (h_int i q).const_mul (v i * v q)]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ (h_int i q).const_mul (v i * v q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, tpdm_apply]
  ring

/-- Positive semidefiniteness of `tpdm H` from coordinate-product integrability. -/
theorem posSemidef_tpdm_of_integrable {n : Type*} [Finite n]
    {H : Measure (EuclideanSpace ℝ n)}
    (h_int : ∀ i q, Integrable (fun w : EuclideanSpace ℝ n ↦ w i * w q) H) :
    (tpdm H).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (tpdm_isSymm H)) fun v ↦ ?_
  rw [star_trivial, tpdm_quadForm_eq_integral_sq h_int v]
  exact integral_nonneg fun w ↦ sq_nonneg _

/-- Positive semidefiniteness of `tpdm H` for any finite measure concentrated on the
positive-orthant unit sphere $\mathbb{S}_+^{n-1}$. -/
theorem posSemidef_tpdm {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) :
    (tpdm H).PosSemidef :=
  posSemidef_tpdm_of_integrable (integrable_coord_mul_posOrthantSphere hH)

/-- Sibuya–Schlather asymptotic independence characterization: when $\mathcal{H}$ is concentrated
on $\mathbb{R}_+^n$ and $w \mapsto w_i w_q$ is $\mathcal{H}$-integrable,
$(\Sigma_{\bm{X}})_{iq} = 0$ if and only if
$\mathcal{H}(\{\bm{w} : w_i > 0 \land w_q > 0\}) = 0$. -/
theorem tpdm_eq_zero_iff {n : Type*} {H : Measure (EuclideanSpace ℝ n)}
    (hH : H {w | ¬ ∀ r, 0 ≤ w r} = 0) {i q : n}
    (h_int : Integrable (fun w : EuclideanSpace ℝ n ↦ w i * w q) H) :
    tpdm H i q = 0 ↔ H {w | 0 < w i ∧ 0 < w q} = 0 := by
  rw [tpdm_apply]
  have hae_nonneg : 0 ≤ᵐ[H] fun w : EuclideanSpace ℝ n ↦ w i * w q := by
    filter_upwards [ae_iff.mpr hH] with w hw
    exact mul_nonneg (hw i) (hw q)
  rw [integral_eq_zero_iff_of_nonneg_ae hae_nonneg h_int]
  have hae_zero_iff :
      ((fun w : EuclideanSpace ℝ n ↦ w i * w q) =ᵐ[H] (0 : EuclideanSpace ℝ n → ℝ)) ↔
        H {w : EuclideanSpace ℝ n | w i * w q ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    rfl
  rw [hae_zero_iff]
  constructor
  · intro h_ne_zero
    refine measure_mono_null (fun w hw ↦ ?_) h_ne_zero
    exact ne_of_gt (mul_pos hw.1 hw.2)
  · intro h_pos_zero
    have h_sub : {w : EuclideanSpace ℝ n | w i * w q ≠ 0} ⊆
        {w : EuclideanSpace ℝ n | ¬ ∀ r, 0 ≤ w r} ∪
          {w : EuclideanSpace ℝ n | 0 < w i ∧ 0 < w q} := by
      intro w hw
      by_cases h_orth : ∀ r, 0 ≤ w r
      · right
        have h_ne : w i ≠ 0 ∧ w q ≠ 0 := mul_ne_zero_iff.mp hw
        exact ⟨lt_of_le_of_ne (h_orth i) h_ne.1.symm, lt_of_le_of_ne (h_orth q) h_ne.2.symm⟩
      · exact Or.inl h_orth
    exact measure_mono_null h_sub (measure_union_null hH h_pos_zero)

/-- Asymptotic independence characterization on $\mathbb{S}_+^{n-1}$: for any finite measure
$\mathcal{H}$ concentrated on $\mathbb{S}_+^{n-1}$, $(\Sigma_{\bm{X}})_{iq} = 0$ if and only if
$\mathcal{H}(\{\bm{w} : w_i > 0 \land w_q > 0\}) = 0$. -/
theorem tpdm_eq_zero_iff_of_support_sphere {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) (i q : n) :
    tpdm H i q = 0 ↔ H {w | 0 < w i ∧ 0 < w q} = 0 := by
  refine tpdm_eq_zero_iff (measure_mono_null ?_ hH) (integrable_coord_mul_posOrthantSphere hH i q)
  intro w hw hmem
  exact hw (mem_posOrthantSphere_iff.mp hmem).1

/-- A unit-diagonal TPDM has trace equal to the dimension $n$. -/
theorem tpdm_trace_eq_card_of_unitDiag {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} (hdiag : ∀ i : n, tpdm H i i = 1) :
    (tpdm H).trace = (Fintype.card n : ℝ) :=
  trace_eq_card_of_unit_diag (tpdm H) hdiag

/-- For any unit-diagonal TPDM, the squared Frobenius norm dominates the dimension $n$:
$n \le \|\Sigma_{\bm{X}}\|_F^2$. -/
theorem card_le_frobeniusNormSq_tpdm_of_unitDiag {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} (hdiag : ∀ i : n, tpdm H i i = 1) :
    (Fintype.card n : ℝ) ≤ ‖tpdm H‖ ^ 2 :=
  card_le_frobeniusNormSq_of_unit_diag (tpdm H) hdiag

/-! ## 2. Factor Model TPDM and Exact Pareto(2) Gram Factorization -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i₀ t hi₀ ih => simp [Finset.sum_insert hi₀, ih]

private theorem integrable_finset_sum_smul_dirac {n ι : Type*}
    [MeasurableSingletonClass (EuclideanSpace ℝ n)]
    (s : Finset ι) (c : ι → ℝ) (u : ι → EuclideanSpace ℝ n) (f : EuclideanSpace ℝ n → ℝ) :
    Integrable f (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (u j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j₀ t hj₀ ih =>
    rw [Finset.sum_insert hj₀]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private theorem integral_finset_sum_smul_dirac {n ι : Type*}
    [MeasurableSingletonClass (EuclideanSpace ℝ n)]
    (s : Finset ι) {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (u : ι → EuclideanSpace ℝ n) (f : EuclideanSpace ℝ n → ℝ) :
    ∫ w, f w ∂(∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (u j)) =
      ∑ j ∈ s, c j * f (u j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j₀ t hj₀ ih =>
    have hc_j₀ : 0 ≤ c j₀ := hc j₀ (Finset.mem_insert_self j₀ t)
    have hc_t : ∀ j ∈ t, 0 ≤ c j := fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    have h_int_left :
        Integrable f (ENNReal.ofReal (c j₀) • Measure.dirac (u j₀)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h_int_right :
        Integrable f (∑ j ∈ t, ENNReal.ofReal (c j) • Measure.dirac (u j)) :=
      integrable_finset_sum_smul_dirac t c u f
    rw [integral_add_measure h_int_left h_int_right, ih hc_t, integral_smul_measure,
      ENNReal.toReal_ofReal hc_j₀, integral_dirac, smul_eq_mul]

/-- The discrete factor-model angular measure `factorAngularMeasure A α` is concentrated on
$\mathbb{S}_+^{n-1}$ whenever $A \ge 0$ has no zero columns. -/
theorem factorAngularMeasure_support_sphere {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n k ℝ} (hA_nn : A.IsEntrywiseNonneg) (hA_col : ∀ j, ∃ i, 0 < A i j)
    (α : ℝ) :
    (factorAngularMeasure A α) (posOrthantSphere n)ᶜ = 0 := by
  rw [factorAngularMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨i₀, hi₀⟩ := hA_col j
  have hcol_ne : factorColLp A j ≠ 0 := fun h0 ↦ by
    have hzero : factorColLp A j i₀ = 0 := by rw [h0]; simp
    rw [factorColLp_apply] at hzero
    exact hi₀.ne' hzero
  have hnorm_pos : 0 < ‖factorColLp A j‖ := norm_pos_iff.mpr hcol_ne
  have hmem : ‖factorColLp A j‖⁻¹ • factorColLp A j ∈ posOrthantSphere n := by
    refine mem_posOrthantSphere_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, factorColLp_apply]
      exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hA_nn.apply i j)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_posOrthantSphere n).compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), smul_zero]

/-- General-$\alpha$ TPDM entry formula for the linear factor model $A \bm{Z}$:
$(\Sigma_{A\bm{Z}})_{iq} = \sum_{j=1}^k \|\bm{a}_j\|_2^\alpha
(a_{ij} / \|\bm{a}_j\|_2)(a_{qj} / \|\bm{a}_j\|_2)$. -/
theorem tpdm_factorAngularMeasure_apply {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) (α : ℝ) (i q : n) :
    tpdm (factorAngularMeasure A α) i q =
      ∑ j : k, ‖factorColLp A j‖ ^ α *
        (A i j / ‖factorColLp A j‖) * (A q j / ‖factorColLp A j‖) := by
  rw [tpdm_apply, factorAngularMeasure_def]
  have hc_nn : ∀ j ∈ (Finset.univ : Finset k), 0 ≤ ‖factorColLp A j‖ ^ α :=
    fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) α
  rw [integral_finset_sum_smul_dirac Finset.univ hc_nn
    (fun j ↦ ‖factorColLp A j‖⁻¹ • factorColLp A j) (fun w ↦ w i * w q)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, factorColLp_apply, inv_mul_eq_div]
  ring

/-- Column-weighted Gram representation of the linear factor model TPDM for general $\alpha$:
$(\Sigma_{A\bm{Z}})_{iq} = \sum_{j=1}^k \|\bm{a}_j\|_2^{\alpha - 2} a_{ij} a_{qj}$
whenever all columns of $A$ are nonzero. -/
theorem tpdm_factorAngularMeasure_eq_weighted_gram {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n k ℝ} (hA_ne : ∀ j, factorColLp A j ≠ 0) (α : ℝ) (i q : n) :
    tpdm (factorAngularMeasure A α) i q =
      ∑ j : k, ‖factorColLp A j‖ ^ (α - 2) * A i j * A q j := by
  rw [tpdm_factorAngularMeasure_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm_pos : 0 < ‖factorColLp A j‖ := norm_pos_iff.mpr (hA_ne j)
  rw [Real.rpow_sub hnorm_pos, Real.rpow_two]
  have hnorm_ne : ‖factorColLp A j‖ ≠ 0 := hnorm_pos.ne'
  field_simp [hnorm_ne]

/-- Column-weighted Gram representation under the positive-column hypothesis
$\forall j, \exists i, a_{ij} > 0$. -/
theorem tpdm_factorAngularMeasure_eq_weighted_gram_of_col_pos {n k : Type*}
    [Fintype n] [Fintype k] {A : Matrix n k ℝ} (hA_pos : ∀ j, ∃ i, 0 < A i j)
    (α : ℝ) (i q : n) :
    tpdm (factorAngularMeasure A α) i q =
      ∑ j : k, ‖factorColLp A j‖ ^ (α - 2) * A i j * A q j := by
  refine tpdm_factorAngularMeasure_eq_weighted_gram (fun j h0 ↦ ?_) α i q
  obtain ⟨i, hi⟩ := hA_pos j
  have hzero : factorColLp A j i = 0 := by rw [h0]; simp
  rw [factorColLp_apply] at hzero
  exact hi.ne' hzero

/-- Exact structural Gram matrix identity $\Sigma_{A\bm{Z}} = A A^\top$ for the linear factor
model under Pareto($2$) tail index $\alpha = 2$. -/
theorem tpdm_factorAngularMeasure_two {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) :
    tpdm (factorAngularMeasure A 2) = A * Aᵀ := by
  ext i q
  rw [tpdm_factorAngularMeasure_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases h0 : ‖factorColLp A j‖ = 0
  · have hcol : factorColLp A j = 0 := norm_eq_zero.mp h0
    have hi : A i j = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ n ↦ v i) hcol
      simpa [factorColLp_apply] using h
    have hq : A q j = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ n ↦ v q) hcol
      simpa [factorColLp_apply] using h
    simp [hi, hq]
  · rw [Real.rpow_two]
    field_simp [h0]

/-- Strictly positive diagonal entries of the factor-model TPDM whenever every row of $A$ has a
strictly positive entry. -/
theorem tpdm_factorAngularMeasure_diag_pos {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n k ℝ} (hA_row : ∀ i, ∃ j, 0 < A i j) (α : ℝ) (i : n) :
    0 < tpdm (factorAngularMeasure A α) i i := by
  rw [tpdm_factorAngularMeasure_apply]
  obtain ⟨j₀, hj₀⟩ := hA_row i
  have hcol_ne : factorColLp A j₀ ≠ 0 := fun h0 ↦ by
    have h : factorColLp A j₀ i = 0 := by rw [h0]; simp
    rw [factorColLp_apply] at h
    exact hj₀.ne' h
  have hnorm_pos : 0 < ‖factorColLp A j₀‖ := norm_pos_iff.mpr hcol_ne
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hsq : ‖factorColLp A j‖ ^ α * (A i j / ‖factorColLp A j‖) *
        (A i j / ‖factorColLp A j‖) =
        ‖factorColLp A j‖ ^ α * (A i j / ‖factorColLp A j‖) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) α) (sq_nonneg _)
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos hnorm_pos α) (div_pos hj₀ hnorm_pos))
      (div_pos hj₀ hnorm_pos)

/-- Normalized population target `unitDiagNormalize (tpdm (factorAngularMeasure A 2))` of the
Pareto($2$) linear factor model: equals `unitDiagNormalize (A * Aᵀ)`, is symmetric, entrywise
non-negative, positive semidefinite, unit-diagonal, has trace $|n|$, rank at most $k$, and admits
the exact non-negative SymNMF factorization $H = D^{-1/2} A$ with $D_{ii} = (A A^\top)_{ii}$. -/
theorem unitDiagNormalize_tpdm_factorAngularMeasure_two {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n]
    {A : Matrix n k ℝ} (hA_nn : A.IsEntrywiseNonneg) (hA_row : ∀ i, ∃ j, 0 < A i j) :
    unitDiagNormalize (tpdm (factorAngularMeasure A 2)) = unitDiagNormalize (A * Aᵀ) ∧
    (unitDiagNormalize (tpdm (factorAngularMeasure A 2))).IsSymm ∧
    (unitDiagNormalize (tpdm (factorAngularMeasure A 2))).IsEntrywiseNonneg ∧
    (unitDiagNormalize (tpdm (factorAngularMeasure A 2))).PosSemidef ∧
    (∀ i, unitDiagNormalize (tpdm (factorAngularMeasure A 2)) i i = 1) ∧
    (unitDiagNormalize (tpdm (factorAngularMeasure A 2))).trace = (Fintype.card n : ℝ) ∧
    (unitDiagNormalize (tpdm (factorAngularMeasure A 2))).rank ≤ Fintype.card k ∧
    (Matrix.diagonal (fun i ↦ (Real.sqrt ((A * Aᵀ) i i))⁻¹) * A).IsEntrywiseNonneg ∧
    symnmfLoss (unitDiagNormalize (tpdm (factorAngularMeasure A 2)))
      (Matrix.diagonal (fun i ↦ (Real.sqrt ((A * Aᵀ) i i))⁻¹) * A) = 0 := by
  let S := unitDiagNormalize (tpdm (factorAngularMeasure A 2))
  let D : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt ((A * Aᵀ) i i))⁻¹)
  let H : Matrix n k ℝ := D * A
  have hgram : tpdm (factorAngularMeasure A 2) = A * Aᵀ :=
    tpdm_factorAngularMeasure_two A
  have heq : S = unitDiagNormalize (A * Aᵀ) := by
    dsimp [S]
    rw [hgram]
  have hdiag_pos : ∀ i, 0 < (A * Aᵀ) i i := fun i ↦ by
    rw [← hgram]
    exact tpdm_factorAngularMeasure_diag_pos hA_row 2 i
  have hsymm_AA : (A * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm : S.IsSymm := heq ▸ unitDiagNormalize_isSymm hsymm_AA
  have hnn_AA : (A * Aᵀ).IsEntrywiseNonneg := hA_nn.mul hA_nn.transpose
  have hnn : S.IsEntrywiseNonneg := heq ▸ isEntrywiseNonneg_unitDiagNormalize hnn_AA
  have hpsd_AA : (A * Aᵀ).PosSemidef := by
    rw [← hgram]
    refine posSemidef_tpdm_of_integrable fun i q ↦ ?_
    rw [factorAngularMeasure_def]
    exact integrable_finset_sum_smul_dirac Finset.univ _ _ _
  have hpsd : S.PosSemidef := heq ▸ posSemidef_unitDiagNormalize hpsd_AA
  have hdiag : ∀ i, S i i = 1 := fun i ↦ by
    rw [heq]
    exact unitDiagNormalize_diag (hdiag_pos i)
  have htrace : S.trace = (Fintype.card n : ℝ) := by
    rw [heq]
    exact unitDiagNormalize_trace hdiag_pos
  have hrank : S.rank ≤ Fintype.card k := by
    rw [heq]
    exact (rank_unitDiagNormalize_le _).trans
      ((Matrix.rank_mul_le_left A Aᵀ).trans (Matrix.rank_le_card_width A))
  have hH_nn : H.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    dsimp [H, D]
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hA_nn.apply i j)
  have hH_gram : H * Hᵀ = S := by
    rw [heq, unitDiagNormalize_eq_diagonal_mul]
    dsimp [H, D]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  have hloss : symnmfLoss S H = 0 := (symnmfLoss_eq_zero_iff S H).mpr hH_gram.symm
  exact ⟨heq, hsymm, hnn, hpsd, hdiag, htrace, hrank, hH_nn, hloss⟩

/-! ## 3. Empirical Angular Measure and Empirical TPDM -/

/-- Exceedance index subtype $\{t \in s : \|\bm{x}_t\|_2 > r_0\}$ selecting observations above a
radial threshold $r_0$. -/
abbrev exceedanceSubtype {s n : Type*} [Fintype n]
    (x : s → EuclideanSpace ℝ n) (r₀ : ℝ) : Type _ :=
  {t : s // r₀ < ‖x t‖}

/-- Matrix $\Omega \in \mathbb{R}^{n_{\mathrm{exc}} \times n}$ whose rows are the angular vectors
$\bm{w}_t = \bm{x}_t / \|\bm{x}_t\|_2$ of all exceedance observations $r_t > r_0$. -/
noncomputable def exceedanceMatrix {s n : Type*} [Fintype n]
    (x : s → EuclideanSpace ℝ n) (r₀ : ℝ) :
    Matrix (exceedanceSubtype x r₀) n ℝ :=
  Matrix.of fun t i ↦ (‖x t.1‖⁻¹ • x t.1) i

/-- Definitional formula for `exceedanceMatrix`. -/
theorem exceedanceMatrix_def {s n : Type*} [Fintype n]
    (x : s → EuclideanSpace ℝ n) (r₀ : ℝ) :
    exceedanceMatrix x r₀ = Matrix.of fun t i ↦ (‖x t.1‖⁻¹ • x t.1) i := by
  rfl

/-- Pointwise entry formula for `exceedanceMatrix`. -/
@[simp, grind =]
theorem exceedanceMatrix_apply {s n : Type*} [Fintype n]
    (x : s → EuclideanSpace ℝ n) (r₀ : ℝ) (t : exceedanceSubtype x r₀) (i : n) :
    exceedanceMatrix x r₀ t i = (‖x t.1‖⁻¹ • x t.1) i := by
  rfl

/-- Every row of `exceedanceMatrix x r₀` lies on the positive-orthant unit sphere
$\mathbb{S}_+^{n-1}$ when sample observations are coordinatewise non-negative and $r_0 \ge 0$. -/
theorem exceedanceRow_mem_posOrthantSphere {s n : Type*} [Fintype n]
    {x : s → EuclideanSpace ℝ n} (hx : ∀ t i, 0 ≤ x t i) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (t : exceedanceSubtype x r₀) :
    WithLp.toLp 2 (exceedanceMatrix x r₀ t) ∈ posOrthantSphere n := by
  have hr_pos : 0 < ‖x t.1‖ := lt_of_le_of_lt hr₀ t.2
  have hvec : WithLp.toLp 2 (exceedanceMatrix x r₀ t) = ‖x t.1‖⁻¹ • x t.1 := by
    ext i
    rfl
  rw [hvec, mem_posOrthantSphere_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr_pos.le) (hx t.1 i)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']

/-- Normalized empirical exceedance probability measure
$\hat{N}_{\bm{X}} = \frac{1}{n_{\mathrm{exc}}} \sum_{t=1}^{n_{\mathrm{exc}}} \delta_{\bm{w}_t}$
formed from the $n_{\mathrm{exc}} \times n$ matrix $\Omega$ of exceedance angular rows. -/
noncomputable def empiricalNormalizedCountMeasure {m n : Type*} [Fintype m]
    (Ω : Matrix m n ℝ) : Measure (EuclideanSpace ℝ n) :=
  ∑ t : m, ENNReal.ofReal ((Fintype.card m : ℝ)⁻¹) • Measure.dirac (WithLp.toLp 2 (Ω t))

/-- Definitional formula for `empiricalNormalizedCountMeasure`. -/
theorem empiricalNormalizedCountMeasure_def {m n : Type*} [Fintype m] (Ω : Matrix m n ℝ) :
    empiricalNormalizedCountMeasure Ω =
      ∑ t : m, ENNReal.ofReal ((Fintype.card m : ℝ)⁻¹) • Measure.dirac (WithLp.toLp 2 (Ω t)) := by
  rfl

/-- When $m$ is nonempty, `empiricalNormalizedCountMeasure Ω` has total mass $1$. -/
theorem empiricalNormalizedCountMeasure_univ_real {m n : Type*} [Fintype m] [Nonempty m]
    (Ω : Matrix m n ℝ) :
    (empiricalNormalizedCountMeasure Ω).real univ = 1 := by
  have hm_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Measure.real, empiricalNormalizedCountMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_inv_cancel₀ hm_ne

/-- Empirical angular measure
$\hat{\mathcal{H}}_{\bm{X}} = \frac{n}{n_{\mathrm{exc}}} \sum_{t=1}^{n_{\mathrm{exc}}}
\delta_{\bm{w}_t}$ on `EuclideanSpace ℝ n`. -/
noncomputable def empiricalAngularMeasure {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) : Measure (EuclideanSpace ℝ n) :=
  ∑ t : m,
    ENNReal.ofReal ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) •
      Measure.dirac (WithLp.toLp 2 (Ω t))

/-- Definitional formula for `empiricalAngularMeasure`. -/
theorem empiricalAngularMeasure_def {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    empiricalAngularMeasure Ω =
      ∑ t : m,
        ENNReal.ofReal ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) •
          Measure.dirac (WithLp.toLp 2 (Ω t)) := by
  rfl

/-- Exact scaling relation $\hat{\mathcal{H}}_{\bm{X}} = n \hat{N}_{\bm{X}}$ between the
empirical angular measure and the normalized empirical exceedance count measure. -/
theorem empiricalAngularMeasure_eq_card_smul {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) :
    empiricalAngularMeasure Ω =
      ENNReal.ofReal (Fintype.card n : ℝ) • empiricalNormalizedCountMeasure Ω := by
  rw [empiricalAngularMeasure_def, empiricalNormalizedCountMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

/-- When every angular row of $\Omega$ lies in $\mathbb{S}_+^{n-1}$, the empirical angular measure
$\hat{\mathcal{H}}_{\bm{X}}$ is concentrated on $\mathbb{S}_+^{n-1}$. -/
theorem empiricalAngularMeasure_support_sphere {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (hΩ : ∀ t, WithLp.toLp 2 (Ω t) ∈ posOrthantSphere n) :
    empiricalAngularMeasure Ω (posOrthantSphere n)ᶜ = 0 := by
  rw [empiricalAngularMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_posOrthantSphere n).compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hΩ t)), smul_zero]

/-- Unnormalized empirical TPDM estimator
$\tilde{\Sigma}_{\bm{X}} = \frac{n}{n_{\mathrm{exc}}} \Omega^\top \Omega$. -/
noncomputable def empiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) : Matrix n n ℝ :=
  ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) • (Ωᵀ * Ω)

/-- Definitional formula for `empiricalTPDM`. -/
theorem empiricalTPDM_def {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    empiricalTPDM Ω = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) • (Ωᵀ * Ω) := by
  rfl

/-- Pointwise entry formula for `empiricalTPDM`. -/
@[simp, grind =]
theorem empiricalTPDM_apply {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) (i q : n) :
    empiricalTPDM Ω i q =
      ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * ∑ t : m, Ω t i * Ω t q := by
  simp [empiricalTPDM_def, Matrix.mul_apply]

/-- The TPDM of the empirical angular measure $\hat{\mathcal{H}}_{\bm{X}}$ coincides with the
unnormalized empirical exceedance Gram matrix
$\tilde{\Sigma}_{\bm{X}} = (n / n_{\mathrm{exc}}) \Omega^\top \Omega$. -/
theorem tpdm_empiricalAngularMeasure {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) :
    tpdm (empiricalAngularMeasure Ω) = empiricalTPDM Ω := by
  ext i q
  rw [tpdm_apply, empiricalAngularMeasure_def, empiricalTPDM_apply]
  have hc_nn : ∀ _ ∈ (Finset.univ : Finset m),
      0 ≤ (Fintype.card n : ℝ) / (Fintype.card m : ℝ) :=
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [integral_finset_sum_smul_dirac Finset.univ hc_nn
    (fun t ↦ WithLp.toLp 2 (Ω t)) (fun w ↦ w i * w q), ← Finset.mul_sum]

/-- Symmetry of the unnormalized empirical TPDM $\tilde{\Sigma}_{\bm{X}}$. -/
theorem empiricalTPDM_isSymm {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (empiricalTPDM Ω).IsSymm := by
  rw [← tpdm_empiricalAngularMeasure]
  exact tpdm_isSymm _

/-- Entrywise non-negativity of $\tilde{\Sigma}_{\bm{X}}$ when $\Omega \ge 0$. -/
theorem isEntrywiseNonneg_empiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (hΩ : Ω.IsEntrywiseNonneg) :
    (empiricalTPDM Ω).IsEntrywiseNonneg := by
  rw [empiricalTPDM_def]
  exact (hΩ.transpose.mul hΩ).smul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Positive semidefiniteness of the unnormalized empirical TPDM $\tilde{\Sigma}_{\bm{X}}$. -/
theorem posSemidef_empiricalTPDM {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (empiricalTPDM Ω).PosSemidef := by
  rw [← tpdm_empiricalAngularMeasure]
  refine posSemidef_tpdm_of_integrable fun i q ↦ ?_
  rw [empiricalAngularMeasure_def]
  exact integrable_finset_sum_smul_dirac Finset.univ _ _ _

/-- When the rows of $\Omega$ have unit Euclidean norm ($\sum_i \Omega_{ti}^2 = 1$) and $m$ is
nonempty, the trace of the empirical TPDM $\tilde{\Sigma}_{\bm{X}}$ equals $n$. -/
theorem empiricalTPDM_trace {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    {Ω : Matrix m n ℝ} (hΩ : ∀ t, ∑ i : n, (Ω t i) ^ 2 = 1) :
    (empiricalTPDM Ω).trace = (Fintype.card n : ℝ) := by
  have hm_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, empiricalTPDM_apply, ← Finset.mul_sum]
  have h_sum : (∑ i : n, ∑ t : m, Ω t i * Ω t i) = (Fintype.card m : ℝ) := by
    rw [Finset.sum_comm]
    have h_row : ∀ t : m, (∑ i : n, Ω t i * Ω t i) = 1 := by
      intro t
      simpa [sq] using hΩ t
    simp [h_row]
  rw [h_sum, div_mul_cancel₀ _ hm_ne]

/-- Rank bound for the unnormalized empirical TPDM:
$\mathrm{rank}(\tilde{\Sigma}_{\bm{X}}) \le n_{\mathrm{exc}}$. -/
theorem empiricalTPDM_rank_le {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (empiricalTPDM Ω).rank ≤ Fintype.card m := by
  rw [empiricalTPDM_def, ← Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Characterization of strictly positive diagonal entries of `empiricalTPDM Ω`. -/
theorem empiricalTPDM_diag_pos_iff {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) (i : n) :
    0 < empiricalTPDM Ω i i ↔ ∃ t : m, Ω t i ≠ 0 := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have h0 : empiricalTPDM Ω i i = 0 := by simp [empiricalTPDM_apply, h]
    exact hpos.ne' h0
  · rintro ⟨t₀, ht₀⟩
    have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos m _ ⟨t₀⟩)
    have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos n _ ⟨i⟩)
    rw [empiricalTPDM_apply]
    refine mul_pos (div_pos hn_pos hm_pos) ?_
    exact Finset.sum_pos' (fun t _ ↦ mul_self_nonneg (Ω t i))
      ⟨t₀, Finset.mem_univ t₀, mul_self_pos.mpr ht₀⟩

/-- Unit-diagonal normalized empirical TPDM
$\hat{\Sigma}_{\bm{X}} = D^{-1/2} \tilde{\Sigma}_{\bm{X}} D^{-1/2}$ with
$D_{ii} = (\tilde{\Sigma}_{\bm{X}})_{ii}$. -/
noncomputable def normEmpiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) : Matrix n n ℝ :=
  unitDiagNormalize (empiricalTPDM Ω)

/-- Definitional formula for `normEmpiricalTPDM`. -/
theorem normEmpiricalTPDM_def {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    normEmpiricalTPDM Ω = unitDiagNormalize (empiricalTPDM Ω) := by
  rfl

/-- Pointwise entry formula for `normEmpiricalTPDM`. -/
@[simp, grind =]
theorem normEmpiricalTPDM_apply {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Matrix m n ℝ) (i j : n) :
    normEmpiricalTPDM Ω i j =
      empiricalTPDM Ω i j /
        (Real.sqrt (empiricalTPDM Ω i i) * Real.sqrt (empiricalTPDM Ω j j)) := by
  rw [normEmpiricalTPDM_def, unitDiagNormalize_apply]

/-- Symmetry of the normalized empirical TPDM $\hat{\Sigma}_{\bm{X}}$. -/
theorem normEmpiricalTPDM_isSymm {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (normEmpiricalTPDM Ω).IsSymm := by
  rw [normEmpiricalTPDM_def]
  exact unitDiagNormalize_isSymm (empiricalTPDM_isSymm Ω)

/-- Entrywise non-negativity of the normalized empirical TPDM $\hat{\Sigma}_{\bm{X}}$ whenever
$\Omega \ge 0$. -/
theorem isEntrywiseNonneg_normEmpiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (hΩ : Ω.IsEntrywiseNonneg) :
    (normEmpiricalTPDM Ω).IsEntrywiseNonneg := by
  rw [normEmpiricalTPDM_def]
  exact isEntrywiseNonneg_unitDiagNormalize (isEntrywiseNonneg_empiricalTPDM hΩ)

/-- Positive semidefiniteness of the normalized empirical TPDM $\hat{\Sigma}_{\bm{X}}$. -/
theorem posSemidef_normEmpiricalTPDM {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (normEmpiricalTPDM Ω).PosSemidef := by
  rw [normEmpiricalTPDM_def]
  exact posSemidef_unitDiagNormalize (posSemidef_empiricalTPDM Ω)

/-- When $(\tilde{\Sigma}_{\bm{X}})_{ii} > 0$, the $i$-th diagonal entry of
$\hat{\Sigma}_{\bm{X}}$ equals $1$. -/
theorem normEmpiricalTPDM_diag {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} {i : n} (h : 0 < empiricalTPDM Ω i i) :
    normEmpiricalTPDM Ω i i = 1 := by
  rw [normEmpiricalTPDM_def]
  exact unitDiagNormalize_diag h

/-- When all diagonal entries of $\tilde{\Sigma}_{\bm{X}}$ are strictly positive, the trace of
$\hat{\Sigma}_{\bm{X}}$ equals $|n|$. -/
theorem normEmpiricalTPDM_trace {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (h : ∀ i : n, 0 < empiricalTPDM Ω i i) :
    (normEmpiricalTPDM Ω).trace = (Fintype.card n : ℝ) := by
  rw [normEmpiricalTPDM_def]
  exact unitDiagNormalize_trace h

/-- When all diagonal entries of $\tilde{\Sigma}_{\bm{X}}$ are strictly positive, the squared
Frobenius norm of $\hat{\Sigma}_{\bm{X}}$ satisfies $|n| \le \|\hat{\Sigma}_{\bm{X}}\|_F^2$. -/
theorem card_le_frobeniusNormSq_normEmpiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (h : ∀ i : n, 0 < empiricalTPDM Ω i i) :
    (Fintype.card n : ℝ) ≤ ‖normEmpiricalTPDM Ω‖ ^ 2 := by
  rw [normEmpiricalTPDM_def]
  exact card_le_frobeniusNormSq_unitDiagNormalize h

/-- Unconditional rank ceiling for the normalized empirical TPDM:
$\mathrm{rank}(\hat{\Sigma}_{\bm{X}}) \le n_{\mathrm{exc}}$, with no diagonal-positivity
assumption required. -/
theorem normEmpiricalTPDM_rank_le {m n : Type*} [Fintype m] [Fintype n] (Ω : Matrix m n ℝ) :
    (normEmpiricalTPDM Ω).rank ≤ Fintype.card m := by
  rw [normEmpiricalTPDM_def]
  exact (rank_unitDiagNormalize_le _).trans (empiricalTPDM_rank_le Ω)

/-- Rank preservation for the normalized empirical TPDM: when every diagonal entry of
$\tilde{\Sigma}_{\bm{X}}$ is strictly positive,
$\mathrm{rank}(\hat{\Sigma}_{\bm{X}}) = \mathrm{rank}(\tilde{\Sigma}_{\bm{X}})$. -/
theorem normEmpiricalTPDM_rank_eq_empiricalTPDM {m n : Type*} [Fintype m] [Fintype n]
    {Ω : Matrix m n ℝ} (h : ∀ i, 0 < empiricalTPDM Ω i i) :
    (normEmpiricalTPDM Ω).rank = (empiricalTPDM Ω).rank := by
  rw [normEmpiricalTPDM_def]
  exact rank_unitDiagNormalize_eq h

end Papers.arxiv_2607_24518
