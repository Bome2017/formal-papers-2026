module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Neumann Series Remainder Bounds, Kronecker PDW Algebra, and Single-Population Glasso Recovery

Neumann series expansion and remainder bounds, heterogeneity-penalty gradient, shared Kronecker
primal-dual witness (PDW) decomposition and symmetry of the inverse edge-Hessian action, and
single-population graphical lasso support recovery for `arXiv:2607.23577v1`, proved under standard
Lean axioms.

## Main declarations

- **Neumann series & inverse remainder**: `neumannSeriesInv`, `invRemainder`, `hetPenaltyGrad`,
  `posDef_add_of_lInfOpNorm_le`, `summable_neumannSeriesInv`, `one_add_mul_neumannSeriesInv`,
  `neumannSeriesInv_mul_one_add`, `inv_add_eq_neumannSeriesInv_mul_inv`,
  `lInfOpNorm_transpose_neumannSeriesInv_le`, `invRemainder_eq_neumannSeriesInv`,
  `entryMaxNorm_invRemainder_le`.
- **Kronecker PDW algebra**: `extendSupport`, `isHermitian_inv_edgeHessianBlock_mulVec`,
  `edgeHessianBlock_mulVec_eq`, `invRemainder_pdw_residual`, `pdw_newton_step_eq`,
  `edgeHessian_pdw_identity`, `entryMaxNorm_le_of_edgeHessian_pdw`,
  `abs_entry_compl_le_of_edgeHessian_pdw`.
- **Single-population graphical lasso recovery**: `glasso_support_recovery_deterministic`,
  `glassoSampleThreshold`, `isHermitian_sampleCovMat`, `lemma_0_1_1_single_err`,
  `lemma_0_1_1_single`, `lemma_0_1_1_union_err`, `lemma_0_1_1_union`, `lemma_0_1_1_exact_support`.

## Source correspondence (`main2.tex`)

- `\label{Lemma 0.3}`, `\label{(68)}`–`\label{(74)}`: `neumannSeriesInv`, `invRemainder`,
  `lInfOpNorm_transpose_neumannSeriesInv_le`, `invRemainder_eq_neumannSeriesInv`,
  `entryMaxNorm_invRemainder_le`.
- `\label{(53)}`, `\label{(55)}`–`\label{(62)}`: `hetPenaltyGrad`, `edgeHessian_pdw_identity`,
  `entryMaxNorm_le_of_edgeHessian_pdw`, `abs_entry_compl_le_of_edgeHessian_pdw`.
- `\label{Lemma 0.1.1}`, `\label{(31)}`: `glasso_support_recovery_deterministic`,
  `glassoSampleThreshold`, `lemma_0_1_1_single`, `lemma_0_1_1_union`, `lemma_0_1_1_exact_support`.

## Formalization notes

In `\label{Lemma 0.1.1}` (`main2.tex`), `(31)` omits the square on `(1 + 8/\alpha)` and uses
per-`l` `\kappa_{\eta_l^0}` while `\delta = \max_{l'} \delta_f(n_{l'}, p^\gamma)`, and the union
bound writes `1 - p^{2 - \gamma}` instead of `1 - L p^{2 - \gamma}`. `lemma_0_1_1_union*` uses the
repaired sample-size threshold and states the sharp union probability `1 - L p^{2 - \gamma}`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2607_23577

/-! ### 1. Neumann Series Inverse Expansion and Remainder Bounds -/
section NeumannSeries

private lemma eq_zero_of_entryMaxNorm_le_zero {V : Type*} [Finite V] {A : Matrix V V ℝ}
    (hA : Matrix.entryMaxNorm A ≤ 0) : A = 0 :=
  (Matrix.entryMaxNorm_eq_zero_iff A).mp (le_antisymm hA (Matrix.entryMaxNorm_nonneg A))
private lemma hermitian_transpose {V : Type*} {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
private lemma hermitian_apply {V : Type*} {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    A j i = A i j := by simpa using hA.apply i j

/-- Entrywise heterogeneity-penalty partial derivative
$M_{l,ij} = \frac{2(\Omega_{l,ij} - \overline{\Omega}_{ij})}{\overline{\Omega}_{ij}^2}
- \frac{2}{L} \frac{\sum_k (\Omega_{k,ij} - \overline{\Omega}_{ij})^2}{\overline{\Omega}_{ij}^3}$.
-/
def hetPenaltyGrad {V ι : Type*} [Fintype ι] (Ω : ι → Matrix V V ℝ) (l : ι) (i j : V) : ℝ :=
  2 * (Ω l i j - meanMat Ω i j) / (meanMat Ω i j) ^ 2 -
    2 / (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2) / (meanMat Ω i j) ^ 3

lemma hetPenaltyGrad_def {V ι : Type*} [Fintype ι] (Ω : ι → Matrix V V ℝ) (l : ι) (i j : V) :
    hetPenaltyGrad Ω l i j = 2 * (Ω l i j - meanMat Ω i j) / (meanMat Ω i j) ^ 2 - 2 /
      (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2) / (meanMat Ω i j) ^ 3 :=
  rfl

@[simp, grind =] lemma hetPenaltyGrad_apply {V ι : Type*} [Fintype ι]
    (Ω : ι → Matrix V V ℝ) (l : ι) (i j : V) :
    hetPenaltyGrad Ω l i j = 2 * (Ω l i j - meanMat Ω i j) / (meanMat Ω i j) ^ 2 - 2 /
      (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2) / (meanMat Ω i j) ^ 3 :=
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neumann series inverse $(I + \Sigma_0 \Delta)^{-1}$. -/
def neumannSeriesInv (Sigma₀ Δ : Matrix V V ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k • (Sigma₀ * Δ) ^ k
lemma neumannSeriesInv_def (Sigma₀ Δ : Matrix V V ℝ) :
    neumannSeriesInv Sigma₀ Δ = ∑' k : ℕ, (-1 : ℝ) ^ k • (Sigma₀ * Δ) ^ k := rfl
/-- Remainder $(\Omega_0 + \Delta)^{-1} - \Omega_0^{-1} + \Omega_0^{-1} \Delta \Omega_0^{-1}$. -/
def invRemainder (Ω₀ Δ : Matrix V V ℝ) : Matrix V V ℝ := (Ω₀ + Δ)⁻¹ - Ω₀⁻¹ + Ω₀⁻¹ * Δ * Ω₀⁻¹
lemma invRemainder_def (Ω₀ Δ : Matrix V V ℝ) :
    invRemainder Ω₀ Δ = (Ω₀ + Δ)⁻¹ - Ω₀⁻¹ + Ω₀⁻¹ * Δ * Ω₀⁻¹ := rfl
@[simp, grind =] lemma invRemainder_apply (Ω₀ Δ : Matrix V V ℝ) (i j : V) :
    invRemainder Ω₀ Δ i j = (Ω₀ + Δ)⁻¹ i j - Ω₀⁻¹ i j + (Ω₀⁻¹ * Δ * Ω₀⁻¹) i j := rfl

private lemma lInfOpNorm_pow_le (A : Matrix V V ℝ) (k : ℕ) :
    lInfOpNorm (A ^ k) ≤ (lInfOpNorm A) ^ k := by
  induction k with
  | zero =>
    by_cases hV : Nonempty V <;> [simp; (rw [pow_zero, lInfOpNorm_le_iff]; exact
      ⟨zero_le_one, fun i ↦ False.elim (hV ⟨i⟩)⟩)]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (lInfOpNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (lInfOpNorm_nonneg A))

private lemma lInfOpNorm_prod_le_third {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    lInfOpNorm (Ω₀⁻¹ * Δ) ≤ 1 / 3 ∧ lInfOpNorm (Δ * Ω₀⁻¹) ≤ 1 / 3 := by
  have hprod : lInfOpNorm Ω₀⁻¹ * lInfOpNorm Δ ≤ 1 / 3 := by
    by_cases h0 : maxRowCard E = 0 ∨ kappaSigma Ω₀⁻¹ = 0
    · rcases h0 with h | h <;> simp [eq_zero_of_entryMaxNorm_le_zero (by simpa [h] using hΔ_norm)]
    · push Not at h0
      have hd : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hκ : 0 < kappaSigma Ω₀⁻¹ := lt_of_le_of_ne (kappaSigma_nonneg _) (Ne.symm h0.2)
      rw [kappaSigma_def] at hκ hΔ_norm
      have hΔ : lInfOpNorm Δ ≤ 1 / (3 * lInfOpNorm Ω₀⁻¹) :=
        (lInfOpNorm_le_maxRowCard_mul_entryMaxNorm hΔ_supp).trans
          ((mul_le_mul_of_nonneg_left hΔ_norm hd.le).trans_eq (by field_simp [hd.ne', hκ.ne']))
      exact (mul_le_mul_of_nonneg_left hΔ (lInfOpNorm_nonneg _)).trans_eq (by field_simp [hκ.ne'])
  exact ⟨(lInfOpNorm_mul _ _).trans hprod,
    (lInfOpNorm_mul _ _).trans (mul_comm (lInfOpNorm Δ) (lInfOpNorm Ω₀⁻¹) ▸ hprod)⟩

section SpectralDomination
open scoped Matrix.Norms.L2Operator
private lemma l2_opNorm_le_lInfOpNorm_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ‖A‖ ≤ lInfOpNorm A := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (lInfOpNorm_nonneg A)).2 fun i ↦ ?_
  have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hA.eigenvectorBasis.norm_eq_one i
    rw [show hA.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨r, hr⟩ :=
    Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul (hA.mulVec_eigenvectorBasis i) hne
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hr; simp at hr
  have := ((lInfOpNorm_le_iff A).mp le_rfl).2 r
  have := Finset.add_sum_erase Finset.univ (fun j ↦ |A r j|) (Finset.mem_univ r)
  have := abs_add_le (A r r) (hA.eigenvalues i - A r r)
  rw [add_sub_cancel] at this; rw [Real.norm_eq_abs]; linarith

/-- Perturbation positive-definiteness via Gershgorin `‖·‖₂ ≤ |||·|||_\infty` domination. -/
theorem posDef_add_of_lInfOpNorm_le {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΩ₀ : Ω₀.PosDef) (hΔ_sym : Δ.IsHermitian) (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    (Ω₀ + Δ).PosDef := by
  by_cases hV : Nonempty V
  · by_cases hd : maxRowCard E = 0
    · simpa [eq_zero_of_entryMaxNorm_le_zero (by simpa [hd] using hΔ_norm)] using hΩ₀
    · have hd_pos : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hκ_pos := kappaSigma_pos hΩ₀.inv
      have hlam_min : (kappaSigma Ω₀⁻¹)⁻¹ ≤ hΩ₀.isHermitian.minEigenvalue := by
        simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hΩ₀.minEigenvalue_pos) (by
          rw [← hΩ₀.l2_opNorm_inv_eq_inv_minEigenvalue, kappaSigma_def]
          exact l2_opNorm_le_lInfOpNorm_of_isHermitian hΩ₀.inv.isHermitian)
      refine hΩ₀.posDef_of_l2_opNorm_sub_le (hΩ₀.isHermitian.add hΔ_sym) (b := 1 / 3) (by
        norm_num) (by simpa only [sub_add_cancel_left, norm_neg] using
          ((l2_opNorm_le_lInfOpNorm_of_isHermitian hΔ_sym).trans <|
            (lInfOpNorm_le_maxRowCard_mul_entryMaxNorm hΔ_supp).trans <|
            (mul_le_mul_of_nonneg_left hΔ_norm hd_pos.le).trans_eq (by
              field_simp [hd_pos.ne', hκ_pos.ne'])).trans (mul_le_mul_of_nonneg_left hlam_min
            (by norm_num)))
  · exact Matrix.PosDef.of_dotProduct_mulVec_pos (hΩ₀.isHermitian.add hΔ_sym) fun x hx ↦
      False.elim (hx (funext fun i ↦ False.elim (hV ⟨i⟩)))
end SpectralDomination

private lemma abs_neumann_term_entry_le {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E) (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) *
      kappaSigma Ω₀⁻¹)) (k : ℕ) (i j : V) :
    |((-1 : ℝ) ^ k • (Ω₀⁻¹ * Δ) ^ k) i j| ≤ (1 / 3 : ℝ) ^ k :=
  (by simp [abs_mul] : |((-1 : ℝ) ^ k • (Ω₀⁻¹ * Δ) ^ k) i j| = |((Ω₀⁻¹ * Δ) ^ k) i j|).trans_le
    ((Matrix.abs_entry_le_entryMaxNorm _ i j).trans <| (entryMaxNorm_le_lInfOpNorm _).trans <|
      (lInfOpNorm_pow_le _ k).trans <| pow_le_pow_left₀ (lInfOpNorm_nonneg _)
        (lInfOpNorm_prod_le_third hΔ_supp hΔ_norm).1 k)
omit [Fintype V] [DecidableEq V] in
private lemma summable_matrix_iff {f : ℕ → Matrix V V ℝ} :
    Summable f ↔ ∀ i j : V, Summable (fun k ↦ f k i j) := by
  let e : Matrix V V ℝ ≃+ (V → V → ℝ) := ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  rw [← Summable.map_iff_of_equiv e (continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_id.matrix_elem i j) (continuous_matrix fun i j ↦ (continuous_apply j).comp
    (continuous_apply i)), Pi.summable]; simp_rw [Pi.summable]; rfl

/-- Summability of $\sum_{k=0}^\infty (-1)^k (\Omega_0^{-1} \Delta)^k$. -/
theorem summable_neumannSeriesInv {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E) (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) *
      kappaSigma Ω₀⁻¹)) : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k • (Ω₀⁻¹ * Δ) ^ k) :=
  summable_matrix_iff.mpr fun i j ↦ Summable.of_norm_bounded (summable_geometric_of_lt_one
    (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)) fun k ↦
      (Real.norm_eq_abs _).trans_le (abs_neumann_term_entry_le hΔ_supp hΔ_norm k i j)
private lemma neumannSeriesInv_mul_pair {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E) (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) *
      kappaSigma Ω₀⁻¹)) : (1 + Ω₀⁻¹ * Δ) * neumannSeriesInv Ω₀⁻¹ Δ = 1 ∧
      neumannSeriesInv Ω₀⁻¹ Δ * (1 + Ω₀⁻¹ * Δ) = 1 := by
  let A := Ω₀⁻¹ * Δ; let f : ℕ → Matrix V V ℝ := fun k ↦ (-1 : ℝ) ^ k • A ^ k
  have hL (k) : (1 + A) * f k = f k - f (k + 1) := by simp [f, Matrix.add_mul, pow_succ', neg_smul]
  have hR (k) : f k * (1 + A) = f k - f (k + 1) := by simp [f, Matrix.mul_add, pow_succ, neg_smul]
  have htend := (summable_neumannSeriesInv hΔ_supp hΔ_norm).hasSum.tendsto_sum_nat
  have h0 : Tendsto f atTop (𝓝 0) := (continuous_matrix fun i j ↦
    (continuous_apply j).comp (continuous_apply i)).tendsto 0 |>.comp (tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ squeeze_zero_norm (fun k ↦ (Real.norm_eq_abs _).trans_le
        (abs_neumann_term_entry_le hΔ_supp hΔ_norm k i j)) (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)))
  have hrem : Tendsto (fun N ↦ 1 - f N) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : Matrix V V ℝ))).sub h0
  exact ⟨tendsto_nhds_unique ((continuous_const.mul continuous_id).tendsto _ |>.comp htend)
      (hrem.congr fun N ↦ ((Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun k _ ↦
        hL k).trans ((Finset.sum_range_sub' f N).trans (by simp [f])))).symm),
    tendsto_nhds_unique ((continuous_id.mul continuous_const).tendsto _ |>.comp htend)
      (hrem.congr fun N ↦ ((Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun k _ ↦
        hR k).trans ((Finset.sum_range_sub' f N).trans (by simp [f])))).symm)⟩

/-- Left-inverse identity $(I + \Omega_0^{-1} \Delta) J = I$. -/
theorem one_add_mul_neumannSeriesInv {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    (1 + Ω₀⁻¹ * Δ) * neumannSeriesInv Ω₀⁻¹ Δ = 1 := (neumannSeriesInv_mul_pair hΔ_supp hΔ_norm).1

/-- Right-inverse identity $J (I + \Omega_0^{-1} \Delta) = I$. -/
theorem neumannSeriesInv_mul_one_add {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    neumannSeriesInv Ω₀⁻¹ Δ * (1 + Ω₀⁻¹ * Δ) = 1 := (neumannSeriesInv_mul_pair hΔ_supp hΔ_norm).2

/-- Factorization $(\Omega_0 + \Delta)^{-1} = J \Omega_0^{-1}$ of the perturbed inverse. -/
theorem inv_add_eq_neumannSeriesInv_mul_inv {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΩ₀ : Ω₀.PosDef) (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    (Ω₀ + Δ)⁻¹ = neumannSeriesInv Ω₀⁻¹ Δ * Ω₀⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ₀.isUnit; refine Matrix.inv_eq_right_inv ?_
  rw [show Ω₀ + Δ = Ω₀ * (1 + Ω₀⁻¹ * Δ) by simp [Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv Ω₀ hdet], Matrix.mul_assoc, ← Matrix.mul_assoc _
    (neumannSeriesInv Ω₀⁻¹ Δ), one_add_mul_neumannSeriesInv hΔ_supp hΔ_norm, Matrix.one_mul,
    Matrix.mul_nonsing_inv Ω₀ hdet]

/-- Row-sum bound `lInfOpNorm (neumannSeriesInv Ω₀⁻¹ Δ)ᵀ ≤ 3 / 2`. -/
theorem lInfOpNorm_transpose_neumannSeriesInv_le {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΩ₀ : Ω₀.PosDef) (hΔ_sym : Δ.IsHermitian) (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    lInfOpNorm (neumannSeriesInv Ω₀⁻¹ Δ)ᵀ ≤ 3 / 2 := by
  rw [lInfOpNorm_le_iff]; refine ⟨by norm_num, fun i ↦ ?_⟩
  have hpowT : ∀ k : ℕ, ((Ω₀⁻¹ * Δ) ^ k)ᵀ = (Δ * Ω₀⁻¹) ^ k :=
    Nat.rec (by simp) fun k ih ↦ by rw [pow_succ, Matrix.transpose_mul, ih, Matrix.transpose_mul,
      hermitian_transpose hΩ₀.inv.isHermitian, hermitian_transpose hΔ_sym, ← pow_succ']
  let f : ℕ → Matrix V V ℝ := fun k ↦ (-1 : ℝ) ^ k • (Ω₀⁻¹ * Δ) ^ k
  have hlinf_sum : ∀ N : ℕ,
      lInfOpNorm (∑ k ∈ Finset.range N, f k)ᵀ ≤ ∑ k ∈ Finset.range N, (1 / 3 : ℝ) ^ k :=
    Nat.rec (by simp) fun N ih ↦ by
      rw [Finset.sum_range_succ, Matrix.transpose_add, Finset.sum_range_succ]
      refine (lInfOpNorm_add_le _ _).trans (add_le_add ih ?_)
      simpa [f, Matrix.transpose_smul, lInfOpNorm_smul, hpowT] using (lInfOpNorm_pow_le _ N
        ).trans (pow_le_pow_left₀ (lInfOpNorm_nonneg _) (lInfOpNorm_prod_le_third hΔ_supp
          hΔ_norm).2 N)
  refine le_of_tendsto ((by fun_prop : Continuous fun M : Matrix V V ℝ ↦ ∑ j : V, |M i j|
    ).tendsto _ |>.comp (continuous_id.matrix_transpose.tendsto _ |>.comp
      (summable_neumannSeriesInv hΔ_supp hΔ_norm).hasSum.tendsto_sum_nat))
    (Filter.Eventually.of_forall fun N ↦ (((lInfOpNorm_le_iff _).mp le_rfl).2 i).trans
      ((hlinf_sum N).trans <| (summable_geometric_of_lt_one (by norm_num) (by norm_num :
        (1 / 3 : ℝ) < 1)).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity) |>.trans_eq
        (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)))

/-- Exact second-order factorization
`invRemainder Ω₀ Δ = Ω₀⁻¹ * Δ * Ω₀⁻¹ * Δ * neumannSeriesInv Ω₀⁻¹ Δ * Ω₀⁻¹`. -/
theorem invRemainder_eq_neumannSeriesInv {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΩ₀ : Ω₀.PosDef) (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    invRemainder Ω₀ Δ = Ω₀⁻¹ * Δ * Ω₀⁻¹ * Δ * neumannSeriesInv Ω₀⁻¹ Δ * Ω₀⁻¹ := by
  let A := Ω₀⁻¹ * Δ; let J := neumannSeriesInv Ω₀⁻¹ Δ
  have h1J : 1 - J = A * J := (eq_sub_of_add_eq' (by simpa only [Matrix.add_mul,
    Matrix.one_mul] using one_add_mul_neumannSeriesInv hΔ_supp hΔ_norm)).symm
  have hJ_expand : J - 1 + A = A * A * J := by
    calc J - 1 + A = -(1 - J) + A := by abel
      _ = -(A * J) + A := by rw [h1J]
      _ = A * (1 - J) := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
      _ = A * A * J := by rw [h1J]; simp only [A, Matrix.mul_assoc]
  rw [invRemainder_def, inv_add_eq_neumannSeriesInv_mul_inv hΩ₀ hΔ_supp hΔ_norm,
    show J * Ω₀⁻¹ - Ω₀⁻¹ + Ω₀⁻¹ * Δ * Ω₀⁻¹ = (J - 1 + A) * Ω₀⁻¹ by
      simp only [A, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul], hJ_expand]
  simp only [A, J, Matrix.mul_assoc]

/-- Sup-norm remainder bound `‖R‖_∞ ≤ (3 / 2) d ‖Δ‖_∞^2 κ_{Σ₀}^3`. -/
theorem entryMaxNorm_invRemainder_le {Ω₀ Δ : Matrix V V ℝ} {E : Finset (V × V)}
    (hΩ₀ : Ω₀.PosDef) (hΔ_sym : Δ.IsHermitian) (hΔ_supp : HasSupportIn Δ E)
    (hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma Ω₀⁻¹)) :
    Matrix.entryMaxNorm (invRemainder Ω₀ Δ) ≤
      (3 / 2) * (maxRowCard E : ℝ) * (Matrix.entryMaxNorm Δ) ^ 2 * (kappaSigma Ω₀⁻¹) ^ 3 := by
  let Sigma₀ := Ω₀⁻¹; let J := neumannSeriesInv Sigma₀ Δ; let B := Sigma₀ * Δ * J * Sigma₀
  rw [Matrix.entryMaxNorm_le_iff]; refine ⟨by positivity [kappaSigma_nonneg Ω₀⁻¹], fun i j ↦ ?_⟩
  rw [invRemainder_eq_neumannSeriesInv hΩ₀ hΔ_supp hΔ_norm, show Sigma₀ * Δ * Sigma₀ * Δ * J *
    Sigma₀ = (Sigma₀ * Δ) * B by simp [B, Matrix.mul_assoc], Matrix.mul_apply]
  have hSD (k : V) : |(Sigma₀ * Δ) i k| ≤ kappaSigma Sigma₀ * Δ.entryMaxNorm := by
    rw [Matrix.mul_apply, ← Matrix.mulVec_apply_eq_sum (v := fun r ↦ Δ r k), kappaSigma_def]
    exact abs_mulVec_le_lInfOpNorm_mul Sigma₀ _ (Matrix.entryMaxNorm_nonneg Δ)
      (fun r ↦ Matrix.abs_entry_le_entryMaxNorm Δ r k) i
  have hS0T : Sigma₀ᵀ = Sigma₀ := hermitian_transpose hΩ₀.inv.isHermitian
  have hB_col : ∑ k : V, |B k j| ≤
      (3 / 2) * (maxRowCard E : ℝ) * Matrix.entryMaxNorm Δ * (kappaSigma Sigma₀) ^ 2 := by
    have hBT : Bᵀ = Sigma₀ * Jᵀ * Δ * Sigma₀ := by
      simp only [B, Matrix.transpose_mul, hS0T, hermitian_transpose hΔ_sym, Matrix.mul_assoc]
    have h1 := (lInfOpNorm_mul (Sigma₀ * Jᵀ * Δ) Sigma₀).trans (mul_le_mul_of_nonneg_right
      ((lInfOpNorm_mul (Sigma₀ * Jᵀ) Δ).trans (mul_le_mul_of_nonneg_right
        (lInfOpNorm_mul Sigma₀ Jᵀ) (lInfOpNorm_nonneg _))) (lInfOpNorm_nonneg _))
    rw [← hBT, ← kappaSigma_def] at h1
    have h2 : kappaSigma Sigma₀ * lInfOpNorm Jᵀ * lInfOpNorm Δ * kappaSigma Sigma₀ ≤
        (kappaSigma Sigma₀ * (3 / 2) * ((maxRowCard E : ℝ) * Matrix.entryMaxNorm Δ)) *
          kappaSigma Sigma₀ := by
      have := lInfOpNorm_transpose_neumannSeriesInv_le hΩ₀ hΔ_sym hΔ_supp hΔ_norm
      have := lInfOpNorm_le_maxRowCard_mul_entryMaxNorm hΔ_supp
      have := lInfOpNorm_nonneg Δ; have := kappaSigma_nonneg Sigma₀; gcongr
    simpa [Matrix.transpose_apply] using (((lInfOpNorm_le_iff Bᵀ).mp le_rfl).2 j).trans
      (h1.trans (h2.trans_eq (by ring)))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum fun k _ ↦ (abs_mul _ _
    ).trans_le (mul_le_mul_of_nonneg_right (hSD k) (abs_nonneg _))).trans_eq (Finset.mul_sum _ _ _
    ).symm).trans ((mul_le_mul_of_nonneg_left hB_col (mul_nonneg (kappaSigma_nonneg _)
      (Matrix.entryMaxNorm_nonneg _))).trans_eq (by ring)))
end NeumannSeries

/-! ### 2. Shared Kronecker PDW Algebra and Symmetry of Inverse Hessian Action -/
section KroneckerPDW
variable {V : Type*}

/-- Zero-extension of an edge-indexed vector `v : E → ℝ` to a matrix on `V × V`. -/
def extendSupport [DecidableEq V] (E : Finset (V × V)) (v : E → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if h : (i, j) ∈ E then v ⟨(i, j), h⟩ else 0
lemma extendSupport_def [DecidableEq V] (E : Finset (V × V)) (v : E → ℝ) : extendSupport E v =
    Matrix.of fun i j ↦ if h : (i, j) ∈ E then v ⟨(i, j), h⟩ else 0 := rfl
@[simp, grind =] lemma extendSupport_apply [DecidableEq V] (E : Finset (V × V)) (v : E → ℝ)
    (i j : V) : extendSupport E v i j = if h : (i, j) ∈ E then v ⟨(i, j), h⟩ else 0 := rfl
lemma extendSupport_apply_mem [DecidableEq V] {E : Finset (V × V)} (v : E → ℝ) {i j : V}
    (hij : (i, j) ∈ E) : extendSupport E v i j = v ⟨(i, j), hij⟩ := by simp [hij]
lemma extendSupport_apply_notMem [DecidableEq V] {E : Finset (V × V)} (v : E → ℝ) {i j : V}
    (hij : (i, j) ∉ E) : extendSupport E v i j = 0 := by simp [hij]
lemma hasSupportIn_extendSupport [DecidableEq V] (E : Finset (V × V)) (v : E → ℝ) :
    HasSupportIn (extendSupport E v) E := fun _ _ hij ↦ extendSupport_apply_notMem v hij
lemma entryMaxNorm_extendSupport_le [Finite V] [DecidableEq V] (E : Finset (V × V)) (v : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ p : E, |v p| ≤ M) :
    Matrix.entryMaxNorm (extendSupport E v) ≤ M := (Matrix.entryMaxNorm_le_iff _).mpr ⟨hM, fun i j ↦
  by rw [extendSupport_apply]; split_ifs with hij <;> [exact hv ⟨(i, j), hij⟩; simpa using hM]⟩
lemma continuous_extendSupport [DecidableEq V] (E : Finset (V × V)) :
    Continuous (extendSupport E : (E → ℝ) → Matrix V V ℝ) := continuous_matrix fun i j ↦ by
  by_cases hij : (i, j) ∈ E <;> simp only [extendSupport_apply, hij, ↓reduceDIte]
  exacts [continuous_apply (⟨(i, j), hij⟩ : E), continuous_const]

/-- Zero-extended inverse edge-Hessian action on a symmetric matrix is Hermitian. -/
theorem isHermitian_inv_edgeHessianBlock_mulVec [Finite V] [DecidableEq V]
    {Sigma₀ A : Matrix V V ℝ} {E : Finset (V × V)} (hSigma₀ : Sigma₀.PosDef)
    (hE : IsSymmSupport E) (hA : A.IsHermitian) : (extendSupport E
      ((edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ (fun p : E ↦ A p.1.1 p.1.2))).IsHermitian := by
  let B := edgeHessianBlock Sigma₀ E E; let v := B⁻¹ *ᵥ (fun p : E ↦ A p.1.1 p.1.2)
  let sw : E → E := fun p ↦ ⟨(p.1.2, p.1.1), (hE p.1.1 p.1.2).mp p.2⟩
  let σ : E ≃ E := ⟨sw, sw, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hBunit := isUnit_edgeHessianBlock hSigma₀ E
  have hBv : B *ᵥ v = fun p : E ↦ A p.1.1 p.1.2 := by dsimp only [v]; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hBunit), Matrix.one_mulVec]
  have hBv' : B *ᵥ (fun p ↦ v (σ p)) = B *ᵥ v := by
    ext p; rw [Matrix.mulVec_apply_eq_sum, (Finset.sum_congr rfl fun q _ ↦ (by
        change Sigma₀ p.1.1 q.1.1 * Sigma₀ p.1.2 q.1.2 * v (σ q) =
          Sigma₀ p.1.2 q.1.2 * Sigma₀ p.1.1 q.1.1 * v (σ q); ring)).trans
      (Equiv.sum_comp σ fun r ↦ B (σ p) r * v r), ← Matrix.mulVec_apply_eq_sum,
      congrFun hBv (σ p), congrFun hBv p]; simpa [σ, sw] using hA.apply p.1.1 p.1.2
  have hv_sym := congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hBunit) hBv')
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; rw [Matrix.transpose_apply]
  by_cases hij : (i, j) ∈ E
  · rw [extendSupport_apply_mem _ ((hE i j).mp hij), extendSupport_apply_mem _ hij]
    exact hv_sym ⟨(i, j), hij⟩
  · rw [extendSupport_apply_notMem _ (fun h ↦ hij ((hE i j).mpr h)),
      extendSupport_apply_notMem _ hij]

/-- Block restriction of `(Sigma₀ * Δ * Sigma₀)` via `edgeHessianBlock`. -/
theorem edgeHessianBlock_mulVec_eq [Fintype V] {Sigma₀ Δ : Matrix V V ℝ}
    (hSigma₀ : Sigma₀.IsHermitian) (S₁ : Finset (V × V)) {E : Finset (V × V)}
    (hΔ : HasSupportIn Δ E) : edgeHessianBlock Sigma₀ S₁ E *ᵥ (fun q : E ↦ Δ q.1.1 q.1.2) =
      fun p : S₁ ↦ (Sigma₀ * Δ * Sigma₀) p.1.1 p.1.2 := by
  classical
  ext p; rw [Matrix.mulVec_apply_eq_sum]
  have hsum_E : (∑ q : E, edgeHessianBlock Sigma₀ S₁ E p q * Δ q.1.1 q.1.2) =
      ∑ q : V × V, edgeHessian Sigma₀ p.1 q * vecMat Δ q := by
    simp_rw [edgeHessianBlock_apply, ← edgeHessian_apply, ← vecMat_apply]
    rw [Finset.sum_coe_sort E (fun q ↦ edgeHessian Sigma₀ p.1 q * vecMat Δ q)]
    exact Finset.sum_subset (Finset.subset_univ E) fun q _ hq ↦ by
      simp [vecMat_apply, hΔ q.1 q.2 hq]
  have hvec := congrFun (edgeHessian_mulVec_vecMat hSigma₀ Δ) p.1
  rw [Matrix.mulVec_apply_eq_sum] at hvec; exact hsum_E.trans (by simpa [vecMat_apply] using hvec)

/-- Taylor residual `-(Ω₀ + Δ)⁻¹ + S + C = -invRemainder Ω₀ Δ + Ω₀⁻¹ Δ Ω₀⁻¹ + (S - Ω₀⁻¹) + C`. -/
theorem invRemainder_pdw_residual [Fintype V] [DecidableEq V] (Ω₀ Δ S C : Matrix V V ℝ) :
    -(Ω₀ + Δ)⁻¹ + S + C = -invRemainder Ω₀ Δ + Ω₀⁻¹ * Δ * Ω₀⁻¹ + (S - Ω₀⁻¹) + C := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, invRemainder_def]; ring

/-- Newton-map simplification on `E` for Brouwer fixed-point arguments. -/
theorem pdw_newton_step_eq [Fintype V] [DecidableEq V] {Sigma₀ Δ W R C : Matrix V V ℝ}
    {E : Finset (V × V)} (hSigma₀ : Sigma₀.PosDef) (hΔ : HasSupportIn Δ E) :
    -(edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ (fun p : E ↦ (-R + Sigma₀ * Δ * Sigma₀ + W + C) p.1.1
        p.1.2) + (fun p : E ↦ Δ p.1.1 p.1.2) =
      (edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ (fun p : E ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2 - C p.1.1
        p.1.2) := by
  let B := edgeHessianBlock Sigma₀ E E
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp (isUnit_edgeHessianBlock hSigma₀ E)
  have hhess : (fun p : E ↦ (-R + Sigma₀ * Δ * Sigma₀ + W + C) p.1.1 p.1.2) = B *ᵥ (fun q : E ↦
      Δ q.1.1 q.1.2) - (fun p : E ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2 - C p.1.1 p.1.2) := by
    ext p; have hpp := congrFun (edgeHessianBlock_mulVec_eq hSigma₀.isHermitian E hΔ) p
    dsimp only [B] at hpp ⊢; simp only [Pi.sub_apply, Matrix.add_apply, Matrix.neg_apply]; linarith
  rw [hhess, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
  ext p; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

/-- Shared Kronecker PDW equations relating edge perturbations and off-support dual residuals. -/
theorem edgeHessian_pdw_identity [Fintype V] [DecidableEq V]
    {Sigma₀ Δ W R C : Matrix V V ℝ} {E : Finset (V × V)}
    (hSigma₀ : Sigma₀.PosDef) (hΔ : HasSupportIn Δ E)
    (hKKT : -R + Sigma₀ * Δ * Sigma₀ + W + C = 0) :
    (fun p : E ↦ Δ p.1.1 p.1.2) = (edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ
        (fun p : E ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2 - C p.1.1 p.1.2) ∧
      (fun p : (Eᶜ : Finset (V × V)) ↦ C p.1.1 p.1.2) =
        (edgeHessianBlock Sigma₀ Eᶜ E * (edgeHessianBlock Sigma₀ E E)⁻¹) *ᵥ
            (fun p : E ↦ W p.1.1 p.1.2 - R p.1.1 p.1.2 + C p.1.1 p.1.2) +
          (fun p : (Eᶜ : Finset (V × V)) ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2) := by
  have hΔ_eq : (fun p : E ↦ Δ p.1.1 p.1.2) = (edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ
      (fun p : E ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2 - C p.1.1 p.1.2) := by
    have hstep := pdw_newton_step_eq (W := W) (R := R) (C := C) hSigma₀ hΔ
    rwa [show (fun p : E ↦ (-R + Sigma₀ * Δ * Sigma₀ + W + C) p.1.1 p.1.2) = 0 from
      funext fun p ↦ congrFun (congrFun hKKT p.1.1) p.1.2, Matrix.mulVec_zero, zero_add] at hstep
  refine ⟨hΔ_eq, ?_⟩; ext p; have hp0 := congrFun (congrFun hKKT p.1.1) p.1.2
  have hp_hess := (congrFun (edgeHessianBlock_mulVec_eq hSigma₀.isHermitian Eᶜ hΔ) p).symm
  have hneg : -((edgeHessianBlock Sigma₀ Eᶜ E *ᵥ (fun q : E ↦ Δ q.1.1 q.1.2)) p) =
      ((edgeHessianBlock Sigma₀ Eᶜ E * (edgeHessianBlock Sigma₀ E E)⁻¹) *ᵥ
        (fun q : E ↦ W q.1.1 q.1.2 - R q.1.1 q.1.2 + C q.1.1 q.1.2)) p := by
    rw [hΔ_eq, Matrix.mulVec_mulVec, ← Pi.neg_apply, ← Matrix.mulVec_neg]
    congr 2; ext q; simp only [Pi.neg_apply]; ring
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Pi.add_apply] at hp0 ⊢; linarith

private lemma abs_entry_triple_le [Finite V] [DecidableEq V] (A B C : Matrix V V ℝ)
    (E : Finset (V × V)) (q : E) : |A q.1.1 q.1.2| + |B q.1.1 q.1.2| + |C q.1.1 q.1.2| ≤
      Matrix.entryMaxNorm A + Matrix.entryMaxNorm B + Matrix.entryMaxNorm (restrictMat E C) :=
  add_le_add (add_le_add (Matrix.abs_entry_le_entryMaxNorm _ _ _)
    (Matrix.abs_entry_le_entryMaxNorm _ _ _)) (restrictMat_apply_mem C q.2 ▸
      Matrix.abs_entry_le_entryMaxNorm _ _ _)

/-- PDW sup-norm error bound `‖Δ‖_∞ ≤ κ_{η^0} (‖R‖_∞ + ‖W‖_∞ + ‖C_{(E)}‖_∞)`. -/
theorem entryMaxNorm_le_of_edgeHessian_pdw [Fintype V] [DecidableEq V]
    {Sigma₀ Δ W R C : Matrix V V ℝ} {E : Finset (V × V)}
    (hSigma₀ : Sigma₀.PosDef) (hΔ : HasSupportIn Δ E)
    (hKKT : -R + Sigma₀ * Δ * Sigma₀ + W + C = 0) :
    Matrix.entryMaxNorm Δ ≤ kappaEta Sigma₀ E * (Matrix.entryMaxNorm R +
      Matrix.entryMaxNorm W + Matrix.entryMaxNorm (restrictMat E C)) := by
  have hMnn : 0 ≤ Matrix.entryMaxNorm R + Matrix.entryMaxNorm W +
      Matrix.entryMaxNorm (restrictMat E C) := add_nonneg (add_nonneg
    (Matrix.entryMaxNorm_nonneg _) (Matrix.entryMaxNorm_nonneg _)) (Matrix.entryMaxNorm_nonneg _)
  rw [Matrix.entryMaxNorm_le_iff]; refine ⟨mul_nonneg (kappaEta_nonneg _ _) hMnn, fun i j ↦ ?_⟩
  by_cases hij : (i, j) ∈ E
  · have hcomp := congrFun (edgeHessian_pdw_identity hSigma₀ hΔ hKKT).1 ⟨(i, j), hij⟩
    change Δ i j = ((edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ (fun p : E ↦ R p.1.1 p.1.2 - W p.1.1 p.1.2
      - C p.1.1 p.1.2)) ⟨(i, j), hij⟩ at hcomp
    rw [hcomp, kappaEta_def]; exact abs_mulVec_le_lInfOpNorm_mul (edgeHessianBlock Sigma₀ E E)⁻¹ _
      hMnn (fun q ↦ (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
        (abs_entry_triple_le R W C E q))) ⟨(i, j), hij⟩
  · rw [hΔ i j hij, abs_zero]; exact mul_nonneg (kappaEta_nonneg _ _) hMnn

/-- PDW strict dual feasibility bound on `Eᶜ`. -/
theorem abs_entry_compl_le_of_edgeHessian_pdw [Fintype V] [DecidableEq V]
    {Sigma₀ Δ W R C : Matrix V V ℝ} {E : Finset (V × V)} {α : ℝ}
    (hSigma₀ : Sigma₀.PosDef) (hΔ : HasSupportIn Δ E)
    (hKKT : -R + Sigma₀ * Δ * Sigma₀ + W + C = 0)
    (hIrrep : lInfOpNorm (edgeHessianBlock Sigma₀ Eᶜ E * (edgeHessianBlock Sigma₀ E E)⁻¹) ≤ 1 - α)
    {p : V × V} (hp : p ∈ Eᶜ) : |C p.1 p.2| ≤ (1 - α) * (Matrix.entryMaxNorm W +
      Matrix.entryMaxNorm R + Matrix.entryMaxNorm (restrictMat E C)) +
      Matrix.entryMaxNorm W + Matrix.entryMaxNorm R := by
  let Mblock := edgeHessianBlock Sigma₀ Eᶜ E * (edgeHessianBlock Sigma₀ E E)⁻¹
  have hMnn : 0 ≤ Matrix.entryMaxNorm W + Matrix.entryMaxNorm R +
      Matrix.entryMaxNorm (restrictMat E C) := add_nonneg (add_nonneg
    (Matrix.entryMaxNorm_nonneg _) (Matrix.entryMaxNorm_nonneg _)) (Matrix.entryMaxNorm_nonneg _)
  have hmulVec := (abs_mulVec_le_lInfOpNorm_mul Mblock (fun q : E ↦ W q.1.1 q.1.2 -
    R q.1.1 q.1.2 + C q.1.1 q.1.2) hMnn (fun q ↦ (abs_add_le _ _).trans
      ((add_le_add (abs_sub _ _) le_rfl).trans (abs_entry_triple_le W R C E q))) ⟨p, hp⟩).trans
    (mul_le_mul_of_nonneg_right hIrrep hMnn)
  have hRW : |R p.1 p.2 - W p.1 p.2| ≤ Matrix.entryMaxNorm W + Matrix.entryMaxNorm R :=
    (abs_sub _ _).trans (by linarith [Matrix.abs_entry_le_entryMaxNorm R p.1 p.2,
      Matrix.abs_entry_le_entryMaxNorm W p.1 p.2])
  have hC := (congrArg abs (congrFun (edgeHessian_pdw_identity hSigma₀ hΔ hKKT).2 ⟨p, hp⟩)
    ).trans_le (abs_add_le _ _); linarith
end KroneckerPDW

/-! ### 3. Single-Population Graphical Lasso PDW Recovery (`Lemma 0.1.1`) -/
section SinglePopGlasso

private def smoothedSubgrad {V : Type*} [DecidableEq V] (Ω₀ : Matrix V V ℝ) (ε : ℝ)
    (Δ : Matrix V V ℝ) : Matrix V V ℝ := Matrix.of fun i j ↦
  if i = j then 0 else (Ω₀ i j + Δ i j) / Real.sqrt ((Ω₀ i j + Δ i j) ^ 2 + ε ^ 2)

private lemma isHermitian_smoothedSubgrad {V : Type*} [DecidableEq V] {Ω₀ Δ : Matrix V V ℝ}
    (hΩ₀ : Ω₀.IsHermitian) (hΔ : Δ.IsHermitian) (ε : ℝ) :
    (smoothedSubgrad Ω₀ ε Δ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, smoothedSubgrad, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm, hermitian_apply hΩ₀ i j, hermitian_apply hΔ i j]

private lemma entryMaxNorm_smoothedSubgrad_le {V : Type*} [Finite V] [DecidableEq V]
    (Ω₀ : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (Δ : Matrix V V ℝ) :
    Matrix.entryMaxNorm (smoothedSubgrad Ω₀ ε Δ) ≤ 1 := by
  rw [Matrix.entryMaxNorm_le_iff]; refine ⟨zero_le_one, fun i j ↦ ?_⟩
  dsimp only [smoothedSubgrad, Matrix.of_apply]; split_ifs <;> [simp; (
    have hd : 0 < Real.sqrt ((Ω₀ i j + Δ i j) ^ 2 + ε ^ 2) := by positivity
    rw [abs_div, abs_of_pos hd, div_le_one hd, ← Real.sqrt_sq_eq_abs (Ω₀ i j + Δ i j)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))]

private lemma continuous_smoothedSubgrad {V : Type*} [DecidableEq V] (Ω₀ : Matrix V V ℝ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (smoothedSubgrad Ω₀ ε : Matrix V V ℝ → Matrix V V ℝ) :=
  continuous_matrix fun i j ↦ by
    dsimp only [smoothedSubgrad, Matrix.of_apply]; by_cases hij : i = j
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]; exact continuous_const
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hx : Continuous fun Δ : Matrix V V ℝ ↦ Ω₀ i j + Δ i j :=
        continuous_const.add (continuous_id.matrix_elem i j)
      exact hx.div ((hx.pow 2).add continuous_const).sqrt fun _ ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma smoothedSubgrad_comp_slackness_bound (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ |x| - (x / Real.sqrt (x ^ 2 + ε ^ 2)) * x ∧
      |x| - (x / Real.sqrt (x ^ 2 + ε ^ 2)) * x ≤ ε := by
  have hden : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [show (x / Real.sqrt (x ^ 2 + ε ^ 2)) * x = x ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2) by ring]
  have hx := (Real.sqrt_sq_eq_abs x).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
  have hε_le := (Real.sqrt_sq hε.le).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x)))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + ε ^ 2)
  have hdiff : Real.sqrt (x ^ 2 + ε ^ 2) - x ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2) ≤ ε :=
    ((by field_simp [hden.ne']; linarith : _ = ε ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2))).trans_le
      ((div_le_iff₀ hden).mpr (by nlinarith [hε.le, hε_le]))
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hden).mpr ((by rw [← sq_abs, sq] :
    x ^ 2 = |x| * |x|).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg x)))), by linarith⟩

private lemma glasso_kkt_implies_strict_min {V : Type*} [Fintype V] [DecidableEq V]
    {S Ωstar Z : Matrix V V ℝ} {lam₁ : ℝ} (hΩstar : Ωstar.PosDef) (hZ_sym : Z.IsHermitian)
    (hZ_diag : ∀ i, Z i i = 0) (hZ_bound : Matrix.entryMaxNorm Z ≤ 1)
    (hZ_slack : ∀ i j, i ≠ j → Z i j * Ωstar i j = |Ωstar i j|) (hlam : 0 ≤ lam₁)
    (hKKT : -(Ωstar)⁻¹ + S + lam₁ • Z = 0) {Ω : Matrix V V ℝ} (hΩ : Ω.PosDef)
    (hne : Ω ≠ Ωstar) : glassoObj S lam₁ Ωstar < glassoObj S lam₁ Ω := by
  have hlog := Matrix.log_det_lt_add_trace_mul_sub hΩstar hΩ hne.symm
  have hZ_le : (Z * (Ω - Ωstar)).trace ≤ offDiagL1Norm Ω - offDiagL1Norm Ωstar := by
    rw [show (Z * (Ω - Ωstar)).trace = ∑ i : V, ∑ j : V, Z i j * (Ω i j - Ωstar i j) by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        by rw [hermitian_apply hZ_sym i j], offDiagL1Norm_eq_sum, offDiagL1Norm_eq_sum]
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
      fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hZ_diag i]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have h1 : Z i j * Ω i j ≤ |Ω i j| := (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_right ((Matrix.abs_entry_le_entryMaxNorm Z i j).trans hZ_bound)
          (abs_nonneg _)).trans_eq (one_mul _)))
      linarith [hZ_slack i j hij]
  have hS_tr : (S * Ω).trace - (S * Ωstar).trace =
      ((Ωstar)⁻¹ * (Ω - Ωstar)).trace - lam₁ * (Z * (Ω - Ωstar)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, show S = (Ωstar)⁻¹ - lam₁ • Z from by
        rw [add_assoc] at hKKT; exact eq_sub_of_add_eq (neg_add_eq_zero.mp hKKT).symm,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [glassoObj_def, glassoObj_def]; linarith [mul_nonneg hlam (sub_nonneg.mpr hZ_le)]

private lemma isCompact_isHermitian_entryMaxNorm_le {V : Type*} [Finite V]
    (P : Matrix V V ℝ → Prop) (hP : IsClosed {A : Matrix V V ℝ | P A}) (r : ℝ) :
    IsCompact {A : Matrix V V ℝ | A.IsHermitian ∧ P A ∧ Matrix.entryMaxNorm A ≤ r} := by
  let _ := Fintype.ofFinite V
  exact (isCompact_Icc (a := -max r 0) (b := max r 0)).matrix.of_isClosed_subset
    ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter (hP.inter
      (isClosed_le Matrix.continuous_entryMaxNorm continuous_const))) fun A hA i j ↦
    abs_le.mp ((Matrix.abs_entry_le_entryMaxNorm A i j).trans (hA.2.2.trans (le_max_left r 0)))

private lemma isClosed_hasSupportIn {V : Type*} (E : Finset (V × V)) :
    IsClosed {Δ : Matrix V V ℝ | HasSupportIn Δ E} :=
  (show {Δ : Matrix V V ℝ | HasSupportIn Δ E} = ⋂ p : {p : V × V // p ∉ E},
    {Δ : Matrix V V ℝ | Δ p.1.1 p.1.2 = 0} by ext Δ; simp [hasSupportIn_iff, Prod.forall]) ▸
    isClosed_iInter fun p ↦ isClosed_eq (continuous_id.matrix_elem p.1.1 p.1.2) continuous_const

section BrouwerStep
open scoped Matrix.Norms.Elementwise
private lemma glasso_brouwer_step {V : Type*} [Fintype V] [DecidableEq V]
    {S Ω₀ : Matrix V V ℝ} {E : Finset (V × V)} {r ε lam₁ : ℝ} (hS : S.IsHermitian)
    (hΩ₀ : Ω₀.PosDef) (hE_sym : IsSymmSupport E) (hE_ne : E.Nonempty) (hr_nn : 0 ≤ r)
    (hε : 0 < ε) (hlam_nn : 0 ≤ lam₁)
    (hr_eq : r = 2 * kappaEta Ω₀⁻¹ E * (Matrix.entryMaxNorm (S - Ω₀⁻¹) + lam₁))
    (hK_pd : ∀ Δ : Matrix V V ℝ, Δ.IsHermitian → HasSupportIn Δ E → Matrix.entryMaxNorm Δ ≤ r →
      (Ω₀ + Δ).PosDef)
    (hK_rem : ∀ Δ : Matrix V V ℝ, Δ.IsHermitian → HasSupportIn Δ E → Matrix.entryMaxNorm Δ ≤ r →
      Matrix.entryMaxNorm (invRemainder Ω₀ Δ) ≤ r / (2 * kappaEta Ω₀⁻¹ E)) :
    ∃ Δ : Matrix V V ℝ, (Δ.IsHermitian ∧ HasSupportIn Δ E ∧ Matrix.entryMaxNorm Δ ≤ r) ∧
      Δ - extendSupport E ((edgeHessianBlock Ω₀⁻¹ E E)⁻¹ *ᵥ
        (fun p : E ↦ (-(Ω₀ + Δ)⁻¹ + S + lam₁ • smoothedSubgrad Ω₀ ε Δ) p.1.1 p.1.2)) = Δ := by
  let K : Set (Matrix V V ℝ) :=
    {Δ : Matrix V V ℝ | Δ.IsHermitian ∧ HasSupportIn Δ E ∧ Matrix.entryMaxNorm Δ ≤ r}
  let F : Matrix V V ℝ → Matrix V V ℝ := fun Δ ↦ Δ - extendSupport E ((edgeHessianBlock Ω₀⁻¹ E E)⁻¹
    *ᵥ (fun p : E ↦ (-(Ω₀ + Δ)⁻¹ + S + lam₁ • smoothedSubgrad Ω₀ ε Δ) p.1.1 p.1.2))
  have hK_conv : Convex ℝ K := fun Δ₁ h₁ Δ₂ h₂ a b ha hb _ ↦ ⟨(h₁.1.smul (star_trivial a)).add
    (h₂.1.smul (star_trivial b)), fun i j hij ↦ by simp [h₁.2.1 i j hij, h₂.2.1 i j hij],
    (Matrix.entryMaxNorm_add_le _ _).trans (by rw [Matrix.entryMaxNorm_smul,
      Matrix.entryMaxNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith [h₁.2.2, h₂.2.2])⟩
  have hF_cont : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨Δ, hΔ⟩ ↦ ?_
    have hinv_at : ContinuousAt (fun X : Matrix V V ℝ ↦ (Ω₀ + X)⁻¹) Δ := ContinuousAt.matrix_inv
      (continuous_const.add continuous_id).continuousAt (hK_pd Δ hΔ.1 hΔ.2.1 hΔ.2.2).det_pos.ne'
    have hG_at : ContinuousAt
        (fun X : Matrix V V ℝ ↦ -(Ω₀ + X)⁻¹ + S + lam₁ • smoothedSubgrad Ω₀ ε X) Δ :=
      (hinv_at.neg.add continuousAt_const).add
        ((continuous_smoothedSubgrad Ω₀ hε).continuousAt.const_smul lam₁)
    have hvec_at : ContinuousAt (fun X : Matrix V V ℝ ↦ (edgeHessianBlock Ω₀⁻¹ E E)⁻¹ *ᵥ
        (fun p : E ↦ (-(Ω₀ + X)⁻¹ + S + lam₁ • smoothedSubgrad Ω₀ ε X) p.1.1 p.1.2)) Δ :=
      (continuous_const.matrix_mulVec continuous_id).continuousAt.comp <| continuousAt_pi.mpr
        fun p ↦ (continuous_id.matrix_elem p.1.1 p.1.2).continuousAt.comp hG_at
    exact (continuousAt_id.sub ((continuous_extendSupport E).continuousAt.comp hvec_at)).comp
      continuous_subtype_val.continuousAt
  have hF_map : Set.MapsTo F K K := fun Δ hΔ ↦ by
    have hG_sym : (-(Ω₀ + Δ)⁻¹ + S + lam₁ • smoothedSubgrad Ω₀ ε Δ).IsHermitian :=
      ((hK_pd Δ hΔ.1 hΔ.2.1 hΔ.2.2).inv.isHermitian.neg.add hS).add
        ((isHermitian_smoothedSubgrad hΩ₀.isHermitian hΔ.1 ε).smul (star_trivial lam₁))
    have hF_supp : HasSupportIn (F Δ) E := fun i j hij ↦ by
      dsimp only [F]; rw [Matrix.sub_apply, hΔ.2.1 i j hij, extendSupport_apply_notMem _ hij,
        sub_zero]
    refine ⟨hΔ.1.sub (isHermitian_inv_edgeHessianBlock_mulVec hΩ₀.inv hE_sym hG_sym), hF_supp, ?_⟩
    let Ck := lam₁ • smoothedSubgrad Ω₀ ε Δ; let Rk := invRemainder Ω₀ Δ
    have hstep := pdw_newton_step_eq (Sigma₀ := Ω₀⁻¹) (Δ := Δ) (W := S - Ω₀⁻¹) (R := Rk) (C := Ck)
      hΩ₀.inv hΔ.2.1
    have hres := invRemainder_pdw_residual Ω₀ Δ S Ck; have hκη_pos := kappaEta_pos hΩ₀.inv hE_ne
    rw [Matrix.entryMaxNorm_le_iff]; refine ⟨hr_nn, fun i j ↦ ?_⟩
    by_cases hij : (i, j) ∈ E
    · have hF_mem : F Δ i j = ((edgeHessianBlock Ω₀⁻¹ E E)⁻¹ *ᵥ (fun p : E ↦ Rk p.1.1 p.1.2 -
          (S p.1.1 p.1.2 - Ω₀⁻¹ p.1.1 p.1.2) - Ck p.1.1 p.1.2)) ⟨(i, j), hij⟩ := by
        dsimp only [F, Matrix.sub_apply] at *; rw [extendSupport_apply_mem _ hij]
        change Δ i j - ((edgeHessianBlock Ω₀⁻¹ E E)⁻¹ *ᵥ (fun p : E ↦
          (-(Ω₀ + Δ)⁻¹ + S + Ck) p.1.1 p.1.2)) ⟨(i, j), hij⟩ = _
        rw [show (fun p : E ↦ (-(Ω₀ + Δ)⁻¹ + S + Ck) p.1.1 p.1.2) = fun p : E ↦
            (-Rk + Ω₀⁻¹ * Δ * Ω₀⁻¹ + (S - Ω₀⁻¹) + Ck) p.1.1 p.1.2 from
          funext fun p ↦ congrFun (congrFun hres p.1.1) p.1.2, ← congrFun hstep ⟨(i, j), hij⟩]
        simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]; ring
      let M := r / (2 * kappaEta Ω₀⁻¹ E) + Matrix.entryMaxNorm (S - Ω₀⁻¹) + lam₁
      have hM_nn : 0 ≤ M := add_nonneg (add_nonneg (div_nonneg hr_nn (by positivity [hκη_pos]))
        (Matrix.entryMaxNorm_nonneg _)) hlam_nn
      have hbd : ∀ q : E, |Rk q.1.1 q.1.2 - (S q.1.1 q.1.2 - Ω₀⁻¹ q.1.1 q.1.2) - Ck q.1.1 q.1.2| ≤
          M := fun q ↦ (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (add_le_add
        (add_le_add ((Matrix.abs_entry_le_entryMaxNorm _ _ _).trans (hK_rem Δ hΔ.1 hΔ.2.1 hΔ.2.2))
          (Matrix.abs_entry_le_entryMaxNorm (S - Ω₀⁻¹) q.1.1 q.1.2)) (by
            simpa [Ck, abs_mul, abs_of_nonneg hlam_nn] using mul_le_of_le_one_right hlam_nn
              ((Matrix.abs_entry_le_entryMaxNorm _ _ _).trans
                (entryMaxNorm_smoothedSubgrad_le Ω₀ hε Δ)))))
      have hmul :=
        abs_mulVec_le_lInfOpNorm_mul (edgeHessianBlock Ω₀⁻¹ E E)⁻¹ _ hM_nn hbd ⟨(i, j), hij⟩
      rw [hF_mem]; rw [← kappaEta_def] at hmul
      exact hmul.trans_eq (by dsimp only [M]; rw [hr_eq]; field_simp [hκη_pos.ne']; ring)
    · rw [hF_supp i j hij, abs_zero]; exact hr_nn
  exact TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_isHermitian_entryMaxNorm_le (HasSupportIn · E) (isClosed_hasSupportIn E) r)
    hK_conv ⟨0, Matrix.isHermitian_zero, fun _ _ _ ↦ rfl, by simp [hr_nn]⟩ hF_cont hF_map
end BrouwerStep

private lemma glasso_kkt_dual_extension {V : Type*} [Fintype V] [DecidableEq V]
    {S Ω₀ Δstar Zstar : Matrix V V ℝ} {E : Finset (V × V)} {α δ lam₁ : ℝ}
    (hS : S.IsHermitian) (hΩ₀ : Ω₀.PosDef) (hE_sym : IsSymmSupport E)
    (hdiag : ∀ i : V, (i, i) ∈ E) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hIrrep : lInfOpNorm (edgeHessianBlock Ω₀⁻¹ Eᶜ E * (edgeHessianBlock Ω₀⁻¹ E E)⁻¹) ≤ 1 - α)
    (hδ_pos : 0 < δ) (hlam : lam₁ = (8 / α) * δ) (hW : Matrix.entryMaxNorm (S - Ω₀⁻¹) ≤ δ)
    (hΔ_supp : HasSupportIn Δstar E) (hΩstar_pd : (Ω₀ + Δstar).PosDef)
    (hΩstar_supp : HasSupportIn (Ω₀ + Δstar) E)
    (hR_le : Matrix.entryMaxNorm (invRemainder Ω₀ Δstar) ≤ δ) (hZ_sym : Zstar.IsHermitian)
    (hZ_diag : ∀ i, Zstar i i = 0) (hZ_bound : Matrix.entryMaxNorm Zstar ≤ 1)
    (hZ_slack : ∀ i j, i ≠ j → Zstar i j * (Ω₀ + Δstar) i j = |(Ω₀ + Δstar) i j|)
    (hKKT_E : ∀ p ∈ E, (-(Ω₀ + Δstar)⁻¹ + S + lam₁ • Zstar) p.1 p.2 = 0) :
    ∀ Ω : Matrix V V ℝ, Ω.PosDef → Ω ≠ Ω₀ + Δstar →
      glassoObj S lam₁ (Ω₀ + Δstar) < glassoObj S lam₁ Ω := by
  let Ωstar := Ω₀ + Δstar; have hlam_pos : 0 < lam₁ := by rw [hlam]; positivity
  let Zdual : Matrix V V ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ E then Zstar i j else lam₁⁻¹ * (Ωstar⁻¹ i j - S i j)
  have hZdual_sym : Zdual.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simp only [Matrix.transpose_apply, Zdual, Matrix.of_apply]
    by_cases hij : (i, j) ∈ E
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hE_sym i j).mp hij) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]; exact hermitian_apply hZ_sym i j
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hij ((hE_sym i j).mpr h'))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        hermitian_apply hΩstar_pd.inv.isHermitian i j, hermitian_apply hS i j]
  have hKKT_all : -Ωstar⁻¹ + S + lam₁ • Zdual = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Zdual, Matrix.of_apply]
    split_ifs with hij <;> [exact hKKT_E (i, j) hij; (field_simp [hlam_pos.ne']; ring)]
  have hZdual_bound : Matrix.entryMaxNorm Zdual ≤ 1 := by
    rw [Matrix.entryMaxNorm_le_iff]; refine ⟨zero_le_one, fun i j ↦ ?_⟩
    by_cases hij : (i, j) ∈ E
    · simpa [Zdual, hij] using (Matrix.abs_entry_le_entryMaxNorm Zstar i j).trans hZ_bound
    · have hC_bound := abs_entry_compl_le_of_edgeHessian_pdw hΩ₀.inv hΔ_supp
        (invRemainder_pdw_residual Ω₀ Δstar S (lam₁ • Zdual) ▸ hKKT_all) hIrrep
        (Finset.mem_compl.mpr hij)
      have hCE_le : Matrix.entryMaxNorm (restrictMat E (lam₁ • Zdual)) ≤ lam₁ := by
        rw [Matrix.entryMaxNorm_le_iff]; refine ⟨hlam_pos.le, fun a b ↦ ?_⟩
        rw [restrictMat_apply]; split_ifs with hab
        · simpa [Zdual, hab, abs_mul, abs_of_nonneg hlam_pos.le] using mul_le_of_le_one_right
            hlam_pos.le ((Matrix.abs_entry_le_entryMaxNorm Zstar a b).trans hZ_bound)
        · simp [hlam_pos.le]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hW hR_le) hCE_le)
        (sub_nonneg.mpr hα_le)
      have hlam_eq : (1 - α) * (δ + δ + lam₁) + δ + δ = (1 - α / 2 - α ^ 2 / 4) * lam₁ := by
        rw [hlam]; field_simp [hα_pos.ne']; ring
      have hC_ij : |(lam₁ • Zdual) i j| ≤ lam₁ := by nlinarith [sq_nonneg α, hα_pos, hlam_pos.le]
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam_pos] at hC_ij
      exact (le_div_iff₀' hlam_pos).mpr hC_ij |>.trans_eq (div_self hlam_pos.ne')
  exact fun Ω hΩ hne ↦ glasso_kkt_implies_strict_min hΩstar_pd hZdual_sym
    (fun i ↦ by simp [Zdual, hdiag i, hZ_diag i]) hZdual_bound (fun i j hij ↦ by
      dsimp only [Zdual, Matrix.of_apply]; split_ifs with he
      · exact hZ_slack i j hij
      · rw [hΩstar_supp i j he, mul_zero, abs_zero]) hlam_pos.le hKKT_all hΩ hne

/-- **Single-population deterministic Graphical Lasso PDW theorem**. -/
theorem glasso_support_recovery_deterministic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {S Ω₀ : Matrix V V ℝ} {E : Finset (V × V)} {α δ lam₁ : ℝ}
    (hS : S.IsHermitian) (hΩ₀ : Ω₀.PosDef) (hsupp : ∀ i j : V, (i, j) ∈ E ↔ Ω₀ i j ≠ 0)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hIrrep : lInfOpNorm (edgeHessianBlock Ω₀⁻¹ Eᶜ E * (edgeHessianBlock Ω₀⁻¹ E E)⁻¹) ≤ 1 - α)
    (hδ_nn : 0 ≤ δ) (hlam : lam₁ = (8 / α) * δ) (hW : Matrix.entryMaxNorm (S - Ω₀⁻¹) ≤ δ)
    (hδ_le : δ ≤ min (1 / (3 * kappaSigma Ω₀⁻¹))
      (1 / (3 * (kappaSigma Ω₀⁻¹) ^ 3 * kappaEta Ω₀⁻¹ E)) /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * kappaEta Ω₀⁻¹ E)) :
    (∃! Ωstar : Matrix V V ℝ, Ωstar.PosDef ∧
      IsMinOn (glassoObj S lam₁) {M : Matrix V V ℝ | M.PosDef} Ωstar) ∧
    (∀ Ωg : Matrix V V ℝ, Ωg.PosDef →
      IsMinOn (glassoObj S lam₁) {M : Matrix V V ℝ | M.PosDef} Ωg → HasSupportIn Ωg E ∧
        Matrix.entryMaxNorm (Ωg - Ω₀) ≤ 2 * kappaEta Ω₀⁻¹ E * (1 + 8 / α) * δ) := by
  let Sigma₀ := Ω₀⁻¹; let W := S - Sigma₀; let d := (maxRowCard E : ℝ)
  let C₁ :=
    min (1 / (3 * kappaSigma Sigma₀)) (1 / (3 * (kappaSigma Sigma₀) ^ 3 * kappaEta Sigma₀ E))
  have hdiag : ∀ i : V, (i, i) ∈ E := fun i ↦ (hsupp i i).mpr hΩ₀.diag_pos.ne'
  have hd_pos : 0 < d := Nat.cast_pos.mpr (maxRowCard_pos hdiag)
  have hE_ne : E.Nonempty := let ⟨i₀⟩ := ‹Nonempty V›; ⟨(i₀, i₀), hdiag i₀⟩
  have hE_sym : IsSymmSupport E := fun i j ↦ by
    rw [hsupp i j, hsupp j i, hermitian_apply hΩ₀.isHermitian i j]
  have hΩ₀_supp : HasSupportIn Ω₀ E := fun i j hij ↦ by_contra fun h ↦ hij ((hsupp i j).mpr h)
  have hkS_pos : 0 < kappaSigma Sigma₀ := kappaSigma_pos hΩ₀.inv
  have hκη_pos : 0 < kappaEta Sigma₀ E := kappaEta_pos hΩ₀.inv hE_ne
  have h18_ge : 1 ≤ 1 + 8 / α := le_add_of_nonneg_right (by positivity)
  have h18_pos : 0 < 1 + 8 / α := by positivity
  have hlam_nn : 0 ≤ lam₁ := hlam ▸ mul_nonneg (by positivity) hδ_nn
  let r := 2 * kappaEta Sigma₀ E * (Matrix.entryMaxNorm W + lam₁)
  have hr_nn : 0 ≤ r := by positivity [hκη_pos, Matrix.entryMaxNorm_nonneg W]
  have hr_le_delta : r ≤ 2 * kappaEta Sigma₀ E * (1 + 8 / α) * δ := by
    simp only [r, hlam]; nlinarith [hW, hκη_pos]
  have h18r_le : (1 + 8 / α) * r ≤ C₁ / d := (le_div_iff₀' hd_pos).mpr ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr_le_delta h18_pos.le) hd_pos.le).trans (by linarith [(le_div_iff₀
      (by positivity [hκη_pos] : 0 < 2 * d * (1 + 8 / α) ^ 2 * kappaEta Sigma₀ E)).mp hδ_le]))
  have hr_le_inv3 : r ≤ 1 / (3 * d * kappaSigma Sigma₀) :=
    (le_mul_of_one_le_left hr_nn h18_ge).trans
      (h18r_le.trans ((div_le_div_of_nonneg_right (min_le_left _ _) hd_pos.le).trans_eq (by ring)))
  have hrem_bound : ∀ {Δ : Matrix V V ℝ}, Matrix.entryMaxNorm Δ ≤ r →
      (3 / 2) * d * (Matrix.entryMaxNorm Δ) ^ 2 * (kappaSigma Sigma₀) ^ 3 ≤
        min (r / (2 * kappaEta Sigma₀ E)) δ := fun {Δ} hΔ ↦ by
    have hr3 : r ≤ 1 / (3 * d * (1 + 8 / α) * (kappaSigma Sigma₀) ^ 3 * kappaEta Sigma₀ E) := by
      have h1 := (h18r_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) hd_pos.le)).trans_eq
        (by ring : 1 / (3 * (kappaSigma Sigma₀) ^ 3 * kappaEta Sigma₀ E) / d =
          1 / (3 * d * (kappaSigma Sigma₀) ^ 3 * kappaEta Sigma₀ E))
      rw [← le_div_iff₀' h18_pos] at h1
      exact h1.trans_eq (by field_simp [hd_pos.ne', h18_pos.ne', hkS_pos.ne', hκη_pos.ne'])
    have hstep1 : (3 / 2) * d * r * (kappaSigma Sigma₀) ^ 3 ≤ 1 / (2 * (1 + 8 / α) *
        kappaEta Sigma₀ E) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3
      (by positivity)) (by positivity [hkS_pos])).trans_eq (by field_simp [hd_pos.ne', h18_pos.ne',
        hkS_pos.ne', hκη_pos.ne'])
    have h12 : 1 / (2 * (1 + 8 / α) * kappaEta Sigma₀ E) ≤ 1 / (2 * kappaEta Sigma₀ E) :=
      one_div_le_one_div_of_le (by positivity [hκη_pos]) (by nlinarith [h18_ge, hκη_pos])
    have heq : (3 / 2) * d * r ^ 2 * (kappaSigma Sigma₀) ^ 3 =
        ((3 / 2) * d * r * (kappaSigma Sigma₀) ^ 3) * r := by ring
    exact ((by gcongr; exact Matrix.entryMaxNorm_nonneg Δ : (3 / 2) * d *
      (Matrix.entryMaxNorm Δ) ^ 2 * (kappaSigma Sigma₀) ^ 3 ≤ (3 / 2) * d * r ^ 2 *
        (kappaSigma Sigma₀) ^ 3)).trans (le_min
      (heq.trans_le ((mul_le_mul_of_nonneg_right (hstep1.trans h12) hr_nn).trans_eq (by ring)))
      (heq.trans_le ((mul_le_mul hstep1 hr_le_delta hr_nn
        (by positivity [h18_pos, hκη_pos])).trans_eq (by field_simp [h18_pos.ne', hκη_pos.ne']))))
  let K : Set (Matrix V V ℝ) :=
    {Δ : Matrix V V ℝ | Δ.IsHermitian ∧ HasSupportIn Δ E ∧ Matrix.entryMaxNorm Δ ≤ r}
  have hK_pd : ∀ Δ ∈ K, (Ω₀ + Δ).PosDef := fun Δ hΔ ↦
    posDef_add_of_lInfOpNorm_le hΩ₀ hΔ.1 hΔ.2.1 (hΔ.2.2.trans hr_le_inv3)
  have hK_rem : ∀ Δ ∈ K, Matrix.entryMaxNorm (invRemainder Ω₀ Δ) ≤
      min (r / (2 * kappaEta Sigma₀ E)) δ := fun Δ hΔ ↦
    (entryMaxNorm_invRemainder_le hΩ₀ hΔ.1 hΔ.2.1 (hΔ.2.2.trans hr_le_inv3)).trans
      (hrem_bound hΔ.2.2)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  choose Δseq hΔseq_mem hΔseq_fix using fun k : ℕ ↦ glasso_brouwer_step hS hΩ₀ hE_sym hE_ne hr_nn
    (hε_pos k) hlam_nn rfl (fun Δ h1 h2 h3 ↦ hK_pd Δ ⟨h1, h2, h3⟩)
    (fun Δ h1 h2 h3 ↦ (hK_rem Δ ⟨h1, h2, h3⟩).trans (min_le_left _ _))
  let Zseq : ℕ → Matrix V V ℝ := fun k ↦ smoothedSubgrad Ω₀ (ε k) (Δseq k)
  have hseq_mem : ∀ k : ℕ, (Δseq k, Zseq k) ∈ K ×ˢ {Z : Matrix V V ℝ | Z.IsHermitian ∧
      (∀ i : V, Z i i = 0) ∧ Matrix.entryMaxNorm Z ≤ 1} := fun k ↦
    ⟨hΔseq_mem k, isHermitian_smoothedSubgrad hΩ₀.isHermitian (hΔseq_mem k).1 (ε k),
      fun i ↦ by simp [Zseq, smoothedSubgrad], entryMaxNorm_smoothedSubgrad_le Ω₀ (hε_pos k) _⟩
  obtain ⟨⟨Δstar, Zstar⟩, ⟨hΔstar_mem, hZstar_mem⟩, φ, hφ_mono, htend⟩ :=
    ((isCompact_isHermitian_entryMaxNorm_le (HasSupportIn · E) (isClosed_hasSupportIn E) r).prod
      (isCompact_isHermitian_entryMaxNorm_le (fun Z ↦ ∀ i : V, Z i i = 0)
        ((show {Z : Matrix V V ℝ | ∀ i : V, Z i i = 0} = ⋂ i : V, {Z | Z i i = 0} by ext Z; simp)
          ▸ isClosed_iInter fun i ↦ isClosed_eq (continuous_id.matrix_elem i i) continuous_const)
        1)).tendsto_subseq hseq_mem
  have hΔstar_supp : HasSupportIn Δstar E := hΔstar_mem.2.1
  have htendΔ := continuous_fst.continuousAt.tendsto.comp htend
  have htendZ := continuous_snd.continuousAt.tendsto.comp htend
  let Ωstar := Ω₀ + Δstar; have hΩstar_pd : Ωstar.PosDef := hK_pd Δstar hΔstar_mem
  have hΩstar_supp : HasSupportIn Ωstar E := fun i j hij ↦ by
    dsimp only [Ωstar]; rw [Matrix.add_apply, hΩ₀_supp i j hij, hΔstar_supp i j hij, zero_add]
  have hΩstar_err : Matrix.entryMaxNorm (Ωstar - Ω₀) ≤ 2 * kappaEta Sigma₀ E * (1 + 8 / α) * δ :=
    by simpa only [Ωstar, add_sub_cancel_left] using hΔstar_mem.2.2.trans hr_le_delta
  have hε_tend : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := squeeze_zero
    (fun k ↦ (hε_pos (φ k)).le) (fun k ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le k)))
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hZstar_slack : ∀ i j : V, i ≠ j → Zstar i j * Ωstar i j = |Ωstar i j| := fun i j hij ↦ by
    have htend_e : Tendsto (fun k ↦ Ω₀ i j + Δseq (φ k) i j) atTop (𝓝 (Ωstar i j)) :=
      tendsto_const_nhds.add ((continuous_id.matrix_elem i j).tendsto _ |>.comp htendΔ)
    have hdiff_tend : Tendsto (fun k ↦ |Ω₀ i j + Δseq (φ k) i j| -
          Zseq (φ k) i j * (Ω₀ i j + Δseq (φ k) i j))
        atTop (𝓝 (|Ωstar i j| - Zstar i j * Ωstar i j)) := (continuous_abs.tendsto _ |>.comp
      htend_e).sub (((continuous_id.matrix_elem i j).tendsto _ |>.comp htendZ).mul htend_e)
    have hbd (k : ℕ) := smoothedSubgrad_comp_slackness_bound (Ω₀ i j + Δseq (φ k) i j)
      (hε_pos (φ k))
    have hZ_eq (k : ℕ) : Zseq (φ k) i j = (Ω₀ i j + Δseq (φ k) i j) /
        Real.sqrt ((Ω₀ i j + Δseq (φ k) i j) ^ 2 + ε (φ k) ^ 2) := by
      simp [Zseq, smoothedSubgrad, hij]
    simp_rw [← hZ_eq] at hbd
    linarith [le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0 : ℝ))) hdiff_tend
        (Filter.Eventually.of_forall fun k ↦ (hbd k).1),
      le_of_tendsto_of_tendsto hdiff_tend hε_tend (Filter.Eventually.of_forall fun k ↦ (hbd k).2)]
  have hKKT_E : ∀ p ∈ E, (-(Ωstar)⁻¹ + S + lam₁ • Zstar) p.1 p.2 = 0 := fun p hp ↦ by
    have hstep_zero (k : ℕ) : (-(Ω₀ + Δseq k)⁻¹ + S + lam₁ • Zseq k) p.1 p.2 = 0 := by
      have hsub0 := congrArg (Δseq k - ·) (hΔseq_fix k); rw [sub_sub_cancel, sub_self] at hsub0
      have hvec0 : (edgeHessianBlock Sigma₀ E E)⁻¹ *ᵥ (fun q : E ↦
          (-(Ω₀ + Δseq k)⁻¹ + S + lam₁ • Zseq k) q.1.1 q.1.2) = 0 := by
        ext q; simpa [extendSupport_apply_mem _ q.2] using congrFun (congrFun hsub0 q.1.1) q.1.2
      exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr
        (isUnit_edgeHessianBlock hΩ₀.inv E))) (hvec0.trans (Matrix.mulVec_zero _).symm)) ⟨p, hp⟩
    have htend_G : Tendsto (fun k ↦ (-(Ω₀ + Δseq (φ k))⁻¹ + S + lam₁ • Zseq (φ k)) p.1 p.2)
        atTop (𝓝 ((-(Ωstar)⁻¹ + S + lam₁ • Zstar) p.1 p.2)) :=
      (continuous_id.matrix_elem p.1 p.2).tendsto _ |>.comp ((((ContinuousAt.matrix_inv
        continuousAt_id hΩstar_pd.det_pos.ne').tendsto.comp (tendsto_const_nhds.add
          htendΔ)).neg.add tendsto_const_nhds).add (tendsto_const_nhds.smul htendZ))
    exact tendsto_nhds_unique htend_G (by simp [hstep_zero])
  have hΩstar_strict : ∀ Ω : Matrix V V ℝ, Ω.PosDef → Ω ≠ Ωstar →
      glassoObj S lam₁ Ωstar < glassoObj S lam₁ Ω := by
    rcases eq_or_lt_of_le hδ_nn with rfl | hδ_pos
    · have hW0 : S - Ω₀⁻¹ = 0 := eq_zero_of_entryMaxNorm_le_zero hW
      have hΔ0 : Δstar = 0 := eq_zero_of_entryMaxNorm_le_zero
        (by simpa [r, W, Sigma₀, hW0, hlam] using hΔstar_mem.2.2)
      exact fun Ω hΩ hne ↦ glasso_kkt_implies_strict_min hΩstar_pd hZstar_mem.1 hZstar_mem.2.1
        hZstar_mem.2.2 hZstar_slack hlam_nn (by rw [show Ωstar = Ω₀ by simp [Ωstar, hΔ0],
          sub_eq_zero.mp hW0, show lam₁ = 0 by simp [hlam], zero_smul, add_zero, neg_add_cancel])
        hΩ hne
    · exact glasso_kkt_dual_extension hS hΩ₀ hE_sym hdiag hα_pos hα_le hIrrep hδ_pos hlam hW
        hΔstar_supp hΩstar_pd hΩstar_supp ((hK_rem Δstar hΔstar_mem).trans (min_le_right _ _))
        hZstar_mem.1 hZstar_mem.2.1 hZstar_mem.2.2 hZstar_slack hKKT_E
  have huniq : ∀ Ωg : Matrix V V ℝ, Ωg.PosDef →
      IsMinOn (glassoObj S lam₁) {M : Matrix V V ℝ | M.PosDef} Ωg → Ωg = Ωstar := fun Ωg h1 h2 ↦
    by_contra fun hne ↦ (hΩstar_strict Ωg h1 hne).not_ge ((isMinOn_iff.mp h2) Ωstar hΩstar_pd)
  exact ⟨⟨Ωstar, ⟨hΩstar_pd, isMinOn_iff.mpr fun M hM ↦ by
      by_cases h : M = Ωstar <;> [subst h; exact (hΩstar_strict M hM h).le]; exact le_rfl⟩,
    fun Ωg ⟨h1, h2⟩ ↦ huniq Ωg h1 h2⟩,
    fun Ωg h1 h2 ↦ by rw [huniq Ωg h1 h2]; exact ⟨hΩstar_supp, hΩstar_err⟩⟩

/-- Uniform multi-population sample-size deviation threshold for graphical lasso recovery. -/
def glassoSampleThreshold {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (v₀ : ι → ℝ) (α : ℝ) : ℝ :=
  min (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ kappaEta (Ω₀ l)⁻¹ E)))
    (Finset.univ.inf' Finset.univ_nonempty fun l ↦ (v₀ l)⁻¹)
lemma glassoSampleThreshold_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (v₀ : ι → ℝ) (α : ℝ) :
    glassoSampleThreshold Ω₀ E v₀ α = min (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ)
      * (1 + 8 / α) ^ 2 * Finset.univ.sup' Finset.univ_nonempty (fun l ↦ kappaEta (Ω₀ l)⁻¹ E)))
      (Finset.univ.inf' Finset.univ_nonempty fun l ↦ (v₀ l)⁻¹) := rfl

/-- Positivity of `glassoSampleThreshold` on nonempty finite index types. -/
lemma glassoSampleThreshold_pos {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {v₀ : ι → ℝ} {α : ℝ}
    (hΩ₀ : ArePosDef Ω₀) (hsupp : HasCommonSupport Ω₀ E) (hv₀ : ∀ l, 0 < v₀ l) (hα : 0 < α) :
    0 < glassoSampleThreshold Ω₀ E v₀ α := by
  obtain ⟨l₀⟩ := ‹Nonempty ι›; obtain ⟨i₀⟩ := ‹Nonempty V›
  have hE_ne : E.Nonempty := ⟨(i₀, i₀), (hsupp l₀ i₀ i₀).mpr (hΩ₀ l₀).diag_pos.ne'⟩
  have := maxRowCard_pos_of_commonSupport hsupp hΩ₀; have := constC1_pos (fun l ↦ (hΩ₀ l).inv) hE_ne
  have := (kappaEta_pos (hΩ₀ l₀).inv hE_ne).trans_le
    (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ l₀))
  rw [glassoSampleThreshold_def]
  exact lt_min (by positivity) (by rw [Finset.lt_inf'_iff]; exact fun l _ ↦ inv_pos.mpr (hv₀ l))

/-- Symmetry of the empirical sample covariance matrix `sampleCovMat`. -/
lemma isHermitian_sampleCovMat {Ω V : Type*} (n : ℕ) (X : Fin n → Ω → (V → ℝ)) (ω : Ω) :
    (sampleCovMat n X ω).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [sampleCovMat_apply, mul_comm]

/-- Null-measurability of the entrywise sup-norm tail event `{ω | t ≤ ‖S ω - A‖_∞}`. -/
lemma nullMeasurableSet_entryMaxNorm_ge {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    {ℙ : Measure Ω} {S : Ω → Matrix V V ℝ} (hS : AEMeasurable S ℙ) (A : Matrix V V ℝ) (t : ℝ) :
    NullMeasurableSet {ω | t ≤ Matrix.entryMaxNorm (S ω - A)} ℙ :=
  nullMeasurableSet_le aemeasurable_const ((Matrix.continuous_entryMaxNorm.comp
    (continuous_id.sub continuous_const)).measurable.comp_aemeasurable hS)

section Lemma011
variable {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [hProb : IsProbabilityMeasure ℙ]
  [Fintype V] [DecidableEq V] [hV_ne : Nonempty V] [Fintype ι] [Nonempty ι]
  {S Ωg : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
  {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {α gamma : ℝ} (hΩ₀ : ArePosDef Ω₀) (hsupp : HasCommonSupport Ω₀ E)
  (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α)
  (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀) (hS_sym : ∀ l ω, (S l ω).IsHermitian)
  (hS_meas : ∀ l, AEMeasurable (S l) ℙ) (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
  (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
  (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
  (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
  (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
    (Fintype.card V : ℝ) ^ gamma}) (hn : ∀ l, sampleThresholdN f
    (glassoSampleThreshold Ω₀ E v₀ α) ((Fintype.card V : ℝ) ^ gamma) < n l)

omit hProb in
include hV_ne hΩ₀ hsupp hIrrep htail hS_sym hmono hbdd_n hn in
private lemma lemma_0_1_1_good (l : ι) (ω : Ω) {delta : ℝ}
    (hdelta : delta = Finset.univ.sup' Finset.univ_nonempty
      (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)))
    (hW : Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta)
    (hΩg : (Ωg l ω).PosDef ∧ IsMinOn (glassoObj (S l ω) ((8 / α) * delta))
      {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) : HasSupportIn (Ωg l ω) E ∧
      Matrix.entryMaxNorm (Ωg l ω - Ω₀ l) ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta := by
  subst hdelta; obtain ⟨i₀⟩ := ‹Nonempty V›
  have hE_ne : E.Nonempty := ⟨(i₀, i₀), (hsupp l i₀ i₀).mpr (hΩ₀ l).diag_pos.ne'⟩
  have hC1 := constC1_le (fun l' ↦ (Ω₀ l')⁻¹) E l
  have hs := Finset.le_sup' (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
    (Finset.mem_univ l)
  have hδ_bound : Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ tailDeviationDelta f (n l')
      ((Fintype.card V : ℝ) ^ gamma)) ≤ min (1 / (3 * kappaSigma (Ω₀ l)⁻¹)) (1 / (3 *
      (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) / (2 * (maxRowCard E : ℝ) *
      (1 + 8 / α) ^ 2 * kappaEta (Ω₀ l)⁻¹ E) := by
    have := hIrrep.1; have := kappaEta_pos (hΩ₀ l).inv hE_ne
    have : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hΩ₀)
    have := Finset.le_sup' (fun l' ↦ kappaEta (Ω₀ l')⁻¹ E) (Finset.mem_univ l)
    exact (Finset.sup'_le _ _ fun l' _ ↦ tailDeviationDelta_le_of_sampleThresholdN_lt
      (glassoSampleThreshold_pos hΩ₀ hsupp htail.1 hIrrep.1) hbdd_n (hmono l')
      (hn l')).trans ((min_le_left _ _).trans (div_le_div₀
        ((constC1_pos (fun l' ↦ (hΩ₀ l').inv) hE_ne).le.trans hC1) hC1 (by positivity)
        (by gcongr)))
  exact (glasso_support_recovery_deterministic (hS_sym l ω) (hΩ₀ l) (hsupp l) hIrrep.1
    hIrrep.2.1 (hIrrep.2.2 l) ((tailDeviationDelta_nonneg f (n l) _).trans hs) rfl hW
    hδ_bound).2 (Ωg l ω) hΩg.1 hΩg.2

include hV_ne hΩ₀ hsupp hIrrep hmono hbdd_n hn in
private lemma tailDeviationDelta_le_inv_v0 (hv₀ : ∀ l, 0 < v₀ l) (l l' : ι) :
    tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹ :=
  (tailDeviationDelta_le_of_sampleThresholdN_lt (glassoSampleThreshold_pos hΩ₀ hsupp hv₀ hIrrep.1)
    hbdd_n (hmono l) (hn l)).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _)))

include hProb hV_ne hΩ₀ hsupp hIrrep htail hS_sym hS_meas hcont hmono hδ_pos hδ_bdd hbdd_n hn

/-- Single-population graphical lasso support inclusion and sup-norm error bound with probability
at least `1 - p ^ (2 - gamma)`. -/
theorem lemma_0_1_1_single_err (l : ι)
    (hΩg : ∀ ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) → (Ωg l ω).PosDef ∧
      IsMinOn (glassoObj (S l ω) ((8 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))))
        {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    let delta := Finset.univ.sup' Finset.univ_nonempty
      (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
    1 - (Fintype.card V : ℝ) ^ (2 - gamma) ≤ ℙ.real {ω | HasSupportIn (Ωg l ω) E ∧
      Matrix.entryMaxNorm (Ωg l ω - Ω₀ l) ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta} := by
  intro delta
  have hpt := measureReal_entryMaxNorm_sub_ge_tailDeviationDelta_le htail l (hS_meas l) (hcont l)
    (hmono l) (hδ_pos l) (hδ_bdd l) (tailDeviationDelta_le_inv_v0 hΩ₀ hsupp hIrrep hmono
      hbdd_n hn htail.1 l)
  set B : Set Ω := {ω | tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
    Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)}
  refine le_trans (by rw [probReal_compl_eq_one_sub₀ (nullMeasurableSet_entryMaxNorm_ge
    (hS_meas l) _ _)]; linarith) (measureReal_mono fun ω hω ↦ ?_)
  have hW := (show Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) < tailDeviationDelta f (n l)
    ((Fintype.card V : ℝ) ^ gamma) by simpa [B] using hω).le.trans
      (Finset.le_sup' (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
        (Finset.mem_univ l))
  exact lemma_0_1_1_good hΩ₀ hsupp hIrrep htail hS_sym hmono hbdd_n hn l ω rfl hW (hΩg ω hW)

/-- Single-population graphical lasso support inclusion `ℙ(HasSupportIn (Ωg l ω) E) ≥ 1 -
p ^ (2 - gamma)`. -/
theorem lemma_0_1_1_single (l : ι)
    (hΩg : ∀ ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) → (Ωg l ω).PosDef ∧
      IsMinOn (glassoObj (S l ω) ((8 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))))
        {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    1 - (Fintype.card V : ℝ) ^ (2 - gamma) ≤ ℙ.real {ω | HasSupportIn (Ωg l ω) E} :=
  (lemma_0_1_1_single_err hΩ₀ hsupp hIrrep htail hS_sym hS_meas hcont hmono hδ_pos hδ_bdd
    hbdd_n hn l hΩg).trans (measureReal_mono fun _ h ↦ h.1)

/-- Simultaneous multi-population graphical lasso support inclusion and sup-norm error bound with
probability at least `1 - L * p ^ (2 - gamma)`. -/
theorem lemma_0_1_1_union_err
    (hΩg : ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) → (Ωg l ω).PosDef ∧
      IsMinOn (glassoObj (S l ω) ((8 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))))
        {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    let delta := Finset.univ.sup' Finset.univ_nonempty
      (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤ ℙ.real {ω | ∀ l,
      HasSupportIn (Ωg l ω) E ∧
      Matrix.entryMaxNorm (Ωg l ω - Ω₀ l) ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta} := by
  intro delta
  have hpt := measureReal_exists_entryMaxNorm_sub_ge_le htail hS_meas hcont hmono hδ_pos hδ_bdd
    (tailDeviationDelta_le_inv_v0 hΩ₀ hsupp hIrrep hmono hbdd_n hn htail.1)
  set B : Set Ω := {ω | ∃ l : ι, tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
    Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)}
  have hB : NullMeasurableSet B ℙ := (show B = ⋃ l ∈ (Finset.univ : Finset ι), {ω |
    tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ Matrix.entryMaxNorm (S l ω -
    (Ω₀ l)⁻¹)} by ext ω; simp [B]) ▸ NullMeasurableSet.biUnion (Finset.countable_toSet _)
      fun l _ ↦ nullMeasurableSet_entryMaxNorm_ge (hS_meas l) _ _
  refine le_trans (by rw [probReal_compl_eq_one_sub₀ hB]; linarith)
    (measureReal_mono fun ω hω l ↦ ?_)
  have hW := (lt_of_not_ge fun hle ↦ hω (by simpa [B] using ⟨l, hle⟩)).le.trans
    (Finset.le_sup' (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
      (Finset.mem_univ l))
  exact lemma_0_1_1_good hΩ₀ hsupp hIrrep htail hS_sym hmono hbdd_n hn l ω rfl hW (hΩg l ω hW)

/-- Simultaneous multi-population graphical lasso support inclusion
`ℙ(∀ l, HasSupportIn (Ωg l ω) E) ≥ 1 - L * p ^ (2 - gamma)`. -/
theorem lemma_0_1_1_union
    (hΩg : ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) → (Ωg l ω).PosDef ∧
      IsMinOn (glassoObj (S l ω) ((8 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))))
        {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l, HasSupportIn (Ωg l ω) E} :=
  (lemma_0_1_1_union_err hΩ₀ hsupp hIrrep htail hS_sym hS_meas hcont hmono hδ_pos hδ_bdd
    hbdd_n hn hΩg).trans (measureReal_mono fun _ h l ↦ (h l).1)

/-- Exact support recovery across all populations under minimum nonzero signal separation. -/
theorem lemma_0_1_1_exact_support
    (hmin_sig : ∀ l, ∀ p ∈ E, 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * Finset.univ.sup'
        Finset.univ_nonempty (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))
      < |Ω₀ l p.1 p.2|)
    (hΩg : ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) → (Ωg l ω).PosDef ∧
      IsMinOn (glassoObj (S l ω) ((8 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun l' ↦ tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))))
        {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l i j, (i, j) ∈ E ↔ Ωg l ω i j ≠ 0} := by
  refine (lemma_0_1_1_union_err hΩ₀ hsupp hIrrep htail hS_sym hS_meas hcont hmono hδ_pos hδ_bdd
    hbdd_n hn hΩg).trans (measureReal_mono fun ω hω l i j ↦ ⟨fun hij h0 ↦ ?_,
      fun hne ↦ by_contra fun hnot ↦ hne ((hω l).1 i j hnot)⟩)
  have hdiff := (Matrix.abs_entry_le_entryMaxNorm (Ωg l ω - Ω₀ l) i j).trans (hω l).2
  rw [Matrix.sub_apply, h0, zero_sub, abs_neg] at hdiff; exact (hmin_sig l (i, j) hij).not_ge hdiff

end Lemma011
end SinglePopGlasso
end Papers.arxiv_2607_23577
