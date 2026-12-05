module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16481.MainResults

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prior-Bound Limits as `σ → ∞` (Section III) and Zero-Data Prior Bound (Appendix D)

This module formalizes the prior-bound limit discussion of Section III (`main.tex:515–516`) and
the zero-data (`N = 0`) prior bound characterization of Appendix D (`main.tex:1107–1111`) of
Lahr et al. (2026), *Optimal uncertainty bounds for multivariate kernel regression under bounded
noise: A Gaussian process-based dual function* (`arXiv:2603.16481v3`), under standard Lean axioms:

- `tendsto_gramMat_inv_atTop` and `tendsto_dualBound_atTop`: convergence of `\hat{K}_σ⁻¹ → 0` and
  `\overline{f}^σ_h(x_{N+1}) → Γ_f √(hᵀ k(x_{N+1}, x_{N+1}) h)` along isotropic rays
  `σ = s 1_{n_con}` as `s → +∞`.
- `tendsto_gramMat_inv_pi_atTop` and `tendsto_dualBound_pi_atTop`: full multivariate convergence
  along the product filter `Filter.pi (fun _ : Fin n_con ↦ atTop)` as every component
  `σ_j → +∞` independently.
- `infDimWorstCaseBound_zero_eq_prior`: exact equality between the `N = 0` worst-case bound
  `\overline{f}_h(x_{N+1})` and the prior RKHS bound `Γ_f √(hᵀ k(x_{N+1}, x_{N+1}) h)`.
-/

public section

open InnerProductSpace Matrix Set Filter
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

section PriorBoundLimit

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

private theorem tendsto_finset_prod_filter {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun t ↦ ∏ i ∈ s, f i t) l (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_filter {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_matrix_det_atTop {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M₀ : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, Tendsto (fun s ↦ M s i j) atTop (𝓝 (M₀ i j))) :
    Tendsto (fun s ↦ (M s).det) atTop (𝓝 M₀.det) := by
  simp only [Matrix.det_apply]
  refine tendsto_finset_sum_filter Finset.univ fun τ _ ↦ ?_
  exact (tendsto_finset_prod_filter Finset.univ fun i _ ↦ hM (τ i) i).const_smul _

private theorem tendsto_matrix_adjugate_atTop {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M₀ : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, Tendsto (fun s ↦ M s i j) atTop (𝓝 (M₀ i j))) (a b : Fin n) :
    Tendsto (fun s ↦ (M s).adjugate a b) atTop (𝓝 (M₀.adjugate a b)) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine tendsto_finset_sum_filter Finset.univ fun τ _ ↦ ?_
  refine Tendsto.const_smul ?_ _
  refine tendsto_finset_prod_filter Finset.univ fun i _ ↦ ?_
  by_cases htb : τ i = b
  · simp only [Matrix.updateRow_apply, htb, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [Matrix.updateRow_apply, htb, ↓reduceIte]
    exact hM (τ i) i

/-- As `s → +∞` with isotropic `σ = s 1_{n_con}`, the inverse projected Gram matrix
`\hat{K}_{s 1_{n_con}}⁻¹` converges entrywise to `0`. -/
theorem tendsto_gramMat_inv_atTop (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpd : (∑ j, P_w j).PosDef) (a b : Fin N) :
    Tendsto (fun s : ℝ ↦ (gramMat H x c P_w (fun _ ↦ s))⁻¹ a b) atTop (𝓝 0) := by
  let P_sum : Matrix (Fin N) (Fin N) ℝ := ∑ j : Fin n_con, P_w j
  let K_proj : Matrix (Fin N) (Fin N) ℝ :=
    (measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c
  let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ P_sum⁻¹ + (s⁻¹ ^ 2) • K_proj
  have hP_mul_inv : P_sum * P_sum⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P_sum).mp hpd.isUnit)
  have hcov_eq : ∀ {s : ℝ}, s ≠ 0 →
      noiseCovMat P_w (fun _ ↦ s) = (s ^ 2) • P_sum⁻¹ := by
    intro s hs
    have hprec : noisePrecMat P_w (fun _ ↦ s) = (s⁻¹ ^ 2) • P_sum := by
      simp only [noisePrecMat_def, P_sum, Finset.smul_sum]
    rw [noiseCovMat_def, hprec]
    refine Matrix.inv_eq_right_inv (A := (s⁻¹ ^ 2) • P_sum) (B := (s ^ 2) • P_sum⁻¹) ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_mul_inv,
      ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_smul]
  have hgram_inv_eq : ∀ {s : ℝ}, s ≠ 0 →
      (gramMat H x c P_w (fun _ ↦ s))⁻¹ = (s⁻¹ ^ 2) • (M s)⁻¹ := by
    intro s hs
    have hgram : gramMat H x c P_w (fun _ ↦ s) = (s ^ 2) • M s := by
      rw [gramMat_def, hcov_eq hs]
      dsimp only [K_proj, M]
      rw [smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_smul, add_comm]
    rw [hgram]
    refine Matrix.inv_eq_right_inv (A := (s ^ 2) • M s) (B := (s⁻¹ ^ 2) • (M s)⁻¹) ?_
    have hM_mul : M s * (M s)⁻¹ = 1 := by
      have hM_eq : M s = (s⁻¹ ^ 2) • gramMat H x c P_w (fun _ ↦ s) := by
        rw [hgram, smul_smul, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_smul]
      have hK_psd : K_proj.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v ↦ ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [K_proj, transpose_mul, transpose_transpose]
          have hh := kernelBlockMat_isHermitian H x
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
          rw [hh, Matrix.mul_assoc]
        · simp only [star_trivial]
          have hquad : v ⬝ᵥ (K_proj *ᵥ v) =
              (measBlockMat c *ᵥ v) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ v)) := by
            simp only [K_proj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
          rw [hquad]
          simpa using (kernelBlockMat_posSemidef H x).dotProduct_mulVec_nonneg
            (measBlockMat c *ᵥ v)
      have hG_unit : IsUnit (gramMat H x c P_w (fun _ ↦ s)) := by
        rw [show gramMat H x c P_w (fun _ ↦ s) = K_proj + (s ^ 2) • P_sum⁻¹ by
          rw [gramMat_def, hcov_eq hs]]
        exact (Matrix.PosDef.posSemidef_add hK_psd (hpd.inv.smul (sq_pos_of_ne_zero hs))).isUnit
      have hM_unit : IsUnit (M s) := by
        rw [hM_eq]
        exact IsUnit.smul (Units.mk0 (s⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hs))) hG_unit
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM_mul,
      ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_smul]
  have hinv_sq_zero : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2) atTop (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ 2) = 0 := zero_pow two_ne_zero
    rw [← h0]
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hM_tendsto : ∀ i j, Tendsto (fun s : ℝ ↦ M s i j) atTop (𝓝 (P_sum⁻¹ i j)) := by
    intro i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using tendsto_const_nhds.add (hinv_sq_zero.mul tendsto_const_nhds)
  have hPinv_det_ne : (P_sum⁻¹).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P_sum⁻¹).mp hpd.inv.isUnit)
  have hMinv_tendsto :
      Tendsto (fun s : ℝ ↦ (M s)⁻¹ a b) atTop (𝓝 ((P_sum⁻¹)⁻¹ a b)) := by
    have hformula : ∀ s, (M s)⁻¹ a b = (M s).det⁻¹ * (M s).adjugate a b := fun s ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    have hformula0 : (P_sum⁻¹)⁻¹ a b = (P_sum⁻¹).det⁻¹ * (P_sum⁻¹).adjugate a b := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    simp_rw [hformula]
    rw [hformula0]
    exact ((tendsto_matrix_det_atTop hM_tendsto).inv₀ hPinv_det_ne).mul
      (tendsto_matrix_adjugate_atTop hM_tendsto a b)
  have hev : (fun s : ℝ ↦ (gramMat H x c P_w (fun _ ↦ s))⁻¹ a b) =ᶠ[atTop]
      fun s : ℝ ↦ s⁻¹ ^ 2 * (M s)⁻¹ a b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hgram_inv_eq (ne_of_gt hs), Matrix.smul_apply, smul_eq_mul]
  refine Tendsto.congr' hev.symm ?_
  simpa using hinv_sq_zero.mul hMinv_tendsto

private lemma dotProduct_sq_le_quad_mul_inv_quad {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (v : Fin N → ℝ) :
    (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hA_mul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hA_inv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAinv_sym : (A⁻¹)ᵀ = A⁻¹ := by
    have hh := hA.inv.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hquad_t : ∀ t : ℝ,
      0 ≤ (v ⬝ᵥ (A *ᵥ v)) + 2 * t * (v ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
    intro t
    let z : Fin N → ℝ := v + t • (A⁻¹ *ᵥ v)
    have hz_nn : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg z
    have hAz : A *ᵥ z = A *ᵥ v + t • v := by
      simp only [z, mulVec_add, mulVec_smul, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
    have hcross : (A⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hAinv_sym,
        Matrix.vecMul_vecMul, hA_inv_mul, Matrix.vecMul_one]
    have hsym_v : (A⁻¹ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (A⁻¹ *ᵥ v) := dotProduct_comm _ _
    have hexp : z ⬝ᵥ (A *ᵥ z) =
        (v ⬝ᵥ (A *ᵥ v)) + 2 * t * (v ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
      rw [hAz]
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hcross, hsym_v]
      ring
    linarith
  have hinv_pos : 0 < v ⬝ᵥ (A⁻¹ *ᵥ v) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hA.inv).2 hv
  have ht := hquad_t (-(v ⬝ᵥ v) / (v ⬝ᵥ (A⁻¹ *ᵥ v)))
  have hmul := mul_nonneg ht hinv_pos.le
  have hne : v ⬝ᵥ (A⁻¹ *ᵥ v) ≠ 0 := ne_of_gt hinv_pos
  have hsimp :
      ((v ⬝ᵥ (A *ᵥ v)) + 2 * (-(v ⬝ᵥ v) / (v ⬝ᵥ (A⁻¹ *ᵥ v))) * (v ⬝ᵥ v) +
        (-(v ⬝ᵥ v) / (v ⬝ᵥ (A⁻¹ *ᵥ v))) ^ 2 * (v ⬝ᵥ (A⁻¹ *ᵥ v))) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) =
      (v ⬝ᵥ (A *ᵥ v)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) - (v ⬝ᵥ v) ^ 2 := by
    field_simp [hne]
    ring
  linarith

/-- As all noise parameters `σ_j → +∞` independently (`Filter.pi (fun _ ↦ atTop)`), the inverse
projected Gram matrix `\hat{K}_σ⁻¹` converges entrywise to `0`. -/
theorem tendsto_gramMat_inv_pi_atTop (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef) (a b : Fin N) :
    Tendsto (fun σ : Fin n_con → ℝ ↦ (gramMat H x c P_w σ)⁻¹ a b)
      (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
  let P_sum : Matrix (Fin N) (Fin N) ℝ := ∑ k : Fin n_con, P_w k
  let C : ℝ := (∑ i : Fin N, ∑ j : Fin N, |P_sum i j|) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |P_sum i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hPsum_le : ∀ v : Fin N → ℝ, v ⬝ᵥ (P_sum *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
    intro v
    have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
    have hcoord_le : ∀ k : Fin N, (v k) ^ 2 ≤ v ⬝ᵥ v := fun k ↦ by
      rw [dotProduct]
      simpa only [sq] using
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ k)
    have hquad_le : v ⬝ᵥ (P_sum *ᵥ v) ≤ (∑ i : Fin N, ∑ j : Fin N, |P_sum i j|) * (v ⬝ᵥ v) := by
      have hlhs : v ⬝ᵥ (P_sum *ᵥ v) = ∑ i : Fin N, ∑ j : Fin N, v i * (P_sum i j * v j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
      have hrhs : (∑ i : Fin N, ∑ j : Fin N, |P_sum i j|) * (v ⬝ᵥ v) =
          ∑ i : Fin N, ∑ j : Fin N, |P_sum i j| * (v ⬝ᵥ v) := by
        simp only [Finset.sum_mul]
      rw [hlhs, hrhs]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have habs : v i * (P_sum i j * v j) ≤ |P_sum i j| * (|v i| * |v j|) := by
        calc v i * (P_sum i j * v j)
            ≤ |v i * (P_sum i j * v j)| := le_abs_self _
          _ = |P_sum i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      have hamgm : |v i| * |v j| ≤ v ⬝ᵥ v := by
        have hsq : |v i| * |v j| ≤ (|v i| ^ 2 + |v j| ^ 2) / 2 := by
          nlinarith [sq_nonneg (|v i| - |v j|)]
        rw [sq_abs, sq_abs] at hsq
        linarith [hcoord_le i, hcoord_le j]
      exact habs.trans (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _))
    have hC_ge : (∑ i : Fin N, ∑ j : Fin N, |P_sum i j|) * (v ⬝ᵥ v) ≤ C * (v ⬝ᵥ v) := by
      dsimp only [C]
      nlinarith
    exact hquad_le.trans hC_ge
  have hentry_bound : ∀ {M : ℝ}, 0 < M → ∀ {σ : Fin n_con → ℝ}, (∀ j, M ≤ σ j) →
      |(gramMat H x c P_w σ)⁻¹ a b| ≤ C / M ^ 2 := by
    intro M hM σ hσM
    have hσ : PosNoiseParams σ := fun j ↦ lt_of_lt_of_le hM (hσM j)
    let A := noisePrecMat P_w σ
    let G := gramMat H x c P_w σ
    have hA_pd : A.PosDef := noisePrecMat_posDef hpsd hpd hσ
    have hG_pd : G.PosDef := gramMat_posDef H x c hpsd hpd hσ
    have hA_le : ∀ v : Fin N → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ (C / M ^ 2) * (v ⬝ᵥ v) := by
      intro v
      have hsum_eq : v ⬝ᵥ (A *ᵥ v) = ∑ j : Fin n_con, (σ j)⁻¹ ^ 2 * (v ⬝ᵥ (P_w j *ᵥ v)) := by
        simp only [A, noisePrecMat_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
      have hterm_le : ∀ j : Fin n_con,
          (σ j)⁻¹ ^ 2 * (v ⬝ᵥ (P_w j *ᵥ v)) ≤ M⁻¹ ^ 2 * (v ⬝ᵥ (P_w j *ᵥ v)) := by
        intro j
        have hq_nn : 0 ≤ v ⬝ᵥ (P_w j *ᵥ v) := by
          simpa using (hpsd j).dotProduct_mulVec_nonneg v
        have hinv_le : (σ j)⁻¹ ≤ M⁻¹ := inv_anti₀ hM (hσM j)
        have hsq_le : (σ j)⁻¹ ^ 2 ≤ M⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (hσ j).le) hinv_le 2
        exact mul_le_mul_of_nonneg_right hsq_le hq_nn
      calc v ⬝ᵥ (A *ᵥ v)
          = ∑ j : Fin n_con, (σ j)⁻¹ ^ 2 * (v ⬝ᵥ (P_w j *ᵥ v)) := hsum_eq
        _ ≤ ∑ j : Fin n_con, M⁻¹ ^ 2 * (v ⬝ᵥ (P_w j *ᵥ v)) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = M⁻¹ ^ 2 * (v ⬝ᵥ (P_sum *ᵥ v)) := by
            rw [← Finset.mul_sum]
            simp only [P_sum, Matrix.sum_mulVec, dotProduct_sum]
        _ ≤ M⁻¹ ^ 2 * (C * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left (hPsum_le v) (sq_nonneg _)
        _ = (C / M ^ 2) * (v ⬝ᵥ v) := by rw [inv_pow, div_eq_mul_inv]; ring
    have hAinv_ge : ∀ v : Fin N → ℝ, (M ^ 2 / C) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      have hvv_pos : 0 < v ⬝ᵥ v := by
        have hne : ∃ k : Fin N, v k ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨k, hk⟩ := hne
        have h1 : 0 < v k * v k := mul_self_pos.mpr hk
        have h2 : v k * v k ≤ v ⬝ᵥ v :=
          Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ k)
        linarith
      have hcs := dotProduct_sq_le_quad_mul_inv_quad hA_pd v
      have hinv_nn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
        simpa using hA_pd.inv.posSemidef.dotProduct_mulVec_nonneg v
      have h1 : (v ⬝ᵥ v) ^ 2 ≤ ((C / M ^ 2) * (v ⬝ᵥ v)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) :=
        hcs.trans (mul_le_mul_of_nonneg_right (hA_le v) hinv_nn)
      have h2 : v ⬝ᵥ v ≤ (C / M ^ 2) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
        nlinarith [hvv_pos]
      have hfac_pos : 0 < M ^ 2 / C := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 hfac_pos.le
      have hcancel : (M ^ 2 / C) * ((C / M ^ 2) * (v ⬝ᵥ (A⁻¹ *ᵥ v))) = v ⬝ᵥ (A⁻¹ *ᵥ v) := by
        have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hM)
        have hCne : C ≠ 0 := ne_of_gt hC_pos
        field_simp [hM2, hCne]
      linarith
    have hG_ge : ∀ v : Fin N → ℝ, (M ^ 2 / C) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v) := by
      intro v
      have hK_nn :
          0 ≤ v ⬝ᵥ (((measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c) *ᵥ v) := by
        have hquad :
            v ⬝ᵥ (((measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c) *ᵥ v) =
              (measBlockMat c *ᵥ v) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ v)) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hquad]
        simpa using (kernelBlockMat_posSemidef H x).dotProduct_mulVec_nonneg (measBlockMat c *ᵥ v)
      have hG_split : v ⬝ᵥ (G *ᵥ v) =
          v ⬝ᵥ (((measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c) *ᵥ v) +
            v ⬝ᵥ (A⁻¹ *ᵥ v) := by
        simp only [G, gramMat_def, noiseCovMat_def, A, add_mulVec, dotProduct_add]
      linarith [hAinv_ge v]
    have hGinv_le : ∀ u : Fin N → ℝ, u ⬝ᵥ (G⁻¹ *ᵥ u) ≤ (C / M ^ 2) * (u ⬝ᵥ u) := by
      intro u
      let w : Fin N → ℝ := G⁻¹ *ᵥ u
      have hG_mul : G * G⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hG_pd.isUnit)
      have hGw : G *ᵥ w = u := by
        simp only [w, Matrix.mulVec_mulVec, hG_mul, Matrix.one_mulVec]
      have hwGw : w ⬝ᵥ (G *ᵥ w) = u ⬝ᵥ w := by rw [hGw, dotProduct_comm]
      have huw_nn : 0 ≤ u ⬝ᵥ w := by
        simpa [w] using hG_pd.inv.posSemidef.dotProduct_mulVec_nonneg u
      have hcs : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
        simp only [dotProduct]
        simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      have hww_le : w ⬝ᵥ w ≤ (C / M ^ 2) * (u ⬝ᵥ w) := by
        have hstep := hG_ge w
        rw [hwGw] at hstep
        have hfac_pos : 0 < C / M ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hstep hfac_pos.le
        have hcancel : (C / M ^ 2) * ((M ^ 2 / C) * (w ⬝ᵥ w)) = w ⬝ᵥ w := by
          have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hM)
          have hCne : C ≠ 0 := ne_of_gt hC_pos
          field_simp [hM2, hCne]
        linarith
      have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (u k)
      have hsq_le : (u ⬝ᵥ w) ^ 2 ≤ ((C / M ^ 2) * (u ⬝ᵥ u)) * (u ⬝ᵥ w) := by
        have h1 := hcs.trans (mul_le_mul_of_nonneg_left hww_le huu_nn)
        linarith
      rcases eq_or_lt_of_le huw_nn with hzero | hpos
      · rw [← hzero]
        exact mul_nonneg (by positivity) huu_nn
      · nlinarith [hpos]
    let ea : Fin N → ℝ := Pi.single a (1 : ℝ)
    let eb : Fin N → ℝ := Pi.single b (1 : ℝ)
    have hGinv_sym : (G⁻¹)ᵀ = G⁻¹ := by
      have hh := hG_pd.inv.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    have hsym_ab : eb ⬝ᵥ (G⁻¹ *ᵥ ea) = ea ⬝ᵥ (G⁻¹ *ᵥ eb) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hGinv_sym, dotProduct_comm]
    have hab_eq : ea ⬝ᵥ (G⁻¹ *ᵥ eb) = G⁻¹ a b := by
      simp [ea, eb, dotProduct, mulVec, Pi.single_apply]
    have hpol :
        (ea + eb) ⬝ᵥ (G⁻¹ *ᵥ (ea + eb)) - (ea - eb) ⬝ᵥ (G⁻¹ *ᵥ (ea - eb)) = 4 * G⁻¹ a b := by
      simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
        dotProduct_sub, hsym_ab, hab_eq]
      ring
    have hnorm_sum_le : (ea + eb) ⬝ᵥ (ea + eb) ≤ 4 := by
      have hea : ea ⬝ᵥ ea = 1 := by simp [ea, dotProduct, Pi.single_apply]
      have heb : eb ⬝ᵥ eb = 1 := by simp [eb, dotProduct, Pi.single_apply]
      have heab : ea ⬝ᵥ eb ≤ 1 := by
        simp only [ea, eb, dotProduct, Pi.single_apply]
        by_cases h : b = a <;> simp [h]
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm eb ea, hea, heb]
      linarith
    have hnorm_sub_le : (ea - eb) ⬝ᵥ (ea - eb) ≤ 4 := by
      have hea : ea ⬝ᵥ ea = 1 := by simp [ea, dotProduct, Pi.single_apply]
      have heb : eb ⬝ᵥ eb = 1 := by simp [eb, dotProduct, Pi.single_apply]
      have heab : 0 ≤ ea ⬝ᵥ eb := by
        simp only [ea, eb, dotProduct, Pi.single_apply]
        by_cases h : b = a <;> simp [h]
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm eb ea, hea, heb]
      linarith
    have hqp_nn : 0 ≤ (ea + eb) ⬝ᵥ (G⁻¹ *ᵥ (ea + eb)) := by
      simpa using hG_pd.inv.posSemidef.dotProduct_mulVec_nonneg (ea + eb)
    have hqm_nn : 0 ≤ (ea - eb) ⬝ᵥ (G⁻¹ *ᵥ (ea - eb)) := by
      simpa using hG_pd.inv.posSemidef.dotProduct_mulVec_nonneg (ea - eb)
    have hqp_le : (ea + eb) ⬝ᵥ (G⁻¹ *ᵥ (ea + eb)) ≤ 4 * (C / M ^ 2) := by
      have h1 := hGinv_le (ea + eb)
      have h2 : (C / M ^ 2) * ((ea + eb) ⬝ᵥ (ea + eb)) ≤ (C / M ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left hnorm_sum_le (by positivity)
      linarith
    have hqm_le : (ea - eb) ⬝ᵥ (G⁻¹ *ᵥ (ea - eb)) ≤ 4 * (C / M ^ 2) := by
      have h1 := hGinv_le (ea - eb)
      have h2 : (C / M ^ 2) * ((ea - eb) ⬝ᵥ (ea - eb)) ≤ (C / M ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left hnorm_sub_le (by positivity)
      linarith
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := Real.sqrt (C / ε) + 1
  have hM_pos : 0 < M := by positivity
  have hbound_lt : C / M ^ 2 < ε := by
    have hsqrt_nn : 0 ≤ Real.sqrt (C / ε) := Real.sqrt_nonneg _
    have hM_sq_gt : C / ε < M ^ 2 := by
      have h1 : Real.sqrt (C / ε) ^ 2 = C / ε := Real.sq_sqrt (by positivity)
      dsimp only [M]
      nlinarith
    rw [div_lt_iff₀ (pow_pos hM_pos 2)]
    have hmul := (div_lt_iff₀ hε).mp hM_sq_gt
    linarith
  have hmem : Set.pi Set.univ (fun _ : Fin n_con ↦ Set.Ici M) ∈ Filter.pi (fun _ ↦ atTop) :=
    Filter.pi_mem_pi (Set.toFinite Set.univ) fun _ _ ↦ Filter.Ici_mem_atTop M
  filter_upwards [hmem] with σ hσ
  have hσM : ∀ j : Fin n_con, M ≤ σ j := fun j ↦ hσ j (Set.mem_univ j)
  rw [Real.dist_eq, sub_zero]
  exact (hentry_bound hM_pos hσM).trans_lt hbound_lt

private theorem tendsto_dualBound_of_tendsto_gramMat_inv {α : Type*} {l : Filter α}
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (Γ_w : Fin n_con → ℝ) {Γ_f : ℝ} (hΓf : 0 ≤ Γ_f)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ_fn : α → Fin n_con → ℝ}
    (hgram : ∀ a b : Fin N, Tendsto (fun t ↦ (gramMat H x c P_w (σ_fn t))⁻¹ a b) l (𝓝 0))
    (hσ_inv : ∀ j : Fin n_con, Tendsto (fun t ↦ (σ_fn t j)⁻¹ ^ 2) l (𝓝 0)) :
    Tendsto (fun t ↦ dualBound H x c y P_w Γ_w Γ_f h x_test (σ_fn t))
      l (𝓝 (Γ_f * Real.sqrt ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ)) := by
  have hmean_t :
      Tendsto (fun t ↦ ⟪h, gpPosteriorMean H x c y P_w (σ_fn t) x_test⟫_ℝ) l (𝓝 0) := by
    simp only [gpPosteriorMean_def, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, mulVec, dotProduct, Matrix.mul_apply]
    simpa using tendsto_finset_sum_filter Finset.univ fun a _ ↦
      (tendsto_finset_sum_filter Finset.univ fun j _ ↦
        (tendsto_finset_sum_filter Finset.univ fun k _ ↦
          tendsto_const_nhds.mul (hgram k j)).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hbeta_t : Tendsto (fun t ↦ dualBeta H x c y P_w Γ_w Γ_f (σ_fn t)) l (𝓝 Γ_f) := by
    have hsum_t : Tendsto (fun t ↦ ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ_fn t j) ^ 2) l (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using tendsto_finset_sum_filter Finset.univ fun j _ ↦
        tendsto_const_nhds.mul (hσ_inv j)
    have hquad_t :
        Tendsto (fun t ↦ y ⬝ᵥ ((gramMat H x c P_w (σ_fn t))⁻¹ *ᵥ y)) l (𝓝 0) := by
      simp only [dotProduct, mulVec]
      simpa using tendsto_finset_sum_filter Finset.univ fun i _ ↦
        tendsto_const_nhds.mul
          (tendsto_finset_sum_filter Finset.univ fun j _ ↦ (hgram i j).mul tendsto_const_nhds)
    have hrad_t : Tendsto (fun t ↦
        Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ_fn t j) ^ 2 -
          y ⬝ᵥ ((gramMat H x c P_w (σ_fn t))⁻¹ *ᵥ y)) l (𝓝 (Γ_f ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := Γ_f ^ 2)).add hsum_t).sub hquad_t
    have hsqrt_t := Real.continuous_sqrt.continuousAt.tendsto.comp hrad_t
    rw [Real.sqrt_sq hΓf] at hsqrt_t
    exact hsqrt_t
  have hcov_t :
      Tendsto (fun t ↦ h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w (σ_fn t) x_test *ᵥ h.ofLp))
        l (𝓝 ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ) := by
    have hh_decomp : h = ∑ a : Fin n_f, (h.ofLp a) • EuclideanSpace.single a (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    have hlim_eq :
        ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ =
          ∑ a : Fin n_f, h.ofLp a * ∑ b : Fin n_f,
            (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) -
              0) * h.ofLp b := by
      conv_lhs => rw [hh_decomp, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_smul_left]
      congr 1
      calc ⟪EuclideanSpace.single a (1 : ℝ),
              RKHS.kernel H x_test x_test
                (∑ b : Fin n_f, (h.ofLp b) • EuclideanSpace.single b (1 : ℝ))⟫_ℝ
          = ∑ b : Fin n_f, (h.ofLp b) *
              ⟪EuclideanSpace.single a (1 : ℝ),
                RKHS.kernel H x_test x_test (EuclideanSpace.single b (1 : ℝ))⟫_ℝ := by
              rw [map_sum, inner_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [map_smul, inner_smul_right]
        _ = ∑ b : Fin n_f,
              (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) -
                0) * h.ofLp b := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [kernelBlockMat_apply, sub_zero, mul_comm]
    let A_mat := kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c
    let B_mat := (measBlockMat c)ᵀ * kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)
    have hterm_zero : ∀ (a b : Fin n_f),
        Tendsto (fun t ↦
          (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
            (gramMat H x c P_w (σ_fn t))⁻¹ * (measBlockMat c)ᵀ *
            kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)) (0, a) (0, b))
          l (𝓝 0) := by
      intro a b
      have hassoc : ∀ t,
          (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
            (gramMat H x c P_w (σ_fn t))⁻¹ * (measBlockMat c)ᵀ *
            kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)) (0, a) (0, b) =
          (A_mat * (gramMat H x c P_w (σ_fn t))⁻¹ * B_mat) (0, a) (0, b) := fun t ↦ by
        dsimp only [A_mat, B_mat]
        simp only [Matrix.mul_assoc]
      simp_rw [hassoc, Matrix.mul_apply]
      simpa using tendsto_finset_sum_filter (Finset.univ : Finset (Fin N)) fun j _ ↦
        (tendsto_finset_sum_filter (Finset.univ : Finset (Fin N)) fun i _ ↦
          tendsto_const_nhds.mul (hgram i j)).mul tendsto_const_nhds
    simp only [gpPosteriorCov_def, dotProduct, mulVec, Matrix.of_apply, Matrix.sub_apply]
    rw [hlim_eq]
    refine tendsto_finset_sum_filter Finset.univ fun a _ ↦ ?_
    refine tendsto_const_nhds.mul (tendsto_finset_sum_filter Finset.univ fun b _ ↦ ?_)
    exact (tendsto_const_nhds.sub (hterm_zero a b)).mul tendsto_const_nhds
  have hsqrt_cov_t := Real.continuous_sqrt.continuousAt.tendsto.comp hcov_t
  have htot := hmean_t.add (hbeta_t.mul hsqrt_cov_t)
  simpa [dualBound_def] using htot

/-- **Prior-bound limit as `σ → ∞`** (Section III, `main.tex:515–516`):
As `[σ]_{j=1}^{n_con} → ∞` (`σ = s 1_{n_con}` with `s → +∞`), the dual uncertainty bound
`\overline{f}^σ_h(x_{N+1})` converges to the prior RKHS bound
`\Gamma_f \sqrt{h^\top k(x_{N+1}, x_{N+1}) h}`. -/
theorem tendsto_dualBound_atTop (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpd : (∑ j, P_w j).PosDef)
    (Γ_w : Fin n_con → ℝ) {Γ_f : ℝ} (hΓf : 0 ≤ Γ_f)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    Tendsto (fun s : ℝ ↦ dualBound H x c y P_w Γ_w Γ_f h x_test (fun _ ↦ s))
      atTop (𝓝 (Γ_f * Real.sqrt ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ)) := by
  refine tendsto_dualBound_of_tendsto_gramMat_inv H x c y Γ_w hΓf h x_test
    (fun a b ↦ tendsto_gramMat_inv_atTop H x c hpd a b) (fun _ ↦ ?_)
  have h0 : ((0 : ℝ) ^ 2) = 0 := zero_pow two_ne_zero
  rw [← h0]
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2

/-- **Multivariate prior-bound limit as `σ → ∞`** (Section III, `main.tex:515–516`):
As every component `σ_j → +∞` independently (`Filter.pi (fun _ ↦ atTop)`), the dual uncertainty
bound `\overline{f}^σ_h(x_{N+1})` converges to the prior RKHS bound
`\Gamma_f \sqrt{h^\top k(x_{N+1}, x_{N+1}) h}`. -/
theorem tendsto_dualBound_pi_atTop (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (Γ_w : Fin n_con → ℝ) {Γ_f : ℝ} (hΓf : 0 ≤ Γ_f)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    Tendsto (fun σ : Fin n_con → ℝ ↦ dualBound H x c y P_w Γ_w Γ_f h x_test σ)
      (Filter.pi fun _ ↦ atTop)
      (𝓝 (Γ_f * Real.sqrt ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ)) := by
  refine tendsto_dualBound_of_tendsto_gramMat_inv H x c y Γ_w hΓf h x_test
    (fun a b ↦ tendsto_gramMat_inv_pi_atTop H x c hpsd hpd a b) (fun j ↦ ?_)
  have h0 : ((0 : ℝ) ^ 2) = 0 := zero_pow two_ne_zero
  rw [← h0]
  exact ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).comp (Filter.tendsto_pi.mp tendsto_id j)

/-- **Zero-data prior uncertainty bound** (Appendix D, `main.tex:1107–1111`):
For `N = 0` data points (without any measurements), the optimal solution of Problem (3)
(`infDimWorstCaseBound`) equals the prior RKHS bound
`\Gamma_f \sqrt{h^\top k(x_{N+1}, x_{N+1}) h}`. -/
theorem infDimWorstCaseBound_zero_eq_prior
    (c : Fin 0 → EuclideanSpace ℝ (Fin n_f)) (y : Fin 0 → ℝ)
    (x : Fin 0 → X) {P_w : Fin n_con → Matrix (Fin 0) (Fin 0) ℝ}
    (Γ_w : Fin n_con → ℝ) {Γ_f : ℝ} (hΓf : 0 ≤ Γ_f)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test =
      Γ_f * Real.sqrt ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ := by
  let k : H := RKHS.kerFun H x_test h
  have hker_norm_sq : ‖k‖ ^ 2 = ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [k]
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  have hsqrt : Real.sqrt ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ = ‖k‖ := by
    rw [← hker_norm_sq, Real.sqrt_sq (norm_nonneg k)]
  rw [hsqrt, infDimWorstCaseBound_def]
  have hle : ∀ r ∈ (fun p : H × (Fin 0 → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
      infDimFeasibleSet H x c y P_w Γ_w Γ_f, r ≤ Γ_f * ‖k‖ := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_infDimFeasibleSet_iff] at hp
    have hp_norm : ‖p.1‖ ≤ Γ_f := (abs_le_of_sq_le_sq' hp.2.2 hΓf).2
    calc ⟪h, p.1 x_test⟫_ℝ
        = ⟪k, p.1⟫_ℝ := (RKHS.kerFun_inner x_test h p.1).symm
      _ ≤ ‖k‖ * ‖p.1‖ := real_inner_le_norm k p.1
      _ ≤ ‖k‖ * Γ_f := mul_le_mul_of_nonneg_left hp_norm (norm_nonneg k)
      _ = Γ_f * ‖k‖ := mul_comm _ _
  have hmem : Γ_f * ‖k‖ ∈ (fun p : H × (Fin 0 → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
      infDimFeasibleSet H x c y P_w Γ_w Γ_f := by
    have hfeas : ∀ f₀ : H, ‖f₀‖ ^ 2 ≤ Γ_f ^ 2 →
        (f₀, (0 : Fin 0 → ℝ)) ∈ infDimFeasibleSet H x c y P_w Γ_w Γ_f := by
      intro f₀ hf₀
      rw [mem_infDimFeasibleSet_iff]
      refine ⟨fun i ↦ i.elim0, fun j ↦ ?_, hf₀⟩
      simp only [Matrix.mulVec_zero, dotProduct_zero]
      exact sq_nonneg (Γ_w j)
    by_cases hk : k = 0
    · refine ⟨(0, 0), hfeas 0 (by simpa using sq_nonneg Γ_f), ?_⟩
      simp [hk]
    · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      let f₀ : H := (Γ_f / ‖k‖) • k
      refine ⟨(f₀, 0), hfeas f₀ ?_, ?_⟩
      · have hnorm_f₀ : ‖f₀‖ = Γ_f := by
          dsimp only [f₀]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hΓf hk_pos.le),
            div_mul_cancel₀ Γ_f hk_pos.ne']
        rw [hnorm_f₀]
      · dsimp only [f₀]
        rw [← RKHS.kerFun_inner x_test h ((Γ_f / ‖k‖) • k)]
        change ⟪k, (Γ_f / ‖k‖) • k⟫_ℝ = Γ_f * ‖k‖
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hk_pos.ne']
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

end PriorBoundLimit

end Papers.arxiv_2603_16481
