module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.FilteredFidelityBasicProps

/-!
# Section 8.1 & Appendix C.3: Log-Log Convexity and Joint Continuity of Filtered Fidelity

Formalizes items (iii) and (vi) of Proposition 8.3 (`prop:filtered-fidelity-properties`):
- `posSemidef_le_of_sq_le`: Löwner monotonicity of the matrix square root (`X ⪰ 0, Y ≻ 0, X² ⪯ Y²
  → X ⪯ Y`).
- `filteredFidelity_midpoint` & `filteredFidelity_log_log_convex` (item iii):
  `F_{c₀^{1-λ} c₁^λ}(A, B | {P_i}) ≤ F_{c₀}(A, B | {P_i})^{1-λ} F_{c₁}(A, B | {P_i})^λ`.
- `filteredFidelity_add_le`: subadditivity `F_c(X + D, Y | {P_i}) ≤ F_c(X, Y | {P_i}) +
  √(Tr D · Tr Y)` via the resolvent perturbation `Γ_ε = (Γ⁻¹ + ε I)⁻¹`.
- `continuousOn_filteredFidelity` (item vi): joint continuity of `(A, B, c) ↦ F_c(A, B | {P_i})`
  on `Pos(ι) × Pos(ι) × (1, ∞)`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Topology

public section

/-! ### Matrix square-root monotonicity and Hilbert-Schmidt Cauchy-Schwarz -/

section MatrixHelpers

variable {ι : Type*} [Fintype ι]

lemma posDef_cfc_sqrt {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    let _ := Classical.decEq ι
    (CFC.sqrt A).PosDef := by
  classical
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hA_unit : IsUnit A := hA.posSemidef.posDef_iff_isUnit.mp hA
  have hS_unit : IsUnit (CFC.sqrt A) := by
    rw [← hS_sq] at hA_unit
    exact isUnit_of_mul_isUnit_left hA_unit
  exact hS_psd.posDef_iff_isUnit.mpr hS_unit

lemma posDef_mul_self {A : Matrix ι ι ℂ} (hA : A.PosDef) : (A * A).PosDef := by
  classical
  have hpsd : (A * A).PosSemidef := by
    have : A * A = Aᴴ * A := by rw [hA.isHermitian.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self A
  have hu : IsUnit A := hA.posSemidef.posDef_iff_isUnit.mp hA
  exact hpsd.posDef_iff_isUnit.mpr (hu.mul hu)

/-- Löwner monotonicity of the matrix square root: for `X ⪰ 0` and `Y ≻ 0`,
`X * X ≤ Y * Y → X ≤ Y`. -/
lemma posSemidef_le_of_sq_le {X Y : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hsq : X * X ≤ Y * Y) :
    X ≤ Y := by
  classical
  let S := CFC.sqrt Y
  have hS_pd : S.PosDef := posDef_cfc_sqrt hY
  have hS_sq : S * S = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hS_unit : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hS_pd.posSemidef.posDef_iff_isUnit.mp hS_pd)
  have hSinv_pd : S⁻¹.PosDef := posDef_inv hS_pd
  let Z : Matrix ι ι ℂ := S⁻¹ * X * S⁻¹
  have hZ_psd : Z.PosSemidef := by
    have : Z = (S⁻¹)ᴴ * X * S⁻¹ := by rw [hSinv_pd.isHermitian.eq]
    rw [this]; exact hX.conjTranspose_mul_mul_same S⁻¹
  have hZ_herm : Z.IsHermitian := hZ_psd.isHermitian
  have heig_le : ∀ i : ι, hZ_herm.eigenvalues i ≤ 1 := by
    intro i
    set lam := hZ_herm.eigenvalues i
    by_cases hlam : lam ≤ 0
    · linarith
    push Not at hlam
    let v : ι → ℂ := (hZ_herm.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      have h1 := hZ_herm.eigenvectorBasis.orthonormal.1 i
      intro h0
      have : (hZ_herm.eigenvectorBasis i : EuclideanSpace ℂ ι) = 0 := by
        ext x; exact congr_fun h0 x
      rw [this, norm_zero] at h1; norm_num at h1
    have hZv : Z *ᵥ v = (lam : ℂ) • v := by
      ext x
      have h := congr_fun (hZ_herm.mulVec_eigenvectorBasis i) x
      simpa [v, lam, Complex.real_smul] using h
    let w : ι → ℂ := S⁻¹ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0; apply hv_ne
      calc v = (1 : Matrix ι ι ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (S * S⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv S hS_unit]
        _ = S *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hYw : Y *ᵥ w = S *ᵥ v := by
      calc Y *ᵥ w = (S * S) *ᵥ (S⁻¹ *ᵥ v) := by rw [hS_sq]
        _ = S *ᵥ ((S * S⁻¹) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = S *ᵥ v := by rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]
    have hXw : X *ᵥ w = (lam : ℂ) • (Y *ᵥ w) := by
      have hSXS : S * Z * S = X := by
        calc S * Z * S = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Z, Matrix.mul_assoc]
          _ = X := by
              rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.nonsing_inv_mul S hS_unit,
                Matrix.one_mul, Matrix.mul_one]
      calc X *ᵥ w = (S * Z * S) *ᵥ (S⁻¹ *ᵥ v) := by rw [hSXS]
        _ = S *ᵥ (Z *ᵥ ((S * S⁻¹) *ᵥ v)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = S *ᵥ (Z *ᵥ v) := by rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]
        _ = S *ᵥ ((lam : ℂ) • v) := by rw [hZv]
        _ = (lam : ℂ) • (S *ᵥ v) := Matrix.mulVec_smul S (lam : ℂ) v
        _ = (lam : ℂ) • (Y *ᵥ w) := by rw [hYw]
    have hX2w : star w ⬝ᵥ ((X * X) *ᵥ w) =
        ((lam ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ ((Y * Y) *ᵥ w)) := by
      have hqX : star w ⬝ᵥ ((X * X) *ᵥ w) = star (X *ᵥ w) ⬝ᵥ (X *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← hX.isHermitian.eq,
          Matrix.vecMul_conjTranspose, star_star, hX.isHermitian.eq]
      have hqY : star w ⬝ᵥ ((Y * Y) *ᵥ w) = star (Y *ᵥ w) ⬝ᵥ (Y *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← hY.isHermitian.eq,
          Matrix.vecMul_conjTranspose, star_star, hY.isHermitian.eq]
      rw [hqX, hqY, hXw, star_smul, smul_dotProduct, dotProduct_smul]
      have hst : star (lam : ℂ) = (lam : ℂ) := by simp
      simp only [hst, smul_eq_mul, Complex.ofReal_pow]; ring
    have hq_le : (star w ⬝ᵥ ((X * X) *ᵥ w)).re ≤ (star w ⬝ᵥ ((Y * Y) *ᵥ w)).re := by
      have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hsq)).2 w
      have hre := (Complex.nonneg_iff.mp hdiff).1
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
      linarith
    have hY2_pos : 0 < (star w ⬝ᵥ ((Y * Y) *ᵥ w)).re := by
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_mul_self hY)).2 hw_ne
      exact (Complex.lt_def.mp h).1
    rw [hX2w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq_le
    have hsq1 : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hZ_le_one : Z ≤ 1 := by
    rw [Matrix.le_iff]
    let U := (star hZ_herm.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU : U ∈ unitaryGroup ι ℂ := (star hZ_herm.eigenvectorUnitary).2
    have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    obtain ⟨lam, hlam_eq⟩ : ∃ lam : ι → ℝ, lam = hZ_herm.eigenvalues := ⟨_, rfl⟩
    have hD : U * Z * Uᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hlam_eq]; exact hZ_herm.conjStarAlgAut_star_eigenvectorUnitary
    have hZ_eq : Z = Uᴴ * Matrix.diagonal (fun i => (lam i : ℂ)) * U := by
      rw [← hD]
      calc Z = (Uᴴ * U) * Z * (Uᴴ * U) := by rw [hUinv, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * Z * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    have h1_eq : (1 : Matrix ι ι ℂ) - Z =
        Uᴴ * Matrix.diagonal (fun i => (((1 - lam i : ℝ) : ℂ))) * U := by
      rw [hZ_eq]
      have h1U : (1 : Matrix ι ι ℂ) = Uᴴ * (1 : Matrix ι ι ℂ) * U := by
        rw [Matrix.mul_one, hUinv]
      conv_lhs => rw [h1U]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    rw [h1_eq]
    have hd_psd : (Matrix.diagonal (fun i => (((1 - lam i : ℝ) : ℂ)))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (by linarith [hlam_eq ▸ heig_le i])
    exact hd_psd.conjTranspose_mul_mul_same U
  rw [Matrix.le_iff]
  have hconj := (Matrix.le_iff.mp hZ_le_one).conjTranspose_mul_mul_same S
  have hrew : Sᴴ * (1 - Z) * S = Y - X := by
    rw [hS_pd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_sq]
    congr 1
    calc S * Z * S = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Z, Matrix.mul_assoc]
      _ = X := by
          rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.nonsing_inv_mul S hS_unit,
            Matrix.one_mul, Matrix.mul_one]
  rwa [hrew] at hconj

/-- Hilbert-Schmidt Cauchy-Schwarz: `‖hsInner A B‖ ≤ √(hsInnerRe A A) · √(hsInnerRe B B)`. -/
lemma norm_hsInner_le (A B : Matrix ι ι ℂ) :
    ‖hsInner A B‖ ≤ Real.sqrt (hsInnerRe A A) * Real.sqrt (hsInnerRe B B) := by
  have hsq : ∀ M : Matrix ι ι ℂ, hsInnerRe M M = ∑ x : ι, ∑ y : ι, ‖M x y‖ ^ 2 := fun M => by
    rw [hsInnerRe_def, hsInner_eq_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_sum : ‖hsInner A B‖ ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [hsInner_eq_sum]
    have hrew : (∑ x : ι, ∑ y : ι, star (A x y) * B x y) =
        ∑ p : ι × ι, star (A p.1 p.2) * B p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : ι × ι => star (A p.1 p.2) * B p.1 p.2)).symm
    rw [hrew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_star]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  refine hnorm_sum.trans (hcs.trans ?_)
  rw [hsq A, hsq B, Fintype.sum_prod_type, Fintype.sum_prod_type]

end MatrixHelpers

/-! ### Item (iii): Log-log convexity in `c` (`prop:filtered-fidelity-properties` iii) -/

section LogLogConvexity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Midpoint inequality for filtered fidelity:
`F_{√(c₀ c₁)}(A, B | {P_i}) ≤ √(F_{c₀}(A, B | {P_i}) · F_{c₁}(A, B | {P_i}))`. -/
lemma filteredFidelity_midpoint {c₀ c₁ : ℝ} (hc₀ : 1 ≤ c₀) (hc₁ : 1 ≤ c₁)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity (Real.sqrt (c₀ * c₁)) A B P ≤
      Real.sqrt (filteredFidelity c₀ A B P * filteredFidelity c₁ A B P) := by
  have hc0_pos : 0 < c₀ := by linarith
  have hc1_pos : 0 < c₁ := by linarith
  have hcm_ge1 : 1 ≤ Real.sqrt (c₀ * c₁) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  -- Key step: for any feasible Γ₀, Γ₁, F_{√(c₀ c₁)} ≤ √(√(⟨Γ₀,A⟩⟨Γ₀⁻¹,B⟩) · √(⟨Γ₁,A⟩⟨Γ₁⁻¹,B⟩))
  have hpair : ∀ Γ₀ Γ₁ : Matrix ι ι ℂ, Γ₀.PosDef → Γ₁.PosDef →
      (∀ i : κ, Γ₀ ⊙ P i ≤ (c₀ : ℂ) • Γ₀) →
      (∀ i : κ, Γ₁ ⊙ P i ≤ (c₁ : ℂ) • Γ₁) →
      filteredFidelity (Real.sqrt (c₀ * c₁)) A B P ≤
        Real.sqrt (Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) *
          Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B)) := by
    intro Γ₀ Γ₁ hΓ₀ hΓ₁ hfilt₀ hfilt₁
    -- Kubo-Ando geometric mean Γ = S₀ * SM * S₀ without SVD!
    let S₀ := CFC.sqrt Γ₀
    let S₁ := CFC.sqrt Γ₁
    have hS₀_pd : S₀.PosDef := posDef_cfc_sqrt hΓ₀
    have hS₁_pd : S₁.PosDef := posDef_cfc_sqrt hΓ₁
    have hS₀_sq : S₀ * S₀ = Γ₀ := CFC.sqrt_mul_sqrt_self Γ₀ hΓ₀.posSemidef.nonneg
    have hS₁_sq : S₁ * S₁ = Γ₁ := CFC.sqrt_mul_sqrt_self Γ₁ hΓ₁.posSemidef.nonneg
    have hS₀_unit : IsUnit S₀.det :=
      (Matrix.isUnit_iff_isUnit_det S₀).mp (hS₀_pd.posSemidef.posDef_iff_isUnit.mp hS₀_pd)
    have hS₁_unit : IsUnit S₁.det :=
      (Matrix.isUnit_iff_isUnit_det S₁).mp (hS₁_pd.posSemidef.posDef_iff_isUnit.mp hS₁_pd)
    have hS₀inv_pd : S₀⁻¹.PosDef := posDef_inv hS₀_pd
    have hS₁inv_pd : S₁⁻¹.PosDef := posDef_inv hS₁_pd
    have hΓ₀_inv : Γ₀⁻¹ = S₀⁻¹ * S₀⁻¹ := by
      have hmul : Γ₀ * (S₀⁻¹ * S₀⁻¹) = 1 := by
        calc Γ₀ * (S₀⁻¹ * S₀⁻¹) = S₀ * (S₀ * S₀⁻¹) * S₀⁻¹ := by
              rw [← hS₀_sq]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.mul_one,
                Matrix.mul_nonsing_inv S₀ hS₀_unit]
      exact Matrix.inv_eq_right_inv hmul
    have hΓ₁_inv : Γ₁⁻¹ = S₁⁻¹ * S₁⁻¹ := by
      have hmul : Γ₁ * (S₁⁻¹ * S₁⁻¹) = 1 := by
        calc Γ₁ * (S₁⁻¹ * S₁⁻¹) = S₁ * (S₁ * S₁⁻¹) * S₁⁻¹ := by
              rw [← hS₁_sq]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv S₁ hS₁_unit, Matrix.mul_one,
                Matrix.mul_nonsing_inv S₁ hS₁_unit]
      exact Matrix.inv_eq_right_inv hmul
    let M : Matrix ι ι ℂ := S₀⁻¹ * Γ₁ * S₀⁻¹
    have hM_pd : M.PosDef := by
      have hpsd : M.PosSemidef := by
        have : M = (S₀⁻¹)ᴴ * Γ₁ * S₀⁻¹ := by rw [hS₀inv_pd.isHermitian.eq]
        rw [this]; exact hΓ₁.posSemidef.conjTranspose_mul_mul_same S₀⁻¹
      have hu : IsUnit M :=
        ((hS₀inv_pd.posSemidef.posDef_iff_isUnit.mp hS₀inv_pd).mul
          (hΓ₁.posSemidef.posDef_iff_isUnit.mp hΓ₁)).mul
          (hS₀inv_pd.posSemidef.posDef_iff_isUnit.mp hS₀inv_pd)
      exact hpsd.posDef_iff_isUnit.mpr hu
    let SM := CFC.sqrt M
    have hSM_pd : SM.PosDef := posDef_cfc_sqrt hM_pd
    have hSM_sq : SM * SM = M := CFC.sqrt_mul_sqrt_self M hM_pd.posSemidef.nonneg
    let Γ : Matrix ι ι ℂ := S₀ * SM * S₀
    have hΓ_pd : Γ.PosDef := by
      have hpsd : Γ.PosSemidef := by
        have : Γ = S₀ᴴ * SM * S₀ := by rw [hS₀_pd.isHermitian.eq]
        rw [this]; exact hSM_pd.posSemidef.conjTranspose_mul_mul_same S₀
      have hu : IsUnit Γ :=
        ((hS₀_pd.posSemidef.posDef_iff_isUnit.mp hS₀_pd).mul
          (hSM_pd.posSemidef.posDef_iff_isUnit.mp hSM_pd)).mul
          (hS₀_pd.posSemidef.posDef_iff_isUnit.mp hS₀_pd)
      exact hpsd.posDef_iff_isUnit.mpr hu
    let U : Matrix ι ι ℂ := SM * S₀ * S₁⁻¹
    have hU_unitary_left : Uᴴ * U = 1 := by
      calc Uᴴ * U
          = (S₁⁻¹)ᴴ * S₀ᴴ * SMᴴ * (SM * S₀ * S₁⁻¹) := by
              simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = S₁⁻¹ * S₀ * (SM * SM) * S₀ * S₁⁻¹ := by
              rw [hS₁inv_pd.isHermitian.eq, hS₀_pd.isHermitian.eq, hSM_pd.isHermitian.eq]
              simp only [Matrix.mul_assoc]
        _ = S₁⁻¹ * (S₀ * S₀⁻¹) * Γ₁ * (S₀⁻¹ * S₀) * S₁⁻¹ := by
              rw [hSM_sq]; simp only [M, Matrix.mul_assoc]
        _ = (S₁⁻¹ * S₁) * (S₁ * S₁⁻¹) := by
              rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.nonsing_inv_mul S₀ hS₀_unit,
                Matrix.mul_one, Matrix.mul_one, ← hS₁_sq]
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.nonsing_inv_mul S₁ hS₁_unit, Matrix.mul_nonsing_inv S₁ hS₁_unit,
                Matrix.mul_one]
    have hU_unitary_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unitary_left
    have hΓ_fac : Γ = S₀ * U * S₁ := by
      calc Γ = S₀ * SM * S₀ * (S₁⁻¹ * S₁) := by
            rw [Matrix.nonsing_inv_mul S₁ hS₁_unit, Matrix.mul_one]
        _ = S₀ * U * S₁ := by simp only [U, Matrix.mul_assoc]
    have hΓ_inv_fac : Γ⁻¹ = S₁⁻¹ * Uᴴ * S₀⁻¹ := by
      have hmul : Γ * (S₁⁻¹ * Uᴴ * S₀⁻¹) = 1 := by
        calc Γ * (S₁⁻¹ * Uᴴ * S₀⁻¹)
            = S₀ * U * (S₁ * S₁⁻¹) * Uᴴ * S₀⁻¹ := by
                rw [hΓ_fac]; simp only [Matrix.mul_assoc]
          _ = S₀ * (U * Uᴴ) * S₀⁻¹ := by
                rw [Matrix.mul_nonsing_inv S₁ hS₁_unit, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU_unitary_right, Matrix.mul_one, Matrix.mul_nonsing_inv S₀ hS₀_unit]
      exact Matrix.inv_eq_right_inv hmul
    have hΓ_riccati : Γ * Γ₀⁻¹ * Γ = Γ₁ := by
      calc Γ * Γ₀⁻¹ * Γ
          = (S₀ * SM * S₀) * (S₀⁻¹ * S₀⁻¹) * (S₀ * SM * S₀) := by rw [hΓ₀_inv]
        _ = S₀ * SM * (S₀ * S₀⁻¹) * (S₀⁻¹ * S₀) * SM * S₀ := by simp only [Matrix.mul_assoc]
        _ = S₀ * (SM * SM) * S₀ := by
              rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.nonsing_inv_mul S₀ hS₀_unit,
                Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (S₀ * S₀⁻¹) * Γ₁ * (S₀⁻¹ * S₀) := by rw [hSM_sq]; simp only [M, Matrix.mul_assoc]
        _ = Γ₁ := by
              rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.nonsing_inv_mul S₀ hS₀_unit,
                Matrix.one_mul, Matrix.mul_one]
    have hΓ_filt : ∀ i : κ, Γ ⊙ P i ≤ ((Real.sqrt (c₀ * c₁) : ℝ) : ℂ) • Γ := by
      intro i
      have hblk1 : (Matrix.fromBlocks Γ₀ Γ Γᴴ Γ₁).PosSemidef := by
        rw [posSemidef_fromBlocks_iff_schur hΓ₀ hΓ₁.isHermitian, hΓ_pd.isHermitian.eq, hΓ_riccati,
          sub_self]
        exact Matrix.PosSemidef.zero
      have hblkP : (Matrix.fromBlocks (P i) (P i) (P i) (P i)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext (x | x) (y | y) <;> simp only [Matrix.conjTranspose_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂] <;>
            exact congr_fun (congr_fun (hP i).1.isHermitian.eq x) y, fun v => ?_⟩
        let u : ι → ℂ := fun x => v (Sum.inl x) + v (Sum.inr x)
        have hq : star v ⬝ᵥ (Matrix.fromBlocks (P i) (P i) (P i) (P i) *ᵥ v) =
            star u ⬝ᵥ (P i *ᵥ u) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, u, star_add, mul_add, add_mul, Finset.sum_add_distrib]
        rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP i).1).2 u
      have hblk2 : (Matrix.fromBlocks (Γ₀ ⊙ P i) (Γ ⊙ P i) (Γ ⊙ P i)ᴴ (Γ₁ ⊙ P i)).PosSemidef := by
        have hhad := hblk1.hadamard hblkP
        have hrew : Matrix.fromBlocks Γ₀ Γ Γᴴ Γ₁ ⊙ Matrix.fromBlocks (P i) (P i) (P i) (P i) =
            Matrix.fromBlocks (Γ₀ ⊙ P i) (Γ ⊙ P i) (Γ ⊙ P i)ᴴ (Γ₁ ⊙ P i) := by
          ext (x | x) (y | y)
          · rfl
          · rfl
          · simp only [Matrix.hadamard_apply, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
              star_mul']
            have h2 := congr_fun (congr_fun (hP i).1.isHermitian.eq x) y
            simp only [Matrix.conjTranspose_apply] at h2
            rw [h2]
          · rfl
        rwa [hrew] at hhad
      have hblk_slack : (Matrix.fromBlocks ((c₀ : ℂ) • Γ₀ - Γ₀ ⊙ P i) 0 0
          ((c₁ : ℂ) • Γ₁ - Γ₁ ⊙ P i)).PosSemidef := by
        have h0 := Matrix.le_iff.mp (hfilt₀ i)
        have h1 := Matrix.le_iff.mp (hfilt₁ i)
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext (x | x) (y | y) <;>
            simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply, star_zero]
          · exact congr_fun (congr_fun h0.isHermitian.eq x) y
          · exact congr_fun (congr_fun h1.isHermitian.eq x) y, fun v => ?_⟩
        have hq : star v ⬝ᵥ (Matrix.fromBlocks ((c₀ : ℂ) • Γ₀ - Γ₀ ⊙ P i) 0 0
              ((c₁ : ℂ) • Γ₁ - Γ₁ ⊙ P i) *ᵥ v) =
            star (v ∘ Sum.inl) ⬝ᵥ (((c₀ : ℂ) • Γ₀ - Γ₀ ⊙ P i) *ᵥ (v ∘ Sum.inl)) +
            star (v ∘ Sum.inr) ⬝ᵥ (((c₁ : ℂ) • Γ₁ - Γ₁ ⊙ P i) *ᵥ (v ∘ Sum.inr)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
            add_zero, zero_add, Function.comp_apply]
        rw [hq]
        exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h0).2 _)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 _)
      have hblk3 : (Matrix.fromBlocks ((c₀ : ℂ) • Γ₀) (Γ ⊙ P i) (Γ ⊙ P i)ᴴ
          ((c₁ : ℂ) • Γ₁)).PosSemidef := by
        have hsum := hblk2.add hblk_slack
        have hrew : Matrix.fromBlocks (Γ₀ ⊙ P i) (Γ ⊙ P i) (Γ ⊙ P i)ᴴ (Γ₁ ⊙ P i) +
              Matrix.fromBlocks ((c₀ : ℂ) • Γ₀ - Γ₀ ⊙ P i) 0 0 ((c₁ : ℂ) • Γ₁ - Γ₁ ⊙ P i) =
            Matrix.fromBlocks ((c₀ : ℂ) • Γ₀) (Γ ⊙ P i) (Γ ⊙ P i)ᴴ ((c₁ : ℂ) • Γ₁) := by
          ext (x | x) (y | y) <;> simp
        rwa [hrew] at hsum
      have hc₀Γ₀_pd : ((c₀ : ℂ) • Γ₀).PosDef := hΓ₀.smul (Complex.lt_def.mpr ⟨hc0_pos, rfl⟩)
      have hc₁Γ₁_pd : ((c₁ : ℂ) • Γ₁).PosDef := hΓ₁.smul (Complex.lt_def.mpr ⟨hc1_pos, rfl⟩)
      have hschur := (posSemidef_fromBlocks_iff_schur hc₀Γ₀_pd hc₁Γ₁_pd.isHermitian).mp hblk3
      have hc₀Γ₀_inv : ((c₀ : ℂ) • Γ₀)⁻¹ = ((c₀⁻¹ : ℝ) : ℂ) • Γ₀⁻¹ := by
        have hne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
        have hΓ₀_unit : IsUnit Γ₀.det :=
          (Matrix.isUnit_iff_isUnit_det Γ₀).mp (hΓ₀.posSemidef.posDef_iff_isUnit.mp hΓ₀)
        have hmul : ((c₀ : ℂ) • Γ₀) * (((c₀⁻¹ : ℝ) : ℂ) • Γ₀⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv Γ₀ hΓ₀_unit]
          simp [hne]
        exact Matrix.inv_eq_right_inv hmul
      have hΓP_psd : (Γ ⊙ P i).PosSemidef := hΓ_pd.posSemidef.hadamard (hP i).1
      rw [hc₀Γ₀_inv, hΓP_psd.isHermitian.eq] at hschur
      have hschur_sc := hschur.smul (Complex.zero_le_real.mpr (le_of_lt hc0_pos))
      have hschur_rew : (c₀ : ℂ) • ((c₁ : ℂ) • Γ₁ - (Γ ⊙ P i) * (((c₀⁻¹ : ℝ) : ℂ) • Γ₀⁻¹) *
            (Γ ⊙ P i)) =
          (((c₀ * c₁ : ℝ) : ℂ)) • (Γ * Γ₀⁻¹ * Γ) - (Γ ⊙ P i) * Γ₀⁻¹ * (Γ ⊙ P i) := by
        rw [hΓ_riccati, smul_sub, smul_smul, Complex.ofReal_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul]
        congr 1
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc0_pos), Complex.ofReal_one, one_smul]
      rw [hschur_rew] at hschur_sc
      let X : Matrix ι ι ℂ := S₀⁻¹ * (Γ ⊙ P i) * S₀⁻¹
      let Y : Matrix ι ι ℂ := ((Real.sqrt (c₀ * c₁) : ℝ) : ℂ) • (S₀⁻¹ * Γ * S₀⁻¹)
      have hX_psd : X.PosSemidef := by
        have : X = (S₀⁻¹)ᴴ * (Γ ⊙ P i) * S₀⁻¹ := by rw [hS₀inv_pd.isHermitian.eq]
        rw [this]; exact hΓP_psd.conjTranspose_mul_mul_same S₀⁻¹
      have hY_pd : Y.PosDef := by
        have h1 : (S₀⁻¹ * Γ * S₀⁻¹).PosDef := by
          have : S₀⁻¹ * Γ * S₀⁻¹ = SM := by
            calc S₀⁻¹ * Γ * S₀⁻¹ = (S₀⁻¹ * S₀) * SM * (S₀ * S₀⁻¹) := by
                  simp only [Γ, Matrix.mul_assoc]
              _ = SM := by
                  rw [Matrix.nonsing_inv_mul S₀ hS₀_unit, Matrix.mul_nonsing_inv S₀ hS₀_unit,
                    Matrix.one_mul, Matrix.mul_one]
          rw [this]; exact hSM_pd
        exact h1.smul (Complex.lt_def.mpr ⟨Real.sqrt_pos.mpr (mul_pos hc0_pos hc1_pos), rfl⟩)
      have hsq_le : X * X ≤ Y * Y := by
        rw [Matrix.le_iff]
        have hconj := hschur_sc.conjTranspose_mul_mul_same S₀⁻¹
        have hrew : (S₀⁻¹)ᴴ * ((((c₀ * c₁ : ℝ) : ℂ)) • (Γ * Γ₀⁻¹ * Γ) -
              (Γ ⊙ P i) * Γ₀⁻¹ * (Γ ⊙ P i)) * S₀⁻¹ = Y * Y - X * X := by
          rw [hS₀inv_pd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul]
          have hY2 : Y * Y = (((c₀ * c₁ : ℝ) : ℂ)) • (S₀⁻¹ * (Γ * Γ₀⁻¹ * Γ) * S₀⁻¹) := by
            simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (mul_nonneg (le_of_lt hc0_pos) (le_of_lt hc1_pos)), hΓ₀_inv,
              Matrix.mul_assoc]
          have hX2 : X * X = S₀⁻¹ * ((Γ ⊙ P i) * Γ₀⁻¹ * (Γ ⊙ P i)) * S₀⁻¹ := by
            simp only [X, hΓ₀_inv, Matrix.mul_assoc]
          rw [hY2, hX2]
        rwa [hrew] at hconj
      have hXY := posSemidef_le_of_sq_le hX_psd hY_pd hsq_le
      rw [Matrix.le_iff]
      have hback := (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same S₀
      have hback_rew : S₀ᴴ * (Y - X) * S₀ = ((Real.sqrt (c₀ * c₁) : ℝ) : ℂ) • Γ - Γ ⊙ P i := by
        rw [hS₀_pd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        · calc S₀ * Y * S₀ = ((Real.sqrt (c₀ * c₁) : ℝ) : ℂ) •
                ((S₀ * S₀⁻¹) * Γ * (S₀⁻¹ * S₀)) := by
                simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = ((Real.sqrt (c₀ * c₁) : ℝ) : ℂ) • Γ := by
                rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.nonsing_inv_mul S₀ hS₀_unit,
                  Matrix.one_mul, Matrix.mul_one]
        · calc S₀ * X * S₀ = (S₀ * S₀⁻¹) * (Γ ⊙ P i) * (S₀⁻¹ * S₀) := by
                simp only [X, Matrix.mul_assoc]
            _ = Γ ⊙ P i := by
                rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.nonsing_inv_mul S₀ hS₀_unit,
                  Matrix.one_mul, Matrix.mul_one]
      rwa [hback_rew] at hback
    have hA_bound : hsInnerRe Γ A ≤ Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₁ A) := by
      let SA := CFC.sqrt A
      have hSA_herm : SA.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
      have hSA_sq : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
      let X₀ : Matrix ι ι ℂ := S₀ * SA
      let X₁ : Matrix ι ι ℂ := S₁ * SA
      have hin : hsInner Γ A = hsInner X₀ (U * X₁) := by
        simp only [hsInner_def]
        rw [hΓ_pd.isHermitian.eq, hΓ_fac, ← hSA_sq]
        have hX0h : X₀ᴴ = SA * S₀ := by
          simp only [X₀, Matrix.conjTranspose_mul, hSA_herm.eq, hS₀_pd.isHermitian.eq]
        rw [hX0h]
        calc (S₀ * U * S₁ * (SA * SA)).trace
            = ((S₀ * U * S₁ * SA) * SA).trace := by simp only [Matrix.mul_assoc]
          _ = (SA * (S₀ * U * S₁ * SA)).trace := Matrix.trace_mul_comm _ _
          _ = (SA * S₀ * (U * X₁)).trace := by simp only [X₁, Matrix.mul_assoc]
      have hX0_norm : hsInnerRe X₀ X₀ = hsInnerRe Γ₀ A := by
        simp only [hsInnerRe_def, hsInner_def]
        have hX0h : X₀ᴴ = SA * S₀ := by
          simp only [X₀, Matrix.conjTranspose_mul, hSA_herm.eq, hS₀_pd.isHermitian.eq]
        rw [hX0h, hΓ₀.isHermitian.eq]
        congr 1
        calc (SA * S₀ * (S₀ * SA)).trace = (SA * (S₀ * S₀) * SA).trace := by
              simp only [Matrix.mul_assoc]
          _ = (SA * SA * Γ₀).trace := by rw [hS₀_sq, Matrix.trace_mul_cycle]
          _ = (Γ₀ * A).trace := by rw [hSA_sq, Matrix.trace_mul_comm]
      have hUX1_norm : hsInnerRe (U * X₁) (U * X₁) = hsInnerRe Γ₁ A := by
        simp only [hsInnerRe_def, hsInner_def]
        have hX1h : (U * X₁)ᴴ = SA * S₁ * Uᴴ := by
          simp only [X₁, Matrix.conjTranspose_mul, hSA_herm.eq, hS₁_pd.isHermitian.eq,
            Matrix.mul_assoc]
        rw [hX1h, hΓ₁.isHermitian.eq]
        congr 1
        calc (SA * S₁ * Uᴴ * (U * (S₁ * SA))).trace
            = (SA * S₁ * (Uᴴ * U) * S₁ * SA).trace := by simp only [Matrix.mul_assoc]
          _ = (SA * (S₁ * S₁) * SA).trace := by
              rw [hU_unitary_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (SA * SA * Γ₁).trace := by rw [hS₁_sq, Matrix.trace_mul_cycle]
          _ = (Γ₁ * A).trace := by rw [hSA_sq, Matrix.trace_mul_comm]
      calc hsInnerRe Γ A
          = (hsInner X₀ (U * X₁)).re := by rw [hsInnerRe_def, hin]
        _ ≤ ‖hsInner X₀ (U * X₁)‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (hsInnerRe X₀ X₀) * Real.sqrt (hsInnerRe (U * X₁) (U * X₁)) :=
            norm_hsInner_le X₀ (U * X₁)
        _ = Real.sqrt (hsInnerRe Γ₀ A) * Real.sqrt (hsInnerRe Γ₁ A) := by
            rw [hX0_norm, hUX1_norm]
        _ = Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₁ A) :=
            (Real.sqrt_mul (hsInnerRe_nonneg_of_posSemidef hΓ₀.posSemidef hA) _).symm
    have hB_bound : hsInnerRe Γ⁻¹ B ≤ Real.sqrt (hsInnerRe Γ₀⁻¹ B * hsInnerRe Γ₁⁻¹ B) := by
      let SB := CFC.sqrt B
      have hSB_herm : SB.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
      have hSB_sq : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
      let Y₁ : Matrix ι ι ℂ := S₁⁻¹ * SB
      let Y₀ : Matrix ι ι ℂ := S₀⁻¹ * SB
      have hin : hsInner Γ⁻¹ B = hsInner Y₁ (Uᴴ * Y₀) := by
        simp only [hsInner_def]
        rw [(posDef_inv hΓ_pd).isHermitian.eq, hΓ_inv_fac, ← hSB_sq]
        have hY1h : Y₁ᴴ = SB * S₁⁻¹ := by
          simp only [Y₁, Matrix.conjTranspose_mul, hSB_herm.eq, hS₁inv_pd.isHermitian.eq]
        rw [hY1h]
        calc (S₁⁻¹ * Uᴴ * S₀⁻¹ * (SB * SB)).trace
            = ((S₁⁻¹ * Uᴴ * S₀⁻¹ * SB) * SB).trace := by simp only [Matrix.mul_assoc]
          _ = (SB * (S₁⁻¹ * Uᴴ * S₀⁻¹ * SB)).trace := Matrix.trace_mul_comm _ _
          _ = (SB * S₁⁻¹ * (Uᴴ * Y₀)).trace := by simp only [Y₀, Matrix.mul_assoc]
      have hY1_norm : hsInnerRe Y₁ Y₁ = hsInnerRe Γ₁⁻¹ B := by
        simp only [hsInnerRe_def, hsInner_def]
        have hY1h : Y₁ᴴ = SB * S₁⁻¹ := by
          simp only [Y₁, Matrix.conjTranspose_mul, hSB_herm.eq, hS₁inv_pd.isHermitian.eq]
        rw [hY1h, (posDef_inv hΓ₁).isHermitian.eq]
        congr 1
        calc (SB * S₁⁻¹ * (S₁⁻¹ * SB)).trace = (SB * (S₁⁻¹ * S₁⁻¹) * SB).trace := by
              simp only [Matrix.mul_assoc]
          _ = (SB * SB * Γ₁⁻¹).trace := by rw [← hΓ₁_inv, Matrix.trace_mul_cycle]
          _ = (Γ₁⁻¹ * B).trace := by rw [hSB_sq, Matrix.trace_mul_comm]
      have hUY0_norm : hsInnerRe (Uᴴ * Y₀) (Uᴴ * Y₀) = hsInnerRe Γ₀⁻¹ B := by
        simp only [hsInnerRe_def, hsInner_def]
        have hY0h : (Uᴴ * Y₀)ᴴ = SB * S₀⁻¹ * U := by
          simp only [Y₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSB_herm.eq,
            hS₀inv_pd.isHermitian.eq, Matrix.mul_assoc]
        rw [hY0h, (posDef_inv hΓ₀).isHermitian.eq]
        congr 1
        calc (SB * S₀⁻¹ * U * (Uᴴ * (S₀⁻¹ * SB))).trace
            = (SB * S₀⁻¹ * (U * Uᴴ) * S₀⁻¹ * SB).trace := by simp only [Matrix.mul_assoc]
          _ = (SB * (S₀⁻¹ * S₀⁻¹) * SB).trace := by
              rw [hU_unitary_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (SB * SB * Γ₀⁻¹).trace := by rw [← hΓ₀_inv, Matrix.trace_mul_cycle]
          _ = (Γ₀⁻¹ * B).trace := by rw [hSB_sq, Matrix.trace_mul_comm]
      calc hsInnerRe Γ⁻¹ B
          = (hsInner Y₁ (Uᴴ * Y₀)).re := by rw [hsInnerRe_def, hin]
        _ ≤ ‖hsInner Y₁ (Uᴴ * Y₀)‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (hsInnerRe Y₁ Y₁) * Real.sqrt (hsInnerRe (Uᴴ * Y₀) (Uᴴ * Y₀)) :=
            norm_hsInner_le Y₁ (Uᴴ * Y₀)
        _ = Real.sqrt (hsInnerRe Γ₁⁻¹ B) * Real.sqrt (hsInnerRe Γ₀⁻¹ B) := by
            rw [hY1_norm, hUY0_norm]
        _ = Real.sqrt (hsInnerRe Γ₀⁻¹ B * hsInnerRe Γ₁⁻¹ B) := by
            rw [mul_comm, ← Real.sqrt_mul
              (hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ₀).posSemidef hB)]
    have ha0 := hsInnerRe_nonneg_of_posSemidef hΓ₀.posSemidef hA
    have ha1 := hsInnerRe_nonneg_of_posSemidef hΓ₁.posSemidef hA
    have hb0 := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ₀).posSemidef hB
    have hb1 := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ₁).posSemidef hB
    have hprod_le : hsInnerRe Γ A * hsInnerRe Γ⁻¹ B ≤
        Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) *
          Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B) := by
      calc hsInnerRe Γ A * hsInnerRe Γ⁻¹ B
          ≤ Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₁ A) *
              Real.sqrt (hsInnerRe Γ₀⁻¹ B * hsInnerRe Γ₁⁻¹ B) :=
            mul_le_mul hA_bound hB_bound
              (hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ_pd).posSemidef hB)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt ((hsInnerRe Γ₀ A * hsInnerRe Γ₁ A) *
              (hsInnerRe Γ₀⁻¹ B * hsInnerRe Γ₁⁻¹ B)) :=
            (Real.sqrt_mul (mul_nonneg ha0 ha1) _).symm
        _ = Real.sqrt ((hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) *
              (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B)) := by ring_nf
        _ = Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) *
              Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B) :=
            Real.sqrt_mul (mul_nonneg ha0 hb0) _
    exact (filteredFidelity_le_of_posDef hΓ_pd hΓ_filt).trans (Real.sqrt_le_sqrt hprod_le)
  have hF_sq : (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 ≤
      filteredFidelity c₀ A B P * filteredFidelity c₁ A B P := by
    have hstep1 : ∀ Γ₁ : Matrix ι ι ℂ, Γ₁.PosDef → (∀ i : κ, Γ₁ ⊙ P i ≤ (c₁ : ℂ) • Γ₁) →
        (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 ≤
          filteredFidelity c₀ A B P * Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B) := by
      intro Γ₁ hΓ₁ hfilt₁
      set v₁ := Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B)
      have hv₁_nn : 0 ≤ v₁ := Real.sqrt_nonneg _
      by_cases hv₁0 : v₁ = 0
      · have h0 := hpair 1 Γ₁ Matrix.PosDef.one hΓ₁ (one_feasible_filteredFidelity hc₀ hP) hfilt₁
        change filteredFidelity (Real.sqrt (c₀ * c₁)) A B P ≤
          Real.sqrt (Real.sqrt (hsInnerRe 1 A * hsInnerRe 1⁻¹ B) * v₁) at h0
        rw [hv₁0, mul_zero, Real.sqrt_zero] at h0
        have hF0 : filteredFidelity (Real.sqrt (c₀ * c₁)) A B P = 0 :=
          le_antisymm h0 (filteredFidelity_nonneg hcm_ge1 A B hP)
        rw [hF0, hv₁0]; norm_num
      · have hv₁_pos : 0 < v₁ := lt_of_le_of_ne hv₁_nn (Ne.symm hv₁0)
        have hdiv : (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 / v₁ ≤
            filteredFidelity c₀ A B P := by
          refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc₀ hP, rfl⟩ ?_
          rintro _ ⟨Γ₀, hΓ₀, hfilt₀, rfl⟩
          have h0 := hpair Γ₀ Γ₁ hΓ₀ hΓ₁ hfilt₀ hfilt₁
          have hsq0 : (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 ≤
              Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) * v₁ := by
            calc (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2
                ≤ (Real.sqrt (Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) * v₁)) ^ 2 :=
                  sq_le_sq₀ (filteredFidelity_nonneg hcm_ge1 A B hP) (Real.sqrt_nonneg _) |>.mpr h0
              _ = Real.sqrt (hsInnerRe Γ₀ A * hsInnerRe Γ₀⁻¹ B) * v₁ :=
                  Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hv₁_nn)
          exact (div_le_iff₀ hv₁_pos).mpr hsq0
        exact (div_le_iff₀ hv₁_pos).mp hdiv
    set f₀ := filteredFidelity c₀ A B P
    have hf₀_nn : 0 ≤ f₀ := filteredFidelity_nonneg hc₀ A B hP
    by_cases hf₀0 : f₀ = 0
    · have h0 := hstep1 1 Matrix.PosDef.one (one_feasible_filteredFidelity hc₁ hP)
      rw [hf₀0, zero_mul] at h0
      have hsq0 : (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 = 0 :=
        le_antisymm h0 (sq_nonneg _)
      rw [hsq0, hf₀0, zero_mul]
    · have hf₀_pos : 0 < f₀ := lt_of_le_of_ne hf₀_nn (Ne.symm hf₀0)
      have hdiv : (filteredFidelity (Real.sqrt (c₀ * c₁)) A B P) ^ 2 / f₀ ≤
          filteredFidelity c₁ A B P := by
        refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc₁ hP, rfl⟩ ?_
        rintro _ ⟨Γ₁, hΓ₁, hfilt₁, rfl⟩
        exact (div_le_iff₀ hf₀_pos).mpr (by
          have h := hstep1 Γ₁ hΓ₁ hfilt₁
          linarith [mul_comm f₀ (Real.sqrt (hsInnerRe Γ₁ A * hsInnerRe Γ₁⁻¹ B))])
      have := (div_le_iff₀ hf₀_pos).mp hdiv
      linarith
  have hF_nn := filteredFidelity_nonneg hcm_ge1 A B hP
  have hrhs_nn : 0 ≤ filteredFidelity c₀ A B P * filteredFidelity c₁ A B P :=
    mul_nonneg (filteredFidelity_nonneg hc₀ A B hP) (filteredFidelity_nonneg hc₁ A B hP)
  exact (sq_le_sq₀ hF_nn (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hrhs_nn]; exact hF_sq)

/-- Item (iii) of `prop:filtered-fidelity-properties` (Log-log convexity in `c`):
For `c₀, c₁ > 1` and `λ ∈ [0, 1]`,
`F_{c₀^{1-λ} c₁^λ}(A, B | {P_i}) ≤ F_{c₀}(A, B | {P_i})^{1-λ} F_{c₁}(A, B | {P_i})^λ`. -/
theorem filteredFidelity_log_log_convex {c₀ c₁ lam : ℝ}
    (hc₀ : 1 < c₀) (hc₁ : 1 < c₁) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity (c₀ ^ (1 - lam) * c₁ ^ lam) A B P ≤
      (filteredFidelity c₀ A B P) ^ (1 - lam) * (filteredFidelity c₁ A B P) ^ lam := by
  have hc0_pos : 0 < c₀ := by linarith
  have hc1_pos : 0 < c₁ := by linarith
  have hf0_nn : 0 ≤ filteredFidelity c₀ A B P := filteredFidelity_nonneg (le_of_lt hc₀) A B hP
  have hf1_nn : 0 ≤ filteredFidelity c₁ A B P := filteredFidelity_nonneg (le_of_lt hc₁) A B hP
  -- First prove for dyadic rationals k / 2^n by induction on n
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n →
      let t : ℝ := (k : ℝ) / ((2 : ℝ) ^ n)
      filteredFidelity (c₀ ^ (1 - t) * c₁ ^ t) A B P ≤
        (filteredFidelity c₀ A B P) ^ (1 - t) * (filteredFidelity c₁ A B P) ^ t := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk
      dsimp only
      set t : ℝ := (k : ℝ) / ((2 : ℝ) ^ (n + 1))
      by_cases heven : Even k
      · rcases heven with ⟨m, rfl⟩
        have hm : m ≤ 2 ^ n := by omega
        have ht : t = (m : ℝ) / (2 : ℝ) ^ n := by
          simp only [t]; push_cast; rw [pow_succ]; ring
        rw [ht]; exact ih m hm
      · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
        rcases hodd with ⟨m, rfl⟩
        have hm0 : m ≤ 2 ^ n := by omega
        have hm1 : m + 1 ≤ 2 ^ n := by omega
        set t₀ : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        set t₁ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have ht_mid : t = (t₀ + t₁) / 2 := by
          simp only [t, t₀, t₁]; push_cast; rw [pow_succ]; ring
        have h1t_mid : 1 - t = ((1 - t₀) + (1 - t₁)) / 2 := by linarith
        set d₀ : ℝ := c₀ ^ (1 - t₀) * c₁ ^ t₀
        set d₁ : ℝ := c₀ ^ (1 - t₁) * c₁ ^ t₁
        have ht0_le : t₀ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm0)
        have ht1_le : t₁ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm1)
        have hd0_ge1 : 1 ≤ d₀ :=
          one_le_mul_of_one_le_of_one_le
            (Real.one_le_rpow (le_of_lt hc₀) (by linarith))
            (Real.one_le_rpow (le_of_lt hc₁) (by positivity))
        have hd1_ge1 : 1 ≤ d₁ :=
          one_le_mul_of_one_le_of_one_le
            (Real.one_le_rpow (le_of_lt hc₀) (by linarith))
            (Real.one_le_rpow (le_of_lt hc₁) (by positivity))
        have hsqrt_c : Real.sqrt (d₀ * d₁) = c₀ ^ (1 - t) * c₁ ^ t := by
          have hc_eq : d₀ * d₁ = (c₀ ^ (1 - t) * c₁ ^ t) ^ 2 := by
            simp only [d₀, d₁]
            rw [mul_pow, ← Real.rpow_natCast (c₀ ^ (1 - t)) 2, ← Real.rpow_mul (le_of_lt hc0_pos),
              ← Real.rpow_natCast (c₁ ^ t) 2, ← Real.rpow_mul (le_of_lt hc1_pos)]
            calc c₀ ^ (1 - t₀) * c₁ ^ t₀ * (c₀ ^ (1 - t₁) * c₁ ^ t₁)
                = (c₀ ^ (1 - t₀) * c₀ ^ (1 - t₁)) * (c₁ ^ t₀ * c₁ ^ t₁) := by ring
              _ = c₀ ^ ((1 - t₀) + (1 - t₁)) * c₁ ^ (t₀ + t₁) := by
                  rw [← Real.rpow_add hc0_pos, ← Real.rpow_add hc1_pos]
              _ = c₀ ^ ((1 - t) * (2 : ℕ)) * c₁ ^ (t * (2 : ℕ)) := by
                  push_cast; congr 2 <;> linarith
          rw [hc_eq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (le_of_lt hc0_pos) _)
            (Real.rpow_nonneg (le_of_lt hc1_pos) _))]
        have hmid := filteredFidelity_midpoint hd0_ge1 hd1_ge1 hA hB hP
        rw [hsqrt_c] at hmid
        have hih0 := ih m hm0
        have hih1 := ih (m + 1) hm1
        have hprod : filteredFidelity d₀ A B P * filteredFidelity d₁ A B P ≤
            ((filteredFidelity c₀ A B P) ^ (1 - t) * (filteredFidelity c₁ A B P) ^ t) ^ 2 := by
          have h1 := mul_le_mul hih0 hih1
            (filteredFidelity_nonneg hd1_ge1 A B hP)
            (mul_nonneg (Real.rpow_nonneg hf0_nn _) (Real.rpow_nonneg hf1_nn _))
          refine h1.trans (le_of_eq ?_)
          have ht_pos : 0 < t := by simp only [t]; positivity
          have h1t_pos : 0 < 1 - t := by
            have : 2 * m + 1 < 2 ^ (n + 1) := by
              have hne : 2 * m + 1 ≠ 2 ^ (n + 1) := by
                intro heq
                have : Even (2 ^ (n + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero n)
                rw [← heq] at this
                exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ this
              omega
            have hlt : t < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast this)
            linarith
          have hpow0 : (filteredFidelity c₀ A B P) ^ (1 - t₀) *
              (filteredFidelity c₀ A B P) ^ (1 - t₁) =
              ((filteredFidelity c₀ A B P) ^ (1 - t)) ^ 2 := by
            by_cases hf0z : filteredFidelity c₀ A B P = 0
            · rw [hf0z, Real.zero_rpow (ne_of_gt h1t_pos), zero_pow (by norm_num)]
              have hm_lt : m < 2 ^ n := by omega
              have ht0_lt : t₀ < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hm_lt)
              have h1t0_pos : 0 < 1 - t₀ := by linarith
              rw [Real.zero_rpow (ne_of_gt h1t0_pos), zero_mul]
            · have hf0p : 0 < filteredFidelity c₀ A B P := lt_of_le_of_ne hf0_nn (Ne.symm hf0z)
              rw [← Real.rpow_add hf0p, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hf0_nn]
              congr 1; push_cast; linarith
          have hpow1 : (filteredFidelity c₁ A B P) ^ t₀ *
              (filteredFidelity c₁ A B P) ^ t₁ =
              ((filteredFidelity c₁ A B P) ^ t) ^ 2 := by
            by_cases hf1z : filteredFidelity c₁ A B P = 0
            · rw [hf1z, Real.zero_rpow (ne_of_gt ht_pos), zero_pow (by norm_num)]
              have ht1_pos : 0 < t₁ := by simp only [t₁]; positivity
              rw [Real.zero_rpow (ne_of_gt ht1_pos), mul_zero]
            · have hf1p : 0 < filteredFidelity c₁ A B P := lt_of_le_of_ne hf1_nn (Ne.symm hf1z)
              rw [← Real.rpow_add hf1p, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hf1_nn]
              congr 1; push_cast; linarith
          calc (filteredFidelity c₀ A B P) ^ (1 - t₀) * (filteredFidelity c₁ A B P) ^ t₀ *
                ((filteredFidelity c₀ A B P) ^ (1 - t₁) * (filteredFidelity c₁ A B P) ^ t₁)
              = ((filteredFidelity c₀ A B P) ^ (1 - t₀) * (filteredFidelity c₀ A B P) ^ (1 - t₁)) *
                ((filteredFidelity c₁ A B P) ^ t₀ * (filteredFidelity c₁ A B P) ^ t₁) := by ring
            _ = ((filteredFidelity c₀ A B P) ^ (1 - t)) ^ 2 *
                ((filteredFidelity c₁ A B P) ^ t) ^ 2 := by rw [hpow0, hpow1]
            _ = ((filteredFidelity c₀ A B P) ^ (1 - t) *
                (filteredFidelity c₁ A B P) ^ t) ^ 2 := by rw [mul_pow]
        refine hmid.trans ((Real.sqrt_le_sqrt hprod).trans ?_)
        rw [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hf0_nn _) (Real.rpow_nonneg hf1_nn _))]
  by_cases h0 : lam = 0
  · subst h0; simp
  by_cases h1 : lam = 1
  · subst h1; simp
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
  have hlam_lt1 : lam < 1 := lt_of_le_of_ne hlam1 h1
  have hmono_case : ∀ {a b μ : ℝ}, 1 < a → a ≤ b → 0 < μ → μ < 1 →
      (∀ (n k : ℕ), k ≤ 2 ^ n →
        filteredFidelity (a ^ (1 - (k : ℝ) / (2 : ℝ) ^ n) * b ^ ((k : ℝ) / (2 : ℝ) ^ n)) A B P ≤
          (filteredFidelity a A B P) ^ (1 - (k : ℝ) / (2 : ℝ) ^ n) *
            (filteredFidelity b A B P) ^ ((k : ℝ) / (2 : ℝ) ^ n)) →
      filteredFidelity (a ^ (1 - μ) * b ^ μ) A B P ≤
        (filteredFidelity a A B P) ^ (1 - μ) * (filteredFidelity b A B P) ^ μ := by
    intro a b μ ha hab hμ0 hμ1 hdy
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hfa_nn : 0 ≤ filteredFidelity a A B P := filteredFidelity_nonneg (le_of_lt ha) A B hP
    have hfb_nn : 0 ≤ filteredFidelity b A B P := filteredFidelity_nonneg (by linarith) A B hP
    let d : ℕ → ℝ := fun n => ((Nat.floor (μ * (2 : ℝ) ^ n) : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hd_le_μ : ∀ n, d n ≤ μ := fun n => by
      dsimp only [d]; rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have hμ_lt_d : ∀ n, μ - 1 / (2 : ℝ) ^ n < d n := fun n => by
      dsimp only [d]
      have h1 : μ * (2 : ℝ) ^ n < ((Nat.floor (μ * (2 : ℝ) ^ n) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2 := (div_lt_div_iff_of_pos_right h2p).mpr h1
      rw [mul_div_cancel_right₀ _ (ne_of_gt h2p), add_div] at h2
      linarith
    have hd_tendsto : Tendsto d atTop (𝓝 μ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ => μ - 1 / (2 : ℝ) ^ n) (h := fun _ => μ) ?_ tendsto_const_nhds
        (fun n => le_of_lt (hμ_lt_d n)) hd_le_μ
      have hinv : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrew : (fun n : ℕ => μ - 1 / (2 : ℝ) ^ n) = fun n => μ - (1 / 2 : ℝ) ^ n := by
        ext n; rw [div_pow, one_pow]
      rw [hrew]; simpa using tendsto_const_nhds.sub hinv
    have hd_le1 : ∀ n, Nat.floor (μ * (2 : ℝ) ^ n) ≤ 2 ^ n := fun n => by
      have h1 : μ * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      exact Nat.floor_le_of_le h1
    have hbound_n : ∀ n,
        filteredFidelity (a ^ (1 - μ) * b ^ μ) A B P ≤
          (filteredFidelity a A B P) ^ (1 - d n) * (filteredFidelity b A B P) ^ (d n) := fun n => by
      have hc_le : a ^ (1 - d n) * b ^ (d n) ≤ a ^ (1 - μ) * b ^ μ := by
        have hba : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
        have hrew : ∀ t : ℝ, a ^ (1 - t) * b ^ t = a * (b / a) ^ t := fun t => by
          rw [Real.div_rpow (le_of_lt hb_pos) (le_of_lt ha_pos),
            Real.rpow_sub ha_pos, Real.rpow_one]
          have hne : a ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos t)
          field_simp
        rw [hrew (d n), hrew μ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hba (hd_le_μ n))
          (le_of_lt ha_pos)
      have hcd_ge1 : 1 ≤ a ^ (1 - d n) * b ^ (d n) :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (le_of_lt ha) (by linarith [hd_le_μ n]))
          (Real.one_le_rpow (by linarith) (by positivity))
      exact (filteredFidelity_anti_c hcd_ge1 hc_le A B hP).trans (hdy n _ (hd_le1 n))
    by_cases hfa0 : filteredFidelity a A B P = 0
    · have h0 := hbound_n 0
      have hd0_lt1 : d 0 < 1 := lt_of_le_of_lt (hd_le_μ 0) hμ1
      rw [hfa0, Real.zero_rpow (by linarith), zero_mul] at h0
      rw [hfa0, Real.zero_rpow (by linarith), zero_mul]; exact h0
    by_cases hfb0 : filteredFidelity b A B P = 0
    · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hd_tendsto) (μ / 2) (by linarith)
      have hdn_pos : 0 < d N := by
        have hdist := hN N le_rfl
        rw [Real.dist_eq, abs_lt] at hdist; linarith
      have h0 := hbound_n N
      rw [hfb0, Real.zero_rpow (ne_of_gt hdn_pos), mul_zero] at h0
      rw [hfb0, Real.zero_rpow (ne_of_gt hμ0), mul_zero]; exact h0
    have hfa_pos : 0 < filteredFidelity a A B P := lt_of_le_of_ne hfa_nn (Ne.symm hfa0)
    have hfb_pos : 0 < filteredFidelity b A B P := lt_of_le_of_ne hfb_nn (Ne.symm hfb0)
    have htend_rhs : Tendsto (fun n => (filteredFidelity a A B P) ^ (1 - d n) *
        (filteredFidelity b A B P) ^ (d n)) atTop
        (𝓝 ((filteredFidelity a A B P) ^ (1 - μ) * (filteredFidelity b A B P) ^ μ)) :=
      ((tendsto_const_nhds.rpow (tendsto_const_nhds.sub hd_tendsto) (Or.inl (ne_of_gt hfa_pos))).mul
        (tendsto_const_nhds.rpow hd_tendsto (Or.inl (ne_of_gt hfb_pos))))
    exact ge_of_tendsto htend_rhs (Eventually.of_forall hbound_n)
  by_cases hle : c₀ ≤ c₁
  · exact hmono_case hc₀ hle hlam_pos hlam_lt1 hdyadic
  · push Not at hle
    have hdy_swap : ∀ (n k : ℕ), k ≤ 2 ^ n →
        filteredFidelity (c₁ ^ (1 - (k : ℝ) / (2 : ℝ) ^ n) * c₀ ^ ((k : ℝ) / (2 : ℝ) ^ n)) A B P ≤
          (filteredFidelity c₁ A B P) ^ (1 - (k : ℝ) / (2 : ℝ) ^ n) *
            (filteredFidelity c₀ A B P) ^ ((k : ℝ) / (2 : ℝ) ^ n) := by
      intro n k hk
      have h := hdyadic n (2 ^ n - k) (Nat.sub_le _ _)
      have heq : ((2 ^ n - k : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 - (k : ℝ) / (2 : ℝ) ^ n := by
        rw [Nat.cast_sub hk]; push_cast
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
      have heq2 : 1 - (1 - (k : ℝ) / (2 : ℝ) ^ n) = (k : ℝ) / (2 : ℝ) ^ n := by ring
      simpa only [heq, heq2, mul_comm] using h
    have hres := hmono_case hc₁ (le_of_lt hle) (by linarith : 0 < 1 - lam)
      (by linarith : 1 - lam < 1) hdy_swap
    simpa [sub_sub_cancel, mul_comm] using hres

end LogLogConvexity

/-! ### Item (vi): Subadditivity and joint continuity (`prop:filtered-fidelity-properties` vi) -/

section JointContinuity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]

omit [Finite κ] in
/-- Resolvent perturbation preserves feasibility: if `Γ ≻ 0` satisfies `Γ ⊙ P_i ⪯ c Γ` for `c > 1`
and `ε > 0`, then `Γ_ε := (Γ⁻¹ + ε I)⁻¹` also satisfies `Γ_ε ⊙ P_i ⪯ c Γ_ε`. -/
lemma resolvent_feasible {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε)
    {Γ : Matrix ι ι ℂ} (hΓ : Γ.PosDef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    (hfilt : ∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) :
    let Γε := (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
    Γε.PosDef ∧ Γε ≤ Γ ∧ Γε ≤ ((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ∧
    ∀ i : κ, Γε ⊙ P i ≤ (c : ℂ) • Γε := by
  intro Γε
  have hε_pos_c : (0 : ℂ) < (ε : ℂ) := Complex.lt_def.mpr ⟨hε, rfl⟩
  have hΓinv_pd : Γ⁻¹.PosDef := posDef_inv hΓ
  have hε1_pd : ((ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul hε_pos_c
  have hsum_pd : (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := hΓinv_pd.add hε1_pd
  have hΓε_pd : Γε.PosDef := posDef_inv hsum_pd
  have hΓ_unit : IsUnit Γ.det :=
    (Matrix.isUnit_iff_isUnit_det Γ).mp (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)
  have hΓinv_inv : (Γ⁻¹)⁻¹ = Γ :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Γ hΓ_unit)
  have hΓε_le_Γ : Γε ≤ Γ := by
    rw [← hΓinv_inv]; refine posDef_inv_anti hΓinv_pd hsum_pd ?_
    rw [Matrix.le_iff]; simpa using hε1_pd.posSemidef
  have hΓε_le_invε : Γε ≤ ((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hinv_eq : ((ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = ((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      have hmul : ((ε : ℂ) • (1 : Matrix ι ι ℂ)) * (((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]; simp [hne]
      exact Matrix.inv_eq_right_inv hmul
    rw [← hinv_eq]; refine posDef_inv_anti hε1_pd hsum_pd ?_
    rw [Matrix.le_iff]; simpa [add_sub_cancel_right] using hΓinv_pd.posSemidef
  have hresolvent_id : ∀ t : ℝ, 0 < t →
      ((t : ℂ) • (Γ⁻¹ + (t : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) =
        1 - (1 + (t : ℂ) • Γ)⁻¹ := by
    intro t ht
    have ht_c : (0 : ℂ) < (t : ℂ) := Complex.lt_def.mpr ⟨ht, rfl⟩
    have h1t_pd : (1 + (t : ℂ) • Γ).PosDef := Matrix.PosDef.one.add (hΓ.smul ht_c)
    have h1t_unit : IsUnit (1 + (t : ℂ) • Γ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (h1t_pd.posSemidef.posDef_iff_isUnit.mp h1t_pd)
    have hinv_rel : (Γ⁻¹ + (t : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = Γ * (1 + (t : ℂ) • Γ)⁻¹ := by
      have hmul : (Γ⁻¹ + (t : ℂ) • (1 : Matrix ι ι ℂ)) * (Γ * (1 + (t : ℂ) • Γ)⁻¹) = 1 := by
        calc (Γ⁻¹ + (t : ℂ) • (1 : Matrix ι ι ℂ)) * (Γ * (1 + (t : ℂ) • Γ)⁻¹)
            = ((Γ⁻¹ + (t : ℂ) • (1 : Matrix ι ι ℂ)) * Γ) * (1 + (t : ℂ) • Γ)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = (1 + (t : ℂ) • Γ) * (1 + (t : ℂ) • Γ)⁻¹ := by
                rw [Matrix.add_mul, Matrix.nonsing_inv_mul Γ hΓ_unit, Matrix.smul_mul,
                  Matrix.one_mul]
          _ = 1 := Matrix.mul_nonsing_inv _ h1t_unit
      exact Matrix.inv_eq_right_inv hmul
    rw [hinv_rel]
    have h1 : (1 + (t : ℂ) • Γ) * (1 + (t : ℂ) • Γ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h1t_unit
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h1
    exact eq_sub_of_add_eq' h1
  have hfilt_ε : ∀ i : κ, Γε ⊙ P i ≤ (c : ℂ) • Γε := by
    intro i
    have hΓε_rew : Γε = ((ε⁻¹ : ℝ) : ℂ) • (1 - (1 + (ε : ℂ) • Γ)⁻¹) := by
      rw [← hresolvent_id ε hε, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hε),
        Complex.ofReal_one, one_smul]
    have hhad_rew : Γε ⊙ P i = ((ε⁻¹ : ℝ) : ℂ) • (1 - (1 + (ε : ℂ) • Γ)⁻¹ ⊙ P i) := by
      rw [hΓε_rew]; ext x y
      simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp [(hP i).2 x]
      · simp [hxy, mul_assoc]
    have h1εΓ_pd : (1 + (ε : ℂ) • Γ).PosDef := Matrix.PosDef.one.add (hΓ.smul hε_pos_c)
    have hhad_inv := inv_hadamard_le_hadamard_inv h1εΓ_pd (hP i)
    have h1εΓ_had : (1 + (ε : ℂ) • Γ) ⊙ P i = 1 + (ε : ℂ) • (Γ ⊙ P i) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp [(hP i).2 x]
      · simp [hxy, mul_assoc]
    rw [h1εΓ_had] at hhad_inv
    have h1εΓP_pd : (1 + (ε : ℂ) • (Γ ⊙ P i)).PosDef :=
      Matrix.PosDef.one.add_posSemidef ((hΓ.posSemidef.hadamard (hP i).1).smul
        (Complex.zero_le_real.mpr (le_of_lt hε)))
    have h1εcΓ_pd : (1 + ((ε * c : ℝ) : ℂ) • Γ).PosDef :=
      Matrix.PosDef.one.add (hΓ.smul (Complex.lt_def.mpr ⟨mul_pos hε (by linarith), rfl⟩))
    have hle_mid : 1 + (ε : ℂ) • (Γ ⊙ P i) ≤ 1 + ((ε * c : ℝ) : ℂ) • Γ := by
      rw [Matrix.le_iff]
      have h1 := (Matrix.le_iff.mp (hfilt i)).smul (Complex.zero_le_real.mpr (le_of_lt hε))
      have hrew : (ε : ℂ) • ((c : ℂ) • Γ - Γ ⊙ P i) =
          (1 + ((ε * c : ℝ) : ℂ) • Γ) - (1 + (ε : ℂ) • (Γ ⊙ P i)) := by
        rw [smul_sub, smul_smul, Complex.ofReal_mul]; abel
      rwa [hrew] at h1
    have hinv_le : (1 + ((ε * c : ℝ) : ℂ) • Γ)⁻¹ ≤ (1 + (ε : ℂ) • Γ)⁻¹ ⊙ P i :=
      (posDef_inv_anti h1εΓP_pd h1εcΓ_pd hle_mid).trans hhad_inv
    have hsub_le : 1 - (1 + (ε : ℂ) • Γ)⁻¹ ⊙ P i ≤ 1 - (1 + ((ε * c : ℝ) : ℂ) • Γ)⁻¹ := by
      rw [Matrix.le_iff]
      have h := Matrix.le_iff.mp hinv_le
      have hrew : (1 - (1 + ((ε * c : ℝ) : ℂ) • Γ)⁻¹) - (1 - (1 + (ε : ℂ) • Γ)⁻¹ ⊙ P i) =
          (1 + (ε : ℂ) • Γ)⁻¹ ⊙ P i - (1 + ((ε * c : ℝ) : ℂ) • Γ)⁻¹ := by abel
      rwa [hrew]
    have hstep1 : Γε ⊙ P i ≤ (c : ℂ) • (Γ⁻¹ + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ := by
      rw [hhad_rew]
      have hsc : ((ε⁻¹ : ℝ) : ℂ) • (1 - (1 + ((ε * c : ℝ) : ℂ) • Γ)⁻¹) =
          (c : ℂ) • (Γ⁻¹ + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ := by
        rw [← hresolvent_id (ε * c) (mul_pos hε (by linarith)), smul_smul, ← Complex.ofReal_mul]
        congr 1; congr 1; have hne : ε ≠ 0 := ne_of_gt hε; field_simp
      rw [← hsc, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hsub_le).smul (Complex.zero_le_real.mpr (by positivity))
    have hsumc_pd : (Γ⁻¹ + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
      hΓinv_pd.add (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨mul_pos hε (by linarith), rfl⟩))
    have hstep2 : (Γ⁻¹ + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ ≤ Γε := by
      refine posDef_inv_anti hsum_pd hsumc_pd ?_
      rw [Matrix.le_iff]
      have hrew : (Γ⁻¹ + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
            (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ)) =
          (((ε * (c - 1) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by ext x y; simp; ring
      rw [hrew]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (mul_nonneg (le_of_lt hε)
        (by linarith)))
    refine hstep1.trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hstep2).smul (Complex.zero_le_real.mpr (by linarith))
  exact ⟨hΓε_pd, hΓε_le_Γ, hΓε_le_invε, hfilt_ε⟩

/-- Subadditivity claim from Appendix C.3 (used in the proof of item (vi)):
For `c > 1` and `X, Y, D ⪰ 0`,
`F_c(X + D, Y | {P_i}) ≤ F_c(X, Y | {P_i}) + √(Tr D · Tr Y)`. -/
lemma filteredFidelity_add_le {c : ℝ} (hc : 1 < c)
    {X Y D : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (hD : D.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity c (X + D) Y P ≤
      filteredFidelity c X Y P + Real.sqrt (D.trace.re * Y.trace.re) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have htrD : 0 ≤ D.trace.re := by
    have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hD
    simpa [hsInnerRe_def, hsInner_def] using this
  have htrY : 0 ≤ Y.trace.re := by
    have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hY
    simpa [hsInnerRe_def, hsInner_def] using this
  have hfor_Γ : ∀ Γ : Matrix ι ι ℂ, Γ.PosDef → (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) →
      filteredFidelity c (X + D) Y P ≤
        (1 / 2 : ℝ) * (hsInnerRe Γ X + hsInnerRe Γ⁻¹ Y) + Real.sqrt (D.trace.re * Y.trace.re) := by
    intro Γ hΓ hfilt
    have hfor_ε : ∀ ε : ℝ, 0 < ε →
        filteredFidelity c (X + D) Y P ≤
          (1 / 2 : ℝ) * (hsInnerRe Γ X + hsInnerRe Γ⁻¹ Y) +
            D.trace.re / (2 * ε) + ε * Y.trace.re / 2 := by
      intro ε hε
      obtain ⟨hΓε_pd, hΓε_le_Γ, hΓε_le_invε, hΓε_filt⟩ := resolvent_feasible hc hε hΓ hP hfilt
      have h1 := filteredFidelity_le_arith_of_posDef (hX.add hD) hY hΓε_pd hΓε_filt
      have hΓε_inv : ((Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)⁻¹ =
          Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ) := by
        have hsum_pd : (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
          (posDef_inv hΓ).add (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨hε, rfl⟩))
        have hu : IsUnit (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (hsum_pd.posSemidef.posDef_iff_isUnit.mp hsum_pd)
        exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hu)
      have hA_split : hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ (X + D) =
          hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ X +
          hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ D := by
        simp [hsInnerRe_def, hsInner_add_right]
      have hX_le : hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ X ≤ hsInnerRe Γ X :=
        hsInnerRe_mono_left hΓε_le_Γ hX
      have hD_le : hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ D ≤ ε⁻¹ * D.trace.re := by
        have h := hsInnerRe_mono_left hΓε_le_invε hD
        have hsc : hsInnerRe (((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) D = ε⁻¹ * D.trace.re := by
          simp [hsInnerRe_def, hsInner_def]
        rwa [hsc] at h
      have hY_eq : hsInnerRe ((Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)⁻¹ Y =
          hsInnerRe Γ⁻¹ Y + ε * Y.trace.re := by
        rw [hΓε_inv]
        have hadd : hsInnerRe (Γ⁻¹ + (ε : ℂ) • (1 : Matrix ι ι ℂ)) Y =
            hsInnerRe Γ⁻¹ Y + hsInnerRe ((ε : ℂ) • (1 : Matrix ι ι ℂ)) Y := by
          simp [hsInnerRe_def, hsInner_add_left]
        have hsc : hsInnerRe ((ε : ℂ) • (1 : Matrix ι ι ℂ)) Y = ε * Y.trace.re := by
          simp [hsInnerRe_def, hsInner_def]
        rw [hadd, hsc]
      rw [hA_split, hY_eq] at h1
      have hdiv : (1 / 2 : ℝ) * (ε⁻¹ * D.trace.re) = D.trace.re / (2 * ε) := by
        have hne : ε ≠ 0 := ne_of_gt hε; field_simp
      linarith
    by_cases hD0 : D.trace.re = 0
    · rw [hD0, zero_mul, Real.sqrt_zero, add_zero]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let ε : ℝ := δ / (Y.trace.re + 1)
      have hε : 0 < ε := div_pos hδ (by linarith)
      have h := hfor_ε ε hε; rw [hD0, zero_div, add_zero] at h
      have hterm : ε * Y.trace.re / 2 ≤ δ := by
        dsimp only [ε]
        have h1 : δ / (Y.trace.re + 1) * Y.trace.re ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      linarith
    by_cases hY0 : Y.trace.re = 0
    · rw [hY0, mul_zero, Real.sqrt_zero, add_zero]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let ε : ℝ := (D.trace.re + 1) / δ
      have hε : 0 < ε := div_pos (by linarith) hδ
      have h := hfor_ε ε hε; rw [hY0, mul_zero, zero_div, add_zero] at h
      have hterm : D.trace.re / (2 * ε) ≤ δ := by
        dsimp only [ε]; rw [div_le_iff₀ (by positivity)]
        have hne : δ ≠ 0 := ne_of_gt hδ
        have : 2 * ((D.trace.re + 1) / δ) * δ = 2 * (D.trace.re + 1) := by field_simp
        linarith
      linarith
    have hD_pos : 0 < D.trace.re := lt_of_le_of_ne htrD (Ne.symm hD0)
    have hY_pos : 0 < Y.trace.re := lt_of_le_of_ne htrY (Ne.symm hY0)
    let ε : ℝ := Real.sqrt (D.trace.re / Y.trace.re)
    have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hD_pos hY_pos)
    have h := hfor_ε ε hε
    have hsimp : D.trace.re / (2 * ε) + ε * Y.trace.re / 2 =
        Real.sqrt (D.trace.re * Y.trace.re) := by
      have hε_eq : ε = Real.sqrt D.trace.re / Real.sqrt Y.trace.re :=
        Real.sqrt_div (le_of_lt hD_pos) Y.trace.re
      have hsqD := Real.mul_self_sqrt (le_of_lt hD_pos)
      have hsqY := Real.mul_self_sqrt (le_of_lt hY_pos)
      have hsD_ne : Real.sqrt D.trace.re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
      have hsY_ne : Real.sqrt Y.trace.re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hY_pos)
      rw [hε_eq, Real.sqrt_mul (le_of_lt hD_pos)]; field_simp; nlinarith [hsqD, hsqY]
    linarith
  obtain ⟨harith, _, _⟩ := equiv_filtered_fidelity hc hX hY hP
  have hsub : filteredFidelity c (X + D) Y P - Real.sqrt (D.trace.re * Y.trace.re) ≤
      filteredFidelity c X Y P := by
    rw [harith]
    refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity (le_of_lt hc) hP,
      rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
    linarith [hfor_Γ Γ hΓ hfilt]
  linarith

/-- Item (vi) of `prop:filtered-fidelity-properties` (Joint continuity):
For fixed Gram filters `{P_i}` with `P_i ⊙ I = I`, the map
`(A, B, c) ↦ F_c(A, B | {P_i})` is jointly continuous on `Pos(ι) × Pos(ι) × (1, ∞)`. -/
theorem continuousOn_filteredFidelity {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    ContinuousOn (fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ =>
      filteredFidelity p.2 p.1.1 p.1.2 P)
      {p | p.1.1.PosSemidef ∧ p.1.2.PosSemidef ∧ 1 < p.2} := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let S : Set ((Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ) :=
    {p | p.1.1.PosSemidef ∧ p.1.2.PosSemidef ∧ 1 < p.2}
  intro ⟨⟨A, B⟩, c⟩ ⟨hA, hB, hc⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  have hc1 : 1 ≤ c := le_of_lt hc
  have hupper : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝[S] ((A, B), c),
      filteredFidelity p.2 p.1.1 p.1.2 P < filteredFidelity c A B P + δ := by
    have hlt_inf : filteredFidelity c A B P < filteredFidelity c A B P + δ / 2 := by linarith
    have hne : {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧ (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
        v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)}.Nonempty :=
      ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc1 hP, rfl⟩
    obtain ⟨_, ⟨Γ, hΓ, hfilt, rfl⟩, hΓ_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
    have hcont_ε : Continuous fun ε : ℝ =>
        Real.sqrt ((hsInnerRe Γ A + ε * A.trace.re) * hsInnerRe Γ⁻¹ B) := by fun_prop
    have h0_lt : Real.sqrt ((hsInnerRe Γ A + 0 * A.trace.re) * hsInnerRe Γ⁻¹ B) <
        filteredFidelity c A B P + δ / 2 := by simpa using hΓ_lt
    have hev_ε := (hcont_ε.tendsto 0).eventually (gt_mem_nhds h0_lt)
    rw [Metric.eventually_nhds_iff] at hev_ε
    obtain ⟨rε, hrε_pos, hrε⟩ := hev_ε
    let ε : ℝ := rε / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt : Real.sqrt ((hsInnerRe Γ A + ε * A.trace.re) * hsInnerRe Γ⁻¹ B) <
        filteredFidelity c A B P + δ / 2 :=
      hrε (by simp only [Real.dist_eq, sub_zero, abs_of_pos hε_pos, ε]; linarith)
    let Γε : Matrix ι ι ℂ := Γ + (ε : ℂ) • (1 : Matrix ι ι ℂ)
    have hΓε_pd : Γε.PosDef := hΓ.add (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨hε_pos, rfl⟩))
    have hΓε_inv_le : Γε⁻¹ ≤ Γ⁻¹ := by
      refine posDef_inv_anti hΓ hΓε_pd ?_
      rw [Matrix.le_iff]
      have hrew : Γε - Γ = (ε : ℂ) • (1 : Matrix ι ι ℂ) := by simp [Γε]
      rw [hrew]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (le_of_lt hε_pos))
    have hΓε_A : hsInnerRe Γε A = hsInnerRe Γ A + ε * A.trace.re := by
      dsimp only [Γε]
      rw [hsInnerRe_def, hsInner_add_left, hsInner_smul_left]
      simp [hsInnerRe_def, hsInner_def]
    have hΓε_lt : Real.sqrt (hsInnerRe Γε A * hsInnerRe Γε⁻¹ B) <
        filteredFidelity c A B P + δ / 2 := by
      have hB_le : hsInnerRe Γε⁻¹ B ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_mono_left hΓε_inv_le hB
      have hA_nn : 0 ≤ hsInnerRe Γε A := hsInnerRe_nonneg_of_posSemidef hΓε_pd.posSemidef hA
      have h1 : Real.sqrt (hsInnerRe Γε A * hsInnerRe Γε⁻¹ B) ≤
          Real.sqrt (hsInnerRe Γε A * hsInnerRe Γ⁻¹ B) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le hA_nn)
      exact (h1.trans_eq (by rw [hΓε_A])).trans_lt hε_lt
    have hΓε_le_op : Γε ≤ ((opNorm Γε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
      ((opNorm_le_iff_loewner hΓε_pd.isHermitian (opNorm_nonneg _)).mp le_rfl).2
    let M : ℝ := opNorm Γε + 1
    have hM_pos : 0 < M := by linarith [opNorm_nonneg Γε]
    let η : ℝ := (c - 1) * ε / M
    have hη_pos : 0 < η := div_pos (mul_pos (by linarith) hε_pos) hM_pos
    have hΓε_feas_near : ∀ c' : ℝ, c - η ≤ c' → ∀ i : κ, Γε ⊙ P i ≤ (c' : ℂ) • Γε := by
      intro c' hc' i
      have h1 : Γε ⊙ P i ≤ (c : ℂ) • Γε - (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [Matrix.le_iff]
        have hrew : ((c : ℂ) • Γε - (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - Γε ⊙ P i =
            (c : ℂ) • Γ - Γ ⊙ P i := by
          ext x y
          simp only [Γε, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.hadamard_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; simp only [↓reduceIte, mul_one, (hP i).2 x]; push_cast; ring
          · simp only [hxy, ↓reduceIte, mul_zero, add_zero, sub_zero]
        rw [hrew]; exact Matrix.le_iff.mp (hfilt i)
      have h2 : (c : ℂ) • Γε - (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ (c' : ℂ) • Γε := by
        rw [Matrix.le_iff]
        have hΓε_le_M : Γε ≤ (M : ℂ) • (1 : Matrix ι ι ℂ) := by
          refine hΓε_le_op.trans ?_; rw [Matrix.le_iff]
          have hrew : (M : ℂ) • (1 : Matrix ι ι ℂ) - ((opNorm Γε : ℝ) : ℂ) • 1 =
              (1 : Matrix ι ι ℂ) := by ext x y; simp [M]; ring
          rw [hrew]; exact Matrix.PosSemidef.one
        have hηΓ : (η : ℂ) • Γε ≤ (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          have hsc := (Matrix.le_iff.mp hΓε_le_M).smul (Complex.zero_le_real.mpr (le_of_lt hη_pos))
          rw [Matrix.le_iff]
          have hrew : (η : ℂ) • ((M : ℂ) • (1 : Matrix ι ι ℂ) - Γε) =
              (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • Γε := by
            rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
            rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)]
          rwa [hrew] at hsc
        have hdiff_c : (((c' - (c - η) : ℝ) : ℂ) • Γε).PosSemidef :=
          hΓε_pd.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
        have hsum := (Matrix.le_iff.mp hηΓ).add hdiff_c
        have hrew : ((((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (η : ℂ) • Γε) +
              (((c' - (c - η) : ℝ) : ℂ) • Γε) =
            (c' : ℂ) • Γε - ((c : ℂ) • Γε - (((c - 1) * ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
          ext x y; simp; ring
        rwa [hrew] at hsum
      exact h1.trans h2
    have hcont_AB : Continuous fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ =>
        Real.sqrt (hsInnerRe Γε p.1.1 * hsInnerRe Γε⁻¹ p.1.2) := by
      have h1 : Continuous fun M : Matrix ι ι ℂ => hsInnerRe Γε M := by
        simp only [hsInnerRe_def, hsInner_eq_sum]; fun_prop
      have h2 : Continuous fun M : Matrix ι ι ℂ => hsInnerRe Γε⁻¹ M := by
        simp only [hsInnerRe_def, hsInner_eq_sum]; fun_prop
      exact Real.continuous_sqrt.comp ((h1.comp (continuous_fst.comp continuous_fst)).mul
        (h2.comp (continuous_snd.comp continuous_fst)))
    have hev_obj : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝 ((A, B), c),
        Real.sqrt (hsInnerRe Γε p.1.1 * hsInnerRe Γε⁻¹ p.1.2) <
          filteredFidelity c A B P + δ :=
      (hcont_AB.tendsto ((A, B), c)).eventually (gt_mem_nhds (by linarith))
    have hev_c : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝 ((A, B), c), c - η ≤ p.2 :=
      (continuous_snd.tendsto ((A, B), c)).eventually (le_mem_nhds (by linarith : c - η < c))
    filter_upwards [nhdsWithin_le_nhds (hev_obj.and hev_c)] with p ⟨hobj, hc'⟩
    exact lt_of_le_of_lt (filteredFidelity_le_of_posDef hΓε_pd (hΓε_feas_near p.2 hc')) hobj
  have hlower : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝[S] ((A, B), c),
      filteredFidelity c A B P - δ < filteredFidelity p.2 p.1.1 p.1.2 P := by
    obtain ⟨_, _, C, X, hC_psd, hX_psd, hAC_eq, hFCB_eq⟩ := equiv_filtered_fidelity hc hA hB hP
    let Xsum : Matrix ι ι ℂ := ∑ i : κ, X i
    have hXsum_herm : Xsum.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hX_psd i).isHermitian.eq
    let Efun : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ → Matrix ι ι ℂ :=
      fun p => (p.1.1 - A) - ((p.2 - c : ℝ) : ℂ) • Xsum
    have hE_cont : Continuous Efun := by
      have h1 : Continuous fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ => p.1.1 - A :=
        (continuous_fst.comp continuous_fst).sub continuous_const
      have h2 : Continuous fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ =>
          ((p.2 - c : ℝ) : ℂ) • Xsum :=
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).smul continuous_const
      exact h1.sub h2
    have hE_zero : Efun ((A, B), c) = 0 := by simp [Efun]
    have hF_cont := (continuousOn_rootFidelity (C, B) ⟨hC_psd, hB⟩)
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hF_cont
    have hF_nhds := hF_cont (δ / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hF_nhds
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := hF_nhds
    have hball_p₁ : ∃ rF : ℝ, 0 < rF ∧
        ∀ Ep : Matrix ι ι ℂ, (∀ x y : ι, ‖Ep x y‖ < rF) → p₁ (C + Ep) := by
      have hcont_add : Continuous (fun Ep : Matrix ι ι ℂ => C + Ep) :=
        continuous_const.add continuous_id
      have h0 : ∀ᶠ Ep : Matrix ι ι ℂ in 𝓝 (0 : Matrix ι ι ℂ), p₁ (C + Ep) :=
        (hcont_add.tendsto (0 : Matrix ι ι ℂ)).eventually (by simpa using hp₁)
      change {Ep : ι → ι → ℂ | p₁ (C + Matrix.of Ep)} ∈ 𝓝 (0 : ι → ι → ℂ) at h0
      rw [nhds_pi, Filter.mem_pi] at h0
      obtain ⟨_, _, t, ht, hsub⟩ := h0
      have hrow : ∀ x : ι, ∃ r : ℝ, 0 < r ∧ ∀ v : ι → ℂ, (∀ y, ‖v y‖ < r) → v ∈ t x := by
        intro x
        have htx : t x ∈ 𝓝 (0 : ι → ℂ) := ht x
        rw [nhds_pi, Filter.mem_pi] at htx
        obtain ⟨_, _, s, hs, hsubx⟩ := htx
        have hcol : ∀ y : ι, ∃ ry : ℝ, 0 < ry ∧ ∀ z : ℂ, ‖z‖ < ry → z ∈ s y := fun y => by
          obtain ⟨ry, hry, hball⟩ := Metric.mem_nhds_iff.mp (hs y)
          exact ⟨ry, hry, fun z hz => hball (by simpa [Metric.mem_ball, dist_zero_right] using hz)⟩
        choose ry hry_pos hry using hcol
        by_cases hne : (Finset.univ : Finset ι).Nonempty
        · refine ⟨Finset.univ.inf' hne ry, (Finset.lt_inf'_iff hne).mpr (fun y _ => hry_pos y),
            fun v hv => hsubx fun y _ => hry y (v y)
              ((hv y).trans_le (Finset.inf'_le ry (Finset.mem_univ y)))⟩
        · exact ⟨1, zero_lt_one, fun v _ => hsubx fun y _ => (hne ⟨y, Finset.mem_univ y⟩).elim⟩
      choose rx hrx_pos hrx using hrow
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · refine ⟨Finset.univ.inf' hne rx, (Finset.lt_inf'_iff hne).mpr (fun x _ => hrx_pos x),
          fun Ep hEp => hsub fun x _ => hrx x (Ep x) fun y =>
            (hEp x y).trans_le (Finset.inf'_le rx (Finset.mem_univ x))⟩
      · exact ⟨1, zero_lt_one, fun Ep _ => hsub fun x _ => (hne ⟨x, Finset.mem_univ x⟩).elim⟩
    obtain ⟨rF, hrF_pos, hrF⟩ := hball_p₁
    have htrB : 0 ≤ B.trace.re := by
      have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hB
      simpa [hsInnerRe_def, hsInner_def] using this
    have htn_le_sum : ∀ M : Matrix ι ι ℂ, M.traceNorm ≤
        ((Fintype.card ι : ℝ) : ℝ) * ∑ x : ι, ∑ y : ι, ‖M x y‖ := by
      intro M
      obtain ⟨U, hU, htr, _⟩ := M.traceNorm_eq_max_re_trace
      rw [← htr]
      have hcs := norm_hsInner_le U M
      have hUU : hsInnerRe U U = (Fintype.card ι : ℝ) := by
        have hUu : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
        simp [hsInnerRe_def, hsInner_def, hUu, Matrix.trace_one]
      have hMM_eq : hsInnerRe M M = ∑ x : ι, ∑ y : ι, ‖M x y‖ ^ 2 := by
        rw [hsInnerRe_def, hsInner_eq_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hMM_le : hsInnerRe M M ≤ (∑ x : ι, ∑ y : ι, ‖M x y‖) ^ 2 := by
        rw [hMM_eq]
        have hsq_le : ∀ (s : Finset ι) (f : ι → ℝ),
            (∀ a ∈ s, 0 ≤ f a) → ∑ a ∈ s, f a ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
          intro s f hf
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self _ _)
            have hfs : 0 ≤ ∑ b ∈ s, f b :=
              Finset.sum_nonneg fun b hb => hf b (Finset.mem_cons_of_mem hb)
            have hih := ih fun b hb => hf b (Finset.mem_cons_of_mem hb)
            nlinarith
        calc ∑ x : ι, ∑ y : ι, ‖M x y‖ ^ 2
            ≤ ∑ x : ι, (∑ y : ι, ‖M x y‖) ^ 2 :=
              Finset.sum_le_sum fun x _ => hsq_le Finset.univ _ fun y _ => norm_nonneg _
          _ ≤ (∑ x : ι, ∑ y : ι, ‖M x y‖) ^ 2 :=
              hsq_le Finset.univ _ fun x _ => Finset.sum_nonneg fun y _ => norm_nonneg _
      have hsum_nn : 0 ≤ ∑ x : ι, ∑ y : ι, ‖M x y‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hsqrt_card : Real.sqrt (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have hn : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι :=
          Nat.le_mul_self (Fintype.card ι)
        have hcast : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := by
          exact_mod_cast hn
        nlinarith
      calc (Uᴴ * M).trace.re = hsInnerRe U M := rfl
        _ ≤ ‖hsInner U M‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (hsInnerRe U U) * Real.sqrt (hsInnerRe M M) := hcs
        _ = Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (hsInnerRe M M) := by rw [hUU]
        _ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt ((∑ x : ι, ∑ y : ι, ‖M x y‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMM_le) (Real.sqrt_nonneg _)
        _ = Real.sqrt (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖M x y‖ := by
            rw [Real.sqrt_sq hsum_nn]
        _ ≤ (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖M x y‖ :=
            mul_le_mul_of_nonneg_right hsqrt_card hsum_nn
    have hpsd_entry_le_tr : ∀ P : Matrix ι ι ℂ, P.PosSemidef → ∀ x y : ι,
        ‖P x y‖ ≤ P.trace.re := by
      intro Q hQ x y
      have hdiag_nn : ∀ z : ι, 0 ≤ (Q z z).re ∧ (Q z z).im = 0 := fun z => by
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (Pi.single z 1)
        have heq : star (Pi.single z (1 : ℂ)) ⬝ᵥ (Q *ᵥ Pi.single z 1) = Q z z := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [heq] at hq
        exact ⟨(Complex.nonneg_iff.mp hq).1, (Complex.nonneg_iff.mp hq).2.symm⟩
      let SQ := CFC.sqrt Q
      have hSQ_herm : SQ.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
      have hSQ_sq : SQ * SQ = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
      have hQxy : Q x y = ∑ k : ι, star (SQ k x) * SQ k y := by
        rw [← hSQ_sq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 := congr_fun (congr_fun hSQ_herm.eq x) k
        simp only [Matrix.conjTranspose_apply] at h1
        rw [h1]
      have hrow_sq : ∀ z : ι, ∑ k : ι, ‖SQ k z‖ ^ 2 = (Q z z).re := fun z => by
        have h1 : Q z z = ∑ k : ι, star (SQ k z) * SQ k z := by
          rw [← hSQ_sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h := congr_fun (congr_fun hSQ_herm.eq z) k
          simp only [Matrix.conjTranspose_apply] at h
          rw [h]
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hcs : ‖Q x y‖ ≤ Real.sqrt (Q x x).re * Real.sqrt (Q y y).re := by
        rw [hQxy]
        calc ‖∑ k : ι, star (SQ k x) * SQ k y‖
            ≤ ∑ k : ι, ‖SQ k x‖ * ‖SQ k y‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [norm_mul, norm_star]
          _ ≤ Real.sqrt (∑ k : ι, ‖SQ k x‖ ^ 2) * Real.sqrt (∑ k : ι, ‖SQ k y‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _ = Real.sqrt (Q x x).re * Real.sqrt (Q y y).re := by rw [hrow_sq x, hrow_sq y]
      have hdiag_le_tr : ∀ z : ι, (Q z z).re ≤ Q.trace.re := fun z => by
        rw [Matrix.trace, Complex.re_sum]
        exact Finset.single_le_sum (fun w _ => (hdiag_nn w).1) (Finset.mem_univ z)
      calc ‖Q x y‖ ≤ Real.sqrt (Q x x).re * Real.sqrt (Q y y).re := hcs
        _ ≤ Real.sqrt Q.trace.re * Real.sqrt Q.trace.re :=
            mul_le_mul (Real.sqrt_le_sqrt (hdiag_le_tr x)) (Real.sqrt_le_sqrt (hdiag_le_tr y))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Q.trace.re := Real.mul_self_sqrt ((hdiag_nn x).1.trans (hdiag_le_tr x))
    let ε_E : ℝ := min rF ((δ / 2) ^ 2 / (B.trace.re + 1))
    have hεE_pos : 0 < ε_E := lt_min hrF_pos (div_pos (by positivity) (by linarith))
    have hsumE_cont : Continuous fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ =>
        (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖Efun p x y‖ := by fun_prop
    have hev_E : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝 ((A, B), c),
        (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖Efun p x y‖ < ε_E := by
      have h0 : (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖Efun ((A, B), c) x y‖ < ε_E := by
        simpa [hE_zero] using hεE_pos
      exact (hsumE_cont.tendsto ((A, B), c)).eventually (gt_mem_nhds h0)
    have hev_B : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝 ((A, B), c), p₂ p.1.2 :=
      ((continuous_snd.comp continuous_fst).tendsto ((A, B), c)).eventually hp₂
    have htrB_cont : Continuous fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ => p.1.2.trace.re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]; fun_prop
    have hev_trB : ∀ᶠ p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ in 𝓝 ((A, B), c),
        p.1.2.trace.re < B.trace.re + 1 :=
      (htrB_cont.tendsto ((A, B), c)).eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hev_E.and (hev_B.and hev_trB))] with
      ⟨⟨A', B'⟩, c'⟩ ⟨hA', hB', hc'⟩ ⟨hE_small, hB_p2, htrB'⟩
    have hE_herm : (Efun ((A', B'), c')).IsHermitian := by
      have h1 : (A' - A).IsHermitian := hA'.isHermitian.sub hA.isHermitian
      have h2 : (((c' - c : ℝ) : ℂ) • Xsum).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hXsum_herm.eq]
      exact h1.sub h2
    obtain ⟨Ep, Em, hEp_psd, hEm_psd, hE_sub, hE_tr⟩ := exists_jordan_decomposition hE_herm
    have hEp_tr_nn : 0 ≤ Ep.trace.re := by
      simpa [hsInnerRe_def,
        hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hEp_psd
    have hEm_tr_nn : 0 ≤ Em.trace.re := by
      simpa [hsInnerRe_def,
        hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hEm_psd
    have htn_lt : (Efun ((A', B'), c')).traceNorm < ε_E := lt_of_le_of_lt (htn_le_sum _) hE_small
    have hEpEm : Ep.trace.re + Em.trace.re = (Efun ((A', B'), c')).traceNorm := by
      simpa [Matrix.trace_add, Complex.add_re] using hE_tr
    have hEp_tr_lt : Ep.trace.re < ε_E := by linarith
    have hEm_tr_lt : Em.trace.re < ε_E := by linarith
    let C_pos : Matrix ι ι ℂ := C + Ep
    have hCpos_psd : C_pos.PosSemidef := hC_psd.add hEp_psd
    have hdual_eq : (A' + Em) - C_pos =
        ∑ i : κ, X i ⊙ ((c' : ℂ) • allOnes ι - matConj (P i)) := by
      have hdiff_sum : (∑ i : κ, X i ⊙ ((c' : ℂ) • allOnes ι - matConj (P i))) -
            (∑ i : κ, X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))) =
          ((c' - c : ℝ) : ℂ) • Xsum := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext x y
        simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.smul_apply, allOnes_apply,
          smul_eq_mul, mul_one]; push_cast; ring
      have hC' : (A' + Em) - C_pos = (A - C) + ((c' - c : ℝ) : ℂ) • Xsum := by
        ext x y
        have hxy := congr_fun (congr_fun hE_sub x) y
        simp only [Efun, C_pos, Matrix.add_apply, Matrix.sub_apply] at hxy ⊢
        linear_combination hxy
      rw [hC', hAC_eq, ← hdiff_sum]; abel
    have hF_le : rootFidelity C_pos B' ≤
        filteredFidelity c' A' B' P + Real.sqrt (Em.trace.re * B'.trace.re) :=
      (filteredFidelity_dual_le (le_of_lt hc') hCpos_psd hB' hP hX_psd hdual_eq).trans
        (filteredFidelity_add_le hc' hA' hB' hEm_psd hP)
    have hCpos_p1 : p₁ C_pos := hrF Ep fun x y =>
      lt_of_le_of_lt (hpsd_entry_le_tr Ep hEp_psd x y) (lt_of_lt_of_le hEp_tr_lt (min_le_left _ _))
    have hF_close := hp₁₂ hCpos_p1 hB_p2 ⟨hCpos_psd, hB'⟩
    rw [Real.dist_eq, hFCB_eq] at hF_close
    have hF_gt : filteredFidelity c A B P - δ / 2 < rootFidelity C_pos B' := by
      linarith [(abs_lt.mp hF_close).1]
    have hsqrt_lt : Real.sqrt (Em.trace.re * B'.trace.re) < δ / 2 := by
      have htrB'_nn : 0 ≤ B'.trace.re := by
        simpa [hsInnerRe_def,
          hsInner_def] using hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hB'
      have hprod_lt : Em.trace.re * B'.trace.re < (δ / 2) ^ 2 := by
        have hEm_bound : Em.trace.re < (δ / 2) ^ 2 / (B.trace.re + 1) :=
          lt_of_lt_of_le hEm_tr_lt (min_le_right _ _)
        calc Em.trace.re * B'.trace.re
            ≤ Em.trace.re * (B.trace.re + 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt htrB') hEm_tr_nn
          _ < ((δ / 2) ^ 2 / (B.trace.re + 1)) * (B.trace.re + 1) :=
              mul_lt_mul_of_pos_right hEm_bound (by linarith)
          _ = (δ / 2) ^ 2 := div_mul_cancel₀ _ (by linarith)
      calc Real.sqrt (Em.trace.re * B'.trace.re)
          < Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_lt_sqrt (mul_nonneg hEm_tr_nn htrB'_nn) hprod_lt
        _ = δ / 2 := Real.sqrt_sq (by linarith)
    linarith
  filter_upwards [hupper, hlower] with p hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end JointContinuity
end
end Papers.arxiv_2610_06835
