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
# Section 8.1 & Appendix C.3: Sign-Filter Symmetry and Vanishing

Formalizes items (xi) and (xii) of Proposition 8.3 (`prop:filtered-fidelity-properties`)
for sign filters `S_i(x, y) = (-1)^{x_i ⊕ y_i}`:
- `signFilterMat`, `signDiagMat`, `signFilterMat_isGramMatrix`
- (xi) Symmetry: `filteredFidelity_signFilter_symm`
- (xii) Vanishing: `filteredFidelity_signFilter_eq_zero_iff`
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

public section

section SignFilters

/-- Sign filter matrix `S_i(x, y) = (-1)^{x_i ⊕ y_i}` (`1` if `inp x i = inp y i`, `-1` else). -/
@[expose] def signFilterMat {Dom ι : Type*} (inp : Dom → ι → Bool) (i : ι) :
    Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if inp x i = inp y i then 1 else -1

lemma signFilterMat_apply {Dom ι : Type*} (inp : Dom → ι → Bool) (i : ι) (x y : Dom) :
    signFilterMat inp i x y = if inp x i = inp y i then 1 else -1 := rfl

/-- Diagonal sign matrix `D_i = diag((-1)^{x_i})`. -/
@[expose] def signDiagMat {Dom ι : Type*} [DecidableEq Dom] (inp : Dom → ι → Bool) (i : ι) :
    Matrix Dom Dom ℂ :=
  Matrix.diagonal fun x => if inp x i then -1 else 1

lemma signDiagMat_mul_self {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (i : ι) :
    signDiagMat inp i * signDiagMat inp i = 1 := by
  ext x y
  simp only [signDiagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; cases inp x i <;> simp
  · simp [hxy]

lemma signDiagMat_conjTranspose {Dom ι : Type*} [DecidableEq Dom]
    (inp : Dom → ι → Bool) (i : ι) :
    (signDiagMat inp i)ᴴ = signDiagMat inp i := by
  ext x y
  simp only [Matrix.conjTranspose_apply, signDiagMat, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; cases inp x i <;> simp
  · simp [hxy, Ne.symm hxy]

lemma hadamard_signFilterMat_eq_conj {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (i : ι) (M : Matrix Dom Dom ℂ) :
    M ⊙ signFilterMat inp i = signDiagMat inp i * M * signDiagMat inp i := by
  ext x y
  simp only [Matrix.hadamard_apply, signFilterMat, Matrix.of_apply, signDiagMat,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases inp x i <;> cases inp y i <;> simp

lemma signFilterMat_eq_allOnes_sub {Dom ι : Type*} (inp : Dom → ι → Bool) (i : ι) :
    signFilterMat inp i = allOnes Dom - (2 : ℂ) • disagreeMat inp i := by
  ext x y
  simp only [signFilterMat, disagreeMat_apply, allOnes_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : inp x i = inp y i
  · simp [h]
  · simp [h]; norm_num

lemma signFilterMat_isGramMatrix {Dom ι : Type*} [Finite Dom]
    (inp : Dom → ι → Bool) (i : ι) :
    IsGramMatrix (signFilterMat inp i) := by
  classical
  let _ := Fintype.ofFinite Dom
  refine ⟨?_, fun x => by simp [signFilterMat]⟩
  let u : Dom → ℂ := fun x => if inp x i then -1 else 1
  have hEq : signFilterMat inp i = Matrix.vecMulVec u (star u) := by
    ext x y
    simp only [signFilterMat, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, u]
    cases inp x i <;> cases inp y i <;> simp
  rw [hEq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext x y; simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, u]; cases inp x i <;> cases inp y i <;> simp, fun v => ?_⟩
  let s : ℂ := ∑ y : Dom, star (u y) * v y
  have hcalc : star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = star s * s := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, s, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hcalc]
  exact star_mul_self_nonneg_complex s

lemma signFilterMat_matConj {Dom ι : Type*} (inp : Dom → ι → Bool) (i : ι) :
    matConj (signFilterMat inp i) = signFilterMat inp i := by
  ext x y; simp only [matConj_apply, signFilterMat, Matrix.of_apply]
  by_cases h : inp x i = inp y i <;> simp [h]

/-- Item (xi) of `prop:filtered-fidelity-properties` (Symmetry for sign filters):
`F_c(A, B | {S_i}) = F_c(B, A | {S_i})`. -/
theorem filteredFidelity_signFilter_symm {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    {c : ℝ} (hc : 1 ≤ c) (inp : Dom → ι → Bool) (A B : Matrix Dom Dom ℂ) :
    filteredFidelity c A B (signFilterMat inp) = filteredFidelity c B A (signFilterMat inp) := by
  have hinv_feas : ∀ Γ : Matrix Dom Dom ℂ, Γ.PosDef →
      (∀ i : ι, Γ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ) →
      ∀ i : ι, Γ⁻¹ ⊙ signFilterMat inp i ≤ (c : ℂ) • Γ⁻¹ := by
    intro Γ hΓ hfilt i
    let D := signDiagMat inp i
    have hDD : D * D = 1 := signDiagMat_mul_self inp i
    have hDh : Dᴴ = D := signDiagMat_conjTranspose inp i
    have hD_unit : IsUnit D := ⟨⟨D, D, hDD, hDD⟩, rfl⟩
    have hΓ_unit : IsUnit Γ.det :=
      (Matrix.isUnit_iff_isUnit_det Γ).mp (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)
    have hDΓD_pd : (D * Γ * D).PosDef := by
      have hpsd : (D * Γ * D).PosSemidef := by
        have h := hΓ.posSemidef.conjTranspose_mul_mul_same D
        rwa [hDh] at h
      exact hpsd.posDef_iff_isUnit.mpr ((hD_unit.mul (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)).mul
        hD_unit)
    have hDΓD_inv : (D * Γ * D)⁻¹ = D * Γ⁻¹ * D := by
      have hmul : (D * Γ * D) * (D * Γ⁻¹ * D) = 1 := by
        calc (D * Γ * D) * (D * Γ⁻¹ * D)
            = D * Γ * (D * D) * Γ⁻¹ * D := by simp only [Matrix.mul_assoc]
          _ = D * (Γ * Γ⁻¹) * D := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv Γ hΓ_unit, Matrix.mul_one, hDD]
      exact Matrix.inv_eq_right_inv hmul
    -- Invert D Γ D ⪯ c Γ via posDef_inv_anti to get c⁻¹ Γ⁻¹ ⪯ D Γ⁻¹ D, then conjugate by D
    have hle1 : D * Γ * D ≤ (c : ℂ) • Γ := by
      rw [← hadamard_signFilterMat_eq_conj]; exact hfilt i
    have hc_pos : (0 : ℝ) < c := by linarith
    have hcΓ_pd : ((c : ℂ) • Γ).PosDef := hΓ.smul (Complex.lt_def.mpr ⟨hc_pos, rfl⟩)
    have hinv1 := posDef_inv_anti hDΓD_pd hcΓ_pd hle1
    have hcΓ_inv : ((c : ℂ) • Γ)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • Γ⁻¹ := by
      have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
      have hmul : ((c : ℂ) • Γ) * (((c⁻¹ : ℝ) : ℂ) • Γ⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv Γ hΓ_unit]
        simp [hne]
      exact Matrix.inv_eq_right_inv hmul
    rw [hDΓD_inv, hcΓ_inv] at hinv1
    rw [hadamard_signFilterMat_eq_conj, Matrix.le_iff]
    have hconj_psd : (Dᴴ * (D * Γ⁻¹ * D - ((c⁻¹ : ℝ) : ℂ) • Γ⁻¹) * D).PosSemidef :=
      (Matrix.le_iff.mp hinv1).conjTranspose_mul_mul_same D
    have hscaled := hconj_psd.smul (Complex.zero_le_real.mpr (le_of_lt hc_pos))
    have hrew : (c : ℂ) • (Dᴴ * (D * Γ⁻¹ * D - ((c⁻¹ : ℝ) : ℂ) • Γ⁻¹) * D) =
        (c : ℂ) • Γ⁻¹ - D * Γ⁻¹ * D := by
      rw [hDh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      have h1 : D * (D * Γ⁻¹ * D) * D = Γ⁻¹ := by
        calc D * (D * Γ⁻¹ * D) * D
            = (D * D) * Γ⁻¹ * (D * D) := by simp only [Matrix.mul_assoc]
          _ = Γ⁻¹ := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
      have h2 : (c : ℂ) • (((c⁻¹ : ℝ) : ℂ) • (D * Γ⁻¹ * D)) = D * Γ⁻¹ * D := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc_pos),
          Complex.ofReal_one, one_smul]
      rw [h1, h2]
    rwa [hrew] at hscaled
  have hle : ∀ X Y : Matrix Dom Dom ℂ,
      filteredFidelity c X Y (signFilterMat inp) ≤ filteredFidelity c Y X (signFilterMat inp) := by
    intro X Y
    refine le_csInf ⟨_, 1, Matrix.PosDef.one,
      one_feasible_filteredFidelity hc (signFilterMat_isGramMatrix inp), rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
    have hΓinv_inv : (Γ⁻¹)⁻¹ = Γ := by
      have hΓ_unit : IsUnit Γ.det :=
        (Matrix.isUnit_iff_isUnit_det Γ).mp (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)
      exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Γ hΓ_unit)
    have h1 := filteredFidelity_le_of_posDef (A := X) (B := Y) (posDef_inv hΓ)
      (hinv_feas Γ hΓ hfilt)
    simpa [hΓinv_inv, mul_comm] using h1
  exact le_antisymm (hle A B) (hle B A)

/-- Helper: `√(⟨C, B⟩) ≤ F(C, B)` for all PSD `C, B` (via `(Tr M)² ≥ Tr(M²)` for `M ⪰ 0`). -/
lemma sqrt_hsInnerRe_le_rootFidelity {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    {C B : Matrix Dom Dom ℂ} (hC : C.PosSemidef) (hB : B.PosSemidef) :
    Real.sqrt (hsInnerRe C B) ≤ rootFidelity C B := by
  let SC := CFC.sqrt C
  have hSC_psd : SC.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hSC_sq : SC * SC = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  let K : Matrix Dom Dom ℂ := SC * B * SC
  have hK_psd : K.PosSemidef := by
    have : K = SCᴴ * B * SC := by rw [hSC_psd.isHermitian.eq]
    rw [this]; exact hB.conjTranspose_mul_mul_same SC
  let M := CFC.sqrt K
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hM_sq : M * M = K := CFC.sqrt_mul_sqrt_self K hK_psd.nonneg
  have hF_eq : rootFidelity C B = M.trace.re := by
    let SB := CFC.sqrt B
    have hSB_psd : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    have hSB_sq : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    have hK_eq : ((SC * SB)ᴴ)ᴴ * (SC * SB)ᴴ = K := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hSC_psd.isHermitian.eq,
        hSB_psd.isHermitian.eq]
      calc SC * SB * (SB * SC) = SC * (SB * SB) * SC := by simp only [Matrix.mul_assoc]
        _ = K := by rw [hSB_sq]
    rw [rootFidelity, ← traceNorm_conjTranspose]
    change (CFC.sqrt (((SC * SB)ᴴ)ᴴ * (SC * SB)ᴴ)).trace.re = M.trace.re
    rw [hK_eq]
  have htr_sq : (M * M).trace.re = hsInnerRe C B := by
    rw [hM_sq]
    change (SC * B * SC).trace.re = (Cᴴ * B).trace.re
    rw [Matrix.trace_mul_cycle, hSC_sq, hC.isHermitian.eq]
  have hM_tr : M.trace.re = ∑ i : Dom, hM_psd.isHermitian.eigenvalues i := by
    have h1 := hM_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]
    simp
  have hM2_tr : (M * M).trace.re = ∑ i : Dom, (hM_psd.isHermitian.eigenvalues i) ^ 2 := by
    let U := (star hM_psd.isHermitian.eigenvectorUnitary : Matrix Dom Dom ℂ)
    have hU : U ∈ unitaryGroup Dom ℂ := (star hM_psd.isHermitian.eigenvectorUnitary).2
    have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    have hD : U * M * Uᴴ = Matrix.diagonal (fun i => (hM_psd.isHermitian.eigenvalues i : ℂ)) :=
      hM_psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have htr : (M * M).trace =
        (Matrix.diagonal (fun i => ((hM_psd.isHermitian.eigenvalues i) ^ 2 : ℂ))).trace := by
      have h1 : (M * M).trace = (U * (M * M) * Uᴴ).trace := by
        rw [Matrix.trace_mul_cycle, hUinv, Matrix.one_mul]
      have h2 : U * (M * M) * Uᴴ = (U * M * Uᴴ) * (U * M * Uᴴ) := by
        calc U * (M * M) * Uᴴ = U * M * (Uᴴ * U) * M * Uᴴ := by
              rw [hUinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * M * Uᴴ) * (U * M * Uᴴ) := by simp only [Matrix.mul_assoc]
      rw [h1, h2, hD, Matrix.diagonal_mul_diagonal]
      congr 1; ext x y; by_cases hxy : x = y <;> simp [hxy, sq]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  have hsq_le : hsInnerRe C B ≤ (rootFidelity C B) ^ 2 := by
    rw [hF_eq, ← htr_sq, hM_tr, hM2_tr]
    have hnn : ∀ i : Dom, 0 ≤ hM_psd.isHermitian.eigenvalues i := fun i =>
      hM_psd.eigenvalues_nonneg i
    have hsum_sq : ∑ i : Dom, (hM_psd.isHermitian.eigenvalues i) ^ 2 ≤
        (∑ i : Dom, hM_psd.isHermitian.eigenvalues i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)) (hnn i)
    exact hsum_sq
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (rootFidelity_nonneg C B)).mp
    (by rw [Real.sq_sqrt (hsInnerRe_nonneg_of_posSemidef hC hB)]; exact hsq_le)

/-- Item (xii) of `prop:filtered-fidelity-properties` (Vanishing characterization for sign filters):
For injective `inp : Dom → ι → Bool`, `c > 1`, and `A, B ⪰ 0`,
`F_c(A, B | {S_i}) = 0 ↔ A ⊙ B = 0`. -/
theorem filteredFidelity_signFilter_eq_zero_iff {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    [Finite ι] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {c : ℝ} (hc : 1 < c) {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    filteredFidelity c A B (signFilterMat inp) = 0 ↔ A ⊙ B = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hc1 : 1 ≤ c := le_of_lt hc
  have hdiag_nn : ∀ (M : Matrix Dom Dom ℂ), M.PosSemidef →
    ∀ x : Dom, 0 ≤ (M x x).re ∧ (M x x).im = 0 := by
    intro M hM x
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single x 1)
    have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single x 1) = M x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq] at hq
    exact ⟨(Complex.nonneg_iff.mp hq).1, (Complex.nonneg_iff.mp hq).2.symm⟩
  have hpsd_diag_zero : ∀ (M : Matrix Dom Dom ℂ), M.PosSemidef →
      ∀ x y : Dom, M x x = 0 → M x y = 0 := by
    intro M hM x y hxx
    by_contra hxy
    let t : ℝ := ((M y y).re + 1) / (2 * ‖M x y‖ ^ 2)
    let w : Dom → ℂ := ((((t : ℂ) * M x y)) • Pi.single x 1) + (-Pi.single y 1)
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w
    have hq_re : 0 ≤ (star w ⬝ᵥ (M *ᵥ w)).re := (Complex.nonneg_iff.mp hq).1
    have hMyx : M y x = star (M x y) := by
      have := congr_fun (congr_fun hM.isHermitian.eq y) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hexp : star w ⬝ᵥ (M *ᵥ w) =
        -((2 * t * ‖M x y‖ ^ 2 : ℝ) : ℂ) + M y y := by
      have hMw : ∀ z, (M *ᵥ w) z = ((t : ℂ) * M x y) * M z x - M z y := fun z => by
        simp only [Matrix.mulVec, dotProduct, w, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
          Pi.single_apply, smul_eq_mul, mul_add, mul_neg, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        have h1 : ∑ a : Dom, M z a * ((t : ℂ) * M x y * if a = x then 1 else 0) =
            ((t : ℂ) * M x y) * M z x := by
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro a _ hax; simp [hax]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ a : Dom, M z a * (if a = y then (1 : ℂ) else 0) = M z y := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro a _ hay; simp [hay]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]; ring
      have hdot : star w ⬝ᵥ (M *ᵥ w) =
          star ((t : ℂ) * M x y) * (M *ᵥ w) x - (M *ᵥ w) y := by
        have hsplit : star w ⬝ᵥ (M *ᵥ w) =
            (∑ z : Dom, star (((t : ℂ) * M x y) * ((Pi.single x (1 : ℂ) : Dom → ℂ) z)) *
              (M *ᵥ w) z) -
            (∑ z : Dom, star ((Pi.single y (1 : ℂ) : Dom → ℂ) z) * (M *ᵥ w) z) := by
          simp only [dotProduct, Pi.star_apply, w, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
            smul_eq_mul, star_add, star_neg, add_mul, neg_mul, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [hsplit]
        have h1 : ∑ z : Dom,
              star (((t : ℂ) * M x y) * (Pi.single x (1 : ℂ) : Dom → ℂ) z) * (M *ᵥ w) z =
            star ((t : ℂ) * M x y) * (M *ᵥ w) x := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ z : Dom, star ((Pi.single y (1 : ℂ) : Dom → ℂ) z) * (M *ᵥ w) z =
            (M *ᵥ w) y := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hzy; simp [Pi.single_eq_of_ne hzy]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]
      rw [hdot, hMw x, hMw y, hxx, hMyx, mul_zero, zero_sub]
      have hst : star (M x y) * M x y = ((‖M x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hst2 : M x y * star (M x y) = ((‖M x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, hst]
      have htstar : star (t : ℂ) = (t : ℂ) := by simp
      simp only [star_mul', htstar]
      calc (t : ℂ) * star (M x y) * -M x y - ((t : ℂ) * M x y * star (M x y) - M y y)
          = -((t : ℂ) * (star (M x y) * M x y) + (t : ℂ) * (M x y * star (M x y))) + M y y := by
            ring
        _ = -((2 * t * ‖M x y‖ ^ 2 : ℝ) : ℂ) + M y y := by
            rw [hst, hst2]; push_cast; ring
    rw [hexp, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hq_re
    have hnorm_pos : 0 < ‖M x y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
    have hcancel : 2 * t * ‖M x y‖ ^ 2 = (M y y).re + 1 := by
      dsimp only [t]; have hne' : ‖M x y‖ ^ 2 ≠ 0 := ne_of_gt hnorm_pos; field_simp
    linarith
  constructor
  · -- Forward: F_c = 0 → A ⊙ B = 0 (contrapositive via iterative diagonalization)
    intro hF0
    by_contra hAB_ne
    have hex_xy : ∃ x y : Dom, A x y * B x y ≠ 0 := by
      by_contra hall; push Not at hall
      apply hAB_ne; ext x y; exact hall x y
    obtain ⟨x₀, y₀, hxy₀⟩ := hex_xy
    have hAxx_ne : A x₀ x₀ ≠ 0 := fun h0 => hxy₀ (by rw [hpsd_diag_zero A hA x₀ y₀ h0, zero_mul])
    have hBxx_ne : B x₀ x₀ ≠ 0 := fun h0 => hxy₀ (by rw [hpsd_diag_zero B hB x₀ y₀ h0, mul_zero])
    have hAxx_pos : 0 < (A x₀ x₀).re := by
      have ⟨hnn, him⟩ := hdiag_nn A hA x₀
      refine lt_of_le_of_ne hnn fun h0 => hAxx_ne (Complex.ext h0.symm him)
    have hBxx_pos : 0 < (B x₀ x₀).re := by
      have ⟨hnn, him⟩ := hdiag_nn B hB x₀
      refine lt_of_le_of_ne hnn fun h0 => hBxx_ne (Complex.ext h0.symm him)
    let e := Fintype.equivFin ι
    let m := Fintype.card ι
    let step : ℕ → Matrix Dom Dom ℂ := Nat.rec A fun k M =>
      if hk : k < m then
        (((1 / (c + 1) : ℝ) : ℂ)) • (M ⊙ (allOnes Dom + signFilterMat inp (e.symm ⟨k, hk⟩)))
      else M
    have hstep_psd : ∀ k : ℕ, (step k).PosSemidef := by
      intro k
      induction k with
      | zero => exact hA
      | succ k ih =>
        dsimp only [step]
        by_cases hk : k < m
        · simp only [hk, ↓reduceDIte]
          have hJS_psd : (allOnes Dom + signFilterMat inp (e.symm ⟨k, hk⟩)).PosSemidef :=
            allOnes_posSemidef.add (signFilterMat_isGramMatrix inp _).1
          exact (ih.hadamard hJS_psd).smul (Complex.zero_le_real.mpr (by positivity))
        · simp only [hk, ↓reduceDIte]; exact ih
    have hstep_diff : ∀ k : ℕ, (hk : k < m) →
        step k - step (k + 1) =
          ((((1 / (c + 1) : ℝ) : ℂ)) • step k) ⊙
            ((c : ℂ) • allOnes Dom - matConj (signFilterMat inp (e.symm ⟨k, hk⟩))) := by
      intro k hk
      dsimp only [step]
      simp only [hk, ↓reduceDIte, signFilterMat_matConj]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply,
        allOnes_apply, smul_eq_mul, mul_one]
      have hc1_ne : ((c + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast; field_simp; ring
    have hstep_entry : ∀ k : ℕ, k ≤ m → ∀ x y : Dom,
        step k x y =
          if ∀ r : Fin m, r.1 < k → inp x (e.symm r) = inp y (e.symm r) then
            (((2 / (c + 1) : ℝ) ^ k : ℝ) : ℂ) * A x y
          else 0 := by
      intro k hk
      induction k with
      | zero =>
        intro x y; simp [step]
      | succ k ih =>
        have hkm : k < m := Nat.lt_of_succ_le hk
        intro x y
        have hprev := ih (Nat.le_of_lt hkm) x y
        change (if h : k < m then
            (((1 / (c + 1) : ℝ) : ℂ)) • (step k ⊙ (allOnes Dom + signFilterMat inp (e.symm ⟨k, h⟩)))
          else step k) x y = _
        simp only [hkm, ↓reduceDIte, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply,
          allOnes_apply, signFilterMat, Matrix.of_apply, smul_eq_mul, hprev]
        by_cases hall : ∀ r : Fin m, r.1 < k + 1 → inp x (e.symm r) = inp y (e.symm r)
        · have hall_k : ∀ r : Fin m, r.1 < k → inp x (e.symm r) = inp y (e.symm r) :=
            fun r hr => hall r (Nat.lt_succ_of_lt hr)
          have hk_eq : inp x (e.symm ⟨k, hkm⟩) = inp y (e.symm ⟨k, hkm⟩) :=
            hall ⟨k, hkm⟩ (Nat.lt_succ_self k)
          simp only [hk_eq, ↓reduceIte]
          split_ifs
          push_cast; rw [pow_succ]; ring
        · simp only [hall, ↓reduceIte]
          by_cases hall_k : ∀ r : Fin m, r.1 < k → inp x (e.symm r) = inp y (e.symm r)
          · have hk_ne : inp x (e.symm ⟨k, hkm⟩) ≠ inp y (e.symm ⟨k, hkm⟩) := by
              intro heq; apply hall; intro r hr
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
              · exact hall_k r hlt
              · exact heq
            simp [hk_ne]
          · simp [hall_k]
    have hCm_eq : step m = (((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) • (A ⊙ (1 : Matrix Dom Dom ℂ)) := by
      ext x y
      rw [hstep_entry m le_rfl x y]
      simp only [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnot : ¬ ∀ r : Fin m, r.1 < m → inp x (e.symm r) = inp y (e.symm r) := by
          intro hall; apply hxy; apply hinj; funext i
          have h := hall (e i) (e i).2
          simpa using h
        simp only [hnot, hxy, ↓reduceIte, mul_zero]
    let X : ι → Matrix Dom Dom ℂ := fun i => (((1 / (c + 1) : ℝ) : ℂ)) • step (e i).1
    have hX_psd : ∀ i : ι, (X i).PosSemidef := fun i =>
      (hstep_psd (e i).1).smul (Complex.zero_le_real.mpr (by positivity))
    have htelescope : A - step m =
        ∑ i : ι, X i ⊙ ((c : ℂ) • allOnes Dom - matConj (signFilterMat inp i)) := by
      have hsum_fin : A - step m = ∑ k : Fin m, (step k.1 - step (k.1 + 1)) := by
        have hgen : ∀ n : ℕ, A - step n = ∑ k ∈ Finset.range n, (step k - step (k + 1)) := by
          intro n; induction n with
          | zero => simp [step]
          | succ n ihn =>
            rw [Finset.sum_range_succ, ← ihn]; abel
        rw [hgen m, Fin.sum_univ_eq_sum_range (fun k => step k - step (k + 1)) m]
      rw [hsum_fin, ← e.sum_comp (fun k : Fin m => step k.1 - step (k.1 + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hstep_diff (e i).1 (e i).2]
      simp [X]
    have hpos_in : 0 < hsInnerRe (step m) B := by
      rw [hCm_eq]
      have hsc : hsInnerRe ((((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) • (A ⊙ (1 : Matrix Dom Dom ℂ))) B =
          (2 / (c + 1) : ℝ) ^ m * ∑ x : Dom, (A x x).re * (B x x).re := by
        have h1 : hsInner ((((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) • (A ⊙ (1 : Matrix Dom Dom ℂ))) B =
            (((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) * ∑ x : Dom, star (A x x) * B x x := by
          rw [hsInner_smul_left, hsInner_eq_sum]
          have hst : star (((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) =
              (((2 / (c + 1) : ℝ) ^ m : ℝ) : ℂ) := by simp
          rw [hst]; congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [Matrix.hadamard_apply]
          · intro y _ hyx; simp [Matrix.hadamard_apply, Ne.symm hyx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsInnerRe_def, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        have hA_im := (hdiag_nn A hA x).2
        have hB_im := (hdiag_nn B hB x).2
        simp [Complex.mul_re, hA_im, hB_im]
      rw [hsc]
      have hterm_pos : 0 < (A x₀ x₀).re * (B x₀ x₀).re := mul_pos hAxx_pos hBxx_pos
      have hsum_pos : 0 < ∑ x : Dom, (A x x).re * (B x x).re :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (fun x _ => mul_nonneg (hdiag_nn A hA x).1 (hdiag_nn B hB x).1)
            (Finset.mem_univ x₀))
      exact mul_pos (by positivity) hsum_pos
    have hF_pos : 0 < filteredFidelity c A B (signFilterMat inp) := by
      calc (0 : ℝ) < Real.sqrt (hsInnerRe (step m) B) := Real.sqrt_pos.mpr hpos_in
        _ ≤ rootFidelity (step m) B := sqrt_hsInnerRe_le_rootFidelity (hstep_psd m) hB
        _ ≤ filteredFidelity c A B (signFilterMat inp) :=
            filteredFidelity_dual_le hc1 (hstep_psd m) hB (signFilterMat_isGramMatrix inp)
              hX_psd htelescope
    linarith
  · -- Backward: A ⊙ B = 0 → F_c = 0 via diagonal Γ_t = t I_A + t⁻¹ (I - I_A)
    intro hAB0
    refine le_antisymm ?_ (filteredFidelity_nonneg hc1 A B (signFilterMat_isGramMatrix inp))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hdiag_disj : ∀ x : Dom, A x x = 0 ∨ B x x = 0 := fun x => by
      have h := congr_fun (congr_fun hAB0 x) x
      simp only [Matrix.hadamard_apply, Matrix.zero_apply] at h
      exact mul_eq_zero.mp h
    let t : ℝ := ε / (A.trace.re + B.trace.re + 1)
    have htrA : 0 ≤ A.trace.re := by
      have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hA
      simpa [hsInnerRe_def, hsInner_def] using this
    have htrB : 0 ≤ B.trace.re := by
      have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hB
      simpa [hsInnerRe_def, hsInner_def] using this
    have ht_pos : 0 < t := div_pos hε (by linarith)
    let Γt : Matrix Dom Dom ℂ :=
      Matrix.diagonal fun x => if A x x ≠ 0 then (t : ℂ) else ((t⁻¹ : ℝ) : ℂ)
    have hΓt_pd : Γt.PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro x
      split_ifs
      · exact Complex.lt_def.mpr ⟨ht_pos, rfl⟩
      · exact Complex.lt_def.mpr ⟨inv_pos.mpr ht_pos, rfl⟩
    have hΓt_inv : Γt⁻¹ =
        Matrix.diagonal fun x => if A x x ≠ 0 then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ) := by
      have hmul : Γt * (Matrix.diagonal fun x => if A x x ≠ 0 then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ)) =
          1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext x y; by_cases hxy : x = y
        · subst hxy
          have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          split_ifs
          · push_cast; exact mul_inv_cancel₀ hne
          · push_cast; exact inv_mul_cancel₀ hne
        · simp [hxy]
      exact Matrix.inv_eq_right_inv hmul
    have hΓt_filt : ∀ i : ι, Γt ⊙ signFilterMat inp i ≤ (c : ℂ) • Γt := fun i => by
      have hdiag_had : Γt ⊙ signFilterMat inp i = Γt := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp [Matrix.hadamard_apply, signFilterMat]
        · simp [Γt, Matrix.hadamard_apply, hxy]
      rw [hdiag_had, Matrix.le_iff]
      have hrew : (c : ℂ) • Γt - Γt = (((c - 1 : ℝ) : ℂ)) • Γt := by
        ext x y; simp; ring
      rw [hrew]
      exact hΓt_pd.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
    have hΓt_A : hsInnerRe Γt A = t * A.trace.re := by
      have hC : hsInner Γt A = (t : ℂ) * A.trace := by
        rw [hsInner_eq_sum, Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [Γt, Matrix.diagonal_apply_eq, Matrix.diag_apply]
          by_cases hx : A x x ≠ 0
          · simp [hx]
          · push Not at hx; simp [hx]
        · intro y _ hyx; simp [Γt, Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsInnerRe_def, hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have hΓt_B : hsInnerRe Γt⁻¹ B = t * B.trace.re := by
      have hC : hsInner Γt⁻¹ B = (t : ℂ) * B.trace := by
        rw [hΓt_inv, hsInner_eq_sum, Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
          by_cases hx : A x x ≠ 0
          · have hBx : B x x = 0 := (hdiag_disj x).resolve_left hx
            simp [hx, hBx]
          · simp [hx]
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsInnerRe_def, hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    refine (filteredFidelity_le_of_posDef hΓt_pd hΓt_filt).trans ?_
    rw [hΓt_A, hΓt_B]
    have hsq : Real.sqrt (t * A.trace.re * (t * B.trace.re)) ≤ ε := by
      have hle : t * A.trace.re * (t * B.trace.re) ≤ ε ^ 2 := by
        have h1 : t * A.trace.re ≤ ε := by
          dsimp only [t]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : t * B.trace.re ≤ ε := by
          dsimp only [t]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) (le_of_lt hε)
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (le_of_lt hε)).mp
        (by rw [Real.sq_sqrt (by positivity)]; exact hle)
    exact hsq

end SignFilters

end

end Papers.arxiv_2610_06835
