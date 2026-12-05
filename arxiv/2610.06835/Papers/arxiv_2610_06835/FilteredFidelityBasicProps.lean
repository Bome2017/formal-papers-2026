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

public import Papers.arxiv_2610_06835.FilteredFidelity
public import Papers.arxiv_2610_06835.QuantumChannels

/-!
# Section 8.1 & Appendix C.3: Algebraic & Structural Properties of Filtered Fidelity

Formalizes items (i), (ii), (iv), (v), (vii), (viii), (ix), (x), (xi), and (xii) of Proposition 8.3
(`prop:filtered-fidelity-properties`) from Section 8.1 and Appendix C.3:
- (i) Scalability: `filteredFidelity_smul`
- (ii) Tensorization: `filteredFidelity_kronecker` and `k`-fold `filteredFidelity_matTensorPow`
- (iv) Joint concavity: `filteredFidelity_joint_concave`
- (v) Data processing: `filteredFidelity_data_processing`
- (vii) Cost monotonicity and `c → ∞` limit: `filteredFidelity_anti_c`,
  `tendsto_filteredFidelity_atTop`
- (viii) Input monotonicity: `filteredFidelity_mono`
- (ix) Fidelity lower bound: `rootFidelity_ge_of_filteredFidelity`
- (x) Hadamard restriction: `filteredFidelity_hadamard_subIndicator`
- (xi) Symmetry for sign filters: `signFilterMat`, `filteredFidelity_signFilter_symm`
- (xii) Vanishing characterization for sign filters: `filteredFidelity_signFilter_eq_zero_iff`
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

public section

/-! ### Helper: invariance under index-set equivalence -/

section Reindex

lemma filteredFidelity_submatrix_equiv {α β κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (c : ℝ)
    (A B : Matrix β β ℂ) (P : κ → Matrix β β ℂ) :
    filteredFidelity c (A.submatrix e e) (B.submatrix e e) (fun i => (P i).submatrix e e) =
      filteredFidelity c A B P := by
  have hinv : ∀ Γ : Matrix β β ℂ, Γ.PosDef →
      (Γ.submatrix e e)⁻¹ = Γ⁻¹.submatrix e e := fun Γ hΓ => by
    have hmul : Γ.submatrix e e * Γ⁻¹.submatrix e e = 1 := by
      have h1 : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ
        ((Matrix.isUnit_iff_isUnit_det Γ).mp (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ))
      rw [submatrix_equiv_mul e, h1, submatrix_equiv_one]
    exact Matrix.inv_eq_right_inv hmul
  have hset : {v : ℝ | ∃ Γ : Matrix α α ℂ, Γ.PosDef ∧
        (∀ i : κ, Γ ⊙ (P i).submatrix e e ≤ (c : ℂ) • Γ) ∧
        v = Real.sqrt (hsInnerRe Γ (A.submatrix e e) * hsInnerRe Γ⁻¹ (B.submatrix e e))} =
      {v : ℝ | ∃ Γ : Matrix β β ℂ, Γ.PosDef ∧
        (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
        v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)} := by
    ext v
    constructor
    · rintro ⟨Γ, hΓ, hfilt, rfl⟩
      let Γ' : Matrix β β ℂ := Γ.submatrix e.symm e.symm
      have hΓ'_pd : Γ'.PosDef := hΓ.submatrix e.symm.injective
      have hback : Γ'.submatrix e e = Γ := by ext x y; simp [Γ']
      refine ⟨Γ', hΓ'_pd, fun i => ?_, ?_⟩
      · rw [Matrix.le_iff]
        have h1 : ((c : ℂ) • Γ' - Γ' ⊙ P i).submatrix e e =
            (c : ℂ) • Γ - Γ ⊙ (P i).submatrix e e := by
          ext x y; simp [Γ', Matrix.hadamard_apply]
        have hpsd : (((c : ℂ) • Γ' - Γ' ⊙ P i).submatrix e e).PosSemidef := by
          rw [h1]; exact Matrix.le_iff.mp (hfilt i)
        have hback2 : (((c : ℂ) • Γ' - Γ' ⊙ P i).submatrix e e).submatrix e.symm e.symm =
            (c : ℂ) • Γ' - Γ' ⊙ P i := by ext x y; simp
        rw [← hback2]
        exact hpsd.submatrix e.symm
      · have hA_in : hsInnerRe Γ' A = hsInnerRe Γ (A.submatrix e e) := by
          change (hsInner Γ' A).re = (hsInner Γ (A.submatrix e e)).re
          rw [← submatrix_equiv_hsInner e Γ' A, hback]
        have hB_in : hsInnerRe Γ'⁻¹ B = hsInnerRe Γ⁻¹ (B.submatrix e e) := by
          change (hsInner Γ'⁻¹ B).re = (hsInner Γ⁻¹ (B.submatrix e e)).re
          rw [← submatrix_equiv_hsInner e Γ'⁻¹ B, ← hinv Γ' hΓ'_pd, hback]
        rw [hA_in, hB_in]
    · rintro ⟨Γ, hΓ, hfilt, rfl⟩
      refine ⟨Γ.submatrix e e, hΓ.submatrix e.injective, fun i => ?_, ?_⟩
      · rw [Matrix.le_iff]
        have h1 : (c : ℂ) • Γ.submatrix e e - Γ.submatrix e e ⊙ (P i).submatrix e e =
            ((c : ℂ) • Γ - Γ ⊙ P i).submatrix e e := by
          ext x y; simp [Matrix.hadamard_apply]
        rw [h1]
        exact (Matrix.le_iff.mp (hfilt i)).submatrix e
      · have hA_in : hsInnerRe (Γ.submatrix e e) (A.submatrix e e) = hsInnerRe Γ A := by
          change (hsInner (Γ.submatrix e e) (A.submatrix e e)).re = (hsInner Γ A).re
          rw [submatrix_equiv_hsInner e]
        have hB_in : hsInnerRe (Γ.submatrix e e)⁻¹ (B.submatrix e e) = hsInnerRe Γ⁻¹ B := by
          change (hsInner (Γ.submatrix e e)⁻¹ (B.submatrix e e)).re = (hsInner Γ⁻¹ B).re
          rw [hinv Γ hΓ, submatrix_equiv_hsInner e]
        rw [hA_in, hB_in]
  rw [filteredFidelity_def, filteredFidelity_def, hset]

lemma filteredFidelity_reindex_filters {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    (e : κ₁ ≃ κ₂) (c : ℝ) (A B : Matrix ι ι ℂ) (P : κ₂ → Matrix ι ι ℂ) :
    filteredFidelity c A B (fun i => P (e i)) = filteredFidelity c A B P := by
  rw [filteredFidelity_def, filteredFidelity_def]
  congr 1; ext v
  constructor
  · rintro ⟨Γ, hΓ, hfilt, rfl⟩
    exact ⟨Γ, hΓ, fun j => by simpa using hfilt (e.symm j), rfl⟩
  · rintro ⟨Γ, hΓ, hfilt, rfl⟩
    exact ⟨Γ, hΓ, fun i => hfilt (e i), rfl⟩

private lemma le_mul_sInf {a x : ℝ} (ha : 0 ≤ a) {S : Set ℝ} (hne : S.Nonempty)
    (hx : ∀ y ∈ S, x ≤ a * y) : x ≤ a * sInf S := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rcases hne with ⟨y, hy⟩
    simpa using hx y hy
  · rw [← div_le_iff₀' hpos]
    exact le_csInf hne fun y hy => (div_le_iff₀' hpos).mpr (hx y hy)

end Reindex

/-! ### Items (i), (iv), (v), (vii), (viii): Scalability, Concavity, Data Processing,
  Monotonicity -/

section BasicProps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Item (i) of `prop:filtered-fidelity-properties` (Scalability):
For `a, b > 0`, `F_c(a A, b B | {P_i}) = √(a b) · F_c(A, B | {P_i})`. -/
theorem filteredFidelity_smul {c : ℝ} (hc : 1 ≤ c)
    {A B : Matrix ι ι ℂ} {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    filteredFidelity c ((a : ℂ) • A) ((b : ℂ) • B) P =
      Real.sqrt (a * b) * filteredFidelity c A B P := by
  have hterm : ∀ Γ : Matrix ι ι ℂ,
      Real.sqrt (hsInnerRe Γ ((a : ℂ) • A) * hsInnerRe Γ⁻¹ ((b : ℂ) • B)) =
        Real.sqrt (a * b) * Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) := fun Γ => by
    have h1 : hsInnerRe Γ ((a : ℂ) • A) = a * hsInnerRe Γ A := by
      simp only [hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have h2 : hsInnerRe Γ⁻¹ ((b : ℂ) • B) = b * hsInnerRe Γ⁻¹ B := by
      simp only [hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, h2, show a * hsInnerRe Γ A * (b * hsInnerRe Γ⁻¹ B) =
        (a * b) * (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) by ring,
      Real.sqrt_mul (mul_nonneg ha hb)]
  have hne : {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧ (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
      v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)}.Nonempty :=
    ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_mul_sInf (Real.sqrt_nonneg _) hne ?_
    rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
    rw [← hterm Γ]
    exact filteredFidelity_le_of_posDef hΓ hfilt
  · refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
    rw [hterm Γ]
    exact mul_le_mul_of_nonneg_left (filteredFidelity_le_of_posDef hΓ hfilt) (Real.sqrt_nonneg _)

/-- Item (iv) of `prop:filtered-fidelity-properties` (Joint concavity):
For `A₁, A₂, B₁, B₂ ⪰ 0` and `λ ∈ [0, 1]`,
`F_c(λ A₁ + (1 - λ) A₂, λ B₁ + (1 - λ) B₂ | {P_i}) ≥
  λ F_c(A₁, B₁ | {P_i}) + (1 - λ) F_c(A₂, B₂ | {P_i})`. -/
theorem filteredFidelity_joint_concave [Finite κ] {c : ℝ} (hc : 1 < c)
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    lam * filteredFidelity c A₁ B₁ P + (1 - lam) * filteredFidelity c A₂ B₂ P ≤
      filteredFidelity c ((lam : ℂ) • A₁ + (((1 - lam : ℝ) : ℂ)) • A₂)
        ((lam : ℂ) • B₁ + (((1 - lam : ℝ) : ℂ)) • B₂) P := by
  have := Fintype.ofFinite κ
  have hA_comb : ((lam : ℂ) • A₁ + (((1 - lam : ℝ) : ℂ)) • A₂).PosSemidef :=
    (hA₁.smul (Complex.zero_le_real.mpr hl0)).add
      (hA₂.smul (Complex.zero_le_real.mpr (by linarith)))
  have hB_comb : ((lam : ℂ) • B₁ + (((1 - lam : ℝ) : ℂ)) • B₂).PosSemidef :=
    (hB₁.smul (Complex.zero_le_real.mpr hl0)).add
      (hB₂.smul (Complex.zero_le_real.mpr (by linarith)))
  rw [(equiv_filtered_fidelity hc hA_comb hB_comb hP).1]
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity (le_of_lt hc) hP, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
  have hlin : ∀ (X M₁ M₂ : Matrix ι ι ℂ),
      hsInnerRe X ((lam : ℂ) • M₁ + (((1 - lam : ℝ) : ℂ)) • M₂) =
        lam * hsInnerRe X M₁ + (1 - lam) * hsInnerRe X M₂ := fun X M₁ M₂ => by
    simp only [hsInnerRe_def, hsInner_add_right, hsInner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlin Γ A₁ A₂, hlin Γ⁻¹ B₁ B₂]
  have h1 := filteredFidelity_le_arith_of_posDef hA₁ hB₁ hΓ hfilt
  have h2 := filteredFidelity_le_arith_of_posDef hA₂ hB₂ hΓ hfilt
  have hm1 := mul_le_mul_of_nonneg_left h1 hl0
  have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - lam)
  linarith

/-- Item (v) of `prop:filtered-fidelity-properties` (Data processing):
If `Φ = krausMap K` is a Kraus TP quantum channel satisfying
`Φ(X ⊙ conj(P_i)) = Φ(X) ⊙ conj(P_i)` for all `X` and `i`, then
`F_c(Φ(A), Φ(B) | {P_i}) ≥ F_c(A, B | {P_i})`. -/
theorem filteredFidelity_data_processing [Finite κ] {γ : Type*} [Fintype γ]
    {c : ℝ} (hc : 1 < c) {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    {K : γ → Matrix ι ι ℂ} (hK : IsKrausTP K)
    (hcomm : ∀ (i : κ) (X : Matrix ι ι ℂ),
      krausMap K (X ⊙ matConj (P i)) = krausMap K X ⊙ matConj (P i)) :
    filteredFidelity c A B P ≤ filteredFidelity c (krausMap K A) (krausMap K B) P := by
  have := Fintype.ofFinite κ
  obtain ⟨_, _, C, X, hC_psd, hX_psd, hEq, hopt⟩ := equiv_filtered_fidelity hc hA hB hP
  have hkraus_sub : ∀ M N : Matrix ι ι ℂ, krausMap K (M - N) = krausMap K M - krausMap K N :=
      fun M N => by
    simp only [krausMap_def, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  have hkraus_sum : ∀ f : κ → Matrix ι ι ℂ,
      krausMap K (∑ i : κ, f i) = ∑ i : κ, krausMap K (f i) := fun f => by
    simp only [krausMap_def, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_comm
  have hkraus_smul : ∀ (a : ℂ) (M : Matrix ι ι ℂ),
      krausMap K (a • M) = a • krausMap K M := fun a M => by
    simp only [krausMap_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  have hEq' : krausMap K A - krausMap K C =
      ∑ i : κ, krausMap K (X i) ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) := by
    rw [← hkraus_sub, hEq, hkraus_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) =
        (c : ℂ) • X i - X i ⊙ matConj (P i) := by
      ext x y; simp [Matrix.hadamard_apply, allOnes_apply]; ring
    have hsplit' : krausMap K (X i) ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) =
        (c : ℂ) • krausMap K (X i) - krausMap K (X i) ⊙ matConj (P i) := by
      ext x y; simp [Matrix.hadamard_apply, allOnes_apply]; ring
    rw [hsplit, hkraus_sub, hkraus_smul, hcomm i (X i), ← hsplit']
  calc filteredFidelity c A B P
      = rootFidelity C B := hopt.symm
    _ ≤ rootFidelity (krausMap K C) (krausMap K B) := rootFidelity_krausMap_ge hK hC_psd hB
    _ ≤ filteredFidelity c (krausMap K A) (krausMap K B) P :=
        filteredFidelity_dual_le (le_of_lt hc) (krausMap_posSemidef K hC_psd)
          (krausMap_posSemidef K hB) hP (fun i => krausMap_posSemidef K (hX_psd i)) hEq'

/-- Item (vii), part 1 of `prop:filtered-fidelity-properties` (Monotonicity in `c`):
For `1 ≤ c ≤ d`, `F_d(A, B | {P_i}) ≤ F_c(A, B | {P_i})`. -/
theorem filteredFidelity_anti_c {c d : ℝ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (A B : Matrix ι ι ℂ) {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity d A B P ≤ filteredFidelity c A B P := by
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
  refine filteredFidelity_le_of_posDef hΓ fun i => ?_
  have hle : (c : ℂ) • Γ ≤ (d : ℂ) • Γ := by
    rw [Matrix.le_iff]
    have hrew : (d : ℂ) • Γ - (c : ℂ) • Γ = (((d - c : ℝ) : ℂ)) • Γ := by
      ext x y; simp; ring
    rw [hrew]
    exact hΓ.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
  exact (hfilt i).trans hle

/-- Item (vii), part 2 of `prop:filtered-fidelity-properties`:
`lim_{c → ∞} F_c(A, B | {P_i}) = F(A, B)`. -/
theorem tendsto_filteredFidelity_atTop {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    Tendsto (fun c : ℝ => filteredFidelity c A B P) atTop (𝓝 (rootFidelity A B)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Γ, hΓ, h1, h2⟩ := exists_posDef_alberti_lt hA hB (by linarith : 0 < ε / 2)
  have hΓ_lb : ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : Matrix ι ι ℂ) ≤ Γ := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hΓ.isHermitian.eigenvalues
        Finset.univ_nonempty
      refine ⟨hΓ.isHermitian.eigenvalues i₀, hΓ.eigenvalues_pos i₀, ?_⟩
      let U := (star hΓ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
      have hU : U ∈ unitaryGroup ι ℂ := (star hΓ.isHermitian.eigenvectorUnitary).2
      have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
      have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      have hD : U * Γ * Uᴴ = Matrix.diagonal (fun i => (hΓ.isHermitian.eigenvalues i : ℂ)) :=
        hΓ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      rw [Matrix.le_iff]
      have hdiag : (U * (Γ - (hΓ.isHermitian.eigenvalues i₀ : ℂ) • 1) * Uᴴ).PosSemidef := by
        have hrew : U * (Γ - (hΓ.isHermitian.eigenvalues i₀ : ℂ) • 1) * Uᴴ =
            Matrix.diagonal fun i =>
              (((hΓ.isHermitian.eigenvalues i - hΓ.isHermitian.eigenvalues i₀ : ℝ) : ℂ)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUU, hD]
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hrew, Matrix.posSemidef_diagonal_iff]
        intro i; exact Complex.zero_le_real.mpr (by linarith [hi₀ i (Finset.mem_univ i)])
      have hback : Uᴴ * (U * (Γ - (hΓ.isHermitian.eigenvalues i₀ : ℂ) • 1) * Uᴴ) * U =
          Γ - (hΓ.isHermitian.eigenvalues i₀ : ℂ) • 1 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul, Matrix.mul_assoc,
          hUinv, Matrix.mul_one]
      rw [← hback]
      exact hdiag.conjTranspose_mul_mul_same U
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact ⟨1, zero_lt_one, by simp [Subsingleton.elim Γ (1 : Matrix ι ι ℂ)]⟩
  obtain ⟨lam, hlam_pos, hlam_le⟩ := hΓ_lb
  have hΓ_ub : Γ ≤ (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have h1h : ((opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (opNorm_nonneg Γ))).isHermitian
    refine ⟨h1h.sub hΓ.isHermitian, fun v => ?_⟩
    let ve : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hre_le : (star v ⬝ᵥ (Γ *ᵥ v)).re ≤ opNorm Γ * ‖ve‖ ^ 2 := by
      have hin : inner ℂ ve (applyMat Γ ve) = star v ⬝ᵥ (Γ *ᵥ v) := by
        rw [inner_eq_star_dotProduct_left]; rfl
      rw [← hin]
      calc (inner ℂ ve (applyMat Γ ve)).re
          ≤ ‖inner ℂ ve (applyMat Γ ve)‖ := Complex.re_le_norm _
        _ ≤ ‖ve‖ * ‖applyMat Γ ve‖ := norm_inner_le_norm ve (applyMat Γ ve)
        _ ≤ ‖ve‖ * (opNorm Γ * ‖ve‖) :=
            mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ) ve) (norm_nonneg _)
        _ = opNorm Γ * ‖ve‖ ^ 2 := by ring
    have hvv : star v ⬝ᵥ v = ((‖ve‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ve]
    have him0 : (star v ⬝ᵥ (Γ *ᵥ v)).im = 0 := by
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ.posSemidef).2 v
      exact ((Complex.nonneg_iff.mp hnn).2).symm
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hvv, Complex.nonneg_iff]
    simp only [Complex.sub_re, Complex.sub_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, him0]
    exact ⟨by linarith, trivial⟩
  let C₀ : ℝ := max 2 (opNorm Γ / lam)
  refine ⟨C₀, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := by
    have : (2 : ℝ) ≤ c := (le_max_left _ _).trans hc
    linarith
  have hfilt : ∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ := fun i => by
    have h1_le : Γ ⊙ P i ≤ (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hdiff : ((opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) - Γ).PosSemidef :=
        Matrix.le_iff.mp hΓ_ub
      have hhad := hdiff.hadamard (hP i).1
      have hrew : ((opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) - Γ) ⊙ P i =
          (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) - Γ ⊙ P i := by
        ext x y
        simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp [(hP i).2 x]
        · simp [hxy]
      rw [hrew] at hhad
      exact Matrix.le_iff.mpr hhad
    have h2_le : (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) ≤ (c : ℂ) • Γ := by
      have hcl : opNorm Γ ≤ c * lam := by
        have := (le_max_right (2 : ℝ) (opNorm Γ / lam)).trans hc
        exact (div_le_iff₀ hlam_pos).mp this
      have hmul : ((c * lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ (c : ℂ) • Γ := by
        rw [Matrix.le_iff]
        have hrew : (c : ℂ) • Γ - ((c * lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (c : ℂ) • (Γ - (lam : ℂ) • (1 : Matrix ι ι ℂ)) := by
          ext x y; simp; ring
        rw [hrew]
        exact (Matrix.le_iff.mp hlam_le).smul (Complex.zero_le_real.mpr (by linarith))
      have hop_le : (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) ≤
          ((c * lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [Matrix.le_iff]
        have hrew : ((c * lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            (opNorm Γ : ℂ) • (1 : Matrix ι ι ℂ) =
            (((c * lam - opNorm Γ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
          ext x y; simp; ring
        rw [hrew]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))
      exact hop_le.trans hmul
    exact h1_le.trans h2_le
  have hge := rootFidelity_le_filteredFidelity hc1 hA hB hP
  have hle : filteredFidelity c A B P ≤ rootFidelity A B + ε / 2 := by
    refine (filteredFidelity_le_of_posDef hΓ hfilt).trans ?_
    have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
    have hb : 0 ≤ hsInnerRe Γ⁻¹ B :=
      hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
    have hpos : 0 ≤ rootFidelity A B + ε / 2 := by linarith [rootFidelity_nonneg A B]
    have hmul : hsInnerRe Γ A * hsInnerRe Γ⁻¹ B ≤ (rootFidelity A B + ε / 2) ^ 2 := by
      rw [sq]; exact mul_le_mul h1.le h2.le hb hpos
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hpos).mp
      (by rw [Real.sq_sqrt (mul_nonneg ha hb)]; exact hmul)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Item (viii) of `prop:filtered-fidelity-properties` (Input monotonicity):
If `0 ⪯ A ⪯ A'` and `0 ⪯ B ⪯ B'`, then `F_c(A, B | {P_i}) ≤ F_c(A', B' | {P_i})`. -/
theorem filteredFidelity_mono {c : ℝ} (hc : 1 ≤ c)
    {A A' B B' : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAA' : A ≤ A') (hBB' : B ≤ B')
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity c A B P ≤ filteredFidelity c A' B' P := by
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
  have h1 : hsInnerRe Γ A ≤ hsInnerRe Γ A' := hsInnerRe_mono_right hΓ.posSemidef hAA'
  have h2 : hsInnerRe Γ⁻¹ B ≤ hsInnerRe Γ⁻¹ B' :=
    hsInnerRe_mono_right (posDef_inv hΓ).posSemidef hBB'
  have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
  have hb : 0 ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
  exact (filteredFidelity_le_of_posDef hΓ hfilt).trans
    (Real.sqrt_le_sqrt (mul_le_mul h1 h2 hb (ha.trans h1)))

end BasicProps

/-! ### Item (ii): Tensorization (`filteredFidelity_kronecker` and `k`-fold power) -/

section Tensorization

/-- Item (ii) of `prop:filtered-fidelity-properties` (Tensorization):
`F_c(A₁ ⊗ A₂, B₁ ⊗ B₂ | {P_i ⊗ J} ∪ {J ⊗ Q_j}) = F_c(A₁, B₁ | {P_i}) · F_c(A₂, B₂ | {Q_j})`. -/
theorem filteredFidelity_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Finite κ₁] [Finite κ₂]
    {c : ℝ} (hc : 1 < c)
    {A₁ B₁ : Matrix ι₁ ι₁ ℂ} (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    {A₂ B₂ : Matrix ι₂ ι₂ ℂ} (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef)
    {P : κ₁ → Matrix ι₁ ι₁ ℂ} (hP : ∀ i, IsGramMatrix (P i))
    {Q : κ₂ → Matrix ι₂ ι₂ ℂ} (hQ : ∀ j, IsGramMatrix (Q j)) :
    let PQ : κ₁ ⊕ κ₂ → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
      Sum.elim (fun i => P i ⊗ₖ allOnes ι₂) (fun j => allOnes ι₁ ⊗ₖ Q j)
    filteredFidelity c (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) PQ =
      filteredFidelity c A₁ B₁ P * filteredFidelity c A₂ B₂ Q := by
  have := Fintype.ofFinite κ₁
  have := Fintype.ofFinite κ₂
  intro PQ
  have hc1 : 1 ≤ c := le_of_lt hc
  have hPQ_gram : ∀ k : κ₁ ⊕ κ₂, IsGramMatrix (PQ k) := fun k => by
    rcases k with i | j
    · exact ⟨posSemidef_kronecker (hP i).1 allOnes_posSemidef, fun ⟨x, y⟩ => by
        simp [PQ, Matrix.kroneckerMap_apply, (hP i).2 x]⟩
    · exact ⟨posSemidef_kronecker allOnes_posSemidef (hQ j).1, fun ⟨x, y⟩ => by
        simp [PQ, Matrix.kroneckerMap_apply, (hQ j).2 y]⟩
  refine le_antisymm ?_ ?_
  · -- Upper bound: plug Γ₁ ⊗ Γ₂ for any feasible Γ₁, Γ₂
    have hle_pair : ∀ (Γ₁ : Matrix ι₁ ι₁ ℂ) (Γ₂ : Matrix ι₂ ι₂ ℂ),
        Γ₁.PosDef → (∀ i, Γ₁ ⊙ P i ≤ (c : ℂ) • Γ₁) →
        Γ₂.PosDef → (∀ j, Γ₂ ⊙ Q j ≤ (c : ℂ) • Γ₂) →
        filteredFidelity c (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) PQ ≤
          Real.sqrt (hsInnerRe Γ₁ A₁ * hsInnerRe Γ₁⁻¹ B₁) *
          Real.sqrt (hsInnerRe Γ₂ A₂ * hsInnerRe Γ₂⁻¹ B₂) := by
      intro Γ₁ Γ₂ hΓ₁ hfilt₁ hΓ₂ hfilt₂
      have hΓ₁₂ : (Γ₁ ⊗ₖ Γ₂).PosDef := posDef_kronecker hΓ₁ hΓ₂
      have hfilt₁₂ : ∀ k : κ₁ ⊕ κ₂, (Γ₁ ⊗ₖ Γ₂) ⊙ PQ k ≤ (c : ℂ) • (Γ₁ ⊗ₖ Γ₂) := fun k => by
        rw [Matrix.le_iff]
        rcases k with i | j
        · have hrew : (c : ℂ) • (Γ₁ ⊗ₖ Γ₂) - (Γ₁ ⊗ₖ Γ₂) ⊙ (P i ⊗ₖ allOnes ι₂) =
              ((c : ℂ) • Γ₁ - Γ₁ ⊙ P i) ⊗ₖ Γ₂ := by
            ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
            simp [Matrix.kroneckerMap_apply, Matrix.hadamard_apply, allOnes_apply]; ring
          dsimp only [PQ, Sum.elim_inl]
          rw [hrew]
          exact posSemidef_kronecker (Matrix.le_iff.mp (hfilt₁ i)) hΓ₂.posSemidef
        · have hrew : (c : ℂ) • (Γ₁ ⊗ₖ Γ₂) - (Γ₁ ⊗ₖ Γ₂) ⊙ (allOnes ι₁ ⊗ₖ Q j) =
              Γ₁ ⊗ₖ ((c : ℂ) • Γ₂ - Γ₂ ⊙ Q j) := by
            ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
            simp [Matrix.kroneckerMap_apply, Matrix.hadamard_apply, allOnes_apply]; ring
          dsimp only [PQ, Sum.elim_inr]
          rw [hrew]
          exact posSemidef_kronecker hΓ₁.posSemidef (Matrix.le_iff.mp (hfilt₂ j))
      have hinv12 : (Γ₁ ⊗ₖ Γ₂)⁻¹ = Γ₁⁻¹ ⊗ₖ Γ₂⁻¹ :=
        inv_kronecker (hΓ₁.posSemidef.posDef_iff_isUnit.mp hΓ₁)
          (hΓ₂.posSemidef.posDef_iff_isUnit.mp hΓ₂)
      have hA12 : hsInnerRe (Γ₁ ⊗ₖ Γ₂) (A₁ ⊗ₖ A₂) = hsInnerRe Γ₁ A₁ * hsInnerRe Γ₂ A₂ :=
        hsInnerRe_kronecker_of_isHermitian hΓ₁.isHermitian hA₁.isHermitian
          hΓ₂.isHermitian hA₂.isHermitian
      have hB12 : hsInnerRe (Γ₁ ⊗ₖ Γ₂)⁻¹ (B₁ ⊗ₖ B₂) = hsInnerRe Γ₁⁻¹ B₁ * hsInnerRe Γ₂⁻¹ B₂ := by
        rw [hinv12]
        exact hsInnerRe_kronecker_of_isHermitian (posDef_inv hΓ₁).isHermitian hB₁.isHermitian
          (posDef_inv hΓ₂).isHermitian hB₂.isHermitian
      refine (filteredFidelity_le_of_posDef hΓ₁₂ hfilt₁₂).trans ?_
      rw [hA12, hB12, show hsInnerRe Γ₁ A₁ * hsInnerRe Γ₂ A₂ *
            (hsInnerRe Γ₁⁻¹ B₁ * hsInnerRe Γ₂⁻¹ B₂) =
          (hsInnerRe Γ₁ A₁ * hsInnerRe Γ₁⁻¹ B₁) * (hsInnerRe Γ₂ A₂ * hsInnerRe Γ₂⁻¹ B₂) by ring]
      have h1nn : 0 ≤ hsInnerRe Γ₁ A₁ * hsInnerRe Γ₁⁻¹ B₁ :=
        mul_nonneg (hsInnerRe_nonneg_of_posSemidef hΓ₁.posSemidef hA₁)
          (hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ₁).posSemidef hB₁)
      rw [Real.sqrt_mul h1nn]
    have hle_fix1 : ∀ Γ₁ : Matrix ι₁ ι₁ ℂ, Γ₁.PosDef → (∀ i, Γ₁ ⊙ P i ≤ (c : ℂ) • Γ₁) →
        filteredFidelity c (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) PQ ≤
          Real.sqrt (hsInnerRe Γ₁ A₁ * hsInnerRe Γ₁⁻¹ B₁) * filteredFidelity c A₂ B₂ Q := by
      intro Γ₁ hΓ₁ hfilt₁
      refine le_mul_sInf (Real.sqrt_nonneg _)
        ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc1 hQ, rfl⟩ ?_
      rintro _ ⟨Γ₂, hΓ₂, hfilt₂, rfl⟩
      exact hle_pair Γ₁ Γ₂ hΓ₁ hfilt₁ hΓ₂ hfilt₂
    have hnn2 : 0 ≤ filteredFidelity c A₂ B₂ Q := filteredFidelity_nonneg hc1 A₂ B₂ hQ
    rw [mul_comm]
    refine le_mul_sInf hnn2
      ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc1 hP, rfl⟩ ?_
    rintro _ ⟨Γ₁, hΓ₁, hfilt₁, rfl⟩
    rw [mul_comm]
    exact hle_fix1 Γ₁ hΓ₁ hfilt₁
  · -- Lower bound: combine dual maximizers (C₁, X) and (C₂, Y)
    obtain ⟨_, _, C₁, X, hC₁_psd, hX_psd, hEq₁, hopt₁⟩ := equiv_filtered_fidelity hc hA₁ hB₁ hP
    obtain ⟨_, _, C₂, Y, hC₂_psd, hY_psd, hEq₂, hopt₂⟩ := equiv_filtered_fidelity hc hA₂ hB₂ hQ
    let C : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := C₁ ⊗ₖ C₂
    let Z : κ₁ ⊕ κ₂ → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
      Sum.elim (fun i => X i ⊗ₖ A₂) (fun j => C₁ ⊗ₖ Y j)
    have hC_psd : C.PosSemidef := posSemidef_kronecker hC₁_psd hC₂_psd
    have hZ_psd : ∀ k : κ₁ ⊕ κ₂, (Z k).PosSemidef := fun k => by
      rcases k with i | j
      · exact posSemidef_kronecker (hX_psd i) hA₂
      · exact posSemidef_kronecker hC₁_psd (hY_psd j)
    have hEq_comb : A₁ ⊗ₖ A₂ - C =
        ∑ k : κ₁ ⊕ κ₂, Z k ⊙ ((c : ℂ) • allOnes (ι₁ × ι₂) - matConj (PQ k)) := by
      rw [Fintype.sum_sum_type]
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      have h1 := congr_fun (congr_fun hEq₁ x₁) y₁
      have h2 := congr_fun (congr_fun hEq₂ x₂) y₂
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.smul_apply,
        allOnes_apply, matConj_apply, smul_eq_mul, mul_one] at h1 h2
      simp only [C, Z, PQ, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.hadamard_apply, Matrix.smul_apply, allOnes_apply,
        matConj_apply, smul_eq_mul, mul_one, one_mul, Sum.elim_inl, Sum.elim_inr]
      have hS1 : ∑ i : κ₁, X i x₁ y₁ * A₂ x₂ y₂ * ((c : ℂ) - star (P i x₁ y₁)) =
          (∑ i : κ₁, X i x₁ y₁ * ((c : ℂ) - star (P i x₁ y₁))) * A₂ x₂ y₂ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      have hS2 : ∑ j : κ₂, C₁ x₁ y₁ * Y j x₂ y₂ * ((c : ℂ) - star (Q j x₂ y₂)) =
          C₁ x₁ y₁ * (∑ j : κ₂, Y j x₂ y₂ * ((c : ℂ) - star (Q j x₂ y₂))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hS1, hS2, ← h1, ← h2]
      ring
    calc filteredFidelity c A₁ B₁ P * filteredFidelity c A₂ B₂ Q
        = rootFidelity C₁ B₁ * rootFidelity C₂ B₂ := by rw [hopt₁, hopt₂]
      _ = rootFidelity C (B₁ ⊗ₖ B₂) := (kronecker_rootFidelity hC₁_psd hB₁ hC₂_psd hB₂).symm
      _ ≤ filteredFidelity c (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) PQ :=
          filteredFidelity_dual_le hc1 hC_psd (posSemidef_kronecker hB₁ hB₂) hPQ_gram hZ_psd
            hEq_comb

/-- `k`-fold tensorization of filtered fidelity for `matTensorPow`. -/
theorem filteredFidelity_matTensorPow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] {c : ℝ} (hc : 1 < c)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    ∀ k : ℕ, 1 ≤ k →
      let Ptensor : Fin k × κ → Matrix (Fin k → ι) (Fin k → ι) ℂ := fun ⟨ℓ, j⟩ =>
        matTensor fun r => if r = ℓ then P j else allOnes ι
      filteredFidelity c (matTensorPow k A) (matTensorPow k B) Ptensor =
        (filteredFidelity c A B P) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
    let ef : Fin 1 × κ ≃ κ := Equiv.uniqueProd κ (Fin 1)
    have hA1 : matTensorPow 1 A = A.submatrix e e := by
      ext x y; simp [matTensorPow_apply, e]
    have hB1 : matTensorPow 1 B = B.submatrix e e := by
      ext x y; simp [matTensorPow_apply, e]
    have hP1 : (fun p : Fin 1 × κ => matTensor fun r => if r = p.1 then P p.2 else allOnes ι) =
        fun p : Fin 1 × κ => (P (ef p)).submatrix e e := by
      funext ⟨ℓ, j⟩; ext x y
      have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
      subst hℓ; simp [matTensor_apply, e, ef]
    dsimp only
    rw [hA1, hB1, hP1, filteredFidelity_submatrix_equiv e, filteredFidelity_reindex_filters ef,
      pow_one]
  | succ m hm ih =>
    let e : (Fin (m + 1) → ι) ≃ ι × (Fin m → ι) := Fin.consEquiv (fun _ => ι) |>.symm
    let ef : (Fin (m + 1) × κ) ≃ κ ⊕ (Fin m × κ) :=
      { toFun := fun ⟨ℓ, j⟩ => Fin.cases (Sum.inl j) (fun r => Sum.inr (r, j)) ℓ
        invFun := Sum.elim (fun j => (0, j)) (fun p => (p.1.succ, p.2))
        left_inv := fun ⟨ℓ, j⟩ => by
          refine Fin.cases ?_ ?_ ℓ <;> simp
        right_inv := fun s => by
          rcases s with j | ⟨r, j⟩ <;> simp }
    have hA_eq : matTensorPow (m + 1) A = (A ⊗ₖ matTensorPow m A).submatrix e e := by
      ext x y
      simp only [matTensorPow_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Fin.prod_univ_succ, e, Fin.consEquiv_symm_apply]
      rfl
    have hB_eq : matTensorPow (m + 1) B = (B ⊗ₖ matTensorPow m B).submatrix e e := by
      ext x y
      simp only [matTensorPow_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Fin.prod_univ_succ, e, Fin.consEquiv_symm_apply]
      rfl
    let P_m : Fin m × κ → Matrix (Fin m → ι) (Fin m → ι) ℂ := fun ⟨r, j⟩ =>
      matTensor fun s => if s = r then P j else allOnes ι
    let PQ : κ ⊕ (Fin m × κ) → Matrix (ι × (Fin m → ι)) (ι × (Fin m → ι)) ℂ :=
      Sum.elim (fun j => P j ⊗ₖ allOnes (Fin m → ι)) (fun p => allOnes ι ⊗ₖ P_m p)
    have hP_eq : (fun p : Fin (m + 1) × κ =>
          matTensor fun r => if r = p.1 then P p.2 else allOnes ι) =
        fun p => (PQ (ef p)).submatrix e e := by
      funext ⟨ℓ, j⟩; ext x y
      refine Fin.cases ?_ ?_ ℓ
      · simp only [matTensor_apply, Fin.prod_univ_succ, ↓reduceIte,
          Fin.succ_ne_zero, allOnes_apply, Finset.prod_const_one, mul_one, ef, PQ,
          Matrix.submatrix_apply, e, Fin.consEquiv_symm_apply]
        simp
      · intro r
        have h0r : (0 : Fin (m + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        simp only [matTensor_apply, Fin.prod_univ_succ, h0r,
          ↓reduceIte, allOnes_apply, one_mul, Fin.succ_inj, ef, PQ, P_m,
          Matrix.submatrix_apply, e, Fin.consEquiv_symm_apply]
        simp [Fin.tail]
    have hPm_gram : ∀ p : Fin m × κ, IsGramMatrix (P_m p) := fun ⟨r, j⟩ => by
      refine ⟨matTensor_posSemidef fun s => ?_, fun x => ?_⟩
      · by_cases h : s = r <;> simp [h, (hP j).1, allOnes_posSemidef]
      · simp only [P_m, matTensor_apply]
        exact Finset.prod_eq_one fun s _ => by by_cases h : s = r <;> simp [h, (hP j).2]
    dsimp only
    rw [hA_eq, hB_eq, hP_eq, filteredFidelity_submatrix_equiv e,
      filteredFidelity_reindex_filters ef,
      filteredFidelity_kronecker hc hA hB (matTensorPow_posSemidef m hA)
        (matTensorPow_posSemidef m hB) hP hPm_gram, ih, pow_succ']

end Tensorization

/-! ### Item (ix): Lower bound on fidelity (`rootFidelity_ge_of_filteredFidelity`) -/

section FidelityLowerBound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Item (ix) of `prop:filtered-fidelity-properties`:
For `c > 1` and `A, B ⪰ 0`,
`F(A, B) ≥ (√c · F_c(A, B | {P_i}) - √(Tr A · Tr B)) / (√c - 1)`. -/
theorem rootFidelity_ge_of_filteredFidelity {c : ℝ} (hc : 1 < c)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    (Real.sqrt c * filteredFidelity c A B P - Real.sqrt (A.trace.re * B.trace.re)) /
        (Real.sqrt c - 1) ≤
      rootFidelity A B := by
  have hsc_gt1 : 1 < Real.sqrt c := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc
  have hsc_pos : 0 < Real.sqrt c := by linarith
  have hden_pos : 0 < Real.sqrt c - 1 := by linarith
  -- Equivalent to: √c · F_c(A, B) ≤ √(Tr A · Tr B) + (√c - 1) · F(A, B)
  rw [div_le_iff₀ hden_pos]
  have htrA : 0 ≤ A.trace.re := by
    have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hA
    simpa [hsInnerRe_def, hsInner_def] using this
  have htrB : 0 ≤ B.trace.re := by
    have := hsInnerRe_nonneg_of_posSemidef Matrix.PosSemidef.one hB
    simpa [hsInnerRe_def, hsInner_def] using this
  -- Handle trace = 0 cases (A = 0 or B = 0)
  by_cases hA0 : A.trace.re = 0
  · have hFc0 : filteredFidelity c A B P = 0 := by
      refine le_antisymm ?_ (filteredFidelity_nonneg (le_of_lt hc) A B hP)
      have := filteredFidelity_le_sqrt_trace (le_of_lt hc) (A := A) (B := B) hP
      simpa [hA0] using this
    rw [hFc0, hA0, mul_zero, zero_mul, Real.sqrt_zero, sub_zero]
    exact mul_nonneg (rootFidelity_nonneg A B) (le_of_lt hden_pos)
  · by_cases hB0 : B.trace.re = 0
    · have hFc0 : filteredFidelity c A B P = 0 := by
        refine le_antisymm ?_ (filteredFidelity_nonneg (le_of_lt hc) A B hP)
        have := filteredFidelity_le_sqrt_trace (le_of_lt hc) (A := A) (B := B) hP
        simpa [hB0] using this
      rw [hFc0, hB0, mul_zero, mul_zero, Real.sqrt_zero, sub_zero]
      exact mul_nonneg (rootFidelity_nonneg A B) (le_of_lt hden_pos)
    · -- Normalize A' = A / Tr A, B' = B / Tr B
      have htrA_pos : 0 < A.trace.re := lt_of_le_of_ne htrA (Ne.symm hA0)
      have htrB_pos : 0 < B.trace.re := lt_of_le_of_ne htrB (Ne.symm hB0)
      let a : ℝ := A.trace.re
      let b : ℝ := B.trace.re
      let A' : Matrix ι ι ℂ := ((a⁻¹ : ℝ) : ℂ) • A
      let B' : Matrix ι ι ℂ := ((b⁻¹ : ℝ) : ℂ) • B
      have hA'_psd : A'.PosSemidef := hA.smul (Complex.zero_le_real.mpr (by positivity))
      have hB'_psd : B'.PosSemidef := hB.smul (Complex.zero_le_real.mpr (by positivity))
      have htrA' : A'.trace.re = 1 := by
        simp only [A', Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact inv_mul_cancel₀ (ne_of_gt htrA_pos)
      have htrB' : B'.trace.re = 1 := by
        simp only [B', Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact inv_mul_cancel₀ (ne_of_gt htrB_pos)
      -- Prove normalized inequality: √c · F_c(A', B') ≤ 1 + (√c - 1) · F(A', B')
      have hnorm_ineq : Real.sqrt c * filteredFidelity c A' B' P ≤
          1 + (Real.sqrt c - 1) * rootFidelity A' B' := by
        rw [alberti_additive hA'_psd hB'_psd]
        have hstep : ∀ Γ : Matrix ι ι ℂ, Γ.PosDef →
            Real.sqrt c * filteredFidelity c A' B' P ≤
              1 + (Real.sqrt c - 1) * ((1 / 2 : ℝ) * (hsInnerRe Γ A' + hsInnerRe Γ⁻¹ B')) := by
          intro Γ hΓ
          let h : ℝ → ℝ := fun x => min (1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c)
            (Real.sqrt c)
          have hh_lo : ∀ x : ℝ, 0 < x → 1 / Real.sqrt c ≤ h x := fun x hx => by
            dsimp only [h]
            refine le_min ?_ ?_
            · have : 0 ≤ (Real.sqrt c - 1) * x / Real.sqrt c := by positivity
              linarith
            · rw [div_le_iff₀ hsc_pos, Real.mul_self_sqrt (by linarith)]
              exact le_of_lt hc
          have hh_hi : ∀ x : ℝ, h x ≤ Real.sqrt c := fun x => min_le_right _ _
          have hh_le_lin : ∀ x : ℝ, h x ≤ 1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c :=
            fun x => min_le_left _ _
          have hh_inv_le : ∀ x : ℝ, 0 < x →
              (h x)⁻¹ ≤ 1 / Real.sqrt c + (Real.sqrt c - 1) / (Real.sqrt c * x) := fun x hx => by
            have hh_pos : 0 < h x := lt_of_lt_of_le (by positivity) (hh_lo x hx)
            have hlin_pos : 0 < 1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c := by
              positivity
            by_cases hcase : 1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c ≤ Real.sqrt c
            · have heq : h x = 1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c :=
                min_eq_left hcase
              rw [heq, inv_le_comm₀ hlin_pos (by positivity)]
              -- Need: (1/√c + (√c - 1) x / √c) * (1/√c + (√c - 1)/(√c x)) ≥ 1
              rw [inv_le_iff_one_le_mul₀ (by positivity)]
              have hprod : (1 / Real.sqrt c + (Real.sqrt c - 1) * x / Real.sqrt c) *
                    (1 / Real.sqrt c + (Real.sqrt c - 1) / (Real.sqrt c * x)) =
                  1 + (Real.sqrt c - 1) / Real.sqrt c * (x + x⁻¹ - 2) / Real.sqrt c := by
                have hne_c : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
                have hne_x : x ≠ 0 := ne_of_gt hx
                field_simp
                ring
              have hx_ge : 0 ≤ x + x⁻¹ - 2 := by
                have hmul : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
                have : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
                  have hne_x : x ≠ 0 := ne_of_gt hx; field_simp; ring
                rw [this]; positivity
              rw [hprod]
              have : 0 ≤ (Real.sqrt c - 1) / Real.sqrt c * (x + x⁻¹ - 2) / Real.sqrt c := by
                positivity
              linarith
            · have heq : h x = Real.sqrt c := min_eq_right (le_of_not_ge hcase)
              rw [heq, inv_eq_one_div]
              have : 0 ≤ (Real.sqrt c - 1) / (Real.sqrt c * x) := by positivity
              linarith
          -- Define H = Uᴴ diag(h(λ_i)) U with decoupled eigenvalues `lam`
          obtain ⟨lam, hlam_eq⟩ : ∃ lam : ι → ℝ, lam = hΓ.isHermitian.eigenvalues := ⟨_, rfl⟩
          have hlam_pos : ∀ i : ι, 0 < lam i := fun i => hlam_eq ▸ hΓ.eigenvalues_pos i
          let U := (star hΓ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
          have hU : U ∈ unitaryGroup ι ℂ := (star hΓ.isHermitian.eigenvectorUnitary).2
          have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
          have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
          have hD : U * Γ * Uᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
            rw [hlam_eq]; exact hΓ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
          have hΓ_eq : Γ = Uᴴ * Matrix.diagonal (fun i => (lam i : ℂ)) * U := by
            rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul,
              Matrix.mul_assoc, hUinv, Matrix.mul_one]
          have hΓinv_eq : Γ⁻¹ =
              Uᴴ * Matrix.diagonal (fun i => (((lam i)⁻¹ : ℝ) : ℂ)) * U := by
            have hmul : Γ * (Uᴴ * Matrix.diagonal (fun i => (((lam i)⁻¹ : ℝ) : ℂ)) * U) = 1 := by
              rw [hΓ_eq]
              have hassoc : (Uᴴ * Matrix.diagonal (fun i => (lam i : ℂ)) * U) *
                  (Uᴴ * Matrix.diagonal (fun i => (((lam i)⁻¹ : ℝ) : ℂ)) * U) =
                Uᴴ * (Matrix.diagonal (fun i => (lam i : ℂ)) *
                  (U * Uᴴ) * Matrix.diagonal (fun i => (((lam i)⁻¹ : ℝ) : ℂ))) * U := by
                simp only [Matrix.mul_assoc]
              rw [hassoc, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              have h1 : Matrix.diagonal
                  (fun i : ι => (lam i : ℂ) * (((lam i)⁻¹ : ℝ) : ℂ)) = 1 := by
                ext x y; by_cases hxy : x = y
                · subst hxy
                  have hne : lam x ≠ 0 := ne_of_gt (hlam_pos x)
                  simp [hne]
                · simp [hxy]
              rw [h1, Matrix.mul_one, hUinv]
            exact Matrix.inv_eq_right_inv hmul
          let H : Matrix ι ι ℂ := Uᴴ * Matrix.diagonal (fun i => (h (lam i) : ℂ)) * U
          have hH_pd : H.PosDef := by
            have hd_pd : (Matrix.diagonal (fun i : ι => (h (lam i) : ℂ))).PosDef := by
              rw [Matrix.posDef_diagonal_iff]
              intro i
              have hpos := lt_of_lt_of_le (by positivity) (hh_lo _ (hlam_pos i))
              exact Complex.lt_def.mpr ⟨by simpa using hpos, by simp⟩
            have hH_psd : H.PosSemidef := hd_pd.posSemidef.conjTranspose_mul_mul_same U
            refine hH_psd.posDef_iff_isUnit.mpr ?_
            have hUu : IsUnit U := ⟨⟨U, Uᴴ, hUU, hUinv⟩, rfl⟩
            have hUhu : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hUinv, hUU⟩, rfl⟩
            exact (hUhu.mul (hd_pd.posSemidef.posDef_iff_isUnit.mp hd_pd)).mul hUu
          have hHinv_eq : H⁻¹ =
              Uᴴ * Matrix.diagonal (fun i => (((h (lam i))⁻¹ : ℝ) : ℂ)) * U := by
            have hmul : H * (Uᴴ * Matrix.diagonal (fun i => (((h (lam i))⁻¹ : ℝ) : ℂ)) * U) =
                1 := by
              dsimp only [H]
              have hassoc : (Uᴴ * Matrix.diagonal (fun i => (h (lam i) : ℂ)) * U) *
                  (Uᴴ * Matrix.diagonal (fun i => (((h (lam i))⁻¹ : ℝ) : ℂ)) * U) =
                Uᴴ * (Matrix.diagonal (fun i => (h (lam i) : ℂ)) *
                  (U * Uᴴ) * Matrix.diagonal (fun i => (((h (lam i))⁻¹ : ℝ) : ℂ))) * U := by
                simp only [Matrix.mul_assoc]
              rw [hassoc, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              have h1 : Matrix.diagonal
                  (fun i : ι => (h (lam i) : ℂ) * (((h (lam i))⁻¹ : ℝ) : ℂ)) = 1 := by
                ext x y; by_cases hxy : x = y
                · subst hxy
                  have hpos := lt_of_lt_of_le (by positivity) (hh_lo _ (hlam_pos x))
                  have hne : h (lam x) ≠ 0 := ne_of_gt hpos
                  simp [hne]
                · simp [hxy]
              rw [h1, Matrix.mul_one, hUinv]
            exact Matrix.inv_eq_right_inv hmul
          -- Helper: conjugation by U preserves PSD ordering of diagonals
          have hdiag_le : ∀ f g : ι → ℝ, (∀ i, f i ≤ g i) →
              Uᴴ * Matrix.diagonal (fun i => (f i : ℂ)) * U ≤
                Uᴴ * Matrix.diagonal (fun i => (g i : ℂ)) * U := fun f g hfg => by
            rw [Matrix.le_iff]
            have hrew : Uᴴ * Matrix.diagonal (fun i => (g i : ℂ)) * U -
                Uᴴ * Matrix.diagonal (fun i => (f i : ℂ)) * U =
                Uᴴ * Matrix.diagonal (fun i => (((g i - f i : ℝ) : ℂ))) * U := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
            rw [hrew]
            have hd : (Matrix.diagonal (fun i : ι => (((g i - f i : ℝ) : ℂ)))).PosSemidef := by
              rw [Matrix.posSemidef_diagonal_iff]
              intro i; exact Complex.zero_le_real.mpr (by linarith [hfg i])
            exact hd.conjTranspose_mul_mul_same U
          have hsc_one : ∀ r : ℝ, Uᴴ * Matrix.diagonal (fun _ : ι => (r : ℂ)) * U =
              (r : ℂ) • (1 : Matrix ι ι ℂ) := fun r => by
            have hd : Matrix.diagonal (fun _ : ι => (r : ℂ)) = (r : ℂ) • (1 : Matrix ι ι ℂ) := by
              ext x y; by_cases hxy : x = y <;> simp [hxy]
            rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUinv]
          -- Bounds: (1/√c) I ⪯ H ⪯ √c I, so H is feasible for F_c
          have hH_lo : ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ H := by
            rw [← hsc_one (1 / Real.sqrt c)]
            exact hdiag_le _ _ fun i => hh_lo _ (hlam_pos i)
          have hH_hi : H ≤ (Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) := by
            rw [← hsc_one (Real.sqrt c)]
            exact hdiag_le _ _ fun i => hh_hi _
          have hH_filt : ∀ i : κ, H ⊙ P i ≤ (c : ℂ) • H := fun i => by
            have h1 : H ⊙ P i ≤ (Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) := by
              have hdiff := (Matrix.le_iff.mp hH_hi).hadamard (hP i).1
              have hrew : ((Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) - H) ⊙ P i =
                  (Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) - H ⊙ P i := by
                ext x y; by_cases hxy : x = y
                · subst hxy; simp [Matrix.hadamard_apply, (hP i).2 x]
                · simp [Matrix.hadamard_apply, hxy]
              rw [hrew] at hdiff; exact Matrix.le_iff.mpr hdiff
            have h2 : (Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) ≤ (c : ℂ) • H := by
              rw [Matrix.le_iff]
              have hrew : (c : ℂ) • H - (Real.sqrt c : ℂ) • (1 : Matrix ι ι ℂ) =
                  (c : ℂ) • (H - ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
                ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
                  smul_eq_mul]
                by_cases hxy : x = y
                · subst hxy
                  have hcsq : (c : ℂ) * ((1 / Real.sqrt c : ℝ) : ℂ) = (Real.sqrt c : ℂ) := by
                    rw [← Complex.ofReal_mul]
                    congr 1
                    have hne : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
                    rw [mul_one_div, div_eq_iff hne, Real.mul_self_sqrt (by linarith)]
                  simp only [↓reduceIte, mul_one, mul_sub, hcsq]
                · simp [hxy]
              rw [hrew]
              exact (Matrix.le_iff.mp hH_lo).smul (Complex.zero_le_real.mpr (by linarith))
            exact h1.trans h2
          -- Spectral bounds H ⪯ (1/√c) I + ((√c - 1)/√c) Γ and H⁻¹ ⪯ (1/√c) I + ((√c - 1)/√c) Γ⁻¹
          have hH_lin : H ≤ ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ := by
            have hR : ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ =
                Uᴴ * Matrix.diagonal (fun i =>
                  ((1 / Real.sqrt c + (Real.sqrt c - 1) * lam i / Real.sqrt c : ℝ) : ℂ)) * U := by
              rw [← hsc_one (1 / Real.sqrt c), hΓ_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
                ← Matrix.add_mul, ← Matrix.mul_add]
              congr 2; ext x y; by_cases hxy : x = y
              · subst hxy; simp; ring
              · simp [hxy]
            rw [hR]
            exact hdiag_le _ _ fun i => hh_le_lin _
          have hHinv_lin : H⁻¹ ≤ ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ⁻¹ := by
            have hR : ((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ⁻¹ =
                Uᴴ * Matrix.diagonal (fun i =>
                  ((1 / Real.sqrt c + (Real.sqrt c - 1) /
                    (Real.sqrt c * lam i) : ℝ) : ℂ)) * U := by
              rw [← hsc_one (1 / Real.sqrt c), hΓinv_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
                ← Matrix.add_mul, ← Matrix.mul_add]
              congr 2; ext x y; by_cases hxy : x = y
              · subst hxy; simp; ring
              · simp [hxy]
            rw [hR, hHinv_eq]
            exact hdiag_le _ _ fun i => hh_inv_le _ (hlam_pos i)
          have h1 : hsInnerRe H A' ≤
              1 / Real.sqrt c + (Real.sqrt c - 1) / Real.sqrt c * hsInnerRe Γ A' := by
            have hle := hsInnerRe_mono_left hH_lin hA'_psd
            have hexp : hsInnerRe (((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ) A' =
                1 / Real.sqrt c * A'.trace.re +
                  (Real.sqrt c - 1) / Real.sqrt c * hsInnerRe Γ A' := by
              rw [hsInnerRe_def, hsInner_add_left, hsInner_smul_left, hsInner_smul_left]
              simp only [hsInnerRe_def, hsInner_def, Matrix.conjTranspose_one, Matrix.one_mul,
                Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_ofReal,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [hexp, htrA', mul_one] at hle; exact hle
          have h2 : hsInnerRe H⁻¹ B' ≤
              1 / Real.sqrt c + (Real.sqrt c - 1) / Real.sqrt c * hsInnerRe Γ⁻¹ B' := by
            have hle := hsInnerRe_mono_left hHinv_lin hB'_psd
            have hexp : hsInnerRe (((1 / Real.sqrt c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                (((Real.sqrt c - 1) / Real.sqrt c : ℝ) : ℂ) • Γ⁻¹) B' =
                1 / Real.sqrt c * B'.trace.re +
                  (Real.sqrt c - 1) / Real.sqrt c * hsInnerRe Γ⁻¹ B' := by
              rw [hsInnerRe_def, hsInner_add_left, hsInner_smul_left, hsInner_smul_left]
              simp only [hsInnerRe_def, hsInner_def, Matrix.conjTranspose_one, Matrix.one_mul,
                Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_ofReal,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [hexp, htrB', mul_one] at hle; exact hle
          have hFc := filteredFidelity_le_arith_of_posDef hA'_psd hB'_psd hH_pd hH_filt
          have hmul := mul_le_mul_of_nonneg_left (hFc.trans (by linarith :
              (1 / 2 : ℝ) * (hsInnerRe H A' + hsInnerRe H⁻¹ B') ≤
              1 / Real.sqrt c + (Real.sqrt c - 1) / Real.sqrt c *
                ((1 / 2 : ℝ) * (hsInnerRe Γ A' + hsInnerRe Γ⁻¹ B')))) (le_of_lt hsc_pos)
          have hne : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
          have hsimp : Real.sqrt c * (1 / Real.sqrt c + (Real.sqrt c - 1) / Real.sqrt c *
                ((1 / 2 : ℝ) * (hsInnerRe Γ A' + hsInnerRe Γ⁻¹ B'))) =
              1 + (Real.sqrt c - 1) * ((1 / 2 : ℝ) * (hsInnerRe Γ A' + hsInnerRe Γ⁻¹ B')) := by
            field_simp
          linarith
        -- Take infimum over Γ ≻ 0
        have hcoef : 0 ≤ (Real.sqrt c - 1) * (1 / 2 : ℝ) := by positivity
        have hinf : (Real.sqrt c * filteredFidelity c A' B' P - 1) ≤
            ((Real.sqrt c - 1) * (1 / 2 : ℝ)) *
              sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
                v = hsInnerRe Γ A' + hsInnerRe Γ⁻¹ B'} := by
          refine le_mul_sInf hcoef ⟨_, 1, Matrix.PosDef.one, rfl⟩ ?_
          rintro _ ⟨Γ, hΓ, rfl⟩
          linarith [hstep Γ hΓ]
        linarith
      -- Rescale back by √(a b)
      have hA_back : A = (a : ℂ) • A' := by
        dsimp only [A']; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt htrA_pos),
          Complex.ofReal_one, one_smul]
      have hB_back : B = (b : ℂ) • B' := by
        dsimp only [B']; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt htrB_pos),
          Complex.ofReal_one, one_smul]
      have hFc_sc : filteredFidelity c A B P = Real.sqrt (a * b) * filteredFidelity c A' B' P := by
        conv_lhs => rw [hA_back, hB_back]
        exact filteredFidelity_smul (le_of_lt hc) hP (le_of_lt htrA_pos) (le_of_lt htrB_pos)
      have hF_sc : rootFidelity A B = Real.sqrt (a * b) * rootFidelity A' B' := by
        conv_lhs => rw [hA_back, hB_back]
        exact rootFidelity_smul hA'_psd hB'_psd (le_of_lt htrA_pos) (le_of_lt htrB_pos)
      have hmul := mul_le_mul_of_nonneg_left hnorm_ineq (Real.sqrt_nonneg (a * b))
      rw [hFc_sc, hF_sc]
      linarith

end FidelityLowerBound

/-! ### Item (x): Hadamard restriction (`filteredFidelity_hadamard_subIndicator`) -/

section HadamardRestriction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma sum_dite_mem_eq_sum_subtype (S : Set ι) [DecidablePred (· ∈ S)]
    (f : S → ℂ) : (∑ x : ι, if hx : x ∈ S then f ⟨x, hx⟩ else 0) = ∑ a : S, f a := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ S) fun x _ h => by
    by_contra hx; exact h (by simp [hx])]
  symm
  refine Finset.sum_bij (fun (a : S) _ => a.1)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ => by simp [a.2])

/-- Item (x) of `prop:filtered-fidelity-properties` (Hadamard restriction):
For any subset `S ⊆ ι`,
`F_c(A ⊙ J_S, B ⊙ J_S | {P_i}) = F_c(A|_S, B|_S | {P_i|_S})`. -/
theorem filteredFidelity_hadamard_subIndicator {c : ℝ} (hc : 1 ≤ c)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    (S : Set ι) [DecidablePred (· ∈ S)] :
    filteredFidelity c (A ⊙ subIndicator S) (B ⊙ subIndicator S) P =
      filteredFidelity c
        (A.submatrix (Subtype.val : S → ι) Subtype.val)
        (B.submatrix (Subtype.val : S → ι) Subtype.val)
        (fun i => (P i).submatrix (Subtype.val : S → ι) Subtype.val) := by
  let AS : Matrix S S ℂ := A.submatrix (Subtype.val : S → ι) Subtype.val
  let BS : Matrix S S ℂ := B.submatrix (Subtype.val : S → ι) Subtype.val
  let PS : κ → Matrix S S ℂ := fun i => (P i).submatrix (Subtype.val : S → ι) Subtype.val
  have hPS_gram : ∀ i, IsGramMatrix (PS i) := fun i =>
    ⟨(hP i).1.submatrix Subtype.val, fun x => (hP i).2 x.1⟩
  have hhs_sub : ∀ (M X : Matrix ι ι ℂ),
      hsInnerRe M (X ⊙ subIndicator S) =
        hsInnerRe (M.submatrix (Subtype.val : S → ι) Subtype.val)
          (X.submatrix (Subtype.val : S → ι) Subtype.val) := fun M X => by
    rw [hsInnerRe_def]; congr 1
    simp only [hsInner_eq_sum, Matrix.hadamard_apply, subIndicator_apply,
      Matrix.submatrix_apply]
    rw [← sum_dite_mem_eq_sum_subtype S]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceDIte, true_and]
      rw [← sum_dite_mem_eq_sum_subtype S]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S <;> simp [hy]
    · simp [hx]
  refine le_antisymm ?_ ?_
  · -- F_c(A ⊙ J_S, B ⊙ J_S | P) ≤ F_c(A|_S, B|_S | P|_S) via Γ = H ⊕ I_{ι \ S}
    refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hPS_gram, rfl⟩ ?_
    rintro _ ⟨H, hH, hH_filt, rfl⟩
    let Γ : Matrix ι ι ℂ := Matrix.of fun x y =>
      if hx : x ∈ S then if hy : y ∈ S then H ⟨x, hx⟩ ⟨y, hy⟩ else 0
      else if x = y then 1 else 0
    have hΓ_sub : Γ.submatrix (Subtype.val : S → ι) Subtype.val = H := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp [Γ, hx, hy]
    have hΓ_pd : Γ.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by
        ext x y; simp only [Matrix.conjTranspose_apply, Γ, Matrix.of_apply]
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp only [hx, hy, ↓reduceDIte]
          exact congr_fun (congr_fun hH.isHermitian.eq ⟨x, hx⟩) ⟨y, hy⟩
        · have hne : y ≠ x := fun h => hy (h ▸ hx)
          simp [hx, hy, hne]
        · have hne : x ≠ y := fun h => hx (h ▸ hy)
          simp [hx, hy, hne]
        · by_cases hxy : x = y <;> simp [hx, hy, hxy, eq_comm], fun v hv => ?_⟩
      let vS : S → ℂ := fun x => v x.1
      have hquad : star v ⬝ᵥ (Γ *ᵥ v) =
          star vS ⬝ᵥ (H *ᵥ vS) + ∑ x : ι, if x ∉ S then star (v x) * v x else 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Γ, Matrix.of_apply]
        have hpart : ∑ x : ι, star (v x) * ∑ y : ι,
              (if hx : x ∈ S then if hy : y ∈ S then H ⟨x, hx⟩ ⟨y, hy⟩ else 0
               else if x = y then 1 else 0) * v y =
            (∑ x : ι, if hx : x ∈ S then star (v x) *
              ∑ y : ι, (if hy : y ∈ S then H ⟨x, hx⟩ ⟨y, hy⟩ * v y else 0) else 0) +
            ∑ x : ι, if x ∉ S then star (v x) * v x else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ S
          · simp only [hx, ↓reduceDIte, not_true_eq_false, ↓reduceIte, add_zero]
            congr 1; refine Finset.sum_congr rfl fun y _ => by
              by_cases hy : y ∈ S <;> simp [hy]
          · simp only [hx, ↓reduceDIte, not_false_eq_true, ↓reduceIte, zero_add]
            congr 1
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hpart]; congr 1
        rw [← sum_dite_mem_eq_sum_subtype S]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, vS]; congr 1
          exact sum_dite_mem_eq_sum_subtype S (fun y => H ⟨x, hx⟩ y * v y.1)
        · simp [hx]
      rw [hquad]
      have h1nn : 0 ≤ star vS ⬝ᵥ (H *ᵥ vS) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH.posSemidef).2 vS
      have h2nn : 0 ≤ ∑ x : ι, if x ∉ S then star (v x) * v x else 0 :=
        Finset.sum_nonneg fun x _ => by
          by_cases hx : x ∈ S
          · simp [hx]
          · simp only [hx, not_false_eq_true, ↓reduceIte]; exact star_mul_self_nonneg_complex _
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
      by_cases hmem : x₀ ∈ S
      · have hvS_ne : vS ≠ 0 := fun h0 => hx₀ (congr_fun h0 ⟨x₀, hmem⟩)
        exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hvS_ne)
          h2nn
      · have hpos2 : 0 < ∑ x : ι, if x ∉ S then star (v x) * v x else 0 := by
          have hterm : 0 < if x₀ ∉ S then star (v x₀) * v x₀ else 0 := by
            simp only [hmem, not_false_eq_true, ↓reduceIte]
            exact star_mul_self_pos_complex hx₀
          exact lt_of_lt_of_le hterm
            (Finset.single_le_sum (f := fun x => if x ∉ S then star (v x) * v x else 0)
              (fun x _ => by
                by_cases hx : x ∈ S
                · simp [hx]
                · simp only [hx, not_false_eq_true, ↓reduceIte]
                  exact star_mul_self_nonneg_complex _)
              (Finset.mem_univ x₀))
        exact add_pos_of_nonneg_of_pos h1nn hpos2
    have hΓ_inv_sub : Γ⁻¹.submatrix (Subtype.val : S → ι) Subtype.val = H⁻¹ := by
      let Γinv_cand : Matrix ι ι ℂ := Matrix.of fun x y =>
        if hx : x ∈ S then if hy : y ∈ S then H⁻¹ ⟨x, hx⟩ ⟨y, hy⟩ else 0
        else if x = y then 1 else 0
      have hmul : Γ * Γinv_cand = 1 := by
        have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H
          ((Matrix.isUnit_iff_isUnit_det H).mp (hH.posSemidef.posDef_iff_isUnit.mp hH))
        ext x y
        simp only [Matrix.mul_apply, Γ, Γinv_cand, Matrix.of_apply, Matrix.one_apply]
        by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · have hsum : ∑ z : ι, (if hz : z ∈ S then H ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
                  (if hz : z ∈ S then H⁻¹ ⟨z, hz⟩ ⟨y, hy⟩ else 0) =
                (H * H⁻¹) ⟨x, hx⟩ ⟨y, hy⟩ := by
              rw [Matrix.mul_apply, ← sum_dite_mem_eq_sum_subtype S]
              refine Finset.sum_congr rfl fun z _ => by by_cases hz : z ∈ S <;> simp [hz]
            simp only [hx, ↓reduceDIte]
            have hrew : ∑ z : ι, (if hz : z ∈ S then H ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
                  (if hz : z ∈ S then if hy : y ∈ S then H⁻¹ ⟨z, hz⟩ ⟨y, hy⟩ else 0
                   else if z = y then 1 else 0) =
                ∑ z : ι, (if hz : z ∈ S then H ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
                  (if hz : z ∈ S then H⁻¹ ⟨z, hz⟩ ⟨y, hy⟩ else 0) :=
              Finset.sum_congr rfl fun z _ => by by_cases hz : z ∈ S <;> simp [hz, hy]
            rw [hrew, hsum, hHmul, Matrix.one_apply]
            by_cases hxy : x = y <;> simp [hxy]
          · have hxy : x ≠ y := fun h => hy (h ▸ hx)
            simp only [hx, hy, ↓reduceDIte, hxy, ↓reduceIte]
            exact Finset.sum_eq_zero fun z _ => by by_cases hz : z ∈ S <;> simp [hz]
        · simp only [hx, ↓reduceDIte]
          rw [Finset.sum_eq_single x]
          · simp [hx]
          · intro z _ hzx; simp [Ne.symm hzx]
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hinv_eq : Γ⁻¹ = Γinv_cand := Matrix.inv_eq_right_inv hmul
      rw [hinv_eq]; ext ⟨x, hx⟩ ⟨y, hy⟩; simp [Γinv_cand, hx, hy]
    have hΓ_filt : ∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ := fun i => by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      have hdiff_H : ((c : ℂ) • H - H ⊙ PS i).PosSemidef := Matrix.le_iff.mp (hH_filt i)
      have hcΓ_h : ((c : ℂ) • Γ).IsHermitian :=
        (hΓ_pd.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))).isHermitian
      refine ⟨hcΓ_h.sub (hΓ_pd.isHermitian.hadamard (hP i).1.isHermitian), fun v => ?_⟩
      let vS : S → ℂ := fun x => v x.1
      have hquad : star v ⬝ᵥ (((c : ℂ) • Γ - Γ ⊙ P i) *ᵥ v) =
          star vS ⬝ᵥ (((c : ℂ) • H - H ⊙ PS i) *ᵥ vS) +
          ∑ x : ι, if x ∉ S then (((c - 1 : ℝ) : ℂ)) * (star (v x) * v x) else 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.hadamard_apply, smul_eq_mul, Γ, Matrix.of_apply]
        have hpart : ∑ x : ι, star (v x) * ∑ y : ι,
              ((c : ℂ) * (if hx : x ∈ S then if hy : y ∈ S then H ⟨x, hx⟩ ⟨y, hy⟩ else 0
                else if x = y then 1 else 0) -
              (if hx : x ∈ S then if hy : y ∈ S then H ⟨x, hx⟩ ⟨y, hy⟩ else 0
                else if x = y then 1 else 0) * P i x y) * v y =
            (∑ x : ι, if hx : x ∈ S then star (v x) *
              ∑ y : ι, (if hy : y ∈ S then
                ((c : ℂ) * H ⟨x, hx⟩ ⟨y, hy⟩ - H ⟨x, hx⟩ ⟨y, hy⟩ * P i x y) * v y else 0)
              else 0) +
            ∑ x : ι, if x ∉ S then (((c - 1 : ℝ) : ℂ)) * (star (v x) * v x) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ S
          · simp only [hx, ↓reduceDIte, not_true_eq_false, ↓reduceIte, add_zero]
            congr 1; refine Finset.sum_congr rfl fun y _ => by
              by_cases hy : y ∈ S <;> simp [hy]
          · simp only [hx, ↓reduceDIte, not_false_eq_true, ↓reduceIte, zero_add]
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, mul_one, (hP i).2 x]; push_cast; ring
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hpart]; congr 1
        rw [← sum_dite_mem_eq_sum_subtype S]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, vS]; congr 1
          exact sum_dite_mem_eq_sum_subtype S
            (fun y => ((c : ℂ) * H ⟨x, hx⟩ y - H ⟨x, hx⟩ y * PS i ⟨x, hx⟩ y) * v y.1)
        · simp [hx]
      rw [hquad]
      exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_H).2 vS)
        (Finset.sum_nonneg fun x _ => by
          by_cases hx : x ∈ S
          · simp [hx]
          · simp only [hx, not_false_eq_true, ↓reduceIte]
            exact mul_nonneg (Complex.zero_le_real.mpr (by linarith))
              (star_mul_self_nonneg_complex _))
    have hA_eq : hsInnerRe Γ (A ⊙ subIndicator S) = hsInnerRe H AS := by
      rw [hhs_sub Γ A, hΓ_sub]
    have hB_eq : hsInnerRe Γ⁻¹ (B ⊙ subIndicator S) = hsInnerRe H⁻¹ BS := by
      rw [hhs_sub Γ⁻¹ B, hΓ_inv_sub]
    simpa [hA_eq, hB_eq] using
      filteredFidelity_le_of_posDef (A := A ⊙ subIndicator S) (B := B ⊙ subIndicator S)
        hΓ_pd hΓ_filt
  · -- F_c(A|_S, B|_S | P|_S) ≤ F_c(A ⊙ J_S, B ⊙ J_S | P) via principal submatrix restriction
    refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
    let ΓS : Matrix S S ℂ := Γ.submatrix Subtype.val Subtype.val
    have hΓS_pd : ΓS.PosDef := hΓ.submatrix Subtype.val_injective
    have hΓS_filt : ∀ i : κ, ΓS ⊙ PS i ≤ (c : ℂ) • ΓS := fun i => by
      rw [Matrix.le_iff]
      have hsub : ((c : ℂ) • Γ - Γ ⊙ P i).submatrix (Subtype.val : S → ι) Subtype.val =
          (c : ℂ) • ΓS - ΓS ⊙ PS i := by
        ext x y; simp [ΓS, PS, Matrix.hadamard_apply]
      rw [← hsub]
      exact (Matrix.le_iff.mp (hfilt i)).submatrix Subtype.val
    have hinv_le : ΓS⁻¹ ≤ Γ⁻¹.submatrix Subtype.val Subtype.val :=
      principalSubmatrix_inv_le_inv_principalSubmatrix hΓ S
    have hBS_psd : BS.PosSemidef := hB.submatrix Subtype.val
    have hA_eq : hsInnerRe Γ (A ⊙ subIndicator S) = hsInnerRe ΓS AS := hhs_sub Γ A
    have hB_le : hsInnerRe ΓS⁻¹ BS ≤ hsInnerRe Γ⁻¹ (B ⊙ subIndicator S) := by
      rw [hhs_sub Γ⁻¹ B]
      exact hsInnerRe_mono_left hinv_le hBS_psd
    have hA_nn : 0 ≤ hsInnerRe ΓS AS :=
      hsInnerRe_nonneg_of_posSemidef hΓS_pd.posSemidef (hA.submatrix Subtype.val)
    refine (filteredFidelity_le_of_posDef hΓS_pd hΓS_filt).trans ?_
    rw [hA_eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le hA_nn)

end HadamardRestriction

end

end Papers.arxiv_2610_06835
