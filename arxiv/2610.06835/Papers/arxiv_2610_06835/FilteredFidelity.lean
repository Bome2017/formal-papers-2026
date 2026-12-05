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

public import Papers.arxiv_2610_06835.MatrixAnalysis
public import Papers.arxiv_2610_06835.Fidelity
public import Papers.arxiv_2610_06835.Optimization
public import Papers.arxiv_2610_06835.DistGamma2

/-!
# Section 8.1: Filtered Fidelity — Definition and Primal/Dual Formulations

Formalizes Definition 8.1 and Proposition 8.2 (`prop:equiv-filtered-fidelity`) from Section 8.1:
- `filteredFidelity c A B P`: filtered fidelity `F_c(A, B | {P_i})` restricting Alberti's
  minimization to positive definite `Γ ≻ 0` with `Γ ⊙ P_i ⪯ c Γ`.
- `rootFidelity_mono`: monotonicity of `rootFidelity` in both PSD arguments.
- `equiv_filtered_fidelity` (`prop:equiv-filtered-fidelity`): equivalence with the arithmetic
  primal form and the strong dual maximization form `max_{C, X_i ⪰ 0} F(C, B)` subject to
  `A - C = ∑_i X_i ⊙ (c J - conj(P_i))`, with attainment of the dual maximum via Slater's
  condition (`slater_primal`) and Alberti's theorem (`alberti_additive`).
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

public section

/-! ### Definition and basic bounds -/

/-- For `c ≥ 1` and Gram filters `P_i` (`P_i x x = 1`), the identity `1` is feasible for
`filteredFidelity`. -/
lemma one_feasible_filteredFidelity {ι κ : Type*} [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) (i : κ) :
    (1 : Matrix ι ι ℂ) ⊙ P i ≤ (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff]
  have heq : (c : ℂ) • (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊙ P i =
      (((c - 1 : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp [(hP i).2 x]
    · simp [h]
  rw [heq]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))

section DefAndBasic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Definition 8.1: filtered fidelity
`F_c(A, B | {P_i}) := inf_{Γ ≻ 0, ∀ i, Γ ⊙ P_i ⪯ c Γ} √(⟨Γ, A⟩ ⟨Γ⁻¹, B⟩)`. -/
@[expose] noncomputable def filteredFidelity
    (c : ℝ) (A B : Matrix ι ι ℂ) (P : κ → Matrix ι ι ℂ) : ℝ :=
  sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
    (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
    v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)}

lemma filteredFidelity_def (c : ℝ) (A B : Matrix ι ι ℂ) (P : κ → Matrix ι ι ℂ) :
    filteredFidelity c A B P = sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
      (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
      v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)} := rfl

/-- Monotonicity of `rootFidelity` in both PSD arguments (via Alberti's theorem). -/
lemma rootFidelity_mono {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    rootFidelity A₁ B₁ ≤ rootFidelity A₂ B₂ := by
  rw [alberti_sqrt hA₁ hB₁, alberti_sqrt hA₂ hB₂]
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have h1 : hsInnerRe Γ A₁ ≤ hsInnerRe Γ A₂ := hsInnerRe_mono_right hΓ.posSemidef hA
  have h2 : hsInnerRe Γ⁻¹ B₁ ≤ hsInnerRe Γ⁻¹ B₂ :=
    hsInnerRe_mono_right (posDef_inv hΓ).posSemidef hB
  have ha1 : 0 ≤ hsInnerRe Γ A₁ := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA₁
  have hb1 : 0 ≤ hsInnerRe Γ⁻¹ B₁ :=
    hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB₁
  have hlb : BddBelow {v : ℝ | ∃ Γ' : Matrix ι ι ℂ, Γ'.PosDef ∧
      v = Real.sqrt (hsInnerRe Γ' A₁ * hsInnerRe Γ'⁻¹ B₁)} :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  exact (csInf_le hlb ⟨Γ, hΓ, rfl⟩).trans
    (Real.sqrt_le_sqrt (mul_le_mul h1 h2 hb1 (ha1.trans h1)))

lemma filteredFidelity_bddBelow (c : ℝ) (A B : Matrix ι ι ℂ) (P : κ → Matrix ι ι ℂ) :
    BddBelow {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
      (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
      v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)} :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩

lemma filteredFidelity_nonneg {c : ℝ} (hc : 1 ≤ c) (A B : Matrix ι ι ℂ)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    0 ≤ filteredFidelity c A B P :=
  le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩
    (by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _)

lemma filteredFidelity_le_of_posDef {c : ℝ} {A B Γ : Matrix ι ι ℂ} {P : κ → Matrix ι ι ℂ}
    (hΓ : Γ.PosDef) (hfilt : ∀ i, Γ ⊙ P i ≤ (c : ℂ) • Γ) :
    filteredFidelity c A B P ≤ Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) :=
  csInf_le (filteredFidelity_bddBelow c A B P) ⟨Γ, hΓ, hfilt, rfl⟩

lemma filteredFidelity_le_arith_of_posDef {c : ℝ} {A B Γ : Matrix ι ι ℂ} {P : κ → Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hΓ : Γ.PosDef)
    (hfilt : ∀ i, Γ ⊙ P i ≤ (c : ℂ) • Γ) :
    filteredFidelity c A B P ≤ (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B) := by
  have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
  have hb : 0 ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
  refine (filteredFidelity_le_of_posDef hΓ hfilt).trans ?_
  have hsq : Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) ^ 2 ≤
      ((1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    nlinarith [sq_nonneg (hsInnerRe Γ A - hsInnerRe Γ⁻¹ B)]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq

lemma rootFidelity_le_filteredFidelity {c : ℝ} (hc : 1 ≤ c)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    rootFidelity A B ≤ filteredFidelity c A B P := by
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, _, rfl⟩
  exact (rootFidelity_le_alberti hA hB hΓ).1

lemma filteredFidelity_le_sqrt_trace {c : ℝ} (hc : 1 ≤ c)
    {A B : Matrix ι ι ℂ} {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    filteredFidelity c A B P ≤ Real.sqrt (A.trace.re * B.trace.re) := by
  have h := filteredFidelity_le_of_posDef (c := c) (A := A) (B := B) Matrix.PosDef.one
    (one_feasible_filteredFidelity hc hP)
  have h1inv : (1 : Matrix ι ι ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have h1A : hsInnerRe (1 : Matrix ι ι ℂ) A = A.trace.re := by
    simp [hsInnerRe_def, hsInner_def]
  have h1B : hsInnerRe (1 : Matrix ι ι ℂ) B = B.trace.re := by
    simp [hsInnerRe_def, hsInner_def]
  rw [h1inv, h1A, h1B] at h
  exact h

/-- Weak duality: any dual feasible `(C, X)` satisfies `F(C, B) ≤ F_c(A, B | {P_i})`. -/
lemma filteredFidelity_dual_le [Fintype κ] {c : ℝ} (hc : 1 ≤ c)
    {A B C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hB : B.PosSemidef)
    {P X : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i))
    (hX : ∀ i, (X i).PosSemidef)
    (hEq : A - C = ∑ i : κ, X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))) :
    rootFidelity C B ≤ filteredFidelity c A B P := by
  refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc hP, rfl⟩ ?_
  rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
  have hCA : hsInnerRe Γ C ≤ hsInnerRe Γ A := by
    have hdiff : hsInnerRe Γ A - hsInnerRe Γ C =
        ∑ i : κ, hsInnerRe (Γ ⊙ ((c : ℂ) • allOnes ι - P i)) (X i) := by
      have h1 : hsInnerRe Γ A - hsInnerRe Γ C = hsInnerRe Γ (A - C) := by
        simp [hsInnerRe_def, hsInner_sub_right]
      rw [h1, hEq, hsInnerRe_def]
      have hsum_in : hsInner Γ (∑ i : κ, X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))) =
          ∑ i : κ, hsInner Γ (X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))) := by
        simp only [hsInner_def, Matrix.mul_sum, Matrix.trace_sum]
      rw [hsum_in, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hhad : hsInner Γ (X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))) =
          hsInner (Γ ⊙ ((c : ℂ) • allOnes ι - P i)) (X i) := by
        simp only [hsInner_eq_sum, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply,
          allOnes_apply, smul_eq_mul, mul_one, matConj_apply, star_mul', star_sub]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hcstar : star (c : ℂ) = (c : ℂ) := by simp
        rw [hcstar]; ring
      rw [hhad]; rfl
    have hnn : 0 ≤ ∑ i : κ, hsInnerRe (Γ ⊙ ((c : ℂ) • allOnes ι - P i)) (X i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hpsd : (Γ ⊙ ((c : ℂ) • allOnes ι - P i)).PosSemidef := by
        have hrew : Γ ⊙ ((c : ℂ) • allOnes ι - P i) = (c : ℂ) • Γ - Γ ⊙ P i := by
          ext x y; simp [Matrix.hadamard_apply, allOnes_apply]; ring
        rw [hrew]
        exact Matrix.le_iff.mp (hfilt i)
      exact hsInnerRe_nonneg_of_posSemidef hpsd (hX i)
    linarith
  have hB_nn : 0 ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
  exact (rootFidelity_le_alberti hC hB hΓ).1.trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hCA hB_nn))

end DefAndBasic

/-! ### Block-matrix helpers for the Schur-complement SDP -/

section SchurHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma star_mul_self_nonneg_complex (z : ℂ) : 0 ≤ star z * z := by
  have heq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [heq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

lemma star_mul_self_pos_complex {z : ℂ} (hz : z ≠ 0) : 0 < star z * z := by
  have heq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [heq]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  exact Complex.lt_def.mpr ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]; rfl⟩

/-- For `Γ ≻ 0`, the block matrix `[[Γ, I], [I, Γ⁻¹]]` is positive semidefinite. -/
lemma fromBlocks_posDef_inv_posSemidef {Γ : Matrix ι ι ℂ} (hΓ : Γ.PosDef) :
    (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) Γ⁻¹).PosSemidef := by
  have h1 : (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)ᴴ Γ⁻¹).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_schur hΓ (posDef_inv hΓ).isHermitian]
    simp [Matrix.PosSemidef.zero]
  simpa only [conjTranspose_one] using h1

/-- If `[[Γ, I], [I, H]] ⪰ 0`, then `Γ ≻ 0` and `Γ⁻¹ ⪯ H`. -/
lemma schur_posDef_and_inv_le {Γ H : Matrix ι ι ℂ}
    (hM : (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) H).PosSemidef) :
    Γ.PosDef ∧ Γ⁻¹ ≤ H := by
  have hΓ_psd : Γ.PosSemidef := by
    have hsub : (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) H).submatrix
        Sum.inl Sum.inl = Γ := by ext x y; rfl
    rw [← hsub]; exact hM.submatrix Sum.inl
  have hH_psd : H.PosSemidef := by
    have hsub : (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) H).submatrix
        Sum.inr Sum.inr = H := by ext x y; rfl
    rw [← hsub]; exact hM.submatrix Sum.inr
  have hquad_elim : ∀ u v : ι → ℂ,
      0 ≤ star u ⬝ᵥ (Γ *ᵥ u) + star u ⬝ᵥ v + star v ⬝ᵥ u + star v ⬝ᵥ (H *ᵥ v) := by
    intro u v
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Sum.elim u v)
    have hcalc : star (Sum.elim u v) ⬝ᵥ
          (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) H *ᵥ Sum.elim u v) =
        star u ⬝ᵥ (Γ *ᵥ u) + star u ⬝ᵥ v + star v ⬝ᵥ u + star v ⬝ᵥ (H *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have h1 : ∀ x : ι, ∑ y : ι, (if x = y then (1 : ℂ) else 0) * v y = v x := fun x => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∀ x : ι, ∑ y : ι, (if x = y then (1 : ℂ) else 0) * u y = u x := fun x => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h1, h2, mul_add, Finset.sum_add_distrib]
      ring
    rwa [hcalc] at h0
  have hΓ_pd : Γ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΓ_psd.isHermitian, fun u hu => ?_⟩
    have hnn : 0 ≤ star u ⬝ᵥ (Γ *ᵥ u) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ_psd).2 u
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hnorm_pos : 0 < (star u ⬝ᵥ u).re := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
      simp only [Pi.zero_apply] at hi₀
      have hterm : ∀ j, (star (u j) * u j).re = ‖u j‖ ^ 2 := fun j => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, hterm]
      have hpos₀ : 0 < ‖u i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
      exact lt_of_lt_of_le hpos₀
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i₀))
    let t : ℝ := ((star u ⬝ᵥ (H *ᵥ u)).re + 1) / (2 * (star u ⬝ᵥ u).re)
    have hq := hquad_elim ((t : ℂ) • u) (-u)
    have hq_re : 0 ≤ (star ((t : ℂ) • u) ⬝ᵥ (Γ *ᵥ ((t : ℂ) • u)) +
        star ((t : ℂ) • u) ⬝ᵥ (-u) + star (-u) ⬝ᵥ ((t : ℂ) • u) +
        star (-u) ⬝ᵥ (H *ᵥ (-u))).re := (Complex.nonneg_iff.mp hq).1
    have h1 : star ((t : ℂ) • u) ⬝ᵥ (Γ *ᵥ ((t : ℂ) • u)) = 0 := by
      rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        ← hzero, smul_zero, smul_zero]
    have h2 : star ((t : ℂ) • u) ⬝ᵥ (-u) + star (-u) ⬝ᵥ ((t : ℂ) • u) =
        (-2 * (t : ℂ)) * (star u ⬝ᵥ u) := by
      rw [star_smul, star_neg, smul_dotProduct, dotProduct_neg, neg_dotProduct, dotProduct_smul]
      have htstar : star (t : ℂ) = (t : ℂ) := by simp
      simp only [htstar, smul_eq_mul]
      ring
    have h3 : star (-u) ⬝ᵥ (H *ᵥ (-u)) = star u ⬝ᵥ (H *ᵥ u) := by
      simp [Matrix.mulVec_neg]
    rw [h1, zero_add, h2, h3, Complex.add_re] at hq_re
    have h2re : ((-2 * (t : ℂ)) * (star u ⬝ᵥ u)).re = -2 * t * (star u ⬝ᵥ u).re := by
      have : (-2 * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h2re] at hq_re
    have hcancel : -2 * t * (star u ⬝ᵥ u).re = -((star u ⬝ᵥ (H *ᵥ u)).re + 1) := by
      dsimp only [t]
      have hne : (star u ⬝ᵥ u).re ≠ 0 := ne_of_gt hnorm_pos
      field_simp
    linarith
  have hinv_le : Γ⁻¹ ≤ H := by
    have hM' : (Matrix.fromBlocks Γ (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)ᴴ H).PosSemidef := by
      simpa only [conjTranspose_one] using hM
    have hschur := (posSemidef_fromBlocks_iff_schur hΓ_pd hH_psd.isHermitian).mp hM'
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hschur
    exact Matrix.le_iff.mpr hschur
  exact ⟨hΓ_pd, hinv_le⟩

end SchurHelpers

/-! ### Proposition 8.2 (`prop:equiv-filtered-fidelity`) -/

section EquivFilteredFidelity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Proposition 8.2 (`prop:equiv-filtered-fidelity`):
For `c > 1`, Gram matrices `{P_i}` with `P_i ⊙ I = I`, and `A, B ⪰ 0`,
1. Arithmetic form:
   `F_c(A, B | {P_i}) = inf_{Γ ≻ 0, Γ ⊙ P_i ⪯ c Γ} (1/2)(⟨Γ, A⟩ + ⟨Γ⁻¹, B⟩)`.
2. Dual maximization form with attainment:
   `F_c(A, B | {P_i}) = max_{C, X_i ⪰ 0, A - C = ∑_i X_i ⊙ (c J - conj(P_i))} F(C, B)`. -/
theorem equiv_filtered_fidelity {c : ℝ} (hc : 1 < c)
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, IsGramMatrix (P i)) :
    let arithSet : Set ℝ :=
      {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
        (∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ) ∧
        v = (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B)}
    let dualSet : Set ℝ :=
      {v : ℝ | ∃ (C : Matrix ι ι ℂ) (X : κ → Matrix ι ι ℂ),
        C.PosSemidef ∧ (∀ i : κ, (X i).PosSemidef) ∧
        A - C = ∑ i : κ, X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) ∧
        v = rootFidelity C B}
    filteredFidelity c A B P = sInf arithSet ∧
    filteredFidelity c A B P = sSup dualSet ∧
    ∃ (C : Matrix ι ι ℂ) (X : κ → Matrix ι ι ℂ),
      C.PosSemidef ∧ (∀ i : κ, (X i).PosSemidef) ∧
      A - C = ∑ i : κ, X i ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) ∧
      rootFidelity C B = filteredFidelity c A B P := by
  classical
  intro arithSet dualSet
  have hc1 : 1 ≤ c := le_of_lt hc
  have harith_ne : arithSet.Nonempty :=
    ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc1 hP, rfl⟩
  have harith_bdd : BddBelow arithSet := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Γ, hΓ, _, rfl⟩
    have ha := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
    have hb := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
    linarith
  -- Step 1: Geometric form = Arithmetic form
  have hgeom_eq_arith : filteredFidelity c A B P = sInf arithSet := by
    refine le_antisymm ?_ ?_
    · refine le_csInf harith_ne ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      exact filteredFidelity_le_arith_of_posDef hA hB hΓ hfilt
    · refine le_csInf ⟨_, 1, Matrix.PosDef.one, one_feasible_filteredFidelity hc1 hP, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      have hscale : ∀ t : ℝ, 0 < t →
          sInf arithSet ≤ (1 / 2 : ℝ) * (t * hsInnerRe Γ A + t⁻¹ * hsInnerRe Γ⁻¹ B) := by
        intro t ht
        let Γt : Matrix ι ι ℂ := (t : ℂ) • Γ
        have ht_c : (0 : ℂ) < (t : ℂ) := Complex.lt_def.mpr ⟨ht, rfl⟩
        have hΓt_pd : Γt.PosDef := hΓ.smul ht_c
        have hΓt_filt : ∀ i : κ, Γt ⊙ P i ≤ (c : ℂ) • Γt := fun i => by
          rw [Matrix.le_iff]
          have hrew : (c : ℂ) • Γt - Γt ⊙ P i = (t : ℂ) • ((c : ℂ) • Γ - Γ ⊙ P i) := by
            ext x y; simp [Γt, Matrix.hadamard_apply]; ring
          rw [hrew]
          exact (Matrix.le_iff.mp (hfilt i)).smul (Complex.zero_le_real.mpr (le_of_lt ht))
        have hΓt_inv : Γt⁻¹ = ((t⁻¹ : ℝ) : ℂ) • Γ⁻¹ := by
          have hunit : IsUnit Γ.det :=
            (Matrix.isUnit_iff_isUnit_det Γ).mp (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)
          have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
          have hprod : Γt * (((t⁻¹ : ℝ) : ℂ) • Γ⁻¹) = 1 := by
            dsimp only [Γt]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv Γ hunit]
            simp [hne]
          exact Matrix.inv_eq_right_inv hprod
        have hA_eq : hsInnerRe Γt A = t * hsInnerRe Γ A := by
          simp only [Γt, hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hB_eq : hsInnerRe Γt⁻¹ B = t⁻¹ * hsInnerRe Γ⁻¹ B := by
          rw [hΓt_inv]
          simp only [hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hmem : (1 / 2 : ℝ) * (t * hsInnerRe Γ A + t⁻¹ * hsInnerRe Γ⁻¹ B) ∈ arithSet :=
          ⟨Γt, hΓt_pd, hΓt_filt, by rw [hA_eq, hB_eq]⟩
        exact csInf_le harith_bdd hmem
      have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
      have hb : 0 ≤ hsInnerRe Γ⁻¹ B :=
        hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
      by_cases ha0 : hsInnerRe Γ A = 0
      · rw [ha0, zero_mul, Real.sqrt_zero]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        let t : ℝ := max 1 (hsInnerRe Γ⁻¹ B / (2 * ε))
        have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1 := hscale t ht
        rw [ha0, mul_zero, zero_add] at h1
        have h2 : (1 / 2 : ℝ) * (t⁻¹ * hsInnerRe Γ⁻¹ B) ≤ ε := by
          have hge : hsInnerRe Γ⁻¹ B / (2 * ε) ≤ t := le_max_right _ _
          have hmul : hsInnerRe Γ⁻¹ B ≤ t * (2 * ε) := (div_le_iff₀ (by linarith)).mp hge
          rw [inv_eq_one_div]
          have : (1 / 2 : ℝ) * (1 / t * hsInnerRe Γ⁻¹ B) = hsInnerRe Γ⁻¹ B / (2 * t) := by ring
          rw [this, div_le_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
      · by_cases hb0 : hsInnerRe Γ⁻¹ B = 0
        · rw [hb0, mul_zero, Real.sqrt_zero]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [zero_add]
          let t : ℝ := 2 * ε / hsInnerRe Γ A
          have ha_pos : 0 < hsInnerRe Γ A := lt_of_le_of_ne ha (Ne.symm ha0)
          have ht : 0 < t := div_pos (by linarith) ha_pos
          have h1 := hscale t ht
          rw [hb0, mul_zero, add_zero] at h1
          have h2 : (1 / 2 : ℝ) * (t * hsInnerRe Γ A) = ε := by
            dsimp only [t]; field_simp
          linarith
        · have ha_pos : 0 < hsInnerRe Γ A := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < hsInnerRe Γ⁻¹ B := lt_of_le_of_ne hb (Ne.symm hb0)
          let t : ℝ := Real.sqrt (hsInnerRe Γ⁻¹ B / hsInnerRe Γ A)
          have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
          have h1 := hscale t ht
          have h2 : (1 / 2 : ℝ) * (t * hsInnerRe Γ A + t⁻¹ * hsInnerRe Γ⁻¹ B) =
              Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) := by
            have ht_eq : t = Real.sqrt (hsInnerRe Γ⁻¹ B) / Real.sqrt (hsInnerRe Γ A) :=
              Real.sqrt_div hb _
            have hsa : Real.sqrt (hsInnerRe Γ A) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
            have hsb : Real.sqrt (hsInnerRe Γ⁻¹ B) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb_pos)
            rw [ht_eq, inv_div, Real.sqrt_mul ha]
            have hsqA : Real.sqrt (hsInnerRe Γ A) * Real.sqrt (hsInnerRe Γ A) = hsInnerRe Γ A :=
              Real.mul_self_sqrt ha
            have hsqB : Real.sqrt (hsInnerRe Γ⁻¹ B) * Real.sqrt (hsInnerRe Γ⁻¹ B) =
                hsInnerRe Γ⁻¹ B := Real.mul_self_sqrt hb
            field_simp
            nlinarith
          linarith
  -- Step 2: Set up the SDP for slater_primal on ι ⊕ ι and (ι ⊕ ι) ⊕ (κ × ι)
  let A_sdp : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks (((1 / 2 : ℝ) : ℂ) • A) 0 0 (((1 / 2 : ℝ) : ℂ) • B)
  let B_sdp : Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ :=
    Matrix.fromBlocks (Matrix.fromBlocks 0 (-1 : Matrix ι ι ℂ) (-1 : Matrix ι ι ℂ) 0) 0 0 0
  let E_fun : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ → Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ :=
    fun X => Matrix.of fun p q =>
      match p, q with
      | Sum.inl (Sum.inl x), Sum.inl (Sum.inl y) => X (Sum.inl x) (Sum.inl y)
      | Sum.inl (Sum.inr x), Sum.inl (Sum.inr y) => X (Sum.inr x) (Sum.inr y)
      | Sum.inr (i, x), Sum.inr (j, y) =>
        if i = j then X (Sum.inl x) (Sum.inl y) * ((c : ℂ) - P i x y) else 0
      | _, _ => 0
  let E_adj_fun : Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    fun Y => Matrix.of fun p q =>
      match p, q with
      | Sum.inl x, Sum.inl y =>
        Y (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) +
        ∑ i : κ, Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))
      | Sum.inr x, Sum.inr y => Y (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr y))
      | _, _ => 0
  let E : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ →ₗ[ℝ]
      Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ :=
    { toFun := E_fun
      map_add' := fun X₁ X₂ => by
        ext p q
        rcases p with (x | x) | ⟨i, x⟩ <;> rcases q with (y | y) | ⟨j, y⟩ <;>
          simp only [E_fun, Matrix.of_apply, Matrix.add_apply, add_zero]
        by_cases h : i = j <;> simp [h]; ring
      map_smul' := fun r X => by
        ext p q
        rcases p with (x | x) | ⟨i, x⟩ <;> rcases q with (y | y) | ⟨j, y⟩ <;>
          simp only [E_fun, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, RingHom.id_apply,
            mul_zero]
        by_cases h : i = j <;> simp [h]; ring }
  let E_adj : Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ →ₗ[ℝ]
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    { toFun := E_adj_fun
      map_add' := fun Y₁ Y₂ => by
        ext p q
        rcases p with x | x <;> rcases q with y | y <;>
          simp only [E_adj_fun, Matrix.of_apply, Matrix.add_apply, add_zero]
        have hsum : ∑ i : κ, (Y₁ (Sum.inr (i, x)) (Sum.inr (i, y)) +
              Y₂ (Sum.inr (i, x)) (Sum.inr (i, y))) * ((c : ℂ) - star (P i x y)) =
            ∑ i : κ, (Y₁ (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y)) +
              Y₂ (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))) :=
          Finset.sum_congr rfl fun i _ => add_mul _ _ _
        rw [hsum, Finset.sum_add_distrib]; ring
      map_smul' := fun r Y => by
        ext p q
        rcases p with x | x <;> rcases q with y | y <;>
          simp only [E_adj_fun, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul,
            RingHom.id_apply, mul_zero]
        rw [mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring }
  have hA_sdp_herm : A_sdp.IsHermitian := by
    ext (x | x) (y | y) <;> simp only [Matrix.conjTranspose_apply, A_sdp,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, star_zero,
      star_mul']
    · have h1 := congr_fun (congr_fun hA.isHermitian.eq x) y
      simp only [Matrix.conjTranspose_apply] at h1
      have h12 : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1, h12]
    · have h1 := congr_fun (congr_fun hB.isHermitian.eq x) y
      simp only [Matrix.conjTranspose_apply] at h1
      have h12 : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1, h12]
  have hB_sdp_herm : B_sdp.IsHermitian := by
    ext ((x | x) | ⟨i, x⟩) ((y | y) | ⟨j, y⟩) <;>
      simp [B_sdp, Matrix.one_apply, eq_comm]
  have hE_herm : ∀ X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, X.IsHermitian → (E X).IsHermitian :=
      fun X hX => by
    ext p q
    simp only [Matrix.conjTranspose_apply, E, LinearMap.coe_mk, AddHom.coe_mk, E_fun,
      Matrix.of_apply]
    rcases p with (x | x) | ⟨i, x⟩ <;> rcases q with (y | y) | ⟨j, y⟩
    · exact congr_fun (congr_fun hX.eq (Sum.inl x)) (Sum.inl y)
    · simp
    · simp
    · simp
    · exact congr_fun (congr_fun hX.eq (Sum.inr x)) (Sum.inr y)
    · simp
    · simp
    · simp
    · by_cases h : i = j
      · subst h
        have h1 := congr_fun (congr_fun hX.eq (Sum.inl x)) (Sum.inl y)
        have h2 := congr_fun (congr_fun (hP i).1.isHermitian.eq x) y
        simp only [Matrix.conjTranspose_apply] at h1 h2
        simp only [↓reduceIte, star_mul', star_sub]
        have hcstar : star (c : ℂ) = (c : ℂ) := by simp
        rw [hcstar, h1, h2]
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
  have hE_adj_herm : ∀ Y : Matrix ((ι ⊕ ι) ⊕ (κ × ι)) ((ι ⊕ ι) ⊕ (κ × ι)) ℂ,
      Y.IsHermitian → (E_adj Y).IsHermitian := fun Y hY => by
    ext p q
    simp only [Matrix.conjTranspose_apply, E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun,
      Matrix.of_apply]
    rcases p with x | x <;> rcases q with y | y
    · have h1 := congr_fun (congr_fun hY.eq (Sum.inl (Sum.inl x))) (Sum.inl (Sum.inl y))
      simp only [Matrix.conjTranspose_apply] at h1
      simp only [star_add, star_sum, star_mul', star_sub, star_star]
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := congr_fun (congr_fun hY.eq (Sum.inr (i, x))) (Sum.inr (i, y))
      have h3 := congr_fun (congr_fun (hP i).1.isHermitian.eq x) y
      simp only [Matrix.conjTranspose_apply] at h2 h3
      have hcstar : star (c : ℂ) = (c : ℂ) := by simp
      have h3' : P i y x = star (P i x y) := by
        have := congr_arg star h3; simpa using this
      rw [hcstar, h2, h3']
    · simp
    · simp
    · exact congr_fun (congr_fun hY.eq (Sum.inl (Sum.inr x))) (Sum.inl (Sum.inr y))
  have hadj : ∀ X Y, hsInnerRe (E X) Y = hsInnerRe X (E_adj Y) := fun X Y => by
    rw [hsInnerRe_def]
    congr 1
    simp only [hsInner_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, E, E_adj,
      LinearMap.coe_mk, AddHom.coe_mk, E_fun, E_adj_fun, Matrix.of_apply]
    simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_zero]
    have hdiag_i : ∀ i : κ, ∑ x : ι, ∑ j : κ, ∑ y : ι,
          star (if i = j then X (Sum.inl x) (Sum.inl y) * ((c : ℂ) - P i x y) else 0) *
            Y (Sum.inr (i, x)) (Sum.inr (j, y)) =
        ∑ x : ι, ∑ y : ι,
          star (X (Sum.inl x) (Sum.inl y)) *
            (Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))) := fun i => by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hcstar : star (c : ℂ) = (c : ℂ) := by simp
        simp only [↓reduceIte, star_mul', star_sub, hcstar]
        ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hdiag_i]
    have hswap : ∑ i : κ, ∑ x : ι, ∑ y : ι,
          star (X (Sum.inl x) (Sum.inl y)) *
            (Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))) =
        ∑ x : ι, ∑ y : ι, ∑ i : κ,
          star (X (Sum.inl x) (Sum.inl y)) *
            (Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    have hL : (∑ x : ι, ∑ y : ι, star (X (Sum.inl x) (Sum.inl y)) *
          Y (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))) +
        (∑ x : ι, ∑ y : ι, ∑ i : κ, star (X (Sum.inl x) (Sum.inl y)) *
          (Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y)))) =
        ∑ x : ι, ∑ y : ι, star (X (Sum.inl x) (Sum.inl y)) *
          (Y (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) +
          ∑ i : κ, Y (Sum.inr (i, x)) (Sum.inr (i, y)) * ((c : ℂ) - star (P i x y))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by rw [mul_add, Finset.mul_sum]
    rw [add_right_comm, hL]
  -- Step 3: Strict feasibility (Slater condition) at X₀ = 2 • 1
  have hSlater : ∃ X₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, X₀.PosDef ∧ (E X₀ - B_sdp).PosDef := by
    let X₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := ((2 : ℝ) : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    have h2pos : (0 : ℂ) < ((2 : ℝ) : ℂ) := Complex.lt_def.mpr ⟨by norm_num, rfl⟩
    have hX₀_pd : X₀.PosDef := Matrix.PosDef.one.smul h2pos
    refine ⟨X₀, hX₀_pd, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hE_herm X₀ hX₀_pd.isHermitian).sub hB_sdp_herm, fun v hv => ?_⟩
    let u₀ : ι → ℂ := fun x => v (Sum.inl (Sum.inl x))
    let u₁ : ι → ℂ := fun x => v (Sum.inl (Sum.inr x))
    let w : κ × ι → ℂ := fun p => v (Sum.inr p)
    have hmv_inl0 : ∀ x : ι, ((E X₀ - B_sdp) *ᵥ v) (Sum.inl (Sum.inl x)) =
        2 * u₀ x + u₁ x := fun x => by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.sub_apply, E,
        LinearMap.coe_mk, AddHom.coe_mk, E_fun, B_sdp, X₀, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_zero, zero_sub,
        neg_neg, zero_mul, Finset.sum_const_zero, add_zero]
      have ha : ∑ y : ι, (if (Sum.inl x : ι ⊕ ι) = Sum.inl y then ((2 : ℝ) : ℂ) * 1 else 0) *
            u₀ y = 2 * u₀ x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hb : ∑ y : ι, (if x = y then (1 : ℂ) else 0) * u₁ y = u₁ x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrew : (∑ y : ι, ((if (Sum.inl x : ι ⊕ ι) = Sum.inl y then
            ((2 : ℝ) : ℂ) * 1 else 0) * v (Sum.inl (Sum.inl y)))) +
          (∑ y : ι, (if x = y then (1 : ℂ) else 0) * v (Sum.inl (Sum.inr y))) =
          2 * u₀ x + u₁ x := by
        exact congrArg₂ (· + ·) ha hb
      simpa only [u₀, u₁, mul_ite, mul_one, mul_zero] using hrew
    have hmv_inl1 : ∀ x : ι, ((E X₀ - B_sdp) *ᵥ v) (Sum.inl (Sum.inr x)) =
        u₀ x + 2 * u₁ x := fun x => by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.sub_apply, E,
        LinearMap.coe_mk, AddHom.coe_mk, E_fun, B_sdp, X₀, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, sub_zero, zero_sub, neg_neg, zero_mul,
        Finset.sum_const_zero, add_zero]
      have ha : ∑ y : ι, (if x = y then (1 : ℂ) else 0) * u₀ y = u₀ x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hb : ∑ y : ι, (if (Sum.inr x : ι ⊕ ι) = Sum.inr y then ((2 : ℝ) : ℂ) * 1 else 0) *
            u₁ y = 2 * u₁ x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrew : (∑ y : ι, (if x = y then (1 : ℂ) else 0) * v (Sum.inl (Sum.inl y))) +
          (∑ y : ι, ((if (Sum.inr x : ι ⊕ ι) = Sum.inr y then
            ((2 : ℝ) : ℂ) * 1 else 0) * v (Sum.inl (Sum.inr y)))) =
          u₀ x + 2 * u₁ x := by
        exact congrArg₂ (· + ·) ha hb
      simpa only [u₀, u₁, mul_ite, mul_one, mul_zero] using hrew
    have hmv_inr : ∀ p : κ × ι, ((E X₀ - B_sdp) *ᵥ v) (Sum.inr p) =
        ((2 * (c - 1) : ℝ) : ℂ) * w p := fun ⟨i, x⟩ => by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.sub_apply, E,
        LinearMap.coe_mk, AddHom.coe_mk, E_fun, B_sdp, X₀, Matrix.of_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (i, x)]
      · simp only [↓reduceIte, mul_one, (hP i).2 x]
        change ((2 : ℝ) : ℂ) * ((c : ℂ) - 1) * w (i, x) = ((2 * (c - 1) : ℝ) : ℂ) * w (i, x)
        push_cast; ring
      · rintro ⟨j, y⟩ _ hne
        by_cases hij : i = j
        · subst hij
          have hxy : x ≠ y := fun h => hne (by rw [h])
          simp [hxy]
        · simp [hij]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hquad : star v ⬝ᵥ ((E X₀ - B_sdp) *ᵥ v) =
        (∑ x : ι, (star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
          star (u₀ x) * u₀ x + star (u₁ x) * u₁ x)) +
        ∑ p : κ × ι, ((2 * (c - 1) : ℝ) : ℂ) * (star (w p) * w p) := by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Pi.star_apply, hmv_inl0, hmv_inl1, hmv_inr]
      have h12 : (∑ x : ι, star (u₀ x) * (2 * u₀ x + u₁ x)) +
            (∑ x : ι, star (u₁ x) * (u₀ x + 2 * u₁ x)) =
          ∑ x : ι, (star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
            star (u₀ x) * u₀ x + star (u₁ x) * u₁ x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by simp only [star_add]; ring
      change ((∑ x : ι, star (u₀ x) * (2 * u₀ x + u₁ x)) +
          (∑ x : ι, star (u₁ x) * (u₀ x + 2 * u₁ x))) +
          (∑ p : κ × ι, star (w p) * (((2 * (c - 1) : ℝ) : ℂ) * w p)) = _
      rw [h12]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hquad]
    have h2c_nn : (0 : ℂ) ≤ ((2 * (c - 1) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
    have h2c_pos : (0 : ℂ) < ((2 * (c - 1) : ℝ) : ℂ) :=
      Complex.lt_def.mpr ⟨by simp; linarith, by simp⟩
    have hsum1_nn : 0 ≤ ∑ x : ι, (star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
        star (u₀ x) * u₀ x + star (u₁ x) * u₁ x) :=
      Finset.sum_nonneg fun x _ =>
        add_nonneg (add_nonneg (star_mul_self_nonneg_complex _) (star_mul_self_nonneg_complex _))
          (star_mul_self_nonneg_complex _)
    have hsum2_nn : 0 ≤ ∑ p : κ × ι, ((2 * (c - 1) : ℝ) : ℂ) * (star (w p) * w p) :=
      Finset.sum_nonneg fun p _ => mul_nonneg h2c_nn (star_mul_self_nonneg_complex _)
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
    simp only [Pi.zero_apply] at hb
    rcases b with (x₀ | x₀) | p₀
    · have hterm_pos : 0 < star (u₀ x₀ + u₁ x₀) * (u₀ x₀ + u₁ x₀) +
          star (u₀ x₀) * u₀ x₀ + star (u₁ x₀) * u₁ x₀ :=
        add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (star_mul_self_nonneg_complex _)
            (star_mul_self_pos_complex hb))
          (star_mul_self_nonneg_complex _)
      have h1_pos : 0 < ∑ x : ι, (star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
          star (u₀ x) * u₀ x + star (u₁ x) * u₁ x) :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun x => star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
              star (u₀ x) * u₀ x + star (u₁ x) * u₁ x)
            (fun x _ => add_nonneg (add_nonneg (star_mul_self_nonneg_complex _)
              (star_mul_self_nonneg_complex _)) (star_mul_self_nonneg_complex _))
            (Finset.mem_univ x₀))
      exact add_pos_of_pos_of_nonneg h1_pos hsum2_nn
    · have hterm_pos : 0 < star (u₀ x₀ + u₁ x₀) * (u₀ x₀ + u₁ x₀) +
          star (u₀ x₀) * u₀ x₀ + star (u₁ x₀) * u₁ x₀ :=
        add_pos_of_nonneg_of_pos
          (add_nonneg (star_mul_self_nonneg_complex _) (star_mul_self_nonneg_complex _))
          (star_mul_self_pos_complex hb)
      have h1_pos : 0 < ∑ x : ι, (star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
          star (u₀ x) * u₀ x + star (u₁ x) * u₁ x) :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun x => star (u₀ x + u₁ x) * (u₀ x + u₁ x) +
              star (u₀ x) * u₀ x + star (u₁ x) * u₁ x)
            (fun x _ => add_nonneg (add_nonneg (star_mul_self_nonneg_complex _)
              (star_mul_self_nonneg_complex _)) (star_mul_self_nonneg_complex _))
            (Finset.mem_univ x₀))
      exact add_pos_of_pos_of_nonneg h1_pos hsum2_nn
    · have h2_pos : 0 < ∑ p : κ × ι, ((2 * (c - 1) : ℝ) : ℂ) * (star (w p) * w p) :=
        lt_of_lt_of_le (mul_pos h2c_pos (star_mul_self_pos_complex hb))
          (Finset.single_le_sum (f := fun p => ((2 * (c - 1) : ℝ) : ℂ) * (star (w p) * w p))
            (fun p _ => mul_nonneg h2c_nn (star_mul_self_nonneg_complex _))
            (Finset.mem_univ p₀))
      exact add_pos_of_nonneg_of_pos hsum1_nn h2_pos
  -- Step 4: Primal SDP value equals sInf arithSet = filteredFidelity c A B P
  let primalSet : Set ℝ :=
    {v : ℝ | ∃ X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, X.PosSemidef ∧ B_sdp ≤ E X ∧ v = hsInnerRe A_sdp X}
  have hA_sdp_psd : A_sdp.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA_sdp_herm, fun v => ?_⟩
    have hcalc : star v ⬝ᵥ (A_sdp *ᵥ v) =
        (((1 / 2 : ℝ) : ℂ)) * (star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl))) +
        (((1 / 2 : ℝ) : ℂ)) * (star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type, A_sdp,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hcalc]
    have h12 : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
    exact add_nonneg
      (mul_nonneg h12 ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _))
      (mul_nonneg h12 ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 _))
  have hprimal_bdd : BddBelow primalSet :=
    ⟨0, by rintro _ ⟨X, hX, _, rfl⟩; exact hsInnerRe_nonneg_of_posSemidef hA_sdp_psd hX⟩
  have hobj_block : ∀ X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      hsInnerRe A_sdp X = (1 / 2 : ℝ) * (hsInnerRe A (X.submatrix Sum.inl Sum.inl) +
        hsInnerRe B (X.submatrix Sum.inr Sum.inr)) := fun X => by
    have hC : hsInner A_sdp X = (((1 / 2 : ℝ) : ℂ)) * (hsInner A (X.submatrix Sum.inl Sum.inl) +
        hsInner B (X.submatrix Sum.inr Sum.inr)) := by
      simp only [hsInner_eq_sum, Fintype.sum_sum_type, A_sdp, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.submatrix_apply, star_mul',
        Finset.mul_sum, mul_add]
      have h12star : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
      simp_rw [h12star]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsInnerRe_def, hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
    rfl
  have hprimal_eq_arith : sInf primalSet = sInf arithSet := by
    refine le_antisymm ?_ ?_
    · refine le_csInf harith_ne ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      let X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks Γ 0 0 Γ⁻¹
      have hX_psd : X.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext (x | x) (y | y) <;> simp only [Matrix.conjTranspose_apply, X,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero]
          · exact congr_fun (congr_fun hΓ.isHermitian.eq x) y
          · exact congr_fun (congr_fun (posDef_inv hΓ).isHermitian.eq x) y, fun v => ?_⟩
        have hcalc : star v ⬝ᵥ (X *ᵥ v) =
            star (v ∘ Sum.inl) ⬝ᵥ (Γ *ᵥ (v ∘ Sum.inl)) +
            star (v ∘ Sum.inr) ⬝ᵥ (Γ⁻¹ *ᵥ (v ∘ Sum.inr)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type, X,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
            add_zero, zero_add, Function.comp_apply]
        rw [hcalc]
        exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ.posSemidef).2 _)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (posDef_inv hΓ).posSemidef).2 _)
      have hEX : B_sdp ≤ E X := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(hE_herm X hX_psd.isHermitian).sub hB_sdp_herm, fun v => ?_⟩
        let v_top : ι ⊕ ι → ℂ := fun p => v (Sum.inl p)
        let v_i : κ → ι → ℂ := fun i x => v (Sum.inr (i, x))
        have hcalc : star v ⬝ᵥ ((E X - B_sdp) *ᵥ v) =
            star v_top ⬝ᵥ (Matrix.fromBlocks Γ 1 1 Γ⁻¹ *ᵥ v_top) +
            ∑ i : κ, star (v_i i) ⬝ᵥ (((c : ℂ) • Γ - Γ ⊙ P i) *ᵥ v_i i) := by
          rw [dotProduct, Fintype.sum_sum_type]
          congr 1
          · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type,
              Matrix.sub_apply, E, LinearMap.coe_mk, AddHom.coe_mk, E_fun, B_sdp, X,
              Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              Matrix.neg_apply, sub_zero, zero_sub, neg_neg, zero_mul, Finset.sum_const_zero,
              add_zero, v_top]
          · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sum_type,
              Fintype.sum_prod_type, Matrix.sub_apply, E, LinearMap.coe_mk, AddHom.coe_mk, E_fun,
              B_sdp, X, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.smul_apply,
              Matrix.hadamard_apply, smul_eq_mul, sub_zero, zero_mul, Finset.sum_const_zero,
              zero_add, v_i]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
            congr 1
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun y _ => by simp only [↓reduceIte]; ring
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hcalc]
        exact add_nonneg
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (fromBlocks_posDef_inv_posSemidef hΓ)).2 _)
          (Finset.sum_nonneg fun i _ =>
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp (hfilt i))).2 _)
      have hval : hsInnerRe A_sdp X = (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B) := by
        rw [hobj_block X]
        have h1 : X.submatrix Sum.inl Sum.inl = Γ := by ext x y; rfl
        have h2 : X.submatrix Sum.inr Sum.inr = Γ⁻¹ := by ext x y; rfl
        rw [h1, h2, hsInnerRe_symm A Γ, hsInnerRe_symm B Γ⁻¹]
      exact csInf_le hprimal_bdd ⟨X, hX_psd, hEX, hval.symm⟩
    · refine le_csInf ?_ ?_
      · obtain ⟨X₀, hX₀, hEX₀⟩ := hSlater
        exact ⟨_, X₀, hX₀.posSemidef, Matrix.le_iff.mpr hEX₀.posSemidef, rfl⟩
      · rintro _ ⟨X, _, hEX, rfl⟩
        let Γ := X.submatrix Sum.inl Sum.inl
        let H := X.submatrix Sum.inr Sum.inr
        have hEX_psd : (E X - B_sdp).PosSemidef := Matrix.le_iff.mp hEX
        have hM_psd : (Matrix.fromBlocks Γ 1 1 H).PosSemidef := by
          have hsub : (E X - B_sdp).submatrix Sum.inl Sum.inl = Matrix.fromBlocks Γ 1 1 H := by
            ext p q
            rcases p with x | x <;> rcases q with y | y <;>
              simp [E, E_fun, B_sdp, Γ, H]
          rw [← hsub]
          exact hEX_psd.submatrix Sum.inl
        obtain ⟨hΓ_pd, hΓinv_le_H⟩ := schur_posDef_and_inv_le hM_psd
        have hfilt : ∀ i : κ, Γ ⊙ P i ≤ (c : ℂ) • Γ := fun i => by
          rw [Matrix.le_iff]
          have hsub : (E X - B_sdp).submatrix (fun x => Sum.inr (i, x))
              (fun x => Sum.inr (i, x)) = (c : ℂ) • Γ - Γ ⊙ P i := by
            ext x y
            simp [E, E_fun, B_sdp, Γ, Matrix.hadamard_apply]; ring
          rw [← hsub]
          exact hEX_psd.submatrix (fun x => Sum.inr (i, x))
        have hle : (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B) ≤ hsInnerRe A_sdp X := by
          rw [hobj_block X, hsInnerRe_symm A Γ, hsInnerRe_symm B H]
          have hB_le : hsInnerRe Γ⁻¹ B ≤ hsInnerRe H B :=
            hsInnerRe_mono_left hΓinv_le_H hB
          linarith
        exact (csInf_le harith_bdd ⟨Γ, hΓ_pd, hfilt, rfl⟩).trans hle
  -- Step 5: Apply Slater's condition (slater_primal) to obtain dual optimal Y
  obtain ⟨_, Y, hY_psd, hEY_le, hY_eq⟩ :=
    slater_primal hA_sdp_herm hB_sdp_herm E E_adj hE_herm hE_adj_herm hadj hSlater hprimal_bdd
  -- Extract C₀ = 2 Y₀₀, D₀ = 2 Y₁₁, X_i = 2 Y_{i}, C = A - ∑_i X_i ⊙ (c J - matConj (P i))
  let Y₀₀ : Matrix ι ι ℂ := Y.submatrix (fun x => Sum.inl (Sum.inl x))
    (fun x => Sum.inl (Sum.inl x))
  let Y₁₁ : Matrix ι ι ℂ := Y.submatrix (fun x => Sum.inl (Sum.inr x))
    (fun x => Sum.inl (Sum.inr x))
  let Y₀₁ : Matrix ι ι ℂ := Y.submatrix (fun x => Sum.inl (Sum.inl x))
    (fun x => Sum.inl (Sum.inr x))
  let C₀ : Matrix ι ι ℂ := ((2 : ℝ) : ℂ) • Y₀₀
  let D₀ : Matrix ι ι ℂ := ((2 : ℝ) : ℂ) • Y₁₁
  let X_opt : κ → Matrix ι ι ℂ := fun i =>
    ((2 : ℝ) : ℂ) • Y.submatrix (fun x => Sum.inr (i, x)) (fun x => Sum.inr (i, x))
  have h2nn : (0 : ℂ) ≤ ((2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have hC₀_psd : C₀.PosSemidef := (hY_psd.submatrix (fun x => Sum.inl (Sum.inl x))).smul h2nn
  have hD₀_psd : D₀.PosSemidef := (hY_psd.submatrix (fun x => Sum.inl (Sum.inr x))).smul h2nn
  have hX_opt_psd : ∀ i : κ, (X_opt i).PosSemidef := fun i =>
    (hY_psd.submatrix (fun x => Sum.inr (i, x))).smul h2nn
  let C_opt : Matrix ι ι ℂ := A - ∑ i : κ, X_opt i ⊙ ((c : ℂ) • allOnes ι - matConj (P i))
  have hC₀_le_C : C₀ ≤ C_opt := by
    rw [Matrix.le_iff]
    have hsub := (Matrix.le_iff.mp hEY_le).submatrix Sum.inl
    have h2sub : (((2 : ℝ) : ℂ) • ((A_sdp - E_adj Y).submatrix Sum.inl Sum.inl)).PosSemidef :=
      hsub.smul h2nn
    have heq : ((2 : ℝ) : ℂ) • ((A_sdp - E_adj Y).submatrix Sum.inl Sum.inl) = C_opt - C₀ := by
      ext x y
      simp only [C_opt, C₀, Y₀₀, X_opt, A_sdp, E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.of_apply, Matrix.sum_apply, Matrix.hadamard_apply, allOnes_apply, matConj_apply,
        smul_eq_mul, mul_one]
      have hsum : ∑ i : κ, (2 : ℂ) * (Y (Sum.inr (i, x)) (Sum.inr (i, y)) *
            ((c : ℂ) - star (P i x y))) =
          ∑ i : κ, ((2 : ℂ) * Y (Sum.inr (i, x)) (Sum.inr (i, y))) *
            ((c : ℂ) - star (P i x y)) :=
        Finset.sum_congr rfl fun i _ => by ring
      have h1 : (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * A x y) = A x y := by push_cast; ring
      simp only [Complex.ofReal_ofNat]
      rw [mul_sub, h1, mul_add, Finset.mul_sum, hsum]; ring
    rwa [heq] at h2sub
  have hC_opt_psd : C_opt.PosSemidef := by
    have h := hC₀_psd.add (Matrix.le_iff.mp hC₀_le_C)
    simpa [add_sub_cancel] using h
  have hD₀_le_B : D₀ ≤ B := by
    rw [Matrix.le_iff]
    have hsub := (Matrix.le_iff.mp hEY_le).submatrix Sum.inr
    have h2sub : (((2 : ℝ) : ℂ) • ((A_sdp - E_adj Y).submatrix Sum.inr Sum.inr)).PosSemidef :=
      hsub.smul h2nn
    have heq : ((2 : ℝ) : ℂ) • ((A_sdp - E_adj Y).submatrix Sum.inr Sum.inr) = B - D₀ := by
      ext x y
      simp only [D₀, Y₁₁, A_sdp, E_adj, LinearMap.coe_mk, AddHom.coe_mk, E_adj_fun,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, smul_eq_mul]
      push_cast; ring
    rwa [heq] at h2sub
  have hC_opt_eq : A - C_opt = ∑ i : κ, X_opt i ⊙ ((c : ℂ) • allOnes ι - matConj (P i)) := by
    dsimp only [C_opt]; abel
  -- Step 6: Show hsInnerRe B_sdp Y ≤ rootFidelity C₀ D₀ via Alberti's additive formula
  have hB_sdp_Y : hsInnerRe B_sdp Y = -2 * ∑ x : ι, (Y₀₁ x x).re := by
    have hC : hsInner B_sdp Y = -∑ x : ι, (Y₀₁ x x + star (Y₀₁ x x)) := by
      simp only [hsInner_eq_sum, Fintype.sum_sum_type, B_sdp, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
      have h1 : ∑ x : ι, ∑ y : ι, star (-(if x = y then (1 : ℂ) else 0)) *
            Y (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr y)) = -∑ x : ι, Y₀₁ x x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [Y₀₁]
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ x : ι, ∑ y : ι, star (-(if x = y then (1 : ℂ) else 0)) *
            Y (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl y)) = -∑ x : ι, star (Y₀₁ x x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · have hy := congr_fun (congr_fun hY_psd.isHermitian.eq (Sum.inl (Sum.inr x)))
            (Sum.inl (Sum.inl x))
          simp only [Matrix.conjTranspose_apply] at hy
          simp [Y₀₁, ← hy]
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, Finset.sum_add_distrib]; ring
    rw [hsInnerRe_def, hC, Complex.neg_re, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hY_le_fid₀ : hsInnerRe B_sdp Y ≤ rootFidelity C₀ D₀ := by
    rw [alberti_additive hC₀_psd hD₀_psd]
    have h2le : 2 * hsInnerRe B_sdp Y ≤
        sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
          v = hsInnerRe Γ C₀ + hsInnerRe Γ⁻¹ D₀} := by
      refine le_csInf ⟨_, 1, Matrix.PosDef.one, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks Γ 1 1 Γ⁻¹
      have hQ_psd : Q.PosSemidef := fromBlocks_posDef_inv_posSemidef hΓ
      have hYtop_psd : (Y.submatrix Sum.inl Sum.inl).PosSemidef := hY_psd.submatrix Sum.inl
      have hnn : 0 ≤ hsInnerRe Q (Y.submatrix Sum.inl Sum.inl) :=
        hsInnerRe_nonneg_of_posSemidef hQ_psd hYtop_psd
      have hexp : hsInnerRe Q (Y.submatrix Sum.inl Sum.inl) =
          (1 / 2 : ℝ) * (hsInnerRe Γ C₀ + hsInnerRe Γ⁻¹ D₀) - hsInnerRe B_sdp Y := by
        have hC : hsInner Q (Y.submatrix Sum.inl Sum.inl) =
            hsInner Γ Y₀₀ + hsInner Γ⁻¹ Y₁₁ + ∑ x : ι, (Y₀₁ x x + star (Y₀₁ x x)) := by
          simp only [hsInner_eq_sum, Fintype.sum_sum_type, Q, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.submatrix_apply, Matrix.one_apply]
          have h1 : ∑ x : ι, ∑ y : ι, star (if x = y then (1 : ℂ) else 0) *
                Y (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr y)) = ∑ x : ι, Y₀₁ x x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x]
            · simp [Y₀₁]
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have h2 : ∑ x : ι, ∑ y : ι, star (if x = y then (1 : ℂ) else 0) *
                Y (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl y)) = ∑ x : ι, star (Y₀₁ x x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x]
            · have hy := congr_fun (congr_fun hY_psd.isHermitian.eq (Sum.inl (Sum.inr x)))
                (Sum.inl (Sum.inl x))
              simp only [Matrix.conjTranspose_apply] at hy
              simp [Y₀₁, ← hy]
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp only [Finset.sum_add_distrib]
          rw [h1, h2]
          change ((∑ x : ι, ∑ y : ι, star (Γ x y) * Y₀₀ x y) + _) +
            (_ + (∑ x : ι, ∑ y : ι, star (Γ⁻¹ x y) * Y₁₁ x y)) = _
          ring
        have hΓC : hsInnerRe Γ C₀ = 2 * hsInnerRe Γ Y₀₀ := by
          simp only [C₀, hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        have hΓD : hsInnerRe Γ⁻¹ D₀ = 2 * hsInnerRe Γ⁻¹ Y₁₁ := by
          simp only [D₀, hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        rw [hsInnerRe_def, hC, Complex.add_re, Complex.add_re, Complex.re_sum, hΓC, hΓD, hB_sdp_Y]
        have htr : ∑ x : ι, (Y₀₁ x x + star (Y₀₁ x x)).re = 2 * ∑ x : ι, (Y₀₁ x x).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
        rw [htr]; change hsInnerRe Γ Y₀₀ + hsInnerRe Γ⁻¹ Y₁₁ + _ = _; ring
      linarith
    linarith
  -- Step 7: Combine weak duality + monotonicity + attainment
  have hopt_eq : rootFidelity C_opt B = filteredFidelity c A B P := by
    refine le_antisymm
      (filteredFidelity_dual_le hc1 hC_opt_psd hB hP hX_opt_psd hC_opt_eq) ?_
    calc filteredFidelity c A B P
        = sInf arithSet := hgeom_eq_arith
      _ = sInf primalSet := hprimal_eq_arith.symm
      _ = hsInnerRe B_sdp Y := hY_eq.symm
      _ ≤ rootFidelity C₀ D₀ := hY_le_fid₀
      _ ≤ rootFidelity C_opt B := rootFidelity_mono hC₀_psd hC_opt_psd hD₀_psd hB hC₀_le_C hD₀_le_B
  have hdual_eq : filteredFidelity c A B P = sSup dualSet := by
    have hdual_ub : ∀ v ∈ dualSet, v ≤ filteredFidelity c A B P := by
      rintro _ ⟨C, X, hC, hX, hEq, rfl⟩
      exact filteredFidelity_dual_le hc1 hC hB hP hX hEq
    refine le_antisymm ?_ ?_
    · rw [← hopt_eq]
      exact le_csSup ⟨filteredFidelity c A B P, hdual_ub⟩
        ⟨C_opt, X_opt, hC_opt_psd, hX_opt_psd, hC_opt_eq, rfl⟩
    · exact csSup_le ⟨_, C_opt, X_opt, hC_opt_psd, hX_opt_psd, hC_opt_eq, rfl⟩ hdual_ub
  exact ⟨hgeom_eq_arith, hdual_eq, C_opt, X_opt, hC_opt_psd, hX_opt_psd, hC_opt_eq, hopt_eq⟩

end EquivFilteredFidelity

end

end Papers.arxiv_2610_06835
