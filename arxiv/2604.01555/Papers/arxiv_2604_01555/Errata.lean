module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.PauliAlgebra
public import Papers.arxiv_2604_01555.GroundStateSDP
public import Papers.arxiv_2604_01555.HeisenbergModels
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import Papers.arxiv_2604_01555.MatrixReductions
public import Papers.arxiv_2604_01555.LatticePermSymmetries

/-!
# Formalization Notes and Sharp Repairs for `arXiv:2604.01555v2`
Compiled-source counterexamples and sharp repairs (`ex_article.tex`: Lemma 4.3 `lm1`,
Lemma 4.4 `lm2`, omitted `υ_k` in the proof of Proposition 4.7 `prop4`, and the `i = 2, 3, 4`
block count) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2604_01555
open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Note 1: Lemma 4.3 (`lm1`) over `ℂ^{n×n}` and Sharp Real Repair -/
section Erratum1

/-- `1 × 1` complex counterexample to Lemma 4.3 (`lm1`, `ex_article.tex:433–440`). -/
theorem lm1_complex_counterexample_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    let B : Matrix (Fin 1) (Fin 1) ℂ := !![(-2 * Complex.I : ℂ)]
    A.IsHermitian ∧ Bᴴ = -B ∧ (A + Complex.I • B).PosSemidef ∧
      ¬ (Matrix.fromBlocks A B (-B) A).PosSemidef := by
  dsimp only; let A : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
  let B : Matrix (Fin 1) (Fin 1) ℂ := !![(-2 * Complex.I : ℂ)]
  refine ⟨by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.conjTranspose_apply],
    by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.conjTranspose_apply], ?_, ?_⟩
  · rw [show A + Complex.I • B = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ)) from by
      ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, A, B]; linear_combination -2 * Complex.I_sq]
    exact Matrix.PosSemidef.diagonal fun _ ↦ (by norm_num : (0 : ℂ) ≤ 3)
  · intro hpsd; let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim ![1] ![-Complex.I]
    have hnn := (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    rw [show star v ⬝ᵥ (Matrix.fromBlocks A B (-B) A *ᵥ v) = (-2 : ℂ) from by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v, A, B]
      ring_nf; rw [Complex.I_sq]; norm_num] at hnn; norm_num at hnn

/-- Existential counterexample to Lemma 4.3 (`lm1`) over `ℂ^{n×n}`. -/
theorem exists_lm1_complex_counterexample :
    ∃ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian ∧ Bᴴ = -B ∧
      (A + Complex.I • B).PosSemidef ∧ ¬ (Matrix.fromBlocks A B (-B) A).PosSemidef :=
  ⟨1, !![(1 : ℂ)], !![(-2 * Complex.I : ℂ)], lm1_complex_counterexample_witness⟩

/-- **Sharp repair for Lemma 4.3 (`lm1`):** equivalence holds for real `A, B ∈ ℝ^{n×n}`. -/
theorem lm1_real_repair {n : Type*} [Finite n] {A B : Matrix n n ℝ} (hA : A.IsSymm)
    (hB : Bᵀ = -B) : (A.map ((↑) : ℝ → ℂ) + Complex.I • B.map ((↑) : ℝ → ℂ)).PosSemidef ↔
      (Matrix.fromBlocks A B (-B) A).PosSemidef :=
  posSemidef_add_I_smul_iff_fromBlocks_real hA hB
end Erratum1

/-! ### 2. Note 2: Lemma 4.4 (`lm2`) Off-Diagonal Dimension `n × m` -/
section Erratum2

/-- `1 × 2` valid witness for Lemma 4.4 (`lm2`, `ex_article.tex:451`): `C` has shape `n × m`. -/
theorem lm2_dimension_mismatch_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 0; 0, 2]
    let C : Matrix (Fin 1) (Fin 2) ℂ := !![(1 : ℂ), (Complex.I : ℂ)]
    A.IsHermitian ∧ B.IsHermitian ∧ C ≠ 0 ∧
      ((Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B).PosSemidef ↔
        (Matrix.fromBlocks A C Cᴴ B).PosSemidef) ∧
      (Matrix.fromBlocks A C Cᴴ B).PosSemidef ∧
      (Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B).PosSemidef := by
  dsimp only; let A : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 0; 0, 2]
  let C : Matrix (Fin 1) (Fin 2) ℂ := !![(1 : ℂ), (Complex.I : ℂ)]
  let U : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℂ := Matrix.of fun k : Fin 3 ↦ Sum.elim
    (fun _ : Fin 1 ↦ if k = 2 then (0 : ℂ) else 1) (![![1, I], ![0, 0], ![1, -I]] k)
  have hU : Matrix.fromBlocks A C Cᴴ B = Uᴴ * U := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp only [
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      U, A, B, C, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, star_one, Complex.star_def, conj_I] <;> norm_num
  have hiff := posSemidef_fromBlocks_I_smul_iff A B C
  have hpsd1 : (Matrix.fromBlocks A C Cᴴ B).PosSemidef :=
    hU ▸ Matrix.posSemidef_conjTranspose_mul_self U
  refine ⟨by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.conjTranspose_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
    fun hC ↦ by have h0 := congrArg (fun M ↦ M 0 0) hC; simp at h0,
    hiff, hpsd1, hiff.mpr hpsd1⟩

/-- Rectangular `n ≠ m` existential witness for Lemma 4.4 (`lm2`, `C : Matrix (Fin n) (Fin m) ℂ`).
-/
theorem exists_lm2_rectangular_valid :
    ∃ (n m : ℕ) (_ : n ≠ m) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
      (C : Matrix (Fin n) (Fin m) ℂ), A.IsHermitian ∧ B.IsHermitian ∧ C ≠ 0 ∧
        (Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B).PosSemidef ∧
        (Matrix.fromBlocks A C Cᴴ B).PosSemidef :=
  let ⟨hA, hB, hC, _, h1, h2⟩ := lm2_dimension_mismatch_witness
  ⟨1, 2, by decide, _, _, _, hA, hB, hC, h2, h1⟩

/-- **Sharp repair for Lemma 4.4 (`lm2`):** `C` must have dimensions `n × m` (`Matrix n m ℂ`). -/
theorem lm2_sharp_repair {n m : Type*} [Finite n] [Finite m] (A : Matrix n n ℂ)
    (B : Matrix m m ℂ) (C : Matrix n m ℂ) :
    (Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B).PosSemidef ↔
      (Matrix.fromBlocks A C Cᴴ B).PosSemidef := posSemidef_fromBlocks_I_smul_iff A B C
end Erratum2

/-! ### 3. Note 3: Prop. 4.7 Proof (`ex_article.tex:623`, eq. `(4.27)`) Omitted Translation `υ_k` -/
section Erratum3

/-- Pure state `(|01⟩ - |10⟩)/√2 ⊗ |c⟩` on `SpinConfig 3` (`c : Fin 2`). -/
noncomputable def singletKet3 (c : Fin 2) (σ : SpinConfig 3) : ℂ := if σ 2 = c then
  if σ 0 = 0 ∧ σ 1 = 1 then (Real.sqrt 2 : ℂ)⁻¹ else if σ 0 = 1 ∧ σ 1 = 0 then
    -(Real.sqrt 2 : ℂ)⁻¹ else 0 else 0
theorem singletKet3_def (c : Fin 2) (σ : SpinConfig 3) : singletKet3 c σ = if σ 2 = c then
  if σ 0 = 0 ∧ σ 1 = 1 then (Real.sqrt 2 : ℂ)⁻¹ else if σ 0 = 1 ∧ σ 1 = 0 then
    -(Real.sqrt 2 : ℂ)⁻¹ else 0 else 0 := (rfl)
@[simp, grind =] theorem singletKet3_apply (c a₀ a₁ a₂ : Fin 2) : singletKet3 c ![a₀, a₁, a₂] =
  if a₂ = c then if a₀ = 0 ∧ a₁ = 1 then (Real.sqrt 2 : ℂ)⁻¹ else if a₀ = 1 ∧ a₁ = 0 then
    -(Real.sqrt 2 : ℂ)⁻¹ else 0 else 0 := (rfl)

private lemma sum_sc3 {M : Type*} [AddCommMonoid M] (f : SpinConfig 3 → M) :
    ∑ σ : SpinConfig 3, f σ = ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, f ![a₀, a₁, a₂] :=
  (Fintype.sum_equiv ⟨fun σ ↦ (σ 0, σ 1, σ 2), fun x ↦ ![x.1, x.2.1, x.2.2],
    fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩ _
    (fun x ↦ f ![x.1, x.2.1, x.2.2]) fun σ ↦ congrArg f
      (funext fun i ↦ by fin_cases i <;> rfl).symm).trans (by simp [Fintype.sum_prod_type])
private lemma invSqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [inv_pow, h]; norm_num
private lemma singletKet3_norm_sq (c : Fin 2) : ∑ σ : SpinConfig 3, ‖singletKet3 c σ‖ ^ 2 = 1 := by
  rw [sum_sc3]; fin_cases c <;> (simp [Fin.sum_univ_two]; norm_num)

/-- Mixed 3-site state `|singlet⟩⟨singlet|_{0,1} ⊗ (I / 2)_2` on `PauliAlgebra 3`. -/
noncomputable def singletMixedState3 : PauliAlgebra 3 →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (groundStateFunctional (singletKet3 0) + groundStateFunctional (singletKet3 1))
theorem singletMixedState3_def : singletMixedState3 = (1 / 2 : ℂ) •
    (groundStateFunctional (singletKet3 0) + groundStateFunctional (singletKet3 1)) := (rfl)
@[simp, grind =] theorem singletMixedState3_apply (f : PauliAlgebra 3) : singletMixedState3 f =
    (1 / 2 : ℂ) * (groundStateFunctional (singletKet3 0) f +
      groundStateFunctional (singletKet3 1) f) := by
  rw [singletMixedState3_def, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]

private lemma isState_singletMixedState3 : StarAlgebra.IsState singletMixedState3 := by
  have h0 := isState_groundStateFunctional (singletKet3_norm_sq 0)
  have h1 := isState_groundStateFunctional (singletKet3_norm_sq 1)
  refine (StarAlgebra.isState_iff _).mpr ⟨by simp [h0.map_one, h1.map_one]; norm_num, fun a ↦ ?_⟩
  rw [singletMixedState3_apply]
  exact mul_nonneg (by simp) (add_nonneg (h0.square_nonneg a) (h1.square_nonneg a))

/-- Closed-form Pauli expectation values of `singletMixedState3`. -/
theorem singletMixedState3_pauliMonomial (p : PauliString 3) :
    singletMixedState3 (pauliMonomial p) = if p 2 = none then
      (if p 0 = none ∧ p 1 = none then 1
       else if ∃ a : PauliAxis, p 0 = some a ∧ p 1 = some a then -1 else 0) else 0 := by
  let s01 (a b : Fin 2) : ℂ := if a = 0 ∧ b = 1 then (Real.sqrt 2 : ℂ)⁻¹
    else if a = 1 ∧ b = 0 then -(Real.sqrt 2 : ℂ)⁻¹ else 0
  let M0 := pauliOptionMatrix (p 0); let M1 := pauliOptionMatrix (p 1)
  let S : ℂ := ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
    star (s01 a₀ a₁) * (M0 a₀ b₀ * M1 a₁ b₁) * s01 b₀ b₁
  have hket (c : Fin 2) : groundStateFunctional (singletKet3 c) (pauliMonomial p) =
      pauliOptionMatrix (p 2) c c * S := by
    rw [groundStateFunctional_apply, pauliRep_pauliMonomial, dotProduct, sum_sc3]
    simp_rw [Matrix.mulVec, dotProduct, tensorDiagMatrix_apply, sum_sc3, Fin.prod_univ_three]
    fin_cases c <;> simp [Fin.sum_univ_two, s01, S, M0, M1] <;> ring
  have hpair : S = if p 0 = none ∧ p 1 = none then 1
      else if ∃ a : PauliAxis, p 0 = some a ∧ p 1 = some a then -1 else 0 := by
    rw [show S = (1 / 2 : ℂ) * (M0 0 0 * M1 1 1 - M0 0 1 * M1 1 0 - M0 1 0 * M1 0 1 +
      M0 1 1 * M1 0 0) from by simp [S, s01]; ring_nf; rw [invSqrt2_sq]; ring]
    dsimp [M0, M1]; rcases p 0 with _ | ⟨_ | _ | _⟩ <;> rcases p 1 with _ | ⟨_ | _ | _⟩ <;>
      simp only [pauliOptionMatrix_none, pauliOptionMatrix_some, pauliMatrix_x, pauliMatrix_y,
        pauliMatrix_z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_true, true_and,
        ↓reduceIte, Option.some.injEq, exists_eq_left', reduceCtorEq] <;> norm_num
  rw [singletMixedState3_apply, hket 0, hket 1, ← add_mul, hpair,
    show pauliOptionMatrix (p 2) 0 0 + pauliOptionMatrix (p 2) 1 1 =
      (pauliOptionMatrix (p 2)).trace from by simp [Matrix.trace, Fin.sum_univ_two],
    trace_pauliOptionMatrix]; split_ifs <;> simp

private lemma sm3_lin_eq {F : Type*} [FunLike F (PauliAlgebra 3) (PauliAlgebra 3)]
    [LinearMapClass F ℂ (PauliAlgebra 3) (PauliAlgebra 3)] (T : F)
    (h : ∀ p, singletMixedState3 (T (pauliMonomial p)) = singletMixedState3 (pauliMonomial p))
    (u : PauliAlgebra 3) : singletMixedState3 (T u) = singletMixedState3 u := by
  conv_lhs => rw [eq_sum_pauliCoeff u]
  conv_rhs => rw [eq_sum_pauliCoeff u]
  simp only [map_sum, map_smul, smul_eq_mul, h]

private lemma sm3_signFlip (s : PauliAxis → ℤˣ) (φ : PauliAlgebra 3 ≃⋆ₐ[ℂ] PauliAlgebra 3)
    (hφ : ∀ p, φ (pauliMonomial p) = ((stringSign s p : ℤ) : ℂ) • pauliMonomial p) :
    ∀ u, singletMixedState3 (φ u) = singletMixedState3 u := sm3_lin_eq φ fun p ↦ by
  have hs (a : PauliAxis) : s a * s a = 1 := by
    rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
  rw [hφ, map_smul, smul_eq_mul, singletMixedState3_pauliMonomial]; split_ifs with h2 h01 ha
  · simp [show p = fun _ ↦ none from funext fun i ↦ by
      fin_cases i <;> [exact h01.1; exact h01.2; exact h2], stringSign_def]
  · rcases ha with ⟨a, h0, h1⟩; simp [stringSign_def, Fin.prod_univ_three, h0, h1, h2, hs a]
  all_goals simp

/-- Literal Prop. 4.7 proof formula (`ex_article.tex:623`, eq. `(4.27)`) omitting `υ_k`. -/
noncomputable def literalTransAvg {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) : PauliAlgebra L →ₗ[ℂ] ℂ :=
  (1 / (L : ℂ)) • ∑ _ : Fin L, ℓ
theorem literalTransAvg_def {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    literalTransAvg ℓ = (1 / (L : ℂ)) • ∑ _ : Fin L, ℓ := (rfl)
@[simp, grind =] theorem literalTransAvg_apply {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ)
    (u : PauliAlgebra L) : literalTransAvg ℓ u = (1 / (L : ℂ)) * ∑ _ : Fin L, ℓ u := by
  simp [literalTransAvg_def]
/-- Under `NeZero L`, the literal Prop. 4.7 proof formula reduces identically to `ℓ`. -/
theorem literalTransAvg_eq_self {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ)
    (u : PauliAlgebra L) : literalTransAvg ℓ u = ℓ u := by
  rw [literalTransAvg_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)), one_mul]

/-- **Counterexample to literal Prop. 4.7 proof formula (`ex_article.tex:623`, eq. `(4.27)`):**
on `L = 3, d = 1`, `singletMixedState3` is a moment-feasible state invariant under
`s_{xy}, s_{yz}, s_{zx}, t_a`, `conjPauliMap`, and `S_3`, yet `literalTransAvg ℓ = ℓ` fails
translation invariance. -/
theorem exists_eq_4_15_literal_counterexample :
    ∃ ℓ : PauliAlgebra 3 →ₗ[ℂ] ℂ,
      StarAlgebra.IsState ℓ ∧ IsMomentFeasible 3 1 ℓ ∧ ℓ (heisenberg1D 3) = (-3 / 4 : ℂ) ∧
      (∀ u, ℓ (signFlipXY 3 u) = ℓ u) ∧ (∀ u, ℓ (signFlipYZ 3 u) = ℓ u) ∧
      (∀ u, ℓ (signFlipZX 3 u) = ℓ u) ∧ (∀ a u, ℓ (hamSignFlip a u) = ℓ u) ∧
      (∀ u, ℓ (conjPauliMap 3 u) = star (ℓ u)) ∧
      (∀ p, ℓ (conjPauliMap 3 (pauliMonomial p)) = ℓ (pauliMonomial p)) ∧
      (∀ τ u, ℓ (permLinEquiv τ u) = ℓ u) ∧ (∀ u, literalTransAvg ℓ u = ℓ u) ∧
      literalTransAvg ℓ (trans1D 1 (sigma 0 .z * sigma 1 .z)) ≠
        literalTransAvg ℓ (sigma 0 .z * sigma 1 .z) := by
  refine ⟨singletMixedState3, isState_singletMixedState3,
    isMomentFeasible_of_isState isState_singletMixedState3, ?_,
    sm3_signFlip sXY (signFlipXY 3) fun p ↦ (signFlipXY_pauliMonomial p).trans
      (by rw [modelSignSig_def]),
    sm3_signFlip sYZ (signFlipYZ 3) fun p ↦ (signFlipYZ_pauliMonomial p).trans
      (by rw [modelSignSig_def]),
    sm3_signFlip sZX (signFlipZX 3) fun p ↦ (signFlipZX_pauliMonomial p).trans
      (by rw [modelSignSig_def]),
    ?_, fun u ↦ by rw [conjPauliMap_apply]; exact isState_singletMixedState3.map_star u,
    fun p ↦ by rw [conjPauliMap_apply, star_pauliMonomial], ?_,
    literalTransAvg_eq_self singletMixedState3, ?_⟩
  · have hpair (i : Fin 3) (a : PauliAxis) :
        singletMixedState3 (sigma i a * sigma (i + 1) a) = if i = 0 then -1 else 0 := by
      rw [sigma_mul_sigma_of_ne (fun h ↦ by have := sub_eq_zero.mpr h.symm; simp at this),
        singletMixedState3_pauliMonomial]; fin_cases i <;> simp
    rw [heisenberg1D_def, map_smul, map_sum]; simp_rw [map_sum, hpair, Finset.sum_const,
      Finset.card_univ, card_pauliAxis, nsmul_eq_mul, Fin.sum_univ_three]; norm_num
  · intro a; refine sm3_lin_eq (hamSignFlip a) fun p ↦ ?_
    have hcnt : axisCount a p = (if p 0 = some a then 1 else 0) +
        (if p 1 = some a then 1 else 0) + (if p 2 = some a then 1 else 0) := by
      rw [axisCount_def, Finset.card_filter, Fin.sum_univ_three, add_assoc]
    rw [hamSignFlip_pauliMonomial, map_smul, smul_eq_mul, singletMixedState3_pauliMonomial]
    split_ifs with h2 h01 hb
    · simp [hcnt, h01.1, h01.2, h2]
    · rcases hb with ⟨b, h0, h1⟩; by_cases hba : b = a <;> simp [hcnt, h0, h1, h2, hba]
    all_goals simp
  · intro τ; refine sm3_lin_eq (permLinEquiv τ) fun p ↦ ?_
    have hex : (∃ a : PauliAxis, (p 0).map τ = some a ∧ (p 1).map τ = some a) ↔
        ∃ a : PauliAxis, p 0 = some a ∧ p 1 = some a := by
      simp only [Option.map_eq_some_iff]
      exact ⟨fun ⟨_, ⟨x₀, hx₀, hx₀t⟩, ⟨x₁, hx₁, hx₁t⟩⟩ ↦
        ⟨x₀, hx₀, (τ.injective (hx₀t.trans hx₁t.symm)) ▸ hx₁⟩,
        fun ⟨a, h0, h1⟩ ↦ ⟨τ a, ⟨a, h0, rfl⟩, ⟨a, h1, rfl⟩⟩⟩
    rw [permLinEquiv_pauliMonomial, singletMixedState3_pauliMonomial,
      singletMixedState3_pauliMonomial]
    simp only [permPauliString_apply, Option.map_eq_none_iff, hex]
  · rw [literalTransAvg_eq_self, literalTransAvg_eq_self, map_mul, trans1D_sigma, trans1D_sigma,
      sigma_mul_sigma_of_ne (by decide : (0 : Fin 3) ≠ 1) .z .z,
      sigma_mul_sigma_of_ne (by decide : (0 + 1 : Fin 3) ≠ 1 + 1) .z .z,
      singletMixedState3_pauliMonomial, singletMixedState3_pauliMonomial]; norm_num

/-- **Sharp repair for Prop. 4.7 proof (`ex_article.tex:623`, eq. `(4.27)`):**
`(1 / L) ∑ k, ℓ (trans1D k u)` preserves states, `IsMomentFeasible L d`, and `heisenberg1D L`,
and is translation-invariant. -/
theorem eq_4_15_sharp_repair {L d : ℕ} [NeZero L] {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible L d ℓ) :
    let ℓtilde : PauliAlgebra L →ₗ[ℂ] ℂ := siteGroupAvg (trans1DPerm (L := L)) ℓ
    (∀ u, ℓtilde u = (1 / (L : ℂ)) * ∑ k : Fin L, ℓ (trans1D k u)) ∧
    (StarAlgebra.IsState ℓ → StarAlgebra.IsState ℓtilde) ∧ IsMomentFeasible L d ℓtilde ∧
    ℓtilde (heisenberg1D L) = ℓ (heisenberg1D L) ∧
    (∀ (k : Fin L) (u : PauliAlgebra L), ℓtilde (trans1D k u) = ℓtilde u) := by
  intro ℓtilde; have hℓ' := isMomentFeasible_iff.mp hℓ
  let e (k : Fin L) : BoundedPauliString L d ≃ BoundedPauliString L d :=
    ⟨fun p ↦ ⟨p.1 ∘ (trans1DPerm k).symm, by rw [pauliStringDeg_comp_equiv]; exact p.2⟩,
     fun p ↦ ⟨p.1 ∘ trans1DPerm k, by
       simpa using (pauliStringDeg_comp_equiv (trans1DPerm k).symm p.1).symm ▸ p.2⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩
  have hM_avg : (pauliMomentMatrix d ℓtilde).PosSemidef := by
    rw [show pauliMomentMatrix d ℓtilde = ((L : ℝ)⁻¹ : ℝ) • ∑ k : Fin L,
        (pauliMomentMatrix d ℓ).submatrix (e k) (e k) from Matrix.ext fun _ _ ↦ by
      simp [ℓtilde, siteGroupAvg_apply, real_smul, Matrix.sum_apply, map_mul,
        sitePermAut_pauliMonomial, e]]
    exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      (Matrix.posSemidef_submatrix_equiv (e k)).mpr hℓ'.1).smul (by positivity)
  have hstar_avg : ∀ u : BoundedPauliString L (2 * d),
      ℓtilde (star (pauliMonomial u.1)) = star (ℓtilde (pauliMonomial u.1)) := fun u ↦ by
    simp only [ℓtilde, siteGroupAvg_apply, star_pauliMonomial, sitePermAut_pauliMonomial,
      Fintype.card_fin, star_mul', star_inv₀, star_natCast, star_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hℓ'.2.1 ⟨u.1 ∘ (trans1DPerm k).symm,
      (pauliStringDeg_comp_equiv (trans1DPerm k) u.1).symm ▸ u.2⟩
    rwa [star_pauliMonomial] at hk
  refine ⟨fun u ↦ by simp [ℓtilde, siteGroupAvg_apply, trans1D_def, one_div],
    fun hs ↦ isState_siteGroupAvg (trans1DPerm (L := L)) hs,
    isMomentFeasible_iff.mpr ⟨hM_avg, hstar_avg, siteGroupAvg_one (trans1DPerm (L := L)) hℓ'.2.2⟩,
    siteGroupAvg_eq_of_fixed _ ℓ (fun k ↦ (trans1D_def k) ▸ trans1D_heisenberg1D L k), fun k u ↦ ?_⟩
  simp only [ℓtilde, siteGroupAvg_apply, ← trans1D_def, ← StarAlgEquiv.mul_apply, ← trans1D_add]
  congr 1; exact Equiv.sum_comp (Equiv.addRight k) fun j ↦ ℓ (trans1D j u)

/-- Repaired `(1 / 3) ∑ k, singletMixedState3 (trans1D k u)` is translation-invariant (`-1/3`).
-/
theorem singletMixedState3_repaired_invariant :
    let ℓtilde := siteGroupAvg (trans1DPerm (L := 3)) singletMixedState3
    (∀ k u, ℓtilde (trans1D k u) = ℓtilde u) ∧
    ℓtilde (sigma 0 .z * sigma 1 .z) = (-1 / 3 : ℂ) ∧
    ℓtilde (trans1D 1 (sigma 0 .z * sigma 1 .z)) = (-1 / 3 : ℂ) := by
  have hrep := eq_4_15_sharp_repair (d := 1)
    (isMomentFeasible_of_isState isState_singletMixedState3)
  have hk (k : Fin 3) :
      singletMixedState3 (sigma (0 + k) .z * sigma (1 + k) .z) = if k = 0 then -1 else 0 := by
    rw [sigma_mul_sigma_of_ne (fun h ↦ absurd (add_right_cancel h) (by decide)),
      singletMixedState3_pauliMonomial]; fin_cases k <;> simp
  have hv : siteGroupAvg (trans1DPerm (L := 3)) singletMixedState3 (sigma 0 .z * sigma 1 .z) =
      (-1 / 3 : ℂ) := by
    rw [hrep.1]; simp_rw [map_mul, trans1D_sigma, hk, Fin.sum_univ_three]; norm_num
  exact ⟨hrep.2.2.2.2, hv, (hrep.2.2.2.2 1 _).trans hv⟩
end Erratum3

/-! ### 4. Erratum 4: Block Count `(|\cB_d^{(i)}| - 1)/L` for `i = 2, 3, 4` -/
section Erratum4

/-- **Sharp repair for `i = 2, 3, 4` (`c ≠ 0`):** for `1 < L`, `1 ∉ B_1^{(i)}` and
`|B_1^{(i)}| = L`, so `L ∣ |B_1^{(i)}|` and `|B_1^{(i)}| / L = 1`, not `(|B_1^{(i)}| - 1)/L = 0`.
-/
theorem block_count_sharp_repair_d_one {L : ℕ} (hL : 1 < L) (c : Fin 4) (hc : c ≠ 0) :
    let _ : NeZero L := ⟨by omega⟩
    (fun _ : Fin L ↦ (none : Option PauliAxis)) ∉ signSubbasis (sparseBasis1D L 1 1) c ∧
    (signSubbasis (sparseBasis1D L 1 1) c).card = L ∧
    L ∣ (signSubbasis (sparseBasis1D L 1 1) c).card ∧
    (signSubbasis (sparseBasis1D L 1 1) c).card / L = 1 ∧
    ¬ (L ∣ ((signSubbasis (sparseBasis1D L 1 1) c).card - 1)) ∧
    ((signSubbasis (sparseBasis1D L 1 1) c).card - 1) / L = 0 := by
  let _ : NeZero L := ⟨by omega⟩
  let z₀ : PauliAxis := if c = 1 then .z else if c = 2 then .x else .y
  have hs (i : Fin L) (s : PauliAxis → ℤˣ) (a₀ : PauliAxis) :
      stringSign s (singlePauliString i a₀) = s a₀ := by
    rw [stringSign_def, Finset.prod_eq_single i (fun k _ hk ↦ by simp [singlePauliString_def, hk])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [singlePauliString_def]
  have hcls_z (i : Fin L) : modelSignClass (singlePauliString i z₀) = c := by
    fin_cases c <;> first | exact absurd rfl hc |
      simp [z₀, modelSignClass_def, hs, sXY_def, sYZ_def]
  have hset : signSubbasis (sparseBasis1D L 1 1) c =
      Finset.univ.image (fun i : Fin L ↦ singlePauliString i z₀) := by
    ext p; rw [mem_signSubbasis, sparseBasis1D_def]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
      Finset.mem_image, true_and, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, Finset.notMem_empty,
      or_false]
    refine ⟨?_, fun ⟨i, hi⟩ ↦
      hi ▸ ⟨⟨1, by omega, i, fun _ ↦ z₀, contigPauliString_one i _⟩, hcls_z i⟩⟩
    rintro ⟨⟨j, hj, i, a, rfl⟩, hcp⟩; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact absurd (by simpa [contigPauliString_zero, modelSignClass_def, stringSign_def]
        using hcp.symm) hc
    · rw [contigPauliString_one] at hcp ⊢; have hcls' := hcp.trans (hcls_z i).symm
      simp only [modelSignClass_def, hs] at hcls'
      have haz : a 0 = z₀ := by
        fin_cases c; · exact absurd rfl hc
        all_goals cases h : a 0 <;> simp_all [z₀, sXY_def, sYZ_def]
      exact ⟨i, by rw [haz]⟩
  have hcard : (signSubbasis (sparseBasis1D L 1 1) c).card = L := by
    rw [hset, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by
      by_contra hne; have hi := congrFun h i₁; simp [singlePauliString_def, hne] at hi]; simp
  refine ⟨fun hm ↦ hc (by simpa [modelSignClass_def, stringSign_def] using
    (mem_signSubbasis.mp hm).2.symm), hcard, by rw [hcard], by rw [hcard, Nat.div_self (by omega)],
    fun hdvd ↦ by rw [hcard] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega,
    by rw [hcard]; exact Nat.div_eq_of_lt (by omega)⟩

/-- **Off-by-one block count counterexample (`ex_article.tex:662`):** for `L = 4, d = 1, r = 1`,
`1 ∉ B_1^{(2)}` (`c = 1 : Fin 4`), `|B_1^{(2)}| = 4`, so `4 ∣ 4` (`4/4 = 1`), whereas `4 ∤ 3`
and `3/4 = 0 ≠ 1`. -/
theorem block_count_off_by_one_counterexample :
    (fun _ : Fin 4 ↦ (none : Option PauliAxis)) ∉ signSubbasis (sparseBasis1D 4 1 1) 1 ∧
    (signSubbasis (sparseBasis1D 4 1 1) 1).card = 4 ∧
    4 ∣ (signSubbasis (sparseBasis1D 4 1 1) 1).card ∧
    (signSubbasis (sparseBasis1D 4 1 1) 1).card / 4 = 1 ∧
    ¬ (4 ∣ ((signSubbasis (sparseBasis1D 4 1 1) 1).card - 1)) ∧
    ((signSubbasis (sparseBasis1D 4 1 1) 1).card - 1) / 4 = 0 :=
  block_count_sharp_repair_d_one (by decide : 1 < 4) 1 (by decide)
end Erratum4

end Papers.arxiv_2604_01555
