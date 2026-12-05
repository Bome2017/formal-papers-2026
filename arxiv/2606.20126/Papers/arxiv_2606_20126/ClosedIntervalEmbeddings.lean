module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.ClosedIntervalAgreement

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Order Embeddings of Closed Matrix Intervals (`Theorem \ref{bzgf}`)

Formalization of Section 5, Items 5–6 (`orderembedreal.tex`, lines 1285–1333) of Peter Šemrl's
paper, proved under standard Lean axioms:

* `eq_on_Icc_of_eq_on_openMatrixInterval`: two order embeddings `f, g : [0, I] → S_n` (`n ≥ 2`)
  agreeing on `(0, I)` with `g` continuous on `[0, I]` agree everywhere on `[0, I] \ {0, I}`.
* `theorem_bzgf` (`\ref{bzgf}`): every order embedding `φ : [0, I] → S_n` (`n ≥ 2`) without
  endpoint continuity assumptions satisfies `[0, I] ⊆ U_A` and
  `φ(X) = T (X A + I)⁻¹ X Tᵀ + B` on `[0, I] \ {0, I}` for some `T ∈ GL(n, ℝ)` and
  `A, B ∈ S_n`.

## Main declarations

* `eq_on_Icc_of_eq_on_openMatrixInterval`
* `theorem_bzgf` (`\ref{bzgf}`)

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 5):
* Items 5–6 (`Theorem \ref{bzgf}`, lines 1285–1333): `eq_on_Icc_of_eq_on_openMatrixInterval`,
  `theorem_bzgf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section ClosedIntervalSpectralHelpers

private lemma tendsto_one_div_add_two_zero_c :
    Filter.Tendsto (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) Filter.atTop (nhds 0) := by
  rw [show (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) by
    ext k; push_cast; ring]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)

private lemma scalar_mem_openMatrixInterval_01_c {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • (1 : SymmetricMatrix n) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨by simpa [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm] using
      Matrix.PosDef.one.smul ht0, ?_⟩
  have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (t • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 - t) • 1 := by ext i j; simp; ring
  rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr ht1)

private lemma symm_le_iff_dotProduct_c {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤
        v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq; linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]; linarith [hv v]

private lemma unitVec_dotProduct_self_c {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h := real_inner_self_eq_norm_sq x
  rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct] using h

private noncomputable def specMatrix {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) : SymmetricMatrix n :=
  symmOf
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
      (Matrix.diagonal d))
    (by
      have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
      rw [Matrix.IsHermitian, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        hD.eq]
      simp [Matrix.mul_assoc])

private lemma coe_specMatrix {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) :
    (specMatrix hX d : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
        (Matrix.diagonal d) := rfl

private lemma specMatrix_eigenvalues {n : ℕ} (X : SymmetricMatrix n) :
    specMatrix (symm_isHermitian X) (symm_isHermitian X).eigenvalues = X := by
  apply ext_symm; rw [coe_specMatrix]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ (symm_isHermitian X).eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (symm_isHermitian X).eigenvalues := by
    ext i j; simp
  rw [← hdiag, ← (symm_isHermitian X).spectral_theorem]

private lemma specMatrix_mono {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {d₁ d₂ : Fin n → ℝ} (hd : ∀ i, d₁ i ≤ d₂ i) :
    specMatrix hX d₁ ≤ specMatrix hX d₂ := by
  rw [symm_le_iff, coe_specMatrix, coe_specMatrix, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hdiff : U * Matrix.diagonal d₂ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) -
      U * Matrix.diagonal d₁ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i ↦ d₂ i - d₁ i) * Uᴴ := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiff]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.mpr (hd i)).mul_mul_conjTranspose_same U

private lemma specMatrix_add {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (d₁ d₂ : Fin n → ℝ) :
    specMatrix hX (d₁ + d₂) = specMatrix hX d₁ + specMatrix hX d₂ := by
  apply ext_symm
  rw [coe_add_symm, coe_specMatrix, coe_specMatrix, coe_specMatrix, ← map_add]
  congr 1; exact (Matrix.diagonal_add d₁ d₂).symm

private lemma specMatrix_sub {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (d₁ d₂ : Fin n → ℝ) :
    specMatrix hX (d₁ - d₂) = specMatrix hX d₁ - specMatrix hX d₂ := by
  apply ext_symm
  rw [coe_sub_symm, coe_specMatrix, coe_specMatrix, coe_specMatrix, ← map_sub]
  congr 1; exact (Matrix.diagonal_sub d₁ d₂).symm

private lemma specMatrix_smul {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (c : ℝ) (d : Fin n → ℝ) :
    specMatrix hX (c • d) = c • specMatrix hX d := by
  apply ext_symm
  rw [coe_smul_symm, coe_specMatrix, coe_specMatrix, ← map_smul, Matrix.diagonal_smul]

private lemma specMatrix_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    specMatrix hX (fun _ ↦ 1) = 1 := by
  apply ext_symm; rw [coe_specMatrix, coe_one_symm, Matrix.diagonal_one, map_one]

private lemma specMatrix_posDef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    (specMatrix hX d : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [coe_specMatrix, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hU_inj : Function.Injective (fun v : Fin n → ℝ ↦
      Matrix.vecMul v (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := fun v₁ v₂ hv ↦ by
    have hmul := congr_arg
      (Matrix.vecMul · (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) hv
    dsimp only at hmul
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hX.eigenvectorUnitary.2.2,
      Matrix.vecMul_one, Matrix.vecMul_one] at hmul
  exact (Matrix.posDef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same hU_inj

private lemma specMatrix_mulVec_eigenvectorBasis {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) (j : Fin n) :
    (specMatrix hX d : Matrix (Fin n) (Fin n) ℝ) *ᵥ (hX.eigenvectorBasis j).ofLp =
      d j • (hX.eigenvectorBasis j).ofLp := by
  rw [coe_specMatrix, Unitary.conjStarAlgAut_apply, ← hX.eigenvectorUnitary_mulVec j,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstar : (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, hX.eigenvectorUnitary.2.1, Matrix.one_mulVec]
  have hdiag : Matrix.diagonal d *ᵥ Pi.single j (1 : ℝ) = d j • Pi.single j (1 : ℝ) := by
    ext i; rw [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h <;> simp [h]
  rw [hstar, hdiag, Matrix.mulVec_smul]

private lemma isMatrixDomain_add_const {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hU : IsMatrixDomain U) (C : SymmetricMatrix n) :
    IsMatrixDomain {X : SymmetricMatrix n | X + C ∈ U} := by
  let e := Homeomorph.addRight C
  have hpre : {X : SymmetricMatrix n | X + C ∈ U} = e ⁻¹' U := rfl
  have himg : e ⁻¹' U = e.symm '' U := by
    ext Y; exact ⟨fun h ↦ ⟨e Y, h, e.symm_apply_apply Y⟩,
      fun ⟨Z, hZ, hZY⟩ ↦ by rw [← hZY, Set.mem_preimage, e.apply_symm_apply]; exact hZ⟩
  rw [hpre]; refine ⟨hU.isOpen.preimage e.continuous, ?_⟩
  rw [himg]; exact hU.isConnected.image e.symm e.symm.continuous.continuousOn

private lemma openMatrixInterval_zero_one_isMatrixDomain {n : ℕ} :
    IsMatrixDomain (OpenMatrixInterval (0 : SymmetricMatrix n) 1) := by
  refine ⟨isOpen_openMatrixInterval 0 1, ⟨(1 / 2 : ℝ) • 1,
    scalar_mem_openMatrixInterval_01_c (by norm_num) (by norm_num)⟩, ?_⟩
  have hconv : Convex ℝ (OpenMatrixInterval (0 : SymmetricMatrix n) 1) := by
    intro X hX Y hY a b ha hb hab
    rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff] at hX hY ⊢
    have hpos : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}, M₁.PosDef → M₂.PosDef →
        (a • M₁ + b • M₂).PosDef := fun h₁ h₂ ↦ by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [ha0, hb1] using h₂
      · exact (h₁.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (h₂.posSemidef.smul hb)
    refine ⟨?_, ?_⟩
    · have hmat : ((a • X + b • Y : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          (0 : SymmetricMatrix n) =
          a • ((X : Matrix (Fin n) (Fin n) ℝ) - (0 : SymmetricMatrix n)) +
            b • ((Y : Matrix (Fin n) (Fin n) ℝ) - (0 : SymmetricMatrix n)) := by ext i j; simp
      rw [hmat]; exact hpos hX.1 hY.1
    · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          (a • X + b • Y : SymmetricMatrix n) =
          a • ((1 : Matrix (Fin n) (Fin n) ℝ) - X) +
            b • ((1 : Matrix (Fin n) (Fin n) ℝ) - Y) := by
        have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
            a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • 1 := by
          rw [← add_smul, hab, one_smul]
        conv_lhs => lhs; rw [coe_one_symm, h1]
        ext i j; simp; ring
      rw [hmat]; exact hpos hX.2 hY.2
  exact hconv.isPreconnected

end ClosedIntervalSpectralHelpers

section TheoremBzgf

/-- If two order embeddings `f, g : [0, I] → S_n` (`n ≥ 2`) agree on `(0, I)` and `g` is
continuous on `[0, I]`, then `f(X) = g(X)` for every `X ∈ [0, I] \ {0, I}`. -/
theorem eq_on_Icc_of_eq_on_openMatrixInterval {n : ℕ} (hn : 2 ≤ n)
    {f g : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hf : IsOrderEmbeddingOn (Set.Icc 0 1) f)
    (hg : IsOrderEmbeddingOn (Set.Icc 0 1) g)
    (hg_cont : Continuous g)
    (hagree : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → f Y = g Y)
    {X : Set.Icc (0 : SymmetricMatrix n) 1} (hX0 : X.1 ≠ 0) (hX1 : X.1 ≠ 1) :
    f X = g X := by
  by_cases hlt0 : StrictlyLoewnerLT 0 X.1
  · exact eq_on_Icc_case1 hn hf hg hg_cont hagree hlt0 hX1
  by_cases hlt1 : StrictlyLoewnerLT 0 (1 - X.1)
  · exact eq_on_Icc_case2 hn hf hg hg_cont hagree hlt1 hX0
  classical
  let H := symm_isHermitian X.1
  have hX_pd : (X.1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp X.2.1
  have hEig : ∀ i : Fin n, H.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨hX_pd.eigenvalues_nonneg i, ?_⟩
    have hvdot := unitVec_dotProduct_self_c (H.eigenvectorBasis i)
      (H.eigenvectorBasis.orthonormal.1 i)
    have hq := symm_le_iff_dotProduct_c.mp X.2.2 (H.eigenvectorBasis i).ofLp
    rwa [H.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, coe_one_symm,
      Matrix.one_mulVec, hvdot, mul_one] at hq
  have hex_0 : ∃ i₀ : Fin n, H.eigenvalues i₀ = 0 := by
    by_contra hall; push Not at hall; apply hlt0
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, H.posDef_iff_eigenvalues_pos]
    exact fun i ↦ lt_of_le_of_ne (hEig i).1 (Ne.symm (hall i))
  have hex_1 : ∃ i₁ : Fin n, H.eigenvalues i₁ = 1 := by
    by_contra hall; push Not at hall; apply hlt1
    have h1X : 1 - X.1 = specMatrix H (fun i ↦ 1 - H.eigenvalues i) := by
      calc 1 - X.1 = specMatrix H (fun _ ↦ 1) - specMatrix H H.eigenvalues := by
            rw [specMatrix_one, specMatrix_eigenvalues]
        _ = specMatrix H (fun i ↦ 1 - H.eigenvalues i) := (specMatrix_sub H _ _).symm
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, coe_sub_symm, ← coe_sub_symm, h1X]
    exact specMatrix_posDef H fun i ↦ sub_pos.mpr (lt_of_le_of_ne (hEig i).2 (hall i))
  obtain ⟨i₀, hi₀⟩ := hex_0; obtain ⟨i₁, hi₁⟩ := hex_1
  let dLo : ℕ → Fin n → ℝ := fun k i ↦
    if H.eigenvalues i = 1 then 1 - 1 / (k + 2 : ℝ) else H.eigenvalues i
  let dHi : ℕ → Fin n → ℝ := fun k i ↦
    if H.eigenvalues i = 0 then 1 / (k + 2 : ℝ) else H.eigenvalues i
  have h0_spec : (0 : SymmetricMatrix n) = specMatrix H (fun _ ↦ 0) :=
    ext_symm (by simp [coe_specMatrix])
  have h1_spec : (1 : SymmetricMatrix n) = specMatrix H (fun _ ↦ 1) := (specMatrix_one H).symm
  have hk_le_half : ∀ k : ℕ, 1 / (k + 2 : ℝ) ≤ 1 / 2 := fun k ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let Xlo : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
    ⟨specMatrix H (dLo k),
      ⟨calc (0 : SymmetricMatrix n) = specMatrix H (fun _ ↦ 0) := h0_spec
          _ ≤ specMatrix H (dLo k) := specMatrix_mono H fun i ↦ by
              dsimp only [dLo]; split_ifs
              · linarith [hk_le_half k]
              · exact (hEig i).1,
       calc specMatrix H (dLo k) ≤ specMatrix H (fun _ ↦ 1) := specMatrix_mono H fun i ↦ by
              dsimp only [dLo]; split_ifs
              · linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]
              · exact (hEig i).2
          _ = 1 := h1_spec.symm⟩⟩
  let Xhi : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
    ⟨specMatrix H (dHi k),
      ⟨calc (0 : SymmetricMatrix n) = specMatrix H (fun _ ↦ 0) := h0_spec
          _ ≤ specMatrix H (dHi k) := specMatrix_mono H fun i ↦ by
              dsimp only [dHi]; split_ifs
              · positivity
              · exact (hEig i).1,
       calc specMatrix H (dHi k) ≤ specMatrix H (fun _ ↦ 1) := specMatrix_mono H fun i ↦ by
              dsimp only [dHi]; split_ifs
              · linarith [hk_le_half k]
              · exact (hEig i).2
          _ = 1 := h1_spec.symm⟩⟩
  have hXlo_lt1 : ∀ k : ℕ, StrictlyLoewnerLT 0 (1 - (Xlo k).1) := fun k ↦ by
    have h1 : 1 - (Xlo k).1 = specMatrix H (fun i ↦ 1 - dLo k i) := by
      calc 1 - (Xlo k).1 = specMatrix H (fun _ ↦ 1) - specMatrix H (dLo k) := by rw [specMatrix_one]
        _ = specMatrix H (fun i ↦ 1 - dLo k i) := (specMatrix_sub H _ _).symm
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, coe_sub_symm, ← coe_sub_symm, h1]
    exact specMatrix_posDef H fun i ↦ by
      dsimp only [dLo]; split_ifs with h1e
      · linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]
      · exact sub_pos.mpr (lt_of_le_of_ne (hEig i).2 h1e)
  have hXlo_ne0 : ∀ k : ℕ, (Xlo k).1 ≠ 0 := fun k h0 ↦ by
    have h1 := congr_arg (fun M : SymmetricMatrix n ↦
      (H.eigenvectorBasis i₁).ofLp ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (H.eigenvectorBasis i₁).ofLp) h0
    dsimp only [Xlo] at h1
    rw [specMatrix_mulVec_eigenvectorBasis, coe_zero_symm, Matrix.zero_mulVec, dotProduct_smul,
      smul_eq_mul, unitVec_dotProduct_self_c _ (H.eigenvectorBasis.orthonormal.1 i₁), mul_one,
      dotProduct_zero] at h1
    simp only [dLo, hi₁, ↓reduceIte] at h1; linarith [hk_le_half k]
  have hXhi_gt0 : ∀ k : ℕ, StrictlyLoewnerLT 0 (Xhi k).1 := fun k ↦ by
    rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero]
    exact specMatrix_posDef H fun i ↦ by
      dsimp only [dHi]; split_ifs with h0e
      · positivity
      · exact lt_of_le_of_ne (hEig i).1 (Ne.symm h0e)
  have hXhi_ne1 : ∀ k : ℕ, (Xhi k).1 ≠ 1 := fun k h1 ↦ by
    have h2 := congr_arg (fun M : SymmetricMatrix n ↦
      (H.eigenvectorBasis i₀).ofLp ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (H.eigenvectorBasis i₀).ofLp) h1
    dsimp only [Xhi] at h2
    rw [specMatrix_mulVec_eigenvectorBasis, coe_one_symm, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, unitVec_dotProduct_self_c _ (H.eigenvectorBasis.orthonormal.1 i₀), mul_one] at h2
    simp only [dHi, hi₀, ↓reduceIte] at h2; linarith [hk_le_half k]
  have hf_lo : ∀ k : ℕ, g (Xlo k) ≤ f X := fun k ↦ by
    rw [← eq_on_Icc_case2 hn hf hg hg_cont hagree (hXlo_lt1 k) (hXlo_ne0 k)]
    refine (isOrderEmbeddingOn_iff.mp hf (Xlo k) X).mp ?_
    change (Xlo k).1 ≤ X.1; rw [← specMatrix_eigenvalues X.1]
    exact specMatrix_mono H fun i ↦ by
      dsimp only [dLo]; split_ifs
      · linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]
      · exact le_rfl
  have hf_hi : ∀ k : ℕ, f X ≤ g (Xhi k) := fun k ↦ by
    rw [← eq_on_Icc_case1 hn hf hg hg_cont hagree (hXhi_gt0 k) (hXhi_ne1 k)]
    refine (isOrderEmbeddingOn_iff.mp hf X (Xhi k)).mp ?_
    change X.1 ≤ (Xhi k).1; rw [← specMatrix_eigenvalues X.1]
    exact specMatrix_mono H fun i ↦ by
      dsimp only [dHi]; split_ifs with hi
      · rw [hi]; positivity
      · exact le_rfl
  let R₁ : SymmetricMatrix n := specMatrix H (fun i ↦ if H.eigenvalues i = 1 then 1 else 0)
  let R₀ : SymmetricMatrix n := specMatrix H (fun i ↦ if H.eigenvalues i = 0 then 1 else 0)
  have hXlo_tend : Filter.Tendsto Xlo Filter.atTop (nhds X) := by
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ (Xlo k).1) = fun k : ℕ ↦ X.1 - (1 / (k + 2 : ℝ)) • R₁ :=
      funext fun k ↦ by
        dsimp only [Xlo, R₁]
        have hX_spec : X.1 = specMatrix H H.eigenvalues := (specMatrix_eigenvalues X.1).symm
        conv_rhs => lhs; rw [hX_spec]
        rw [← specMatrix_smul H, ← specMatrix_sub H]
        congr 1; ext i; dsimp only [dLo]; split_ifs with hi <;> simp [hi]
    rw [heq]
    have hsub : Filter.Tendsto (fun k : ℕ ↦ X.1 - (1 / (k + 2 : ℝ)) • R₁)
        Filter.atTop (nhds (X.1 - (0 : ℝ) • R₁)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_two_zero_c.smul tendsto_const_nhds)
    simpa only [zero_smul, sub_zero] using hsub
  have hXhi_tend : Filter.Tendsto Xhi Filter.atTop (nhds X) := by
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ (Xhi k).1) = fun k : ℕ ↦ X.1 + (1 / (k + 2 : ℝ)) • R₀ :=
      funext fun k ↦ by
        dsimp only [Xhi, R₀]
        have hX_spec : X.1 = specMatrix H H.eigenvalues := (specMatrix_eigenvalues X.1).symm
        conv_rhs => lhs; rw [hX_spec]
        rw [← specMatrix_smul H, ← specMatrix_add H]
        congr 1; ext i; dsimp only [dHi]; split_ifs with hi <;> simp [hi]
    rw [heq]
    have hadd : Filter.Tendsto (fun k : ℕ ↦ X.1 + (1 / (k + 2 : ℝ)) • R₀)
        Filter.atTop (nhds (X.1 + (0 : ℝ) • R₀)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_two_zero_c.smul tendsto_const_nhds)
    simpa only [zero_smul, add_zero] using hadd
  exact le_antisymm
    (symm_le_of_tendsto tendsto_const_nhds ((hg_cont.tendsto X).comp hXhi_tend) hf_hi)
    (symm_le_of_tendsto ((hg_cont.tendsto X).comp hXlo_tend) tendsto_const_nhds hf_lo)

/-- **Theorem `bzgf`** (`\ref{bzgf}`): Let `n ≥ 2` and `φ : [0, I] → S_n` be an order embedding
(with no continuity assumptions). Then there exist an invertible real `n × n` matrix `T` and
`A, B ∈ S_n` such that `[0, I] ⊆ U_A` and
`φ(X) = T (X A + I)⁻¹ X Tᵀ + B` for every `X ∈ [0, I] \ {0, I}`. -/
theorem theorem_bzgf {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A B : SymmetricMatrix n),
      IsUnit T ∧ Set.Icc (0 : SymmetricMatrix n) 1 ⊆ domainU A ∧
      ∀ X : Set.Icc (0 : SymmetricMatrix n) 1, X.1 ≠ 0 → X.1 ≠ 1 →
        (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X.1 + B := by
  let K0 : SymmetricMatrix n := φ ⟨0, zero_mem_Icc_zero_one⟩
  let φ₀ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦ φ X - K0
  have hφ₀_emb : IsOrderEmbeddingOn (Set.Icc 0 1) φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [φ₀]; rw [sub_le_sub_iff_right]; exact isOrderEmbeddingOn_iff.mp hφ X Y
  have hφ₀0 : φ₀ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [φ₀, K0]
  let U₀ : Set (SymmetricMatrix n) := OpenMatrixInterval (0 : SymmetricMatrix n) 1
  have hU₀ : IsMatrixDomain U₀ := openMatrixInterval_zero_one_isMatrixDomain
  let C : SymmetricMatrix n := (1 / 2 : ℝ) • 1
  have hCU₀ : C ∈ U₀ := scalar_mem_openMatrixInterval_01_c (by norm_num) (by norm_num)
  let U₀' : Set (SymmetricMatrix n) := {Z : SymmetricMatrix n | Z + C ∈ U₀}
  have hU₀' : IsMatrixDomain U₀' := isMatrixDomain_add_const hU₀ C
  have h0U₀' : (0 : SymmetricMatrix n) ∈ U₀' := by simpa [U₀'] using hCU₀
  let K₁ : SymmetricMatrix n := φ₀ ⟨C, openMatrixInterval_subset_Icc 0 1 hCU₀⟩
  let φ₀' : U₀' → SymmetricMatrix n :=
    fun Z ↦ φ₀ ⟨Z.1 + C, openMatrixInterval_subset_Icc 0 1 Z.2⟩ - K₁
  have hφ₀'_emb : IsOrderEmbeddingOn U₀' φ₀' := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [φ₀']; rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hφ₀_emb]
    change Z₁.1 ≤ Z₂.1 ↔ Z₁.1 + C ≤ Z₂.1 + C; exact (add_le_add_iff_right C).symm
  have hφ₀'0 : φ₀' ⟨0, h0U₀'⟩ = 0 := by
    dsimp only [φ₀', K₁]
    have heq : (⟨(0 : SymmetricMatrix n) + C, openMatrixInterval_subset_Icc 0 1 h0U₀'⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨C, openMatrixInterval_subset_Icc 0 1 hCU₀⟩ :=
      Subtype.ext (zero_add C)
    rw [heq, sub_self]
  obtain ⟨A₀, T₀, hT₀, hU₀'_A₀, hφ₀'_eq⟩ := theorem_main hn hU₀' h0U₀' hφ₀'_emb hφ₀'0
  let W : Set (SymmetricMatrix n) := {Y : SymmetricMatrix n | Y - C ∈ domainU A₀}
  have hW : IsMatrixDomain W := by
    have hWeq : W = {Y : SymmetricMatrix n | Y + (-C) ∈ domainU A₀} := by
      ext Y; simp [W, sub_eq_add_neg]
    rw [hWeq]; exact isMatrixDomain_add_const (isMatrixDomain_domainU A₀) (-C)
  have hU₀W : U₀ ⊆ W := fun X hX ↦ hU₀'_A₀ (by simp [U₀', sub_add_cancel, hX])
  let ψ : W → SymmetricMatrix n := fun Y ↦ mobiusSymmDomainU T₀ A₀ ⟨Y.1 - C, Y.2⟩ + K₁
  have hψ_emb : IsOrderEmbeddingOn W ψ := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    dsimp only [ψ]; rw [add_le_add_iff_right]
    have h1 := (mobiusSymmDomainU_isOrderEmbedding hT₀ A₀) ⟨Y₁.1 - C, Y₁.2⟩ ⟨Y₂.1 - C, Y₂.2⟩
    change Y₁.1 ≤ Y₂.1 ↔ mobiusSymmDomainU T₀ A₀ ⟨Y₁.1 - C, Y₁.2⟩ ≤
      mobiusSymmDomainU T₀ A₀ ⟨Y₂.1 - C, Y₂.2⟩
    rw [← h1]; change Y₁.1 ≤ Y₂.1 ↔ Y₁.1 - C ≤ Y₂.1 - C; exact (sub_le_sub_iff_right C).symm
  have hψ_agree : ∀ (X : SymmetricMatrix n) (hXU₀ : X ∈ U₀) (hXW : X ∈ W),
      ψ ⟨X, hXW⟩ = φ₀ ⟨X, openMatrixInterval_subset_Icc 0 1 hXU₀⟩ := fun X hXU₀ hXW ↦ by
    have hXC_U₀' : X - C ∈ U₀' := by simp [U₀', sub_add_cancel, hXU₀]
    have h1 := hφ₀'_eq ⟨X - C, hXC_U₀'⟩
    have hsub : (⟨(X - C) + C, openMatrixInterval_subset_Icc 0 1 hXC_U₀'⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨X, openMatrixInterval_subset_Icc 0 1 hXU₀⟩ :=
      Subtype.ext (sub_add_cancel X C)
    dsimp only [φ₀'] at h1; rw [hsub, coe_sub_symm] at h1
    apply ext_symm; rw [coe_add_symm, coe_mobiusSymmDomainU, coe_sub_symm]
    exact (eq_add_of_sub_eq h1).symm
  have hIccW : Set.Icc (0 : SymmetricMatrix n) 1 ⊆ W := fun X hX ↦ by
    by_contra hXW
    let t : ℕ → ℝ := fun k ↦ 1 / (k + 2 : ℝ)
    let Xseq : ℕ → SymmetricMatrix n := fun k ↦ t k • C + (1 - t k) • X
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht_lt1 : ∀ k : ℕ, t k < 1 := fun k ↦ by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hX_pd : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp hX.1
    have hXseq_U₀ : ∀ k : ℕ, Xseq k ∈ U₀ := fun k ↦ by
      rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
      refine ⟨?_, ?_⟩
      · have hmat : ((Xseq k : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
            (0 : SymmetricMatrix n) =
            (t k / 2 : ℝ) • 1 + (1 - t k) • (X : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; simp [Xseq, C]; ring
        rw [hmat]; exact (Matrix.PosDef.one.smul (half_pos (ht_pos k))).add_posSemidef
          (hX_pd.smul (sub_nonneg.mpr (ht_lt1 k).le))
      · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - Xseq k =
            (t k / 2 : ℝ) • 1 + (1 - t k) • ((1 : Matrix (Fin n) (Fin n) ℝ) - X) := by
          ext i j; simp [Xseq, C]; ring
        rw [hmat]; exact (Matrix.PosDef.one.smul (half_pos (ht_pos k))).add_posSemidef
          ((symm_le_iff.mp hX.2).smul (sub_nonneg.mpr (ht_lt1 k).le))
    have hXseq_tend : Filter.Tendsto Xseq Filter.atTop (nhds X) := by
      have h1 : Filter.Tendsto (fun k ↦ t k • C) Filter.atTop (nhds 0) := by
        have h' : Filter.Tendsto (fun k ↦ t k • C) Filter.atTop (nhds ((0 : ℝ) • C)) :=
          tendsto_one_div_add_two_zero_c.smul (tendsto_const_nhds (x := C))
        simpa only [zero_smul] using h'
      have h2 : Filter.Tendsto (fun k ↦ (1 - t k) • X) Filter.atTop (nhds X) := by
        have h' : Filter.Tendsto (fun k ↦ (1 - t k) • X) Filter.atTop (nhds ((1 - (0 : ℝ)) • X)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_two_zero_c).smul
            (tendsto_const_nhds (x := X))
        simpa only [sub_zero, one_smul] using h'
      simpa [Xseq] using h1.add h2
    have hmob_blow : Filter.Tendsto
        (fun k ↦ ‖mobiusMat T₀ ↑A₀ ↑(Xseq k - C)‖) Filter.atTop Filter.atTop :=
      tendsto_norm_mobiusMat_atTop_of_domainU hT₀ A₀ (fun k ↦ hU₀W (hXseq_U₀ k))
        hXW (hXseq_tend.sub tendsto_const_nhds)
    have hψ_blow : Filter.Tendsto
        (fun k ↦ ‖(ψ ⟨Xseq k, hU₀W (hXseq_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := by
      have hle : ∀ k : ℕ, ‖mobiusMat T₀ ↑A₀ ↑(Xseq k - C)‖ -
          ‖(K₁ : Matrix (Fin n) (Fin n) ℝ)‖ ≤
          ‖(ψ ⟨Xseq k, hU₀W (hXseq_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖ := fun k ↦ by
        have htri := norm_add_le (mobiusMat T₀ ↑A₀ ↑(Xseq k - C) + K₁) (-K₁)
        simp only [add_neg_cancel_right, norm_neg] at htri
        have hcoe : (ψ ⟨Xseq k, hU₀W (hXseq_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ) =
            mobiusMat T₀ ↑A₀ ↑(Xseq k - C) + K₁ := by
          dsimp only [ψ]; rw [coe_add_symm, coe_mobiusSymmDomainU]
        rw [hcoe]; linarith
      exact Filter.tendsto_atTop_mono hle (by
        simpa only [sub_eq_add_neg] using
          hmob_blow.atTop_add (tendsto_const_nhds (x := -‖(K₁ : Matrix (Fin n) (Fin n) ℝ)‖)))
    let m : ℝ := ‖(φ₀ ⟨1, one_mem_Icc_zero_one⟩ : Matrix (Fin n) (Fin n) ℝ)‖
    have hm_nonneg : 0 ≤ m := norm_nonneg _
    have hm_hi : φ₀ ⟨1, one_mem_Icc_zero_one⟩ ≤ m • 1 := by
      have h := (norm_sub_le_iff_Icc_smul_one hm_nonneg (X := φ₀ ⟨1, one_mem_Icc_zero_one⟩)
        (A := 0)).mp (by simp [m])
      simpa [zero_add] using h.2
    have hneg_m_le0 : -(m • (1 : SymmetricMatrix n)) ≤ 0 := by
      rw [symm_le_iff, coe_zero_symm, zero_sub, coe_neg_symm, neg_neg, coe_smul_symm, coe_one_symm]
      exact Matrix.PosDef.one.posSemidef.smul hm_nonneg
    have hnorm_le : ∀ k : ℕ,
        ‖(ψ ⟨Xseq k, hU₀W (hXseq_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖ ≤ m := fun k ↦ by
      have hIcc_k := openMatrixInterval_subset_Icc 0 1 (hXseq_U₀ k)
      rw [hψ_agree (Xseq k) (hXseq_U₀ k) (hU₀W (hXseq_U₀ k))]
      have hlo0 : φ₀ ⟨0, zero_mem_Icc_zero_one⟩ ≤ φ₀ ⟨Xseq k, hIcc_k⟩ :=
        (isOrderEmbeddingOn_iff.mp hφ₀_emb ⟨0, zero_mem_Icc_zero_one⟩ ⟨Xseq k, hIcc_k⟩).mp
          hIcc_k.1
      rw [hφ₀0] at hlo0
      have hhi1 : φ₀ ⟨Xseq k, hIcc_k⟩ ≤ φ₀ ⟨1, one_mem_Icc_zero_one⟩ :=
        (isOrderEmbeddingOn_iff.mp hφ₀_emb ⟨Xseq k, hIcc_k⟩ ⟨1, one_mem_Icc_zero_one⟩).mp
          hIcc_k.2
      have h := (norm_sub_le_iff_Icc_smul_one hm_nonneg (X := φ₀ ⟨Xseq k, hIcc_k⟩)
        (A := 0)).mpr ⟨by simpa using hneg_m_le0.trans hlo0, by simpa using hhi1.trans hm_hi⟩
      simpa [coe_zero_symm, sub_zero] using h
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hψ_blow (m + 1)).exists
    linarith [hnorm_le k]
  have h0W : (0 : SymmetricMatrix n) ∈ W := hIccW zero_mem_Icc_zero_one
  let C0 : SymmetricMatrix n := ψ ⟨0, h0W⟩
  let ψ₀ : W → SymmetricMatrix n := fun Y ↦ ψ Y - C0
  have hψ₀_emb : IsOrderEmbeddingOn W ψ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    dsimp only [ψ₀]; rw [sub_le_sub_iff_right]; exact isOrderEmbeddingOn_iff.mp hψ_emb Y₁ Y₂
  have hψ₀0 : ψ₀ ⟨0, h0W⟩ = 0 := by simp [ψ₀, C0]
  obtain ⟨A, T, hT, hWA, hψ₀_eq⟩ := theorem_main hn hW h0W hψ₀_emb hψ₀0
  let B : SymmetricMatrix n := C0 + K0
  let g : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun X ↦ ψ ⟨X.1, hIccW X.2⟩ + K0
  have hg_emb : IsOrderEmbeddingOn (Set.Icc 0 1) g := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [g]; rw [add_le_add_iff_right]
    exact isOrderEmbeddingOn_iff.mp hψ_emb ⟨X.1, hIccW X.2⟩ ⟨Y.1, hIccW Y.2⟩
  have hψ_cont : Continuous ψ := proposition_aqaq hn hW hψ_emb
  have hg_cont : Continuous g :=
    (hψ_cont.comp (Continuous.subtype_mk continuous_subtype_val _)).add continuous_const
  have hagree : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      Y.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 → φ Y = g Y := fun Y hY ↦ by
    dsimp only [g]; rw [hψ_agree Y.1 hY (hIccW Y.2)]; dsimp only [φ₀]; rw [sub_add_cancel]
  refine ⟨T, A, B, hT, hIccW.trans hWA, fun X hX0 hX1 ↦ ?_⟩
  rw [eq_on_Icc_of_eq_on_openMatrixInterval hn hφ hg_emb hg_cont hagree hX0 hX1]
  have hψX := hψ₀_eq ⟨X.1, hIccW X.2⟩
  dsimp only [ψ₀] at hψX; rw [coe_sub_symm] at hψX
  have h1 : ((ψ ⟨X.1, hIccW X.2⟩ : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      mobiusMat T A X.1 + C0 := eq_add_of_sub_eq hψX
  change ((ψ ⟨X.1, hIccW X.2⟩ + K0 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
    mobiusMat T A X.1 + (C0 + K0)
  rw [coe_add_symm, h1, coe_add_symm]; abel

end TheoremBzgf

end Papers.arxiv_2606_20126
