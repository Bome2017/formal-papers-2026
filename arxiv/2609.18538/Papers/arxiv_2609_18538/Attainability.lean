module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import Papers.arxiv_2609_18538.Duality

/-!
# Finite Attainability and Classical Definiteness Characterizations

Formalization of Section 3.1 (and the Section 1 Finsler and Anstreicher--Wright lemmas) of Meiling
Wang and Yong Xia's *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained
Eigenvalues* (`arXiv:2609.18538`).

## Main declarations

- **Generalized PSD Schur complement (`lem:generalized_schur`)**:
  `Papers.arxiv_2609_18538.lem_generalized_schur`.
- **Finite-attainability characterization (`thm:attainability`, `rem:attainability_geometry`)**:
  `Papers.arxiv_2609_18538.penaltyPath_eq_minEigenvalue_iff_posSemidef`,
  `Papers.arxiv_2609_18538.thm_attainability`,
  `Papers.arxiv_2609_18538.rem_attainability_geometry`.
- **Dual attainment and complementary slackness (`cor:dual_attainment`)**:
  `Papers.arxiv_2609_18538.cor_dual_attainment`.
- **Definiteness consequences (`cor:definiteness_consequences`, `thm:Finsler`,
  `thm:AnstreicherWright`)**:
  `Papers.arxiv_2609_18538.cor_definiteness_consequences`,
  `Papers.arxiv_2609_18538.thm_finsler`, `Papers.arxiv_2609_18538.thm_anstreicher_wright`.

## Source correspondence

- `main5.tex`:
  - `thm:Finsler` and `thm:AnstreicherWright` (Section 1)
  - `lem:generalized_schur` (Section 3.1)
  - `thm:attainability` and `rem:attainability_geometry` (Section 3.1)
  - `cor:dual_attainment` (Section 3.1)
  - `cor:definiteness_consequences` (Section 3.1)

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Optimization Topology
open scoped Matrix

namespace Papers.arxiv_2609_18538

/-! ### Helper Algebra for PSD Kernels and Quadratic Forms -/

section Helpers

private lemma isSymm_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (c : ℝ) :
    (c • M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]

private lemma posSemidef_transpose_mul_self_real {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma mulVec_dotProduct_mulVec_aux {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
    (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by
  calc
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z))
        = (M *ᵥ (C *ᵥ z)) ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    _ = ((M *ᵥ (C *ᵥ z)) ᵥ* B) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]

private lemma mulVec_dotProduct_mulVec_one_aux {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ) (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (C *ᵥ z) = y ⬝ᵥ ((Bᵀ * C) *ᵥ z) := by
  simpa only [Matrix.mul_one, one_mulVec] using mulVec_dotProduct_mulVec_aux B 1 C y z

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvj : ∃ j : Fin d, v j ≠ 0 := Function.ne_iff.mp hv0
    obtain ⟨j, hj⟩ := hvj
    let X : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v v
    have hX : X.PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    have htr : Matrix.symmTraceInner M X = 0 := by
      rw [Matrix.symmTraceInner_def, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, X, Matrix.vecMulVec_apply]
      have hsum : ∑ i, ∑ k, M i k * (v k * v i) = v ⬝ᵥ (M *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hv]
    have hMX : M * X = 0 := (hM.symmTraceInner_eq_zero_iff_mul_eq_zero hX).mp htr
    ext i
    have hij := congrFun (congrFun hMX i) j
    simp only [Matrix.mul_apply, X, Matrix.vecMulVec_apply, Matrix.zero_apply] at hij
    have heq : (M *ᵥ v) i * v j = 0 := by
      calc (M *ᵥ v) i * v j
          = (∑ k, M i k * v k) * v j := rfl
        _ = ∑ k, M i k * (v k * v j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := hij
    exact mul_eq_zero.mp heq |>.resolve_right hj

private lemma blockBasis_mulVec_transpose_mul {m n : ℕ}
    (U : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin (n - m)) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (w : Fin (n - m) → ℝ) :
    ((blockBasis U Z)ᵀ * (K * Z)) *ᵥ w =
      Sum.elim ((Uᵀ * K * Z) *ᵥ w) ((Zᵀ * K * Z) *ᵥ w) := by
  have hQ : (blockBasis U Z)ᵀ * (K * Z) =
      Matrix.fromRows (Uᵀ * K * Z) (Zᵀ * K * Z) := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul]
    simp only [Matrix.mul_assoc]
  rw [hQ, ← Matrix.mulVec_mulVec]
  ext i
  rcases i with i | i <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.mulVec, dotProduct, Matrix.mul_assoc]

end Helpers

/-! ### 1. Generalized Positive-Semidefinite Schur Complement Criterion (`lem:generalized_schur`) -/

section GeneralizedSchur

/-- **Generalized Positive-Semidefinite Schur Complement Criterion (`lem:generalized_schur`)**:
for real matrices `P : Matrix (Fin n) (Fin n) ℝ`, `Y : Matrix (Fin n) (Fin m) ℝ`, and positive
semidefinite `S : Matrix (Fin m) (Fin m) ℝ`,
`[[P, Y], [Yᵀ, S]] ⪰ 0` if and only if `(Iₘ - S * S†) * Yᵀ = 0` and
`P - Y * S† * Yᵀ ⪰ 0`. Symmetry of `P` is forced automatically by either side. -/
theorem lem_generalized_schur {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin m) ℝ) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    (Matrix.fromBlocks P Y Yᵀ S).PosSemidef ↔
      (1 - S * S.pinv) * Yᵀ = 0 ∧ (P - Y * S.pinv * Yᵀ).PosSemidef :=
  hS.fromBlocks_transpose_iff_pinv₂₂ P Y

end GeneralizedSchur

/-! ### 2. Finite Attainability (`thm:attainability`, `rem:attainability_geometry`) -/

section FiniteAttainability

variable {m n : ℕ}

/-- **PSD Characterization of Finite Attainment (`eq:attainment_psd_equivalence`)**:
for any `ρ ∈ ℝ`, `f(ρ) = λ_*` if and only if `H - λ_* I + ρ Aᵀ A ⪰ 0`. -/
theorem penaltyPath_eq_minEigenvalue_iff_posSemidef
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    (ρ : ℝ) :
    penaltyPath H A ρ = Matrix.minEigenvalue (Zᵀ * H * Z) ↔
      (H - Matrix.minEigenvalue (Zᵀ * H * Z) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ρ • (Aᵀ * A)).PosSemidef := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
  have hsym : (H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • (Aᵀ * A)).IsSymm :=
    (hH.sub (isSymm_smul_real Matrix.isSymm_one lamStar)).add (isSymm_smul_real hAtA_symm ρ)
  have heq : H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • (Aᵀ * A) =
      H + ρ • (Aᵀ * A) + (-lamStar) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    ring
  have hle : penaltyPath H A ρ ≤ lamStar := penaltyPath_le_minEigenvalue hmn H hZ ρ
  rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, heq, Matrix.minEigenvalue_add_smul_one,
    ← penaltyPath_def]
  constructor
  · intro h
    linarith
  · intro h
    linarith

private lemma zt_k_z_eq {H : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    (lamStar : ℝ) :
    Zᵀ * (H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z =
      Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
  calc Zᵀ * (H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z
      = (Zᵀ * H - Zᵀ * (lamStar • (1 : Matrix (Fin n) (Fin n) ℝ))) * Z := by
          rw [Matrix.mul_sub]
    _ = Zᵀ * H * Z - lamStar • (Zᵀ * Z) := by
          rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
          rw [hZ.transpose_mul_self]

private lemma zt_k_z_posSemidef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hmn : m < n) (Z : Matrix (Fin n) (Fin (n - m)) ℝ) :
    (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
      (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).PosSemidef := by
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hZ_symm : (Zᵀ * H * Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  have hsym : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
      (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).IsSymm :=
    hZ_symm.sub (isSymm_smul_real Matrix.isSymm_one _)
  rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
    Matrix.minEigenvalue_add_smul_one, add_neg_cancel]

/-- **Finite-Attainability Characterization (`thm:attainability`)**:
sets `K := H - λ_* Iₙ` and `ℰ_* := ker (Zᵀ H Z - λ_* I_{n-m})` and proves equivalence of
(i) finite attainment `∃ ρ^*, f(ρ^*) = λ_*`, (ii) `K Z w = 0` for all `w ∈ ℰ_*`, and
(iii) `ker (Zᵀ K Z) = ker (Zᵀ K² Z)`, together with persistence `f(ρ) = λ_*` for `ρ ≥ ρ̄ ≥ 0`
in the attainable regime and `f(ρ) < λ_*`, strict monotonicity, and convergence `f(ρ) ↑ λ_*`
in the nonattainable regime. -/
theorem thm_attainability {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    let K := H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)
    let EStar := minEigenspace (Zᵀ * H * Z)
    ((∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ↔
      ∀ w ∈ EStar, (K * Z) *ᵥ w = 0) ∧
    ((∀ w ∈ EStar, (K * Z) *ᵥ w = 0) ↔
      LinearMap.ker (Zᵀ * K * Z).mulVecLin = LinearMap.ker (Zᵀ * (K ^ 2) * Z).mulVecLin) ∧
    ((∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      ∃ ρBar : ℝ, 0 ≤ ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → penaltyPath H A ρ = lamStar) ∧
    (¬ (∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      (∀ ρ : ℝ, penaltyPath H A ρ < lamStar) ∧
      StrictMono (penaltyPath H A) ∧
      Filter.Tendsto (penaltyPath H A) Filter.atTop (𝓝 lamStar)) := by
  intro lamStar K EStar
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hK_symm : K.IsSymm := hH.sub (isSymm_smul_real Matrix.isSymm_one lamStar)
  have hD_eq : Zᵀ * K * Z =
      Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) :=
    zt_k_z_eq hZ lamStar
  have hD_psd : (Zᵀ * K * Z).PosSemidef := by
    rw [hD_eq]
    exact zt_k_z_posSemidef hH hmn Z
  have hEStar_eq : EStar = LinearMap.ker (Zᵀ * K * Z).mulVecLin := by
    simp only [EStar, minEigenspace_def, eigenspace_def, hD_eq]
    rfl
  have h12 : (∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      ∀ w ∈ EStar, (K * Z) *ᵥ w = 0 := by
    rintro ⟨ρStar, hρ⟩ w hw
    have hpsd := (penaltyPath_eq_minEigenvalue_iff_posSemidef hH hmn hZ ρStar).mp hρ
    let v : Fin n → ℝ := Z *ᵥ w
    have hAv : A *ᵥ v = 0 := by
      have hmem : v ∈ LinearMap.range Z.mulVecLin := ⟨w, rfl⟩
      rwa [hZ.2] at hmem
    have hAtAv : (Aᵀ * A) *ᵥ v = 0 := by rw [← mulVec_mulVec, hAv, mulVec_zero]
    have hvKv : v ⬝ᵥ (K *ᵥ v) = 0 := by
      have hwker : (Zᵀ * K * Z) *ᵥ w = 0 := by
        rwa [hEStar_eq, LinearMap.mem_ker, mulVecLin_apply] at hw
      rw [show v = Z *ᵥ w from rfl, mulVec_dotProduct_mulVec_aux Z K Z w w, hwker, dotProduct_zero]
    have hquad0 : v ⬝ᵥ ((K + ρStar • (Aᵀ * A)) *ᵥ v) = 0 := by
      rw [add_mulVec, smul_mulVec, hAtAv, smul_zero, add_zero, hvKv]
    have hmul0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hpsd hquad0
    rw [add_mulVec, smul_mulVec, hAtAv, smul_zero, add_zero] at hmul0
    rwa [← mulVec_mulVec]
  have h2_persist : (∀ w ∈ EStar, (K * Z) *ᵥ w = 0) →
      ∃ ρBar : ℝ, 0 ≤ ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → penaltyPath H A ρ = lamStar := by
    intro hKZ
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, le_rfl, fun ρ _ ↦ ?_⟩
      have hmin : penaltyPath H A ρ = Matrix.minEigenvalue H := by
        simp [penaltyPath_def]
      have hmin_eq : Matrix.minEigenvalue H = Matrix.minEigenvalue (Zᵀ * H * Z) := by
        have hpart5 := lem_orthogonal_interlacing_part5 hmn hH hZ
        obtain ⟨hrr, _⟩ := rayleigh_ritz_min hH
        have hker : ∀ x : Fin n → ℝ, A *ᵥ x = 0 := fun x ↦ by
          ext i
          exact Fin.elim0 i
        have hset : {x : Fin n → ℝ | A *ᵥ x = 0 ∧ euclidNorm x = 1} =
            {x : Fin n → ℝ | euclidNorm x = 1} := by
          ext x
          simp only [Set.mem_ofPred_eq, hker x, true_and]
        rw [hset] at hpart5
        rw [← (rayleigh_ritz_min hH).2] at hrr
        exact hrr.unique hpart5
      exact hmin.trans hmin_eq
    · have : NeZero m := ⟨hm⟩
      obtain ⟨U, hU⟩ :=
        exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
      obtain ⟨_, _, _, _, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
      let BStar := Uᵀ * H * U - lamStar • (1 : Matrix (Fin m) (Fin m) ℝ)
      let E := Uᵀ * H * Z
      let DStar := Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)
      let C := (blockSigma A U)ᵀ * blockSigma A U
      have hDStar_psd : DStar.PosSemidef := by
        dsimp only [DStar]
        rwa [← hD_eq]
      have hD_symm : DStar.IsSymm := hDStar_psd.isHermitian.isSymm
      have hB_symm : BStar.IsSymm := by
        have hUHU : (Uᵀ * H * U).IsSymm := by
          simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
            Matrix.mul_assoc]
        exact hUHU.sub (isSymm_smul_real Matrix.isSymm_one lamStar)
      have hC_symm : C.IsSymm := hC.isHermitian.isSymm
      have hC_min_pos : 0 < Matrix.minEigenvalue C :=
        (Matrix.minEigenvalue_pos_iff_posDef hC_symm).mpr hC
      have hUtKZ : Uᵀ * K * Z = E := by
        have hUtZ : Uᵀ * Z = 0 := (isOrthoBasis_compl_of_hasFullRowRank hA hU hZ).1
        calc Uᵀ * (H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z
            = Uᵀ * H * Z - lamStar • (Uᵀ * Z) := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_one]
          _ = Uᵀ * H * Z := by rw [hUtZ, smul_zero, sub_zero]
      have hE_ker : ∀ w : Fin (n - m) → ℝ, DStar *ᵥ w = 0 → E *ᵥ w = 0 := by
        intro w hw
        have hw_mem : w ∈ EStar := by
          rw [hEStar_eq, LinearMap.mem_ker, mulVecLin_apply, hD_eq]
          exact hw
        have hKZ0 := hKZ w hw_mem
        have hblk := blockBasis_mulVec_transpose_mul U Z K w
        rw [← Matrix.mulVec_mulVec w (blockBasis U Z)ᵀ (K * Z), hKZ0, mulVec_zero, hUtKZ] at hblk
        ext i
        exact (congrFun hblk (Sum.inl i)).symm
      have hD_mul_compl : DStar * (1 - DStar * DStar.pinv) = 0 := by
        have hcomm : DStar * DStar.pinv = DStar.pinv * DStar :=
          hDStar_psd.isHermitian.mul_pinv_comm
        calc DStar * (1 - DStar * DStar.pinv)
            = DStar - DStar * (DStar * DStar.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = DStar - DStar * (DStar.pinv * DStar) := by rw [hcomm]
          _ = DStar - (DStar * DStar.pinv * DStar) := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]
      have hE_mul_compl : E * (1 - DStar * DStar.pinv) = 0 := by
        ext i j
        have hj : DStar *ᵥ ((1 - DStar * DStar.pinv) *ᵥ Pi.single j 1) = 0 := by
          rw [mulVec_mulVec, hD_mul_compl, zero_mulVec]
        have hej := congrFun (hE_ker _ hj) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hej
      have hrange : (1 - DStar * DStar.pinv) * Eᵀ = 0 := by
        have hcompl_symm : (1 - DStar * DStar.pinv).IsSymm := by
          have hHerm : (DStar * DStar.pinv).IsHermitian := Matrix.isHermitian_mul_pinv DStar
          exact (Matrix.isSymm_one).sub hHerm.isSymm
        have ht := congrArg Matrix.transpose hE_mul_compl
        rwa [Matrix.transpose_mul, Matrix.transpose_zero, hcompl_symm.eq] at ht
      let M₀ : Matrix (Fin m) (Fin m) ℝ := BStar - E * DStar.pinv * Eᵀ
      have hDpinv_symm : DStar.pinv.IsSymm := hDStar_psd.isHermitian.pinv_isHermitian.isSymm
      have hM₀_symm : M₀.IsSymm := by
        have hEt : (E * DStar.pinv * Eᵀ)ᵀ = E * DStar.pinv * Eᵀ := by
          rw [Matrix.transpose_mul (E * _) Eᵀ, Matrix.transpose_transpose, Matrix.transpose_mul E _,
            hDpinv_symm.eq]
          simp only [E, Matrix.mul_assoc]
        exact hB_symm.sub hEt
      let ρBar : ℝ := max 0 (-Matrix.minEigenvalue M₀ / Matrix.minEigenvalue C)
      refine ⟨ρBar, le_max_left _ _, fun ρ hρ ↦ ?_⟩
      have hρ_nonneg : 0 ≤ ρ := (le_max_left _ _).trans hρ
      have hM_psd : (M₀ + ρ • C).PosSemidef := by
        have hsym : (M₀ + ρ • C).IsSymm := hM₀_symm.add (isSymm_smul_real hC_symm ρ)
        rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym]
        have hM_Herm : M₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM₀_symm
        have hC_Herm : (ρ • C).IsHermitian :=
          Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_real hC_symm ρ)
        have hweyl := hM_Herm.le_minEigenvalue_add hC_Herm
        rw [← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hM_Herm,
          ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hC_Herm,
          ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (hM_Herm.add hC_Herm),
          Matrix.minEigenvalue_smul_of_nonneg C hρ_nonneg] at hweyl
        have hge : -Matrix.minEigenvalue M₀ / Matrix.minEigenvalue C ≤ ρ :=
          (le_max_right _ _).trans hρ
        have hmul : -Matrix.minEigenvalue M₀ ≤ ρ * Matrix.minEigenvalue C := by
          calc -Matrix.minEigenvalue M₀
              = (-Matrix.minEigenvalue M₀ / Matrix.minEigenvalue C) *
                  Matrix.minEigenvalue C := by field_simp
            _ ≤ ρ * Matrix.minEigenvalue C := mul_le_mul_of_nonneg_right hge hC_min_pos.le
        linarith
      have hblk_psd : (Matrix.fromBlocks (BStar + ρ • C) E Eᵀ DStar).PosSemidef := by
        rw [lem_generalized_schur (BStar + ρ • C) E hDStar_psd]
        refine ⟨hrange, ?_⟩
        convert hM_psd using 1
        simp only [M₀]
        abel
      have hconj_one : (blockBasis U Z)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * blockBasis U Z =
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
            (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
        rw [Matrix.mul_one, (lem_orthogonal_interlacing_part1 hA hU hZ).1, Matrix.fromBlocks_one]
      have hconj_eq : (blockBasis U Z)ᵀ * (K + ρ • (Aᵀ * A)) * blockBasis U Z =
          Matrix.fromBlocks (BStar + ρ • C) E Eᵀ DStar := by
        have hK_eq : K + ρ • (Aᵀ * A) =
            (H + ρ • (Aᵀ * A)) - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          simp only [K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
          ring
        rw [hK_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          lem_orthogonal_interlacing_part4 hA hH hU hZ ρ, hconj_one,
          Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
        simp only [BStar, E, DStar, C, smul_zero, neg_zero, add_zero]
        congr 1
        abel
      have hfull_psd : (K + ρ • (Aᵀ * A)).PosSemidef := by
        rw [← posSemidef_conj_blockBasis_iff hA hU hZ, hconj_eq]
        exact hblk_psd
      exact (penaltyPath_eq_minEigenvalue_iff_posSemidef hH hmn hZ ρ).mpr hfull_psd
  have h21 : (∀ w ∈ EStar, (K * Z) *ᵥ w = 0) → ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar :=
    fun h ↦ let ⟨ρBar, _, hρ⟩ := h2_persist h; ⟨ρBar, hρ ρBar le_rfl⟩
  have h23 : (∀ w ∈ EStar, (K * Z) *ᵥ w = 0) ↔
      LinearMap.ker (Zᵀ * K * Z).mulVecLin = LinearMap.ker (Zᵀ * (K ^ 2) * Z).mulVecLin := by
    have hK2_eq : Zᵀ * (K ^ 2) * Z = (K * Z)ᵀ * (K * Z) := by
      rw [pow_two, Matrix.transpose_mul, hK_symm.eq]
      simp only [Matrix.mul_assoc]
    have hker_sub : LinearMap.ker (Zᵀ * (K ^ 2) * Z).mulVecLin ≤
        LinearMap.ker (Zᵀ * K * Z).mulVecLin := by
      intro w hw
      rw [LinearMap.mem_ker, mulVecLin_apply, hK2_eq] at hw
      have hdot0 : ((K * Z) *ᵥ w) ⬝ᵥ ((K * Z) *ᵥ w) = 0 := by
        rw [mulVec_dotProduct_mulVec_one_aux (K * Z) (K * Z) w w, hw, dotProduct_zero]
      have hKZ0 : (K * Z) *ᵥ w = 0 := by
        ext i
        have hi : ((K * Z) *ᵥ w) i * ((K * Z) *ᵥ w) i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg _).mp hdot0
            i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec, hKZ0, mulVec_zero]
    constructor
    · intro hKZ
      refine le_antisymm ?_ hker_sub
      intro w hw
      rw [← hEStar_eq] at hw
      have hKZ0 := hKZ w hw
      rw [LinearMap.mem_ker, mulVecLin_apply, hK2_eq, ← mulVec_mulVec, hKZ0, mulVec_zero]
    · intro heq w hw
      rw [hEStar_eq, heq, LinearMap.mem_ker, mulVecLin_apply, hK2_eq] at hw
      have hdot0 : ((K * Z) *ᵥ w) ⬝ᵥ ((K * Z) *ᵥ w) = 0 := by
        rw [mulVec_dotProduct_mulVec_one_aux (K * Z) (K * Z) w w, hw, dotProduct_zero]
      ext i
      have hi : ((K * Z) *ᵥ w) i * ((K * Z) *ᵥ w) i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg _).mp hdot0
          i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
  refine ⟨⟨h12, h21⟩, h23, fun hex ↦ h2_persist (h12 hex), fun hnot ↦ ?_⟩
  have hlt : ∀ ρ : ℝ, penaltyPath H A ρ < lamStar := fun ρ ↦
    lt_of_le_of_ne (penaltyPath_le_minEigenvalue hmn H hZ ρ) fun heq ↦ hnot ⟨ρ, heq⟩
  have hstrict : StrictMono (penaltyPath H A) := by
    intro ρ₁ ρ₂ hρ
    by_contra hnot_lt
    have heq : penaltyPath H A ρ₁ = penaltyPath H A ρ₂ :=
      le_antisymm (penaltyPath_monotone H A hρ.le) (not_lt.mp hnot_lt)
    obtain ⟨x, hx_unit, hx_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (H + ρ₂ • (Aᵀ * A))
    have hle₁ : penaltyPath H A ρ₁ ≤ x ⬝ᵥ ((H + ρ₁ • (Aᵀ * A)) *ᵥ x) := by
      rw [penaltyPath_def]
      exact Matrix.minEigenvalue_le_dotProduct (H + ρ₁ • (Aᵀ * A)) hx_unit
    have hquadA : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
      (mulVec_dotProduct_mulVec_one_aux A A x x).symm
    have hdiff : x ⬝ᵥ ((H + ρ₁ • (Aᵀ * A)) *ᵥ x) =
        penaltyPath H A ρ₂ - (ρ₂ - ρ₁) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
      rw [penaltyPath_def, ← hx_eq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hquadA]
      ring
    rw [hdiff, heq] at hle₁
    have hnn : 0 ≤ (ρ₂ - ρ₁) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) :=
      mul_nonneg (sub_nonneg.mpr hρ.le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hprod0 : (ρ₂ - ρ₁) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) = 0 := by linarith
    have hdot0 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hρ.ne')
    have hAx : A *ᵥ x = 0 := by
      ext i
      have hi : (A *ᵥ x) i * (A *ᵥ x) i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg _).mp hdot0
          i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    have hx_norm : euclidNorm x = 1 := euclidNorm_eq_one_iff_dotProduct.mpr hx_unit
    have hpart5 := (lem_orthogonal_interlacing_part5 hmn hH hZ).2 ⟨x, ⟨hAx, hx_norm⟩, rfl⟩
    have hxH : x ⬝ᵥ (H *ᵥ x) = penaltyPath H A ρ₂ := by
      rw [penaltyPath_def, ← hx_eq, add_mulVec, smul_mulVec, ← mulVec_mulVec, hAx, mulVec_zero,
        smul_zero, add_zero]
    linarith [hlt ρ₂]
  exact ⟨hlt, hstrict, (rem_monotonicity_consequences hH hA hmn hZ).2.2.1⟩

/-- **Geometric Interpretation of Finite Attainability (`rem:attainability_geometry`)**:
finite attainability holds if and only if every constrained minimizing direction `w ∈ ℰ_*` lifts to
a full-space eigenvector `H (Z w) = λ_* Z w`; when `λ_*` is a multiple eigenvalue of `Zᵀ H Z`
(`¬ IsSimpleEigenvalue (Zᵀ H Z) λ_*`), `1 < finrank ℰ_*` and the condition holds for every
direction in `ℰ_*`. -/
theorem rem_attainability_geometry {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    ((∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ↔
      ∀ w ∈ minEigenspace (Zᵀ * H * Z), H *ᵥ (Z *ᵥ w) = lamStar • (Z *ᵥ w)) ∧
    ((∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      ¬ IsSimpleEigenvalue (Zᵀ * H * Z) lamStar →
      1 < Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) ∧
        ∀ w ∈ minEigenspace (Zᵀ * H * Z), H *ᵥ (Z *ᵥ w) = lamStar • (Z *ᵥ w)) := by
  intro lamStar
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hKZ_iff : ∀ w : Fin (n - m) → ℝ,
      ((H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) *ᵥ w = 0 ↔
        H *ᵥ (Z *ᵥ w) = lamStar • (Z *ᵥ w) := fun w ↦ by
    rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have hiff : (∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ↔
      ∀ w ∈ minEigenspace (Zᵀ * H * Z), H *ᵥ (Z *ᵥ w) = lamStar • (Z *ᵥ w) := by
    rw [(thm_attainability hH hA hmn hZ).1]
    exact ⟨fun h w hw ↦ (hKZ_iff w).mp (h w hw), fun h w hw ↦ (hKZ_iff w).mpr (h w hw)⟩
  refine ⟨hiff, fun hex hns ↦ ?_⟩
  obtain ⟨w₀, hw₀_unit, hw₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  have hw₀_mem : w₀ ∈ minEigenspace (Zᵀ * H * Z) := by
    have hmul0 : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
        (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)) *ᵥ w₀ = 0 := by
      refine posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero (zt_k_z_posSemidef hH hmn Z) ?_
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hw₀_eq, hw₀_unit, mul_one, sub_self]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul0
    exact mem_minEigenspace_iff.mpr hmul0
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_unit
  have hpos : 0 < Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) :=
    Module.finrank_pos_iff.mpr ⟨⟨w₀, hw₀_mem⟩, 0, ne_of_apply_ne Subtype.val hw₀_ne⟩
  have hne1 : Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) ≠ 1 := by
    have heq_sub : minEigenspace (Zᵀ * H * Z) = eigenspace (Zᵀ * H * Z) lamStar := rfl
    rw [heq_sub]
    intro h1
    exact hns (isSimpleEigenvalue_iff.mpr h1)
  exact ⟨by omega, hiff.mp hex⟩

end FiniteAttainability

/-! ### 3. Dual Attainment and Definiteness Consequences (`cor:dual_attainment`, Section 1) -/

section DualAndDefiniteness

variable {m n : ℕ}

/-- **Dual Attainment and Complementary Slackness (`cor:dual_attainment`)**:
a finite `ρ^* ∈ ℝ` yields a dual optimal pair `(-ρ^*, λ_*)` of `primalSDP H A` if and only if
`S(ρ^*) := H + ρ^* Aᵀ A - λ_* Iₙ ⪰ 0`; in that case every unit constrained minimizer `x_*`
satisfies `S(ρ^*) x_* = 0` and `H x_* = λ_* x_*`; conversely, if every unit constrained minimizer
is a full-space `λ_*`-eigenvector of `H`, then dual attainment holds at a finite `ρ^*`. -/
theorem cor_dual_attainment {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    (∀ ρStar : ℝ,
      ((primalSDP H A).IsDualFeasible ![-ρStar, lamStar] ∧
        (primalSDP H A).dualObjective ![-ρStar, lamStar] = (primalSDP H A).dualValue) ↔
      (dualSlackMatrix H A lamStar ρStar).PosSemidef) ∧
    (∀ ρStar : ℝ, (dualSlackMatrix H A lamStar ρStar).PosSemidef →
      ∀ xStar : Fin n → ℝ, A *ᵥ xStar = 0 → euclidNorm xStar = 1 →
        xStar ⬝ᵥ (H *ᵥ xStar) = lamStar →
        dualSlackMatrix H A lamStar ρStar *ᵥ xStar = 0 ∧ H *ᵥ xStar = lamStar • xStar) ∧
    ((∀ xStar : Fin n → ℝ, A *ᵥ xStar = 0 → euclidNorm xStar = 1 →
        xStar ⬝ᵥ (H *ᵥ xStar) = lamStar → H *ᵥ xStar = lamStar • xStar) →
      ∃ ρStar : ℝ, (dualSlackMatrix H A lamStar ρStar).PosSemidef ∧
        (primalSDP H A).IsDualFeasible ![-ρStar, lamStar] ∧
        (primalSDP H A).dualObjective ![-ρStar, lamStar] = (primalSDP H A).dualValue) := by
  intro lamStar
  have hdual_val : (primalSDP H A).dualValue = lamStar :=
    (primalSDP_dualValue_eq hH hmn hZ).trans (thm_main_duality hH hA hmn hZ).symm
  have h1 : ∀ ρStar : ℝ,
      ((primalSDP H A).IsDualFeasible ![-ρStar, lamStar] ∧
        (primalSDP H A).dualObjective ![-ρStar, lamStar] = (primalSDP H A).dualValue) ↔
      (dualSlackMatrix H A lamStar ρStar).PosSemidef := fun ρStar ↦ by
    rw [SymmSDP.isDualFeasible_iff, primalSDP_dualSlack, primalSDP_dualObjective, hdual_val]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
  have h2 : ∀ ρStar : ℝ, (dualSlackMatrix H A lamStar ρStar).PosSemidef →
      ∀ xStar : Fin n → ℝ, A *ᵥ xStar = 0 → euclidNorm xStar = 1 →
        xStar ⬝ᵥ (H *ᵥ xStar) = lamStar →
        dualSlackMatrix H A lamStar ρStar *ᵥ xStar = 0 ∧ H *ᵥ xStar = lamStar • xStar := by
    intro ρStar hS xStar hAx hxnorm hxH
    have hx_dot : xStar ⬝ᵥ xStar = 1 := euclidNorm_eq_one_iff_dotProduct.mp hxnorm
    have hAtAx : (Aᵀ * A) *ᵥ xStar = 0 := by rw [← mulVec_mulVec, hAx, mulVec_zero]
    have hquad0 : xStar ⬝ᵥ (dualSlackMatrix H A lamStar ρStar *ᵥ xStar) = 0 := by
      rw [dualSlackMatrix_def, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        hAtAx, smul_zero, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxH, hx_dot,
        mul_one, sub_self]
    have hSx0 : dualSlackMatrix H A lamStar ρStar *ᵥ xStar = 0 :=
      posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hS hquad0
    have hHx : H *ᵥ xStar = lamStar • xStar := by
      rw [dualSlackMatrix_def, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        hAtAx, smul_zero, add_zero, sub_eq_zero] at hSx0
      exact hSx0
    exact ⟨hSx0, hHx⟩
  refine ⟨h1, h2, fun heig ↦ ?_⟩
  have hKZ : ∀ w ∈ minEigenspace (Zᵀ * H * Z),
      ((H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) *ᵥ w = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_norm_pos : 0 < euclidNorm w := by
        rw [lt_iff_le_and_ne]
        exact ⟨euclidNorm_nonneg w, fun h ↦ hw0 (euclidNorm_eq_zero.mp h.symm)⟩
      let c := (euclidNorm w)⁻¹
      let w₀ := c • w
      have hw₀_norm : euclidNorm w₀ = 1 := by
        rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hw_norm_pos), inv_mul_cancel₀ hw_norm_pos.ne']
      let xStar := Z *ᵥ w₀
      have hAx : A *ᵥ xStar = 0 := by
        have hmem : xStar ∈ LinearMap.range Z.mulVecLin := ⟨w₀, rfl⟩
        rwa [hZ.2] at hmem
      have hx_norm : euclidNorm xStar = 1 := by
        rw [euclidNorm_eq_one_iff_dotProduct,
          mulVec_dotProduct_mulVec_one_aux Z Z w₀ w₀, hZ.transpose_mul_self,
          one_mulVec, ← euclidNorm_sq, hw₀_norm, one_pow]
      have hxH : xStar ⬝ᵥ (H *ᵥ xStar) = lamStar := by
        rw [show xStar = Z *ᵥ w₀ from rfl, mulVec_dotProduct_mulVec_aux Z H Z w₀ w₀]
        have hw₀_mem : w₀ ∈ minEigenspace (Zᵀ * H * Z) := Submodule.smul_mem _ c hw
        rw [mem_minEigenspace_iff.mp hw₀_mem, dotProduct_smul, smul_eq_mul,
          euclidNorm_eq_one_iff_dotProduct.mp hw₀_norm, mul_one]
      have hHxStar := heig xStar hAx hx_norm hxH
      have hZw : H *ᵥ (Z *ᵥ w) = lamStar • (Z *ᵥ w) := by
        have hsm := congrArg ((euclidNorm w) • ·) hHxStar
        simpa only [xStar, w₀, c, mulVec_smul, smul_smul, mul_comm lamStar (euclidNorm w)⁻¹,
          ← mul_assoc, mul_inv_cancel₀ hw_norm_pos.ne', one_mul, one_smul] using hsm
      rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
      exact hZw
  obtain ⟨ρStar, hρ⟩ := (thm_attainability hH hA hmn hZ).1.mpr hKZ
  have hpsd := (penaltyPath_eq_minEigenvalue_iff_posSemidef hH hmn hZ ρStar).mp hρ
  have hS : (dualSlackMatrix H A lamStar ρStar).PosSemidef := by
    convert hpsd using 1
    ext i j
    simp only [dualSlackMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  exact ⟨ρStar, hS, (h1 ρStar).mpr hS⟩

/-- **Definiteness Consequences (`cor:definiteness_consequences`)**:
recovers the positive-definite Finsler equivalence and (when `λ_* = 0`) the four-way
Anstreicher--Wright semidefinite equivalence together with its strict asymptotic alternative. -/
theorem cor_definiteness_consequences {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (((Zᵀ * H * Z).PosDef ↔ 0 < sSup (Set.range (penaltyPath H A))) ∧
      (0 < sSup (Set.range (penaltyPath H A)) ↔
        ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosDef)) ∧
    (Matrix.minEigenvalue (Zᵀ * H * Z) = 0 →
      ((∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) ↔
        ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ penaltyPath H A ρ₀ = 0) ∧
      ((∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ penaltyPath H A ρ₀ = 0) ↔
        ∀ w ∈ LinearMap.ker (Zᵀ * H * Z).mulVecLin, H *ᵥ (Z *ᵥ w) = 0) ∧
      ((∀ w ∈ LinearMap.ker (Zᵀ * H * Z).mulVecLin, H *ᵥ (Z *ᵥ w) = 0) ↔
        LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin) ∧
      (¬ (∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) →
        (∀ ρ : ℝ, penaltyPath H A ρ < 0) ∧
        StrictMono (penaltyPath H A) ∧
        Filter.Tendsto (penaltyPath H A) Filter.atTop (𝓝 0))) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
  have hZ_symm : (Zᵀ * H * Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  have hduality := thm_main_duality hH hA hmn hZ
  have hpart1_ab : (Zᵀ * H * Z).PosDef ↔ 0 < sSup (Set.range (penaltyPath H A)) := by
    rw [← hduality, ← Matrix.minEigenvalue_pos_iff_posDef hZ_symm]
  have hpart1_bc : 0 < sSup (Set.range (penaltyPath H A)) ↔
      ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosDef := by
    have hbdd : BddAbove (Set.range (penaltyPath H A)) :=
      ⟨Matrix.minEigenvalue (Zᵀ * H * Z), by
        rintro _ ⟨ρ, rfl⟩
        exact penaltyPath_le_minEigenvalue hmn H hZ ρ⟩
    constructor
    · intro hpos
      obtain ⟨_, ⟨ρ₁, rfl⟩, hρ₁⟩ := (lt_csSup_iff hbdd (Set.range_nonempty _)).mp hpos
      refine ⟨max 0 ρ₁, le_max_left _ _, fun ρ hρ ↦ ?_⟩
      have hsym : (H + ρ • (Aᵀ * A)).IsSymm := hH.add (isSymm_smul_real hAtA_symm ρ)
      rw [← Matrix.minEigenvalue_pos_iff_posDef hsym, ← penaltyPath_def]
      exact hρ₁.trans_le (penaltyPath_monotone H A ((le_max_right 0 ρ₁).trans hρ))
    · rintro ⟨ρ₀, _, hρ₀⟩
      have hpos : 0 < penaltyPath H A ρ₀ := by
        have hsym : (H + ρ₀ • (Aᵀ * A)).IsSymm := hH.add (isSymm_smul_real hAtA_symm ρ₀)
        rw [penaltyPath_def, Matrix.minEigenvalue_pos_iff_posDef hsym]
        exact hρ₀ ρ₀ le_rfl
      exact hpos.trans_le (le_csSup hbdd ⟨ρ₀, rfl⟩)
  refine ⟨⟨hpart1_ab, hpart1_bc⟩, fun hzero ↦ ?_⟩
  have hatt := thm_attainability hH hA hmn hZ
  dsimp only at hatt
  rw [hzero] at hatt
  have hK_eq : H - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = H := by
    ext i j
    simp
  have hE_eq : minEigenspace (Zᵀ * H * Z) = LinearMap.ker (Zᵀ * H * Z).mulVecLin := by
    ext x
    simp only [mem_minEigenspace_iff, hzero, zero_smul, LinearMap.mem_ker, mulVecLin_apply]
  have hKZ_eq : ∀ w : Fin (n - m) → ℝ,
      ((H - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) *ᵥ w = H *ᵥ (Z *ᵥ w) := fun w ↦ by
    rw [hK_eq, ← mulVec_mulVec]
  have hab : (∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) ↔
      ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ penaltyPath H A ρ₀ = 0 := by
    constructor
    · rintro ⟨ρ₀, hρ₀_nn, hρ₀⟩
      have hpsd : (H - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ₀ • (Aᵀ * A)).PosSemidef := by
        simpa [hK_eq] using hρ₀ ρ₀ le_rfl
      refine ⟨ρ₀, hρ₀_nn, ?_⟩
      rw [← hzero, penaltyPath_eq_minEigenvalue_iff_posSemidef hH hmn hZ ρ₀, hzero]
      exact hpsd
    · rintro ⟨ρ₀, _, hρ₀⟩
      obtain ⟨ρBar, hρBar_nn, hρBar⟩ := hatt.2.2.1 ⟨ρ₀, hρ₀⟩
      refine ⟨ρBar, hρBar_nn, fun ρ hρ ↦ ?_⟩
      have hpsd := (penaltyPath_eq_minEigenvalue_iff_posSemidef hH hmn hZ ρ).mp
        ((hρBar ρ hρ).trans hzero.symm)
      rw [hzero, hK_eq] at hpsd
      exact hpsd
  have hbc : (∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ penaltyPath H A ρ₀ = 0) ↔
      ∀ w ∈ LinearMap.ker (Zᵀ * H * Z).mulVecLin, H *ᵥ (Z *ᵥ w) = 0 := by
    constructor
    · rintro ⟨ρ₀, _, hρ₀⟩ w hw
      rw [← hE_eq] at hw
      exact (hKZ_eq w).symm.trans (hatt.1.mp ⟨ρ₀, hρ₀⟩ w hw)
    · intro hw
      have h1 : ∀ w ∈ minEigenspace (Zᵀ * H * Z),
          ((H - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) *ᵥ w = 0 := fun w hwm ↦
        (hKZ_eq w).trans (hw w (hE_eq ▸ hwm))
      obtain ⟨ρBar, hρBar_nn, hρBar⟩ := hatt.2.2.1 (hatt.1.mpr h1)
      exact ⟨ρBar, hρBar_nn, hρBar ρBar le_rfl⟩
  have hcd : (∀ w ∈ LinearMap.ker (Zᵀ * H * Z).mulVecLin, H *ᵥ (Z *ᵥ w) = 0) ↔
      LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin := by
    have h23 := hatt.2.1
    rw [hK_eq] at h23
    have hpre : (∀ w ∈ minEigenspace (Zᵀ * H * Z), (H * Z) *ᵥ w = 0) ↔
        ∀ w ∈ LinearMap.ker (Zᵀ * H * Z).mulVecLin, H *ᵥ (Z *ᵥ w) = 0 := by
      simp only [hE_eq, ← mulVec_mulVec]
    exact hpre.symm.trans h23
  have hfail : ¬ (∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) →
      (∀ ρ : ℝ, penaltyPath H A ρ < 0) ∧
      StrictMono (penaltyPath H A) ∧
      Filter.Tendsto (penaltyPath H A) Filter.atTop (𝓝 0) := by
    intro hnot
    have hno_ex : ¬ ∃ ρStar : ℝ, penaltyPath H A ρStar = 0 := fun hex ↦ by
      obtain ⟨ρBar, hρBar_nn, hρBar⟩ := hatt.2.2.1 hex
      exact hnot (hab.mpr ⟨ρBar, hρBar_nn, hρBar ρBar le_rfl⟩)
    exact hatt.2.2.2 hno_ex
  exact ⟨hab, hbc, hcd, hfail⟩

/-- **Projected Hessian Lemma (Finsler, 1937, `thm:Finsler`)**:
`Zᵀ H Z ≻ 0` if and only if there exists `ρ̄ > 0` such that `H + ρ Aᵀ A ≻ 0` for every
`ρ > ρ̄`. -/
theorem thm_finsler {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (Zᵀ * H * Z).PosDef ↔
      ∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar < ρ → (H + ρ • (Aᵀ * A)).PosDef := by
  have hcons := (cor_definiteness_consequences hH hA hmn hZ).1
  have hequiv := hcons.1.trans hcons.2
  rw [hequiv]
  constructor
  · rintro ⟨ρ₀, _, hρ₀⟩
    exact ⟨max 1 ρ₀, lt_of_lt_of_le one_pos (le_max_left _ _),
      fun ρ hρ ↦ hρ₀ ρ ((le_max_right 1 ρ₀).trans hρ.le)⟩
  · rintro ⟨ρBar, hρBar, hρ⟩
    exact ⟨ρBar + 1, by linarith, fun ρ hρ_ge ↦ hρ ρ (by linarith)⟩

/-- **Anstreicher--Wright Finite Semidefinite Augmentation Lemma (`thm:AnstreicherWright`)**:
if `Zᵀ H Z ⪰ 0` is singular, then there exists `ρ̄ > 0` such that `H + ρ Aᵀ A ⪰ 0` for all
`ρ ≥ ρ̄` if and only if `ker (Zᵀ H Z) = ker (Zᵀ H² Z)`, and in this case `H + ρ Aᵀ A` is
singular for all sufficiently large `ρ`. -/
theorem thm_anstreicher_wright {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    (hpsd : (Zᵀ * H * Z).PosSemidef) (hsing : ¬ IsUnit (Zᵀ * H * Z)) :
    ((∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) ↔
      LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin) ∧
    (LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin →
      ∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → ¬ IsUnit (H + ρ • (Aᵀ * A))) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hZ_symm : (Zᵀ * H * Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  have hzero : Matrix.minEigenvalue (Zᵀ * H * Z) = 0 := by
    have hnn : 0 ≤ Matrix.minEigenvalue (Zᵀ * H * Z) :=
      (Matrix.minEigenvalue_nonneg_iff_posSemidef hZ_symm).mpr hpsd
    have hnot_pos : ¬ 0 < Matrix.minEigenvalue (Zᵀ * H * Z) := fun hpos ↦
      hsing ((Matrix.minEigenvalue_pos_iff_posDef hZ_symm).mp hpos).isUnit
    linarith
  have ⟨hab, hbc, hcd, _⟩ := (cor_definiteness_consequences hH hA hmn hZ).2 hzero
  have heq : (∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) ↔
      LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin :=
    hab.trans (hbc.trans hcd)
  have hpos_iff : (∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → (H + ρ • (Aᵀ * A)).PosSemidef) ↔
      LinearMap.ker (Zᵀ * H * Z).mulVecLin = LinearMap.ker (Zᵀ * (H ^ 2) * Z).mulVecLin := by
    rw [← heq]
    constructor
    · rintro ⟨ρBar, hρBar, hρ⟩
      exact ⟨ρBar, hρBar.le, hρ⟩
    · rintro ⟨ρ₀, _, hρ₀⟩
      exact ⟨max 1 ρ₀, lt_of_lt_of_le one_pos (le_max_left _ _),
        fun ρ hρ ↦ hρ₀ ρ ((le_max_right 1 ρ₀).trans hρ)⟩
  refine ⟨hpos_iff, fun hker ↦ ?_⟩
  obtain ⟨ρBar, hρBar, hρ⟩ := hpos_iff.mpr hker
  refine ⟨ρBar, hρBar, fun ρ hρ_ge hunit ↦ ?_⟩
  have hpsd_ρ : (H + ρ • (Aᵀ * A)).PosSemidef := hρ ρ hρ_ge
  have hpd_ρ : (H + ρ • (Aᵀ * A)).PosDef := by
    have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
    have hsym : (H + ρ • (Aᵀ * A)).IsSymm := hH.add (isSymm_smul_real hAtA_symm ρ)
    have hHerm := Matrix.isHermitian_iff_isSymm.mpr hsym
    have hpos_ev : ∀ i : Fin n, 0 < hHerm.eigenvalues i := fun i ↦ by
      have hnn := hpsd_ρ.eigenvalues_nonneg i
      have hne0 : hHerm.eigenvalues i ≠ 0 := by
        have hdet : (H + ρ • (Aᵀ * A)).det ≠ 0 := by
          have := (Matrix.isUnit_iff_isUnit_det _).mp hunit
          exact this.ne_zero
        have hdet_eq : (H + ρ • (Aᵀ * A)).det = ∏ j : Fin n, hHerm.eigenvalues j :=
          hHerm.det_eq_prod_eigenvalues
        rw [hdet_eq, Finset.prod_ne_zero_iff] at hdet
        exact hdet i (Finset.mem_univ i)
      exact lt_of_le_of_ne hnn hne0.symm
    exact hHerm.posDef_iff_eigenvalues_pos.mpr hpos_ev
  have hpen_pos : 0 < penaltyPath H A ρ := by
    have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_real A).isHermitian.isSymm
    have hsym : (H + ρ • (Aᵀ * A)).IsSymm := hH.add (isSymm_smul_real hAtA_symm ρ)
    rw [penaltyPath_def, Matrix.minEigenvalue_pos_iff_posDef hsym]
    exact hpd_ρ
  have hpen_le := penaltyPath_le_minEigenvalue hmn H hZ ρ
  linarith

end DualAndDefiniteness

end Papers.arxiv_2609_18538
