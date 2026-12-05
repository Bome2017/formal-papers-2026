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

public import Papers.arxiv_2606_20126.UnitIntervalStepMaps
public import Papers.arxiv_2606_20126.ProjectiveOrthogonal

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rigidity on the `2 × 2` Unit Matrix Interval `[0, I]`

Formalization of Proposition `\ref{nice2}` in Section 2 of Peter Šemrl's paper, together with
orthogonal conjugation utilities (`symmConj`, `eq_orthogonal_conj_of_ray_conj`) and `2 × 2`
orthogonal complement projections `perpProj`. All results are proved under standard Lean axioms,
replacing the external `\cite{Sem}` reference in `\ref{nice2}` with a direct self-contained proof
via Jensen's midpoint theorem (`eq_id_of_continuousOn_Ici_midpoint`) and the 2×2 Wigner theorem
(`exists_orthogonal_conj_fin_two_of_trace_mul_eq`).

## Main declarations

* `symmConj`, `coe_symmConj`, `symmConj_le_iff`, `eq_orthogonal_conj_of_ray_conj`:
  orthogonal matrix conjugation on `SymmetricMatrix n` and Loewner rigidity from rank-one rays via
  `corollary_equal1`.
* `perpProj`, `coe_perpProj`, `perpProj_ortho`, `perpProj_involutive`,
  `eq_perpProj_of_areOrthogonalProj`: orthogonal complement on `RankOneProj 2`.
* `proposition_nice2`: every order embedding `φ : [0, I] → S_2` fixing `0`, `(1/2) I`, `I` and
  continuous at `0`, `(1/2) I`, `I` is orthogonal conjugation `X ↦ O * X * Oᵀ`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 2):
* Proposition `\ref{nice2}` (lines 647–731): `proposition_nice2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section OrthogonalConjugationAndRays

/-- Orthogonal/congruence conjugation `O * X * Oᵀ` on `SymmetricMatrix n`. -/
def symmConj {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : SymmetricMatrix n) :
    SymmetricMatrix n :=
  symmOf (O * (X : Matrix (Fin n) (Fin n) ℝ) * Oᵀ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (symm_isSymm X).eq, Matrix.mul_assoc])

@[simp]
theorem coe_symmConj {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : SymmetricMatrix n) :
    ((symmConj O X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      O * (X : Matrix (Fin n) (Fin n) ℝ) * Oᵀ := by
  dsimp [symmConj]

@[simp]
theorem symmConj_zero {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : symmConj O 0 = 0 := by
  apply ext_symm; simp

@[simp]
theorem symmConj_smul {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (X : SymmetricMatrix n) :
    symmConj O (c • X) = c • symmConj O X := by
  apply ext_symm; simp

@[simp]
theorem symmConj_one_of_mem {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    symmConj (O : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  apply ext_symm
  have hOO : (O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2
  simp [hOO]

@[simp]
theorem symmConj_transpose_self {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : SymmetricMatrix n) :
    symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ
      (symmConj (O : Matrix (Fin n) (Fin n) ℝ) X) = X := by
  apply ext_symm
  have hOO : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.2
  simp only [coe_symmConj, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hOO, Matrix.mul_one, ← Matrix.mul_assoc, hOO, Matrix.one_mul]

private lemma symm_le_iff_dotProduct_r2 {n : ℕ} {A B : SymmetricMatrix n} :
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

private lemma dotProduct_conj_mulVec {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (O * A * Oᵀ) *ᵥ v = (Oᵀ *ᵥ v) ⬝ᵥ A *ᵥ (Oᵀ *ᵥ v) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem symmConj_le_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (X Y : SymmetricMatrix n) :
    symmConj (O : Matrix (Fin n) (Fin n) ℝ) X ≤ symmConj (O : Matrix (Fin n) (Fin n) ℝ) Y ↔
      X ≤ Y := by
  rw [symm_le_iff_dotProduct_r2, symm_le_iff_dotProduct_r2]
  have hOO : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.2
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hw := h ((O : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)
    simp only [coe_symmConj, dotProduct_conj_mulVec] at hw
    rwa [Matrix.mulVec_mulVec, hOO, Matrix.one_mulVec] at hw
  · simp only [coe_symmConj, dotProduct_conj_mulVec]; exact h _

/-- If an order embedding `φ : [0, 1] → S_n` fixes `0` and `1` and agrees with orthogonal
conjugation by `O` on every ray `[0, 1] • P` (`P ∈ P_n^1`), then `φ X = O * X * Oᵀ` on
`[0, 1]`. -/
theorem eq_orthogonal_conj_of_ray_conj {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (hray : ∀ (P : RankOneProj n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ =
        t • symmConj (O : Matrix (Fin n) (Fin n) ℝ) P.1) :
    ∀ X : Set.Icc (0 : SymmetricMatrix n) 1,
      (φ X : Matrix (Fin n) (Fin n) ℝ) =
        (O : Matrix (Fin n) (Fin n) ℝ) * X.1 * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let O_inv : Matrix.orthogonalGroup (Fin n) ℝ := O⁻¹
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun X ↦ symmConj (O : Matrix (Fin n) (Fin n) ℝ)ᵀ (φ X)
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    rw [isOrderEmbeddingOn_iff.mp hφ X Y]
    change φ X ≤ φ Y ↔
      symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ X) ≤
        symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ Y)
    exact (symmConj_le_iff O_inv (φ X) (φ Y)).symm
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [ψ, h0]
  have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := by
    change symmConj (O_inv : Matrix (Fin n) (Fin n) ℝ) (φ ⟨1, one_mem_Icc_zero_one⟩) = 1
    rw [h1, symmConj_one_of_mem]
  have hψ_ray : ∀ (P : RankOneProj n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      ψ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = t • P.1 := fun P t ht ↦ by
    simp only [ψ, hray P t ht, symmConj_smul, symmConj_transpose_self]
  intro X
  have h0ψ : 0 ≤ ψ X := by
    calc (0 : SymmetricMatrix n) = ψ ⟨0, zero_mem_Icc_zero_one⟩ := hψ0.symm
      _ ≤ ψ X := (isOrderEmbeddingOn_iff.mp hψ_emb ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  have hψ_le_1 : ψ X ≤ 1 := by
    calc ψ X ≤ ψ ⟨1, one_mem_Icc_zero_one⟩ :=
          (isOrderEmbeddingOn_iff.mp hψ_emb X ⟨1, one_mem_Icc_zero_one⟩).mp X.2.2
      _ = 1 := hψ1
  have hψ_eq : ψ X = X.1 := by
    rw [corollary_equal1 h0ψ X.2.1]; intro P
    have hα_mem : ∀ {Y : SymmetricMatrix n}, 0 ≤ Y → Y ≤ 1 →
        alpha 0 P Y ∈ Set.Icc (0 : ℝ) 1 := fun {Y} h0Y hY1 ↦
      ⟨alpha_nonneg P h0Y, (smul_proj_le_one_iff P _).mp
        (by simpa only [zero_add] using ((le_alpha_iff P h0Y _).mp le_rfl).trans hY1)⟩
    have hiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ alpha 0 P (ψ X) ↔ t ≤ alpha 0 P X.1 := fun t ht ↦ by
      rw [le_alpha_iff P h0ψ, le_alpha_iff P X.2.1]
      simp only [zero_add]
      calc t • P.1 ≤ ψ X
        _ ↔ ψ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ ≤ ψ X := by rw [hψ_ray P t ht]
        _ ↔ (⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ :
              Set.Icc (0 : SymmetricMatrix n) 1) ≤ X :=
            (isOrderEmbeddingOn_iff.mp hψ_emb ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ X).symm
        _ ↔ t • P.1 ≤ X.1 := Iff.rfl
    exact le_antisymm ((hiff _ (hα_mem h0ψ hψ_le_1)).mp le_rfl)
      ((hiff _ (hα_mem X.2.1 X.2.2)).mpr le_rfl)
  have hOO : (O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2
  have hconj := congr_arg (fun Z ↦ ((symmConj (O : Matrix (Fin n) (Fin n) ℝ) Z :
      SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) hψ_eq
  simp only [ψ, coe_symmConj, Matrix.transpose_transpose] at hconj
  calc (φ X : Matrix (Fin n) (Fin n) ℝ)
    _ = ((O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
          (φ X : Matrix (Fin n) (Fin n) ℝ) *
          ((O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
        rw [hOO, Matrix.one_mul, Matrix.mul_one]
    _ = (O : Matrix (Fin n) (Fin n) ℝ) *
          ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (φ X : Matrix (Fin n) (Fin n) ℝ) *
            (O : Matrix (Fin n) (Fin n) ℝ)) *
          (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (O : Matrix (Fin n) (Fin n) ℝ) * X.1 * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := hconj

end OrthogonalConjugationAndRays

section RankOneProjTwoComplement

/-- Orthogonal complement projection `P^⊥ = 1 - P` on `RankOneProj 2`. -/
def perpProj (P : RankOneProj 2) : RankOneProj 2 :=
  ⟨1 - P.1,
    by
      rw [coe_sub_symm, coe_one_symm]
      calc ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P.1) * (1 - P.1)
        _ = 1 - P.1 - P.1 + (P.1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1 := by noncomm_ring
        _ = 1 - P.1 := by rw [P.2.1]; abel,
    by
      have hidem : ((1 - P.1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) * (1 - P.1) =
          1 - P.1 := by
        rw [coe_sub_symm, coe_one_symm]
        calc ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P.1) * (1 - P.1)
          _ = 1 - P.1 - P.1 + (P.1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1 := by noncomm_ring
          _ = 1 - P.1 := by rw [P.2.1]; abel
      have htr : ((1 - P.1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
        rw [coe_sub_symm, coe_one_symm, Matrix.trace_sub, Matrix.trace_one, trace_rankOneProj P]
        norm_num
      have hcast : (((1 - P.1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ).rank : ℝ) = 1 := by
        rw [rank_eq_trace_of_idemp hidem, htr]
      exact Nat.cast_injective (by norm_cast at hcast)⟩

@[simp]
theorem coe_perpProj (P : RankOneProj 2) : (perpProj P).1 = 1 - P.1 := by
  dsimp [perpProj]

theorem perpProj_ortho (P : RankOneProj 2) : AreOrthogonalProj P (perpProj P) := by
  rw [areOrthogonalProj_iff, coe_perpProj, coe_sub_symm, coe_one_symm, Matrix.mul_sub,
    Matrix.mul_one, P.2.1, sub_self]

@[simp]
theorem perpProj_involutive (P : RankOneProj 2) : perpProj (perpProj P) = P := by
  apply Subtype.ext; simp [coe_perpProj]

theorem eq_perpProj_of_areOrthogonalProj {P Q : RankOneProj 2} (hPQ : AreOrthogonalProj P Q) :
    Q = perpProj P := by
  have h1 : (P.1 : Matrix (Fin 2) (Fin 2) ℝ) * Q.1 = 0 := areOrthogonalProj_iff.mp hPQ
  have h2 : (Q.1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1 = 0 := by
    have hT := congr_arg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm P.1).eq,
      (symm_isSymm Q.1).eq] at hT
  let E : SymmetricMatrix 2 := 1 - (P.1 + Q.1)
  have hE_idem : (E : Matrix (Fin 2) (Fin 2) ℝ) * E = E := by
    dsimp only [E]
    rw [coe_sub_symm, coe_one_symm, coe_add_symm]
    calc ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (P.1 + Q.1)) * (1 - (P.1 + Q.1))
      _ = 1 - 2 • ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) + Q.1) +
            ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1 + P.1 * Q.1 + Q.1 * P.1 + Q.1 * Q.1) := by
          noncomm_ring
      _ = 1 - ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) + Q.1) := by
          rw [P.2.1, Q.2.1, h1, h2]; simp [two_smul]; abel
  have hE_tr : (E : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
    dsimp only [E]
    rw [coe_sub_symm, coe_one_symm, coe_add_symm, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_one, trace_rankOneProj P, trace_rankOneProj Q]
    norm_num
  have hE_rk : (E : Matrix (Fin 2) (Fin 2) ℝ).rank = 0 := by
    have hcast : ((E : Matrix (Fin 2) (Fin 2) ℝ).rank : ℝ) = 0 := by
      rw [rank_eq_trace_of_idemp hE_idem, hE_tr]
    exact Nat.cast_injective (by norm_cast at hcast)
  have hE0 : E = 0 := by
    have hrg : LinearMap.range (E : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hE_rk
    apply ext_symm; ext i j
    have hv : (E : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single j 1 = 0 := by
      have hm : (E : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ _) :=
        hrg ▸ ⟨Pi.single j 1, rfl⟩
      simpa [Matrix.mulVecLin_apply] using hm
    simpa [Matrix.mulVec_single] using congr_fun hv i
  apply Subtype.ext; rw [coe_perpProj]
  have hsum : P.1 + Q.1 = 1 :=
    (sub_eq_zero.mp (hE0 : (1 : SymmetricMatrix 2) - (P.1 + Q.1) = 0)).symm
  calc Q.1 = (P.1 + Q.1) - P.1 := (add_sub_cancel_left P.1 Q.1).symm
    _ = 1 - P.1 := by rw [hsum]

private lemma areOrthogonalProj_symm {n : ℕ} {P Q : RankOneProj n}
    (h : AreOrthogonalProj P Q) : AreOrthogonalProj Q P := by
  rw [areOrthogonalProj_iff]
  have hT := congr_arg Matrix.transpose (areOrthogonalProj_iff.mp h)
  rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm P.1).eq,
    (symm_isSymm Q.1).eq] at hT

private lemma unitVec_dotProduct_self_r2 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [dotProduct] using h1

private lemma rankOneProj_eq_of_dot_sq_eq_one {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hdot : (x.ofLp ⬝ᵥ y.ofLp) ^ 2 = 1) :
    rankOneProjOfUnitVec x hx = rankOneProjOfUnitVec y hy := by
  let c : ℝ := x.ofLp ⬝ᵥ y.ofLp
  have hxy_in : ⟪x, y⟫_ℝ = c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, c]; rw [dotProduct_comm]
  have hdiff_sq : ‖x - c • y‖ ^ 2 = 0 := by
    have hx1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hy1 : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hyx : ⟪y, x⟫_ℝ = c := (real_inner_comm x y).trans hxy_in
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hx1, hy1, hxy_in, hyx]
    nlinarith [hdot]
  have hdiff0 : x - c • y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hxeq : x.ofLp = c • y.ofLp := by
    have := congrArg WithLp.ofLp (sub_eq_zero.mp hdiff0); simpa using this
  apply Subtype.ext; apply ext_symm; ext i j
  simp only [coe_rankOneProjOfUnitVec, Matrix.vecMulVec_apply, hxeq, Pi.smul_apply, smul_eq_mul]
  calc (c * y.ofLp i) * (c * y.ofLp j) = c ^ 2 * (y.ofLp i * y.ofLp j) := by ring
    _ = y.ofLp i * y.ofLp j := by rw [hdot, one_mul]

private noncomputable def perpVec2 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-w.ofLp 1, w.ofLp 0]

private lemma perpVec2_props {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    ‖perpVec2 w‖ = 1 ∧ ⟪w, perpVec2 w⟫_ℝ = 0 ∧ w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
  have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using unitVec_dotProduct_self_r2 w hw
  have hnorm : ‖perpVec2 w‖ = 1 := by
    have hsq : ‖perpVec2 w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [perpVec2, star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [hw_sq]
    nlinarith [norm_nonneg (perpVec2 w)]
  have horth : ⟪w, perpVec2 w⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [perpVec2, star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  exact ⟨hnorm, horth, hw_sq⟩

private noncomputable def circleUnitVec2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_circleUnitVec2 (θ : ℝ) : ‖circleUnitVec2 θ‖ = 1 := by
  have hsq : ‖circleUnitVec2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [circleUnitVec2, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circleUnitVec2 θ)]

private noncomputable def circleProj2 (θ : ℝ) : RankOneProj 2 :=
  rankOneProjOfUnitVec (circleUnitVec2 θ) (norm_circleUnitVec2 θ)

private lemma three_distinct_rankOneProj2 :
    circleProj2 0 ≠ circleProj2 (Real.pi / 4) ∧
    circleProj2 0 ≠ circleProj2 (Real.pi / 2) ∧
    circleProj2 (Real.pi / 4) ≠ circleProj2 (Real.pi / 2) := by
  have entry00 : ∀ {θ₁ θ₂ : ℝ}, circleProj2 θ₁ = circleProj2 θ₂ →
      Real.cos θ₁ ^ 2 = Real.cos θ₂ ^ 2 := fun h ↦ by
    have hM := congr_fun (congr_fun (congr_arg (fun R : RankOneProj 2 ↦
      (R.1 : Matrix (Fin 2) (Fin 2) ℝ)) h) 0) 0
    simpa [circleProj2, coe_rankOneProjOfUnitVec, circleUnitVec2, sq] using hM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := entry00 h
    rw [Real.cos_zero, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at h0
    norm_num at h0
  · have h0 := entry00 h; rw [Real.cos_zero, Real.cos_pi_div_two] at h0; norm_num at h0
  · have h0 := entry00 h
    rw [Real.cos_pi_div_four, Real.cos_pi_div_two, div_pow, Real.sq_sqrt (by norm_num)] at h0
    norm_num at h0

end RankOneProjTwoComplement

section PropositionNiceTwoHelpers

private lemma rankOneProjOfUnitVec_mulVec_self_r2 {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
  ext i; simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hsum : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
      x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = x.ofLp i
  rw [unitVec_dotProduct_self_r2 x hx, mul_one]

private lemma rankOneProjOfUnitVec_mulVec_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) (w : Fin n → ℝ) :
    ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w =
      (x.ofLp ⬝ᵥ w) • x.ofLp := by
  have _ := hx
  rw [coe_rankOneProjOfUnitVec]; ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma smul_le_smul_left_r2 {n : ℕ} {X : SymmetricMatrix n} (hX : 0 ≤ X)
    {a b : ℝ} (hab : a ≤ b) : a • X ≤ b • X := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← sub_smul]
  exact (by simpa using symm_le_iff.mp hX : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul
    (sub_nonneg.mpr hab)

private lemma scalar_mem_openMatrixInterval_r2 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (c • (1 : SymmetricMatrix 2)) ∈ OpenMatrixInterval (0 : SymmetricMatrix 2) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, ?_⟩
  · simpa [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm] using Matrix.PosDef.one.smul hc0
  · have hmat : ((1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) -
        (c • (1 : SymmetricMatrix 2) : SymmetricMatrix 2) = (1 - c) • 1 := by
      ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr hc1)

private lemma scalar_strictlyLoewnerLT_r2 {a b : ℝ} (hab : a < b) :
    StrictlyLoewnerLT (a • (1 : SymmetricMatrix 2)) (b • 1) := by
  rw [strictlyLoewnerLT_iff]
  have hmat : ((b • (1 : SymmetricMatrix 2) : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) -
      (a • (1 : SymmetricMatrix 2) : SymmetricMatrix 2) = (b - a) • 1 := by
    ext i j; simp; ring
  rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr hab)

private lemma proj_comb_mem_Icc_zero_one {P : RankOneProj 2} {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    p • P.1 + q • (perpProj P).1 ∈ Set.Icc (0 : SymmetricMatrix 2) 1 := by
  refine ⟨add_nonneg (smul_proj_mem_Icc_zero_one P hp).1
      (smul_proj_mem_Icc_zero_one (perpProj P) hq).1, ?_⟩
  have hp_le : p • P.1 ≤ P.1 :=
    (smul_le_smul_left_r2 P.2.nonneg hp.2).trans_eq (one_smul ℝ P.1)
  have hq_le : q • (perpProj P).1 ≤ (perpProj P).1 :=
    (smul_le_smul_left_r2 (perpProj P).2.nonneg hq.2).trans_eq (one_smul ℝ _)
  have hsum_id : P.1 + (perpProj P).1 = 1 := by simp [coe_perpProj]
  exact (add_le_add hp_le hq_le).trans_eq hsum_id

private lemma one_proj_add_smul_mem_Icc_zero_one {P : RankOneProj 2} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    P.1 + q • (perpProj P).1 ∈ Set.Icc (0 : SymmetricMatrix 2) 1 := by
  simpa only [one_smul] using proj_comb_mem_Icc_zero_one ⟨zero_le_one, le_rfl⟩ hq

private lemma proj_comb_pos {P : RankOneProj 2} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictlyLoewnerLT 0 (p • P.1 + q • (perpProj P).1) := by
  let m : ℝ := min p q
  have hsum_id : P.1 + (perpProj P).1 = 1 := by simp [coe_perpProj]
  have hm_le : m • (1 : SymmetricMatrix 2) ≤ p • P.1 + q • (perpProj P).1 := by
    calc m • (1 : SymmetricMatrix 2) = m • (P.1 + (perpProj P).1) := by rw [hsum_id]
      _ = m • P.1 + m • (perpProj P).1 := smul_add _ _ _
      _ ≤ p • P.1 + q • (perpProj P).1 := add_le_add
          (smul_le_smul_left_r2 P.2.nonneg (min_le_left p q))
          (smul_le_smul_left_r2 (perpProj P).2.nonneg (min_le_right p q))
  have h0m : StrictlyLoewnerLT (0 : SymmetricMatrix 2) (m • 1) := by
    rw [← smul_zero m]; exact strictlyLoewnerLT_zero_one.smul_pos (lt_min hp hq)
  exact h0m.trans_le hm_le

private lemma proj_comb_openMatrixInterval {P : RankOneProj 2} {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    p • P.1 + q • (perpProj P).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix 2) 1 := by
  rw [mem_openMatrixInterval_iff]
  refine ⟨proj_comb_pos hp.1 hq.1, ?_⟩
  have h1 := proj_comb_pos (P := P) (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hdiff : ((1 - p) • P.1 + (1 - q) • (perpProj P).1) =
      1 - (p • P.1 + q • (perpProj P).1) := by
    have hsum_id : P.1 + (perpProj P).1 = 1 := by simp [coe_perpProj]
    rw [← hsum_id]; ext i j; simp; ring
  rw [hdiff] at h1; simpa [strictlyLoewnerLT_iff] using h1

private lemma proj_comb_strictlyLoewnerLT {P : RankOneProj 2} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) :
    StrictlyLoewnerLT (a₁ • P.1 + b₁ • (perpProj P).1)
      (a₂ • P.1 + b₂ • (perpProj P).1) := by
  have hpos := proj_comb_pos (P := P) (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hdiff : ((a₂ - a₁) • P.1 + (b₂ - b₁) • (perpProj P).1 : SymmetricMatrix 2) =
      (a₂ • P.1 + b₂ • (perpProj P).1) - (a₁ • P.1 + b₁ • (perpProj P).1) := by
    ext i j; simp; ring
  rw [hdiff] at hpos; simpa [strictlyLoewnerLT_iff] using hpos

private lemma alpha_zero_proj_comb (P Q : RankOneProj 2) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    alpha 0 Q (p • P.1 + q • (perpProj P).1) =
      (p⁻¹ * ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * Q.1).trace +
        q⁻¹ * (1 - ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * Q.1).trace))⁻¹ := by
  let M : SymmetricMatrix 2 := p • P.1 + q • (perpProj P).1
  obtain ⟨halpha, _⟩ := alpha_eq_inv_trace_of_strictlyLoewnerLT (proj_comb_pos (P := P) hp hq) Q
  rw [coe_zero_symm, sub_zero] at halpha
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := p⁻¹ • P.1 + q⁻¹ • (perpProj P).1
  have hPQ0 : (P.1 : Matrix (Fin 2) (Fin 2) ℝ) * (perpProj P).1 = 0 :=
    areOrthogonalProj_iff.mp (perpProj_ortho P)
  have hQP0 : ((perpProj P).1 : Matrix (Fin 2) (Fin 2) ℝ) * P.1 = 0 := by
    have hT := congr_arg Matrix.transpose hPQ0
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm P.1).eq,
      (symm_isSymm (perpProj P).1).eq] at hT
  have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) * Minv = 1 := by
    dsimp only [M, Minv]
    rw [coe_add_symm, coe_smul_symm, coe_smul_symm, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      P.2.1, (perpProj P).2.1, hPQ0, hQP0, smul_zero, smul_zero, smul_zero, smul_zero,
      add_zero, zero_add, smul_smul, smul_smul, mul_inv_cancel₀ hp.ne',
      mul_inv_cancel₀ hq.ne', one_smul, one_smul]
    change (P.1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - P.1) = 1; abel
  rw [halpha, Matrix.inv_eq_right_inv hmul]
  dsimp only [Minv]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, coe_perpProj, coe_sub_symm, coe_one_symm,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_rankOneProj Q]

private lemma eq_of_continuousAt_le_iff {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hg_cont : ContinuousAt g t) (s : ℝ)
    (hiff : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ s ↔ r ≤ t) : g t = s := by
  refine le_antisymm ((hiff t ⟨ht.1.le, ht.2.le⟩).mpr le_rfl) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (s - g t) (sub_pos.mpr hlt)
  let r : ℝ := min ((t + 1) / 2) (t + δ / 2)
  have hr_gt : t < r := lt_min (by linarith [ht.2]) (by linarith)
  have hr_lt_1 : r < 1 := (min_le_left _ _).trans_lt (by linarith [ht.2])
  have hr_dist : dist r t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    linarith [min_le_right ((t + 1) / 2) (t + δ / 2)]
  have hgr_lt : g r < s := by
    have hd := hδ hr_dist; rw [Real.dist_eq, abs_lt] at hd; linarith
  have hrt : r ≤ t := (hiff r ⟨ht.1.le.trans hr_gt.le, hr_lt_1.le⟩).mp hgr_lt.le
  linarith

private lemma smul_proj_le_linComb_ortho_iff {n : ℕ} {P Q : RankOneProj n}
    (hPQ : AreOrthogonalProj P Q) {a b c : ℝ} (hc : 0 ≤ c) :
    a • P.1 ≤ b • P.1 + c • Q.1 ↔ a ≤ b := by
  refine ⟨fun hle ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
    have hPx := rankOneProjOfUnitVec_mulVec_self_r2 x hx
    have hQx : (Q.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = 0 := by
      have h0_mul := areOrthogonalProj_iff.mp hPQ
      have hT := congr_arg Matrix.transpose h0_mul
      rw [Matrix.transpose_mul, Matrix.transpose_zero,
        (symm_isSymm (rankOneProjOfUnitVec x hx).1).eq, (symm_isSymm Q.1).eq] at hT
      have hmul := congr_arg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A *ᵥ x.ofLp) hT
      rwa [← Matrix.mulVec_mulVec, hPx, Matrix.zero_mulVec] at hmul
    have hq := symm_le_iff_dotProduct_r2.mp hle x.ofLp
    simp only [coe_smul_symm, coe_add_symm, Matrix.smul_mulVec, Matrix.add_mulVec, hPx, hQx,
      smul_zero, add_zero, dotProduct_smul, smul_eq_mul, unitVec_dotProduct_self_r2 x hx,
      mul_one] at hq
    exact hq
  · have hcQ : 0 ≤ c • Q.1 := by simpa using smul_le_smul_left_r2 Q.2.nonneg hc
    exact (smul_le_smul_left_r2 P.2.nonneg hab).trans (le_add_of_nonneg_right hcQ)

private lemma tendsto_one_div_add_two_atTop :
    Filter.Tendsto (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) Filter.atTop (nhds 0) := by
  rw [show (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) by
    ext k; push_cast; ring]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)

private lemma exists_mem_dense_Ioo {C₀ : Set ℝ}
    (hcount : (Set.Ioo (0 : ℝ) 1 \ C₀).Countable) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ r ∈ C₀, r ∈ Set.Ioo a b := by
  have hdense : Dense (Set.Ioo (0 : ℝ) 1 \ C₀)ᶜ := hcount.dense_compl ℝ
  obtain ⟨r, hr_comp, hr_ab⟩ :=
    hdense.exists_mem_open (isOpen_Ioo : IsOpen (Set.Ioo a b))
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  refine ⟨r, ?_, hr_ab⟩
  by_contra hnot; exact hr_comp ⟨⟨ha.trans_lt hr_ab.1, hr_ab.2.trans_le hb⟩, hnot⟩

private lemma exists_seq_mem_C0_left {C₀ : Set ℝ}
    (hcount : (Set.Ioo (0 : ℝ) 1 \ C₀).Countable) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (ht1 : t ≤ 1) :
    ∃ seq : ℕ → ℝ, (∀ k : ℕ, seq k ∈ C₀ ∧ seq k ∈ Set.Ioo a t) ∧
      Filter.Tendsto seq Filter.atTop (nhds t) := by
  have hex : ∀ k : ℕ, ∃ r ∈ C₀, r ∈ Set.Ioo (max a (t - 1 / (k + 2 : ℝ))) t := fun k ↦
    exists_mem_dense_Ioo hcount (le_max_of_le_left ha)
      (max_lt hat (sub_lt_self t (by positivity))) ht1
  choose seq hseq_C₀ hseq_mem using hex
  refine ⟨seq, fun k ↦ ⟨hseq_C₀ k, (le_max_left _ _).trans_lt (hseq_mem k).1, (hseq_mem k).2⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_two_atTop) tendsto_const_nhds
    (fun k ↦ ((le_max_right a (t - 1 / (k + 2 : ℝ))).trans_lt (hseq_mem k).1).le)
    (fun k ↦ (hseq_mem k).2.le)

private lemma exists_seq_mem_C0_right {C₀ : Set ℝ}
    (hcount : (Set.Ioo (0 : ℝ) 1 \ C₀).Countable) {t b : ℝ} (ht0 : 0 ≤ t) (htb : t < b)
    (hb1 : b ≤ 1) :
    ∃ seq : ℕ → ℝ, (∀ k : ℕ, seq k ∈ C₀ ∧ seq k ∈ Set.Ioo t b) ∧
      Filter.Tendsto seq Filter.atTop (nhds t) := by
  have hex : ∀ k : ℕ, ∃ r ∈ C₀, r ∈ Set.Ioo t (min b (t + 1 / (k + 2 : ℝ))) := fun k ↦
    exists_mem_dense_Ioo hcount ht0
      (lt_min htb (lt_add_of_pos_right t (by positivity))) ((min_le_left _ _).trans hb1)
  choose seq hseq_C₀ hseq_mem using hex
  refine ⟨seq, fun k ↦ ⟨hseq_C₀ k, (hseq_mem k).1, (hseq_mem k).2.trans_le (min_le_left _ _)⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add tendsto_one_div_add_two_atTop)
    (fun k ↦ (hseq_mem k).1.le)
    (fun k ↦ ((hseq_mem k).2.trans_le (min_le_right b (t + 1 / (k + 2 : ℝ)))).le)

private lemma exists_rankOneProj2_trace_eq (P Q R : RankOneProj 2) :
    ∃ P' : RankOneProj 2,
      ((P'.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace =
        ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * Q.1).trace := by
  obtain ⟨u, hu, rfl⟩ := exists_unitVec_eq_rankOneProj P
  obtain ⟨y, hy, rfl⟩ := exists_unitVec_eq_rankOneProj Q
  obtain ⟨x, hx, rfl⟩ := exists_unitVec_eq_rankOneProj R
  obtain ⟨hy_perp, hy_orth, hy_sq⟩ := perpVec2_props hy
  obtain ⟨hx_perp, hx_orth, _⟩ := perpVec2_props hx
  have hu_sq := (perpVec2_props hu).2.2
  let c₁ : ℝ := u.ofLp ⬝ᵥ y.ofLp
  let c₂ : ℝ := u.ofLp ⬝ᵥ (perpVec2 y).ofLp
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    calc c₁ ^ 2 + c₂ ^ 2
      _ = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
          simp only [c₁, c₂, perpVec2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]; ring
      _ = 1 := by rw [hu_sq, hy_sq, mul_one]
  let v : EuclideanSpace ℝ (Fin 2) := c₁ • x + c₂ • perpVec2 x
  have hv_norm : ‖v‖ = 1 := by
    have hx_orth' : ⟪perpVec2 x, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx_orth
    have hx_sq' : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hxp_sq' : ⟪perpVec2 x, perpVec2 x⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hx_perp, one_pow]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hx_sq', hxp_sq', hx_orth, hx_orth']
      nlinarith [hc_sq]
    nlinarith [norm_nonneg v]
  refine ⟨rankOneProjOfUnitVec v hv_norm, ?_⟩
  rw [trace_mul_rankOneProjOfUnitVec_pair, trace_mul_rankOneProjOfUnitVec_pair]
  have hdot : v.ofLp ⬝ᵥ x.ofLp = c₁ := by
    have h1 : ⟪v, x⟫_ℝ = c₁ := by
      have hx_orth' : ⟪perpVec2 x, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx_orth
      have hx_sq' : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
      simp only [v, inner_add_left, inner_smul_left, RCLike.conj_to_real, hx_sq', hx_orth']; ring
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm]; simpa [dotProduct] using h1
  rw [hdot]

private lemma nice2_one_diag_of_continuousAt
    {φ : Set.Icc (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    {varphi : RankOneProj 2 → RankOneProj 2} {f : RankOneProj 2 → ℝ → ℝ}
    (hvarphi_perp : ∀ P : RankOneProj 2, varphi (perpProj P) = perpProj (varphi P))
    (hf : ∀ P : RankOneProj 2,
      φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    (P : RankOneProj 2) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hq_cont : ContinuousAt (f (perpProj P)) q) :
    φ ⟨P.1 + q • (perpProj P).1,
      one_proj_add_smul_mem_Icc_zero_one ⟨hq.1.le, hq.2.le⟩⟩ =
      (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1 := by
  let M : SymmetricMatrix 2 := φ ⟨P.1 + q • (perpProj P).1,
    one_proj_add_smul_mem_Icc_zero_one ⟨hq.1.le, hq.2.le⟩⟩
  have hP_le_M : (varphi P).1 ≤ M := by
    rw [← (hf P).1]
    exact (isOrderEmbeddingOn_iff.mp hφ ⟨P.1, proj_mem_Icc_zero_one P⟩ _).mp
      (le_add_of_nonneg_right (smul_proj_mem_Icc_zero_one (perpProj P) ⟨hq.1.le, hq.2.le⟩).1)
  have hM_le_1 : M ≤ 1 := by
    rw [← h1]
    exact (isOrderEmbeddingOn_iff.mp hφ _ ⟨1, one_mem_Icc_zero_one⟩).mp
      (one_proj_add_smul_mem_Icc_zero_one ⟨hq.1.le, hq.2.le⟩).2
  obtain ⟨s, _, hs_eq⟩ := eq_smul_rankOneProj_of_le (R := perpProj (varphi P))
    (sub_nonneg.mpr hP_le_M)
    (by rw [coe_perpProj]; exact sub_le_sub_right hM_le_1 (varphi P).1)
  have hM_eq : M = (varphi P).1 + s • (perpProj (varphi P)).1 := by
    calc M = M - (varphi P).1 + (varphi P).1 := (sub_add_cancel M _).symm
      _ = s • (perpProj (varphi P)).1 + (varphi P).1 := by rw [hs_eq]
      _ = (varphi P).1 + s • (perpProj (varphi P)).1 := add_comm _ _
  have hiff : ∀ r ∈ Set.Icc (0 : ℝ) 1, f (perpProj P) r ≤ s ↔ r ≤ q := fun r hr ↦ by
    calc f (perpProj P) r ≤ s
      _ ↔ f (perpProj P) r • (perpProj (varphi P)).1 ≤
            s • (perpProj (varphi P)).1 + (1 : ℝ) • (varphi P).1 :=
          (smul_proj_le_linComb_ortho_iff (areOrthogonalProj_symm (perpProj_ortho (varphi P)))
            zero_le_one).symm
      _ ↔ f (perpProj P) r • (varphi (perpProj P)).1 ≤ M := by
          rw [one_smul, hvarphi_perp P, hM_eq, add_comm]
      _ ↔ φ ⟨r • (perpProj P).1, smul_proj_mem_Icc_zero_one (perpProj P) hr⟩ ≤ M := by
          rw [(hf (perpProj P)).2 r hr]
      _ ↔ r • (perpProj P).1 ≤ P.1 + q • (perpProj P).1 :=
          (isOrderEmbeddingOn_iff.mp hφ _ _).symm
      _ ↔ r • (perpProj P).1 ≤ q • (perpProj P).1 + (1 : ℝ) • P.1 := by
          rw [one_smul, add_comm]
      _ ↔ r ≤ q :=
          smul_proj_le_linComb_ortho_iff (areOrthogonalProj_symm (perpProj_ortho P)) zero_le_one
  change M = (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1
  rw [hM_eq, eq_of_continuousAt_le_iff hq hq_cont s hiff]

private lemma nice2_step_on_C0
    {φ : Set.Icc (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    {varphi : RankOneProj 2 → RankOneProj 2} {f : RankOneProj 2 → ℝ → ℝ}
    (hvarphi_inj : Function.Injective varphi)
    (hvarphi_perp : ∀ P : RankOneProj 2, varphi (perpProj P) = perpProj (varphi P))
    (hf : ∀ P : RankOneProj 2,
      StrictMonoOn (f P) (Set.Icc 0 1) ∧
      Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f P 0 = 0 ∧ f P 1 = 1 ∧
      φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    {C₀ : Set ℝ}
    (hC₀_mem : ∀ t ∈ C₀, t ∈ Set.Ioo (0 : ℝ) 1)
    (hC₀_seq : ∀ (t : ℝ) (ht : t ∈ C₀) (Aseq : ℕ → Set.Icc (0 : SymmetricMatrix 2) 1),
      (∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval 0 1) →
      Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds (t • 1)) →
      Filter.Tendsto (fun k ↦ φ (Aseq k)) Filter.atTop
        (nhds (φ ⟨t • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one
          ⟨(hC₀_mem t ht).1.le, (hC₀_mem t ht).2.le⟩⟩))) :
    (∀ P : RankOneProj 2, ∀ t ∈ C₀, ContinuousAt (f P) t) ∧
    (∀ (P : RankOneProj 2) (p : ℝ) (hp : p ∈ C₀) (q : ℝ) (hq : q ∈ C₀),
      φ ⟨p • P.1 + q • (perpProj P).1,
        proj_comb_mem_Icc_zero_one ⟨(hC₀_mem p hp).1.le, (hC₀_mem p hp).2.le⟩
          ⟨(hC₀_mem q hq).1.le, (hC₀_mem q hq).2.le⟩⟩ =
        f P p • (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1) ∧
    (∀ p ∈ C₀, ∀ P Q : RankOneProj 2, f P p = f Q p) := by
  have hcont_at_C₀ : ∀ P : RankOneProj 2, ∀ t (htC : t ∈ C₀), ContinuousAt (f P) t :=
    fun P t htC ↦ by
      obtain ⟨ht0, ht1⟩ := hC₀_mem t htC
      let δ : ℝ := min (t / 2) ((1 - t) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      let ε : ℕ → ℝ := fun k ↦ δ / (k + 2 : ℝ)
      have hε_bounds : ∀ k : ℕ, 0 < t - ε k ∧ t - ε k < t ∧ t < t + ε k ∧ t + ε k < 1 :=
        fun k ↦ by
          have hk2 : (2 : ℝ) ≤ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hε_pos : 0 < ε k := by dsimp [ε]; positivity
          have hε_le : ε k ≤ δ / 2 := div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hk2
          exact ⟨by linarith [min_le_left (t / 2) ((1 - t) / 2)], by linarith, by linarith,
            by linarith [min_le_right (t / 2) ((1 - t) / 2)]⟩
      let Aseq : ℕ → Set.Icc (0 : SymmetricMatrix 2) 1 := fun k ↦
        ⟨(t - ε k) • 1, openMatrixInterval_subset_Icc 0 1
          (scalar_mem_openMatrixInterval_r2 (hε_bounds k).1 ((hε_bounds k).2.1.trans ht1))⟩
      let Bseq : ℕ → Set.Icc (0 : SymmetricMatrix 2) 1 := fun k ↦
        ⟨(t + ε k) • 1, openMatrixInterval_subset_Icc 0 1
          (scalar_mem_openMatrixInterval_r2 (ht0.trans (hε_bounds k).2.2.1)
            (hε_bounds k).2.2.2)⟩
      have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
        simpa [ε, div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_one_div_add_two_atTop
      have hAseq_lim : Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds (t • 1)) := by
        simpa [Aseq] using (tendsto_const_nhds.sub hε_lim).smul tendsto_const_nhds
      have hBseq_lim : Filter.Tendsto (fun k ↦ (Bseq k).1) Filter.atTop (nhds (t • 1)) := by
        simpa [Bseq] using (tendsto_const_nhds.add hε_lim).smul tendsto_const_nhds
      have hA_mem : ∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix 2) 1 :=
        fun k ↦ scalar_mem_openMatrixInterval_r2 (hε_bounds k).1 ((hε_bounds k).2.1.trans ht1)
      have hB_mem : ∀ k : ℕ, (Bseq k).1 ∈ OpenMatrixInterval (0 : SymmetricMatrix 2) 1 :=
        fun k ↦ scalar_mem_openMatrixInterval_r2 (ht0.trans (hε_bounds k).2.2.1)
          (hε_bounds k).2.2.2
      have hkd := corollary_kdajbuze hφ h0 hcont0 P (hf P).1 (hf P).2.1 (hf P).2.2.2.2.2
        (scalar_mem_openMatrixInterval_r2 ht0 ht1) hA_mem hB_mem
        (fun k ↦ scalar_strictlyLoewnerLT_r2 (hε_bounds k).2.1)
        (fun k ↦ scalar_strictlyLoewnerLT_r2 (hε_bounds k).2.2.1)
        hAseq_lim hBseq_lim (hC₀_seq t htC Aseq hA_mem hAseq_lim)
        (hC₀_seq t htC Bseq hB_mem hBseq_lim)
      rw [alpha_zero_smul_one P ht0] at hkd
      exact hkd.1
  have hdiag : ∀ (P : RankOneProj 2) (p : ℝ) (hpC : p ∈ C₀) (q : ℝ) (hqC : q ∈ C₀),
      φ ⟨p • P.1 + q • (perpProj P).1,
        proj_comb_mem_Icc_zero_one ⟨(hC₀_mem p hpC).1.le, (hC₀_mem p hpC).2.le⟩
          ⟨(hC₀_mem q hqC).1.le, (hC₀_mem q hqC).2.le⟩⟩ =
        f P p • (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1 :=
    fun P p hpC q hqC ↦ by
      obtain ⟨hp0, hp1⟩ := hC₀_mem p hpC
      obtain ⟨hq0, hq1⟩ := hC₀_mem q hqC
      let N : SymmetricMatrix 2 := φ ⟨p • P.1 + q • (perpProj P).1,
        proj_comb_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩ ⟨hq0.le, hq1.le⟩⟩
      let b : ℝ := f (perpProj P) q
      have hb_nonneg : 0 ≤ b := ((hf (perpProj P)).2.1 ⟨hq0.le, hq1.le⟩).1
      have hb_le_N : b • (perpProj (varphi P)).1 ≤ N := by
        rw [← hvarphi_perp P, ← (hf (perpProj P)).2.2.2.2.2 q ⟨hq0.le, hq1.le⟩]
        exact (isOrderEmbeddingOn_iff.mp hφ _ _).mp
          (le_add_of_nonneg_left (smul_proj_mem_Icc_zero_one P ⟨hp0.le, hp1.le⟩).1)
      have hN_le_1q : N ≤ (varphi P).1 + b • (perpProj (varphi P)).1 := by
        rw [← nice2_one_diag_of_continuousAt hφ h1 hvarphi_perp
          (fun R ↦ ⟨(hf R).2.2.2.2.1, (hf R).2.2.2.2.2⟩) P ⟨hq0, hq1⟩
          (hcont_at_C₀ (perpProj P) q hqC)]
        refine (isOrderEmbeddingOn_iff.mp hφ _ _).mp ?_
        change p • P.1 + q • (perpProj P).1 ≤ P.1 + q • (perpProj P).1
        exact add_le_add
          ((smul_le_smul_left_r2 P.2.nonneg hp1.le).trans_eq (one_smul ℝ P.1)) le_rfl
      obtain ⟨r, _, hr_eq⟩ := eq_smul_rankOneProj_of_le (R := varphi P) (sub_nonneg.mpr hb_le_N)
        (by
          simpa [add_sub_cancel_right] using
            sub_le_sub_right hN_le_1q (b • (perpProj (varphi P)).1))
      have hN_eq : N = r • (varphi P).1 + b • (perpProj (varphi P)).1 := by
        calc N = N - b • (perpProj (varphi P)).1 + b • (perpProj (varphi P)).1 :=
              (sub_add_cancel N _).symm
          _ = r • (varphi P).1 + b • (perpProj (varphi P)).1 := by rw [hr_eq]
      have hiff : ∀ u ∈ Set.Icc (0 : ℝ) 1, f P u ≤ r ↔ u ≤ p := fun u hu ↦ by
        calc f P u ≤ r
          _ ↔ f P u • (varphi P).1 ≤ r • (varphi P).1 + b • (perpProj (varphi P)).1 :=
              (smul_proj_le_linComb_ortho_iff (perpProj_ortho (varphi P)) hb_nonneg).symm
          _ ↔ f P u • (varphi P).1 ≤ N := by rw [hN_eq]
          _ ↔ φ ⟨u • P.1, smul_proj_mem_Icc_zero_one P hu⟩ ≤ N := by
              rw [(hf P).2.2.2.2.2 u hu]
          _ ↔ u • P.1 ≤ p • P.1 + q • (perpProj P).1 :=
              (isOrderEmbeddingOn_iff.mp hφ _ _).symm
          _ ↔ u ≤ p := smul_proj_le_linComb_ortho_iff (perpProj_ortho P) hq0.le
      change N = f P p • (varphi P).1 + b • (perpProj (varphi P)).1
      rw [hN_eq, ← eq_of_continuousAt_le_iff ⟨hp0, hp1⟩ (hcont_at_C₀ P p hpC) r hiff]
  have hindep : ∀ p (hpC : p ∈ C₀), ∀ P Q : RankOneProj 2, f P p = f Q p := fun p hpC P Q ↦ by
    obtain ⟨hp0, hp1⟩ := hC₀_mem p hpC
    have hp_eq : ∀ R : RankOneProj 2,
        φ ⟨p • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩⟩ =
          f R p • (varphi R).1 + f (perpProj R) p • (perpProj (varphi R)).1 := fun R ↦ by
      have hφ_eq : φ ⟨p • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩⟩ =
          φ ⟨p • R.1 + p • (perpProj R).1,
            proj_comb_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩ ⟨hp0.le, hp1.le⟩⟩ :=
        congrArg φ (Subtype.ext (show p • 1 = p • R.1 + p • (perpProj R).1 by
          rw [← smul_add]; simp [coe_perpProj]))
      rw [hφ_eq]; exact hdiag R p hpC p hpC
    have hex_R : ∃ R : RankOneProj 2, varphi R ≠ varphi P ∧ varphi R ≠ perpProj (varphi P) := by
      by_contra hnot; push Not at hnot
      have h2 := fun T ↦ Classical.or_iff_not_imp_left.mpr (hnot T)
      rcases h2 (circleProj2 0) with ha | ha <;>
        rcases h2 (circleProj2 (Real.pi / 4)) with hb | hb <;>
        rcases h2 (circleProj2 (Real.pi / 2)) with hc | hc
      · exact three_distinct_rankOneProj2.1 (hvarphi_inj (ha.trans hb.symm))
      · exact three_distinct_rankOneProj2.1 (hvarphi_inj (ha.trans hb.symm))
      · exact three_distinct_rankOneProj2.2.1 (hvarphi_inj (ha.trans hc.symm))
      · exact three_distinct_rankOneProj2.2.2 (hvarphi_inj (hb.trans hc.symm))
      · exact three_distinct_rankOneProj2.2.2 (hvarphi_inj (hb.trans hc.symm))
      · exact three_distinct_rankOneProj2.2.1 (hvarphi_inj (ha.trans hc.symm))
      · exact three_distinct_rankOneProj2.1 (hvarphi_inj (ha.trans hb.symm))
      · exact three_distinct_rankOneProj2.1 (hvarphi_inj (ha.trans hb.symm))
    obtain ⟨R, hRP, hRP_perp⟩ := hex_R
    have hM_eq := (hp_eq P).symm.trans (hp_eq R)
    obtain ⟨u, hu, hu_eq⟩ := exists_rankOneProjOfUnitVec (varphi P)
    obtain ⟨u_perp, hu_perp, hu_perp_eq⟩ := exists_rankOneProjOfUnitVec (perpProj (varphi P))
    obtain ⟨v, hv, hv_eq⟩ := exists_rankOneProjOfUnitVec (varphi R)
    have hu_u_perp : u.ofLp ⬝ᵥ u_perp.ofLp = 0 := by
      have h0_mul := areOrthogonalProj_iff.mp (perpProj_ortho (varphi P))
      have htr := congr_arg Matrix.trace h0_mul
      rw [Matrix.trace_zero, hu_perp_eq, hu_eq, trace_mul_rankOneProjOfUnitVec_pair] at htr
      exact sq_eq_zero_iff.mp htr
    have hu_perp_u : u_perp.ofLp ⬝ᵥ u.ofLp = 0 := (dotProduct_comm _ _).trans hu_u_perp
    have hA_mulVec : ∀ w : Fin 2 → ℝ,
        ((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = (u.ofLp ⬝ᵥ w) • u.ofLp := fun w ↦ by
      rw [hu_eq]; exact rankOneProjOfUnitVec_mulVec_eq u hu w
    have hAperp_mulVec : ∀ w : Fin 2 → ℝ,
        ((perpProj (varphi P)).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w =
          (u_perp.ofLp ⬝ᵥ w) • u_perp.ofLp := fun w ↦ by
      rw [hu_perp_eq]; exact rankOneProjOfUnitVec_mulVec_eq u_perp hu_perp w
    have hv_decomp : v.ofLp = (u.ofLp ⬝ᵥ v.ofLp) • u.ofLp +
        (u_perp.ofLp ⬝ᵥ v.ofLp) • u_perp.ofLp := by
      have hsum : ((varphi P).1 + (perpProj (varphi P)).1 : SymmetricMatrix 2) = 1 := by
        simp [coe_perpProj]
      calc v.ofLp = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp := (Matrix.one_mulVec v.ofLp).symm
        _ = ((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp +
              ((perpProj (varphi P)).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp := by
            rw [← coe_one_symm, ← hsum, coe_add_symm, Matrix.add_mulVec]
        _ = _ := by rw [hA_mulVec, hAperp_mulVec]
    have hdot_nz : ∀ (w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ = 1) (T : RankOneProj 2),
        T = rankOneProjOfUnitVec w hw → varphi R ≠ T →
        v.ofLp = (w.ofLp ⬝ᵥ v.ofLp) • w.ofLp → False := fun w hw T hT hne hv_w ↦ by
      have hsq : (w.ofLp ⬝ᵥ v.ofLp) ^ 2 = 1 := by
        have hvv := unitVec_dotProduct_self_r2 v hv
        conv_lhs at hvv => rw [hv_w]
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          unitVec_dotProduct_self_r2 w hw, mul_one] at hvv
        nlinarith
      rw [dotProduct_comm] at hsq
      exact hne (by rw [hv_eq, hT]; exact rankOneProj_eq_of_dot_sq_eq_one hv hw hsq)
    have huv_ne : u.ofLp ⬝ᵥ v.ofLp ≠ 0 := fun hz ↦
      hdot_nz u_perp hu_perp (perpProj (varphi P)) hu_perp_eq hRP_perp
        (by simpa [hz] using hv_decomp)
    have huperp_v_ne : u_perp.ofLp ⬝ᵥ v.ofLp ≠ 0 := fun hz ↦
      hdot_nz u hu (varphi P) hu_eq hRP (by simpa [hz] using hv_decomp)
    have hRv : ((varphi R).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp = v.ofLp := by
      rw [hv_eq]; exact rankOneProjOfUnitVec_mulVec_self_r2 v hv
    have hRperp_v : ((perpProj (varphi R)).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp = 0 := by
      rw [coe_perpProj, coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec, hRv,
        sub_self]
    have hMv_eq := congr_arg (fun M : SymmetricMatrix 2 ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) hM_eq
    simp only [coe_add_symm, coe_smul_symm, Matrix.add_mulVec, Matrix.smul_mulVec,
      hA_mulVec, hAperp_mulVec, hRv, hRperp_v, smul_zero, add_zero] at hMv_eq
    have hdot1 := congr_arg (fun w : Fin 2 → ℝ ↦ u.ofLp ⬝ᵥ w) hMv_eq
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, unitVec_dotProduct_self_r2 u hu,
      hu_u_perp, mul_zero, add_zero, mul_one] at hdot1
    have hdot2 := congr_arg (fun w : Fin 2 → ℝ ↦ u_perp.ofLp ⬝ᵥ w) hMv_eq
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
      unitVec_dotProduct_self_r2 u_perp hu_perp, hu_perp_u, mul_zero, zero_add, mul_one] at hdot2
    have hfp_eq : f P p = f (perpProj P) p :=
      (mul_right_cancel₀ huv_ne hdot1).trans (mul_right_cancel₀ huperp_v_ne hdot2).symm
    have hφ_scal : φ ⟨p • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩⟩ =
        f P p • 1 := by
      rw [hp_eq P, ← hfp_eq, ← smul_add]; simp [coe_perpProj]
    have hQ_eq := (hp_eq Q).symm.trans hφ_scal
    obtain ⟨w, hw, hw_eq⟩ := exists_rankOneProjOfUnitVec (varphi Q)
    have hQw : ((varphi Q).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w.ofLp = w.ofLp := by
      rw [hw_eq]; exact rankOneProjOfUnitVec_mulVec_self_r2 w hw
    have hQperp_w : ((perpProj (varphi Q)).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w.ofLp = 0 := by
      rw [coe_perpProj, coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec, hQw,
        sub_self]
    have hq := congr_arg (fun M : SymmetricMatrix 2 ↦
      w.ofLp ⬝ᵥ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w.ofLp) hQ_eq
    simp only [coe_add_symm, coe_smul_symm, coe_one_symm, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hQw, hQperp_w, smul_zero, add_zero, dotProduct_smul, smul_eq_mul,
      unitVec_dotProduct_self_r2 w hw, mul_one] at hq
    exact hq.symm
  exact ⟨hcont_at_C₀, hdiag, hindep⟩

private lemma nice2_extend_f_and_diag
    {φ : Set.Icc (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩)
    {varphi : RankOneProj 2 → RankOneProj 2} {f : RankOneProj 2 → ℝ → ℝ}
    (hvarphi_perp : ∀ P : RankOneProj 2, varphi (perpProj P) = perpProj (varphi P))
    (hf : ∀ P : RankOneProj 2,
      StrictMonoOn (f P) (Set.Icc 0 1) ∧
      Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f P 0 = 0 ∧ f P 1 = 1 ∧
      φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1)
    {C₀ : Set ℝ}
    (hC₀_count : (Set.Ioo (0 : ℝ) 1 \ C₀).Countable)
    (hC₀_mem : ∀ t ∈ C₀, t ∈ Set.Ioo (0 : ℝ) 1)
    (hC₀_cont : ∀ P : RankOneProj 2, ∀ t ∈ C₀, ContinuousAt (f P) t)
    (hC₀_diag : ∀ (P : RankOneProj 2) (p : ℝ) (hp : p ∈ C₀) (q : ℝ) (hq : q ∈ C₀),
      φ ⟨p • P.1 + q • (perpProj P).1,
        proj_comb_mem_Icc_zero_one ⟨(hC₀_mem p hp).1.le, (hC₀_mem p hp).2.le⟩
          ⟨(hC₀_mem q hq).1.le, (hC₀_mem q hq).2.le⟩⟩ =
        f P p • (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1)
    (hC₀_indep : ∀ p ∈ C₀, ∀ P Q : RankOneProj 2, f P p = f Q p) :
    let f₀ := f (circleProj2 0)
    ContinuousOn f₀ (Set.Icc 0 1) ∧
    (∀ P : RankOneProj 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, f P t = f₀ t) ∧
    (∀ P : RankOneProj 2, ∀ (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
        (hq : q ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨p • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
        f₀ p • (varphi P).1 + f₀ q • (perpProj (varphi P)).1) := by
  intro f₀
  have hf₀_0 : f₀ 0 = 0 := (hf (circleProj2 0)).2.2.1
  have hf₀_1 : f₀ 1 = 1 := (hf (circleProj2 0)).2.2.2.1
  have hcont_Ioo : ∀ R : RankOneProj 2, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt (f R) t := by
    intro R t ht
    obtain ⟨q, hqC, hq_Ioo⟩ := exists_mem_dense_Ioo hC₀_count le_rfl ht.1 ht.2.le
    obtain ⟨p, hpC, hp_Ioo⟩ := exists_mem_dense_Ioo hC₀_count ht.1.le ht.2 le_rfl
    obtain ⟨hq0, hq1⟩ := hC₀_mem q hqC
    obtain ⟨hp0, hp1⟩ := hC₀_mem p hpC
    obtain ⟨P₀, Q₀, ht_eq0⟩ := corollary_trvtriv t p q hq0 hq_Ioo.2 hp_Ioo.1
    obtain ⟨P, htr_eq⟩ := exists_rankOneProj2_trace_eq P₀ Q₀ R
    have ht_eq : t = alpha 0 R (p • P.1 + q • (perpProj P).1) := by
      have hsub : (1 : SymmetricMatrix 2) - P₀.1 = (perpProj P₀).1 := (coe_perpProj P₀).symm
      rw [ht_eq0, hsub, alpha_zero_proj_comb P₀ Q₀ hp0 hq0, alpha_zero_proj_comb P R hp0 hq0,
        htr_eq]
    obtain ⟨pL, hpL, hpL_lim⟩ := exists_seq_mem_C0_left hC₀_count ht.1.le hp_Ioo.1 hp1.le
    obtain ⟨qL, hqL, hqL_lim⟩ := exists_seq_mem_C0_left hC₀_count le_rfl hq0 hq1.le
    obtain ⟨pR, hpR, hpR_lim⟩ := exists_seq_mem_C0_right hC₀_count hp0.le hp1 le_rfl
    obtain ⟨qR, hqR, hqR_lim⟩ := exists_seq_mem_C0_right hC₀_count hq0.le hq1 le_rfl
    let A : Set.Icc (0 : SymmetricMatrix 2) 1 :=
      ⟨p • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩ ⟨hq0.le, hq1.le⟩⟩
    let mkSeq : (pS qS : ℕ → ℝ) → (∀ k, pS k ∈ C₀) → (∀ k, qS k ∈ C₀) →
        ℕ → Set.Icc (0 : SymmetricMatrix 2) 1 := fun pS qS hpS hqS k ↦
      ⟨pS k • P.1 + qS k • (perpProj P).1,
        proj_comb_mem_Icc_zero_one
          ⟨(hC₀_mem (pS k) (hpS k)).1.le, (hC₀_mem (pS k) (hpS k)).2.le⟩
          ⟨(hC₀_mem (qS k) (hqS k)).1.le, (hC₀_mem (qS k) (hqS k)).2.le⟩⟩
    have hφ_seq_lim : ∀ (pS qS : ℕ → ℝ) (hpS : ∀ k, pS k ∈ C₀) (hqS : ∀ k, qS k ∈ C₀),
        Filter.Tendsto pS Filter.atTop (nhds p) → Filter.Tendsto qS Filter.atTop (nhds q) →
        Filter.Tendsto (fun k ↦ φ (mkSeq pS qS hpS hqS k)) Filter.atTop (nhds (φ A)) :=
      fun pS qS hpS hqS hp_lim hq_lim ↦ by
        have hfp := (hC₀_cont P p hpC).tendsto.comp hp_lim
        have hfq := (hC₀_cont (perpProj P) q hqC).tendsto.comp hq_lim
        have heq_seq : (fun k ↦ φ (mkSeq pS qS hpS hqS k)) =
            fun k ↦ f P (pS k) • (varphi P).1 + f (perpProj P) (qS k) • (perpProj (varphi P)).1 :=
          funext fun k ↦ hC₀_diag P (pS k) (hpS k) (qS k) (hqS k)
        rw [heq_seq, show φ A = f P p • (varphi P).1 + f (perpProj P) q • (perpProj (varphi P)).1
          from hC₀_diag P p hpC q hqC]
        exact (hfp.smul tendsto_const_nhds).add (hfq.smul tendsto_const_nhds)
    have hkd := corollary_kdajbuze hφ h0 hcont0 R (hf R).1 (hf R).2.1 (hf R).2.2.2.2.2
      (proj_comb_openMatrixInterval ⟨hp0, hp1⟩ ⟨hq0, hq1⟩)
      (fun k ↦ proj_comb_openMatrixInterval (hC₀_mem _ (hpL k).1) (hC₀_mem _ (hqL k).1))
      (fun k ↦ proj_comb_openMatrixInterval (hC₀_mem _ (hpR k).1) (hC₀_mem _ (hqR k).1))
      (fun k ↦ proj_comb_strictlyLoewnerLT (hpL k).2.2 (hqL k).2.2)
      (fun k ↦ proj_comb_strictlyLoewnerLT (hpR k).2.1 (hqR k).2.1)
      ((hpL_lim.smul tendsto_const_nhds).add (hqL_lim.smul tendsto_const_nhds))
      ((hpR_lim.smul tendsto_const_nhds).add (hqR_lim.smul tendsto_const_nhds))
      (hφ_seq_lim pL qL (fun k ↦ (hpL k).1) (fun k ↦ (hqL k).1) hpL_lim hqL_lim)
      (hφ_seq_lim pR qR (fun k ↦ (hpR k).1) (fun k ↦ (hqR k).1) hpR_lim hqR_lim)
    rw [← ht_eq] at hkd; exact hkd.1
  have hf_eq_f₀ : ∀ P : RankOneProj 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, f P t = f₀ t := fun P t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(hf P).2.2.1, hf₀_0]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [(hf P).2.2.2.1, hf₀_1]
    obtain ⟨seq, hseq, hseq_lim⟩ := exists_seq_mem_C0_left hC₀_count le_rfl ht0 ht1.le
    have h1' : Filter.Tendsto (fun k ↦ f₀ (seq k)) Filter.atTop (nhds (f P t)) := by
      have hc := (hcont_Ioo P t ⟨ht0, ht1⟩).tendsto.comp hseq_lim
      refine hc.congr fun k ↦ hC₀_indep (seq k) (hseq k).1 P (circleProj2 0)
    have h2' : Filter.Tendsto (fun k ↦ f₀ (seq k)) Filter.atTop (nhds (f₀ t)) :=
      (hcont_Ioo (circleProj2 0) t ⟨ht0, ht1⟩).tendsto.comp hseq_lim
    exact tendsto_nhds_unique h1' h2'
  have hscal_C0 : ∀ {s : ℝ} (hsC : s ∈ C₀),
      φ ⟨s • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one
        ⟨(hC₀_mem s hsC).1.le, (hC₀_mem s hsC).2.le⟩⟩ = f₀ s • 1 := fun {s} hsC ↦ by
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(hC₀_mem s hsC).1.le, (hC₀_mem s hsC).2.le⟩
    have hφ_eq : φ ⟨s • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one hs_Icc⟩ =
        φ ⟨s • (circleProj2 0).1 + s • (perpProj (circleProj2 0)).1,
          proj_comb_mem_Icc_zero_one hs_Icc hs_Icc⟩ :=
      congrArg φ (Subtype.ext
        (show s • 1 = s • (circleProj2 0).1 + s • (perpProj (circleProj2 0)).1 by
          rw [← smul_add]; simp [coe_perpProj]))
    rw [hφ_eq, hC₀_diag (circleProj2 0) s hsC s hsC]
    change f₀ s • (varphi (circleProj2 0)).1 +
        f (perpProj (circleProj2 0)) s • (perpProj (varphi (circleProj2 0))).1 = f₀ s • 1
    rw [hC₀_indep s hsC (perpProj (circleProj2 0)) (circleProj2 0), ← smul_add]
    simp [coe_perpProj]
  have hcont_f₀ : ContinuousOn f₀ (Set.Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, hf₀_0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
      let ε₀ := min (δ / 2) (1 / 2)
      have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by norm_num)
      obtain ⟨s, hsC, hs_Ioo⟩ := exists_mem_dense_Ioo hC₀_count le_rfl hε₀_pos
        (by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)])
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(hC₀_mem s hsC).1.le, (hC₀_mem s hsC).2.le⟩
      let S_mat : Set.Icc (0 : SymmetricMatrix 2) 1 :=
        ⟨s • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one hs_Icc⟩
      have hS_dist : dist S_mat ⟨0, zero_mem_Icc_zero_one⟩ < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖s • ((1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) -
          ((0 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ)‖ < δ
        rw [coe_zero_symm, sub_zero, coe_one_symm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hC₀_mem s hsC).1, norm_one, mul_one]
        linarith [hs_Ioo.2, min_le_left (δ / 2) (1 / 2 : ℝ)]
      have hφS_dist : dist (φ S_mat) 0 < ε := by simpa [h0] using hδ hS_dist
      rw [hscal_C0 hsC, dist_eq_norm, sub_zero] at hφS_dist
      change ‖((f₀ s • (1 : SymmetricMatrix 2) : SymmetricMatrix 2) :
        Matrix (Fin 2) (Fin 2) ℝ)‖ < ε at hφS_dist
      rw [coe_smul_symm, coe_one_symm, norm_smul, Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg ((hf (circleProj2 0)).2.1 hs_Icc).1] at hφS_dist
      refine ⟨s, (hC₀_mem s hsC).1, fun {r} hr hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hdist
      have hr_nonneg : 0 ≤ f₀ r := ((hf (circleProj2 0)).2.1 hr).1
      have hr_le_s : f₀ r ≤ f₀ s := (hf (circleProj2 0)).1.monotoneOn hr hs_Icc hdist.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nonneg]
      linarith
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [ContinuousWithinAt, hf₀_1, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont1 ε hε
      let ε₀ := min (δ / 2) (1 / 2)
      have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by norm_num)
      obtain ⟨s, hsC, hs_Ioo⟩ := exists_mem_dense_Ioo hC₀_count
        (by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]) (by linarith : 1 - ε₀ < 1) le_rfl
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(hC₀_mem s hsC).1.le, (hC₀_mem s hsC).2.le⟩
      let S_mat : Set.Icc (0 : SymmetricMatrix 2) 1 :=
        ⟨s • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one hs_Icc⟩
      have hS_dist : dist S_mat ⟨1, one_mem_Icc_zero_one⟩ < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖(s • (1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) -
          ((1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ)‖ < δ
        have hsub : (s • (1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) -
            ((1 : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) =
            (-(1 - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (sub_pos.mpr (hC₀_mem s hsC).2), norm_one, mul_one]
        linarith [hs_Ioo.1, min_le_left (δ / 2) (1 / 2 : ℝ)]
      have hφS_dist : dist (φ S_mat) 1 < ε := by simpa [h1] using hδ hS_dist
      rw [hscal_C0 hsC, dist_eq_norm] at hφS_dist
      change ‖((f₀ s • (1 : SymmetricMatrix 2) - 1 : SymmetricMatrix 2) :
        Matrix (Fin 2) (Fin 2) ℝ)‖ < ε at hφS_dist
      have hnorm_scal : ‖((f₀ s • (1 : SymmetricMatrix 2) - 1 : SymmetricMatrix 2) :
          Matrix (Fin 2) (Fin 2) ℝ)‖ = |f₀ s - 1| := by
        have heq : ((f₀ s • (1 : SymmetricMatrix 2) - 1 : SymmetricMatrix 2) :
            Matrix (Fin 2) (Fin 2) ℝ) = (f₀ s - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; simp; ring
        rw [heq, norm_smul, Real.norm_eq_abs, norm_one, mul_one]
      have hf₀_le1 : f₀ s ≤ 1 := ((hf (circleProj2 0)).2.1 hs_Icc).2
      rw [hnorm_scal, abs_of_nonpos (sub_nonpos.mpr hf₀_le1)] at hφS_dist
      refine ⟨1 - s, sub_pos.mpr (hC₀_mem s hsC).2, fun {r} hr hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      have hmono := (hf (circleProj2 0)).1.monotoneOn hs_Icc hr (by linarith)
      have hr1 : f₀ r ≤ 1 := ((hf (circleProj2 0)).2.1 hr).2
      exact ⟨by linarith, by linarith⟩
    · exact (hcont_Ioo (circleProj2 0) t ⟨ht0, ht1⟩).continuousWithinAt
  have hdiag_all : ∀ P : RankOneProj 2, ∀ (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
      (hq : q ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨p • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
        f₀ p • (varphi P).1 + f₀ q • (perpProj (varphi P)).1 := by
    have hone_Ioo : ∀ P : RankOneProj 2, ∀ (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1),
        φ ⟨P.1 + q • (perpProj P).1,
          one_proj_add_smul_mem_Icc_zero_one ⟨hq.1.le, hq.2.le⟩⟩ =
          (varphi P).1 + f₀ q • (perpProj (varphi P)).1 := fun P q hq ↦ by
      have h := nice2_one_diag_of_continuousAt hφ h1 hvarphi_perp
        (fun R ↦ ⟨(hf R).2.2.2.2.1, (hf R).2.2.2.2.2⟩) P hq (hcont_Ioo (perpProj P) q hq)
      rwa [hf_eq_f₀ (perpProj P) q ⟨hq.1.le, hq.2.le⟩] at h
    intro P p q hp hq
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · have hφ_eq : φ ⟨(0 : ℝ) • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
          φ ⟨q • (perpProj P).1, smul_proj_mem_Icc_zero_one (perpProj P) hq⟩ :=
        congrArg φ (Subtype.ext (show (0 : ℝ) • P.1 + q • (perpProj P).1 = q • (perpProj P).1 by
          simp))
      rw [hφ_eq, (hf (perpProj P)).2.2.2.2.2 q hq, hvarphi_perp P,
        hf_eq_f₀ (perpProj P) q hq, hf₀_0, zero_smul, zero_add]
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · have hφ_eq : φ ⟨p • P.1 + (0 : ℝ) • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
          φ ⟨p • P.1, smul_proj_mem_Icc_zero_one P hp⟩ :=
        congrArg φ (Subtype.ext (show p • P.1 + (0 : ℝ) • (perpProj P).1 = p • P.1 by simp))
      rw [hφ_eq, (hf P).2.2.2.2.2 p hp, hf_eq_f₀ P p hp, hf₀_0, zero_smul, add_zero]
    rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rcases eq_or_lt_of_le hq.2 with rfl | hq1
      · have hφ_eq : φ ⟨(1 : ℝ) • P.1 + (1 : ℝ) • (perpProj P).1,
            proj_comb_mem_Icc_zero_one hp hq⟩ = φ ⟨1, one_mem_Icc_zero_one⟩ :=
          congrArg φ (Subtype.ext (show (1 : ℝ) • P.1 + (1 : ℝ) • (perpProj P).1 = 1 by
            simp [coe_perpProj]))
        rw [hφ_eq, h1, hf₀_1, one_smul]; simp [coe_perpProj]
      · have hφ_eq : φ ⟨(1 : ℝ) • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
            φ ⟨P.1 + q • (perpProj P).1,
              one_proj_add_smul_mem_Icc_zero_one ⟨hq0.le, hq1.le⟩⟩ :=
          congrArg φ (Subtype.ext (show (1 : ℝ) • P.1 + q • (perpProj P).1 =
            P.1 + q • (perpProj P).1 by simp))
        rw [hφ_eq, hone_Ioo P q ⟨hq0, hq1⟩, hf₀_1, one_smul]
    rcases eq_or_lt_of_le hq.2 with rfl | hq1
    · have hφ_eq : φ ⟨p • P.1 + (1 : ℝ) • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩ =
          φ ⟨(perpProj P).1 + p • (perpProj (perpProj P)).1,
            one_proj_add_smul_mem_Icc_zero_one ⟨hp0.le, hp1.le⟩⟩ :=
        congrArg φ (Subtype.ext (show p • P.1 + (1 : ℝ) • (perpProj P).1 =
          (perpProj P).1 + p • (perpProj (perpProj P)).1 by simp [add_comm]))
      rw [hφ_eq, hone_Ioo (perpProj P) p ⟨hp0, hp1⟩, hvarphi_perp P, perpProj_involutive,
        hf₀_1, one_smul, add_comm]
    obtain ⟨pL, hpL, hpL_lim⟩ := exists_seq_mem_C0_left hC₀_count le_rfl hp0 hp1.le
    obtain ⟨qL, hqL, hqL_lim⟩ := exists_seq_mem_C0_left hC₀_count le_rfl hq0 hq1.le
    obtain ⟨pR, hpR, hpR_lim⟩ := exists_seq_mem_C0_right hC₀_count hp0.le hp1 le_rfl
    obtain ⟨qR, hqR, hqR_lim⟩ := exists_seq_mem_C0_right hC₀_count hq0.le hq1 le_rfl
    let A : Set.Icc (0 : SymmetricMatrix 2) 1 :=
      ⟨p • P.1 + q • (perpProj P).1, proj_comb_mem_Icc_zero_one hp hq⟩
    have hdiag_lim : ∀ (pS qS : ℕ → ℝ), (∀ k, pS k ∈ Set.Icc (0 : ℝ) 1) →
        (∀ k, qS k ∈ Set.Icc (0 : ℝ) 1) →
        Filter.Tendsto pS Filter.atTop (nhds p) → Filter.Tendsto qS Filter.atTop (nhds q) →
        Filter.Tendsto
          (fun k ↦ f₀ (pS k) • (varphi P).1 + f₀ (qS k) • (perpProj (varphi P)).1)
          Filter.atTop (nhds (f₀ p • (varphi P).1 + f₀ q • (perpProj (varphi P)).1)) :=
      fun pS qS hpS hqS hp_lim hq_lim ↦
        (((hcont_f₀ p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hp_lim (Filter.Eventually.of_forall hpS))).smul tendsto_const_nhds).add
        (((hcont_f₀ q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hq_lim (Filter.Eventually.of_forall hqS))).smul tendsto_const_nhds)
    have hlo (k : ℕ) :
        f₀ (pL k) • (varphi P).1 + f₀ (qL k) • (perpProj (varphi P)).1 ≤ φ A := by
      have hk_mem := proj_comb_mem_Icc_zero_one (P := P)
        ⟨(hpL k).2.1.le, (hpL k).2.2.le.trans hp1.le⟩
        ⟨(hqL k).2.1.le, (hqL k).2.2.le.trans hq1.le⟩
      have hle : (⟨pL k • P.1 + qL k • (perpProj P).1, hk_mem⟩ :
          Set.Icc (0 : SymmetricMatrix 2) 1) ≤ A :=
        (proj_comb_strictlyLoewnerLT (hpL k).2.2 (hqL k).2.2).le
      have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp hle
      rwa [hC₀_diag P (pL k) (hpL k).1 (qL k) (hqL k).1,
        hC₀_indep (pL k) (hpL k).1 P (circleProj2 0),
        hC₀_indep (qL k) (hqL k).1 (perpProj P) (circleProj2 0)] at hφ_le
    have hhi (k : ℕ) :
        φ A ≤ f₀ (pR k) • (varphi P).1 + f₀ (qR k) • (perpProj (varphi P)).1 := by
      have hk_mem := proj_comb_mem_Icc_zero_one (P := P)
        ⟨hp0.le.trans (hpR k).2.1.le, (hpR k).2.2.le⟩
        ⟨hq0.le.trans (hqR k).2.1.le, (hqR k).2.2.le⟩
      have hle : A ≤ ⟨pR k • P.1 + qR k • (perpProj P).1, hk_mem⟩ :=
        (proj_comb_strictlyLoewnerLT (hpR k).2.1 (hqR k).2.1).le
      have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp hle
      rwa [hC₀_diag P (pR k) (hpR k).1 (qR k) (hqR k).1,
        hC₀_indep (pR k) (hpR k).1 P (circleProj2 0),
        hC₀_indep (qR k) (hqR k).1 (perpProj P) (circleProj2 0)] at hφ_le
    have hlim_lo := hdiag_lim pL qL (fun k ↦ ⟨(hpL k).2.1.le, (hpL k).2.2.le.trans hp1.le⟩)
      (fun k ↦ ⟨(hqL k).2.1.le, (hqL k).2.2.le.trans hq1.le⟩) hpL_lim hqL_lim
    have hlim_hi := hdiag_lim pR qR (fun k ↦ ⟨hp0.le.trans (hpR k).2.1.le, (hpR k).2.2.le⟩)
      (fun k ↦ ⟨hq0.le.trans (hqR k).2.1.le, (hqR k).2.2.le⟩) hpR_lim hqR_lim
    exact le_antisymm (symm_le_of_tendsto tendsto_const_nhds hlim_hi hhi)
      (symm_le_of_tendsto hlim_lo tendsto_const_nhds hlo)
  exact ⟨hcont_f₀, hf_eq_f₀, hdiag_all⟩

private lemma nice2_f_alpha_eq
    {φ : Set.Icc (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    {varphi : RankOneProj 2 → RankOneProj 2} {f₀ : ℝ → ℝ}
    (hf_strict : StrictMonoOn f₀ (Set.Icc 0 1)) (hf_cont : ContinuousOn f₀ (Set.Icc 0 1))
    (hf₀_0 : f₀ 0 = 0) (hf₀_1 : f₀ 1 = 1)
    (hf_eq : ∀ P : RankOneProj 2, ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f₀ t • (varphi P).1)
    (R : RankOneProj 2) (M : Set.Icc (0 : SymmetricMatrix 2) 1) :
    f₀ (alpha 0 R M.1) = alpha 0 (varphi R) (φ M) := by
  have h0M : 0 ≤ M.1 := M.2.1
  have h0φM : 0 ≤ φ M := by
    calc (0 : SymmetricMatrix 2) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
      _ ≤ φ M := (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ M).mp h0M
  have hφM1 : φ M ≤ 1 := by
    calc φ M ≤ φ ⟨1, one_mem_Icc_zero_one⟩ :=
          (isOrderEmbeddingOn_iff.mp hφ M ⟨1, one_mem_Icc_zero_one⟩).mp M.2.2
      _ = 1 := h1
  let t₀ := alpha 0 R M.1
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨alpha_nonneg R h0M, (smul_proj_le_one_iff R _).mp ?_⟩
    simpa only [zero_add] using ((le_alpha_iff R h0M t₀).mp le_rfl).trans M.2.2
  have hle1 : f₀ t₀ ≤ alpha 0 (varphi R) (φ M) := by
    rw [le_alpha_iff (varphi R) h0φM, zero_add, ← hf_eq R t₀ ht₀_mem]
    refine (isOrderEmbeddingOn_iff.mp hφ _ M).mp ?_
    change t₀ • R.1 ≤ M.1
    simpa only [zero_add] using (le_alpha_iff R h0M t₀).mp le_rfl
  let s₀ := alpha 0 (varphi R) (φ M)
  have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨alpha_nonneg (varphi R) h0φM, (smul_proj_le_one_iff (varphi R) _).mp ?_⟩
    simpa only [zero_add] using ((le_alpha_iff (varphi R) h0φM s₀).mp le_rfl).trans hφM1
  have hs₀_iv : s₀ ∈ Set.Icc (f₀ 0) (f₀ 1) := by rwa [hf₀_0, hf₀_1]
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc zero_le_one hf_cont hs₀_iv
  have ht₁_le_t₀ : t₁ ≤ t₀ := by
    rw [le_alpha_iff R h0M, zero_add]
    refine (isOrderEmbeddingOn_iff.mp hφ
      ⟨t₁ • R.1, smul_proj_mem_Icc_zero_one R ht₁_mem⟩ M).mpr ?_
    rw [hf_eq R t₁ ht₁_mem, ht₁_eq]
    simpa only [zero_add] using (le_alpha_iff (varphi R) h0φM s₀).mp le_rfl
  have hs₀_le : s₀ ≤ f₀ t₀ := by
    calc s₀ = f₀ t₁ := ht₁_eq.symm
      _ ≤ f₀ t₀ := hf_strict.monotoneOn ht₁_mem ht₀_mem ht₁_le_t₀
  exact le_antisymm hle1 hs₀_le

end PropositionNiceTwoHelpers

section PropositionNiceTwo

/-- **Proposition `nice2`**: Every order embedding `φ : [0, I] → S_2` fixing `0`, `(1/2) I`,
and `I` and continuous at `0`, `(1/2) I`, and `I` is orthogonal conjugation `X ↦ O * X * Oᵀ`. -/
theorem proposition_nice2
    {φ : Set.Icc (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hhalf : φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hconthalf : ContinuousAt φ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    ∃ O : Matrix.orthogonalGroup (Fin 2) ℝ,
      ∀ X : Set.Icc (0 : SymmetricMatrix 2) 1,
        (φ X : Matrix (Fin 2) (Fin 2) ℝ) =
          (O : Matrix (Fin 2) (Fin 2) ℝ) * X.1 * (O : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  obtain ⟨varphi, f, hvarphi_inj, hf⟩ := corollary_posl2 hφ h0 h1 hcont0 hcont1
  obtain ⟨hitem1, hvarphi_ortho, _, _⟩ :=
    corollary_servkia hφ h0 hhalf h1 hcont0 hconthalf hf
  have hvarphi_perp : ∀ P : RankOneProj 2, varphi (perpProj P) = perpProj (varphi P) := fun P ↦
    eq_perpProj_of_areOrthogonalProj (hvarphi_ortho P (perpProj P) (perpProj_ortho P))
  let φ₀ : OpenMatrixInterval (0 : SymmetricMatrix 2) 1 → SymmetricMatrix 2 :=
    fun X ↦ φ ⟨X.1, openMatrixInterval_subset_Icc 0 1 X.2⟩
  have hφ₀ : IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact isOrderEmbeddingOn_iff.mp hφ ⟨X.1, openMatrixInterval_subset_Icc 0 1 X.2⟩
      ⟨Y.1, openMatrixInterval_subset_Icc 0 1 Y.2⟩
  let C₀ : Set ℝ :=
    {t : ℝ | ∃ ht : t ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt φ₀ (scalarIntervalPt ⟨t, ht⟩)}
  have hC₀_count : (Set.Ioo (0 : ℝ) 1 \ C₀).Countable := lemma_automcont hφ₀
  have hC₀_mem : ∀ t ∈ C₀, t ∈ Set.Ioo (0 : ℝ) 1 := fun _ ⟨ht, _⟩ ↦ ht
  have hC₀_seq : ∀ (t : ℝ) (htC : t ∈ C₀) (Aseq : ℕ → Set.Icc (0 : SymmetricMatrix 2) 1),
      (∀ k : ℕ, (Aseq k).1 ∈ OpenMatrixInterval 0 1) →
      Filter.Tendsto (fun k ↦ (Aseq k).1) Filter.atTop (nhds (t • 1)) →
      Filter.Tendsto (fun k ↦ φ (Aseq k)) Filter.atTop
        (nhds (φ ⟨t • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one
          ⟨(hC₀_mem t htC).1.le, (hC₀_mem t htC).2.le⟩⟩)) :=
    fun t ⟨ht, hct⟩ Aseq hmem hlim ↦ by
      let A' : ℕ → OpenMatrixInterval (0 : SymmetricMatrix 2) 1 := fun k ↦ ⟨(Aseq k).1, hmem k⟩
      have hA'_lim : Filter.Tendsto A' Filter.atTop (nhds (scalarIntervalPt ⟨t, ht⟩)) :=
        tendsto_subtype_rng.mpr hlim
      have hcomp := hct.tendsto.comp hA'_lim
      have hsc : (⟨(scalarIntervalPt ⟨t, ht⟩ : OpenMatrixInterval (0 : SymmetricMatrix 2) 1).1,
          openMatrixInterval_subset_Icc 0 1 (scalarIntervalPt ⟨t, ht⟩).2⟩ :
          Set.Icc (0 : SymmetricMatrix 2) 1) =
          ⟨t • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one ⟨ht.1.le, ht.2.le⟩⟩ :=
        Subtype.ext (coe_scalarIntervalPt ⟨t, ht⟩)
      dsimp only [φ₀, Function.comp_apply] at hcomp
      rw [hsc] at hcomp
      exact hcomp
  obtain ⟨hC₀_cont, hC₀_diag, hC₀_indep⟩ :=
    nice2_step_on_C0 hφ h0 h1 hcont0 hvarphi_inj hvarphi_perp hf hC₀_mem hC₀_seq
  obtain ⟨hcont_f₀, hf_eq_f₀, hdiag_all⟩ :=
    nice2_extend_f_and_diag hφ h0 h1 hcont0 hcont1 hvarphi_perp hf hC₀_count hC₀_mem
      hC₀_cont hC₀_diag hC₀_indep
  let f₀ := f (circleProj2 0)
  have hf₀_strict : StrictMonoOn f₀ (Set.Icc 0 1) := (hf (circleProj2 0)).1
  have hf₀_0 : f₀ 0 = 0 := (hf (circleProj2 0)).2.2.1
  have hf₀_1 : f₀ 1 = 1 := (hf (circleProj2 0)).2.2.2.1
  have hf₀_half : f₀ (1 / 2) = 1 / 2 := (hitem1 (circleProj2 0)).1
  have hf_eq' : ∀ P : RankOneProj 2, ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f₀ t • (varphi P).1 := fun P t ht ↦ by
    have heq : f P t = f₀ t := hf_eq_f₀ P t ht
    rw [← heq]; exact (hf P).2.2.2.2.2 t ht
  let g : ℝ → ℝ := fun u ↦ (f₀ u⁻¹)⁻¹
  have hf₀_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < f₀ t := fun t ht ↦ by
    rw [← hf₀_0]; exact hf₀_strict ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hg_cont : ContinuousOn g (Set.Ici (1 : ℝ)) := by
    have hinv_maps : Set.MapsTo Inv.inv (Set.Ici (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := fun u hu ↦
      ⟨(inv_pos.mpr (lt_of_lt_of_le one_pos hu)).le, inv_le_one_of_one_le₀ hu⟩
    have hcomp := hcont_f₀.comp (continuousOn_inv₀.mono fun u hu ↦
      (lt_of_lt_of_le (zero_lt_one' ℝ) hu).ne') hinv_maps
    refine hcomp.inv₀ fun u hu ↦ (hf₀_pos u⁻¹ ?_).ne'
    exact ⟨inv_pos.mpr (lt_of_lt_of_le one_pos hu), inv_le_one_of_one_le₀ hu⟩
  have hg1 : g 1 = 1 := by simp [g, hf₀_1]
  have hg2 : g 2 = 2 := by
    dsimp [g]; rw [← one_div (2 : ℝ), hf₀_half]; norm_num
  have hg_comb : ∀ (P R : RankOneProj 2) {u v : ℝ}, 1 ≤ u → 1 ≤ v →
      g (((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace * u +
          (1 - ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace) * v) =
        (((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) * (varphi R).1).trace * g u +
          (1 - (((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) * (varphi R).1).trace) * g v := by
    intro P R u v hu hv
    let θ := ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace
    let θ' := (((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) * (varphi R).1).trace
    have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
    have hv_pos : 0 < v := lt_of_lt_of_le one_pos hv
    have hp_mem : u⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hu_pos).le, inv_le_one_of_one_le₀ hu⟩
    have hq_mem : v⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hv_pos).le, inv_le_one_of_one_le₀ hv⟩
    let M : Set.Icc (0 : SymmetricMatrix 2) 1 :=
      ⟨u⁻¹ • P.1 + v⁻¹ • (perpProj P).1, proj_comb_mem_Icc_zero_one hp_mem hq_mem⟩
    have hα_val : alpha 0 R M.1 = (θ * u + (1 - θ) * v)⁻¹ := by
      dsimp only [M, θ]
      rw [alpha_zero_proj_comb P R (inv_pos.mpr hu_pos) (inv_pos.mpr hv_pos),
        inv_inv, inv_inv, mul_comm _ u, mul_comm (1 - _) v]
    have hφM : φ M = f₀ u⁻¹ • (varphi P).1 + f₀ v⁻¹ • (perpProj (varphi P)).1 :=
      hdiag_all P u⁻¹ v⁻¹ hp_mem hq_mem
    have hf₀_u : 0 < f₀ u⁻¹ := hf₀_pos u⁻¹ ⟨inv_pos.mpr hu_pos, hp_mem.2⟩
    have hf₀_v : 0 < f₀ v⁻¹ := hf₀_pos v⁻¹ ⟨inv_pos.mpr hv_pos, hq_mem.2⟩
    have hα_φ : alpha 0 (varphi R) (φ M) = (θ' * g u + (1 - θ') * g v)⁻¹ := by
      rw [hφM, alpha_zero_proj_comb (varphi P) (varphi R) hf₀_u hf₀_v]
      simp only [g, θ']; ring_nf
    have hmain := nice2_f_alpha_eq hφ h0 h1 hf₀_strict hcont_f₀ hf₀_0 hf₀_1 hf_eq' R M
    rw [hα_val, hα_φ] at hmain
    have hinv := congr_arg (·⁻¹) hmain
    simpa [g, θ, θ'] using hinv
  have hg_mid : ∀ u ≥ (1 : ℝ), ∀ v ≥ (1 : ℝ), g ((u + v) / 2) = (g u + g v) / 2 :=
    fun u hu v hv ↦ by
      let P := circleProj2 0
      let R := circleProj2 (Real.pi / 4)
      have hPR : ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace = 1 / 2 := by
        dsimp only [P, R, circleProj2]
        rw [trace_mul_rankOneProjOfUnitVec_pair]
        have hdot : (circleUnitVec2 0).ofLp ⬝ᵥ (circleUnitVec2 (Real.pi / 4)).ofLp =
            Real.cos (Real.pi / 4) := by
          simp [circleUnitVec2, dotProduct, Fin.sum_univ_two]
        rw [hdot, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hPperpR : (((perpProj P).1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace = 1 / 2 := by
        rw [coe_perpProj, coe_sub_symm, coe_one_symm, Matrix.sub_mul, Matrix.one_mul,
          Matrix.trace_sub, trace_rankOneProj R, hPR]
        norm_num
      have h1' := hg_comb P R hu hv
      have h2' := hg_comb (perpProj P) R hu hv
      rw [hPR] at h1'
      rw [hPperpR] at h2'
      have hsum_avg : (1 / 2 : ℝ) * u + (1 - 1 / 2) * v = (u + v) / 2 := by ring
      have htr_perp : (((varphi (perpProj P)).1 : Matrix (Fin 2) (Fin 2) ℝ) *
            (varphi R).1).trace =
          1 - (((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) * (varphi R).1).trace := by
        rw [hvarphi_perp P, coe_perpProj, coe_sub_symm, coe_one_symm, Matrix.sub_mul,
          Matrix.one_mul, Matrix.trace_sub, trace_rankOneProj (varphi R)]
      rw [hsum_avg] at h1' h2'
      rw [htr_perp] at h2'
      linarith
  have hg_id := eq_id_of_continuousOn_Ici_midpoint hg_cont hg1 hg2 hg_mid
  have hf₀_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, f₀ t = t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hf₀_0
    have hgt := hg_id t⁻¹ ((one_le_inv₀ ht0).mpr ht.2)
    dsimp only [g] at hgt
    have hinv := congr_arg (·⁻¹) hgt
    simpa using hinv
  have htr_eq : ∀ P R : RankOneProj 2,
      (((varphi P).1 : Matrix (Fin 2) (Fin 2) ℝ) * (varphi R).1).trace =
        ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace := fun P R ↦ by
    have h12 := hg_comb P R le_rfl (by norm_num : (1 : ℝ) ≤ 2)
    have hθ_nonneg : 0 ≤ ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace := by
      obtain ⟨u, hu, rfl⟩ := exists_unitVec_eq_rankOneProj P
      obtain ⟨v, hv, rfl⟩ := exists_unitVec_eq_rankOneProj R
      rw [trace_mul_rankOneProjOfUnitVec_pair]; exact sq_nonneg _
    have hθ_le1 : ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace ≤ 1 := by
      obtain ⟨u, hu, rfl⟩ := exists_unitVec_eq_rankOneProj P
      obtain ⟨v, hv, rfl⟩ := exists_unitVec_eq_rankOneProj R
      rw [trace_mul_rankOneProjOfUnitVec_pair]
      have hcs := abs_real_inner_le_norm u v
      rw [hu, hv, mul_one, EuclideanSpace.inner_eq_star_dotProduct] at hcs
      rw [dotProduct_comm] at hcs
      have habs : |u.ofLp ⬝ᵥ v.ofLp| ≤ 1 := by simpa [dotProduct] using hcs
      exact (sq_le_one_iff_abs_le_one _).mpr habs
    have harg_ge1 : 1 ≤ ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace * 1 +
        (1 - ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) * R.1).trace) * 2 := by linarith
    rw [hg_id _ harg_ge1, hg1, hg2] at h12
    linarith
  obtain ⟨O, hO⟩ := exists_orthogonal_conj_fin_two_of_trace_mul_eq varphi htr_eq
  refine ⟨O, eq_orthogonal_conj_of_ray_conj hφ h0 h1 O fun P t ht ↦ ?_⟩
  rw [hf_eq' P t ht, hf₀_id t ht]
  congr 1; apply ext_symm; rw [coe_symmConj]; exact hO P

end PropositionNiceTwo

end Papers.arxiv_2606_20126
