module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, Wenjun
   Yu, "All simplices exhibit canonical Ramsey property", arXiv:2607.11782,
   https://arxiv.org/abs/2607.11782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11782.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Simplex Contraction, Regular Simplex Lifts, and Simplex Ramsey Witnesses

Formalization of the finite Frankl–Rödl simplex Ramsey theorem wrapper, Gram-matrix simplex
contraction, orthogonal regular-simplex lifting, and simplex Ramsey witnesses for
`arXiv:2607.11782` ("All simplices exhibit canonical Ramsey property" by Gennian Ge, Yang Shu,
Zixiang Xu, and Wenjun Yu), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.11782».isEuclideanRamsey_of_isNondegenerateSimplex`,
  `Papers.«arxiv-2607.11782».exists_finite_euclideanArrow_of_isNondegenerateSimplex`: every
  nondegenerate simplex is Euclidean Ramsey and admits a finite `q`-color arrow witness in some
  Euclidean space `ℝ^n` for every `q ≥ 1`.
- `Papers.«arxiv-2607.11782».exists_contracted_simplex_tuple`,
  `Papers.«arxiv-2607.11782».exists_contracted_simplex_tuple_lt`,
  `Papers.«arxiv-2607.11782».exists_contracted_simplex`: Gram-matrix contraction of any
  nondegenerate simplex with at least two vertices, uniformly decreasing all squared edge lengths
  by `lam ^ 2` for all sufficiently small `lam > 0`.
- `Papers.«arxiv-2607.11782».regularSimplexTuple`,
  `Papers.«arxiv-2607.11782».orthogonalSimplexLift`,
  `Papers.«arxiv-2607.11782».exists_orthogonal_simplex_lift_tuple`: regular simplices of prescribed
  edge length in `ℝ^N` and orthogonal `L²` lifts turning arbitrary finite configurations into
  affinely independent simplices while adding `lam ^ 2` to every squared distance.
- `Papers.«arxiv-2607.11782».exists_simplex_euclideanArrow_lift`,
  `Papers.«arxiv-2607.11782».exists_simplex_euclideanArrow`,
  `Papers.«arxiv-2607.11782».exists_simplex_canonicalArrow_lift`: lifting finite ordinary and
  canonical Ramsey witnesses of contracted configurations to nondegenerate simplex witnesses.

## Source correspondence

Corresponds to `all_simplices_canonical_ramsey.tex`:
- Subsection 2.1, `\label{thm:frankl-rodl}`:
  `isEuclideanRamsey_of_isNondegenerateSimplex`,
  `exists_finite_euclideanArrow_of_isNondegenerateSimplex`.
- Subsection 2.1, `\label{lem:contraction}`:
  `exists_contracted_simplex_tuple`, `exists_contracted_simplex_tuple_lt`,
  `exists_contracted_simplex`.
- Subsection 2.1, `\label{lem:simplex-witness}`:
  `regularSimplexTuple`, `orthogonalSimplexLift`, `exists_simplex_euclideanArrow_lift`,
  `exists_simplex_euclideanArrow`.
- Section 3 ("Simplex witnesses" remark):
  `exists_orthogonal_simplex_lift_tuple`, `exists_simplex_canonicalArrow_lift`.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2607_11782

/-! ### 1. Finite Frankl–Rödl Simplex Theorem -/

section FranklRodl

/-- Every nondegenerate simplex in a real inner product space is Euclidean Ramsey. -/
theorem isEuclideanRamsey_of_isNondegenerateSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : IsNondegenerateSimplex S) : S.IsEuclideanRamsey :=
  Set.isEuclideanRamsey_of_affineIndependent hS.finite hS.affineIndependent

/-- For every nondegenerate simplex `S` and every positive integer `q ≥ 1`, there exists a finite
configuration `X ⊆ ℝ^n` in some ambient dimension `n` such that `X` arrows `S` in `q` colors. -/
theorem exists_finite_euclideanArrow_of_isNondegenerateSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : IsNondegenerateSimplex S) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), X.Finite ∧ X.EuclideanArrow q S := by
  obtain ⟨n, hn⟩ := (isEuclideanRamsey_of_isNondegenerateSimplex hS).exists_dim hq
  obtain ⟨X, _, hX_fin, hX_arrow⟩ := Set.EuclideanArrow.exists_finite_subset hS.finite hn
  exact ⟨n, X, hX_fin, hX_arrow⟩

private lemma nonempty_of_euclideanArrow {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {q : ℕ} {S : Set F} (hq : 1 ≤ q) (hS : S.Nonempty) (harrow : X.EuclideanArrow q S) :
    X.Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨_, S', hsub, hcong, _⟩ := Set.euclideanArrow_iff.mp harrow (fun _ ↦ ⟨0, hq⟩)
  rw [Set.areCongruent_def] at hcong
  obtain ⟨e, _⟩ := hcong
  exact ⟨(e ⟨s₀, hs₀⟩).1, hsub (e ⟨s₀, hs₀⟩).2⟩

end FranklRodl

/-! ### 2. Gram-Matrix Simplex Contraction -/

section Contraction

private def simplexGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (u : Fin m → E) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪u i, u j⟫

private def identPlusOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + Matrix.of fun _ _ ↦ (1 : ℝ)

private lemma identPlusOnes_apply {m : ℕ} (i j : Fin m) :
    identPlusOnes m i j = if i = j then 2 else 1 := by
  simp only [identPlusOnes, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma isHermitian_identPlusOnes (m : ℕ) : (identPlusOnes m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, identPlusOnes_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

private lemma posDef_simplexGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {u : Fin m → E} (hu : LinearIndependent ℝ u) : (simplexGram u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp [simplexGram, real_inner_comm]
  · rw [star_trivial]
    have hquad : x ⬝ᵥ (simplexGram u *ᵥ x) = ‖∑ i : Fin m, x i • u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      simp only [dotProduct, Matrix.mulVec, simplexGram, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    have hne : ∑ i : Fin m, x i • u i ≠ 0 := fun hzero ↦
      hx (funext fun i ↦ (linearIndependent_iff'.mp hu) Finset.univ x hzero i (Finset.mem_univ i))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma dotProduct_identPlusOnes_mulVec_le {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    x ⬝ᵥ (identPlusOnes m *ᵥ x) ≤ (2 * (m : ℝ)) * (x ⬝ᵥ x) := by
  have hdecomp : x ⬝ᵥ (identPlusOnes m *ᵥ x) = (x ⬝ᵥ x) + (∑ i : Fin m, x i) ^ 2 := by
    simp only [identPlusOnes, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  have hcs : (∑ i : Fin m, x i) ^ 2 ≤ (m : ℝ) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ)) x
    simpa [dotProduct, sq] using h
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rw [hdecomp]
  nlinarith

private lemma exists_posDef_perturbed_gram {m : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam0 →
      (G - (lam ^ 2 / 2) • identPlusOnes m).PosDef := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hHG : G.IsHermitian := hG.isHermitian
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hHG.eigenvalues
  have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hG.eigenvalues_pos i
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let lam0 : ℝ := Real.sqrt (lamMin / (m : ℝ))
  have hlam0_pos : 0 < lam0 := Real.sqrt_pos.mpr (div_pos hlamMin_pos hm_pos)
  refine ⟨lam0, hlam0_pos, fun lam hlam_pos hlam_lt ↦ ?_⟩
  have hHerm : (G - (lam ^ 2 / 2) • identPlusOnes m).IsHermitian := by
    ext i j
    have hG_ij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) hHG
    have hI_ij :=
      congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) (isHermitian_identPlusOnes m)
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      star_trivial] at hG_ij hI_ij ⊢
    rw [hG_ij, hI_ij]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  let U : Matrix (Fin m) (Fin m) ℝ := hHG.eigenvectorUnitary
  let y : Fin m → ℝ := Uᵀ *ᵥ x
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    have hU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hHG.eigenvectorUnitary
    calc y ⬝ᵥ y = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᵀ *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
  have hG_quad : lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G *ᵥ x) := by
    have hspec : G = U * Matrix.diagonal hHG.eigenvalues * Uᵀ := by
      have hs := hHG.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.comp_def] using hs
    have hrewrite : x ⬝ᵥ (G *ᵥ x) = ∑ i : Fin m, hHG.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show x ᵥ* U = Uᵀ *ᵥ x from (Matrix.mulVec_transpose U x).symm]
      simp only [y, dotProduct, sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    rw [hrewrite, ← hy_norm]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le hHG.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hsum : x ⬝ᵥ x = ∑ i : Fin m, (x i) ^ 2 := by simp [dotProduct, sq]
    rw [hsum]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hlam_sq : lam ^ 2 < lamMin / (m : ℝ) := by
    have hlt_sq : lam ^ 2 < lam0 ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hlam_pos, abs_of_pos hlam0_pos])
    rwa [Real.sq_sqrt (div_pos hlamMin_pos hm_pos).le] at hlt_sq
  have hlam_m : lam ^ 2 * (m : ℝ) < lamMin := (lt_div_iff₀ hm_pos).mp hlam_sq
  have hpert_le : (lam ^ 2 / 2) * (x ⬝ᵥ (identPlusOnes m *ᵥ x)) ≤
      (lam ^ 2 * (m : ℝ)) * (x ⬝ᵥ x) := by
    have hle := mul_le_mul_of_nonneg_left (dotProduct_identPlusOnes_mulVec_le hm x)
      (a := lam ^ 2 / 2) (by positivity)
    linarith
  have hpert_lt : (lam ^ 2 / 2) * (x ⬝ᵥ (identPlusOnes m *ᵥ x)) < lamMin * (x ⬝ᵥ x) :=
    hpert_le.trans_lt (mul_lt_mul_of_pos_right hlam_m hx_pos)
  have hsub_eval : x ⬝ᵥ ((G - (lam ^ 2 / 2) • identPlusOnes m) *ᵥ x) =
      x ⬝ᵥ (G *ᵥ x) - (lam ^ 2 / 2) * (x ⬝ᵥ (identPlusOnes m *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma exists_vectors_of_posDef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hPos : H.PosDef) :
    ∃ v : Fin m → EuclideanSpace ℝ (Fin m),
      LinearIndependent ℝ v ∧ ∀ i j : Fin m, ⟪v i, v j⟫ = H i j := by
  let hH := hPos.isHermitian
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    WithLp.toLp 2 fun r : Fin m ↦ Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary i r
  have hspec : ∀ i j : Fin m,
      H i j =
        ∑ r : Fin m, hH.eigenvectorUnitary i r * hH.eigenvalues r * hH.eigenvectorUnitary j r := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, id_eq] at hij
    exact hij
  have hinner : ∀ i j : Fin m, ⟪v i, v j⟫ = H i j := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, star_trivial, dotProduct]
    rw [hspec i j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsqrt : Real.sqrt (hH.eigenvalues r) * Real.sqrt (hH.eigenvalues r) = hH.eigenvalues r :=
      Real.mul_self_sqrt (hPos.eigenvalues_pos r).le
    calc (Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary j r) *
          (Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary i r)
        = (Real.sqrt (hH.eigenvalues r) * Real.sqrt (hH.eigenvalues r)) *
            (hH.eigenvectorUnitary i r * hH.eigenvectorUnitary j r) := by ring
      _ = hH.eigenvectorUnitary i r * hH.eigenvalues r * hH.eigenvectorUnitary j r := by
          rw [hsqrt]; ring
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 ↦ hne fun i ↦ by simp [h0]
    have hpos_quad : 0 < star c ⬝ᵥ (H *ᵥ c) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hc_ne
    rw [star_trivial] at hpos_quad
    have hquad_zero : c ⬝ᵥ (H *ᵥ c) = 0 := by
      have hnorm : ‖∑ i : Fin m, c i • v i‖ ^ 2 = c ⬝ᵥ (H *ᵥ c) := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hinner]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hnorm, hc, norm_zero, sq, zero_mul]
    linarith
  exact ⟨v, hlin, hinner⟩

/-- Every affinely independent tuple `a : Fin k → E` with `k ≥ 2` admits a positive threshold
`lam0 > 0` such that for every `0 < lam < lam0`, there is an affinely independent contracted tuple
`aMinus : Fin k → EuclideanSpace ℝ (Fin (k - 1))` whose squared pairwise distances decrease by
exactly `lam ^ 2`. -/
theorem exists_contracted_simplex_tuple {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) {a : Fin k → E}
    (ha : AffineIndependent ℝ a) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam0 →
      ∃ aMinus : Fin k → EuclideanSpace ℝ (Fin (k - 1)),
        AffineIndependent ℝ aMinus ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j →
          ‖aMinus i - aMinus j‖ ^ 2 = ‖a i - a j‖ ^ 2 - lam ^ 2 := by
  let m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  let eqv : Fin (m + 1) ≃ Fin k := finCongr (by omega)
  let p : Fin (m + 1) → E := a ∘ eqv
  have hp : AffineIndependent ℝ p := ha.comp_embedding eqv.toEmbedding
  let u : Fin m → E := fun i ↦ p i.succ - p 0
  have hu : LinearIndependent ℝ u := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp
    let eSucc : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun y ↦ y.1.pred y.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2) }
    exact hli.comp eSucc eSucc.injective
  obtain ⟨lam0, hlam0, hpert⟩ := exists_posDef_perturbed_gram hm (posDef_simplexGram hu)
  refine ⟨lam0, hlam0, fun lam hlam_pos hlam_lt ↦ ?_⟩
  obtain ⟨v, hv_lin, hv_inner⟩ := exists_vectors_of_posDef (hpert hlam_pos hlam_lt)
  let pMinus : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := Fin.cons 0 v
  have hpMinus_indep : AffineIndependent ℝ pMinus := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pMinus 0]
    let ePred : {x : Fin (m + 1) // x ≠ 0} ≃ Fin m :=
      { toFun := fun y ↦ y.1.pred y.2
        invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        left_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2)
        right_inv := fun i ↦ Fin.pred_succ i }
    have hcomp : (fun y : {x : Fin (m + 1) // x ≠ 0} ↦ pMinus y.1 -ᵥ pMinus 0) = v ∘ ePred := by
      ext ⟨y, hy⟩
      rcases Fin.exists_succ_eq.mpr hy with ⟨i, rfl⟩
      simp [pMinus, ePred]
    rw [hcomp]
    exact hv_lin.comp ePred ePred.injective
  have hpMinus_dist : ∀ ⦃x y : Fin (m + 1)⦄, x ≠ y →
      ‖pMinus x - pMinus y‖ ^ 2 = ‖p x - p y‖ ^ 2 - lam ^ 2 := by
    intro x y
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y
    · intro hxy; exact (hxy rfl).elim
    · intro _
      change ‖(0 : EuclideanSpace ℝ (Fin m)) - v j‖ ^ 2 = ‖p 0 - p j.succ‖ ^ 2 - lam ^ 2
      rw [zero_sub, norm_neg, ← real_inner_self_eq_norm_sq, hv_inner j j]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, simplexGram, Matrix.of_apply,
        identPlusOnes_apply, ↓reduceIte, real_inner_self_eq_norm_sq]
      rw [norm_sub_rev (p 0) (p j.succ)]
      change ‖u j‖ ^ 2 - lam ^ 2 / 2 * 2 = ‖u j‖ ^ 2 - lam ^ 2
      ring
    · intro _
      change ‖v i - (0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ‖p i.succ - p 0‖ ^ 2 - lam ^ 2
      rw [sub_zero, ← real_inner_self_eq_norm_sq, hv_inner i i]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, simplexGram, Matrix.of_apply,
        identPlusOnes_apply, ↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖u i‖ ^ 2 - lam ^ 2 / 2 * 2 = ‖u i‖ ^ 2 - lam ^ 2
      ring
    · intro hxy
      have hij : i ≠ j := fun h ↦ hxy (congrArg Fin.succ h)
      change ‖v i - v j‖ ^ 2 = ‖p i.succ - p j.succ‖ ^ 2 - lam ^ 2
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hv_inner i i, hv_inner i j, hv_inner j j]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, simplexGram, Matrix.of_apply,
        identPlusOnes_apply, ↓reduceIte, hij]
      have hpol : ‖p i.succ - p j.succ‖ ^ 2 = ⟪u i, u i⟫ - 2 * ⟪u i, u j⟫ + ⟪u j, u j⟫ := by
        have hsub : p i.succ - p j.succ = u i - u j := by simp [u]
        rw [hsub, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rw [hpol]
      ring
  let aMinus : Fin k → EuclideanSpace ℝ (Fin m) := pMinus ∘ eqv.symm
  refine ⟨aMinus, hpMinus_indep.comp_embedding eqv.symm.toEmbedding, fun i j hij ↦ ?_⟩
  have hne : eqv.symm i ≠ eqv.symm j := fun h ↦ hij (eqv.symm.injective h)
  have h := hpMinus_dist hne
  simpa [aMinus, p] using h

/-- Strict-order indexing variant of `exists_contracted_simplex_tuple` for `i < j`. -/
theorem exists_contracted_simplex_tuple_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) {a : Fin k → E}
    (ha : AffineIndependent ℝ a) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam0 →
      ∃ aMinus : Fin k → EuclideanSpace ℝ (Fin (k - 1)),
        AffineIndependent ℝ aMinus ∧
        ∀ ⦃i j : Fin k⦄, i < j →
          ‖aMinus i - aMinus j‖ ^ 2 = ‖a i - a j‖ ^ 2 - lam ^ 2 := by
  obtain ⟨lam0, hlam0, hcontr⟩ := exists_contracted_simplex_tuple hk ha
  exact ⟨lam0, hlam0, fun lam h1 h2 ↦
    let ⟨aMinus, haMinus, hdist⟩ := hcontr h1 h2
    ⟨aMinus, haMinus, fun _ _ hij ↦ hdist (ne_of_lt hij)⟩⟩

/-- Set-level simplex contraction: every nondegenerate simplex `A` with `A.ncard ≥ 2` admits a
threshold `lam0 > 0` such that for every `0 < lam < lam0`, there is a nondegenerate simplex
`AMinus` in `EuclideanSpace ℝ (Fin (A.ncard - 1))` and a bijection `e : A ≃ AMinus` decreasing
every squared distance between distinct vertices by `lam ^ 2`. -/
theorem exists_contracted_simplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hA : IsNondegenerateSimplex A)
    (hk : 2 ≤ A.ncard) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam0 →
      ∃ (AMinus : Set (EuclideanSpace ℝ (Fin (A.ncard - 1)))) (e : A ≃ AMinus),
        IsNondegenerateSimplex AMinus ∧
        ∀ x y : A, x ≠ y →
          ‖(e x : EuclideanSpace ℝ (Fin (A.ncard - 1))) - (e y : _)‖ ^ 2 =
            ‖(x : E) - (y : E)‖ ^ 2 - lam ^ 2 := by
  obtain ⟨a, ha_range, ha_inj, ha_indep⟩ := hA.exists_fin_indexing
  obtain ⟨lam0, hlam0, hcontr⟩ := exists_contracted_simplex_tuple hk ha_indep
  refine ⟨lam0, hlam0, fun lam hlam_pos hlam_lt ↦ ?_⟩
  obtain ⟨aMinus, haMinus_indep, hdist⟩ := hcontr hlam_pos hlam_lt
  have : Nonempty (Fin A.ncard) := ⟨⟨0, by omega⟩⟩
  let AMinus : Set (EuclideanSpace ℝ (Fin (A.ncard - 1))) := Set.range aMinus
  have hAMinus_simp : IsNondegenerateSimplex AMinus :=
    isNondegenerateSimplex_range_of_affineIndependent haMinus_indep
  let toA : Fin A.ncard → A := fun i ↦ ⟨a i, ha_range ▸ Set.mem_range_self i⟩
  have htoA_bij : Function.Bijective toA :=
    ⟨fun i j h ↦ ha_inj (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := ha_range ▸ hx; ⟨i, Subtype.ext hi⟩⟩
  let eA : Fin A.ncard ≃ A := Equiv.ofBijective toA htoA_bij
  let eAMinus : Fin A.ncard ≃ AMinus := Equiv.ofInjective aMinus haMinus_indep.injective
  let e : A ≃ AMinus := eA.symm.trans eAMinus
  have heA_val : ∀ x : A, a (eA.symm x) = (x : E) := fun x ↦ by
    change (eA (eA.symm x) : E) = (x : E)
    rw [eA.apply_symm_apply]
  refine ⟨AMinus, e, hAMinus_simp, fun x y hxy ↦ ?_⟩
  have hij : eA.symm x ≠ eA.symm y := fun h ↦ hxy (eA.symm.injective h)
  change ‖aMinus (eA.symm x) - aMinus (eA.symm y)‖ ^ 2 = ‖(x : E) - (y : E)‖ ^ 2 - lam ^ 2
  rw [hdist hij, heA_val x, heA_val y]

end Contraction

/-! ### 3. Regular Simplices of Prescribed Edge Length and Orthogonal Simplex Lifts -/

section OrthogonalLift

/-- The `N`-point regular simplex tuple in `EuclideanSpace ℝ (Fin N)` of edge length `lam` (for
`0 ≤ lam`), sending `i : Fin N` to `(lam / Real.sqrt 2) • EuclideanSpace.single i 1`. -/
noncomputable def regularSimplexTuple (N : ℕ) (lam : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  (lam / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ)

theorem regularSimplexTuple_def (N : ℕ) (lam : ℝ) (i : Fin N) :
    regularSimplexTuple N lam i = (lam / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp, grind =]
theorem regularSimplexTuple_apply (N : ℕ) (lam : ℝ) (i j : Fin N) :
    regularSimplexTuple N lam i j = if j = i then lam / Real.sqrt 2 else 0 := by
  simp [regularSimplexTuple_def, EuclideanSpace.single, PiLp.single_apply]

/-- For `lam ≠ 0`, `regularSimplexTuple N lam` is linearly independent over `ℝ`. -/
theorem linearIndependent_regularSimplexTuple {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    LinearIndependent ℝ (regularSimplexTuple N lam) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let L := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
  have hi : L (∑ j : Fin N, c j • regularSimplexTuple N lam j) i = 0 := by
    rw [hc, map_zero]; rfl
  rw [map_sum, Finset.sum_apply] at hi
  have hterm : ∀ j : Fin N, L (c j • regularSimplexTuple N lam j) i =
      if i = j then c j * (lam / Real.sqrt 2) else 0 := fun j ↦ by
    rw [map_smul]
    change c j * regularSimplexTuple N lam j i = _
    rw [regularSimplexTuple_apply]
    split_ifs <;> ring
  simp_rw [hterm] at hi
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  have hdiv_ne : lam / Real.sqrt 2 ≠ 0 := div_ne_zero hlam (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact (mul_eq_zero.mp hi).resolve_right hdiv_ne

/-- For `lam ≠ 0`, `regularSimplexTuple N lam` is affinely independent over `ℝ`. -/
theorem affineIndependent_regularSimplexTuple {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    AffineIndependent ℝ (regularSimplexTuple N lam) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact affineIndependent_of_subsingleton ℝ _
  · let z := regularSimplexTuple N lam
    let i₀ : Fin N := ⟨0, hN⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ z i₀, Fintype.linearIndependent_iff]
    intro c hc j
    let L := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
    have hj : L (∑ x : {x : Fin N // x ≠ i₀}, c x • (z x.1 -ᵥ z i₀)) j.1 = 0 := by
      rw [hc, map_zero]; rfl
    rw [map_sum, Finset.sum_apply] at hj
    have hterm : ∀ x : {x : Fin N // x ≠ i₀}, L (c x • (z x.1 -ᵥ z i₀)) j.1 =
        if j = x then c x * (lam / Real.sqrt 2) else 0 := fun x ↦ by
      rw [map_smul]
      change c x * (z x.1 j.1 - z i₀ j.1) = _
      have hi₀_zero : z i₀ j.1 = 0 := by simp [z, regularSimplexTuple_apply, j.2]
      rw [hi₀_zero, sub_zero, regularSimplexTuple_apply]
      by_cases hjx : j = x
      · subst hjx; simp
      · have hjx_val : j.1 ≠ x.1 := fun h ↦ hjx (Subtype.ext h)
        simp [hjx, hjx_val]
    simp_rw [hterm] at hj
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    have hdiv_ne : lam / Real.sqrt 2 ≠ 0 := div_ne_zero hlam (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact (mul_eq_zero.mp hj).resolve_right hdiv_ne

/-- Distinct vertices of `regularSimplexTuple N lam` have squared distance `lam ^ 2`. -/
theorem norm_sub_regularSimplexTuple_sq {N : ℕ} (lam : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ‖regularSimplexTuple N lam i - regularSimplexTuple N lam j‖ ^ 2 = lam ^ 2 := by
  have h1 : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin N, (if k = i then (1 : ℝ) else 0) ^ 2 = 1 := by
      simp [apply_ite (fun t : ℝ ↦ t ^ 2)]
    have hs2 : ∑ k : Fin N, (if k = j then (1 : ℝ) else 0) ^ 2 = 1 := by
      simp [apply_ite (fun t : ℝ ↦ t ^ 2)]
    have hs12 : ∑ k : Fin N,
        2 * (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    rw [hs1, hs2, hs12]
    norm_num
  rw [regularSimplexTuple_def, regularSimplexTuple_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, h1, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Orthogonal `L²` lift of a family `y : Fin N → EY` by `regularSimplexTuple N lam`, mapping
`i : Fin N` to `(y i, regularSimplexTuple N lam i)` in
`WithLp 2 (EY × EuclideanSpace ℝ (Fin N))`. -/
noncomputable def orthogonalSimplexLift {EY : Type*} {N : ℕ} (y : Fin N → EY) (lam : ℝ)
    (i : Fin N) : WithLp 2 (EY × EuclideanSpace ℝ (Fin N)) :=
  WithLp.toLp 2 (y i, regularSimplexTuple N lam i)

theorem orthogonalSimplexLift_def {EY : Type*} {N : ℕ} (y : Fin N → EY) (lam : ℝ) (i : Fin N) :
    orthogonalSimplexLift y lam i = WithLp.toLp 2 (y i, regularSimplexTuple N lam i) := by rfl

@[simp, grind =]
theorem orthogonalSimplexLift_fst {EY : Type*} {N : ℕ} (y : Fin N → EY) (lam : ℝ) (i : Fin N) :
    (orthogonalSimplexLift y lam i).fst = y i := by rfl

@[simp, grind =]
theorem orthogonalSimplexLift_snd {EY : Type*} {N : ℕ} (y : Fin N → EY) (lam : ℝ) (i : Fin N) :
    (orthogonalSimplexLift y lam i).snd = regularSimplexTuple N lam i := by rfl

/-- For `0 < lam`, `orthogonalSimplexLift y lam` is affinely independent for any tuple `y`, since
an affine relation on `(y i, z i)` projects to an affine relation on the regular simplex `z`. -/
theorem affineIndependent_orthogonalSimplexLift {EY : Type*} [NormedAddCommGroup EY]
    [InnerProductSpace ℝ EY] {N : ℕ} (y : Fin N → EY) {lam : ℝ} (hlam : 0 < lam) :
    AffineIndependent ℝ (orthogonalSimplexLift y lam) := by
  let sndLin : WithLp 2 (EY × EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun p ↦ p.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : sndLin.toAffineMap ∘ orthogonalSimplexLift y lam = regularSimplexTuple N lam := rfl
  exact (hcomp ▸ affineIndependent_regularSimplexTuple hlam.ne').of_comp sndLin.toAffineMap

/-- For `0 < lam`, `orthogonalSimplexLift y lam` is injective. -/
theorem injective_orthogonalSimplexLift {EY : Type*} [NormedAddCommGroup EY]
    [InnerProductSpace ℝ EY] {N : ℕ} (y : Fin N → EY) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (orthogonalSimplexLift y lam) :=
  (affineIndependent_orthogonalSimplexLift y hlam).injective

/-- For `1 ≤ N` and `0 < lam`, the range of `orthogonalSimplexLift y lam` is a nondegenerate
simplex. -/
theorem isNondegenerateSimplex_range_orthogonalSimplexLift {EY : Type*} [NormedAddCommGroup EY]
    [InnerProductSpace ℝ EY] {N : ℕ} (hN : 1 ≤ N) (y : Fin N → EY) {lam : ℝ} (hlam : 0 < lam) :
    IsNondegenerateSimplex (Set.range (orthogonalSimplexLift y lam)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact isNondegenerateSimplex_range_of_affineIndependent
    (affineIndependent_orthogonalSimplexLift y hlam)

/-- Distinct vertices of `orthogonalSimplexLift y lam` add `lam ^ 2` to the squared distances of
`y`. -/
theorem norm_sub_orthogonalSimplexLift_sq {EY : Type*} [NormedAddCommGroup EY]
    {N : ℕ} (y : Fin N → EY) (lam : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ‖orthogonalSimplexLift y lam i - orthogonalSimplexLift y lam j‖ ^ 2 =
      ‖y i - y j‖ ^ 2 + lam ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y i - y j‖ ^ 2 + ‖regularSimplexTuple N lam i - regularSimplexTuple N lam j‖ ^ 2 = _
  rw [norm_sub_regularSimplexTuple_sq lam hij]

/-- Coordinate-space realization of the orthogonal simplex lift: for any `y : Fin N → EY` and
`0 < lam`, there exist `M : ℕ` and an affinely independent tuple
`b : Fin N → EuclideanSpace ℝ (Fin M)` whose squared distances exceed those of `y` by `lam ^ 2`. -/
theorem exists_orthogonal_simplex_lift_tuple {EY : Type*} [NormedAddCommGroup EY]
    [InnerProductSpace ℝ EY] {N : ℕ} (y : Fin N → EY) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (M : ℕ) (b : Fin N → EuclideanSpace ℝ (Fin M)),
      AffineIndependent ℝ b ∧
      ∀ ⦃i j : Fin N⦄, i ≠ j → ‖b i - b j‖ ^ 2 = ‖y i - y j‖ ^ 2 + lam ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, Fin.elim0, affineIndependent_of_subsingleton ℝ _, fun i ↦ Fin.elim0 i⟩
  · let b₀ := orthogonalSimplexLift y lam
    have hb₀_simp : IsNondegenerateSimplex (Set.range b₀) :=
      isNondegenerateSimplex_range_orthogonalSimplexLift hN y hlam
    obtain ⟨M, B, _, hcong⟩ := exists_congruent_subset_euclideanSpace hb₀_simp.finite
    have hB_simp : IsNondegenerateSimplex B := hb₀_simp.of_areCongruent hcong
    rw [Set.areCongruent_def] at hcong
    obtain ⟨e, he⟩ := hcong
    let b : Fin N → EuclideanSpace ℝ (Fin M) := fun i ↦ (e ⟨b₀ i, i, rfl⟩ : EuclideanSpace ℝ _)
    have hb_inj : Function.Injective b := fun i j hij ↦ by
      have heq := e.injective (Subtype.ext hij)
      exact (injective_orthogonalSimplexLift y hlam) (congrArg Subtype.val heq)
    have hrange : Set.range b = B := by
      ext z
      simp only [Set.mem_range, b]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e ⟨b₀ i, i, rfl⟩).2, fun hz ↦ ?_⟩
      obtain ⟨i, hi⟩ := (e.symm ⟨z, hz⟩).2
      refine ⟨i, ?_⟩
      have h1 : (⟨b₀ i, i, rfl⟩ : Set.range b₀) = e.symm ⟨z, hz⟩ := Subtype.ext hi
      rw [h1, e.apply_symm_apply]
    have hb_indep : AffineIndependent ℝ b :=
      (hrange ▸ hB_simp.affineIndependent).of_set_of_injective hb_inj
    refine ⟨M, b, hb_indep, fun i j hij ↦ ?_⟩
    have hd : dist (b₀ i) (b₀ j) = dist (b i) (b j) := he.dist_eq ⟨b₀ i, i, rfl⟩ ⟨b₀ j, j, rfl⟩
    rw [dist_eq_norm, dist_eq_norm] at hd
    rw [← hd, norm_sub_orthogonalSimplexLift_sq y lam hij]

private lemma lift_congruent_subset_along_orthogonalLift {E F HY : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup HY] [InnerProductSpace ℝ HY]
    {N : ℕ} {y : Fin N → HY} (hy_inj : Function.Injective y)
    {lam : ℝ} (hlam : 0 < lam)
    {S : Set E} {SMinus : Set F} (eS : S ≃ SMinus)
    (heS : ∀ x₁ x₂ : S, x₁ ≠ x₂ →
      ‖(eS x₁ : F) - (eS x₂ : F)‖ ^ 2 = ‖(x₁ : E) - (x₂ : E)‖ ^ 2 - lam ^ 2)
    {SMinus' : Set HY} (hsub : SMinus' ⊆ Set.range y) (hcong : SMinus.AreCongruent SMinus') :
    let eY : Fin N ≃ Set.range y := Equiv.ofInjective y hy_inj
    let b := orthogonalSimplexLift y lam
    let eB : Fin N ≃ Set.range b := Equiv.ofInjective b (injective_orthogonalSimplexLift y hlam)
    let liftEquiv : Set.range y ≃ Set.range b := eY.symm.trans eB
    ∃ (S' : Set (WithLp 2 (HY × EuclideanSpace ℝ (Fin N)))) (hS'sub : S' ⊆ Set.range b),
      S.AreCongruent S' ∧
      (∀ (z : WithLp 2 (HY × EuclideanSpace ℝ (Fin N))) (hz : z ∈ S'),
        ∃ (u : HY) (hu : u ∈ SMinus'),
          (⟨z, hS'sub hz⟩ : Set.range b) = liftEquiv ⟨u, hsub hu⟩) ∧
      (∀ (z₁ : WithLp 2 (HY × EuclideanSpace ℝ (Fin N))) (hz₁ : z₁ ∈ S')
          (z₂ : WithLp 2 (HY × EuclideanSpace ℝ (Fin N))) (hz₂ : z₂ ∈ S'),
        ∃ (u₁ : HY) (hu₁ : u₁ ∈ SMinus') (u₂ : HY) (hu₂ : u₂ ∈ SMinus'),
          (⟨z₁, hS'sub hz₁⟩ : Set.range b) = liftEquiv ⟨u₁, hsub hu₁⟩ ∧
          (⟨z₂, hS'sub hz₂⟩ : Set.range b) = liftEquiv ⟨u₂, hsub hu₂⟩ ∧
          (u₁ = u₂ → z₁ = z₂)) := by
  intro eY b eB liftEquiv
  rw [Set.areCongruent_def] at hcong
  obtain ⟨e', he'⟩ := hcong
  let toY : S → Set.range y := fun x ↦ ⟨(e' (eS x)).1, hsub (e' (eS x)).2⟩
  have htoY_inj : Function.Injective toY := fun x₁ x₂ h ↦
    eS.injective (e'.injective (Subtype.ext (Subtype.mk.inj h)))
  let g : S → WithLp 2 (HY × EuclideanSpace ℝ (Fin N)) := fun x ↦ (liftEquiv (toY x)).1
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
    htoY_inj (liftEquiv.injective (Subtype.ext h))
  have hy_val : ∀ u : Set.range y, y (eY.symm u) = u.1 := fun u ↦
    congrArg Subtype.val (eY.apply_symm_apply u)
  have hg_dist : ∀ x₁ x₂ : S, dist (x₁ : E) (x₂ : E) = dist (g x₁) (g x₂) := fun x₁ x₂ ↦ by
    by_cases hx : x₁ = x₂
    · subst hx; simp
    · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
      have hij : eY.symm (toY x₁) ≠ eY.symm (toY x₂) := fun h ↦
        hx (htoY_inj (eY.symm.injective h))
      have hlift_sq : ‖g x₁ - g x₂‖ ^ 2 = ‖(toY x₁).1 - (toY x₂).1‖ ^ 2 + lam ^ 2 := by
        change ‖b (eY.symm (toY x₁)) - b (eY.symm (toY x₂))‖ ^ 2 = _
        rw [norm_sub_orthogonalSimplexLift_sq y lam hij, hy_val (toY x₁), hy_val (toY x₂)]
      have he'_dist : ‖(toY x₁).1 - (toY x₂).1‖ = ‖(eS x₁ : F) - (eS x₂ : F)‖ := by
        simpa [toY, dist_eq_norm] using (he'.dist_eq (eS x₁) (eS x₂)).symm
      rw [hlift_sq, he'_dist, heS x₁ x₂ hx]
      ring
  let S' : Set (WithLp 2 (HY × EuclideanSpace ℝ (Fin N))) := Set.range g
  have hS'sub : S' ⊆ Set.range b := by rintro _ ⟨x, rfl⟩; exact (liftEquiv (toY x)).2
  have hS_cong : S.AreCongruent S' :=
    (Set.areCongruent_def _ _).mpr ⟨Equiv.ofInjective g hg_inj,
      congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ hg_dist x₁ x₂⟩
  refine ⟨S', hS'sub, hS_cong, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(e' (eS x)).1, (e' (eS x)).2, rfl⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    refine ⟨(e' (eS x₁)).1, (e' (eS x₁)).2, (e' (eS x₂)).1, (e' (eS x₂)).2, rfl, rfl, fun hu ↦ ?_⟩
    have htoY_eq : toY x₁ = toY x₂ := Subtype.ext hu
    exact congrArg Subtype.val (congrArg liftEquiv htoY_eq)

/-- Lifting an ordinary `q`-color Ramsey witness `Y` of a contracted target `AMinus` to a
nondegenerate simplex witness `B ⊆ ℝ^M` arrowing `A` in `q` colors. -/
theorem exists_simplex_euclideanArrow_lift {E F HY : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup HY] [InnerProductSpace ℝ HY]
    {A : Set E} {AMinus : Set F} {Y : Set HY} {q : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hY_fin : Y.Finite) (hY_ne : Y.Nonempty)
    (eA : A ≃ AMinus)
    (heA : ∀ x y : A, x ≠ y →
      ‖(eA x : F) - (eA y : F)‖ ^ 2 = ‖(x : E) - (y : E)‖ ^ 2 - lam ^ 2)
    (harrow : Y.EuclideanArrow q AMinus) :
    ∃ (M : ℕ) (B : Set (EuclideanSpace ℝ (Fin M))),
      IsNondegenerateSimplex B ∧ B.EuclideanArrow q A := by
  have : Finite Y := hY_fin.to_subtype
  let N : ℕ := Y.ncard
  have hN : 1 ≤ N := (Set.ncard_pos hY_fin).mpr hY_ne
  let eqvY : Fin N ≃ Y := (Finite.equivFinOfCardEq (Set.ncard_def Y).symm).symm
  let y : Fin N → HY := fun i ↦ (eqvY i : HY)
  have hy_inj : Function.Injective y := Subtype.val_injective.comp eqvY.injective
  have hy_range : Set.range y = Y := by
    ext u; simp only [Set.mem_range, y]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqvY i).2, fun hu ↦ ⟨eqvY.symm ⟨u, hu⟩, by simp⟩⟩
  let b := orthogonalSimplexLift y lam
  let B₀ : Set (WithLp 2 (HY × EuclideanSpace ℝ (Fin N))) := Set.range b
  have hB₀_simp : IsNondegenerateSimplex B₀ :=
    isNondegenerateSimplex_range_orthogonalSimplexLift hN y hlam
  let eY : Fin N ≃ Set.range y := Equiv.ofInjective y hy_inj
  let eB : Fin N ≃ B₀ := Equiv.ofInjective b (injective_orthogonalSimplexLift y hlam)
  let liftEquiv : Set.range y ≃ B₀ := eY.symm.trans eB
  have hY_cong : (Set.range y).AreCongruent Y := by
    rw [hy_range]; exact Set.AreCongruent.refl Y
  have harrow_ry : (Set.range y).EuclideanArrow q AMinus :=
    harrow.of_areCongruent_left hY_cong.symm
  have harrow_B₀ : B₀.EuclideanArrow q A := by
    rw [Set.euclideanArrow_iff]
    intro χ
    obtain ⟨c, AMinus', hsub, hcong, hmono⟩ :=
      Set.euclideanArrow_iff.mp harrow_ry (fun u ↦ χ (liftEquiv u))
    obtain ⟨A', hA'sub, hA_cong, hfib, _⟩ :=
      lift_congruent_subset_along_orthogonalLift hy_inj hlam eA heA hsub hcong
    refine ⟨c, A', hA'sub, hA_cong, fun z hz ↦ ?_⟩
    obtain ⟨u, hu, hzeq⟩ := hfib z hz
    rw [hzeq]
    exact hmono u hu
  obtain ⟨M, B, _, hB_cong⟩ := exists_congruent_subset_euclideanSpace hB₀_simp.finite
  exact ⟨M, B, hB₀_simp.of_areCongruent hB_cong, harrow_B₀.of_areCongruent_left hB_cong⟩

/-- Lifting a finite canonical Ramsey witness `Y` of simultaneously contracted configurations
`SMinus` and `TMinus` to a nondegenerate simplex witness `R ⊆ ℝ^N` satisfying
`CanonicalArrow R S T`. -/
theorem exists_simplex_canonicalArrow_lift {E₁ E₂ F₁ F₂ HY : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    [NormedAddCommGroup HY] [InnerProductSpace ℝ HY]
    {S : Set E₁} {T : Set E₂} {SMinus : Set F₁} {TMinus : Set F₂} {Y : Set HY}
    {lam : ℝ} (hlam : 0 < lam) (hY_fin : Y.Finite) (hY_ne : Y.Nonempty)
    (eS : S ≃ SMinus)
    (heS : ∀ x y : S, x ≠ y →
      ‖(eS x : F₁) - (eS y : F₁)‖ ^ 2 = ‖(x : E₁) - (y : E₁)‖ ^ 2 - lam ^ 2)
    (eT : T ≃ TMinus)
    (heT : ∀ x y : T, x ≠ y →
      ‖(eT x : F₂) - (eT y : F₂)‖ ^ 2 = ‖(x : E₂) - (y : E₂)‖ ^ 2 - lam ^ 2)
    (harrow : CanonicalArrow Y SMinus TMinus) :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧ CanonicalArrow R S T := by
  have : Finite Y := hY_fin.to_subtype
  let M : ℕ := Y.ncard
  have hM : 1 ≤ M := (Set.ncard_pos hY_fin).mpr hY_ne
  let eqvY : Fin M ≃ Y := (Finite.equivFinOfCardEq (Set.ncard_def Y).symm).symm
  let y : Fin M → HY := fun i ↦ (eqvY i : HY)
  have hy_inj : Function.Injective y := Subtype.val_injective.comp eqvY.injective
  have hy_range : Set.range y = Y := by
    ext u; simp only [Set.mem_range, y]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqvY i).2, fun hu ↦ ⟨eqvY.symm ⟨u, hu⟩, by simp⟩⟩
  let b := orthogonalSimplexLift y lam
  let R₀ : Set (WithLp 2 (HY × EuclideanSpace ℝ (Fin M))) := Set.range b
  have hR₀_simp : IsNondegenerateSimplex R₀ :=
    isNondegenerateSimplex_range_orthogonalSimplexLift hM y hlam
  let eY : Fin M ≃ Set.range y := Equiv.ofInjective y hy_inj
  let eR₀ : Fin M ≃ R₀ := Equiv.ofInjective b (injective_orthogonalSimplexLift y hlam)
  let liftEquiv : Set.range y ≃ R₀ := eY.symm.trans eR₀
  have hY_cong : (Set.range y).AreCongruent Y := by
    rw [hy_range]; exact Set.AreCongruent.refl Y
  have harrow_ry : CanonicalArrow (Set.range y) SMinus TMinus :=
    harrow.of_areCongruent_host hY_cong.symm
  have harrow_R₀ : CanonicalArrow R₀ S T := by
    rw [canonicalArrow_iff]
    intro C χ
    rcases harrow_ry.elim_coloring (fun u ↦ χ (liftEquiv u)) with hmono | hrain
    · obtain ⟨SMinus', hsub, hcong, hcol⟩ := hasMonoCopy_iff.mp hmono
      obtain ⟨S', hS'sub, hS_cong, hfib, _⟩ :=
        lift_congruent_subset_along_orthogonalLift hy_inj hlam eS heS hsub hcong
      refine Or.inl (hasMonoCopy_iff.mpr ⟨S', hS'sub, hS_cong, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩)
      obtain ⟨u₁, hu₁, hz₁eq⟩ := hfib z₁ hz₁
      obtain ⟨u₂, hu₂, hz₂eq⟩ := hfib z₂ hz₂
      rw [hz₁eq, hz₂eq]
      exact hcol u₁ hu₁ u₂ hu₂
    · obtain ⟨TMinus', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
      obtain ⟨T', hT'sub, hT_cong, _, hpair⟩ :=
        lift_congruent_subset_along_orthogonalLift hy_inj hlam eT heT hsub hcong
      refine Or.inr (hasRainbowCopy_iff.mpr ⟨T', hT'sub, hT_cong, fun z₁ hz₁ z₂ hz₂ hcol_eq ↦ ?_⟩)
      obtain ⟨u₁, hu₁, u₂, hu₂, hz₁eq, hz₂eq, himp⟩ := hpair z₁ hz₁ z₂ hz₂
      rw [hz₁eq, hz₂eq] at hcol_eq
      exact himp (hinj u₁ hu₁ u₂ hu₂ hcol_eq)
  obtain ⟨N, R, _, hR_cong⟩ := exists_congruent_subset_euclideanSpace hR₀_simp.finite
  exact ⟨N, R, hR₀_simp.of_areCongruent hR_cong, harrow_R₀.of_areCongruent_host hR_cong⟩

end OrthogonalLift

/-! ### 4. Simplex Ordinary Ramsey Witness Lemma -/

section SimplexWitness

/-- For every nondegenerate simplex `A` with at least two vertices and every positive integer
`q ≥ 1`, there exists a nondegenerate simplex `B ⊆ ℝ^M` in some ambient dimension `M` such that
`B` arrows `A` in `q` colors. -/
theorem exists_simplex_euclideanArrow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hA : IsNondegenerateSimplex A)
    (hk : 2 ≤ A.ncard) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (M : ℕ) (B : Set (EuclideanSpace ℝ (Fin M))),
      IsNondegenerateSimplex B ∧ B.EuclideanArrow q A := by
  obtain ⟨lam0, hlam0, hcontr⟩ := exists_contracted_simplex hA hk
  let lam : ℝ := lam0 / 2
  have hlam_pos : 0 < lam := half_pos hlam0
  obtain ⟨AMinus, eA, hAMinus, heA⟩ := hcontr hlam_pos (half_lt_self hlam0)
  obtain ⟨_, Y, hY_fin, hY_arrow⟩ :=
    exists_finite_euclideanArrow_of_isNondegenerateSimplex hAMinus hq
  have hY_ne : Y.Nonempty := nonempty_of_euclideanArrow hq hAMinus.nonempty hY_arrow
  exact exists_simplex_euclideanArrow_lift hlam_pos hY_fin hY_ne eA heA hY_arrow

end SimplexWitness

end Papers.arxiv_2607_11782
