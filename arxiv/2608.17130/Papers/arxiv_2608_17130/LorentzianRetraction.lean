module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17130.LorentzianMinors
public import Papers.arxiv_2608_17130.UnionAndInduction

import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Projective Equivalence of Lorentzian Section Retractions, Sum Retraction, and Caged Union

Formalizes Lemma 6.6 through Corollary 6.12 from Section 6 of Ari Pomeranz,
*Caged Retractions of Polymatroids* (`arXiv:2608.17130`).

## Main declarations & source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{lemma:1_pos_eigval_gives_rk1}` (Lemma 6.6): `fromBlocks_isHermitian_of_isSymm`,
  `rank_offDiag_le_one_of_card_pos_eigenvalues`.
- `\label{theorem:projective_eq_of_lorentzian_sections}`,
  `\label{cor:all_lorentzian_sections_projectively_equiv}` (Thm 6.7–Cor 6.8):
  `projective_eq_of_lorentzian_sections`, `projEquiv_of_lorentzian_sections`,
  `all_lorentzian_sections_projectively_equiv`, `projEquiv_all_lorentzian_sections`.
- `\label{def:lorentzian_retraction_sum}`, `\label{cor:lorentzian_retraction_sum}`
  (Def 6.9–Cor 6.10): `gfRetractSum`, `retractProdSectionVectorsEquivKmax`,
  `coeff_gfRetractSum_eq_sum_kmax`, `toMvPolynomial_gfRetractSum_eq_sum_kmax`,
  `exists_pos_smul_gfRetract_eq_gfRetractSum`, `isLorentzianGenFun_gfRetractSum`.
- Remark 6.11: `multiAffinePart`, `retract_one_eq_multiAffineSupp`,
  `gfRetractSum_one_eq_multiAffinePart`, `isLorentzianGenFun_multiAffinePart`.
- `\label{cor:lorentzian_caged_union}` (Corollary 6.12): `gfMul`, `supp_gfMul_of_nonneg`,
  `isLorentzianGenFun_gfMul`, `lorentzian_caged_union`, `lorentzian_caged_union_sum`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators Matrix

/-! ### 1. Off-Diagonal Block Rank Bound and Adjacent Sections (Lemma 6.6 & Theorem 6.7) -/

/-- Symmetry of a real block matrix $\begin{pmatrix} A & C \\ C^{\mathsf{T}} & 0 \end{pmatrix}$
whenever $A$ is symmetric. -/
theorem fromBlocks_isHermitian_of_isSymm {m k : Type*} {A : Matrix m m ℝ} (hA : A.IsSymm)
    (C : Matrix m k ℝ) : (Matrix.fromBlocks A C Cᵀ 0).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_transpose, Matrix.transpose_zero]

/-- **Lemma 6.6**: if $A \in \mathbb{R}^{m \times m}$ is symmetric, $C \in \mathbb{R}^{m \times k}$,
and $\begin{pmatrix} A & C \\ C^{\mathsf{T}} & 0 \end{pmatrix}$ has at most one positive
eigenvalue, then $\mathrm{rank}(C) \le 1$. -/
theorem rank_offDiag_le_one_of_card_pos_eigenvalues {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq (m ⊕ k)] {A : Matrix m m ℝ} (hA : A.IsSymm) (C : Matrix m k ℝ)
    (heig : Fintype.card {s : m ⊕ k // 0 <
      (fromBlocks_isHermitian_of_isSymm hA C).eigenvalues s} ≤ 1) :
    C.rank ≤ 1 :=
  (fromBlocks_isHermitian_of_isSymm hA C).rank_offDiag_le_one heig

private lemma two_by_two_cross_eq_of_rank_le_one {m k : Type*} [Fintype k]
    (C : Matrix m k ℝ) (hr : C.rank ≤ 1) (r₁ r₂ : m) (c₁ c₂ : k) :
    C r₁ c₁ * C r₂ c₂ = C r₁ c₂ * C r₂ c₁ := by
  by_cases hc : C.col c₂ = 0
  · have h1 : C r₁ c₂ = 0 := congrFun hc r₁
    have h2 : C r₂ c₂ = 0 := congrFun hc r₂
    simp [h1, h2]
  · let W := Submodule.span ℝ (Set.range C.col)
    have hW_fin : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range C.col)
    have hW_dim : Module.finrank ℝ W ≤ 1 := by rwa [← Matrix.rank_eq_finrank_span_cols]
    let w₂ : W := ⟨C.col c₂, Submodule.subset_span ⟨c₂, rfl⟩⟩
    have hw₂ : w₂ ≠ 0 := fun h0 ↦ hc (congrArg Subtype.val h0)
    have hspan_top : (ℝ ∙ w₂) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_span_singleton hw₂, finrank_top]; exact hW_dim)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hspan_top ▸ Submodule.mem_top :
        (⟨C.col c₁, Submodule.subset_span ⟨c₁, rfl⟩⟩ : W) ∈ (ℝ ∙ w₂))
    have hcol : ∀ u : m, a * C u c₂ = C u c₁ := fun u ↦ by
      simpa [w₂, smul_eq_mul] using congrArg (fun x : W ↦ x.1 u) ha
    rw [← hcol r₁, ← hcol r₂]; ring

private lemma hessian_block_B_offdiag {n : ℕ} {f : ExpGenFun n ℝ} (hJ : IsMConvexSet f.supp)
    {κ x τ α β : Fin n → ℕ} (l j : Fin n) (hjl : j ≠ l) (hαproj : kproj κ α = x)
    (hαmax : α ∈ kmax κ f.supp) (hα_eq : α = x + τ) (hxl : x l = κ l) (hτl_pos : 0 < τ l)
    (hxj_le : x j ≤ κ j) (hxj_ge : 1 ≤ x j) (hτj0 : τ j = 0)
    (hβ_def : β = fun s ↦ if s = l then α l - 1 else if s = j then α j - 1 else α s)
    {u v : Fin n} (hu : β u < κ u) (hv : β v < κ v) (huv : u ≠ v) :
    f.coeff (β + Pi.single u 1 + Pi.single v 1) = 0 := by
  by_contra hne
  let γ : Fin n → ℕ := β + Pi.single u 1 + Pi.single v 1
  have hγ_supp : γ ∈ f.supp := ExpGenFun.mem_supp_iff.mpr hne
  have hαl : α l = x l + τ l := congrFun hα_eq l
  have hαj : α j = x j + τ j := congrFun hα_eq j
  have hul : u ≠ l := fun h ↦ by subst h; simp only [hβ_def, ↓reduceIte] at hu; omega
  have hvl : v ≠ l := fun h ↦ by subst h; simp only [hβ_def, ↓reduceIte] at hv; omega
  have hstep : ∀ s : Fin n, kproj κ γ s + (if s = j then 1 else 0) =
      kproj κ α s + (if s = u then 1 else 0) + (if s = v then 1 else 0) := by
    intro s
    have hαs := congrFun hαproj s
    have hγs : γ s = β s + (if s = u then 1 else 0) + (if s = v then 1 else 0) := by
      simp [γ, Pi.single_apply]
    have hmin : min (α s) (κ s) = x s := by simpa [kproj_apply] using hαs
    rw [hαs, kproj_apply, hγs]
    by_cases hsl : s = l
    · subst hsl; have hβs : β s = α s - 1 := by rw [hβ_def]; simp
      simp [hβs, hjl.symm, hul.symm, hvl.symm]; omega
    · by_cases hsj : s = j
      · subst hsj; have hβs : β s = α s - 1 := by rw [hβ_def]; simp [hsl]
        rw [hβs, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        by_cases hsu : s = u
        · subst hsu; simp [huv, hαj, hτj0]; omega
        · by_cases hsv : s = v
          · subst hsv; simp [hsu, hαj, hτj0]; omega
          · simp [hsu, hsv, hαj, hτj0]; omega
      · have hβs : β s = α s := by rw [hβ_def]; simp [hsl, hsj]
        rw [hβs, ite_eq_right_iff.mpr fun h ↦ absurd h hsj, add_zero]
        by_cases hsu : s = u
        · subst hsu; have hlt : α s < κ s := hβs ▸ hu; simp [huv]; omega
        · by_cases hsv : s = v
          · subst hsv; have hlt : α s < κ s := hβs ▸ hv; simp [hsu]; omega
          · simp [hsu, hsv, hmin]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun s _ ↦ hstep s
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← vecSize_def] at hsum
  have hmax_le := ((Jmax_size_description hJ κ α).mp hαmax).2 γ hγ_supp; omega

private lemma matrix_fromBlocks_lorentzian_cross_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH_symm : H.IsSymm) (hH_sig : H.HasLorentzianSignature) (p : Fin n → Prop)
    (hB_offdiag : ∀ u v, ¬ p u → ¬ p v → u ≠ v → H u v = 0)
    (hB_diag : ∀ u, ¬ p u → 0 ≤ H u u) (u₀ u₁ v₀ v₁ : Fin n) (hu₀ : p u₀) (hu₁ : p u₁)
    (hv₀ : ¬ p v₀) (hv₁ : ¬ p v₁) : H u₀ v₀ * H u₁ v₁ = H u₀ v₁ * H u₁ v₀ := by
  classical
  let m_idx := {s : Fin n // p s}; let n_idx := {s : Fin n // ¬ p s}
  let e : m_idx ⊕ n_idx ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun s ↦ if h : p s then Sum.inl ⟨s, h⟩ else Sum.inr ⟨s, h⟩
      left_inv := fun a ↦ by rcases a with ⟨s, hs⟩ | ⟨s, hs⟩ <;> simp [hs]
      right_inv := fun s ↦ by by_cases h : p s <;> simp [h] }
  let A : Matrix m_idx m_idx ℝ := fun u v ↦ H u.1 v.1
  let C : Matrix m_idx n_idx ℝ := fun u v ↦ H u.1 v.1
  let B : Matrix n_idx n_idx ℝ := fun u v ↦ H u.1 v.1
  let M : Matrix (m_idx ⊕ n_idx) (m_idx ⊕ n_idx) ℝ := Matrix.fromBlocks A C Cᵀ B
  let M₀ : Matrix (m_idx ⊕ n_idx) (m_idx ⊕ n_idx) ℝ := Matrix.fromBlocks A C Cᵀ 0
  have hA_symm : A.IsSymm := Matrix.IsSymm.ext fun u v ↦ hH_symm.apply u.1 v.1
  have hM_eq : M = H.submatrix e e := by
    ext a b; dsimp only [M]; rw [Matrix.submatrix_apply]
    rcases a with u | u <;> rcases b with v | v
    · exact Matrix.fromBlocks_apply₁₁ A C Cᵀ B u v
    · exact Matrix.fromBlocks_apply₁₂ A C Cᵀ B u v
    · rw [Matrix.fromBlocks_apply₂₁]; exact (hH_symm.apply v.1 u.1).symm
    · exact Matrix.fromBlocks_apply₂₂ A C Cᵀ B u v
  have hQ_le : ∀ z : m_idx ⊕ n_idx → ℝ, M₀.toQuadraticForm' z ≤ M.toQuadraticForm' z := fun z ↦ by
    rw [← sub_nonneg, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
    have hdiff_eq : z ⬝ᵥ M *ᵥ z - z ⬝ᵥ M₀ *ᵥ z =
        ∑ u : n_idx, B u u * (z (Sum.inr u) * z (Sum.inr u)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, M, M₀, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      have hB : ∑ x : n_idx, z (Sum.inr x) * ∑ y : n_idx, B x y * z (Sum.inr y) =
          ∑ u : n_idx, B u u * (z (Sum.inr u) * z (Sum.inr u)) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
            rw [show B u v = H u.1 v.1 from rfl,
              hB_offdiag u.1 v.1 u.2 v.2 (fun h ↦ hvu (Subtype.ext h).symm), zero_mul])
            (fun hu ↦ absurd (Finset.mem_univ u) hu)]; ring
      simp_rw [mul_add, Finset.sum_add_distrib]; linarith [hB]
    rw [hdiff_eq]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hB_diag u.1 u.2) (mul_self_nonneg _)
  have hM_sig : M.HasLorentzianSignature := by
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker] at hH_sig ⊢
    obtain ⟨φ, hφ⟩ := hH_sig
    let L : (m_idx ⊕ n_idx → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun z s ↦ z (e.symm s), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨φ.comp L, fun z hz ↦ ?_⟩
    have hM_val : M.toQuadraticForm' z = H.toQuadraticForm' (L z) := by
      rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, hM_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, L, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Equiv.apply_symm_apply, ← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply]
    rw [hM_val]; exact hφ (L z) hz
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM_eq]
    ext a b; simp [Matrix.transpose_apply, Matrix.submatrix_apply, hH_symm.apply (e b) (e a)]
  have hM₀_eig : Fintype.card {s : m_idx ⊕ n_idx //
      0 < (fromBlocks_isHermitian_of_isSymm hA_symm C).eigenvalues s} ≤ 1 :=
    (Matrix.IsHermitian.card_pos_eigenvalues_le_of_quadraticForm_le
      (fromBlocks_isHermitian_of_isSymm hA_symm C) hM_herm hQ_le).trans
      (hM_herm.card_pos_eigenvalues_iff_hasLorentzianSignature.mpr hM_sig)
  exact two_by_two_cross_eq_of_rank_le_one C
    (rank_offDiag_le_one_of_card_pos_eigenvalues hA_symm C hM₀_eig)
    ⟨u₀, hu₀⟩ ⟨u₁, hu₁⟩ ⟨v₀, hv₀⟩ ⟨v₁, hv₁⟩

private lemma coord_sub_two_add_two {n : ℕ} {β x τ z : Fin n → ℕ} {a b c d : Fin n}
    (hβ : ∀ s, (β s : ℤ) = (x s : ℤ) + (τ s : ℤ) - (if s = a then 1 else 0) -
      (if s = b then 1 else 0))
    (hz : ∀ s, (z s : ℤ) = (x s : ℤ) + (τ s : ℤ) - (if s = a then 1 else 0) -
      (if s = b then 1 else 0) + (if s = c then 1 else 0) + (if s = d then 1 else 0)) :
    β + Pi.single c 1 + Pi.single d 1 = z := by
  ext s; refine Nat.cast_injective (R := ℤ) ?_
  have h1 := hβ s; have h2 := hz s; simp only [Pi.add_apply, Pi.single_apply, Nat.cast_add]
  by_cases hsc : s = c <;> by_cases hsd : s = d <;> simp [hsc, hsd] at h1 h2 ⊢ <;> omega

private lemma elemStep_ratio_of_adjacent_sections {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp)
    {k l : Fin n} (hkl : k ≠ l)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0))
    {x y : Fin n → ℕ} (hx : x ∈ retract κ f.supp) (hy : y ∈ retract κ f.supp)
    {i j : Fin n} (hij : i ≠ j) (hj : 1 ≤ x j) (hxy : y = elemExch x i j) :
    f.coeff (x + τ') * f.coeff (y + τ) = f.coeff (x + τ) * f.coeff (y + τ') := by
  have hτl_pos : 0 < τ l := by have := hdiff l; simp only [hkl.symm, ↓reduceIte] at this; omega
  have hτ'k_pos : 0 < τ' k := by
    have := hdiff k; simp only [hkl, ↓reduceIte, sub_zero] at this; omega
  have hτ_sec := mem_sectionVectors_iff.mp hτ; have hτ'_sec := mem_sectionVectors_iff.mp hτ'
  have hxl := sectionVectors_saturate_coordinates hf.isMConvexSet hτ_sec hτl_pos hx
  have hyl := sectionVectors_saturate_coordinates hf.isMConvexSet hτ_sec hτl_pos hy
  have hxk := sectionVectors_saturate_coordinates hf.isMConvexSet hτ'_sec hτ'k_pos hx
  have hyk := sectionVectors_saturate_coordinates hf.isMConvexSet hτ'_sec hτ'k_pos hy
  have hyi : y i = x i + 1 := by rw [hxy, elemExch_apply_left x hij]
  have hyj : y j = x j - 1 := by rw [hxy, elemExch_apply_right x hij]
  have hik : i ≠ k := fun h ↦ by subst h; omega
  have hil : i ≠ l := fun h ↦ by subst h; omega
  have hjk : j ≠ k := fun h ↦ by subst h; omega
  have hjl : j ≠ l := fun h ↦ by subst h; omega
  have hx_caged : x ≤ κ := (isCaged_def _ _).mp (isCaged_retract κ f.supp) x hx
  have hy_caged : y ≤ κ := (isCaged_def _ _).mp (isCaged_retract κ f.supp) y hy
  have hxi_lt : x i < κ i := by have h := hy_caged i; rw [hyi] at h; exact Nat.lt_of_succ_le h
  have hyj_lt : y j < κ j := hyj ▸ (Nat.sub_lt hj zero_lt_one).trans_le (hx_caged j)
  obtain ⟨hαmax, hαproj⟩ := mem_kmax_add_of_isSectionVector hf.isMConvexSet hτ_sec hx
  obtain ⟨_, hyτproj⟩ := mem_kmax_add_of_isSectionVector hf.isMConvexSet hτ_sec hy
  have hτi0 : τ i = 0 := by have := congrFun hαproj i; rw [kproj_apply, Pi.add_apply] at this; omega
  have hτj0 : τ j = 0 := by
    have := congrFun hyτproj j; rw [kproj_apply, Pi.add_apply] at this; omega
  let α : Fin n → ℕ := x + τ
  let β : Fin n → ℕ := fun s ↦ if s = l then α l - 1 else if s = j then α j - 1 else α s
  have hβs : ∀ s, (β s : ℤ) =
      (x s : ℤ) + (τ s : ℤ) - (if s = l then 1 else 0) - (if s = j then 1 else 0) := fun s ↦ by
    dsimp [β, α]; by_cases hsl : s = l
    · subst hsl; simp only [hjl.symm, ↓reduceIte]; omega
    · by_cases hsj : s = j
      · subst hsj; simp [hsl]; omega
      · simp [hsl, hsj]
  have hys : ∀ s, (y s : ℤ) = (x s : ℤ) + (if s = i then 1 else 0) - (if s = j then 1 else 0) :=
    fun s ↦ by
      have h := congrFun hxy s; rw [elemExch_apply] at h; by_cases hsi : s = i
      · subst hsi; simp only [hij, ↓reduceIte, tsub_zero] at h ⊢; omega
      · by_cases hsj : s = j
        · subst hsj; simp only [hsi, ↓reduceIte, add_zero] at h ⊢; omega
        · simp only [hsi, hsj, ↓reduceIte, add_zero, tsub_zero] at h ⊢; omega
  have hxτ_eq : β + Pi.single l 1 + Pi.single j 1 = x + τ :=
    coord_sub_two_add_two hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add]; ring
  have hxτ'_eq : β + Pi.single k 1 + Pi.single j 1 = x + τ' :=
    coord_sub_two_add_two hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add, hdiff s]; ring
  have hyτ_eq : β + Pi.single l 1 + Pi.single i 1 = y + τ :=
    coord_sub_two_add_two hβs fun s ↦ by simp only [Pi.add_apply, Nat.cast_add, hys s]; ring
  have hyτ'_eq : β + Pi.single k 1 + Pi.single i 1 = y + τ' :=
    coord_sub_two_add_two hβs fun s ↦ by
      simp only [Pi.add_apply, Nat.cast_add, hys s, hdiff s]; ring
  have hβ_size : vecSize β + 2 = r := by
    have hsz : vecSize (β + Pi.single l 1 + Pi.single j 1) = vecSize α := by rw [hxτ_eq]
    rw [vecSize_add, vecSize_add,
      hf.isMConvexSet.vecSize_eq_mConvexRank (kmax_subset κ f.supp hαmax),
      hf.mConvexRank_eq] at hsz
    have h1 : vecSize (Pi.single l (1 : ℕ)) = 1 := by simp [vecSize_def]
    have h2 : vecSize (Pi.single j (1 : ℕ)) = 1 := by simp [vecSize_def]
    omega
  have hk_m : κ k ≤ β k := by
    dsimp [β]; simp only [hkl, hjk.symm, ↓reduceIte]; change κ k ≤ x k + τ k; rw [hxk]; omega
  have hl_m : κ l ≤ β l := by
    dsimp [β]; simp only [↓reduceIte]; change κ l ≤ x l + τ l - 1; rw [hxl]; omega
  have hi_n : ¬ κ i ≤ β i := not_le.mpr <| by
    dsimp [β]; simp only [hil, hij, ↓reduceIte]
    change x i + τ i < κ i; rw [hτi0, add_zero]; exact hxi_lt
  have hj_n : ¬ κ j ≤ β j := not_le.mpr <| by
    rw [show β j = x j - 1 by simp [β, α, hjl, hτj0]]
    exact (Nat.sub_lt hj zero_lt_one).trans_le (hx_caged j)
  let H := MvPolynomial.scalarHessian
    (MvPolynomial.iterPDeriv (finsuppEquivFin.symm β) (toMvPolynomial f))
  have hH_sig : H.HasLorentzianSignature := by
    refine hf.isLorentzian.hasLorentzianQuadDerivs.2.2 (finsuppEquivFin.symm β) ?_
    have hd := finsuppEquivFin_degree (finsuppEquivFin.symm β)
    rw [Finsupp.degree_apply, finsuppEquivFin.apply_symm_apply] at hd
    change ((finsuppEquivFin.symm β).sum fun _ k ↦ k) + 2 = r; rw [Finsupp.sum, hd]; exact hβ_size
  have hB_off : ∀ u v : Fin n, ¬ κ u ≤ β u → ¬ κ v ≤ β v → u ≠ v → H u v = 0 := fun u v hu hv h ↦ by
    dsimp only [H]; rw [scalarHessian_iterPDeriv_toMvPolynomial]
    exact hessian_block_B_offdiag hf.isMConvexSet l j hjl hαproj hαmax rfl hxl hτl_pos
      (hx_caged j) hj hτj0 rfl (not_le.mp hu) (not_le.mp hv) h
  have hB_diag : ∀ u : Fin n, ¬ κ u ≤ β u → 0 ≤ H u u := fun u _ ↦ by
    dsimp only [H]; rw [scalarHessian_iterPDeriv_toMvPolynomial]; exact hf.coeff_nonneg _
  have hcross := matrix_fromBlocks_lorentzian_cross_eq H (MvPolynomial.scalarHessian_isSymm _)
    hH_sig (fun s ↦ κ s ≤ β s) hB_off hB_diag l k j i hl_m hk_m hj_n hi_n
  dsimp only [H] at hcross
  simp only [scalarHessian_iterPDeriv_toMvPolynomial, hxτ_eq, hxτ'_eq, hyτ_eq, hyτ'_eq] at hcross
  rw [mul_comm (f.coeff (x + τ')), hcross, mul_comm]

private lemma elemStep_image_spec {n : ℕ} {S : Set (Fin n → ℕ)} {u w : Fin n →₀ ℕ}
    (hstep : IsMConvex.ElemStep (finsuppEquivFin.symm '' S) u w) :
    ∃ i j, i ≠ j ∧ 1 ≤ finsuppEquivFin u j ∧ finsuppEquivFin u ∈ S ∧ finsuppEquivFin w ∈ S ∧
      finsuppEquivFin w = elemExch (finsuppEquivFin u) i j ∧
      ∀ m, (finsuppEquivFin w m : ℤ) =
        (finsuppEquivFin u m : ℤ) + (if m = i then 1 else 0) - (if m = j then 1 else 0) := by
  rcases IsMConvex.elemStep_iff.mp hstep with
    ⟨⟨x₁, hx₁, hux₁⟩, ⟨x₂, hx₂, hwx₂⟩, i, j, hij, hj, hstep_eq⟩
  have hxu : finsuppEquivFin u = x₁ := by rw [← hux₁]; simp
  have hxw : finsuppEquivFin w = x₂ := by rw [← hwx₂]; simp
  have hj' : 1 ≤ finsuppEquivFin u j := by simpa only [finsuppEquivFin_apply] using hj
  have hweq : finsuppEquivFin w = elemExch (finsuppEquivFin u) i j := by
    ext m; have hm := Finsupp.ext_iff.mp hstep_eq m
    simp only [finsuppEquivFin_apply, elemExch_apply, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply] at hm ⊢
    by_cases hmi : i = m
    · subst hmi; simp only [hij, hij.symm, ↓reduceIte, tsub_zero] at hm ⊢; omega
    · by_cases hmj : j = m
      · subst hmj; simp only [hij, hij.symm, ↓reduceIte, add_zero] at hm ⊢; omega
      · simp only [hmi, hmj, Ne.symm hmi, Ne.symm hmj, ↓reduceIte, add_zero, tsub_zero] at hm ⊢
        omega
  refine ⟨i, j, hij, hj', hxu ▸ hx₁, hxw ▸ hx₂, hweq, fun m ↦ ?_⟩
  have hm := congrFun hweq m; rw [elemExch_apply] at hm
  by_cases hmi : m = i
  · subst hmi; simp only [hij, ↓reduceIte, tsub_zero] at hm ⊢; omega
  · by_cases hmj : m = j
    · subst hmj; simp only [hmi, ↓reduceIte, add_zero] at hm ⊢; omega
    · simp only [hmi, hmj, ↓reduceIte, add_zero, tsub_zero] at hm ⊢; omega

/-- **Theorem 6.7**: if $f \in L_n^r$ and $\tau, \tau'$ are section-defining vectors for
$\mathrm{proj}_\kappa \colon \mathrm{supp}(f)^{\max_\kappa} \to
\mathrm{Ret}_\kappa(\mathrm{supp}(f))$ differing by an elementary exchange
$\tau' = \tau + e_k - e_l$, then there exists $\lambda > 0$ such that
$\mathrm{Ret}_\kappa^\tau(f) = \lambda \, \mathrm{Ret}_\kappa^{\tau'}(f)$. -/
theorem projective_eq_of_lorentzian_sections {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0)) :
    ∃ lam : ℝ, 0 < lam ∧ gfRetract κ τ f = lam • gfRetract κ τ' f := by
  by_cases hkl : k = l
  · subst hkl; exact ⟨1, zero_lt_one, by rw [show τ' = τ from funext fun m ↦ by
      have := hdiff m; omega, one_smul]⟩
  · obtain ⟨x₀, hx₀⟩ := retract_nonempty hf.isMConvexSet κ
    have hpos : ∀ z ∈ retract κ f.supp, 0 < f.coeff (z + τ) ∧ 0 < f.coeff (z + τ') := fun z hz ↦ by
      have hz1 := kmax_subset κ f.supp
        (mem_kmax_add_of_isSectionVector hf.isMConvexSet (mem_sectionVectors_iff.mp hτ) hz).1
      have hz2 := kmax_subset κ f.supp
        (mem_kmax_add_of_isSectionVector hf.isMConvexSet (mem_sectionVectors_iff.mp hτ') hz).1
      exact ⟨lt_of_le_of_ne (hf.coeff_nonneg _) (ExpGenFun.coeff_ne_zero_of_mem_supp hz1).symm,
        lt_of_le_of_ne (hf.coeff_nonneg _) (ExpGenFun.coeff_ne_zero_of_mem_supp hz2).symm⟩
    refine ⟨f.coeff (x₀ + τ) / f.coeff (x₀ + τ'), div_pos (hpos x₀ hx₀).1 (hpos x₀ hx₀).2, ?_⟩
    have hRetM : IsMConvex (finsuppEquivFin.symm '' retract κ f.supp) := by
      have h := (isMConvexSet_iff_isMConvex.mp (isMConvexSet_retract hf.isMConvexSet κ)).2
      rwa [finsuppEquivFin_def]
    have hratio : ∀ y ∈ retract κ f.supp,
        f.coeff (y + τ) * f.coeff (x₀ + τ') = f.coeff (x₀ + τ) * f.coeff (y + τ') := by
      intro y hy
      have hchain := hRetM.reflTransGen_elemStep (Set.mem_image_of_mem _ hx₀)
        (Set.mem_image_of_mem _ hy)
      suffices hgen : ∀ b : Fin n →₀ ℕ,
          Relation.ReflTransGen (IsMConvex.ElemStep (finsuppEquivFin.symm '' retract κ f.supp))
            (finsuppEquivFin.symm x₀) b →
          f.coeff (finsuppEquivFin b + τ) * f.coeff (x₀ + τ') =
            f.coeff (x₀ + τ) * f.coeff (finsuppEquivFin b + τ') from
        by simpa using hgen (finsuppEquivFin.symm y) hchain
      intro b hab; induction hab with
      | refl => simp
      | @tail u w _ hstep ih =>
        obtain ⟨i, j, hij, hj', hux, hwx, hweq, _⟩ := elemStep_image_spec hstep
        have hr := elemStep_ratio_of_adjacent_sections hf hτ hτ' hkl hdiff hux hwx hij hj' hweq
        apply mul_right_cancel₀ (hpos (finsuppEquivFin u) hux).2.ne'
        rw [mul_right_comm, mul_comm (f.coeff (finsuppEquivFin w + τ)), hr, mul_right_comm, ih,
          mul_right_comm]
    ext y; rw [ExpGenFun.coeff_smul]
    by_cases hy : y ∈ retract κ f.supp
    · rw [coeff_gfRetract_of_mem κ τ hy, coeff_gfRetract_of_mem κ τ' hy,
        div_mul_eq_mul_div, eq_div_iff (hpos x₀ hx₀).2.ne']
      exact hratio y hy
    · rw [coeff_gfRetract_of_notMem κ τ hy, coeff_gfRetract_of_notMem κ τ' hy, mul_zero]

/-- `ProjEquiv` formulation of Theorem 6.7. -/
theorem projEquiv_of_lorentzian_sections {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) (k l : Fin n)
    (hdiff : ∀ m, (τ' m : ℤ) = (τ m : ℤ) + (if m = k then 1 else 0) - (if m = l then 1 else 0)) :
    ProjEquiv (gfRetract κ τ f) (gfRetract κ τ' f) := by
  obtain ⟨lam, hlam, heq⟩ := projective_eq_of_lorentzian_sections hf hτ hτ' k l hdiff
  exact projEquiv_iff_exists_ne_zero.mpr ⟨lam, hlam.ne', fun α ↦ by rw [heq, ExpGenFun.coeff_smul]⟩

/-- **Corollary 6.8**: if $f \in L_n^r$ and $\tau, \tau'$ are any two section-defining vectors for
$\mathrm{proj}_\kappa \colon \mathrm{supp}(f)^{\max_\kappa} \to
\mathrm{Ret}_\kappa(\mathrm{supp}(f))$, then there exists $\lambda > 0$ such that
$\mathrm{Ret}_\kappa^\tau(f) = \lambda \, \mathrm{Ret}_\kappa^{\tau'}(f)$. -/
theorem all_lorentzian_sections_projectively_equiv {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) :
    ∃ lam : ℝ, 0 < lam ∧ gfRetract κ τ f = lam • gfRetract κ τ' f := by
  have hSecM : IsMConvex (finsuppEquivFin.symm '' sectionVectors κ f.supp) := by
    have h := (isMConvexSet_iff_isMConvex.mp (isMConvexSet_sectionVectors hf.isMConvexSet κ)).2
    rwa [finsuppEquivFin_def]
  have hchain := hSecM.reflTransGen_elemStep (Set.mem_image_of_mem _ hτ)
    (Set.mem_image_of_mem _ hτ')
  suffices hgen : ∀ b : Fin n →₀ ℕ,
      Relation.ReflTransGen (IsMConvex.ElemStep (finsuppEquivFin.symm '' sectionVectors κ f.supp))
        (finsuppEquivFin.symm τ) b →
      ∃ lam : ℝ, 0 < lam ∧ gfRetract κ τ f = lam • gfRetract κ (finsuppEquivFin b) f from
    by simpa using hgen (finsuppEquivFin.symm τ') hchain
  intro b hab; induction hab with
  | refl => exact ⟨1, zero_lt_one, by simp⟩
  | @tail u w _ hstep ih =>
    obtain ⟨lam₁, hlam₁, heq₁⟩ := ih
    obtain ⟨k, l, _, _, hu_sec, hw_sec, _, hdiff⟩ := elemStep_image_spec hstep
    obtain ⟨lam₂, hlam₂, heq₂⟩ :=
      projective_eq_of_lorentzian_sections hf hu_sec hw_sec k l hdiff
    exact ⟨lam₁ * lam₂, mul_pos hlam₁ hlam₂, by rw [heq₁, heq₂, smul_smul]⟩

/-- `ProjEquiv` formulation of Corollary 6.8. -/
theorem projEquiv_all_lorentzian_sections {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {κ τ τ' : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ f.supp) (hτ' : τ' ∈ sectionVectors κ f.supp) :
    ProjEquiv (gfRetract κ τ f) (gfRetract κ τ' f) := by
  obtain ⟨lam, hlam, heq⟩ := all_lorentzian_sections_projectively_equiv hf hτ hτ'
  exact projEquiv_iff_exists_ne_zero.mpr ⟨lam, hlam.ne', fun α ↦ by rw [heq, ExpGenFun.coeff_smul]⟩

/-! ### 2. Canonical Sum Retraction (Definition 6.9 & Corollary 6.10) -/

lemma sectionVectors_finite_of_finite {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : J.Finite)
    (κ : Fin n → ℕ) : (sectionVectors κ J).Finite :=
  (hJ.image (fun α ↦ α - kproj κ α)).subset fun _ hτ ↦ by
    obtain ⟨α, hα, rfl⟩ := (isSectionVector_def κ J _).mp (mem_sectionVectors_iff.mp hτ)
    exact ⟨α, kmax_subset κ J hα, rfl⟩

theorem sectionVectors_finite {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) : (sectionVectors κ J).Finite := (isMConvexSet_sectionVectors hJ κ).finite

theorem sectionVectors_nonempty {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) : (sectionVectors κ J).Nonempty := (isMConvexSet_sectionVectors hJ κ).nonempty

theorem kmax_finite {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (κ : Fin n → ℕ) :
    (kmax κ J).Finite := hJ.finite.subset (kmax_subset κ J)

/-- **Definition 6.9**: canonical sum retraction
$\mathrm{Ret}_\kappa(f) = \sum_\tau \mathrm{Ret}_\kappa^\tau(f)$ over all section vectors. -/
noncomputable def gfRetractSum {n : ℕ} {F : Type*} [AddCommMonoid F] (κ : Fin n → ℕ)
    (f : ExpGenFun n F) : ExpGenFun n F :=
  ∑ τ ∈ (sectionVectors_finite_of_finite f.supp_finite κ).toFinset, gfRetract κ τ f

lemma gfRetractSum_def {n : ℕ} {F : Type*} [AddCommMonoid F] (κ : Fin n → ℕ)
    (f : ExpGenFun n F) : gfRetractSum κ f =
    ∑ τ ∈ (sectionVectors_finite_of_finite f.supp_finite κ).toFinset,
      gfRetract κ τ f := by rfl

theorem gfRetractSum_eq_sum_sectionVectors {n : ℕ} {F : Type*} [AddCommMonoid F]
    (κ : Fin n → ℕ) (f : ExpGenFun n F) (hfin : (sectionVectors κ f.supp).Finite) :
    gfRetractSum κ f = ∑ τ ∈ hfin.toFinset, gfRetract κ τ f := by rw [gfRetractSum_def]

/-- Explicit bijection `↥(retract κ J) × ↥(sectionVectors κ J) ≃ ↥(kmax κ J)`. -/
noncomputable def retractProdSectionVectorsEquivKmax {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (κ : Fin n → ℕ) :
    ↥(retract κ J) × ↥(sectionVectors κ J) ≃ ↥(kmax κ J) where
  toFun p := ⟨p.1.1 + p.2.1,
    (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp p.2.2) p.1.2).1⟩
  invFun α := ⟨⟨kproj κ α.1, mem_retract_iff.mpr (mem_kmax_iff.mp α.2).2⟩,
    ⟨α.1 - kproj κ α.1,
      mem_sectionVectors_iff.mpr ((isSectionVector_def _ _ _).mpr ⟨α.1, α.2, rfl⟩)⟩⟩
  left_inv p := by
    have hp := (mem_kmax_add_of_isSectionVector hJ (mem_sectionVectors_iff.mp p.2.2) p.1.2).2
    refine Prod.ext (Subtype.ext hp) (Subtype.ext <| funext fun i ↦ ?_)
    have := congrFun hp i; simp only [Pi.sub_apply, Pi.add_apply] at *; omega
  right_inv α := Subtype.ext <| funext fun i ↦ Nat.add_sub_of_le (kproj_le_left κ α.1 i)

@[simp] theorem retractProdSectionVectorsEquivKmax_apply {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (κ : Fin n → ℕ) (p : ↥(retract κ J) × ↥(sectionVectors κ J)) :
    (retractProdSectionVectorsEquivKmax hJ κ p).1 = p.1.1 + p.2.1 := by rfl

@[simp] theorem retractProdSectionVectorsEquivKmax_symm_apply_fst {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (κ : Fin n → ℕ) (α : ↥(kmax κ J)) :
    ((retractProdSectionVectorsEquivKmax hJ κ).symm α).1.1 = kproj κ α.1 := by rfl

@[simp] theorem retractProdSectionVectorsEquivKmax_symm_apply_snd {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (κ : Fin n → ℕ) (α : ↥(kmax κ J)) :
    ((retractProdSectionVectorsEquivKmax hJ κ).symm α).2.1 = α.1 - kproj κ α.1 := by rfl

/-- Coefficient formula for `gfRetractSum`: sum of `f.coeff α` over the $\kappa$-maximal fiber
`{α ∈ kmax κ f.supp | kproj κ α = x}`. -/
theorem coeff_gfRetractSum_eq_sum_kmax {n : ℕ} {F : Type*} [AddCommMonoid F]
    (κ : Fin n → ℕ) {f : ExpGenFun n F} (hf : IsMConvexGenFun f) (x : Fin n → ℕ) :
    (gfRetractSum κ f).coeff x =
      ∑ α ∈ (kmax_finite hf.isMConvexSet κ).toFinset.filter (fun α ↦ kproj κ α = x),
        f.coeff α := by
  classical rw [gfRetractSum_def, ExpGenFun.coeff_sum]
  by_cases hx : x ∈ retract κ f.supp
  · rw [Finset.sum_congr rfl fun τ _ ↦ coeff_gfRetract_of_mem κ τ hx]
    refine Finset.sum_bij (fun τ _ ↦ x + τ) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_
      (fun _ _ ↦ rfl)
    · intro τ hτ
      have hadd := mem_kmax_add_of_isSectionVector hf.isMConvexSet
        (mem_sectionVectors_iff.mp ((Set.Finite.mem_toFinset _).mp hτ)) hx
      exact Finset.mem_filter.mpr ⟨(kmax_finite hf.isMConvexSet κ).mem_toFinset.mpr hadd.1, hadd.2⟩
    · intro α hα; obtain ⟨hαK, hαx⟩ := Finset.mem_filter.mp hα
      refine ⟨α - kproj κ α, (Set.Finite.mem_toFinset _).mpr (mem_sectionVectors_iff.mpr
        ((isSectionVector_def _ _ _).mpr ⟨α, (kmax_finite hf.isMConvexSet κ).mem_toFinset.mp hαK,
          rfl⟩)), funext fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.sub_apply, ← congrFun hαx i]
      exact Nat.add_sub_of_le (kproj_le_left κ α i)
  · rw [Finset.sum_eq_zero fun τ _ ↦ coeff_gfRetract_of_notMem κ τ hx,
      Finset.filter_eq_empty_iff.mpr fun α hα hαx ↦ hx (retract_def κ f.supp ▸
        mem_kprojSet_iff.mpr ⟨α, (kmax_finite hf.isMConvexSet κ).mem_toFinset.mp hα, hαx⟩),
      Finset.sum_empty]

/-- Alternate polynomial formula for the canonical sum retraction:
$\mathrm{Ret}_\kappa(f) = \sum_{\alpha \in J^{\max_\kappa}}
c_\alpha \frac{w^{\mathrm{proj}_\kappa(\alpha)}}{\mathrm{proj}_\kappa(\alpha)!}$. -/
theorem toMvPolynomial_gfRetractSum_eq_sum_kmax {n : ℕ} {K : Type*} [Semifield K]
    (κ : Fin n → ℕ) {f : ExpGenFun n K} (hf : IsMConvexGenFun f) :
    toMvPolynomial (gfRetractSum κ f) =
      ∑ α ∈ (kmax_finite hf.isMConvexSet κ).toFinset,
        MvPolynomial.monomial (finsuppEquivFin.symm (kproj κ α))
          (f.coeff α / (∏ i : Fin n, (((kproj κ α) i).factorial : K))) := by
  classical ext m
  rw [coeff_toMvPolynomial, coeff_gfRetractSum_eq_sum_kmax κ hf, Finset.sum_div,
    MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]; rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun α hα ↦ ?_
  · ext α; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h, finsuppEquivFin.symm_apply_apply],
      fun h ↦ by rw [← h, finsuppEquivFin.apply_symm_apply]⟩
  · have hαeq : kproj κ α = finsuppEquivFin m := by
      rw [← (Finset.mem_filter.mp hα).2, finsuppEquivFin.apply_symm_apply]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hαeq, finsuppEquivFin_apply]

/-- For $f \in L_n^r$, `gfRetractSum κ f` is a positive scalar multiple of any single section
retraction `gfRetract κ τ₀ f`. -/
theorem exists_pos_smul_gfRetract_eq_gfRetractSum {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) (κ : Fin n → ℕ) {τ₀ : Fin n → ℕ}
    (hτ₀ : τ₀ ∈ sectionVectors κ f.supp) :
    ∃ c : ℝ, 0 < c ∧ gfRetractSum κ f = c • gfRetract κ τ₀ f := by
  classical
  let S := (sectionVectors_finite_of_finite f.supp_finite κ).toFinset
  let lam : (Fin n → ℕ) → ℝ := fun τ ↦
    if h : τ ∈ sectionVectors κ f.supp then
      (all_lorentzian_sections_projectively_equiv hf h hτ₀).choose
    else 0
  have hspec : ∀ τ ∈ S, 0 < lam τ ∧ gfRetract κ τ f = lam τ • gfRetract κ τ₀ f := fun τ hτ ↦ by
    have hmem : τ ∈ sectionVectors κ f.supp := by simpa [S] using hτ
    dsimp only [lam]; rw [dite_eq_left hmem]
    exact (all_lorentzian_sections_projectively_equiv hf hmem hτ₀).choose_spec
  refine ⟨∑ τ ∈ S, lam τ, Finset.sum_pos (fun τ hτ ↦ (hspec τ hτ).1)
    ⟨τ₀, by simpa [S] using hτ₀⟩, ?_⟩
  rw [gfRetractSum_def, ExpGenFun.sum_smul]
  exact Finset.sum_congr rfl fun τ hτ ↦ (hspec τ hτ).2

/-- **Corollary 6.10**: if $f \in L_n^r$, then $\mathrm{Ret}_\kappa(f)$ is Lorentzian of rank
`mConvexRank (retract κ f.supp)`. -/
theorem isLorentzianGenFun_gfRetractSum {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) (κ : Fin n → ℕ) :
    IsLorentzianGenFun (mConvexRank (retract κ f.supp)) (gfRetractSum κ f) := by
  obtain ⟨τ₀, hτ₀⟩ := sectionVectors_nonempty hf.isMConvexSet κ
  obtain ⟨c, hc, heq⟩ := exists_pos_smul_gfRetract_eq_gfRetractSum hf κ hτ₀
  exact heq ▸ (isLorentzianGenFun_gfRetract hf (mem_sectionVectors_iff.mp hτ₀)).smul_of_pos hc

theorem supp_gfRetractSum {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) (κ : Fin n → ℕ) :
    (gfRetractSum κ f).supp = retract κ f.supp := by
  obtain ⟨τ₀, hτ₀⟩ := sectionVectors_nonempty hf.isMConvexSet κ
  obtain ⟨c, hc, heq⟩ := exists_pos_smul_gfRetract_eq_gfRetractSum hf κ hτ₀
  rw [heq, ExpGenFun.supp_smul_of_ne_zero hc.ne']
  exact supp_gfRetract fun _ hx ↦ kmax_subset κ f.supp
    (mem_kmax_add_of_isSectionVector hf.isMConvexSet (mem_sectionVectors_iff.mp hτ₀) hx).1

/-! ### 3. Multi-Affine Part (Remark 6.11) -/

/-- Multi-affine part of a generating function $f$, retaining terms with $\alpha \le \mathbf{1}$. -/
noncomputable def multiAffinePart {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    ExpGenFun n F :=
  ExpGenFun.ofSupportMap (f.supp ∩ {α | α ≤ 1}) (f.supp_finite.inter_of_left _) f.coeff

lemma multiAffinePart_def {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    multiAffinePart f = ExpGenFun.ofSupportMap (f.supp ∩ {α | α ≤ 1})
      (f.supp_finite.inter_of_left _) f.coeff := by rfl

@[simp] theorem coeff_multiAffinePart {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (α : Fin n → ℕ) [Decidable (α ≤ 1)] :
    (multiAffinePart f).coeff α = if α ≤ 1 then f.coeff α else 0 := by
  classical rw [multiAffinePart_def, ExpGenFun.coeff_ofSupportMap]
  by_cases hle : α ≤ 1
  · by_cases hsupp : α ∈ f.supp <;> simp [hle, hsupp, ExpGenFun.coeff_eq_zero_of_notMem_supp]
  · simp [hle]

theorem supp_multiAffinePart {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    (multiAffinePart f).supp = f.supp ∩ {α | α ≤ 1} := by
  rw [multiAffinePart_def]
  exact ExpGenFun.supp_ofSupportMap_eq _ _ fun _ hα ↦ ExpGenFun.coeff_ne_zero_of_mem_supp hα.1

theorem kmax_one_eq_inter_le_one {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (hne : (J ∩ {α | α ≤ 1}).Nonempty) : kmax (1 : Fin n → ℕ) J = J ∩ {α | α ≤ 1} := by
  obtain ⟨α₀, hα₀J, hα₀le⟩ := hne
  have hα₀_kproj := kproj_eq_self_of_le hα₀le
  ext α; rw [Jmax_size_description hJ 1 α]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hαJ, hmax⟩
    refine ⟨hαJ, fun i ↦ by_contra fun hnot ↦ ?_⟩
    have hlt : kproj (1 : Fin n → ℕ) α < α := lt_of_le_of_ne (kproj_le_left 1 α) fun heq ↦ by
      have hi := congrFun heq i; rw [kproj_apply] at hi; exact hnot (hi ▸ min_le_right _ _)
    have h1 := vecSize_lt_of_lt hlt; have h2 := hJ.vecSize_eq hαJ hα₀J
    have h3 := hmax α₀ hα₀J; rw [hα₀_kproj] at h3; omega
  · rintro ⟨hαJ, hαle⟩; refine ⟨hαJ, fun β hβJ ↦ ?_⟩
    calc vecSize (kproj 1 β) ≤ vecSize β := vecSize_mono (kproj_le_left 1 β)
      _ = vecSize α := hJ.vecSize_eq hβJ hαJ
      _ = vecSize (kproj 1 α) := by rw [kproj_eq_self_of_le hαle]

/-- **Remark 6.11 (1)**: when $\mathbf{1}$-retracting an M-convex set $J$ with nonempty
multi-affine part, $\mathrm{Ret}_{\mathbf{1}}(J) = J \cap \{\alpha \mid \alpha \le \mathbf{1}\}$.
-/
theorem retract_one_eq_multiAffineSupp {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (hne : (J ∩ {α | α ≤ 1}).Nonempty) : retract (1 : Fin n → ℕ) J = J ∩ {α | α ≤ 1} := by
  rw [retract_def, kmax_one_eq_inter_le_one hJ hne]
  ext x; simp only [mem_kprojSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, ⟨hαJ, hαle⟩, hEq⟩ ↦ ?_,
    fun ⟨hxJ, hxle⟩ ↦ ⟨x, ⟨hxJ, hxle⟩, kproj_eq_self_of_le hxle⟩⟩
  rw [kproj_eq_self_of_le hαle] at hEq; exact hEq ▸ ⟨hαJ, hαle⟩

private lemma sectionVectors_one_eq_singleton_zero {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (hne : (J ∩ {α | α ≤ 1}).Nonempty) :
    sectionVectors (1 : Fin n → ℕ) J = {0} := by
  ext τ; simp only [mem_sectionVectors_iff, isSectionVector_def, kmax_one_eq_inter_le_one hJ hne,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, ⟨_, hαle⟩, rfl⟩; rw [kproj_eq_self_of_le hαle]; ext i; simp
  · rintro rfl; obtain ⟨α₀, hα₀J, hα₀le⟩ := hne
    exact ⟨α₀, ⟨hα₀J, hα₀le⟩, by rw [kproj_eq_self_of_le hα₀le]; ext i; simp⟩

/-- **Remark 6.11 (2)**: for `IsMConvexGenFun f` with nonempty multi-affine part,
`gfRetractSum 1 f = multiAffinePart f`. -/
theorem gfRetractSum_one_eq_multiAffinePart {n : ℕ} {F : Type*} [AddCommMonoid F]
    {f : ExpGenFun n F} (hf : IsMConvexGenFun f) (hne : (f.supp ∩ {α | α ≤ 1}).Nonempty) :
    gfRetractSum (1 : Fin n → ℕ) f = multiAffinePart f := by
  classical
  have hS : (sectionVectors_finite_of_finite f.supp_finite (1 : Fin n → ℕ)).toFinset = {0} := by
    ext τ; simp [sectionVectors_one_eq_singleton_zero hf.isMConvexSet hne]
  have hret := retract_one_eq_multiAffineSupp hf.isMConvexSet hne
  rw [gfRetractSum_def, hS, Finset.sum_singleton]; ext x
  by_cases hx : x ∈ f.supp ∩ {α | α ≤ 1}
  · rw [coeff_gfRetract_of_mem 1 0 (hret.symm ▸ hx), add_zero, coeff_multiAffinePart,
      ite_eq_left_iff.mpr fun (hnot : ¬ x ≤ 1) ↦ (hnot hx.2).elim]
  · rw [coeff_gfRetract_of_notMem 1 0 (hret.symm ▸ hx), coeff_multiAffinePart]
    by_cases hle : x ≤ 1
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim,
        ExpGenFun.coeff_eq_zero_of_notMem_supp fun hs ↦ hx ⟨hs, hle⟩]
    · rw [ite_eq_right_iff.mpr fun hpos ↦ (hle hpos).elim]

/-- **Remark 6.11 (3)**: if $f \in L_n^r$ has nonempty multi-affine part, then its multi-affine
part `multiAffinePart f` lies in $L_n^r$. -/
theorem isLorentzianGenFun_multiAffinePart {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) (hne : (f.supp ∩ {α | α ≤ 1}).Nonempty) :
    IsLorentzianGenFun r (multiAffinePart f) := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hrank : mConvexRank (retract (1 : Fin n → ℕ) f.supp) = r := by
    rw [← (isMConvexSet_retract hf.isMConvexSet 1).vecSize_eq_mConvexRank
        ((retract_one_eq_multiAffineSupp hf.isMConvexSet ⟨α₀, hα₀⟩).symm ▸ hα₀),
      hf.isMConvexSet.vecSize_eq_mConvexRank hα₀.1, hf.mConvexRank_eq]
  rw [← gfRetractSum_one_eq_multiAffinePart hf.isMConvexGenFun ⟨α₀, hα₀⟩, ← hrank]
  exact isLorentzianGenFun_gfRetractSum hf 1

/-! ### 4. Lorentzian Caged Union (Corollary 6.12) -/

/-- Product of finite exponential generating functions via `toMvPolynomial` multiplication. -/
noncomputable def gfMul {n : ℕ} {K : Type*} [Semifield K] (f g : ExpGenFun n K) :
    ExpGenFun n K :=
  ofMvPolynomial (toMvPolynomial f * toMvPolynomial g)

lemma gfMul_def {n : ℕ} {K : Type*} [Semifield K] (f g : ExpGenFun n K) :
    gfMul f g = ofMvPolynomial (toMvPolynomial f * toMvPolynomial g) := by rfl

@[simp] theorem coeff_gfMul {n : ℕ} {K : Type*} [Semifield K] (f g : ExpGenFun n K)
    (γ : Fin n → ℕ) : (gfMul f g).coeff γ =
    (toMvPolynomial f * toMvPolynomial g).coeff (finsuppEquivFin.symm γ) *
      (∏ i : Fin n, ((γ i).factorial : K)) := by rw [gfMul_def, coeff_ofMvPolynomial]

@[simp] theorem toMvPolynomial_gfMul {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f g : ExpGenFun n K) : toMvPolynomial (gfMul f g) = toMvPolynomial f * toMvPolynomial g := by
  rw [gfMul_def, toMvPolynomial_ofMvPolynomial]

theorem coeff_gfMul_nonneg {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f g : ExpGenFun n K} (hf : ∀ α, 0 ≤ f.coeff α) (hg : ∀ β, 0 ≤ g.coeff β)
    (γ : Fin n → ℕ) : 0 ≤ (gfMul f g).coeff γ := by
  rw [coeff_gfMul, MvPolynomial.coeff_mul]
  refine mul_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ ?_)
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) <;>
  · rw [coeff_toMvPolynomial]
    exact div_nonneg (by first | exact hf _ | exact hg _)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Support of `gfMul f g` for nonnegative generating functions is `minkowskiSum f.supp g.supp`. -/
theorem supp_gfMul_of_nonneg {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f g : ExpGenFun n K} (hf : ∀ α, 0 ≤ f.coeff α) (hg : ∀ β, 0 ≤ g.coeff β) :
    (gfMul f g).supp = minkowskiSum f.supp g.supp := by
  have hprod_ne : ∀ α : Fin n → ℕ, (∏ i : Fin n, ((α i).factorial : K)) ≠ 0 := fun α ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))
  have hmv_nn : ∀ p : ExpGenFun n K, (∀ α, 0 ≤ p.coeff α) →
      ∀ m : Fin n →₀ ℕ, 0 ≤ (toMvPolynomial p).coeff m := fun p hp m ↦ by
    rw [coeff_toMvPolynomial]
    exact div_nonneg (hp _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  ext γ
  rw [ExpGenFun.mem_supp_iff, coeff_gfMul, mul_ne_zero_iff, and_iff_left (hprod_ne γ),
    MvPolynomial.coeff_mul, ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hmv_nn f hf x.1) (hmv_nn g hg x.2)]
  push Not
  simp only [mul_ne_zero_iff, coeff_toMvPolynomial, div_ne_zero_iff, ← ExpGenFun.mem_supp_iff,
    mem_minkowskiSum_iff, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨⟨m₁, m₂⟩, hm, ⟨h1, _⟩, ⟨h2, _⟩⟩
    exact ⟨finsuppEquivFin m₁, h1, finsuppEquivFin m₂, h2,
      by rw [← map_add, hm, finsuppEquivFin.apply_symm_apply]⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact ⟨(finsuppEquivFin.symm α, finsuppEquivFin.symm β), by rw [← map_add],
      ⟨by simpa using hα, hprod_ne _⟩, ⟨by simpa using hβ, hprod_ne _⟩⟩

/-- Product `gfMul f g` of $f \in L_n^{r_1}$ and $g \in L_n^{r_2}$ lies in $L_n^{r_1 + r_2}$. -/
theorem isLorentzianGenFun_gfMul {n r₁ r₂ : ℕ} {f g : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r₁ f) (hg : IsLorentzianGenFun r₂ g) :
    IsLorentzianGenFun (r₁ + r₂) (gfMul f g) := by
  have hsupp := supp_gfMul_of_nonneg hf.coeff_nonneg hg.coeff_nonneg
  have hMc : IsMConvexGenFun (gfMul f g) := by
    rw [isMConvexGenFun_iff, hsupp]; exact isMConvexSet_minkowskiSum hf.isMConvexSet hg.isMConvexSet
  have hrank : mConvexRank (gfMul f g).supp = r₁ + r₂ := by
    obtain ⟨α, hα⟩ := hf.isMConvexSet.nonempty; obtain ⟨β, hβ⟩ := hg.isMConvexSet.nonempty
    have hmem : α + β ∈ (gfMul f g).supp := hsupp ▸ mem_minkowskiSum_iff.mpr ⟨α, hα, β, hβ, rfl⟩
    rw [← hMc.isMConvexSet.vecSize_eq_mConvexRank hmem, vecSize_add,
      hf.isMConvexSet.vecSize_eq_mConvexRank hα, hg.isMConvexSet.vecSize_eq_mConvexRank hβ,
      hf.mConvexRank_eq, hg.mConvexRank_eq]
  exact isLorentzianGenFun_iff.mpr ⟨hMc, coeff_gfMul_nonneg hf.coeff_nonneg hg.coeff_nonneg,
    hrank, by rw [toMvPolynomial_gfMul]; exact hf.isLorentzian.mul hg.isLorentzian⟩

/-- **Corollary 6.12 (Lorentzian Caged Union)**: for $f \in L_n^{r_1}$ and $g \in L_n^{r_2}$,
every section retraction of `gfMul f g` is Lorentzian and supported on
$\mathrm{Ret}_\kappa(\mathrm{supp}(f) + \mathrm{supp}(g)) =
\mathrm{supp}(f) \vee_\kappa \mathrm{supp}(g)$. -/
theorem lorentzian_caged_union {n r₁ r₂ : ℕ} {f g : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r₁ f) (hg : IsLorentzianGenFun r₂ g) (κ : Fin n → ℕ)
    {τ : Fin n → ℕ} (hτ : IsSectionVector κ (gfMul f g).supp τ) :
    IsLorentzianGenFun (mConvexRank (retract κ (minkowskiSum f.supp g.supp)))
        (gfRetract κ τ (gfMul f g)) ∧
      (gfRetract κ τ (gfMul f g)).supp = retract κ (minkowskiSum f.supp g.supp) ∧
      (gfRetract κ τ (gfMul f g)).supp = polymatroidUnion κ f.supp g.supp := by
  have hsupp_mul := supp_gfMul_of_nonneg hf.coeff_nonneg hg.coeff_nonneg
  have hfg := isLorentzianGenFun_gfMul hf hg; have hlor := isLorentzianGenFun_gfRetract hfg hτ
  have hsupp_ret := supp_gfRetract fun _ hx ↦
    kmax_subset κ (gfMul f g).supp (mem_kmax_add_of_isSectionVector hfg.isMConvexSet hτ hx).1
  rw [hsupp_mul] at hlor hsupp_ret; exact ⟨hlor, hsupp_ret, by rw [hsupp_ret, polymatroidUnion_def]⟩

/-- Canonical sum retraction version of **Corollary 6.12**: `gfRetractSum κ (gfMul f g)` is
Lorentzian and supported on $\mathrm{Ret}_\kappa(\mathrm{supp}(f) + \mathrm{supp}(g)) =
\mathrm{supp}(f) \vee_\kappa \mathrm{supp}(g)$. -/
theorem lorentzian_caged_union_sum {n r₁ r₂ : ℕ} {f g : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r₁ f) (hg : IsLorentzianGenFun r₂ g) (κ : Fin n → ℕ) :
    IsLorentzianGenFun (mConvexRank (retract κ (minkowskiSum f.supp g.supp)))
        (gfRetractSum κ (gfMul f g)) ∧
      (gfRetractSum κ (gfMul f g)).supp = retract κ (minkowskiSum f.supp g.supp) ∧
      (gfRetractSum κ (gfMul f g)).supp = polymatroidUnion κ f.supp g.supp := by
  have hsupp_mul := supp_gfMul_of_nonneg hf.coeff_nonneg hg.coeff_nonneg
  have hfg := isLorentzianGenFun_gfMul hf hg
  have hlor := isLorentzianGenFun_gfRetractSum hfg κ
  have hsupp_ret := supp_gfRetractSum hfg κ
  rw [hsupp_mul] at hlor hsupp_ret; exact ⟨hlor, hsupp_ret, by rw [hsupp_ret, polymatroidUnion_def]⟩

end

end Papers.arxiv_2608_17130
