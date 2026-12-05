module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04768.CanonicalDecomposition

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Representation in Laplacian Coordinates and Variational Characterizations

Formalizes the representation of the resistance Laplacian `𝓡` on `1⊥` in an orthonormal
Laplacian eigenbasis `{u_2, …, u_n}`, the commutator obstruction `[D_L, M_L]` to Laplacian
eigenspace invariance, the Rayleigh–Ritz and decomposed variational characterizations of
`ρ = λ_max(𝓡)`, the coordinate optimization problem in `ℝ^{|V| - 1}`, and the intrinsic
vertex-energy quadratic form, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.lapEigenbasisVec`, `Papers.arxiv_2609_04768.lapEigenbasisMatrix`,
  `Papers.arxiv_2609_04768.lapInvEigenvalueDiag`,
  `Papers.arxiv_2609_04768.lapDeviationCoupling`:
  orthonormal Laplacian eigenbasis `u_2, …, u_n` of `1⊥`, semi-orthogonal matrix `U`, diagonal
  inverse-eigenvalue matrix `D_L`, and resistance-deviation coupling matrix `M_L = Uᵀ Δ U`.
- `Papers.arxiv_2609_04768.transpose_lapEigenbasis_mul_resistanceLaplacian_mul`:
  matrix representation `Uᵀ 𝓡 U = 2 n d̄ I_{n - 1} + 2 D_L + n M_L`.
- `Papers.arxiv_2609_04768.lapCommutator`, `Papers.arxiv_2609_04768.lapCommutator_apply`,
  `Papers.arxiv_2609_04768.commute_lapInvEigenvalueDiag_lapDeviationCoupling_iff`:
  commutator `C = [D_L, M_L]`, entry formula, and cross-eigenspace commutativity criterion.
- `Papers.arxiv_2609_04768.isGreatest_resistanceLaplacian_oneOrthogonal`,
  `Papers.arxiv_2609_04768.maxEigenvalue_resistanceLaplacian_eq_sSup_oneOrthogonal`,
  `Papers.arxiv_2609_04768.maximizer_resistanceLaplacian_oneOrthogonal_iff`,
  `Papers.arxiv_2609_04768.isGreatest_decomposed_resistanceLaplacian_oneOrthogonal`,
  `Papers.arxiv_2609_04768.maxEigenvalue_resistanceLaplacian_decomposed`:
  Rayleigh–Ritz and canonically decomposed variational formulas for `ρ = λ_max(𝓡)` on `1⊥`.
- `Papers.arxiv_2609_04768.lapCoordObjective`,
  `Papers.arxiv_2609_04768.unit_eigenvector_maxEigenvalue_iff_maximizer_lapCoordObjective`,
  `Papers.arxiv_2609_04768.maximizer_lapCoordObjective_iff_eigenvector`:
  Laplacian-coordinate optimization equivalence and `(2 D_L + n M_L) a = (ρ - 2 n d̄) a`.
- `Papers.arxiv_2609_04768.dotProduct_lapDeviationCoupling_mulVec`,
  `Papers.arxiv_2609_04768.isGreatest_vertexEnergy_oneOrthogonal`,
  `Papers.arxiv_2609_04768.sSup_lapCoordObjective_eq_sSup_vertexEnergy`:
  vertex-energy identity `aᵀ M_L a = ∑ v, δ(v) w(v)²` and vertex-space optimization problem.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2.2 (lines 1130–1598:
`thm:lapbasis`, `prop:commutator`, `thm:variational`, `thm:eigenbasisoptimization`, and
`thm:vertexenergy`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Orthonormal Laplacian Eigenbasis on `1⊥` and Matrices `U`, `D_L`, `M_L` -/

section EigenbasisAndMatrices

private abbrev euclideanOnes (V : Type*) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))

private noncomputable abbrev euclideanOneOrthogonal (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ euclideanOnes V)ᗮ

private lemma mem_euclideanOneOrthogonal_iff {V : Type*} [Fintype V] (v : EuclideanSpace ℝ V) :
    v ∈ euclideanOneOrthogonal V ↔ WithLp.ofLp v ∈ oneOrthogonal V := by
  rw [euclideanOneOrthogonal, Submodule.mem_orthogonal_singleton_iff_inner_left,
    PiLp.inner_apply, mem_oneOrthogonal_iff]
  simp

private lemma finrank_euclideanOneOrthogonal (V : Type*) [Fintype V] :
    Module.finrank ℝ (euclideanOneOrthogonal V) = Fintype.card V - 1 := by
  by_cases hne : Nonempty V
  · have hones_ne : euclideanOnes V ≠ 0 := fun h0 ↦ by
      obtain ⟨v₀⟩ := hne
      have hv₀ := congrFun (congrArg WithLp.ofLp h0) v₀; simp at hv₀
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ euclideanOnes V)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ (euclideanOneOrthogonal V) = Fintype.card V at hadd; omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hle := Submodule.finrank_le (euclideanOneOrthogonal V)
    rw [finrank_euclideanSpace] at hle; rw [Fintype.card_eq_zero] at hle ⊢; omega

private lemma lapEuclidean_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.toEuclideanLin (G.lapMatrix ℝ) (euclideanOnes V) = 0 :=
  PiLp.ext fun x ↦ by
    simpa [Matrix.toLpLin_apply, Pi.one_def] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) x

private lemma lapEuclidean_mapsTo_oneOrthogonal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ v ∈ euclideanOneOrthogonal V,
      Matrix.toEuclideanLin (G.lapMatrix ℝ) v ∈ euclideanOneOrthogonal V := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  intro v hv
  rw [euclideanOneOrthogonal, Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
  rw [hsymm v (euclideanOnes V), lapEuclidean_ones G, inner_zero_right]

private noncomputable def lapEuclideanRestrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℝ (euclideanOneOrthogonal V) :=
  (Matrix.toEuclideanLin (G.lapMatrix ℝ)).restrict (lapEuclidean_mapsTo_oneOrthogonal G)

private lemma isSymmetric_lapEuclideanRestrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (lapEuclideanRestrict G).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)).restrict_invariant
    (lapEuclidean_mapsTo_oneOrthogonal G)

private noncomputable def lapEuclideanBasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (euclideanOneOrthogonal V) :=
  (isSymmetric_lapEuclideanRestrict G).eigenvectorBasis (finrank_euclideanOneOrthogonal V)

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ WithLp.ofLp (B k) = lam k • WithLp.ofLp (B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congrFun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar :
      A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise; simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

variable {V : Type*} [Fintype V]

/-- On a connected graph, all ascending Laplacian eigenvalues `λ_2, …, λ_n` on `1⊥` are
strictly positive. -/
theorem ascLapEigenvalue_succ_pos {G : SimpleGraph V} (hG : G.Connected)
    (i : Fin (Fintype.card V - 1)) :
    0 < G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ := by
  have h2 : 1 < Fintype.card V := by have := i.isLt; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
  exact lt_of_lt_of_le hG.ascLapEigenvalue_one_pos
    (G.ascLapEigenvalue_mono (show (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤
      ⟨i.1 + 1, by omega⟩ from Nat.le_add_left 1 i.1))

/-- The diagonal matrix `D_L = diag(λ_2⁻¹, …, λ_n⁻¹)` of inverse nontrivial Laplacian
eigenvalues. -/
noncomputable def lapInvEigenvalueDiag (G : SimpleGraph V) :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  Matrix.diagonal fun i ↦ (G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹

theorem lapInvEigenvalueDiag_def (G : SimpleGraph V) :
    lapInvEigenvalueDiag G =
      Matrix.diagonal fun i ↦ (G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹ := by rfl

@[simp, grind =]
theorem lapInvEigenvalueDiag_apply_self (G : SimpleGraph V) (i : Fin (Fintype.card V - 1)) :
    lapInvEigenvalueDiag G i i = (G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹ := by
  simp [lapInvEigenvalueDiag]

@[simp, grind =]
theorem lapInvEigenvalueDiag_apply_of_ne (G : SimpleGraph V)
    {i j : Fin (Fintype.card V - 1)} (hij : i ≠ j) :
    lapInvEigenvalueDiag G i j = 0 := by
  simp [lapInvEigenvalueDiag, hij]

/-- `lapInvEigenvalueDiag G` is symmetric. -/
theorem isSymm_lapInvEigenvalueDiag (G : SimpleGraph V) :
    (lapInvEigenvalueDiag G).IsSymm :=
  Matrix.isSymm_diagonal _

variable [DecidableEq V]

/-- Orthonormal eigenbasis `u_2, …, u_n` of `G.lapMatrix ℝ` restricted to `oneOrthogonal V`,
ordered so that `lapEigenbasisVec G i` has eigenvalue
`G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩`. -/
noncomputable def lapEigenbasisVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V - 1)) : V → ℝ :=
  WithLp.ofLp ((lapEuclideanBasis G i.rev : euclideanOneOrthogonal V) : EuclideanSpace ℝ V)

/-- Every basis vector `lapEigenbasisVec G i` lies in `oneOrthogonal V`. -/
theorem lapEigenbasisVec_mem_oneOrthogonal (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V - 1)) :
    lapEigenbasisVec G i ∈ oneOrthogonal V :=
  (mem_euclideanOneOrthogonal_iff _).mp (lapEuclideanBasis G i.rev).2

/-- Orthonormality of `lapEigenbasisVec G`: `u_i ⬝ᵥ u_j = δ_{ij}`. -/
theorem dotProduct_lapEigenbasisVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (Fintype.card V - 1)) :
    lapEigenbasisVec G i ⬝ᵥ lapEigenbasisVec G j = if i = j then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (lapEuclideanBasis G).orthonormal i.rev j.rev
  simp only [Fin.rev_inj] at horth
  rw [← horth, Submodule.coe_inner, PiLp.inner_apply]
  simp only [lapEigenbasisVec, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Each `lapEigenbasisVec G i` is an eigenvector of `G.lapMatrix ℝ` with eigenvalue
`G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩`. -/
theorem lapMatrix_mulVec_lapEigenbasisVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V - 1)) :
    G.lapMatrix ℝ *ᵥ lapEigenbasisVec G i =
      G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ • lapEigenbasisVec G i := by
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let hm := finrank_euclideanOneOrthogonal V
  let bW := lapEuclideanBasis G
  let lamW : Fin (n - 1) → ℝ := (isSymmetric_lapEuclideanRestrict G).eigenvalues hm
  have heig_i : G.lapMatrix ℝ *ᵥ lapEigenbasisVec G i = lamW i.rev • lapEigenbasisVec G i :=
    congrArg WithLp.ofLp (congrArg Subtype.val
      ((isSymmetric_lapEuclideanRestrict G).apply_eigenvectorBasis hm i.rev))
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V)
    else c • euclideanOnes V
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪euclideanOnes V, euclideanOnes V⟫_ℝ = (n : ℝ) := by
    rw [PiLp.inner_apply]; simp [n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro a b
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp only [Bvec, ha, hb, ↓reduceDIte]
      have hab : (⟨a.val, ha⟩ : Fin (n - 1)) = ⟨b.val, hb⟩ ↔ a = b := by simp [Fin.ext_iff]
      simpa [hab] using orthonormal_iff_ite.mp bW.orthonormal ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp only [Bvec, ha, hb, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨a.val, ha⟩).2, mul_zero]
    · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      have horth : ⟪euclideanOnes V, (bW ⟨b.val, hb⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨b.val, hb⟩).2
      simp only [Bvec, ha, hb, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left,
        starRingEnd_apply, star_trivial, horth, mul_zero]
    · have heq : a = b := Fin.ext (by omega)
      simp only [Bvec, hb, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, G.lapMatrix ℝ *ᵥ WithLp.ofLp (B k) = lam k • WithLp.ofLp (B k) :=
    fun k ↦ by
      rw [hBk k]
      by_cases hk : k.val < n - 1
      · simp only [Bvec, lam, hk, ↓reduceDIte]
        exact congrArg WithLp.ofLp (congrArg Subtype.val
          ((isSymmetric_lapEuclideanRestrict G).apply_eigenvectorBasis hm ⟨k.val, hk⟩))
      · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
        exact congrArg WithLp.ofLp (show Matrix.toEuclideanLin (G.lapMatrix ℝ)
          (c • euclideanOnes V) = 0 by rw [map_smul, lapEuclidean_ones G, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := WithLp.ofLp ((bW j : euclideanOneOrthogonal V) : EuclideanSpace ℝ V)
    have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    have heig : G.lapMatrix ℝ *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val
        ((isSymmetric_lapEuclideanRestrict G).apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖((bW j : euclideanOneOrthogonal V) : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖bW j‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  have hlam_anti : Antitone lam := fun a b hab ↦ by
    by_cases hb : b.val < n - 1
    · have ha : a.val < n - 1 := lt_of_le_of_lt hab hb
      simp only [lam, ha, hb, ↓reduceDIte]
      exact (isSymmetric_lapEuclideanRestrict G).eigenvalues_antitone hm hab
    · by_cases ha : a.val < n - 1
      · simp only [lam, ha, hb, ↓reduceDIte]; exact hlamW_nn ⟨a.val, ha⟩
      · simp only [lam, ha, hb, ↓reduceDIte, le_rfl]
  have heig0 : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (G.isHermitian_lapMatrix ℝ) B lam hlam_anti hBeig
  have hlam_eq : G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ = lamW i.rev := by
    rw [G.ascLapEigenvalue_apply, heig0]
    have hlt : ((⟨i.1 + 1, by omega⟩ : Fin n).rev).val < n - 1 := by simp [Fin.val_rev]; omega
    simp only [lam, hlt, ↓reduceDIte]; congr 1; ext; simp only [Fin.val_rev]; omega
  rw [hlam_eq, heig_i]

/-- On a connected graph, each `lapEigenbasisVec G i` is an eigenvector of
`(G.lapMatrix ℝ).pinv` with eigenvalue `(G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹`. -/
theorem lapMatrix_pinv_mulVec_lapEigenbasisVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : Fin (Fintype.card V - 1)) :
    (G.lapMatrix ℝ).pinv *ᵥ lapEigenbasisVec G i =
      (G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹ • lapEigenbasisVec G i := by
  set lam := G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩
  have hlam : lam ≠ 0 := (ascLapEigenvalue_succ_pos hG i).ne'
  have h1 := congrArg ((G.lapMatrix ℝ).pinv *ᵥ ·) (lapMatrix_mulVec_lapEigenbasisVec G i)
  rw [Matrix.mulVec_mulVec, pinv_mul_lapMatrix_eq_centeringProj hG,
    (centeringProj_mulVec_eq_self_iff (V := V)).mpr (lapEigenbasisVec_mem_oneOrthogonal G i),
    Matrix.mulVec_smul] at h1
  calc (G.lapMatrix ℝ).pinv *ᵥ lapEigenbasisVec G i
      = (lam⁻¹ * lam) • ((G.lapMatrix ℝ).pinv *ᵥ lapEigenbasisVec G i) := by
          rw [inv_mul_cancel₀ hlam, one_smul]
    _ = lam⁻¹ • (lam • ((G.lapMatrix ℝ).pinv *ᵥ lapEigenbasisVec G i)) :=
          mul_smul lam⁻¹ lam _
    _ = lam⁻¹ • lapEigenbasisVec G i := by rw [← h1]

/-- The matrix `U = [u_2 ⋯ u_n]` whose columns form the orthonormal Laplacian eigenbasis on
`oneOrthogonal V`. -/
noncomputable def lapEigenbasisMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V (Fin (Fintype.card V - 1)) ℝ :=
  Matrix.of fun v i ↦ lapEigenbasisVec G i v

theorem lapEigenbasisMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenbasisMatrix G = Matrix.of fun v i ↦ lapEigenbasisVec G i v := by rfl

@[simp, grind =]
theorem lapEigenbasisMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (i : Fin (Fintype.card V - 1)) :
    lapEigenbasisMatrix G v i = lapEigenbasisVec G i v := by rfl

/-- Column expansion `U *ᵥ a = ∑ i, a_i • u_i`. -/
theorem lapEigenbasisMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Fin (Fintype.card V - 1) → ℝ) :
    lapEigenbasisMatrix G *ᵥ a = ∑ i, a i • lapEigenbasisVec G i := by
  ext v
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Every vector in the column space of `lapEigenbasisMatrix G` lies in `oneOrthogonal V`. -/
theorem lapEigenbasisMatrix_mulVec_mem_oneOrthogonal (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Fin (Fintype.card V - 1) → ℝ) :
    lapEigenbasisMatrix G *ᵥ a ∈ oneOrthogonal V := by
  rw [lapEigenbasisMatrix_mulVec]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (lapEigenbasisVec_mem_oneOrthogonal G i)

/-- Semi-orthogonality `Uᵀ * U = 1`. -/
@[simp]
theorem transpose_lapEigenbasisMatrix_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    (lapEigenbasisMatrix G)ᵀ * lapEigenbasisMatrix G = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← dotProduct_lapEigenbasisVec G i j]
  rfl

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n ℝ) (a : n → ℝ) (y : m → ℝ) :
    (M *ᵥ a) ⬝ᵥ y = a ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Isometric property `(U *ᵥ a) ⬝ᵥ (U *ᵥ b) = a ⬝ᵥ b`. -/
theorem dotProduct_lapEigenbasisMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : Fin (Fintype.card V - 1) → ℝ) :
    (lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ (lapEigenbasisMatrix G *ᵥ b) = a ⬝ᵥ b := by
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    transpose_lapEigenbasisMatrix_mul_self, Matrix.one_mulVec]

/-- Coordinate reconstruction on `oneOrthogonal V`: for every `w ∈ 1⊥`,
`U *ᵥ (Uᵀ *ᵥ w) = w`. -/
theorem exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : w ∈ oneOrthogonal V) :
    lapEigenbasisMatrix G *ᵥ ((lapEigenbasisMatrix G)ᵀ *ᵥ w) = w := by
  let wE : euclideanOneOrthogonal V :=
    ⟨WithLp.toLp 2 w, (mem_euclideanOneOrthogonal_iff _).mpr hw⟩
  have hsum := (lapEuclideanBasis G).sum_repr wE
  have hsum_rev :
      ∑ i : Fin (Fintype.card V - 1),
          ((lapEuclideanBasis G).repr wE i.rev) • lapEuclideanBasis G i.rev = wE := by
    simpa using (Equiv.sum_comp Fin.revPerm
      fun k ↦ ((lapEuclideanBasis G).repr wE k) • lapEuclideanBasis G k).trans hsum
  ext v
  have hv :
      WithLp.ofLp
        ((∑ i : Fin (Fintype.card V - 1),
            ((lapEuclideanBasis G).repr wE i.rev) • lapEuclideanBasis G i.rev :
          euclideanOneOrthogonal V) : EuclideanSpace ℝ V) v = w v := by
    rw [hsum_rev]
  rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply] at hv
  rw [← hv, lapEigenbasisMatrix_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : (lapEuclideanBasis G).repr wE i.rev = ((lapEigenbasisMatrix G)ᵀ *ᵥ w) i := by
    rw [(lapEuclideanBasis G).repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply]
    simp only [wE, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, lapEigenbasisMatrix_apply, lapEigenbasisVec]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, WithLp.ofLp_smul, smul_eq_mul, hrepr]
  rfl

/-- `P * U = U`: the centering projection fixes every column of `lapEigenbasisMatrix G`. -/
@[simp]
theorem centeringProj_mul_lapEigenbasisMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.centeringProj V * lapEigenbasisMatrix G = lapEigenbasisMatrix G := by
  ext v i
  change (Matrix.centeringProj V *ᵥ lapEigenbasisVec G i) v = lapEigenbasisVec G i v
  rw [(centeringProj_mulVec_eq_self_iff (V := V)).mpr (lapEigenbasisVec_mem_oneOrthogonal G i)]

/-- `Uᵀ * P = Uᵀ`. -/
@[simp]
theorem transpose_lapEigenbasisMatrix_mul_centeringProj (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (lapEigenbasisMatrix G)ᵀ * Matrix.centeringProj V = (lapEigenbasisMatrix G)ᵀ := by
  have h := congrArg Matrix.transpose (centeringProj_mul_lapEigenbasisMatrix G)
  rwa [Matrix.transpose_mul, (Matrix.isSymm_centeringProj V).eq] at h

/-- Outer product identity `U * Uᵀ = P` (`Matrix.centeringProj V`). -/
theorem lapEigenbasisMatrix_mul_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenbasisMatrix G * (lapEigenbasisMatrix G)ᵀ = Matrix.centeringProj V := by
  apply Matrix.ext_of_mulVec_single
  intro x
  have hPU :
      (lapEigenbasisMatrix G)ᵀ *ᵥ Pi.single x 1 =
        (lapEigenbasisMatrix G)ᵀ *ᵥ (Matrix.centeringProj V *ᵥ Pi.single x 1) := by
    rw [Matrix.mulVec_mulVec, transpose_lapEigenbasisMatrix_mul_centeringProj]
  rw [← Matrix.mulVec_mulVec, hPU]
  exact exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal G
    (centeringProj_mulVec_mem_oneOrthogonal _)

/-- Matrix eigenrelation `L⁺ * U = U * D_L` on a connected graph. -/
theorem lapMatrix_pinv_mul_lapEigenbasisMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (G.lapMatrix ℝ).pinv * lapEigenbasisMatrix G =
      lapEigenbasisMatrix G * lapInvEigenvalueDiag G := by
  ext v i
  have hcol : ((G.lapMatrix ℝ).pinv * lapEigenbasisMatrix G) v i =
      ((G.lapMatrix ℝ).pinv *ᵥ lapEigenbasisVec G i) v := by rfl
  rw [hcol, lapMatrix_pinv_mulVec_lapEigenbasisVec hG i, lapInvEigenvalueDiag_def,
    Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, lapEigenbasisMatrix_apply, mul_comm]

/-- Diagonalization `Uᵀ * L⁺ * U = D_L` of `(G.lapMatrix ℝ).pinv` on `1⊥`. -/
theorem transpose_mul_lapMatrix_pinv_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (lapEigenbasisMatrix G)ᵀ * (G.lapMatrix ℝ).pinv * lapEigenbasisMatrix G =
      lapInvEigenvalueDiag G := by
  rw [Matrix.mul_assoc, lapMatrix_pinv_mul_lapEigenbasisMatrix hG, ← Matrix.mul_assoc,
    transpose_lapEigenbasisMatrix_mul_self, Matrix.one_mul]

/-- The **Laplacian deviation coupling matrix** `M_L = Uᵀ * Δ * U` representing `T|_{1⊥}` in
the Laplacian eigenbasis. -/
noncomputable def lapDeviationCoupling (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  (lapEigenbasisMatrix G)ᵀ * resistanceDeviationMatrix G * lapEigenbasisMatrix G

theorem lapDeviationCoupling_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapDeviationCoupling G =
      (lapEigenbasisMatrix G)ᵀ * resistanceDeviationMatrix G * lapEigenbasisMatrix G := by rfl

/-- Entry formula `(M_L)_{ij} = u_i ⬝ᵥ (Δ *ᵥ u_j)`. -/
theorem lapDeviationCoupling_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (Fintype.card V - 1)) :
    lapDeviationCoupling G i j =
      lapEigenbasisVec G i ⬝ᵥ (resistanceDeviationMatrix G *ᵥ lapEigenbasisVec G j) := by
  rw [lapDeviationCoupling_def, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- `lapDeviationCoupling G` is symmetric. -/
theorem isSymm_lapDeviationCoupling (G : SimpleGraph V) [DecidableRel G.Adj] :
    (lapDeviationCoupling G).IsSymm := by
  rw [Matrix.IsSymm, lapDeviationCoupling_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_resistanceDeviationMatrix G).eq, ← Matrix.mul_assoc]

/-- `Uᵀ * T * U = M_L`: `lapDeviationCoupling G` is the matrix representation of
`resistanceDeviationOp G` in the Laplacian eigenbasis. -/
theorem transpose_mul_resistanceDeviationOp_mul [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (lapEigenbasisMatrix G)ᵀ * resistanceDeviationOp G * lapEigenbasisMatrix G =
      lapDeviationCoupling G := by
  rw [resistanceDeviationOp_eq_proj_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transpose_lapEigenbasisMatrix_mul_centeringProj, Matrix.mul_assoc,
    Matrix.mul_assoc _ (resistanceDeviationMatrix G), centeringProj_mul_lapEigenbasisMatrix,
    ← Matrix.mul_assoc, ← lapDeviationCoupling_def]

end EigenbasisAndMatrices

/-! ### 2. Matrix Representation of `𝓡|_{1⊥}` and Commutator Obstruction -/

section MatrixRepresentationAndCommutator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Matrix representation of the resistance Laplacian in Laplacian coordinates.**
On a connected graph `G`,
`Uᵀ * 𝓡 * U = (2 * |V| * d̄) • 1 + 2 • D_L + |V| • M_L`. -/
theorem transpose_lapEigenbasis_mul_resistanceLaplacian_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (lapEigenbasisMatrix G)ᵀ * resistanceLaplacian G * lapEigenbasisMatrix G =
      (2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • 1 +
        (2 : ℝ) • lapInvEigenvalueDiag G +
        (Fintype.card V : ℝ) • lapDeviationCoupling G := by
  have : Nonempty V := hG.nonempty
  rw [resistanceLaplacian_canonical_decomposition hG, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul_lapMatrix_pinv_mul hG,
    transpose_mul_resistanceDeviationOp_mul G, Matrix.mul_assoc (lapEigenbasisMatrix G)ᵀ,
    centeringProj_mul_lapEigenbasisMatrix, transpose_lapEigenbasisMatrix_mul_self,
    add_comm ((2 : ℝ) • lapInvEigenvalueDiag G)]

/-- The commutator `C = [D_L, M_L] = D_L * M_L - M_L * D_L` governing cross-eigenspace mixing
between Laplacian modes under the resistance Laplacian. -/
noncomputable def lapCommutator (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  lapInvEigenvalueDiag G * lapDeviationCoupling G -
    lapDeviationCoupling G * lapInvEigenvalueDiag G

theorem lapCommutator_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapCommutator G =
      lapInvEigenvalueDiag G * lapDeviationCoupling G -
        lapDeviationCoupling G * lapInvEigenvalueDiag G := by rfl

/-- **Entry formula for `[D_L, M_L]`**:
`C_{ij} = (λ_i⁻¹ - λ_j⁻¹) * (u_i ⬝ᵥ (Δ *ᵥ u_j))`. -/
theorem lapCommutator_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (Fintype.card V - 1)) :
    lapCommutator G i j =
      ((G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩)⁻¹ -
        (G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩)⁻¹) *
        (lapEigenbasisVec G i ⬝ᵥ (resistanceDeviationMatrix G *ᵥ lapEigenbasisVec G j)) := by
  rw [lapCommutator_def, Matrix.sub_apply, lapInvEigenvalueDiag_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, lapDeviationCoupling_apply]
  ring

/-- **Commutativity criterion for `D_L` and `M_L`.** On a connected graph `G`, `D_L` and `M_L`
commute if and only if `u_i ⬝ᵥ (Δ *ᵥ u_j) = 0` whenever `λ_i ≠ λ_j`. -/
theorem commute_lapInvEigenvalueDiag_lapDeviationCoupling_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    Commute (lapInvEigenvalueDiag G) (lapDeviationCoupling G) ↔
      ∀ i j : Fin (Fintype.card V - 1),
        G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ ≠ G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ →
          lapEigenbasisVec G i ⬝ᵥ (resistanceDeviationMatrix G *ᵥ lapEigenbasisVec G j) = 0 := by
  rw [commute_iff_eq, ← sub_eq_zero, ← lapCommutator_def]
  refine ⟨fun hC i j hne ↦ ?_, fun horth ↦ ?_⟩
  · have hi_ne : G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ ≠ 0 :=
      (ascLapEigenvalue_succ_pos hG i).ne'
    have hj_ne : G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ ≠ 0 :=
      (ascLapEigenvalue_succ_pos hG j).ne'
    have hij := congrFun (congrFun hC i) j
    rw [lapCommutator_apply, inv_sub_inv hi_ne hj_ne, Matrix.zero_apply, mul_eq_zero] at hij
    refine hij.resolve_left fun hdiv ↦ hne ?_
    have hsub : G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ -
        G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero hi_ne hj_ne)
    exact (sub_eq_zero.mp hsub).symm
  · ext i j
    rw [lapCommutator_apply, Matrix.zero_apply]
    by_cases heq : G.ascLapEigenvalue ⟨i.1 + 1, by omega⟩ =
        G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩
    · rw [heq, sub_self, zero_mul]
    · rw [horth i j heq, mul_zero]

end MatrixRepresentationAndCommutator

/-! ### 3. Variational Characterizations of `ρ = λ_max(𝓡)` on `1⊥` -/

section Variational

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Rayleigh–Ritz characterization of `λ_max(𝓡)` on `1⊥` (`IsGreatest` form).**
On a nontrivial connected graph, `ρ = λ_max(𝓡)` is the greatest value of `w ⬝ᵥ (𝓡 *ᵥ w)` over
unit vectors `w ∈ oneOrthogonal V`. -/
theorem isGreatest_resistanceLaplacian_oneOrthogonal [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsGreatest
      ((fun w : V → ℝ ↦ w ⬝ᵥ (resistanceLaplacian G *ᵥ w)) ''
        {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1})
      (isSymm_resistanceLaplacian G).maxEigenvalue := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := (isSymm_resistanceLaplacian G).exists_unit_eigenvector_maxEigenvalue
    refine ⟨v, ⟨mem_oneOrthogonal_of_eigenvector_maxEigenvalue hG heig, hv1⟩, ?_⟩
    dsimp only
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  · rintro _ ⟨w, ⟨_, hw1⟩, rfl⟩
    have hle := (isSymm_resistanceLaplacian G).dotProduct_mulVec_le_maxEigenvalue_mul w
    rwa [hw1, mul_one] at hle

/-- **Rayleigh–Ritz characterization of `λ_max(𝓡)` on `1⊥` (`sSup` form).** -/
theorem maxEigenvalue_resistanceLaplacian_eq_sSup_oneOrthogonal [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (isSymm_resistanceLaplacian G).maxEigenvalue =
      sSup ((fun w : V → ℝ ↦ w ⬝ᵥ (resistanceLaplacian G *ᵥ w)) ''
        {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1}) :=
  (isGreatest_resistanceLaplacian_oneOrthogonal hG).csSup_eq.symm

/-- **Characterization of unit Rayleigh–Ritz maximizers of `𝓡` on `1⊥`.**
On a nontrivial connected graph, `w` maximizes `y ⬝ᵥ (𝓡 *ᵥ y)` among unit vectors in
`oneOrthogonal V` if and only if `w` is a unit eigenvector of `𝓡` with eigenvalue
`λ_max(𝓡)`. -/
theorem maximizer_resistanceLaplacian_oneOrthogonal_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → ℝ} :
    (w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1 ∧
      ∀ y ∈ oneOrthogonal V, y ⬝ᵥ y = 1 →
        y ⬝ᵥ (resistanceLaplacian G *ᵥ y) ≤ w ⬝ᵥ (resistanceLaplacian G *ᵥ w)) ↔
      (w ⬝ᵥ w = 1 ∧
        resistanceLaplacian G *ᵥ w = (isSymm_resistanceLaplacian G).maxEigenvalue • w) := by
  have hgreat := isGreatest_resistanceLaplacian_oneOrthogonal hG
  refine ⟨fun ⟨hw_orth, hw1, hmax⟩ ↦ ⟨hw1, ?_⟩, fun ⟨hw1, heig⟩ ↦ ?_⟩
  · rcases hgreat.1 with ⟨v, ⟨hv_orth, hv1⟩, hv_eq⟩
    dsimp only at hv_eq
    have hge : (isSymm_resistanceLaplacian G).maxEigenvalue ≤
        w ⬝ᵥ (resistanceLaplacian G *ᵥ w) := hv_eq ▸ hmax v hv_orth hv1
    have hle : w ⬝ᵥ (resistanceLaplacian G *ᵥ w) ≤
        (isSymm_resistanceLaplacian G).maxEigenvalue :=
      hgreat.2 ⟨w, ⟨hw_orth, hw1⟩, rfl⟩
    have heq : w ⬝ᵥ (resistanceLaplacian G *ᵥ w) =
        (isSymm_resistanceLaplacian G).maxEigenvalue * (w ⬝ᵥ w) := by
      rw [hw1, mul_one]
      exact le_antisymm hle hge
    exact (isSymm_resistanceLaplacian G).mulVec_eq_maxEigenvalue_smul_of_dotProduct heq
  · have hw_orth : w ∈ oneOrthogonal V :=
      mem_oneOrthogonal_of_eigenvector_maxEigenvalue hG heig
    refine ⟨hw_orth, hw1, fun y hy_orth hy1 ↦ ?_⟩
    have hw_val : w ⬝ᵥ (resistanceLaplacian G *ᵥ w) =
        (isSymm_resistanceLaplacian G).maxEigenvalue := by
      rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    rw [hw_val]
    exact hgreat.2 ⟨y, ⟨hy_orth, hy1⟩, rfl⟩

/-- **Decomposed variational formula for `λ_max(𝓡) - 2 |V| d̄` (`IsGreatest` form).** -/
theorem isGreatest_decomposed_resistanceLaplacian_oneOrthogonal [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsGreatest
      ((fun w : V → ℝ ↦
          2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
            (Fintype.card V : ℝ) * (w ⬝ᵥ (resistanceDeviationMatrix G *ᵥ w))) ''
        {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1})
      ((isSymm_resistanceLaplacian G).maxEigenvalue -
        2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) := by
  have hgreat := isGreatest_resistanceLaplacian_oneOrthogonal hG
  refine ⟨?_, ?_⟩
  · rcases hgreat.1 with ⟨v, ⟨hv_orth, hv1⟩, hv_eq⟩
    dsimp only at hv_eq
    refine ⟨v, ⟨hv_orth, hv1⟩, ?_⟩
    dsimp only
    have hdecomp := dotProduct_resistanceLaplacian_mulVec_of_mem_oneOrthogonal hG hv_orth
    rw [hv_eq, hv1, mul_one] at hdecomp
    linarith
  · rintro _ ⟨w, ⟨hw_orth, hw1⟩, rfl⟩
    have hle : w ⬝ᵥ (resistanceLaplacian G *ᵥ w) ≤
        (isSymm_resistanceLaplacian G).maxEigenvalue := hgreat.2 ⟨w, ⟨hw_orth, hw1⟩, rfl⟩
    have hdecomp := dotProduct_resistanceLaplacian_mulVec_of_mem_oneOrthogonal hG hw_orth
    rw [hw1, mul_one] at hdecomp
    linarith

/-- **Decomposed variational formula for `λ_max(𝓡)` (`sSup` form)**:
`ρ = 2 |V| d̄ + sup_{w ∈ 1⊥, ‖w‖ = 1} (2 wᵀ L⁺ w + |V| wᵀ Δ w)`. -/
theorem maxEigenvalue_resistanceLaplacian_decomposed [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (isSymm_resistanceLaplacian G).maxEigenvalue =
      2 * (Fintype.card V : ℝ) * avgResistanceCentrality G +
        sSup ((fun w : V → ℝ ↦
            2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
              (Fintype.card V : ℝ) * (w ⬝ᵥ (resistanceDeviationMatrix G *ᵥ w))) ''
          {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1}) := by
  rw [(isGreatest_decomposed_resistanceLaplacian_oneOrthogonal hG).csSup_eq]
  ring

end Variational

/-! ### 4. Optimization in Laplacian Coordinates and Vertex-Space Energy -/

section CoordinateAndVertexOptimization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian-coordinate objective `2 * (a ⬝ᵥ (D_L *ᵥ a)) + |V| * (a ⬝ᵥ (M_L *ᵥ a))` on
`ℝ^{|V| - 1}`. -/
noncomputable def lapCoordObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  2 * (a ⬝ᵥ (lapInvEigenvalueDiag G *ᵥ a)) +
    (Fintype.card V : ℝ) * (a ⬝ᵥ (lapDeviationCoupling G *ᵥ a))

theorem lapCoordObjective_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapCoordObjective G = fun a ↦
      2 * (a ⬝ᵥ (lapInvEigenvalueDiag G *ᵥ a)) +
        (Fintype.card V : ℝ) * (a ⬝ᵥ (lapDeviationCoupling G *ᵥ a)) := by rfl

theorem lapCoordObjective_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Fin (Fintype.card V - 1) → ℝ) :
    lapCoordObjective G a =
      2 * (a ⬝ᵥ (lapInvEigenvalueDiag G *ᵥ a)) +
        (Fintype.card V : ℝ) * (a ⬝ᵥ (lapDeviationCoupling G *ᵥ a)) := by rfl

/-- Coordinate identity `(U *ᵥ a) ⬝ᵥ (L⁺ *ᵥ (U *ᵥ a)) = a ⬝ᵥ (D_L *ᵥ a)`. -/
theorem dotProduct_lapMatrix_pinv_lapEigenbasisMatrix_mulVec {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (a : Fin (Fintype.card V - 1) → ℝ) :
    (lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ
        ((G.lapMatrix ℝ).pinv *ᵥ (lapEigenbasisMatrix G *ᵥ a)) =
      a ⬝ᵥ (lapInvEigenvalueDiag G *ᵥ a) := by
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, transpose_mul_lapMatrix_pinv_mul hG]

/-- Coordinate identity `(U *ᵥ a) ⬝ᵥ (Δ *ᵥ (U *ᵥ a)) = a ⬝ᵥ (M_L *ᵥ a)`. -/
theorem dotProduct_resistanceDeviationMatrix_lapEigenbasisMatrix_mulVec (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Fin (Fintype.card V - 1) → ℝ) :
    (lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ
        (resistanceDeviationMatrix G *ᵥ (lapEigenbasisMatrix G *ᵥ a)) =
      a ⬝ᵥ (lapDeviationCoupling G *ᵥ a) := by
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← lapDeviationCoupling_def]

/-- Coordinate quadratic form of `𝓡`:
`(U *ᵥ a) ⬝ᵥ (𝓡 *ᵥ (U *ᵥ a)) = 2 |V| d̄ (a ⬝ᵥ a) + lapCoordObjective G a`. -/
theorem dotProduct_resistanceLaplacian_lapEigenbasisMatrix_mulVec {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (a : Fin (Fintype.card V - 1) → ℝ) :
    (lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ
        (resistanceLaplacian G *ᵥ (lapEigenbasisMatrix G *ᵥ a)) =
      2 * (Fintype.card V : ℝ) * avgResistanceCentrality G * (a ⬝ᵥ a) +
        lapCoordObjective G a := by
  rw [dotProduct_resistanceLaplacian_mulVec_of_mem_oneOrthogonal hG
      (lapEigenbasisMatrix_mulVec_mem_oneOrthogonal G a),
    dotProduct_lapEigenbasisMatrix_mulVec,
    dotProduct_lapMatrix_pinv_lapEigenbasisMatrix_mulVec hG,
    dotProduct_resistanceDeviationMatrix_lapEigenbasisMatrix_mulVec,
    lapCoordObjective_apply, add_assoc]

/-- **Laplacian-coordinate variational equivalence (maximizer form).**
On a nontrivial connected graph, `w = U *ᵥ a` is a unit `λ_max(𝓡)`-eigenvector of `𝓡` if and
only if `a` is a unit maximizer of `lapCoordObjective G`. -/
theorem unit_eigenvector_maxEigenvalue_iff_maximizer_lapCoordObjective [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (a : Fin (Fintype.card V - 1) → ℝ) :
    ((lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ (lapEigenbasisMatrix G *ᵥ a) = 1 ∧
      resistanceLaplacian G *ᵥ (lapEigenbasisMatrix G *ᵥ a) =
        (isSymm_resistanceLaplacian G).maxEigenvalue • (lapEigenbasisMatrix G *ᵥ a)) ↔
      (a ⬝ᵥ a = 1 ∧
        ∀ b : Fin (Fintype.card V - 1) → ℝ, b ⬝ᵥ b = 1 →
          lapCoordObjective G b ≤ lapCoordObjective G a) := by
  rw [← maximizer_resistanceLaplacian_oneOrthogonal_iff hG,
    dotProduct_lapEigenbasisMatrix_mulVec]
  refine ⟨fun ⟨_, ha1, hmax⟩ ↦ ⟨ha1, fun b hb1 ↦ ?_⟩, fun ⟨ha1, hmax⟩ ↦ ?_⟩
  · have hy_orth := lapEigenbasisMatrix_mulVec_mem_oneOrthogonal G b
    have hy1 : (lapEigenbasisMatrix G *ᵥ b) ⬝ᵥ (lapEigenbasisMatrix G *ᵥ b) = 1 := by
      rwa [dotProduct_lapEigenbasisMatrix_mulVec]
    have hle := hmax (lapEigenbasisMatrix G *ᵥ b) hy_orth hy1
    rw [dotProduct_resistanceLaplacian_lapEigenbasisMatrix_mulVec hG a,
      dotProduct_resistanceLaplacian_lapEigenbasisMatrix_mulVec hG b, ha1, hb1] at hle
    linarith
  · refine ⟨lapEigenbasisMatrix_mulVec_mem_oneOrthogonal G a, ha1, fun y hy_orth hy1 ↦ ?_⟩
    let b : Fin (Fintype.card V - 1) → ℝ := (lapEigenbasisMatrix G)ᵀ *ᵥ y
    have hUb : lapEigenbasisMatrix G *ᵥ b = y :=
      exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal G hy_orth
    have hb1 : b ⬝ᵥ b = 1 := by
      rw [← dotProduct_lapEigenbasisMatrix_mulVec G b b, hUb, hy1]
    have hle := hmax b hb1
    rw [← hUb, dotProduct_resistanceLaplacian_lapEigenbasisMatrix_mulVec hG b,
      dotProduct_resistanceLaplacian_lapEigenbasisMatrix_mulVec hG a, hb1, ha1]
    linarith

/-- **Laplacian-coordinate variational equivalence (eigenvalue-equation form).**
On a nontrivial connected graph, `a` is a unit maximizer of `lapCoordObjective G` if and only
if `a ⬝ᵥ a = 1` and `(2 • D_L + |V| • M_L) *ᵥ a = (ρ - 2 |V| d̄) • a`. -/
theorem maximizer_lapCoordObjective_iff_eigenvector [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (a : Fin (Fintype.card V - 1) → ℝ) :
    (a ⬝ᵥ a = 1 ∧
      ∀ b : Fin (Fintype.card V - 1) → ℝ, b ⬝ᵥ b = 1 →
        lapCoordObjective G b ≤ lapCoordObjective G a) ↔
      (a ⬝ᵥ a = 1 ∧
        ((2 : ℝ) • lapInvEigenvalueDiag G +
            (Fintype.card V : ℝ) • lapDeviationCoupling G) *ᵥ a =
          ((isSymm_resistanceLaplacian G).maxEigenvalue -
            2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • a) := by
  rw [← unit_eigenvector_maxEigenvalue_iff_maximizer_lapCoordObjective hG a,
    dotProduct_lapEigenbasisMatrix_mulVec]
  have hURU :
      (lapEigenbasisMatrix G)ᵀ *ᵥ (resistanceLaplacian G *ᵥ (lapEigenbasisMatrix G *ᵥ a)) =
        (2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • a +
          ((2 : ℝ) • lapInvEigenvalueDiag G +
            (Fintype.card V : ℝ) • lapDeviationCoupling G) *ᵥ a := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      transpose_lapEigenbasis_mul_resistanceLaplacian_mul hG, add_assoc, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun heig ↦ ?_, fun heig ↦ ?_⟩
  · have hUt := congrArg ((lapEigenbasisMatrix G)ᵀ *ᵥ ·) heig
    rw [hURU, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      transpose_lapEigenbasisMatrix_mul_self, Matrix.one_mulVec] at hUt
    ext i; have hi := congrFun hUt i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  · have hUt : (lapEigenbasisMatrix G)ᵀ *ᵥ
        (resistanceLaplacian G *ᵥ (lapEigenbasisMatrix G *ᵥ a)) =
        (isSymm_resistanceLaplacian G).maxEigenvalue • a := by
      rw [hURU, heig]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hU := congrArg (lapEigenbasisMatrix G *ᵥ ·) hUt
    rwa [exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal G
      (resistanceLaplacian_mulVec_mem_oneOrthogonal G _), Matrix.mulVec_smul] at hU

/-- `IsGreatest` of `lapCoordObjective G` on the unit sphere `{a | a ⬝ᵥ a = 1}`. -/
theorem isGreatest_lapCoordObjective [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    IsGreatest
      (lapCoordObjective G '' {a : Fin (Fintype.card V - 1) → ℝ | a ⬝ᵥ a = 1})
      ((isSymm_resistanceLaplacian G).maxEigenvalue -
        2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) := by
  have hgreat := isGreatest_decomposed_resistanceLaplacian_oneOrthogonal hG
  refine ⟨?_, ?_⟩
  · rcases hgreat.1 with ⟨w, ⟨hw_orth, hw1⟩, hw_eq⟩
    dsimp only at hw_eq
    let a : Fin (Fintype.card V - 1) → ℝ := (lapEigenbasisMatrix G)ᵀ *ᵥ w
    have hUa := exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal G hw_orth
    have ha1 : a ⬝ᵥ a = 1 := by rw [← dotProduct_lapEigenbasisMatrix_mulVec G a a, hUa, hw1]
    refine ⟨a, ha1, ?_⟩
    rw [lapCoordObjective_apply, ← dotProduct_lapMatrix_pinv_lapEigenbasisMatrix_mulVec hG a,
      ← dotProduct_resistanceDeviationMatrix_lapEigenbasisMatrix_mulVec G a, hUa, hw_eq]
  · rintro _ ⟨a, ha1, rfl⟩
    have hw_orth := lapEigenbasisMatrix_mulVec_mem_oneOrthogonal G a
    have hw1 : (lapEigenbasisMatrix G *ᵥ a) ⬝ᵥ (lapEigenbasisMatrix G *ᵥ a) = 1 := by
      rwa [dotProduct_lapEigenbasisMatrix_mulVec]
    rw [lapCoordObjective_apply, ← dotProduct_lapMatrix_pinv_lapEigenbasisMatrix_mulVec hG a,
      ← dotProduct_resistanceDeviationMatrix_lapEigenbasisMatrix_mulVec G a]
    exact hgreat.2 ⟨lapEigenbasisMatrix G *ᵥ a, ⟨hw_orth, hw1⟩, rfl⟩

/-- **Vertex-energy quadratic form identity**: for every coordinate vector `a`,
`a ⬝ᵥ (M_L *ᵥ a) = ∑ v, δ(v) * (U *ᵥ a)(v)²`. -/
theorem dotProduct_lapDeviationCoupling_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Fin (Fintype.card V - 1) → ℝ) :
    a ⬝ᵥ (lapDeviationCoupling G *ᵥ a) =
      ∑ v : V, resistanceDeviation G v * (lapEigenbasisMatrix G *ᵥ a) v ^ 2 := by
  rw [← dotProduct_resistanceDeviationMatrix_lapEigenbasisMatrix_mulVec]
  simp only [dotProduct, resistanceDeviationMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Vertex-energy quadratic form on `1⊥`**: for `w ∈ oneOrthogonal V` and its Laplacian
coordinate vector `a = Uᵀ *ᵥ w`, `a ⬝ᵥ (M_L *ᵥ a) = ∑ v, δ(v) * w(v)²`. -/
theorem dotProduct_lapDeviationCoupling_transpose_mulVec (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : w ∈ oneOrthogonal V) :
    ((lapEigenbasisMatrix G)ᵀ *ᵥ w) ⬝ᵥ
        (lapDeviationCoupling G *ᵥ ((lapEigenbasisMatrix G)ᵀ *ᵥ w)) =
      ∑ v : V, resistanceDeviation G v * w v ^ 2 := by
  rw [dotProduct_lapDeviationCoupling_mulVec,
    exists_lapEigenbasisMatrix_mulVec_of_mem_oneOrthogonal G hw]

/-- **`IsGreatest` of the vertex-energy variational objective on `1⊥`.** -/
theorem isGreatest_vertexEnergy_oneOrthogonal [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    IsGreatest
      ((fun w : V → ℝ ↦
          2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
            (Fintype.card V : ℝ) * ∑ v : V, resistanceDeviation G v * w v ^ 2) ''
        {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1})
      ((isSymm_resistanceLaplacian G).maxEigenvalue -
        2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) := by
  have hfun : (fun w : V → ℝ ↦ 2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
      (Fintype.card V : ℝ) * ∑ v : V, resistanceDeviation G v * w v ^ 2) =
      fun w : V → ℝ ↦ 2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
        (Fintype.card V : ℝ) * (w ⬝ᵥ (resistanceDeviationMatrix G *ᵥ w)) := by
    ext w; congr 2; simp only [dotProduct, resistanceDeviationMatrix_mulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  exact isGreatest_decomposed_resistanceLaplacian_oneOrthogonal hG

/-- **Equivalence of the Laplacian-coordinate and vertex-energy optimization problems.** -/
theorem sSup_lapCoordObjective_eq_sSup_vertexEnergy [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    sSup (lapCoordObjective G '' {a : Fin (Fintype.card V - 1) → ℝ | a ⬝ᵥ a = 1}) =
      sSup ((fun w : V → ℝ ↦
          2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
            (Fintype.card V : ℝ) * ∑ v : V, resistanceDeviation G v * w v ^ 2) ''
        {w : V → ℝ | w ∈ oneOrthogonal V ∧ w ⬝ᵥ w = 1}) :=
  (isGreatest_lapCoordObjective hG).csSup_eq.trans
    (isGreatest_vertexEnergy_oneOrthogonal hG).csSup_eq.symm

end CoordinateAndVertexOptimization

end Papers.arxiv_2609_04768
