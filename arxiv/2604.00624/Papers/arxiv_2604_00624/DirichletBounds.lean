module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00624.DirichletLaplacian

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Deterministic Bounds, Invariance, and Sharpness for the Dirichlet Eigenvalue

This module formalizes the deterministic spectral bounds, permutation invariance, edge-addition
monotonicity, sharpness constructions, and connectivity positivity from Sections 2–4 of Apollonio,
Tora, and Vergni (`arXiv:2604.00624`):

1. **Symmetry & edge-addition monotonicity**: invariance of `dirichletEigenvalue` under vertex
   bijections (`dirichletEigenvalue_map`), permutation alignment of any `s`-sink set to
   `standardSinks n s` (`exists_perm_standardSinks`), and monotonicity
   `dirichletEigenvalue G S ≤ dirichletEigenvalue G' S` whenever `G ≤ G'`
   (`dirichletEigenvalue_mono`).
2. **Lemma 1 (`minSinkDegree_le_dirichletEigenvalue`, `dirichletEigenvalue_le_avgSinkDegree`)**:
   the deterministic spectral sandwich `\zeta^{(S)}(G) ≤ \xi^{(S)}(G) ≤ \vartheta^{(S)}(G)`, exact
   sharpness constructions (`exists_eq_minSinkDegree`, `exists_eq_avgSinkDegree`), and positive
   definiteness of `L^{(S)}(G)` when `G` is connected and `S` is nonempty
   (`posDef_dirichletLapMatrix_of_connected`, `dirichletEigenvalue_pos_of_connected`).
3. **Remark 2 (`minNonSinkDegree_sub_maxAdjEigenvalue_le_dirichletEigenvalue`)**: the
   adjacency-spectral lower bound `d_{n,\min}^{(S)}(G) - \lambda_{\max}(A^{(S)}(G)) ≤ \xi^{(S)}(G)`.
-/

namespace Papers.arxiv_2604_00624

public section

open scoped BigOperators Finset Matrix

/-! ### 1. Variational lower-bound helper for smallest Hermitian eigenvalue -/

section Variational

/-- If `r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` for every vector `x : n → ℝ`, then `r` is at most the
smallest eigenvalue of the real symmetric matrix `A`. -/
theorem le_eigenvaluesInc_zero_of_forall_le_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : ∀ x : n → ℝ, r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    r ≤ hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  let k : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hk_rev : k.rev = ⟨0, Fintype.card_pos⟩ := by
    ext; simp [k, Fin.val_rev]; omega
  let e : Fin (Fintype.card n) ≃ n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let v : n → ℝ := ⇑(hA.eigenvectorBasis (e k))
  have horth := (hA.eigenvectorBasis).orthonormal
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := horth.1 (e k)
    rw [EuclideanSpace.norm_eq] at h1
    have hpos : 0 ≤ ∑ i : n, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq : ∑ i : n, ‖v i‖ ^ 2 = 1 := by
      have h1' : √(∑ i : n, ‖v i‖ ^ 2) = 1 := by simpa [v] using h1
      calc ∑ i : n, ‖v i‖ ^ 2 = √(∑ i : n, ‖v i‖ ^ 2) ^ 2 := (Real.sq_sqrt hpos).symm
        _ = 1 ^ 2 := by rw [h1']
        _ = 1 := one_pow 2
    simpa [dotProduct, sq] using hsq
  have hev : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = v ⬝ᵥ (A *ᵥ v) := by
    rw [← hk_rev, hA.eigenvaluesInc_rev_eq_eigenvalues₀, ← hA.eigenvalues_apply_equivOfCardEq k,
      hA.eigenvalues_eq (e k)]
    simp [v]
  calc r = r * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
    _ ≤ v ⬝ᵥ (A *ᵥ v) := hr v
    _ = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := hev.symm

end Variational

/-! ### 2. Permutation invariance and edge-addition monotonicity -/

section InvarianceAndMonotonicity

/-- Equivalence between `NonSink V S` and `NonSink W (S.map e.toEmbedding)` induced by a vertex
bijection `e : V ≃ W`. -/
def nonSinkEquivOfEquiv {V W : Type*}
    (S : Finset V) (e : V ≃ W) :
    NonSink V S ≃ NonSink W (S.map e.toEmbedding) where
  toFun u := ⟨e u.1, by simp [u.2]⟩
  invFun w := ⟨e.symm w.1, by
    intro h
    have hw : w.1 ∈ S.map e.toEmbedding := by
      simpa using Finset.mem_map_of_mem e.toEmbedding h
    exact w.2 hw⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

/-- Invariance of `dirichletEigenvalue` under vertex bijections `e : V ≃ W`. -/
theorem dirichletEigenvalue_map {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (e : V ≃ W) :
    have : Nonempty (NonSink W (S.map e.toEmbedding)) :=
      Nonempty.map (nonSinkEquivOfEquiv S e) ‹Nonempty (NonSink V S)›
    dirichletEigenvalue (G.map e.toEmbedding) (S.map e.toEmbedding) = dirichletEigenvalue G S := by
  classical
  let eqv := nonSinkEquivOfEquiv S e
  have hneW : Nonempty (NonSink W (S.map e.toEmbedding)) :=
    ⟨eqv (Classical.arbitrary (NonSink V S))⟩
  have hmat : dirichletLapMatrix (G.map e.toEmbedding) (S.map e.toEmbedding) =
      (dirichletLapMatrix G S).reindex eqv eqv := by
    ext u v
    simp only [dirichletLapMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hu_symm : (eqv.symm u).1 = e.symm u.1 := rfl
    have hv_symm : (eqv.symm v).1 = e.symm v.1 := rfl
    by_cases huv : u = v
    · subst huv
      rw [lapMatrixReal_apply_same, lapMatrixReal_apply_same, hu_symm]
      congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hw
        rcases hw with ⟨a, b, hab, ha, hb⟩
        have ha' : e.symm u.1 = a := e.symm_apply_eq.mpr ha.symm
        have hb' : e.symm w = b := e.symm_apply_eq.mpr hb.symm
        rw [SimpleGraph.mem_neighborFinset, ha', hb']
        exact hab
      · intro w₁ _ w₂ _ h
        exact e.symm.injective h
      · intro a ha
        rw [SimpleGraph.mem_neighborFinset] at ha
        refine ⟨e a, ?_, e.symm_apply_apply a⟩
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj]
        exact ⟨e.symm u.1, a, ha, e.apply_symm_apply u.1, rfl⟩
    · have hval : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      have hval' : (eqv.symm u).1 ≠ (eqv.symm v).1 := fun h ↦ hval (e.symm.injective h)
      rw [lapMatrixReal_apply_of_ne _ hval, lapMatrixReal_apply_of_ne _ hval', hu_symm, hv_symm]
      by_cases hadj : G.Adj (e.symm u.1) (e.symm v.1)
      · have hadj' : (G.map e.toEmbedding).Adj u.1 v.1 := by
          rw [SimpleGraph.map_adj]
          exact ⟨e.symm u.1, e.symm v.1, hadj, e.apply_symm_apply u.1, e.apply_symm_apply v.1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hadj'), ite_eq_left_of_eq_true _ _ (eq_true hadj)]
      · have hadj' : ¬ (G.map e.toEmbedding).Adj u.1 v.1 := by
          rw [SimpleGraph.map_adj]
          rintro ⟨a, b, hab, ha, hb⟩
          have ha' : e.symm u.1 = a := e.symm_apply_eq.mpr ha.symm
          have hb' : e.symm v.1 = b := e.symm_apply_eq.mpr hb.symm
          exact hadj (ha' ▸ hb' ▸ hab)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hadj'),
          ite_eq_right_of_eq_false _ _ (eq_false hadj)]
  dsimp only
  rw [dirichletEigenvalue_def, dirichletEigenvalue_def]
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
    (isHermitian_dirichletLapMatrix _ _) ((isHermitian_dirichletLapMatrix G S).reindex eqv)
  rw [congrFun hcongr ⟨0, Fintype.card_pos⟩,
    Matrix.IsHermitian.eigenvaluesInc_reindex (isHermitian_dirichletLapMatrix G S) eqv]
  rfl

/-- Every `s`-element sink subset `S : Finset (Fin n)` can be mapped to `standardSinks n s` by a
permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_standardSinks {n s : ℕ} (S : Finset (Fin n)) (hS : #S = s) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = standardSinks n s := by
  classical
  have hs_le : s ≤ n := by
    rw [← hS]
    simpa using Finset.card_le_univ S
  have hcard_eq : #S = #(standardSinks n s) := by rw [hS, card_standardSinks hs_le]
  have hcard_compl : #(Finset.univ \ S) = #(Finset.univ \ standardSinks n s) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_eq]
  let e₁ : S ≃ standardSinks n s := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
  let e₂ : (Finset.univ \ S : Finset (Fin n)) ≃
      (Finset.univ \ standardSinks n s : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hcard_compl])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ S then (e₁ ⟨i, hi⟩).1
        else (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun j ↦ if hj : j ∈ standardSinks n s then (e₁.symm ⟨j, hj⟩).1
        else (e₂.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · have hmem : (e₁ ⟨i, hi⟩).1 ∈ standardSinks n s := (e₁ ⟨i, hi⟩).2
          simp [hi, hmem]
        · have hmem : (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉
              standardSinks n s :=
            (Finset.mem_sdiff.mp (e₂ ⟨i, _⟩).2).2
          simp [hi, hmem]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ standardSinks n s
        · have hmem : (e₁.symm ⟨j, hj⟩).1 ∈ S := (e₁.symm ⟨j, hj⟩).2
          simp [hj, hmem]
        · have hmem : (e₂.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.mp (e₂.symm ⟨j, _⟩).2).2
          simp [hj, hmem] }
  refine ⟨σ, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp [σ, hi, (e₁ ⟨i, hi⟩).2]
  · intro hj
    refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
    simp [σ, (e₁.symm ⟨j, hj⟩).2]

/-- Edge-addition monotonicity of the Dirichlet eigenvalue (proof of Theorem 2): if `G ≤ G'`, then
`dirichletEigenvalue G S ≤ dirichletEigenvalue G' S`. -/
theorem dirichletEigenvalue_mono {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} (hle : G ≤ G') (S : Finset V) [Nonempty (NonSink V S)] :
    dirichletEigenvalue G S ≤ dirichletEigenvalue G' S := by
  classical
  rw [dirichletEigenvalue_def, dirichletEigenvalue_def]
  refine le_eigenvaluesInc_zero_of_forall_le_dotProduct (isHermitian_dirichletLapMatrix G' S) ?_
  intro x
  calc (isHermitian_dirichletLapMatrix G S).eigenvaluesInc ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x)
      ≤ x ⬝ᵥ (dirichletLapMatrix G S *ᵥ x) := by
        by_cases hx : x = 0
        · simp [hx]
        · have hpos : 0 < x ⬝ᵥ x := by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
            exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
              ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
          have hr := (isHermitian_dirichletLapMatrix G S).eigenvaluesInc_zero_le_rayleighQuotient hx
          rw [Matrix.rayleighQuotient_def] at hr
          exact (le_div_iff₀ hpos).mp hr
    _ ≤ x ⬝ᵥ (dirichletLapMatrix G' S *ᵥ x) := by
        rw [dotProduct_dirichletLapMatrix_mulVec, dotProduct_dirichletLapMatrix_mulVec,
          lapMatrixReal_eq_lapMatrix G, lapMatrixReal_eq_lapMatrix G']
        have h1 := SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := G) (extendByZero x)
        have h2 := SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := G') (extendByZero x)
        rw [Matrix.toLinearMap₂'_apply'] at h1 h2
        rw [h1, h2]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h1' h2' h2'
        · exact le_rfl
        · exact absurd (hle h1') h2'
        · exact sq_nonneg _
        · exact le_rfl

end InvarianceAndMonotonicity

/-! ### 3. Deterministic spectral sandwich, sharpness, and connectivity positivity (Lemma 1) -/

section DeterministicSandwich

/-- **Lemma 1 (lower bound)**: for every habitat `(G, S)` with `#S < Fintype.card V`,
`\zeta^{(S)}(G) ≤ \xi^{(S)}(G)`. -/
theorem minSinkDegree_le_dirichletEigenvalue {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    (minSinkDegree G S : ℝ) ≤ dirichletEigenvalue G S := by
  classical
  rw [dirichletEigenvalue_def]
  refine le_eigenvaluesInc_zero_of_forall_le_dotProduct (isHermitian_dirichletLapMatrix G S) ?_
  intro x
  rw [dirichletLapMatrix_eq_diagonal_add_induce, Matrix.add_mulVec, dotProduct_add]
  have hpsd : 0 ≤ x ⬝ᵥ (lapMatrixReal (G.induce {v : V | v ∉ S}) *ᵥ x) :=
    (posSemidef_lapMatrixReal (G.induce {v : V | v ∉ S})).dotProduct_mulVec_nonneg x
  have hdiag : (minSinkDegree G S : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (Matrix.diagonal (fun u : NonSink V S ↦ (sinkDegree G S u : ℝ)) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hz : (minSinkDegree G S : ℝ) ≤ (sinkDegree G S u : ℝ) :=
      Nat.cast_le.mpr (minSinkDegree_le G S u)
    have hsq : 0 ≤ x u * x u := mul_self_nonneg (x u)
    calc (minSinkDegree G S : ℝ) * (x u * x u)
        ≤ (sinkDegree G S u : ℝ) * (x u * x u) := mul_le_mul_of_nonneg_right hz hsq
      _ = x u * ((sinkDegree G S u : ℝ) * x u) := by ring
  linarith

/-- **Lemma 1 (upper bound)**: for every habitat `(G, S)` with `#S < Fintype.card V`,
`\xi^{(S)}(G) ≤ \vartheta^{(S)}(G)`. -/
theorem dirichletEigenvalue_le_avgSinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    dirichletEigenvalue G S ≤ avgSinkDegree G S := by
  classical
  let ones : NonSink V S → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := by
    obtain ⟨u⟩ := ‹Nonempty (NonSink V S)›
    exact fun h ↦ zero_ne_one (congrFun h u).symm
  have hdot : ones ⬝ᵥ ones = (Fintype.card (NonSink V S) : ℝ) := by
    simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (dirichletLapMatrix G S *ᵥ ones) = (boundaryEdgeCount G S : ℝ) := by
    rw [dirichletLapMatrix_eq_diagonal_add_induce, Matrix.add_mulVec, dotProduct_add,
      lapMatrixReal_eq_lapMatrix]
    have hlap0 : (G.induce {v : V | v ∉ S}).lapMatrix ℝ *ᵥ ones = 0 :=
      (G.induce {v : V | v ∉ S}).lapMatrix_mulVec_one_eq_zero (R := ℝ)
    rw [hlap0, dotProduct_zero, add_zero, boundaryEdgeCount_def]
    simp [ones, dotProduct, Matrix.mulVec_diagonal]
  have hr := (isHermitian_dirichletLapMatrix G S).eigenvaluesInc_zero_le_rayleighQuotient hones_ne
  rw [Matrix.rayleighQuotient_def, hquad, hdot] at hr
  exact hr.trans_eq (avgSinkDegree_def G S).symm

/-- **Lemma 1 (sharpness of lower bound)**: for every sink set `S` with `#S < Fintype.card V`,
there exists a simple graph `G` on `V` such that `\xi^{(S)}(G) = \zeta^{(S)}(G)`. -/
theorem exists_eq_minSinkDegree {V : Type*} [Fintype V]
    (S : Finset V) [Nonempty (NonSink V S)] :
    ∃ G : SimpleGraph V, dirichletEigenvalue G S = (minSinkDegree G S : ℝ) := by
  classical
  have hmin0 : minSinkDegree (⊥ : SimpleGraph V) S = 0 := by
    rw [minSinkDegree_def]
    have hz0 : ∀ u : NonSink V S, sinkDegree (⊥ : SimpleGraph V) S u = 0 := fun u ↦ by
      simp [sinkDegree_def]
    simp_rw [hz0]
    exact Finset.inf'_const Finset.univ_nonempty 0
  have havg0 : avgSinkDegree (⊥ : SimpleGraph V) S = 0 := by
    simp [avgSinkDegree_def, boundaryEdgeCount_def, sinkDegree_def]
  refine ⟨⊥, le_antisymm ?_ (minSinkDegree_le_dirichletEigenvalue ⊥ S)⟩
  rw [hmin0, Nat.cast_zero, ← havg0]
  exact dirichletEigenvalue_le_avgSinkDegree ⊥ S

/-- **Lemma 1 (sharpness of upper bound)**: for every sink set `S` with `#S < Fintype.card V` and
every `θ ≤ #S`, there exists a simple graph `G` on `V` such that `\vartheta^{(S)}(G) = θ` and
`\xi^{(S)}(G) = \vartheta^{(S)}(G)`. -/
theorem exists_eq_avgSinkDegree {V : Type*} [Fintype V]
    (S : Finset V) [Nonempty (NonSink V S)] {θ : ℕ} (hθ : θ ≤ #S) :
    ∃ G : SimpleGraph V,
      avgSinkDegree G S = (θ : ℝ) ∧ dirichletEigenvalue G S = avgSinkDegree G S := by
  classical
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hθ
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ (u ∈ S₀ ∧ v ∉ S) ∨ (v ∈ S₀ ∧ u ∉ S)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> exact hu2 (hS₀_sub hu1)⟩ }
  have hz : ∀ u : NonSink V S, sinkDegree G S u = θ := by
    intro u
    rw [sinkDegree_eq_card_filter]
    have hfilt : (S.filter fun j ↦ G.Adj u.1 j) = S₀ := by
      ext j
      simp only [Finset.mem_filter, G]
      constructor
      · rintro ⟨_, ⟨hu1, _⟩ | ⟨hj, _⟩⟩
        · exact absurd (hS₀_sub hu1) u.2
        · exact hj
      · intro hj
        exact ⟨hS₀_sub hj, Or.inr ⟨hj, u.2⟩⟩
    rw [hfilt, hS₀_card]
  have havg : avgSinkDegree G S = (θ : ℝ) := by
    rw [avgSinkDegree_def, boundaryEdgeCount_def]
    simp_rw [hz]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := NonSink V S)).ne')]
  have hmin : minSinkDegree G S = θ := by
    rw [minSinkDegree_def]
    simp_rw [hz]
    exact Finset.inf'_const Finset.univ_nonempty θ
  refine ⟨G, havg, le_antisymm (dirichletEigenvalue_le_avgSinkDegree G S) ?_⟩
  rw [havg, ← hmin]
  exact minSinkDegree_le_dirichletEigenvalue G S

/-- **Lemma 1 (connectivity positive definiteness)**: if `G` is connected, `S` is nonempty, and
`#S < Fintype.card V`, then `L^{(S)}(G)` is positive definite and `\xi^{(S)}(G) > 0`. -/
theorem posDef_dirichletLapMatrix_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (dirichletLapMatrix G S).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_dirichletLapMatrix G S, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ x ⬝ᵥ (dirichletLapMatrix G S *ᵥ x) :=
    (posSemidef_dirichletLapMatrix G S).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn fun heq ↦ hx ?_
  have heq' : x ⬝ᵥ (dirichletLapMatrix G S *ᵥ x) = 0 := by simpa using heq.symm
  rw [dotProduct_dirichletLapMatrix_mulVec, lapMatrixReal_eq_lapMatrix] at heq'
  have hquad0 : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (extendByZero x) (extendByZero x) = 0 := by
    rw [Matrix.toLinearMap₂'_apply']
    exact heq'
  have hreach := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable
    (x := extendByZero x)).mp hquad0
  obtain ⟨s₀, hs₀⟩ := hS
  ext u
  have hr : G.Reachable u.1 s₀ := hconn u.1 s₀
  have hval := hreach u.1 s₀ hr
  simpa [extendByZero_of_notMem x u.2, extendByZero_of_mem x hs₀] using hval

theorem dirichletEigenvalue_pos_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty)
    [Nonempty (NonSink V S)] :
    0 < dirichletEigenvalue G S := by
  classical
  have hpd := posDef_dirichletLapMatrix_of_connected hconn hS
  rw [dirichletEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hpd.eigenvalues_pos _

end DeterministicSandwich

/-! ### 4. Adjacency-spectrum lower bound (Remark 2) -/

section AdjacencyLowerBound

/-- Principal submatrix of `G.adjMatrix ℝ` indexed by non-sink vertices (`A^{(S)}(G)`). -/
noncomputable def nonSinkAdjMatrix {V : Type*}
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    Matrix (NonSink V S) (NonSink V S) ℝ :=
  (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val

theorem isHermitian_nonSinkAdjMatrix {V : Type*}
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    (nonSinkAdjMatrix G S).IsHermitian :=
  (G.isHermitian_adjMatrix (R := ℝ)).submatrix Subtype.val

/-- Minimum total degree `d_{n,\min}^{(S)}(G) = \min_{u \notin S} d_G(u)` among non-sink
vertices. -/
noncomputable def minNonSinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] [Nonempty (NonSink V S)] : ℕ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty fun u : NonSink V S ↦ G.degree u.1

/-- Largest eigenvalue `\lambda_{\max}(A^{(S)}(G))` of the non-sink adjacency submatrix. -/
noncomputable def maxNonSinkAdjEigenvalue {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] [Nonempty (NonSink V S)] : ℝ := by
  classical
  exact (isHermitian_nonSinkAdjMatrix G S).eigenvaluesInc
    ⟨Fintype.card (NonSink V S) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- **Remark 2 (deterministic spectral-gap lower bound)**:
`d_{n,\min}^{(S)}(G) - \lambda_{\max}(A^{(S)}(G)) ≤ \xi^{(S)}(G)`. -/
theorem minNonSinkDegree_sub_maxAdjEigenvalue_le_dirichletEigenvalue {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    [Nonempty (NonSink V S)] :
    (minNonSinkDegree G S : ℝ) - maxNonSinkAdjEigenvalue G S ≤ dirichletEigenvalue G S := by
  classical
  rw [dirichletEigenvalue_def]
  refine le_eigenvaluesInc_zero_of_forall_le_dotProduct (isHermitian_dirichletLapMatrix G S) ?_
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hsplit : dirichletLapMatrix G S =
      Matrix.diagonal (fun u : NonSink V S ↦ (G.degree u.1 : ℝ)) - nonSinkAdjMatrix G S := by
    ext u v
    simp only [dirichletLapMatrix_apply, nonSinkAdjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.submatrix_apply]
    by_cases huv : u = v
    · subst huv
      rw [lapMatrixReal_apply_same, SimpleGraph.adjMatrix_apply]
      simp
    · have hval : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      rw [lapMatrixReal_apply_of_ne G hval, SimpleGraph.adjMatrix_apply]
      simp only [huv, ↓reduceIte, zero_sub]
      split_ifs <;> simp
  rw [hsplit, Matrix.sub_mulVec, dotProduct_sub, sub_mul]
  have hdiag : (minNonSinkDegree G S : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (Matrix.diagonal (fun u : NonSink V S ↦ (G.degree u.1 : ℝ)) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hd : (minNonSinkDegree G S : ℝ) ≤ (G.degree u.1 : ℝ) :=
      Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ u))
    have hsq : 0 ≤ x u * x u := mul_self_nonneg (x u)
    calc (minNonSinkDegree G S : ℝ) * (x u * x u)
        ≤ (G.degree u.1 : ℝ) * (x u * x u) := mul_le_mul_of_nonneg_right hd hsq
      _ = x u * ((G.degree u.1 : ℝ) * x u) := by ring
  have hadj : x ⬝ᵥ (nonSinkAdjMatrix G S *ᵥ x) ≤ maxNonSinkAdjEigenvalue G S * (x ⬝ᵥ x) := by
    have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hr := (isHermitian_nonSinkAdjMatrix G S).rayleighQuotient_le_eigenvaluesInc_last hx
    rw [Matrix.rayleighQuotient_def] at hr
    exact (div_le_iff₀ hpos).mp hr
  linarith

end AdjacencyLowerBound

end

end Papers.arxiv_2604_00624
