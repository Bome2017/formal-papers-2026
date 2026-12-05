module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PerronVector

/-!
# Exact Gap Identities for the Perron Mass on Independent Sets

This module formalizes Section 3 of Chen–Li–Li–Liu–Ning (`arXiv:2604.24077`) under standard Lean
axioms, establishing the `(S, Sᶜ)` block decomposition of the adjacency eigenvalue equation and
the two exact identities for the Perron-mass gap `1 / 2 - G.perronMass S` on independent sets `S`:

1. **Block decomposition**: restrictions `perronRestrictLeft` and `perronRestrictCompl`, the
   `(S, Sᶜ)`-incidence block `incidenceBlock`, the coupled block eigenvalue equations
   `adjSpectralRadius_smul_perronRestrictLeft` and `adjSpectralRadius_smul_perronRestrictCompl`,
   and the block quadratic-form splitting.
2. **Complement Rayleigh identity**: `theorem_identity` proves
   `1 / 2 - G.perronMass S = q / (4 * λ - 2 * q)` where `q = G.perronComplRayleigh S`.
3. **Minimum-eigenvalue lower bound and rigidity**: `corollary_minEigenvalue_gap` proves
   `μ / (4 * λ - 2 * μ) ≤ 1 / 2 - G.perronMass S` with equality iff `perronRestrictCompl G S` is
   a `μ`-eigenvector of `G.induce Sᶜ`.
4. **Complement edge-sum identity**: `theorem_sum_uv` proves
   `1 / 2 - G.perronMass S = (1 / λ) * G.perronComplEdgeSum S`.
-/

public section

namespace Papers.arxiv_2604_24077

open scoped Matrix
open SimpleGraph

/-! ### 1. Block Decomposition and Quadratic-Form Splitting -/

section BlockDecomposition

variable {V : Type*}

/-- Restriction of `G.perronVector` to a vertex subset `S : Set V`. -/
noncomputable def perronRestrictLeft [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : S → ℝ :=
  fun v ↦ G.perronVector v.1

/-- Definitional unfolding of `perronRestrictLeft`. -/
theorem perronRestrictLeft_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    perronRestrictLeft G S = fun v ↦ G.perronVector v.1 := by
  rfl

/-- Pointwise evaluation of `perronRestrictLeft`. -/
@[simp]
theorem perronRestrictLeft_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (v : S) :
    perronRestrictLeft G S v = G.perronVector v.1 := by
  rfl

/-- Restriction of `G.perronVector` to the complement `Sᶜ : Set V`. -/
noncomputable def perronRestrictCompl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : (Sᶜ : Set V) → ℝ :=
  fun v ↦ G.perronVector v.1

/-- Definitional unfolding of `perronRestrictCompl`. -/
theorem perronRestrictCompl_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) :
    perronRestrictCompl G S = fun v ↦ G.perronVector v.1 := by
  rfl

/-- Pointwise evaluation of `perronRestrictCompl`. -/
@[simp]
theorem perronRestrictCompl_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) (v : (Sᶜ : Set V)) :
    perronRestrictCompl G S v = G.perronVector v.1 := by
  rfl

/-- The `(S, Sᶜ)`-incidence matrix block of `G`, having `1` on cross-edges and `0` otherwise. -/
def incidenceBlock (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    Matrix S (Sᶜ : Set V) ℝ :=
  Matrix.of fun v u ↦ if G.Adj v.1 u.1 then (1 : ℝ) else 0

/-- Definitional unfolding of `incidenceBlock`. -/
theorem incidenceBlock_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    incidenceBlock G S = Matrix.of fun v u ↦ if G.Adj v.1 u.1 then (1 : ℝ) else 0 := by
  rfl

/-- Pointwise evaluation of `incidenceBlock`. -/
@[simp]
theorem incidenceBlock_apply (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (v : S) (u : (Sᶜ : Set V)) :
    incidenceBlock G S v u = if G.Adj v.1 u.1 then 1 else 0 := by
  rfl

private lemma sum_filter_mem_eq_sum_subtype [Fintype V] (T : Set V) [DecidablePred (· ∈ T)]
    [Fintype T] (f : V → ℝ) :
    ∑ v ∈ Finset.univ.filter (· ∈ T), f v = ∑ v : T, f v.1 := by
  refine (Finset.sum_bij (fun (v : T) _ ↦ v.1)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma sum_univ_split_compl [Fintype V] (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (f : V → ℝ) :
    ∑ v : V, f v = (∑ v : S, f v.1) + ∑ v : (Sᶜ : Set V), f v.1 := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) f).symm
  have h1 : ∑ v ∈ Finset.univ.filter (· ∈ S), f v = ∑ v : S, f v.1 :=
    sum_filter_mem_eq_sum_subtype S f
  have h2 : ∑ v ∈ Finset.univ.filter (· ∉ S), f v = ∑ v : (Sᶜ : Set V), f v.1 := by
    rw [← sum_filter_mem_eq_sum_subtype (Sᶜ : Set V) f]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp
  rw [hpart, h1, h2]

/-- First block eigenvalue equation for an independent set `S`:
`G.adjSpectralRadius • y = B *ᵥ z`. -/
theorem adjSpectralRadius_smul_perronRestrictLeft [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (Sᶜ : Set V)] :
    G.adjSpectralRadius • perronRestrictLeft G S =
      incidenceBlock G S *ᵥ perronRestrictCompl G S := by
  classical
  ext v
  have heig : G.adjSpectralRadius * G.perronVector v.1 =
      ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w := by
    have hv := congrFun hG.adjMatrix_mulVec_perronVector v.1
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hv.symm
  have hS0 : ∑ w ∈ Finset.univ.filter (· ∈ S), G.adjMatrix ℝ v.1 w * G.perronVector w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwS : w ∈ S := (Finset.mem_filter.mp hw).2
    have hnot : ¬ G.Adj v.1 w := by
      intro hadj
      exact hS v.2 hwS hadj.ne hadj
    simp [adjMatrix_apply, hnot]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
    (fun w ↦ G.adjMatrix ℝ v.1 w * G.perronVector w)).symm
  have hC : ∑ w ∈ Finset.univ.filter (· ∉ S), G.adjMatrix ℝ v.1 w * G.perronVector w =
      ∑ u : (Sᶜ : Set V), incidenceBlock G S v u * perronRestrictCompl G S u := by
    have hfilt : Finset.univ.filter (· ∉ S) = Finset.univ.filter (· ∈ (Sᶜ : Set V)) := by
      ext w; simp
    rw [hfilt, sum_filter_mem_eq_sum_subtype (Sᶜ : Set V)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [adjMatrix_apply]
  rw [Pi.smul_apply, smul_eq_mul, perronRestrictLeft_apply, heig, hpart, hS0, zero_add, hC]
  rfl

/-- Second block eigenvalue equation:
`G.adjSpectralRadius • z = Bᵀ *ᵥ y + (G.induce Sᶜ).adjMatrix ℝ *ᵥ z`. -/
theorem adjSpectralRadius_smul_perronRestrictCompl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} [Fintype S] [Fintype (Sᶜ : Set V)]
    [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    G.adjSpectralRadius • perronRestrictCompl G S =
      (incidenceBlock G S)ᵀ *ᵥ perronRestrictLeft G S +
        (G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S := by
  ext v
  have heig : G.adjSpectralRadius * G.perronVector v.1 =
      ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w := by
    have hv := congrFun hG.adjMatrix_mulVec_perronVector v.1
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hv.symm
  have h1 : ∑ u : S, G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 =
      ((incidenceBlock G S)ᵀ *ᵥ perronRestrictLeft G S) v := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceBlock_apply,
      perronRestrictLeft_apply, adjMatrix_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [G.adj_comm v.1 u.1]
  have h2 : ∑ u : (Sᶜ : Set V), G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 =
      ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S) v := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, induce_adj, perronRestrictCompl_apply]
  rw [Pi.smul_apply, smul_eq_mul, perronRestrictCompl_apply, heig, sum_univ_split_compl S,
    h1, h2, Pi.add_apply]

/-- Squared Euclidean norm of `perronRestrictLeft` equals `G.perronMass S`. -/
theorem perronRestrictLeft_dotProduct_self [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] :
    perronRestrictLeft G S ⬝ᵥ perronRestrictLeft G S = G.perronMass S := by
  classical
  rw [perronMass_def]
  calc perronRestrictLeft G S ⬝ᵥ perronRestrictLeft G S
      = ∑ v : S, G.perronVector v.1 ^ 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [sq]
    _ = ∑ v ∈ Finset.univ.filter (· ∈ S), G.perronVector v ^ 2 :=
        (sum_filter_mem_eq_sum_subtype S fun v ↦ G.perronVector v ^ 2).symm
    _ = _ := by rw [Finset.sum_filter]

/-- Squared Euclidean norm of `perronRestrictCompl` equals `G.perronMass Sᶜ`. -/
theorem perronRestrictCompl_dotProduct_self_eq_perronMass_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype (Sᶜ : Set V)] :
    perronRestrictCompl G S ⬝ᵥ perronRestrictCompl G S = G.perronMass Sᶜ := by
  classical
  rw [perronMass_def]
  calc perronRestrictCompl G S ⬝ᵥ perronRestrictCompl G S
      = ∑ v : (Sᶜ : Set V), G.perronVector v.1 ^ 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [sq]
    _ = ∑ v ∈ Finset.univ.filter (· ∈ (Sᶜ : Set V)), G.perronVector v ^ 2 :=
        (sum_filter_mem_eq_sum_subtype (Sᶜ : Set V) fun v ↦ G.perronVector v ^ 2).symm
    _ = _ := by
        rw [Finset.sum_filter]
        congr!

/-- For a connected graph `G`, the squared Euclidean norm of `perronRestrictCompl` equals
`1 - G.perronMass S`. -/
theorem perronRestrictCompl_dotProduct_self [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (S : Set V) [Fintype (Sᶜ : Set V)] :
    perronRestrictCompl G S ⬝ᵥ perronRestrictCompl G S = 1 - G.perronMass S := by
  rw [perronRestrictCompl_dotProduct_self_eq_perronMass_compl, hG.perronMass_compl S]

/-- For a connected graph `G` and independent set `S`,
`y ⬝ᵥ (B *ᵥ z) = G.adjSpectralRadius * G.perronMass S`. -/
theorem perronRestrictLeft_dotProduct_incidenceBlock_mulVec [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype S] [Fintype (Sᶜ : Set V)] :
    perronRestrictLeft G S ⬝ᵥ (incidenceBlock G S *ᵥ perronRestrictCompl G S) =
      G.adjSpectralRadius * G.perronMass S := by
  rw [← adjSpectralRadius_smul_perronRestrictLeft hG hS, dotProduct_smul, smul_eq_mul,
    perronRestrictLeft_dotProduct_self]

/-- Block quadratic-form splitting for the Perron vector on an independent set `S`:
`x ⬝ᵥ (A *ᵥ x) = 2 * (y ⬝ᵥ (B *ᵥ z)) + z ⬝ᵥ (A_{Sᶜ} *ᵥ z)`. -/
theorem perronVector_dotProduct_adjMatrix_mulVec_eq_block [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} (hS : G.IsIndepSet S) [Fintype S]
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector) =
      2 * (perronRestrictLeft G S ⬝ᵥ (incidenceBlock G S *ᵥ perronRestrictCompl G S)) +
        perronRestrictCompl G S ⬝ᵥ
          ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S) := by
  let y := perronRestrictLeft G S
  let z := perronRestrictCompl G S
  let B := incidenceBlock G S
  have hsplit : G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector) =
      (∑ v : S, y v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w) +
        ∑ v : (Sᶜ : Set V), z v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w := by
    simpa [dotProduct, Matrix.mulVec, y, z] using sum_univ_split_compl S
      fun v ↦ G.perronVector v * ∑ w : V, G.adjMatrix ℝ v w * G.perronVector w
  have hleft : ∑ v : S, y v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w =
      y ⬝ᵥ (B *ᵥ z) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hS0 : ∑ u : S, G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hnot : ¬ G.Adj v.1 u.1 := fun hadj ↦ hS v.2 u.2 hadj.ne hadj
      simp [adjMatrix_apply, hnot]
    have hC : ∑ u : (Sᶜ : Set V), G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 = (B *ᵥ z) v := by
      simp [Matrix.mulVec, dotProduct, adjMatrix_apply, B, z]
    rw [sum_univ_split_compl S, hS0, zero_add, hC]
  have hright : ∑ v : (Sᶜ : Set V), z v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w =
      z ⬝ᵥ (Bᵀ *ᵥ y) + z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) := by
    have hterm : ∀ v : (Sᶜ : Set V),
        z v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w =
          z v * (Bᵀ *ᵥ y) v + z v * ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) v := fun v ↦ by
      have hB : ∑ u : S, G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 = (Bᵀ *ᵥ y) v := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, y, incidenceBlock_apply,
          perronRestrictLeft_apply, adjMatrix_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [G.adj_comm v.1 u.1]
      have hA : ∑ u : (Sᶜ : Set V), G.adjMatrix ℝ v.1 u.1 * G.perronVector u.1 =
          ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) v := by
        simp [Matrix.mulVec, dotProduct, adjMatrix_apply, z]
      rw [sum_univ_split_compl S, hB, hA, mul_add]
    calc ∑ v : (Sᶜ : Set V), z v * ∑ w : V, G.adjMatrix ℝ v.1 w * G.perronVector w
        = ∑ v : (Sᶜ : Set V),
            (z v * (Bᵀ *ᵥ y) v + z v * ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) v) :=
          Finset.sum_congr rfl fun v _ ↦ hterm v
      _ = z ⬝ᵥ (Bᵀ *ᵥ y) + z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) := by
          rw [Finset.sum_add_distrib]
          rfl
  have hsymm : z ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ z) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm z (y ᵥ* B), Matrix.dotProduct_mulVec]
  rw [hsplit, hleft, hright, hsymm]
  ring

private lemma dotProduct_compl_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} (hne : (Sᶜ : Set V).Nonempty) [Fintype (Sᶜ : Set V)] :
    0 < perronRestrictCompl G S ⬝ᵥ perronRestrictCompl G S := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hsq : 0 < G.perronVector v₀ * G.perronVector v₀ :=
    mul_pos (hG.perronVector_pos v₀) (hG.perronVector_pos v₀)
  exact lt_of_lt_of_le hsq (Finset.single_le_sum
    (fun w _ ↦ mul_self_nonneg (G.perronVector w.1)) (Finset.mem_univ (⟨v₀, hv₀⟩ : (Sᶜ : Set V))))

/-- Complement quadratic-form evaluation:
`z ⬝ᵥ (A_{Sᶜ} *ᵥ z) = G.perronComplRayleigh S * (1 - G.perronMass S)`. -/
theorem perronRestrictCompl_dotProduct_induce_adjMatrix_mulVec [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    perronRestrictCompl G S ⬝ᵥ
        ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S) =
      G.perronComplRayleigh S * (1 - G.perronMass S) := by
  let z := perronRestrictCompl G S
  have hz_pos : 0 < z ⬝ᵥ z :=
    dotProduct_compl_pos hG (hG.compl_nonempty_of_isIndepSet_of_nontrivial hS)
  have hR : G.perronComplRayleigh S =
      (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z)) / (z ⬝ᵥ z) := by
    rw [G.perronComplRayleigh_eq_div S]
    dsimp only
    simp only [z, perronRestrictCompl_def]
  have hmul := (div_mul_cancel₀ (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z))
    hz_pos.ne').symm
  rw [← hR, perronRestrictCompl_dotProduct_self hG S] at hmul
  exact hmul

/-- Spectral-radius identity from the block quadratic form:
`λ = 2 * λ * G.perronMass S + G.perronComplRayleigh S * (1 - G.perronMass S)`. -/
theorem adjSpectralRadius_eq_two_mul_perronMass_add_complRayleigh [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {S : Set V}
    (hS : G.IsIndepSet S) :
    G.adjSpectralRadius =
      2 * G.adjSpectralRadius * G.perronMass S +
        G.perronComplRayleigh S * (1 - G.perronMass S) := by
  classical
  calc G.adjSpectralRadius
      = G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector) := by
        rw [hG.adjMatrix_mulVec_perronVector, dotProduct_smul, smul_eq_mul,
          hG.perronVector_dotProduct_self, mul_one]
    _ = 2 * (perronRestrictLeft G S ⬝ᵥ (incidenceBlock G S *ᵥ perronRestrictCompl G S)) +
          perronRestrictCompl G S ⬝ᵥ
            ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S) :=
        perronVector_dotProduct_adjMatrix_mulVec_eq_block hS
    _ = 2 * (G.adjSpectralRadius * G.perronMass S) +
          G.perronComplRayleigh S * (1 - G.perronMass S) := by
        rw [perronRestrictLeft_dotProduct_incidenceBlock_mulVec hG hS,
          perronRestrictCompl_dotProduct_induce_adjMatrix_mulVec hG hS]
    _ = 2 * G.adjSpectralRadius * G.perronMass S +
          G.perronComplRayleigh S * (1 - G.perronMass S) := by
        ring

end BlockDecomposition

/-! ### 2. Complement Rayleigh Gap Identity and Minimum-Eigenvalue Rigidity -/

section RayleighAndMinEigenvalue

/-- Exact Perron-mass gap identity in terms of the complement Rayleigh quotient:
`1 / 2 - G.perronMass S = q / (4 * λ - 2 * q)`. -/
theorem theorem_identity {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    1 / 2 - G.perronMass S =
      G.perronComplRayleigh S / (4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S) := by
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hq_le : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hden_pos : 0 < 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S := by linarith
  have hquad := adjSpectralRadius_eq_two_mul_perronMass_add_complRayleigh hG hS
  field_simp [hden_pos.ne']
  linarith

private lemma gapQuotient_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun r ↦ r / (4 * lam - 2 * r)) (Set.Iic lam) := by
  intro a ha b hb hab
  have ha_pos : 0 < 4 * lam - 2 * a := by linarith [Set.mem_Iic.mp ha]
  have hb_pos : 0 < 4 * lam - 2 * b := by linarith [Set.mem_Iic.mp hb]
  exact (div_lt_div_iff₀ ha_pos hb_pos).mpr (by nlinarith)

/-- Minimum-eigenvalue lower bound on the half-mass gap and eigenvector rigidity characterization:
`μ / (4 * λ - 2 * μ) ≤ 1 / 2 - G.perronMass S`, with equality iff the restricted Perron vector
on `Sᶜ` is a `μ`-eigenvector of `G.induce Sᶜ`. -/
theorem corollary_minEigenvalue_gap {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    let μ := ((G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)).minEigenvalue
    μ / (4 * G.adjSpectralRadius - 2 * μ) ≤ 1 / 2 - G.perronMass S ∧
      (1 / 2 - G.perronMass S = μ / (4 * G.adjSpectralRadius - 2 * μ) ↔
        (G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ perronRestrictCompl G S =
          μ • perronRestrictCompl G S) := by
  intro μ
  let z := perronRestrictCompl G S
  let f : ℝ → ℝ := fun r ↦ r / (4 * G.adjSpectralRadius - 2 * r)
  have hSymm := (G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)
  have hz_pos : 0 < z ⬝ᵥ z :=
    dotProduct_compl_pos hG (hG.compl_nonempty_of_isIndepSet_of_nontrivial hS)
  have hR_div : G.perronComplRayleigh S =
      (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z)) / (z ⬝ᵥ z) := by
    rw [G.perronComplRayleigh_eq_div S]
    dsimp only
    simp only [z, perronRestrictCompl_def]
  have hμ_le_q : μ ≤ G.perronComplRayleigh S := by
    rw [hR_div]
    exact (le_div_iff₀ hz_pos).mpr (hSymm.minEigenvalue_mul_dotProduct_le z)
  have hq_le_lam : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hμ_mem : μ ∈ Set.Iic G.adjSpectralRadius := hμ_le_q.trans hq_le_lam
  have hq_mem : G.perronComplRayleigh S ∈ Set.Iic G.adjSpectralRadius := hq_le_lam
  have hf_mono : StrictMonoOn f (Set.Iic G.adjSpectralRadius) :=
    gapQuotient_strictMonoOn hG.adjSpectralRadius_pos_of_nontrivial
  have hgap : 1 / 2 - G.perronMass S = f (G.perronComplRayleigh S) := theorem_identity hG hS
  refine ⟨?_, ?_⟩
  · rw [hgap]
    exact hf_mono.monotoneOn hμ_mem hq_mem hμ_le_q
  · rw [hgap]
    have hiff_q : f (G.perronComplRayleigh S) = f μ ↔ G.perronComplRayleigh S = μ :=
      hf_mono.injOn.eq_iff hq_mem hμ_mem
    refine hiff_q.trans ?_
    rw [hR_div, div_eq_iff hz_pos.ne']
    constructor
    · intro hdot
      exact hSymm.mulVec_eq_minEigenvalue_smul_of_rayleigh_eq hdot
    · intro heig
      rw [heig, dotProduct_smul, smul_eq_mul]

end RayleighAndMinEigenvalue

/-! ### 3. Complement Edge-Sum Identity -/

section EdgeSumIdentity

/-- Exact Perron-mass gap identity in terms of the complement edge sum:
`1 / 2 - G.perronMass S = (1 / G.adjSpectralRadius) * G.perronComplEdgeSum S`. -/
theorem theorem_sum_uv {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    1 / 2 - G.perronMass S = (1 / G.adjSpectralRadius) * G.perronComplEdgeSum S := by
  classical
  let w : V → V → ℝ := fun u v ↦ G.perronVector u * G.perronVector v
  let wSym : Sym2 V → ℝ := Sym2.lift ⟨w, fun _ _ ↦ mul_comm _ _⟩
  let s : Finset V := Finset.univ.filter (· ∈ S)
  let pCross : Sym2 V → Prop := Sym2.lift ⟨fun u v ↦ u ∈ S ∨ v ∈ S, fun _ _ ↦ propext or_comm⟩
  let crossEdges : Finset (Sym2 V) := G.edgeFinset.filter pCross
  let complEdges : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ¬ pCross e)
  have hσ_eq : G.perronMass S = ∑ u ∈ s, G.perronVector u ^ 2 := by
    rw [perronMass_def]
    have hcongr : (∑ v : V, if v ∈ S then G.perronVector v ^ 2 else 0) =
        ∑ v : V, if v ∈ s then G.perronVector v ^ 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by simp [s]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
  have hcross_eq : G.adjSpectralRadius * G.perronMass S = ∑ e ∈ crossEdges, wSym e := by
    have hleft : G.adjSpectralRadius * G.perronMass S =
        ∑ p ∈ s.sigma (fun u ↦ G.neighborFinset u), G.perronVector p.1 * G.perronVector p.2 := by
      calc G.adjSpectralRadius * G.perronMass S
          = ∑ u ∈ s, G.perronVector u * (G.adjSpectralRadius * G.perronVector u) := by
            rw [hσ_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ring
        _ = ∑ u ∈ s, G.perronVector u * ∑ v ∈ G.neighborFinset u, G.perronVector v := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hG.perronVector_neighbor_sum u]
        _ = ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, G.perronVector u * G.perronVector v := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
        _ = ∑ p ∈ s.sigma (fun u ↦ G.neighborFinset u),
              G.perronVector p.1 * G.perronVector p.2 :=
            Finset.sum_sigma' s (fun u ↦ G.neighborFinset u) fun u v ↦
              G.perronVector u * G.perronVector v
    rw [hleft]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      have huS : p.1 ∈ S := (Finset.mem_filter.mp hp1).2
      have hadj : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp hp2
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, Or.inl huS⟩
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      obtain ⟨hu₁, hv₁⟩ := Finset.mem_sigma.mp h₁
      obtain ⟨hu₂, hv₂⟩ := Finset.mem_sigma.mp h₂
      have hu₁S : u₁ ∈ S := (Finset.mem_filter.mp hu₁).2
      have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂).2
      have hadj₁ : G.Adj u₁ v₁ := (G.mem_neighborFinset u₁ v₁).mp hv₁
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hadj₁ (hS hu₁S hu₂S hadj₁.ne)
    · intro e he
      obtain ⟨heG, heC⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        rcases heC with ha | hb
        · refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
              (G.mem_neighborFinset a b).mpr hadj⟩, rfl⟩
        · refine ⟨⟨b, a⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
              (G.mem_neighborFinset b a).mpr hadj.symm⟩, Sym2.eq_swap⟩
  have hcompl_eq : ∑ e ∈ complEdges, wSym e = G.perronComplEdgeSum S := by
    rw [G.perronComplEdgeSum_eq_sum_edgeFinset S]
    refine (Finset.sum_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := (G.induce (Sᶜ : Set V)).mem_edgeFinset.mp he
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, ?_⟩
        intro hor
        rcases hor with ha | hb
        · exact a.2 ha
        · exact b.2 hb
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heG, heNC⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        have hnot : ¬ (a ∈ S ∨ b ∈ S) := heNC
        have ha : a ∈ (Sᶜ : Set V) := fun h ↦ hnot (Or.inl h)
        have hb : b ∈ (Sᶜ : Set V) := fun h ↦ hnot (Or.inr h)
        refine ⟨s((⟨a, ha⟩ : (Sᶜ : Set V)), (⟨b, hb⟩ : (Sᶜ : Set V))),
          (G.induce (Sᶜ : Set V)).mem_edgeFinset.mpr hadj, rfl⟩
    · intro e _
      induction e using Sym2.ind with
      | _ a b => rfl
  have hdart_eq : G.adjSpectralRadius = 2 * ∑ e ∈ G.edgeFinset, wSym e := by
    have hlam : G.adjSpectralRadius = G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector) := by
      rw [hG.adjMatrix_mulVec_perronVector, dotProduct_smul, smul_eq_mul,
        hG.perronVector_dotProduct_self, mul_one]
    have hdart : G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector) =
        ∑ d : G.Dart, G.perronVector d.fst * G.perronVector d.snd := by
      calc G.perronVector ⬝ᵥ (G.adjMatrix ℝ *ᵥ G.perronVector)
          = ∑ u : V, ∑ v ∈ G.neighborFinset u, G.perronVector u * G.perronVector v := by
            simp only [dotProduct, adjMatrix_mulVec_apply, Finset.mul_sum]
        _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
              G.perronVector p.1 * G.perronVector p.2 := by
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [neighborFinset_eq_filter, Finset.sum_filter]
        _ = ∑ d : G.Dart, G.perronVector d.fst * G.perronVector d.snd := by
            refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
              (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun d _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
              (fun _ _ ↦ rfl)).symm
    rw [hlam, hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
      (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      let d : G.Dart := ⟨(a, b), mem_edgeFinset.mp he⟩
      have hfib : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
        ext d'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact G.dart_edge_eq_iff d' d
      rw [hfib, Finset.sum_pair d.symm_ne.symm]
      have hsym : d.symm.fst = b ∧ d.symm.snd = a := ⟨rfl, rfl⟩
      simp only [d, hsym, wSym, w, Sym2.lift_mk]
      ring
  have hpart_edge : ∑ e ∈ G.edgeFinset, wSym e =
      (∑ e ∈ crossEdges, wSym e) + ∑ e ∈ complEdges, wSym e :=
    (Finset.sum_filter_add_sum_filter_not G.edgeFinset pCross wSym).symm
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hmain : G.adjSpectralRadius =
      2 * G.adjSpectralRadius * G.perronMass S + 2 * G.perronComplEdgeSum S := by
    calc G.adjSpectralRadius
        = 2 * ∑ e ∈ G.edgeFinset, wSym e := hdart_eq
      _ = 2 * ((∑ e ∈ crossEdges, wSym e) + ∑ e ∈ complEdges, wSym e) := by rw [hpart_edge]
      _ = 2 * (G.adjSpectralRadius * G.perronMass S + G.perronComplEdgeSum S) := by
          rw [← hcross_eq, hcompl_eq]
      _ = 2 * G.adjSpectralRadius * G.perronMass S + 2 * G.perronComplEdgeSum S := by ring
  field_simp [hlam_pos.ne']
  linarith

end EdgeSumIdentity

end Papers.arxiv_2604_24077
