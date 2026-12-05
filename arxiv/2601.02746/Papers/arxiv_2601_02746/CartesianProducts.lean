module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2601_02746.Defs

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cartesian Products with `K_2`, Cycle Spectra, and the ACK Conjecture

Formalization of Section 5 (`sec:graphopertn`, lines 1095–1240) of Akansha–Sivakumar
(`arXiv:2601.02746v1`), inside `namespace Papers.arxiv_2601_02746` under standard Lean axioms.
See `Papers/arxiv_2601_02746/README.md` (`## Formalization Notes`) for notes on Remark 5.2.

## Main declarations

- **Decomposition & Theorem 8 (`thm:concart`)**: `prodFinTwoEquivSum`,
  `reindex_adjMatrix_boxProd_completeGraph_fin_two`,
  `eigenspaceZeroBoxProdCompleteGraphFinTwoEquiv`, `adjNullity_boxProd_completeGraph_fin_two`,
  `hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_one_simple`.
- **Remark 5.1 & 5.2**: `hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_neg_one_simple`,
  `ediam_boxProd`, `diam_boxProd_completeGraph_fin_two_le_three_iff`,
  `charpoly_adjMatrix_cycleGraph_real`, `spectrumMultiset_cycleGraph`, `cycleGraph_nine_erratum`,
  `hasAckRowSpaceVec_of_isRegularOfDegree`,
  `hasAckRowSpaceVec_boxProd_completeGraph_fin_two_cycleGraph`.
- **Example 5.1 & Corollary 5.1**: `ex51Graph`,
  `hasAckRowSpaceVec_boxProd_completeGraph_fin_two_ex51Graph`,
  `isNutGraph_and_hasAck_boxProd_completeGraph_fin_two`,
  `boxProd_completeGraph_fin_two_three_witness`.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Block Structure, Kernel Decomposition, and Diameter of `K_2 □ H` -/

/-- Canonical equivalence identifying `Fin 2 × V` with `V ⊕ V`. -/
def prodFinTwoEquivSum (V : Type*) : Fin 2 × V ≃ V ⊕ V where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun s := match s with | .inl v => (0, v) | .inr v => (1, v)
  left_inv p := by rcases p with ⟨a, v⟩; fin_cases a <;> rfl
  right_inv s := by rcases s with v | v <;> rfl

/-- Definitional expansion of `prodFinTwoEquivSum`. -/
theorem prodFinTwoEquivSum_def (V : Type*) :
    prodFinTwoEquivSum V =
      { toFun := fun p ↦ if p.1 = 0 then .inl p.2 else .inr p.2
        invFun := fun s ↦ match s with | .inl v => (0, v) | .inr v => (1, v)
        left_inv := fun p ↦ by rcases p with ⟨a, v⟩; fin_cases a <;> rfl
        right_inv := fun s ↦ by rcases s with v | v <;> rfl } := by rfl

@[simp] theorem prodFinTwoEquivSum_zero (V : Type*) (v : V) :
    prodFinTwoEquivSum V (0, v) = .inl v := by rw [prodFinTwoEquivSum_def]; rfl

@[simp] theorem prodFinTwoEquivSum_one (V : Type*) (v : V) :
    prodFinTwoEquivSum V (1, v) = .inr v := by rw [prodFinTwoEquivSum_def]; rfl

@[simp] theorem prodFinTwoEquivSum_symm_inl (V : Type*) (v : V) :
    (prodFinTwoEquivSum V).symm (.inl v) = (0, v) := by rw [prodFinTwoEquivSum_def]; rfl

@[simp] theorem prodFinTwoEquivSum_symm_inr (V : Type*) (v : V) :
    (prodFinTwoEquivSum V).symm (.inr v) = (1, v) := by rw [prodFinTwoEquivSum_def]; rfl

/-- Block form `fromBlocks (H.adjMatrix ℝ) 1 1 (H.adjMatrix ℝ)` of `K_2 □ H`. -/
theorem reindex_adjMatrix_boxProd_completeGraph_fin_two {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Matrix.reindex (prodFinTwoEquivSum V) (prodFinTwoEquivSum V)
        ((completeGraph (Fin 2) □ H).adjMatrix ℝ) =
      Matrix.fromBlocks (H.adjMatrix ℝ) 1 1 (H.adjMatrix ℝ) := by
  ext (u | u) (v | v) <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply, Matrix.one_apply]

private lemma boxProd_completeGraph_fin_two_adjMatrix_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (y : Fin 2 × V → ℝ) (u : V) :
    ((completeGraph (Fin 2) □ H).adjMatrix ℝ *ᵥ y) (0, u) =
        (H.adjMatrix ℝ *ᵥ (fun v ↦ y (0, v))) u + y (1, u) ∧
      ((completeGraph (Fin 2) □ H).adjMatrix ℝ *ᵥ y) (1, u) =
        (H.adjMatrix ℝ *ᵥ (fun v ↦ y (1, v))) u + y (0, u) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, adjMatrix_apply,
    boxProd_adj, top_adj, ite_mul, one_mul, zero_mul, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  exact ⟨by simp, by rw [add_comm]; simp⟩

/-- Characterization of `y ∈ (completeGraph (Fin 2) □ H).eigenspace 0` via sum and
difference vectors in `H.eigenspace (-1)` and `H.eigenspace 1`. -/
theorem mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (y : Fin 2 × V → ℝ) :
    y ∈ (completeGraph (Fin 2) □ H).eigenspace 0 ↔
      (fun u ↦ y (0, u) + y (1, u)) ∈ H.eigenspace (-1) ∧
        (fun u ↦ y (0, u) - y (1, u)) ∈ H.eigenspace 1 := by
  let y₀ : V → ℝ := fun u ↦ y (0, u); let y₁ : V → ℝ := fun u ↦ y (1, u)
  simp only [mem_eigenspace_iff, zero_smul, neg_one_smul, one_smul]
  have hmul : (completeGraph (Fin 2) □ H).adjMatrix ℝ *ᵥ y = 0 ↔
      H.adjMatrix ℝ *ᵥ y₀ + y₁ = 0 ∧ H.adjMatrix ℝ *ᵥ y₁ + y₀ = 0 := by
    let hm := boxProd_completeGraph_fin_two_adjMatrix_mulVec H y
    refine ⟨fun hy ↦ ⟨funext fun u ↦ ?_, funext fun u ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    · simpa [y₀, y₁, (hm u).1] using congrFun hy (0, u)
    · simpa [y₀, y₁, (hm u).2] using congrFun hy (1, u)
    · ext ⟨a, u⟩; rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
      · simpa [y₀, y₁, (hm u).1] using congrFun h0 u
      · simpa [y₀, y₁, (hm u).2] using congrFun h1 u
  rw [hmul]
  change (H.adjMatrix ℝ *ᵥ y₀ + y₁ = 0 ∧ H.adjMatrix ℝ *ᵥ y₁ + y₀ = 0) ↔
    (H.adjMatrix ℝ *ᵥ (y₀ + y₁) = -(y₀ + y₁) ∧ H.adjMatrix ℝ *ᵥ (y₀ - y₁) = y₀ - y₁)
  rw [mulVec_add, mulVec_sub]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨funext fun u ↦ ?_, funext fun u ↦ ?_⟩,
    fun ⟨hp, hq⟩ ↦ ⟨funext fun u ↦ ?_, funext fun u ↦ ?_⟩⟩ <;>
    [have := congrFun h0 u; have := congrFun h0 u; have := congrFun hp u; have := congrFun hp u] <;>
    [have := congrFun h1 u; have := congrFun h1 u; have := congrFun hq u; have := congrFun hq u] <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at * <;> linarith

/-- Linear equivalence between `(completeGraph (Fin 2) □ H).eigenspace 0` and
`H.eigenspace (-1) × H.eigenspace 1`. -/
noncomputable def eigenspaceZeroBoxProdCompleteGraphFinTwoEquiv {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (completeGraph (Fin 2) □ H).eigenspace 0 ≃ₗ[ℝ] H.eigenspace (-1) × H.eigenspace 1 where
  toFun y :=
    (⟨fun u ↦ y.1 (0, u) + y.1 (1, u),
        ((mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff H y.1).mp y.2).1⟩,
     ⟨fun u ↦ y.1 (0, u) - y.1 (1, u),
        ((mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff H y.1).mp y.2).2⟩)
  invFun pq :=
    ⟨fun (a, u) ↦ if a = 0 then (pq.1.1 u + pq.2.1 u) / 2 else (pq.1.1 u - pq.2.1 u) / 2, by
      rw [mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff]
      simp [show (fun u ↦ (pq.1.1 u + pq.2.1 u) / 2 + (pq.1.1 u - pq.2.1 u) / 2) = pq.1.1 by
        ext u; ring, show (fun u ↦ (pq.1.1 u + pq.2.1 u) / 2 - (pq.1.1 u - pq.2.1 u) / 2) =
        pq.2.1 by ext u; ring]⟩
  map_add' _ _ := by ext u <;> simp <;> ring
  map_smul' _ _ := by ext u <;> simp <;> ring
  left_inv y := by ext ⟨a, u⟩; fin_cases a <;> simp
  right_inv pq := by ext u <;> simp <;> ring

/-- Exact nullity formula for `completeGraph (Fin 2) □ H`. -/
theorem adjNullity_boxProd_completeGraph_fin_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (completeGraph (Fin 2) □ H).adjNullity =
      H.eigenvalueMultiplicity (-1) + H.eigenvalueMultiplicity 1 := by
  have heq : LinearMap.ker ((completeGraph (Fin 2) □ H).adjMatrix ℝ).mulVecLin =
      (completeGraph (Fin 2) □ H).eigenspace 0 := by ext y; simp [mem_eigenspace_iff]
  rw [adjNullity_eq_finrank_ker, heq, (eigenspaceZeroBoxProdCompleteGraphFinTwoEquiv H).finrank_eq,
    Module.finrank_prod, finrank_eigenspace_eq_eigenvalueMultiplicity,
    finrank_eigenspace_eq_eigenvalueMultiplicity]

/-- `θ ∉ H.spectrumMultiset` iff `H.eigenspace θ = ⊥`. -/
theorem notMem_spectrumMultiset_iff_eigenspace_eq_bot {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (θ : ℝ) :
    θ ∉ H.spectrumMultiset ↔ H.eigenspace θ = ⊥ := by
  rw [mem_spectrumMultiset_iff_exists_eigenvector, Submodule.eq_bot_iff]; push Not
  exact ⟨fun h v hv ↦ by_contra fun hne ↦ h v hne hv, fun h v hne hv ↦ hne (h v hv)⟩

/-! ### 2. Theorem 8 (`thm:concart`) and Remark 5.1 -/

/-- Under the hypotheses of Theorem 8, `completeGraph (Fin 2) □ H` has adjacency nullity `1`. -/
theorem adjNullity_boxProd_completeGraph_fin_two_of_one_simple {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h1 : H.eigenvalueMultiplicity 1 = 1) (hneg1 : (-1 : ℝ) ∉ H.spectrumMultiset) :
    (completeGraph (Fin 2) □ H).adjNullity = 1 := by
  have hneg_mult : H.eigenvalueMultiplicity (-1) = 0 := by
    by_contra hne
    exact hneg1 ((H.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity (-1)).mpr
      (Nat.pos_of_ne_zero hne))
  rw [adjNullity_boxProd_completeGraph_fin_two, hneg_mult, h1, zero_add]

/-- **Theorem 8 (`thm:concart`)**: if `1` is a simple eigenvalue of `H.adjMatrix ℝ` and `-1` is
not an eigenvalue, then `completeGraph (Fin 2) □ H` satisfies `HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_one_simple {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h1 : H.eigenvalueMultiplicity 1 = 1) (hneg1 : (-1 : ℝ) ∉ H.spectrumMultiset) :
    (completeGraph (Fin 2) □ H).HasAckRowSpaceVec := by
  have hfin1 : Module.finrank ℝ (H.eigenspace 1) = 1 := by
    rwa [finrank_eigenspace_eq_eigenvalueMultiplicity]
  have hneV : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Module.finrank ℝ (H.eigenspace 1) = 0 := Module.finrank_zero_of_subsingleton; omega
  obtain ⟨u₀⟩ := hneV
  let G := completeGraph (Fin 2) □ H; let S : Finset (Fin 2 × V) := {(0, u₀), (1, u₀)}
  have hbot : H.eigenspace (-1) = ⊥ :=
    (notMem_spectrumMultiset_iff_eigenspace_eq_bot H (-1)).mp hneg1
  have hmem : charVec S ∈ G.adjRowSpace := by
    rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]; intro y hy
    have hy0 : y ∈ G.eigenspace 0 := (G.mem_eigenspace_iff 0 y).mpr (by simpa using hy)
    have hsum := ((mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff H y).mp hy0).1
    rw [hbot, Submodule.mem_bot] at hsum; rw [charVec_dotProduct]
    change ∑ p ∈ {(0, u₀), (1, u₀)}, y p = 0
    rw [Finset.sum_pair (fun h ↦ Fin.zero_ne_one (congrArg Prod.fst h))]
    simpa using congrFun hsum u₀
  have hnot_row : ∀ p : Fin 2 × V, charVec S ≠ G.adjMatrix ℝ p := by
    rintro ⟨a, u⟩ hp
    have h0 : G.Adj (a, u) (0, u₀) := by
      have h := congrFun hp (0, u₀)
      by_contra hna; simp [S, charVec_apply, adjMatrix_apply, hna] at h
    have h1 : G.Adj (a, u) (1, u₀) := by
      have h := congrFun hp (1, u₀)
      by_contra hna; simp [S, charVec_apply, adjMatrix_apply, hna] at h
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
      simp only [G, boxProd_adj, top_adj] at h0 h1
    · rcases h1 with ⟨-, hu⟩ | ⟨-, h01⟩; · simp [hu] at h0
      · exact Fin.zero_ne_one h01
    · rcases h0 with ⟨-, hu⟩ | ⟨-, h10⟩; · simp [hu] at h1
      · exact Fin.zero_ne_one.symm h10
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  exact ⟨charVec S, (charVec_ne_zero_iff S).mpr ⟨(0, u₀), by simp [S]⟩,
    charVec_zero_or_one S, hmem, fun ⟨p, hp⟩ ↦ hnot_row p hp.symm⟩

/-- Under the swapped hypotheses of Remark 5.1, `completeGraph (Fin 2) □ H` has nullity `1`. -/
theorem adjNullity_boxProd_completeGraph_fin_two_of_neg_one_simple {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hneg1 : H.eigenvalueMultiplicity (-1) = 1) (h1 : (1 : ℝ) ∉ H.spectrumMultiset) :
    (completeGraph (Fin 2) □ H).adjNullity = 1 := by
  have h1_mult : H.eigenvalueMultiplicity 1 = 0 := by
    by_contra hne
    exact h1 ((H.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity 1).mpr
      (Nat.pos_of_ne_zero hne))
  rw [adjNullity_boxProd_completeGraph_fin_two, hneg1, h1_mult, add_zero]

/-- **Remark 5.1 (swapped eigenvalues)**: if `-1` is a simple eigenvalue of `H.adjMatrix ℝ` and
`1` is not an eigenvalue, then `completeGraph (Fin 2) □ H` satisfies `HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_neg_one_simple {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hneg1 : H.eigenvalueMultiplicity (-1) = 1) (h1 : (1 : ℝ) ∉ H.spectrumMultiset) :
    (completeGraph (Fin 2) □ H).HasAckRowSpaceVec := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (H.mem_spectrumMultiset_iff_exists_eigenvector (-1)).mp
    ((H.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity (-1)).mpr (by omega))
  have hv_mul : H.adjMatrix ℝ *ᵥ v = (-1 : ℝ) • v := (H.mem_eigenspace_iff (-1) v).mp hv_eig
  have hedge : ∃ u₀ w₀ : V, H.Adj u₀ w₀ := by
    by_contra hnone; push Not at hnone
    have hzero : H.adjMatrix ℝ = 0 := by ext a b; simp [adjMatrix_apply, hnone a b]
    rw [hzero, zero_mulVec, neg_one_smul, eq_comm, neg_eq_zero] at hv_mul; exact hv_ne hv_mul
  obtain ⟨u₀, w₀, hu₀w₀⟩ := hedge
  let G := completeGraph (Fin 2) □ H
  let f : V ↪ Fin 2 × V := ⟨fun w ↦ (0, w), fun _ _ h ↦ congrArg Prod.snd h⟩
  let T : Finset (Fin 2 × V) := (insert u₀ (H.neighborFinset u₀)).map f
  have hT_card : 2 ≤ T.card := by
    simpa [T, Finset.card_insert_of_notMem (H.notMem_neighborFinset_self u₀)] using
      Nat.succ_le_succ (Finset.card_pos.mpr ⟨w₀, (H.mem_neighborFinset u₀ w₀).mpr hu₀w₀⟩)
  have hbot1 : H.eigenspace 1 = ⊥ := (notMem_spectrumMultiset_iff_eigenspace_eq_bot H 1).mp h1
  have hmem : charVec T ∈ G.adjRowSpace := by
    rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]; intro y hy
    have hy0 : y ∈ G.eigenspace 0 := (G.mem_eigenspace_iff 0 y).mpr (by simpa using hy)
    have hdiff := ((mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff H y).mp hy0).2
    rw [hbot1, Submodule.mem_bot] at hdiff
    have hy_eq : y (1, u₀) = y (0, u₀) := (sub_eq_zero.mp (congrFun hdiff u₀)).symm
    have hy_row0 := (boxProd_completeGraph_fin_two_adjMatrix_mulVec H y u₀).1.symm.trans
      (congrFun hy (0, u₀))
    rw [adjMatrix_mulVec_apply, hy_eq] at hy_row0
    rw [charVec_dotProduct, Finset.sum_map, Finset.sum_insert (H.notMem_neighborFinset_self u₀)]
    change y (0, u₀) + ∑ x ∈ H.neighborFinset u₀, y (0, x) = 0; rw [add_comm]; exact hy_row0
  have hnot_row : ∀ p : Fin 2 × V, charVec T ≠ G.adjMatrix ℝ p := by
    rintro ⟨a, u⟩ hp
    have hadj_iff : ∀ q : Fin 2 × V, q ∈ T ↔ G.Adj (a, u) q := fun q ↦ by
      have hq := congrFun hp q; simp only [charVec_apply, adjMatrix_apply] at hq
      split_ifs at hq with hq1 hq2 hq2 <;> simp_all
    have hfst : ∀ q ∈ T, q.1 = 0 := fun q hq ↦ by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hq; rfl
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · exact Fin.zero_ne_one.symm (hfst _ ((hadj_iff (1, u)).mpr (by simp [G, boxProd_adj])))
    · have hle1 : T.card ≤ 1 := Finset.card_le_one.mpr fun ⟨b₁, w₁⟩ h₁ ⟨b₂, w₂⟩ h₂ ↦ by
        have hb₁ := (hadj_iff (b₁, w₁)).mp h₁; have hb₂ := (hadj_iff (b₂, w₂)).mp h₂
        have h0₁ := hfst _ h₁; have h0₂ := hfst _ h₂; dsimp only at h0₁ h0₂
        subst h0₁ h0₂; simp only [G, boxProd_adj, top_adj] at hb₁ hb₂
        rcases hb₁ with ⟨-, rfl⟩ | ⟨-, h⟩; swap; · exact False.elim (Fin.zero_ne_one.symm h)
        rcases hb₂ with ⟨-, rfl⟩ | ⟨-, h'⟩; swap; · exact False.elim (Fin.zero_ne_one.symm h')
        rfl
      omega
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  exact ⟨charVec T, (charVec_ne_zero_iff T).mpr ⟨(0, u₀), Finset.mem_map.mpr
    ⟨u₀, Finset.mem_insert_self _ _, rfl⟩⟩, charVec_zero_or_one T, hmem,
    fun ⟨p, hp⟩ ↦ hnot_row p hp.symm⟩

/-- Extended diameter of `G □ H` on nonempty vertex sets equals `G.ediam + H.ediam`. -/
theorem ediam_boxProd {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G □ H).ediam = G.ediam + H.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun _ _ ↦ by
    rw [edist_boxProd]; exact add_le_add edist_le_ediam edist_le_ediam) ?_
  by_cases hG : G.ediam = ⊤
  · rw [hG, top_add, top_le_iff, ediam_eq_top]; obtain ⟨w₀⟩ := ‹Nonempty W›
    intro b hb; obtain ⟨u₁, u₂, hlt⟩ := (ediam_eq_top.mp hG) b hb
    exact ⟨(u₁, w₀), (u₂, w₀), by simpa [edist_boxProd] using hlt⟩
  · by_cases hH : H.ediam = ⊤
    · rw [hH, add_top, top_le_iff, ediam_eq_top]; obtain ⟨v₀⟩ := ‹Nonempty V›
      intro b hb; obtain ⟨w₁, w₂, hlt⟩ := (ediam_eq_top.mp hH) b hb
      exact ⟨(v₀, w₁), (v₀, w₂), by simpa [edist_boxProd] using hlt⟩
    · obtain ⟨u₁, u₂, hu⟩ := G.exists_edist_eq_ediam_of_ne_top hG
      obtain ⟨w₁, w₂, hw⟩ := H.exists_edist_eq_ediam_of_ne_top hH
      calc G.ediam + H.ediam = (G □ H).edist (u₁, w₁) (u₂, w₂) := by rw [edist_boxProd, hu, hw]
        _ ≤ (G □ H).ediam := edist_le_ediam

private lemma ediam_boxProd_completeGraph_fin_two {V : Type*} [Nonempty V] (H : SimpleGraph V) :
    (completeGraph (Fin 2) □ H).ediam = H.ediam + 1 := by
  rw [ediam_boxProd, completeGraph, ediam_top, add_comm]

/-- For nonempty `H` with `H.ediam ≠ ⊤`, `(completeGraph (Fin 2) □ H).diam = H.diam + 1`. -/
theorem diam_boxProd_completeGraph_fin_two {V : Type*} [Nonempty V] {H : SimpleGraph V}
    (hH : H.ediam ≠ ⊤) :
    (completeGraph (Fin 2) □ H).diam = H.diam + 1 := by
  rw [diam, ediam_boxProd_completeGraph_fin_two, ENat.toNat_add hH ENat.one_ne_top,
    ENat.toNat_one, diam]

/-- For finite connected `H`, `(completeGraph (Fin 2) □ H).diam = H.diam + 1`. -/
theorem Connected.diam_boxProd_completeGraph_fin_two {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    (completeGraph (Fin 2) □ H).diam = H.diam + 1 :=
  have := hH.nonempty
  Papers.arxiv_2601_02746.diam_boxProd_completeGraph_fin_two
    (SimpleGraph.connected_iff_ediam_ne_top.mp hH)

/-- **Remark 5.1 (diameter equivalence)**: `(completeGraph (Fin 2) □ H).diam ≤ 3 ↔ H.diam ≤ 2`. -/
theorem diam_boxProd_completeGraph_fin_two_le_three_iff {V : Type*} (H : SimpleGraph V) :
    (completeGraph (Fin 2) □ H).diam ≤ 3 ↔ H.diam ≤ 2 := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · have : Subsingleton (Fin 2 × V) := inferInstance; simp [diam, ediam_eq_zero_of_subsingleton]
  · by_cases htop : H.ediam = ⊤
    · have hptop : (completeGraph (Fin 2) □ H).ediam = ⊤ := by
        rw [ediam_boxProd_completeGraph_fin_two, htop, top_add]
      rw [diam, diam, hptop, htop, ENat.toNat_top]; decide
    · rw [diam_boxProd_completeGraph_fin_two htop]; omega

/-! ### 3. Remark 5.2: Cycle Spectrum, Odd-Cycle Erratum, and `3`-Regularity -/

private def cycleCirculantGen (n : ℕ) [NeZero n] : Fin n → ℝ :=
  fun r ↦ if r = 1 ∨ r = -1 then 1 else 0

private lemma adjMatrix_cycleGraph_eq_circulant {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).adjMatrix ℝ = Matrix.circulant (cycleCirculantGen n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  ext i j; simp only [adjMatrix_apply, Matrix.circulant_apply, cycleCirculantGen, cycleGraph_adj]
  have hiff : (i - j = 1 ∨ j - i = 1) ↔ (i - j = 1 ∨ i - j = -1) :=
    or_congr_right (by rw [← neg_sub i j, neg_eq_iff_eq_neg])
  simp [hiff]

/-- **Remark 5.2 (cycle spectrum)**: for `n ≥ 3`, `((cycleGraph n).adjMatrix ℝ).charpoly` factors
as `∏ j : Fin n, (X - C (2 * Real.cos (2 * π * j / n)))`. -/
theorem charpoly_adjMatrix_cycleGraph_real {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ j : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (j : ℝ) / n))) := by
  have : NeZero n := ⟨by omega⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (by omega)
  let cC : Fin n → ℂ := fun r ↦ (cycleCirculantGen n r : ℂ)
  have hmapA : ((cycleGraph n).adjMatrix ℝ).map Complex.ofRealHom = Matrix.circulant cC := by
    rw [adjMatrix_cycleGraph_eq_circulant hn]; ext i j; simp [cC]
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hm1val : (-1 : Fin n).val = n - 1 := by rw [Fin.val_neg, h1val]; simp [show n ≠ 1 by omega]
  have h1_ne : (1 : Fin n) ≠ (-1 : Fin n) := fun h ↦ by
    have := congrArg Fin.val h; rw [h1val, hm1val] at this; omega
  have heig : ∀ j : Fin n, PaperLib.Matrix.circulantEigenvalue cC ω j =
      ((2 * Real.cos (2 * Real.pi * (j : ℝ) / n) : ℝ) : ℂ) := by
    intro j; rw [PaperLib.Matrix.circulantEigenvalue_def]
    have hsum : (∑ r : Fin n, cC (-r) * ω ^ ((r : ℕ) * (j : ℕ))) =
        ω ^ ((1 : Fin n).val * (j : ℕ)) + ω ^ (((-1 : Fin n).val) * (j : ℕ)) := by
      have hterm : ∀ r : Fin n, cC (-r) * ω ^ ((r : ℕ) * (j : ℕ)) =
          if r = 1 ∨ r = -1 then ω ^ ((r : ℕ) * (j : ℕ)) else 0 := fun r ↦ by
        have : (-r = 1 ∨ -r = -1) ↔ (r = 1 ∨ r = -1) := by
          rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
        simp only [cC, cycleCirculantGen]; split_ifs with h1 h2 h2 <;> simp_all
      simp_rw [hterm]
      rw [← Finset.sum_filter,
        show (Finset.univ.filter fun r : Fin n ↦ r = 1 ∨ r = -1) = {1, -1} by ext r; simp,
        Finset.sum_pair h1_ne]
    have hj_exp : ω ^ (j : ℕ) =
        Complex.exp (((2 * Real.pi * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hm1_mul : ω ^ (j : ℕ) * ω ^ (((-1 : Fin n).val) * (j : ℕ)) = 1 := by
      rw [hm1val, ← pow_add, show (j : ℕ) + (n - 1) * (j : ℕ) = n * (j : ℕ) by
        rcases n with _ | m; · omega
        · simp [Nat.add_mul, add_comm], pow_mul, hω.pow_eq_one, one_pow]
    have hinv : ω ^ (((-1 : Fin n).val) * (j : ℕ)) = (ω ^ (j : ℕ))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hm1_mul)
    rw [hsum, h1val, one_mul, hinv, hj_exp, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]
    simp [Complex.ofReal_cos]
  have hmap_poly :
      ((cycleGraph n).adjMatrix ℝ).charpoly.map Complex.ofRealHom =
        (∏ j : Fin n,
          (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (j : ℝ) / n)))).map
            Complex.ofRealHom := by
    rw [← Matrix.charpoly_map, hmapA, PaperLib.Matrix.charpoly_circulant cC hω,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [heig j]
  exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hmap_poly

/-- **Remark 5.2 (spectrum multiset)**: for `n ≥ 3`, `(cycleGraph n).spectrumMultiset` is the
multiset of values `2 * Real.cos (2 * π * j / n)` for `j : Fin n`. -/
theorem spectrumMultiset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).spectrumMultiset =
      Finset.univ.val.map (fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / n)) := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_cycleGraph_real hn]
  change (Multiset.map
      ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘
        fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / n))
      Finset.univ.val).prod.roots = _
  rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- Exact multiplicity formula for any real eigenvalue `θ` of `cycleGraph n` (`n ≥ 3`). -/
theorem eigenvalueMultiplicity_cycleGraph {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    (cycleGraph n).eigenvalueMultiplicity θ =
      (Finset.univ.filter fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / n) = θ).card := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_cycleGraph hn, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr
      (p := fun j : Fin n ↦ θ = 2 * Real.cos (2 * Real.pi * (j : ℝ) / n))
      (q := fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / n) = θ) fun _ _ ↦ eq_comm)

/-- **Remark 5.2 (odd cycles exclude `1`)**: for odd `n ≥ 3`, `1` is not an eigenvalue of
`cycleGraph n`. -/
theorem not_mem_spectrumMultiset_cycleGraph_one_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (1 : ℝ) ∉ (cycleGraph n).spectrumMultiset := by
  rw [spectrumMultiset_cycleGraph hn, Multiset.mem_map]; rintro ⟨j, -, hj⟩
  have hcos : Real.cos (Real.pi / 3) = Real.cos (2 * Real.pi * (j : ℝ) / n) := by
    rw [Real.cos_pi_div_three]; linarith
  obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.mp hcos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heven : ∃ t : ℤ, (n : ℤ) = 2 * t := by
    rcases hm with h | h <;> have h' := congrArg (fun t ↦ t * (3 * (n : ℝ)) / Real.pi) h <;>
      field_simp at h'
    · have hz : (n : ℤ) = 6 * (j : ℤ) - 6 * m * n := by
        exact_mod_cast (by linarith : (n : ℝ) = 6 * (j : ℝ) - 6 * (m : ℝ) * n)
      exact ⟨3 * (j : ℤ) - 3 * m * n, by linarith⟩
    · have hz : (n : ℤ) = 6 * m * n - 6 * (j : ℤ) := by
        exact_mod_cast (by linarith : (n : ℝ) = 6 * (m : ℝ) * n - 6 * (j : ℝ))
      exact ⟨3 * m * n - 3 * (j : ℤ), by linarith⟩
  obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := heven; omega

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

/-- **Remark 5.2 erratum (multiplicity `2` for `3 ∣ n`)**: whenever `n ≥ 3` and `3 ∣ n`, `-1`
has multiplicity `2` in `cycleGraph n` (never simple). -/
theorem eigenvalueMultiplicity_cycleGraph_neg_one_of_dvd {n : ℕ} (hn : 3 ≤ n) (hdvd : 3 ∣ n) :
    (cycleGraph n).eigenvalueMultiplicity (-1) = 2 := by
  obtain ⟨q, rfl⟩ := hdvd; have hq : 1 ≤ q := by omega
  let j₁ : Fin (3 * q) := ⟨q, by omega⟩; let j₂ : Fin (3 * q) := ⟨2 * q, by omega⟩
  have hj_ne : j₁ ≠ j₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  have hfilt : (Finset.univ.filter fun j : Fin (3 * q) ↦
      2 * Real.cos (2 * Real.pi * (j : ℝ) / (3 * q : ℕ)) = -1) = {j₁, j₂} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hj
      have hcos : Real.cos (2 * Real.pi / 3) =
          Real.cos (2 * Real.pi * (j : ℝ) / (3 * q : ℕ)) := by rw [cos_two_pi_div_three]; linarith
      obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.mp hcos
      have hpi := Real.pi_ne_zero
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
      have hjlt : (j : ℤ) < 3 * q := by exact_mod_cast j.isLt
      have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
      rcases hm with h | h <;> have h' := congrArg (fun t ↦ t * (3 * (q : ℝ)) / (2 * Real.pi)) h
      · field_simp at h'; push_cast at h'
        have hj_eq : (j : ℤ) = (3 * m + 1) * q := by
          exact_mod_cast (by linarith : (j : ℝ) = (3 * (m : ℝ) + 1) * q)
        have hm0 : m = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hm | hm <;> nlinarith
        rw [hm0] at hj_eq; exact Or.inl (Fin.ext (by dsimp [j₁]; omega))
      · field_simp at h'; push_cast at h'
        have hj_eq : (j : ℤ) = (3 * m - 1) * q := by
          exact_mod_cast (by linarith : (j : ℝ) = (3 * (m : ℝ) - 1) * q)
        have hm1 : m = 1 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hm | hm <;> nlinarith
        rw [hm1] at hj_eq; exact Or.inr (Fin.ext (by dsimp [j₂]; omega))
    · rintro (rfl | rfl)
      · rw [show 2 * Real.pi * (j₁ : ℝ) / (3 * q : ℕ) = 2 * Real.pi / 3 by
          dsimp [j₁]; push_cast; field_simp, cos_two_pi_div_three]; ring
      · rw [show 2 * Real.pi * (j₂ : ℝ) / (3 * q : ℕ) = 2 * Real.pi - 2 * Real.pi / 3 by
          dsimp [j₂]; push_cast; field_simp; ring, Real.cos_two_pi_sub, cos_two_pi_div_three]; ring
  rw [eigenvalueMultiplicity_cycleGraph hn, hfilt, Finset.card_pair hj_ne]

/-- Whenever `n ≥ 3` and `¬ 3 ∣ n`, `-1` is not an eigenvalue of `cycleGraph n`. -/
theorem eigenvalueMultiplicity_cycleGraph_neg_one_of_not_dvd {n : ℕ} (hn : 3 ≤ n)
    (hndvd : ¬ 3 ∣ n) : (cycleGraph n).eigenvalueMultiplicity (-1) = 0 := by
  rw [eigenvalueMultiplicity_cycleGraph hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  have hcos : Real.cos (2 * Real.pi / 3) = Real.cos (2 * Real.pi * (j : ℝ) / n) := by
    rw [cos_two_pi_div_three]; linarith
  obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.mp hcos
  have hpi := Real.pi_ne_zero; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply hndvd
  rcases hm with h | h <;> have h' := congrArg (fun t ↦ t * (3 * (n : ℝ)) / (2 * Real.pi)) h <;>
    field_simp at h'
  · exact Int.natCast_dvd_natCast.mp ⟨(j : ℤ) - m * n, by
      exact_mod_cast (by linarith : (n : ℝ) = 3 * ((j : ℝ) - (m : ℝ) * n))⟩
  · exact Int.natCast_dvd_natCast.mp ⟨m * n - (j : ℤ), by
      exact_mod_cast (by linarith : (n : ℝ) = 3 * ((m : ℝ) * n - (j : ℝ)))⟩

/-- For every `n ≥ 3`, `-1` is never a simple eigenvalue of `cycleGraph n`. -/
theorem eigenvalueMultiplicity_cycleGraph_neg_one_ne_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).eigenvalueMultiplicity (-1) ≠ 1 := by
  by_cases h : 3 ∣ n
  · rw [eigenvalueMultiplicity_cycleGraph_neg_one_of_dvd hn h]; decide
  · rw [eigenvalueMultiplicity_cycleGraph_neg_one_of_not_dvd hn h]; decide

/-- Concrete Remark 5.2 erratum witness (`k = 4`, `n = 9`). -/
theorem cycleGraph_nine_erratum :
    (cycleGraph 9).eigenvalueMultiplicity (-1) = 2 ∧
      (1 : ℝ) ∉ (cycleGraph 9).spectrumMultiset :=
  ⟨eigenvalueMultiplicity_cycleGraph_neg_one_of_dvd (by decide) (by decide),
    not_mem_spectrumMultiset_cycleGraph_one_of_odd (by decide) (by decide)⟩

/-- Every `d`-regular finite nonempty graph with `0 < d` satisfies `HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    G.HasAckRowSpaceVec := by
  have hsum : ∑ u : V, G.adjMatrix ℝ u = (d : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext v
    have hv : (∑ u : V, G.adjMatrix ℝ u) v = ∑ u : V, G.adjMatrix ℝ u v := by
      simpa using Finset.sum_apply v Finset.univ (fun u ↦ G.adjMatrix ℝ u)
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_one]
    have hcard : (∑ u : V, G.adjMatrix ℝ u v) = ((G.neighborFinset v).card : ℝ) := by
      simp only [adjMatrix_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext u; simp [mem_neighborFinset, adj_comm]
    rw [hcard, card_neighborFinset_eq_degree, hreg v]
  have hmem_sum : (∑ u : V, G.adjMatrix ℝ u) ∈ G.adjRowSpace := by
    rw [adjRowSpace_eq_span_range]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨u, rfl⟩
  rw [hsum] at hmem_sum
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hone : (fun _ : V ↦ (1 : ℝ)) ∈ G.adjRowSpace := by
    simpa [inv_smul_smul₀ hd0] using Submodule.smul_mem _ (d : ℝ)⁻¹ hmem_sum
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ Or.inr rfl, hone, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›; exact fun h0 ↦ one_ne_zero (congrFun h0 v₀)
  · rintro ⟨u, hu⟩; have huu := congrFun hu u; simp [adjMatrix_apply] at huu

/-- For every `n ≥ 3`, `completeGraph (Fin 2) □ cycleGraph n` is `3`-regular. -/
theorem isRegularOfDegree_boxProd_completeGraph_fin_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin 2) □ cycleGraph n).IsRegularOfDegree 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro x; rw [degree_boxProd, complete_graph_degree, Fintype.card_fin, cycleGraph_degree_three_le]

/-- Despite the Remark 5.2 multiplicity erratum, `completeGraph (Fin 2) □ cycleGraph n` satisfies
`HasAckRowSpaceVec` for all `n ≥ 3`. -/
theorem hasAckRowSpaceVec_boxProd_completeGraph_fin_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin 2) □ cycleGraph n).HasAckRowSpaceVec := by
  have : NeZero n := ⟨by omega⟩; have : Nonempty (Fin 2 × Fin n) := ⟨(0, 0)⟩
  refine hasAckRowSpaceVec_of_isRegularOfDegree _ (d := 3) (by decide) fun x ↦ ?_
  convert isRegularOfDegree_boxProd_completeGraph_fin_two_cycleGraph hn x

/-! ### 4. Example 5.1 (`carprodex`, Figure `fig:conscart`) -/

/-- The 5-vertex graph `H` of Example 5.1 (`carprodex`) on `Fin 5` (0-indexed vertices `1..5`). -/
def ex51Graph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ ({s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3)} :
    Finset (Sym2 (Fin 5)))
  symm := ⟨fun u v h ↦ by rw [show s(v, u) = s(u, v) from Sym2.eq_swap]; exact h⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of `ex51Graph`. -/
theorem ex51Graph_def (u v : Fin 5) :
    ex51Graph.Adj u v = (s(u, v) ∈ ({s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3)} :
      Finset (Sym2 (Fin 5)))) := by rfl

/-- Adjacency characterization of `ex51Graph`. -/
@[simp] theorem ex51Graph_adj (u v : Fin 5) :
    ex51Graph.Adj u v ↔ s(u, v) ∈ ({s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3)} :
      Finset (Sym2 (Fin 5))) := by rw [ex51Graph_def]

instance instDecidableRelEx51GraphAdj : DecidableRel ex51Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (ex51Graph_adj u v).symm

/-- Explicit adjacency matrix of `ex51Graph` matching Example 5.1. -/
theorem ex51Graph_adjMatrix_eq :
    ex51Graph.adjMatrix ℝ =
      ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 0], ![1, 1, 0, 1, 0],
        ![1, 1, 1, 0, 0], ![1, 0, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply]

/-- The vector `![0, 0, -1, 1, 0]` is an eigenvector of `ex51Graph` for eigenvalue `-1`. -/
theorem ex51Graph_mulVec_eigenvector :
    ex51Graph.adjMatrix ℝ *ᵥ (![0, 0, -1, 1, 0] : Fin 5 → ℝ) =
      (-1 : ℝ) • (![0, 0, -1, 1, 0] : Fin 5 → ℝ) := by
  rw [ex51Graph_adjMatrix_eq]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_five]

/-- `-1` is a simple eigenvalue of `ex51Graph`. -/
theorem ex51Graph_eigenvalueMultiplicity_neg_one :
    ex51Graph.eigenvalueMultiplicity (-1) = 1 := by
  rw [← finrank_eigenspace_eq_eigenvalueMultiplicity]
  let v₀ : Fin 5 → ℝ := ![0, 0, -1, 1, 0]
  have hv₀_mem : v₀ ∈ ex51Graph.eigenspace (-1) :=
    (ex51Graph.mem_eigenspace_iff (-1) v₀).mpr ex51Graph_mulVec_eigenvector
  have hv₀_ne : (⟨v₀, hv₀_mem⟩ : ex51Graph.eigenspace (-1)) ≠ 0 := by
    intro h; have h3 := congrFun (congrArg Subtype.val h) (3 : Fin 5); simp [v₀] at h3
  rw [finrank_eq_one_iff_of_ne_zero' ⟨v₀, hv₀_mem⟩ hv₀_ne]
  rintro ⟨x, hx⟩; rw [mem_eigenspace_iff, ex51Graph_adjMatrix_eq, neg_one_smul] at hx
  have r0 := congrFun hx 0; have r1 := congrFun hx 1
  have r2 := congrFun hx 2; have r4 := congrFun hx 4
  simp only [mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.neg_apply] at r0 r1 r2 r4
  norm_num at r0 r1 r2 r4
  refine ⟨x 3, Subtype.ext (funext fun i ↦ ?_)⟩; fin_cases i <;> simp [v₀] <;> linarith

/-- `1` is not an eigenvalue of `ex51Graph`. -/
theorem not_mem_spectrumMultiset_ex51Graph_one : (1 : ℝ) ∉ ex51Graph.spectrumMultiset := by
  rw [notMem_spectrumMultiset_iff_eigenspace_eq_bot, Submodule.eq_bot_iff]
  intro x hx; rw [mem_eigenspace_iff, ex51Graph_adjMatrix_eq, one_smul] at hx
  have r0 := congrFun hx 0; have r1 := congrFun hx 1; have r2 := congrFun hx 2
  have r3 := congrFun hx 3; have r4 := congrFun hx 4
  simp only [mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at r0 r1 r2 r3 r4
  norm_num at r0 r1 r2 r3 r4
  ext i; fin_cases i <;> simp <;> linarith

/-- **Example 5.1 (`carprodex`)**: `completeGraph (Fin 2) □ ex51Graph` has nullity `1` and
satisfies `HasAckRowSpaceVec`. -/
theorem hasAckRowSpaceVec_boxProd_completeGraph_fin_two_ex51Graph :
    (completeGraph (Fin 2) □ ex51Graph).adjNullity = 1 ∧
      (completeGraph (Fin 2) □ ex51Graph).HasAckRowSpaceVec :=
  ⟨adjNullity_boxProd_completeGraph_fin_two_of_neg_one_simple ex51Graph
      ex51Graph_eigenvalueMultiplicity_neg_one not_mem_spectrumMultiset_ex51Graph_one,
    hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_neg_one_simple ex51Graph
      ex51Graph_eigenvalueMultiplicity_neg_one not_mem_spectrumMultiset_ex51Graph_one⟩

/-! ### 5. Corollary 5.1 and Non-Vacuity Witness -/

/-- **Corollary 5.1 (nut graph property)**: if `1` is a simple eigenvalue of `H.adjMatrix ℝ`
with full eigenvector `v` and `-1` is not an eigenvalue, then `completeGraph (Fin 2) □ H` is a
nut graph. -/
theorem isNutGraph_boxProd_completeGraph_fin_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h1 : H.eigenvalueMultiplicity 1 = 1) (hneg1 : (-1 : ℝ) ∉ H.spectrumMultiset)
    {v : V → ℝ} (hv_ne : v ≠ 0) (hv_eig : H.adjMatrix ℝ *ᵥ v = v) (hv_full : IsFullVector v) :
    (completeGraph (Fin 2) □ H).IsNutGraph := by
  have hneV : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hv_ne (Subsingleton.elim _ _)
  obtain ⟨u₀⟩ := hneV
  have hnt : Nontrivial (Fin 2 × V) := ⟨⟨(0, u₀), (1, u₀), fun h ↦
    Fin.zero_ne_one (congrArg Prod.fst h)⟩⟩
  have hfin1 : Module.finrank ℝ (H.eigenspace 1) = 1 := by
    rwa [finrank_eigenspace_eq_eigenvalueMultiplicity]
  have hv_mem : v ∈ H.eigenspace 1 := (H.mem_eigenspace_iff 1 v).mpr (by simpa using hv_eig)
  have hbot : H.eigenspace (-1) = ⊥ :=
    (notMem_spectrumMultiset_iff_eigenspace_eq_bot H (-1)).mp hneg1
  rw [isNutGraph_iff]
  refine ⟨hnt, adjNullity_boxProd_completeGraph_fin_two_of_one_simple H h1 hneg1,
    fun y hy hy_ne ⟨a, u⟩ ↦ ?_⟩
  have hy0 : y ∈ (completeGraph (Fin 2) □ H).eigenspace 0 :=
    ((completeGraph (Fin 2) □ H).mem_eigenspace_iff 0 y).mpr (by simpa using hy)
  obtain ⟨hsum_mem, hdiff_mem⟩ :=
    (mem_eigenspace_zero_boxProd_completeGraph_fin_two_iff H y).mp hy0
  rw [hbot, Submodule.mem_bot] at hsum_mem
  have hy1_eq : ∀ w : V, y (1, w) = -y (0, w) := fun w ↦ by
    have := congrFun hsum_mem w; simp only [Pi.zero_apply] at this; linarith
  have hy0_mem : (fun w ↦ y (0, w)) ∈ H.eigenspace 1 := by
    rw [show (fun w ↦ y (0, w) - y (1, w)) = (2 : ℝ) • (fun w ↦ y (0, w)) by
      ext w; simp [hy1_eq w]; ring] at hdiff_mem
    simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using
      Submodule.smul_mem (H.eigenspace 1) ((2 : ℝ)⁻¹) hdiff_mem
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv_mem⟩
    (fun h ↦ hv_ne (congrArg Subtype.val h))).mp hfin1 ⟨fun w ↦ y (0, w), hy0_mem⟩
  have hcv : c • v = fun w ↦ y (0, w) := congrArg Subtype.val hc
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hy_ne; ext ⟨b, w⟩
    have hw0 : y (0, w) = 0 := by simpa [hc0] using (congrFun hcv w).symm
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · exact hw0
    · rw [hy1_eq w, hw0, neg_zero]; rfl
  have hy0_val : y (0, u) = c * v u := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hcv u).symm
  have hfu : v u ≠ 0 := (isFullVector_iff v).mp hv_full u
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · rw [hy0_val]; exact mul_ne_zero hc_ne hfu
  · rw [hy1_eq u, hy0_val, neg_ne_zero]; exact mul_ne_zero hc_ne hfu

/-- **Corollary 5.1**: under the hypotheses of Theorem 8 with `IsFullVector v`,
`completeGraph (Fin 2) □ H` is a nut graph and satisfies `HasAckRowSpaceVec`. -/
theorem isNutGraph_and_hasAck_boxProd_completeGraph_fin_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h1 : H.eigenvalueMultiplicity 1 = 1) (hneg1 : (-1 : ℝ) ∉ H.spectrumMultiset)
    {v : V → ℝ} (hv_ne : v ≠ 0) (hv_eig : H.adjMatrix ℝ *ᵥ v = v) (hv_full : IsFullVector v) :
    (completeGraph (Fin 2) □ H).IsNutGraph ∧
      (completeGraph (Fin 2) □ H).HasAckRowSpaceVec :=
  ⟨isNutGraph_boxProd_completeGraph_fin_two H h1 hneg1 hv_ne hv_eig hv_full,
    hasAckRowSpaceVec_boxProd_completeGraph_fin_two_of_one_simple H h1 hneg1⟩

private lemma prism_mulVec_coord (x : Fin 2 × Fin 3 → ℝ) (a : Fin 2) (b : Fin 3) :
    ((completeGraph (Fin 2) □ completeGraph (Fin 3)).adjMatrix ℝ *ᵥ x) (a, b) =
      ∑ a' : Fin 2, ∑ b' : Fin 3,
        (if a ≠ a' ∧ b = b' ∨ b ≠ b' ∧ a = a' then x (a', b') else 0) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, adjMatrix_apply, boxProd_adj, top_adj,
    ite_mul, one_mul, zero_mul]

/-- Concrete non-vacuity witness for Theorem 8 and Corollary 5.1 (`H = K_2 □ K_3`). -/
theorem boxProd_completeGraph_fin_two_three_witness :
    let H := completeGraph (Fin 2) □ completeGraph (Fin 3)
    H.eigenvalueMultiplicity 1 = 1 ∧ (-1 : ℝ) ∉ H.spectrumMultiset ∧
      (completeGraph (Fin 2) □ H).IsNutGraph ∧
      (completeGraph (Fin 2) □ H).HasAckRowSpaceVec := by
  let H := completeGraph (Fin 2) □ completeGraph (Fin 3)
  let v : Fin 2 × Fin 3 → ℝ := fun (a, _) ↦ if a = 0 then 1 else -1
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrFun h (0, 0); simp [v] at this
  have hv_full : IsFullVector v := by
    rw [isFullVector_iff]; rintro ⟨a, b⟩; fin_cases a <;> simp [v]
  have hv_eig : H.adjMatrix ℝ *ᵥ v = v := by
    ext ⟨a, b⟩; rw [prism_mulVec_coord]
    fin_cases a <;> fin_cases b <;> simp [v, Fin.sum_univ_two, Fin.sum_univ_three]
  have h1 : H.eigenvalueMultiplicity 1 = 1 := by
    rw [← finrank_eigenspace_eq_eigenvalueMultiplicity]
    have hv_mem : v ∈ H.eigenspace 1 := (H.mem_eigenspace_iff 1 v).mpr (by simpa using hv_eig)
    rw [finrank_eq_one_iff_of_ne_zero' ⟨v, hv_mem⟩ (fun h ↦ hv_ne (congrArg Subtype.val h))]
    rintro ⟨x, hx⟩; rw [mem_eigenspace_iff, one_smul] at hx
    have row : ∀ a b, _ = x (a, b) :=
      fun a b ↦ (prism_mulVec_coord x a b).symm.trans (congrFun hx (a, b))
    have r00 := row 0 0; have r01 := row 0 1; have r02 := row 0 2
    have r10 := row 1 0; have r11 := row 1 1; have r12 := row 1 2
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at r00 r01 r02 r10 r11 r12
    norm_num at r00 r01 r02 r10 r11 r12
    refine ⟨x (0, 0), Subtype.ext (funext fun ⟨a, b⟩ ↦ ?_)⟩
    fin_cases a <;> fin_cases b <;> simp [v] <;> linarith
  have hneg1 : (-1 : ℝ) ∉ H.spectrumMultiset := by
    rw [notMem_spectrumMultiset_iff_eigenspace_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [mem_eigenspace_iff, neg_one_smul] at hx
    have row : ∀ a b, _ = -x (a, b) :=
      fun a b ↦ (prism_mulVec_coord x a b).symm.trans (congrFun hx (a, b))
    have r00 := row 0 0; have r01 := row 0 1; have r02 := row 0 2
    have r10 := row 1 0; have r11 := row 1 1; have r12 := row 1 2
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at r00 r01 r02 r10 r11 r12
    norm_num at r00 r01 r02 r10 r11 r12
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp <;> linarith
  have hcor := isNutGraph_and_hasAck_boxProd_completeGraph_fin_two H h1 hneg1 hv_ne hv_eig hv_full
  exact ⟨h1, hneg1, hcor.1, hcor.2⟩

end Papers.arxiv_2601_02746
