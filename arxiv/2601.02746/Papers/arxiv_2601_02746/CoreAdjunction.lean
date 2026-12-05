module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.Reformulation
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 6.1: Core Graphs Satisfying the ACK Conjecture via Vertex Adjunction

Formalizes Section 6.1 (`sec:coreack`) of Akansha–Sivakumar (`arXiv:2601.02746v1`) inside
`namespace Papers.arxiv_2601_02746` under standard Lean axioms: kernel/nullity formulas,
Theorem 10(a) (`firstcore_part_a_*`, `k = 0, 2` counterexamples), Theorem 10(b) erratum & repairs
(`firstcore_part_b_*`, `nutGraph_as_addVertices_non_neighbor`), and Example 6.1 (`ex61Graph`).
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

private lemma classical_adjMatrix_eq'' {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ V G d₁ _ _ = @SimpleGraph.adjMatrix ℝ V G d₂ _ _ := by congr

private lemma inv_adjMatrix_isSymm {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hinv : IsUnit (H.adjMatrix ℝ).det) : (H.adjMatrix ℝ)⁻¹.IsSymm := by
  let A := H.adjMatrix ℝ; have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hinv
  rw [Matrix.IsSymm]
  calc A⁻¹ᵀ = A⁻¹ᵀ * (A * A⁻¹) := by rw [hAB, Matrix.mul_one]
    _ = A⁻¹ᵀ * Aᵀ * A⁻¹ := by rw [← Matrix.mul_assoc, H.isSymm_adjMatrix.eq]
    _ = (A * A⁻¹)ᵀ * A⁻¹ := by rw [Matrix.transpose_mul]
    _ = A⁻¹ := by rw [hAB, Matrix.transpose_one, Matrix.one_mul]

private lemma connected_addVertices {V : Type*} {k : ℕ} {H : SimpleGraph V} (hH : H.Connected)
    (S : Fin k → Finset V) (hS : ∀ i : Fin k, (S i).Nonempty) (hk : 0 < k) :
    (addVertices H S).Connected := by
  have hne : Nonempty (V ⊕ Fin k) := ⟨.inr ⟨0, hk⟩⟩; refine ⟨fun a b ↦ ?_⟩
  have hL : ∀ u v : V, (addVertices H S).Reachable (.inl u) (.inl v) := fun u v ↦
    let ⟨w⟩ := hH u v; ⟨w.map ⟨Sum.inl, fun h ↦ (addVertices_adj_inl_inl H S _ _).mpr h⟩⟩
  have hR : ∀ i : Fin k, ∃ u : V, (addVertices H S).Reachable (.inr i) (.inl u) := fun i ↦
    let ⟨u, hu⟩ := hS i; ⟨u, Adj.reachable ((addVertices_adj_inr_inl H S i u).mpr hu)⟩
  rcases a with u | i <;> rcases b with v | j
  · exact hL u v
  · obtain ⟨w, hw⟩ := hR j; exact (hL u w).trans hw.symm
  · obtain ⟨w, hw⟩ := hR i; exact hw.trans (hL w v)
  · obtain ⟨w₁, hw₁⟩ := hR i; obtain ⟨w₂, hw₂⟩ := hR j
    exact hw₁.trans ((hL w₁ w₂).trans hw₂.symm)

/-! ### 1. Kernel, Gram Matrix, and Nullity of Multi-Vertex Adjunction -/

/-- The `|V| × k` incidence matrix `C = [c₁ ... cₖ]` whose `i`-th column is `charVec (S i)`. -/
noncomputable def adjIncidenceMat {V : Type*} {k : ℕ} (S : Fin k → Finset V) :
    Matrix V (Fin k) ℝ := Matrix.of fun v i ↦ charVec (S i) v

/-- Definitional expansion of `adjIncidenceMat`. -/
theorem adjIncidenceMat_def {V : Type*} {k : ℕ} (S : Fin k → Finset V) :
    adjIncidenceMat S = Matrix.of fun v i ↦ charVec (S i) v := by rfl

/-- Entry evaluation of `adjIncidenceMat`. -/
@[simp] theorem adjIncidenceMat_apply {V : Type*} {k : ℕ} (S : Fin k → Finset V) (v : V)
    (i : Fin k) : adjIncidenceMat S v i = charVec (S i) v := by rw [adjIncidenceMat_def, of_apply]

/-- Column `i` of `B * adjIncidenceMat S` equals `B *ᵥ charVec (S i)`. -/
theorem mul_adjIncidenceMat_apply {V : Type*} [Fintype V] {k : ℕ} (B : Matrix V V ℝ)
    (S : Fin k → Finset V) (v : V) (i : Fin k) :
    (B * adjIncidenceMat S) v i = (B *ᵥ charVec (S i)) v := by
  simp only [Matrix.mul_apply, mulVec, dotProduct, adjIncidenceMat_apply]

/-- The `k × k` Gram-like matrix `M = Cᵀ B C`. -/
noncomputable def adjInvGram {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    charVec (S i) ⬝ᵥ (((by classical exact H.adjMatrix ℝ) : Matrix V V ℝ)⁻¹ *ᵥ charVec (S j))

/-- Definitional expansion of `adjInvGram`. -/
theorem adjInvGram_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (H : SimpleGraph V)
    (S : Fin k → Finset V) : adjInvGram H S = Matrix.of fun i j ↦
      charVec (S i) ⬝ᵥ (((by classical exact H.adjMatrix ℝ) : Matrix V V ℝ)⁻¹ *ᵥ charVec (S j)) :=
  by rfl

/-- Entry evaluation of `adjInvGram`. -/
@[simp] theorem adjInvGram_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) [inst : DecidableRel H.Adj] (S : Fin k → Finset V) (i j : Fin k) :
    adjInvGram H S i j = charVec (S i) ⬝ᵥ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S j)) := by
  rw [adjInvGram_def, Matrix.of_apply, classical_adjMatrix_eq'' H _ inst]

/-- Matrix identity `adjInvGram H S = Cᵀ * (H.adjMatrix ℝ)⁻¹ * C`. -/
theorem adjInvGram_eq_transpose_mul {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Fin k → Finset V) :
    adjInvGram H S = (adjIncidenceMat S)ᵀ * (H.adjMatrix ℝ)⁻¹ * adjIncidenceMat S := by
  ext i j; rw [adjInvGram_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, Matrix.transpose_apply, adjIncidenceMat_apply, mul_adjIncidenceMat_apply]

/-- When `H.adjMatrix ℝ` is invertible, `adjInvGram H S` is symmetric. -/
theorem adjInvGram_isSymm {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Fin k → Finset V) (hinv : IsUnit (H.adjMatrix ℝ).det) :
    (adjInvGram H S).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, adjInvGram_apply, adjInvGram_apply, dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, (inv_adjMatrix_isSymm H hinv).eq]

/-- **Kernel characterization for `addVertices H S`** when `B = (H.adjMatrix ℝ)⁻¹` exists. -/
theorem ker_addVertices_eq_of_isUnit {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    [DecidableRel (addVertices H S).Adj] (hinv : IsUnit (H.adjMatrix ℝ).det)
    (z : V ⊕ Fin k → ℝ) :
    let B := (H.adjMatrix ℝ)⁻¹
    (addVertices H S).adjMatrix ℝ *ᵥ z = 0 ↔
      (fun v ↦ z (.inl v)) = -∑ i : Fin k, z (.inr i) • (B *ᵥ charVec (S i)) ∧
        adjInvGram H S *ᵥ (fun i ↦ z (.inr i)) = 0 := by
  intro B; let A := H.adjMatrix ℝ
  have hBsum : B *ᵥ (∑ i : Fin k, z (.inr i) • charVec (S i)) =
      ∑ i : Fin k, z (.inr i) • (B *ᵥ charVec (S i)) := by
    simp only [← mulVecLin_apply, map_sum, map_smul]
  have hdot : ∀ i : Fin k,
      charVec (S i) ⬝ᵥ (-∑ j : Fin k, z (.inr j) • (B *ᵥ charVec (S j))) =
        -(adjInvGram H S *ᵥ (fun j ↦ z (.inr j))) i := fun i ↦ by
    simp only [dotProduct, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, mulVec, adjInvGram_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ by dsimp only [B]; ac_rfl
  rw [addVertices_adjMatrix_mulVec_eq_zero_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hzL, hM⟩ ↦ ⟨by rw [hzL, mulVec_neg, ← hBsum,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hinv, Matrix.one_mulVec, neg_add_cancel],
    fun i ↦ by rw [hzL, hdot i, congrFun hM i, Pi.zero_apply, neg_zero]⟩⟩
  have hzL := congrArg (B *ᵥ ·) (eq_neg_of_add_eq_zero_left h1)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hinv, Matrix.one_mulVec,
    mulVec_neg, hBsum] at hzL
  exact ⟨hzL, funext fun i ↦ by have hi := h2 i; rw [hzL, hdot i, neg_eq_zero] at hi; exact hi⟩

/-- Nullity formula: `(addVertices H S).adjNullity = dim ker (adjInvGram H S)`. -/
theorem adjNullity_addVertices_eq_finrank_ker {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) :
    (addVertices H S).adjNullity =
      Module.finrank ℝ (LinearMap.ker (adjInvGram H S).mulVecLin) := by
  classical
  let B := (H.adjMatrix ℝ)⁻¹
  let φ : LinearMap.ker ((addVertices H S).adjMatrix ℝ).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (adjInvGram H S).mulVecLin :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨fun i ↦ z (.inr i),
        ((ker_addVertices_eq_of_isUnit H S hinv z).mp hz).2⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨fun a ↦ match a with
        | .inl v => (-∑ i : Fin k, y i • (B *ᵥ charVec (S i))) v | .inr i => y i,
        (ker_addVertices_eq_of_isUnit H S hinv _).mpr ⟨rfl, hy⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun
        | .inl v => (congrFun ((ker_addVertices_eq_of_isUnit H S hinv z).mp hz).1 v).symm
        | .inr _ => rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  rw [adjNullity_eq_finrank_ker]; exact φ.finrank_eq

/-- Adjoining `k` vertices to a nonsingular graph yields nullity at most `k`. -/
theorem adjNullity_addVertices_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) : (addVertices H S).adjNullity ≤ k := by
  rw [adjNullity_addVertices_eq_finrank_ker H S hinv]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)

/-- `(addVertices H S).adjNullity = k` iff `adjInvGram H S = 0`. -/
theorem adjNullity_addVertices_eq_card_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) :
    (addVertices H S).adjNullity = k ↔ adjInvGram H S = 0 := by
  rw [adjNullity_addVertices_eq_finrank_ker H S hinv]
  refine ⟨fun hrank ↦ ?_, fun h0 ↦ by
    rw [show LinearMap.ker (adjInvGram H S).mulVecLin = ⊤ by rw [h0]; ext y; simp,
      finrank_top, Module.finrank_fin_fun]⟩
  have htop := Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_fin_fun ℝ).symm)
  ext i j; simpa [mulVec_single] using congrFun (show adjInvGram H S *ᵥ Pi.single j (1 : ℝ) = 0
    from by rw [← mulVecLin_apply, ← LinearMap.mem_ker, htop]; exact Submodule.mem_top) i

/-- `(addVertices H S).adjNullity ≥ k` iff `adjInvGram H S = 0`. -/
theorem le_adjNullity_addVertices_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) :
    k ≤ (addVertices H S).adjNullity ↔ adjInvGram H S = 0 := by
  rw [← adjNullity_addVertices_eq_card_iff H S hinv]
  exact ⟨le_antisymm (adjNullity_addVertices_le H S hinv), ge_of_eq⟩

/-! ### 2. Theorem 10(a) (`firstcore` part (a)) and Counterexamples -/

/-- **Sharp equivalence for Theorem 10(a)**: `addVertices H S` is a core graph with nullity `≥ k`
iff `0 < k`, `Cᵀ B C = 0`, and every row of `B C` has a nonzero entry. -/
theorem isCoreGraph_addVertices_and_le_adjNullity_iff {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) :
    ((addVertices H S).IsCoreGraph ∧ k ≤ (addVertices H S).adjNullity) ↔
      0 < k ∧ adjInvGram H S = 0 ∧
        ∀ v : V, ∃ i : Fin k, ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S i)) v ≠ 0 := by
  classical
  refine ⟨fun ⟨hcore, hle⟩ ↦ ?_, fun ⟨hk, hgram, hrow⟩ ↦ ?_⟩
  · refine ⟨lt_of_lt_of_le hcore.adjNullity_pos (adjNullity_addVertices_le H S hinv),
      (le_adjNullity_addVertices_iff H S hinv).mp hle, fun v ↦ ?_⟩
    obtain ⟨z, hz_ker, hzv⟩ := (isCoreVertex_iff (addVertices H S) (.inl v)).mp
      (((isCoreGraph_iff _).mp hcore).2 (.inl v))
    have hv_sum := congrFun ((ker_addVertices_eq_of_isUnit H S hinv z).mp hz_ker).1 v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hv_sum
    rw [hv_sum, neg_ne_zero] at hzv; by_contra hnone; push Not at hnone
    exact hzv (Finset.sum_eq_zero fun i _ ↦ by simp [hnone i])
  · refine ⟨?_, (le_adjNullity_addVertices_iff H S hinv).mpr hgram⟩
    rw [isCoreGraph_iff]; refine ⟨⟨.inr ⟨0, hk⟩⟩, fun a ↦ ?_⟩
    let mkVec : Fin k → V ⊕ Fin k → ℝ := fun j x ↦ match x with
      | .inl v => -((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S j)) v | .inr i => if i = j then 1 else 0
    have hker : ∀ j : Fin k, (addVertices H S).adjMatrix ℝ *ᵥ mkVec j = 0 := fun j ↦
      (ker_addVertices_eq_of_isUnit H S hinv (mkVec j)).mpr
        ⟨funext fun v ↦ by simp [mkVec], by rw [hgram, Matrix.zero_mulVec]⟩
    rw [isCoreVertex_iff]; rcases a with v | j
    · obtain ⟨i, hi⟩ := hrow v; exact ⟨mkVec i, hker i, by simp [mkVec, hi]⟩
    · exact ⟨mkVec j, hker j, by simp [mkVec]⟩

/-- **Theorem 10(a) (sufficiency)**: `0 < k`, full `B * C`, and `Cᵀ B C = 0` give nullity `k`. -/
theorem firstcore_part_a_sufficient {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) (hk : 0 < k)
    (hfull : IsFullMatrix (Matrix.of fun v i ↦ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S i)) v))
    (hgram : adjInvGram H S = 0) :
    (addVertices H S).IsCoreGraph ∧ (addVertices H S).adjNullity = k :=
  have hres := (isCoreGraph_addVertices_and_le_adjNullity_iff H S hinv).mpr
    ⟨hk, hgram, fun v ↦ ⟨⟨0, hk⟩, by simpa using (isFullMatrix_iff _).mp hfull v ⟨0, hk⟩⟩⟩
  ⟨hres.1, le_antisymm (adjNullity_addVertices_le H S hinv) hres.2⟩

/-- **Theorem 10(a) (`k = 1`)**: `IsCoreGraph` iff `adjInvGram H S = 0` and `B c₀` is full. -/
theorem firstcore_part_a_fin_one_iff {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (S : Fin 1 → Finset V) [DecidableRel H.Adj] (hinv : IsUnit (H.adjMatrix ℝ).det) :
    (addVertices H S).IsCoreGraph ↔
      adjInvGram H S = 0 ∧ IsFullVector ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 0)) := by
  refine ⟨fun hcore ↦ ?_, fun ⟨hgram, hfull⟩ ↦ ?_⟩
  · obtain ⟨_, hgram, hrow⟩ :=
      (isCoreGraph_addVertices_and_le_adjNullity_iff H S hinv).mp ⟨hcore, hcore.adjNullity_pos⟩
    exact ⟨hgram, (isFullVector_iff _).mpr fun v ↦
      let ⟨i, hi⟩ := hrow v; Fin.fin_one_eq_zero i ▸ hi⟩
  · exact (firstcore_part_a_sufficient H S hinv Nat.one_pos (by
      rw [isFullMatrix_iff]; intro v i; rw [Matrix.of_apply, Fin.fin_one_eq_zero i]
      exact (isFullVector_iff _).mp hfull v) hgram).1

/-- For `k = 0`, `IsFullMatrix (B * C)` and `Cᵀ B C = 0` hold vacuously on `K₂`, not core. -/
theorem firstcore_part_a_k_zero_counterexample :
    let H : SimpleGraph (Fin 2) := ⊤; let S : Fin 0 → Finset (Fin 2) := Fin.elim0
    IsUnit (H.adjMatrix ℝ).det ∧
      IsFullMatrix (Matrix.of fun v i ↦ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S i)) v) ∧
      adjInvGram H S = 0 ∧ ¬ (addVertices H S).IsCoreGraph := by
  classical
  intro H S
  have hinv : IsUnit (H.adjMatrix ℝ).det := by
    rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [H, adjMatrix_apply])
  refine ⟨hinv, by rw [isFullMatrix_iff]; intro _ i; exact Fin.elim0 i,
    by ext i; exact Fin.elim0 i, fun hcore ↦ ?_⟩
  have hpos := hcore.adjNullity_pos; have hle := adjNullity_addVertices_le H S hinv; omega

private def path4Inv : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 1, 0, -1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![-1, 0, 1, 0]]

private lemma path4Inv_mul_adjMatrix : path4Inv * (pathGraph 4).adjMatrix ℝ = 1 := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_four, Matrix.one_apply, path4Inv, adjMatrix_apply, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma isUnit_det_path4 : IsUnit ((pathGraph 4).adjMatrix ℝ).det :=
  isUnit_iff_exists_inv.mpr ⟨path4Inv.det,
    by rw [mul_comm, ← Matrix.det_mul, path4Inv_mul_adjMatrix, Matrix.det_one]⟩

private lemma path4_adjMatrix_inv : ((pathGraph 4).adjMatrix ℝ)⁻¹ = path4Inv :=
  Matrix.inv_eq_left_inv path4Inv_mul_adjMatrix

/-- **Erratum counterexample for Theorem 10(a) (`k = 2`)**: on `pathGraph 4`,
`S = ![{0, 2, 3}, {0, 1, 3}]` gives a connected core graph of nullity `2` with `Cᵀ B C = 0`, yet
`B * C` has zero entries at `(3, 0)` and `(0, 1)`. -/
theorem firstcore_part_a_k_two_counterexample :
    let H : SimpleGraph (Fin 4) := pathGraph 4
    let S : Fin 2 → Finset (Fin 4) := ![{0, 2, 3}, {0, 1, 3}]
    H.Connected ∧ IsUnit (H.adjMatrix ℝ).det ∧ (∀ i : Fin 2, (S i).Nonempty) ∧
      adjInvGram H S = 0 ∧ (addVertices H S).Connected ∧ (addVertices H S).IsCoreGraph ∧
      (addVertices H S).adjNullity = 2 ∧ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 0)) 3 = 0 ∧
      ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 1)) 0 = 0 ∧
      ¬ IsFullMatrix (Matrix.of fun v i ↦ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S i)) v) := by
  intro H S
  have hconn : H.Connected := connected_pathGraph.mpr (by decide)
  have hS_ne : ∀ i : Fin 2, (S i).Nonempty := fun i ↦ by fin_cases i <;> exact ⟨0, by simp [S]⟩
  have hBc0 : (H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 0) = ![-1, 1, 1, 0] := by
    rw [path4_adjMatrix_inv]; ext v
    fin_cases v <;> simp [path4Inv, mulVec, dotProduct, Fin.sum_univ_four, charVec_apply, S]
  have hBc1 : (H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 1) = ![0, 1, 1, -1] := by
    rw [path4_adjMatrix_inv]; ext v
    fin_cases v <;> simp [path4Inv, mulVec, dotProduct, Fin.sum_univ_four, charVec_apply, S]
  have hgram : adjInvGram H S = 0 := by
    ext i j; rw [adjInvGram_apply, charVec_dotProduct]; fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | (rw [hBc0]; simp [S, Finset.sum_insert]) | (rw [hBc1]; simp [S, Finset.sum_insert])
  have hrow : ∀ v : Fin 4, ∃ i : Fin 2, ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S i)) v ≠ 0 := fun
    | 0 | 1 | 2 => ⟨0, by rw [hBc0]; norm_num⟩ | 3 => ⟨1, by rw [hBc1]; norm_num⟩
  have hcore_le := (isCoreGraph_addVertices_and_le_adjNullity_iff H S isUnit_det_path4).mpr
    ⟨by decide, hgram, hrow⟩
  exact ⟨hconn, isUnit_det_path4, hS_ne, hgram, connected_addVertices hconn S hS_ne (by decide),
    hcore_le.1, le_antisymm (adjNullity_addVertices_le H S isUnit_det_path4) hcore_le.2,
    congrFun hBc0 3, congrFun hBc1 0,
    fun hfull ↦ (isFullMatrix_iff _).mp hfull 3 0 (by simp [hBc0])⟩

/-! ### 3. Theorem 10(b) (`firstcore` part (b)): Erratum Mechanism, Nut Graphs, and Repairs -/

/-- Row `.inr i` of `(addVertices H S).adjMatrix ℝ` equals `charVec ((S i).map .inl)`. -/
theorem adjMatrix_addVertices_inr_eq_charVec {V : Type*} {k : ℕ} (H : SimpleGraph V)
    (S : Fin k → Finset V) [DecidableRel (addVertices H S).Adj] (i : Fin k) :
    (addVertices H S).adjMatrix ℝ (.inr i) =
      charVec ((S i).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  ext a; rcases a with v | j <;> simp [adjMatrix_apply, charVec_apply]

/-- `(S i).map .inl` is always duplicate in `addVertices H S`. -/
theorem not_isNonDuplicateSubset_addVertices_map_inl {V : Type*} {k : ℕ} (H : SimpleGraph V)
    (S : Fin k → Finset V) (i : Fin k) :
    ¬ IsNonDuplicateSubset (addVertices H S) ((S i).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  rw [isNonDuplicateSubset_iff]; push Not
  exact ⟨.inr i, (adjMatrix_addVertices_inr_eq_charVec H S i).symm⟩

/-- On `pathGraph 4` (`k = 1`, `S 0 = {0, 1}`), `S 0` avoids every neighborhood in `pathGraph 4`,
yet `adjInvGram ≠ 0` (`adjNullity = 0`, not a core graph) and `(S 0).map .inl` is duplicate. -/
theorem firstcore_part_b_non_core_counterexample :
    let H : SimpleGraph (Fin 4) := pathGraph 4; let S : Fin 1 → Finset (Fin 4) := ![{0, 1}]
    H.Connected ∧ IsUnit (H.adjMatrix ℝ).det ∧ (S 0).Nonempty ∧
      (∀ u : Fin 4, S 0 ≠ H.neighborFinset u) ∧ adjInvGram H S ≠ 0 ∧
      (addVertices H S).adjNullity = 0 ∧ ¬ (addVertices H S).IsCoreGraph ∧
      ¬ IsNonDuplicateSubset (addVertices H S) ((S 0).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  intro H S
  have hBc : (H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S 0) = ![1, 1, 0, -1] := by
    rw [path4_adjMatrix_inv]; ext v
    fin_cases v <;> simp [path4Inv, mulVec, dotProduct, Fin.sum_univ_four, charVec_apply, S]
  have hgram00 : adjInvGram H S 0 0 = 2 := by
    rw [adjInvGram_apply, hBc, charVec_dotProduct]; simp only [S, Matrix.cons_val_zero]
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]; norm_num
  have hbot : LinearMap.ker (adjInvGram H S).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker, mulVecLin_apply] at hy
    have h0 := congrFun hy 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, hgram00, Pi.zero_apply] at h0
    ext i; rw [Fin.fin_one_eq_zero i, Pi.zero_apply]; linarith
  have hnull0 : (addVertices H S).adjNullity = 0 := by
    rw [adjNullity_addVertices_eq_finrank_ker _ _ isUnit_det_path4, hbot, finrank_bot]
  have hnonnbr : ∀ u : Fin 4, S 0 ≠ H.neighborFinset u := fun u heq ↦ by
    have := congrArg (fun T : Finset (Fin 4) ↦ if u = 1 then 2 ∈ T else 0 ∈ T) heq
    fin_cases u <;> simp [S, mem_neighborFinset, H, pathGraph_adj] at this
  refine ⟨connected_pathGraph.mpr (by decide), isUnit_det_path4, ⟨0, by simp [S]⟩, hnonnbr,
    fun h0 ↦ by have := congrFun (congrFun h0 0) 0; rw [hgram00] at this; norm_num at this,
    hnull0, fun hcore ↦ by have := hcore.adjNullity_pos; omega,
    not_isNonDuplicateSubset_addVertices_map_inl H S 0⟩

/-- **Nut-graph decomposition showing raw Theorem 10(b) implies ACK for all nut graphs**: every
nut graph `G` decomposes at any vertex `v` as `addVertices (G - v) ![N_G(v)]`. -/
theorem nutGraph_as_addVertices_non_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsNutGraph) (v : V) :
    let H : SimpleGraph {u : V | u ≠ v} := G.induce {u : V | u ≠ v}
    let S : Fin 1 → Finset {u : V | u ≠ v} := ![Finset.univ.filter (fun u ↦ G.Adj v u.1)]
    IsUnit (H.adjMatrix ℝ).det ∧ (S 0).Nonempty ∧
      (∀ u : {u : V | u ≠ v}, S 0 ≠ H.neighborFinset u) ∧
      Nonempty (addVertices H S ≃g G) ∧
      (addVertices H S).IsCoreGraph ∧ (addVertices H S).adjNullity = 1 := by
  classical
  intro H S
  have hdet := hG.isUnit_det_induce_ne v
  have hdeg : 2 ≤ (G.neighborFinset v).card := hG.two_le_degree v
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hvw₀ : G.Adj v w₀ := (mem_neighborFinset G v w₀).mp hw₀
  have hS_ne : (S 0).Nonempty :=
    ⟨⟨w₀, hvw₀.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀⟩⟩
  have hS_nondup_H : ∀ u : {u : V | u ≠ v}, S 0 ≠ H.neighborFinset u := fun u heq ↦ by
    have hu_nadj : ¬ G.Adj v u.1 := fun hadj ↦ H.loopless.irrefl u
      ((mem_neighborFinset H u u).mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
    have hnbr : ∀ w : V, G.Adj v w ↔ G.Adj u.1 w := fun w ↦ by
      by_cases hwv : w = v
      · rcases hwv with rfl
        exact ⟨fun h ↦ absurd h (G.loopless.irrefl w), fun h ↦ absurd h.symm hu_nadj⟩
      · simpa [S, H, mem_neighborFinset, G.adj_comm] using
          (show (⟨w, hwv⟩ : {x : V | x ≠ v}) ∈ S 0 ↔
            (⟨w, hwv⟩ : {x : V | x ≠ v}) ∈ H.neighborFinset u by rw [heq])
    let x : V → ℝ := Pi.single v 1 + Pi.single u.1 (-1)
    have hx_ne : x ≠ 0 := fun h0 ↦ by have hv := congrFun h0 v; simp [x, u.2.symm] at hv
    have hx_ker : G.adjMatrix ℝ *ᵥ x = 0 := by
      ext w; simp only [mulVec, dotProduct, x, Pi.add_apply, Pi.single_apply, Pi.zero_apply,
        adjMatrix_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, mul_neg,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.adj_comm w v, G.adj_comm w u.1, hnbr w]
      split_ifs <;> norm_num
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw₀]; omega : 0 < ((G.neighborFinset v).erase w₀).card)
    have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (Finset.mem_erase.mp hw₁).2
    have hw₁_ne_u : w₁ ≠ u.1 := fun heq1 ↦ hu_nadj (heq1 ▸ hvw₁)
    exact ((isNutGraph_iff G).mp hG).2.2 x hx_ker hx_ne w₁ (by simp [x, hvw₁.ne.symm, hw₁_ne_u])
  let e : addVertices H S ≃g G :=
    { toFun := fun a ↦ match a with | .inl u => u.1 | .inr _ => v
      invFun := fun w ↦ if hw : w = v then .inr 0 else .inl ⟨w, hw⟩
      left_inv := fun a ↦ by
        cases a with
        | inl u => dsimp; split_ifs with h <;> first | exact absurd h u.2 | rfl
        | inr i => simp [Fin.fin_one_eq_zero i]
      right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw]
      map_rel_iff' := by
        rintro (u₁ | i₁) (u₂ | i₂) <;> simp [H, S, G.adj_comm, Fin.fin_one_eq_zero] }
  exact ⟨hdet, hS_ne, hS_nondup_H, ⟨e⟩, e.isCoreGraph_iff.mpr hG.isCoreGraph,
    e.adjNullity_eq.trans ((isNutGraph_iff G).mp hG).2.1⟩

/-- **Repaired Theorem 10(b) (orthogonal non-duplicate witness)**: if `H.adjMatrix ℝ` is
invertible and `T` is nonempty, non-duplicate, and orthogonal to `(-B cⱼ, eⱼ)`, ACK holds. -/
theorem firstcore_part_b_of_nondup_orth {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) {T : Finset (V ⊕ Fin k)} (hT_ne : T.Nonempty)
    (hT_nondup : IsNonDuplicateSubset (addVertices H S) T)
    (hT_orth : ∀ j : Fin k,
      charVec T ⬝ᵥ Sum.elim (-((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S j))) (Pi.single j (1 : ℝ)) = 0) :
    (addVertices H S).HasAckRowSpaceVec := by
  classical
  rw [hasAckRowSpaceVec_iff_exists_nondup_orth_ker]; refine ⟨T, hT_ne, hT_nondup, fun z hz ↦ ?_⟩
  let b : Fin k → V ⊕ Fin k → ℝ := fun j ↦
    Sum.elim (-((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S j))) (Pi.single j (1 : ℝ))
  have hz_eq : z = ∑ j : Fin k, z (.inr j) • b j := by
    ext a; rcases a with v | i
    · simpa [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg] using
        congrFun ((ker_addVertices_eq_of_isUnit H S hinv z).mp hz).1 v
    · simp [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [hz_eq]; simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [show ∑ a : V ⊕ Fin k, charVec T a * (z (.inr j) * b j a) =
        z (.inr j) * (charVec T ⬝ᵥ b j) from by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ac_rfl,
      hT_orth j, mul_zero]

/-- **Repaired Theorem 10(b) (`V`-supported witness)**: specialization to `T = T₀.map .inl`. -/
theorem firstcore_part_b_of_nondup_orth_inl {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    (hinv : IsUnit (H.adjMatrix ℝ).det) {T₀ : Finset V} (hT_ne : T₀.Nonempty)
    (hT_nondup : IsNonDuplicateSubset (addVertices H S) (T₀.map ⟨Sum.inl, Sum.inl_injective⟩))
    (hT_orth : ∀ j : Fin k, charVec T₀ ⬝ᵥ ((H.adjMatrix ℝ)⁻¹ *ᵥ charVec (S j)) = 0) :
    (addVertices H S).HasAckRowSpaceVec := by
  refine firstcore_part_b_of_nondup_orth H S hinv
    (hT_ne.map (f := ⟨Sum.inl, Sum.inl_injective⟩)) hT_nondup fun j ↦ ?_
  rw [charVec_dotProduct, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Pi.neg_apply, Finset.sum_neg_distrib,
    neg_eq_zero]; simpa [charVec_dotProduct] using hT_orth j

/-- **Repaired Theorem 10(b) (nonsingular Gram matrix)**: when `V ⊕ Fin k` is nonempty and both
`H.adjMatrix ℝ` and `adjInvGram H S` are invertible, `addVertices H S` satisfies ACK. -/
theorem firstcore_part_b_of_isUnit_gram {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj] [Nonempty (V ⊕ Fin k)]
    (hinv : IsUnit (H.adjMatrix ℝ).det) (hM : IsUnit (adjInvGram H S).det) :
    (addVertices H S).HasAckRowSpaceVec := by
  apply hasAckRowSpaceVec_of_adjNullity_eq_zero
  have hbot : LinearMap.ker (adjInvGram H S).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker, mulVecLin_apply] at hy
    calc y = ((adjInvGram H S)⁻¹ * adjInvGram H S) *ᵥ y := by
          rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
      _ = (adjInvGram H S)⁻¹ *ᵥ (adjInvGram H S *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
  rw [adjNullity_addVertices_eq_finrank_ker H S hinv, hbot, finrank_bot]

/-- **Repaired Theorem 10(b) (disjoint pair)**: `(S i ∪ S j).map .inl` witnesses ACK when
`Disjoint (S i) (S j)`, nonempty, avoiding each `S r` and unhit `H`-neighborhoods. -/
theorem firstcore_part_b_repaired_disjoint {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) (S : Fin k → Finset V) [DecidableRel H.Adj]
    {i j : Fin k} (hdisj : Disjoint (S i) (S j)) (hne : (S i ∪ S j).Nonempty)
    (hH_nondup : ∀ u : V, (∃ r : Fin k, u ∈ S r) ∨ H.neighborFinset u ≠ S i ∪ S j)
    (hS_nondup : ∀ r : Fin k, S r ≠ S i ∪ S j) : (addVertices H S).HasAckRowSpaceVec := by
  classical
  let emb : V ↪ V ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  let T : Finset (V ⊕ Fin k) := (S i ∪ S j).map emb
  rw [hasAckRowSpaceVec_iff_exists_nondup_mem_adjRowSpace]; refine ⟨T, hne.map (f := emb), ?_, ?_⟩
  · rw [isNonDuplicateSubset_iff_ne_neighborFinset]; rintro (u | r) heq
    · rcases hH_nondup u with ⟨r, hr⟩ | hne_nbr
      · have hmem : (.inr r : V ⊕ Fin k) ∈ T := by rw [heq]; simp [mem_neighborFinset, hr]
        simp [T, emb] at hmem
      · apply hne_nbr; ext w
        simpa [T, emb, mem_neighborFinset] using
          (show (.inl w : V ⊕ Fin k) ∈ (addVertices H S).neighborFinset (.inl u) ↔
            (.inl w : V ⊕ Fin k) ∈ T by rw [heq])
    · apply hS_nondup r; ext w
      simpa [T, emb, mem_neighborFinset] using
        (show (.inl w : V ⊕ Fin k) ∈ (addVertices H S).neighborFinset (.inr r) ↔
          (.inl w : V ⊕ Fin k) ∈ T by rw [heq])
  · have hsum : charVec T =
        (addVertices H S).adjMatrix ℝ (.inr i) + (addVertices H S).adjMatrix ℝ (.inr j) := by
      rw [adjMatrix_addVertices_inr_eq_charVec, adjMatrix_addVertices_inr_eq_charVec]
      ext a; rcases a with v | r
      · by_cases hvi : v ∈ S i <;> by_cases hvj : v ∈ S j
        · exact absurd hvi (Finset.disjoint_right.mp hdisj hvj)
        all_goals simp [T, emb, charVec_apply, hvi, hvj]
      · simp [T, emb, charVec_apply]
    rw [hsum, adjRowSpace_eq_span_range]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨.inr i, rfl⟩)
      (Submodule.subset_span ⟨.inr j, rfl⟩)

/-- **Repaired Theorem 10(b) (`k = 2`)**: `S r ≠ S 0 ∪ S 1` for nonempty disjoint `S 0, S 1`. -/
theorem firstcore_part_b_repaired_disjoint_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Fin 2 → Finset V) [DecidableRel H.Adj]
    (hdisj : Disjoint (S 0) (S 1)) (h0 : (S 0).Nonempty) (h1 : (S 1).Nonempty)
    (hH_nondup : ∀ u : V, u ∈ S 0 ∪ S 1 ∨ H.neighborFinset u ≠ S 0 ∪ S 1) :
    (addVertices H S).HasAckRowSpaceVec := by
  refine firstcore_part_b_repaired_disjoint H S hdisj
    ⟨h0.choose, Finset.mem_union_left _ h0.choose_spec⟩ (fun u ↦ ?_) (fun r heq ↦ ?_)
  · exact (hH_nondup u).elim
      (fun hu ↦ (Finset.mem_union.mp hu).elim (fun h ↦ .inl ⟨0, h⟩) (fun h ↦ .inl ⟨1, h⟩)) Or.inr
  · fin_cases r <;> [obtain ⟨x, hx⟩ := h1; obtain ⟨x, hx⟩ := h0]
    · exact (Finset.disjoint_left.mp hdisj (heq ▸ Finset.mem_union_right _ hx)) hx
    · exact (Finset.disjoint_left.mp hdisj hx) (heq ▸ Finset.mem_union_left _ hx)

/-! ### 4. Example 6.1 (`fig:multi-example`) -/

/-- Edge finset of the `8`-vertex base graph `H` in Example 6.1 (`0..7` for `1..8`). -/
def ex61BaseEdges : Finset (Sym2 (Fin 8)) :=
  { s(0, 2), s(0, 4), s(0, 5), s(1, 3), s(1, 4), s(1, 5), s(1, 7), s(2, 4),
    s(2, 6), s(2, 7), s(3, 4), s(3, 5), s(3, 6), s(4, 5), s(4, 7), s(5, 7) }

/-- Definitional expansion of `ex61BaseEdges`. -/
theorem ex61BaseEdges_def : ex61BaseEdges = { s(0, 2), s(0, 4), s(0, 5), s(1, 3), s(1, 4),
    s(1, 5), s(1, 7), s(2, 4), s(2, 6), s(2, 7), s(3, 4), s(3, 5), s(3, 6), s(4, 5),
    s(4, 7), s(5, 7) } := by rfl

/-- The `8`-vertex base graph `H` of Example 6.1 (`fig:multi-example`). -/
def ex61BaseGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (ex61BaseEdges : Set (Sym2 (Fin 8)))

/-- Definitional expansion of `ex61BaseGraph`. -/
theorem ex61BaseGraph_def :
    ex61BaseGraph = SimpleGraph.fromEdgeSet (ex61BaseEdges : Set (Sym2 (Fin 8))) := by rfl

/-- Adjacency characterization for `ex61BaseGraph`. -/
@[simp] theorem ex61BaseGraph_adj (u v : Fin 8) :
    ex61BaseGraph.Adj u v ↔ s(u, v) ∈ ex61BaseEdges ∧ u ≠ v := by
  rw [ex61BaseGraph_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `ex61BaseGraph`. -/
instance instDecidableRelEx61BaseGraphAdj : DecidableRel ex61BaseGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ ex61BaseEdges ∧ u ≠ v) (ex61BaseGraph_adj u v).symm

/-- `ex61BaseGraph` is connected. -/
theorem ex61BaseGraph_connected : ex61BaseGraph.Connected := by
  have e : ∀ u v : Fin 8, ex61BaseGraph.Adj u v → ex61BaseGraph.Reachable u v :=
    fun _ _ ↦ Adj.reachable
  have r2 := e 0 2 (by decide); have r4 := e 0 4 (by decide)
  have h0 : ∀ v : Fin 8, ex61BaseGraph.Reachable 0 v := fun v ↦ match v with
    | 0 => .refl 0 | 1 => r4.trans (e 4 1 (by decide)) | 2 => r2
    | 3 => r4.trans (e 4 3 (by decide)) | 4 => r4 | 5 => e 0 5 (by decide)
    | 6 => r2.trans (e 2 6 (by decide)) | 7 => r4.trans (e 4 7 (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Explicit `8 × 8` integer adjacency matrix printed in Example 6.1. -/
def ex61PaperAdjInt : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 1, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 1, 0, 1], ![1, 0, 0, 0, 1, 0, 1, 1],
    ![0, 1, 0, 0, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 1, 0, 1], ![1, 1, 0, 1, 1, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 1, 0, 0]]

/-- `ex61BaseGraph.adjMatrix ℝ` equals `ex61PaperAdjInt.map Int.cast`. -/
theorem ex61BaseGraph_adjMatrix_eq :
    ex61BaseGraph.adjMatrix ℝ = ex61PaperAdjInt.map Int.cast := by
  have h1 : ∀ a b : Fin 8, ex61BaseGraph.Adj a b ↔ ex61PaperAdjInt a b = 1 :=
    fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
  have h01 : ∀ a b : Fin 8, ex61PaperAdjInt a b = 0 ∨ ex61PaperAdjInt a b = 1 :=
    fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
  ext i j; rw [adjMatrix_apply, Matrix.map_apply]; split_ifs with hadj
  · rw [(h1 i j).mp hadj, Int.cast_one]
  · rw [(h01 i j).resolve_right (fun h ↦ hadj ((h1 i j).mpr h)), Int.cast_zero]

/-- Integer matrix `2 * B` for Example 6.1. -/
def ex61InvTwoInt : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![ 4, -2, -1,  1,  1,  2, -1, -4], ![-2,  0,  0,  0,  0,  0,  0,  2],
    ![-1,  0,  1, -1,  0, -1,  1,  2], ![ 1,  0, -1,  1,  0,  1,  1, -2],
    ![ 1,  0,  0,  0, -1,  1,  0,  0], ![ 2,  0, -1,  1,  1,  0, -1, -2],
    ![-1,  0,  1,  1,  0, -1,  1,  0], ![-4,  2,  2, -2,  0, -2,  0,  4]]

/-- Explicit inverse matrix `B = (ex61BaseGraph.adjMatrix ℝ)⁻¹`. -/
noncomputable def ex61Inv : Matrix (Fin 8) (Fin 8) ℝ := (1 / 2 : ℝ) • ex61InvTwoInt.map Int.cast

/-- Definitional expansion of `ex61Inv`. -/
theorem ex61Inv_def : ex61Inv = (1 / 2 : ℝ) • ex61InvTwoInt.map Int.cast := by rfl

/-- Left inverse verification `ex61Inv * ex61BaseGraph.adjMatrix ℝ = 1`. -/
theorem ex61Inv_mul_adjMatrix : ex61Inv * ex61BaseGraph.adjMatrix ℝ = 1 := by
  rw [ex61BaseGraph_adjMatrix_eq, ex61Inv_def, Matrix.smul_mul]
  have hmul : ex61InvTwoInt * ex61PaperAdjInt = Matrix.diagonal (fun _ ↦ (2 : ℤ)) := by decide
  change (1 / 2 : ℝ) • ((ex61InvTwoInt.map (Int.castRingHom ℝ)) *
      (ex61PaperAdjInt.map (Int.castRingHom ℝ))) = 1
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hmul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `(ex61BaseGraph.adjMatrix ℝ)⁻¹` equals `ex61Inv`. -/
theorem ex61BaseGraph_adjMatrix_inv : (ex61BaseGraph.adjMatrix ℝ)⁻¹ = ex61Inv :=
  Matrix.inv_eq_left_inv ex61Inv_mul_adjMatrix

private def ex61Perm : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 1, 6, 4, 5, 7]; invFun := ![2, 3, 0, 1, 5, 6, 4, 7]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def ex61LTwoInt : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 2, 2, 2, 0, 0, 0], ![2, 2, 2, 2, 4, 2, 0, 0],
    ![2, 2, 0, 2, 2, 0, 2, 0], ![0, 2, 2, 0, 1, 0, 1, 2]]

private def ex61UTwoInt : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![2, 0, 0, 0,  2,  0,  2,  2], ![0, 2, 0, 0,  2,  2,  2,  0],
    ![0, 0, 2, 0,  2,  2,  0,  0], ![0, 0, 0, 2,  2,  2,  0,  2],
    ![0, 0, 0, 0, -4, -4,  0, -2], ![0, 0, 0, 0,  0,  4, -4,  2],
    ![0, 0, 0, 0,  0,  0, -4,  0], ![0, 0, 0, 0,  0,  0,  0,  1]]

/-- **Example 6.1 erratum**: `(ex61BaseGraph.adjMatrix ℝ).det = 4` (vs. `-1` in the paper). -/
theorem ex61BaseGraph_det_eq_four : (ex61BaseGraph.adjMatrix ℝ).det = 4 := by
  have hdetL : ex61LTwoInt.det = 256 := by
    rw [Matrix.det_of_isLowerTriangular _ (by decide)]; decide
  have hdetU : ex61UTwoInt.det = 1024 :=
    by rw [Matrix.det_of_isUpperTriangular (by decide)]; decide
  have hmul : ex61LTwoInt * ex61UTwoInt =
      (4 : ℤ) • (ex61PaperAdjInt.submatrix ex61Perm id) := by decide
  have hdet_sub : (ex61PaperAdjInt.submatrix ex61Perm id).det = 4 := by
    have hs := congrArg Matrix.det hmul
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdetL, hdetU] at hs; linarith
  have hdet_int : ex61PaperAdjInt.det = 4 := by
    have hp := Matrix.det_permute ex61Perm ex61PaperAdjInt
    rw [(by decide : Equiv.Perm.sign ex61Perm = 1)] at hp; simpa [hdet_sub] using hp.symm
  rw [ex61BaseGraph_adjMatrix_eq]; change ((Int.castRingHom ℝ).mapMatrix ex61PaperAdjInt).det = 4
  rw [← RingHom.map_det, hdet_int]; norm_num

/-- `ex61BaseGraph.adjMatrix ℝ` is invertible (`IsUnit det`). -/
theorem isUnit_det_ex61BaseGraph : IsUnit (ex61BaseGraph.adjMatrix ℝ).det := by
  rw [ex61BaseGraph_det_eq_four]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Attachment subsets `S₁ = {6, 8}` (`{5, 7}`) and `S₂ = {1, 2}` (`{0, 1}`) of Example 6.1. -/
def ex61S : Fin 2 → Finset (Fin 8) := ![{5, 7}, {0, 1}]

/-- Definitional expansion of `ex61S`. -/
theorem ex61S_def : ex61S = ![{5, 7}, {0, 1}] := by rfl

/-- The `10`-vertex core graph `G` of Example 6.1 (`fig:multi-example`). -/
def ex61Graph : SimpleGraph (Fin 8 ⊕ Fin 2) := addVertices ex61BaseGraph ex61S

/-- Definitional expansion of `ex61Graph`. -/
theorem ex61Graph_def : ex61Graph = addVertices ex61BaseGraph ex61S := by rfl

/-- Adjacency characterization for `ex61Graph`. -/
@[simp] theorem ex61Graph_adj (a b : Fin 8 ⊕ Fin 2) :
    ex61Graph.Adj a b ↔ (addVertices ex61BaseGraph ex61S).Adj a b := by rw [ex61Graph_def]

/-- Decidable adjacency instance for `ex61Graph`. -/
instance instDecidableRelEx61GraphAdj : DecidableRel ex61Graph.Adj :=
  fun a b ↦ decidable_of_iff ((addVertices ex61BaseGraph ex61S).Adj a b) (ex61Graph_adj a b).symm

/-- `ex61Graph` is connected. -/
theorem ex61Graph_connected : ex61Graph.Connected := by
  rw [ex61Graph_def]; exact connected_addVertices ex61BaseGraph_connected ex61S
    (fun i ↦ by fin_cases i <;> simp [ex61S]) (by decide)

/-- Explicit evaluation `B *ᵥ c₁ = (-1, 1, 1/2, -1/2, 1/2, -1, -1/2, 1)` in Example 6.1. -/
theorem ex61Inv_mulVec_S0 : (ex61BaseGraph.adjMatrix ℝ)⁻¹ *ᵥ charVec (ex61S 0) =
    ![-1, 1, 1 / 2, -1 / 2, 1 / 2, -1, -1 / 2, 1] := by
  rw [ex61BaseGraph_adjMatrix_inv, ex61Inv_def]; ext v
  simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_eight, charVec_apply]
  fin_cases v <;> simp [ex61InvTwoInt, ex61S] <;> norm_num

/-- Explicit evaluation `B *ᵥ c₂ = (1, -1, -1/2, 1/2, 1/2, 1, -1/2, -1)` in Example 6.1. -/
theorem ex61Inv_mulVec_S1 : (ex61BaseGraph.adjMatrix ℝ)⁻¹ *ᵥ charVec (ex61S 1) =
    ![1, -1, -1 / 2, 1 / 2, 1 / 2, 1, -1 / 2, -1] := by
  rw [ex61BaseGraph_adjMatrix_inv, ex61Inv_def]; ext v
  simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_eight, charVec_apply]
  fin_cases v <;> simp [ex61InvTwoInt, ex61S] <;> norm_num

/-- Both columns `B *ᵥ c₁` and `B *ᵥ c₂` are full vectors, so `B * C` is a full matrix. -/
theorem ex61BC_isFullMatrix : IsFullMatrix
    (Matrix.of fun v i ↦ ((ex61BaseGraph.adjMatrix ℝ)⁻¹ *ᵥ charVec (ex61S i)) v) := by
  rw [isFullMatrix_iff]; intro v i; rw [Matrix.of_apply]; fin_cases i <;> fin_cases v <;> dsimp
  all_goals first | (rw [ex61Inv_mulVec_S0]; norm_num) | (rw [ex61Inv_mulVec_S1]; norm_num)

/-- Verification of `Cᵀ B C = 0` (`adjInvGram ex61BaseGraph ex61S = 0`) in Example 6.1. -/
theorem ex61Gram_eq_zero : adjInvGram ex61BaseGraph ex61S = 0 := by
  ext i j; rw [adjInvGram_apply, charVec_dotProduct]; fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | (rw [ex61Inv_mulVec_S0]; simp [ex61S, Finset.sum_insert])
    | (rw [ex61Inv_mulVec_S1]; simp [ex61S, Finset.sum_insert])

/-- By Theorem 10(a), `ex61Graph` is a core graph of real adjacency nullity `2`. -/
theorem ex61Graph_isCoreGraph_and_adjNullity :
    ex61Graph.IsCoreGraph ∧ ex61Graph.adjNullity = 2 := by
  rw [ex61Graph_def]; exact firstcore_part_a_sufficient ex61BaseGraph ex61S
    isUnit_det_ex61BaseGraph (by decide) ex61BC_isFullMatrix ex61Gram_eq_zero

/-- First explicit kernel vector `y₁ = (Bc₁, -e₁)` from Example 6.1. -/
noncomputable def ex61KerVec1 : Fin 8 ⊕ Fin 2 → ℝ :=
  Sum.elim ![-1, 1, 1 / 2, -1 / 2, 1 / 2, -1, -1 / 2, 1] ![-1, 0]

/-- Definitional expansion of `ex61KerVec1`. -/
theorem ex61KerVec1_def :
    ex61KerVec1 = Sum.elim ![-1, 1, 1 / 2, -1 / 2, 1 / 2, -1, -1 / 2, 1] ![-1, 0] := by rfl

/-- Second explicit kernel vector `y₂ = (Bc₂, -e₂)` from Example 6.1. -/
noncomputable def ex61KerVec2 : Fin 8 ⊕ Fin 2 → ℝ :=
  Sum.elim ![1, -1, -1 / 2, 1 / 2, 1 / 2, 1, -1 / 2, -1] ![0, -1]

/-- Definitional expansion of `ex61KerVec2`. -/
theorem ex61KerVec2_def :
    ex61KerVec2 = Sum.elim ![1, -1, -1 / 2, 1 / 2, 1 / 2, 1, -1 / 2, -1] ![0, -1] := by rfl

/-- `ex61KerVec1` and `ex61KerVec2` lie in `ker (ex61Graph.adjMatrix ℝ)` and are independent. -/
theorem ex61KerVecs_ker_and_linearIndependent :
    ex61Graph.adjMatrix ℝ *ᵥ ex61KerVec1 = 0 ∧
      ex61Graph.adjMatrix ℝ *ᵥ ex61KerVec2 = 0 ∧
      LinearIndependent ℝ ![ex61KerVec1, ex61KerVec2] := by
  have hmat : ex61Graph.adjMatrix ℝ = (addVertices ex61BaseGraph ex61S).adjMatrix ℝ := by
    ext a b; simp [adjMatrix_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmat]; refine (ker_addVertices_eq_of_isUnit ex61BaseGraph ex61S isUnit_det_ex61BaseGraph
      ex61KerVec1).mpr ⟨?_, by rw [ex61Gram_eq_zero, Matrix.zero_mulVec]⟩
    rw [Fin.sum_univ_two, ex61Inv_mulVec_S0]; ext v; fin_cases v <;> simp [ex61KerVec1]
  · rw [hmat]; refine (ker_addVertices_eq_of_isUnit ex61BaseGraph ex61S isUnit_det_ex61BaseGraph
      ex61KerVec2).mpr ⟨?_, by rw [ex61Gram_eq_zero, Matrix.zero_mulVec]⟩
    rw [Fin.sum_univ_two, ex61Inv_mulVec_S1]; ext v; fin_cases v <;> simp [ex61KerVec2]
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi := congrFun hc (.inr i)
    fin_cases i <;> simpa [Fin.sum_univ_two, ex61KerVec1, ex61KerVec2] using hi

/-- Each `ex61S i` and `ex61S 0 ∪ ex61S 1` avoid every neighborhood of `ex61BaseGraph`. -/
theorem ex61S_non_neighborhoods :
    (∀ i : Fin 2, ∀ u : Fin 8, ex61S i ≠ ex61BaseGraph.neighborFinset u) ∧
      (∀ u : Fin 8, ex61BaseGraph.neighborFinset u ≠ ex61S 0 ∪ ex61S 1) :=
  ⟨fun i u ↦ by fin_cases i <;> fin_cases u <;> decide, fun u ↦ by fin_cases u <;> decide⟩

/-- `ex61Graph` satisfies ACK via `{0, 1, 5, 7}.map .inl`. -/
theorem ex61Graph_hasAckRowSpaceVec : ex61Graph.HasAckRowSpaceVec := by
  rw [ex61Graph_def]; exact firstcore_part_b_repaired_disjoint_two ex61BaseGraph ex61S
    (by simp [ex61S]) ⟨5, by simp [ex61S]⟩ ⟨0, by simp [ex61S]⟩
    (fun u ↦ Or.inr (ex61S_non_neighborhoods.2 u))

/-- `ex61Graph` is a core graph (`IsCoreGraph`) that is not a nut graph (`adjNullity = 2`). -/
theorem ex61Graph_not_isNutGraph : ¬ ex61Graph.IsNutGraph := fun hnut ↦ by
  have := ((isNutGraph_iff ex61Graph).mp hnut).2.1
  have := ex61Graph_isCoreGraph_and_adjNullity.2; omega

end Papers.arxiv_2601_02746
