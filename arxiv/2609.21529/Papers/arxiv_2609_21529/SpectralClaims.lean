module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2609_21529.Defs
public import Papers.arxiv_2609_21529.EquitablePartition

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Claims for `arXiv:2609.21529`

Formalization of the three spectral claims in Section 3 ("Proof of the main result") of
*Spectral Extremal Graphs without a $K_k$-Factor* (`arXiv:2609.21529`):

1. **Spectral radius lower bound for $H_{n,k}$**: equitable partition and quotient matrix of
   `extremalGraph n k`, its characteristic polynomial and evaluation at `n - 2`, and the strict
   lower bound `n - 2 < (extremalGraph n k).adjSpectralRadius` (and hence
   `n - 2 < G.adjSpectralRadius` for any spectral-maximal $K_k$-factor-free graph `G`).
2. **Connectedness of spectral-maximal $K_k$-factor-free graphs**: induced-subgraph spectral
   monotonicity `adjSpectralRadius_induce_le` and connectedness of any spectral-maximal graph
   without a $K_k$-factor (`connected_of_maximal_not_hasCliqueFactor`).
3. **Complete split comparison bound**: equitable quotient of `completeSplitGraph a b` and the
   bound `(completeSplitGraph ((k - 1) * m - 1) (m + 1)).adjSpectralRadius < k * m - 2`.

## Main declarations

- `Papers.arxiv_2609_21529.extremalPartition`
- `Papers.arxiv_2609_21529.extremalQuotientMatrix`
- `Papers.arxiv_2609_21529.sub_two_lt_adjSpectralRadius_extremalGraph`
- `Papers.arxiv_2609_21529.sub_two_lt_adjSpectralRadius_of_maximal`
- `Papers.arxiv_2609_21529.adjSpectralRadius_induce_le`
- `Papers.arxiv_2609_21529.connected_of_maximal_not_hasCliqueFactor`
- `Papers.arxiv_2609_21529.adjSpectralRadius_completeSplitGraph_lt_sub_two`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`):
- Section 3 (`main-15.tex:546-577`): `Claim \ref{lem:lower-spectral}`.
- Section 3 (`main-15.tex:579-591`): `Claim \ref{connectness}`.
- Section 3 (`main-15.tex:616-640`): `Claim \ref{lem:core-spectral}` (complete split bound for
  $J_{m,k}$).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph
open scoped Matrix Polynomial

namespace Papers.arxiv_2609_21529

/-! ### 1. Spectral Radius Lower Bound for $H_{n,k}$ -/

section LowerSpectral

/-- Three-part vertex partition of `extremalGraph n k` sending the isolated $K_1$-vertex to `0`,
the $K_{k-2}$ hub to `1`, and the $K_{n-k+1}$ clique to `2`. -/
@[expose] def extremalPartition (n k : ℕ) :
    Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1) → Fin 3 :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0))

/-- Definitional unfolding of `extremalPartition`. -/
theorem extremalPartition_def (n k : ℕ) :
    extremalPartition n k = Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 0)) :=
  rfl

/-- Value of `extremalPartition` on the hub `Fin (k - 2)`. -/
@[simp, grind =]
theorem extremalPartition_inl (n k : ℕ) (x : Fin (k - 2)) :
    extremalPartition n k (.inl x) = 1 :=
  rfl

/-- Value of `extremalPartition` on the large clique `Fin (n - k + 1)`. -/
@[simp, grind =]
theorem extremalPartition_inr_inl (n k : ℕ) (x : Fin (n - k + 1)) :
    extremalPartition n k (.inr (.inl x)) = 2 :=
  rfl

/-- Value of `extremalPartition` on the $K_1$-vertex `Fin 1`. -/
@[simp, grind =]
theorem extremalPartition_inr_inr (n k : ℕ) (x : Fin 1) :
    extremalPartition n k (.inr (.inr x)) = 0 :=
  rfl

/-- Quotient matrix of `extremalGraph n k` with respect to `extremalPartition n k`. -/
@[expose] def extremalQuotientMatrix (n k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, ((k - 2 : ℕ) : ℝ), 0],
    ![1, ((k - 3 : ℕ) : ℝ), ((n - k + 1 : ℕ) : ℝ)],
    ![0, ((k - 2 : ℕ) : ℝ), ((n - k : ℕ) : ℝ)]]

/-- Definitional unfolding of `extremalQuotientMatrix`. -/
theorem extremalQuotientMatrix_def (n k : ℕ) :
    extremalQuotientMatrix n k =
      ![![0, ((k - 2 : ℕ) : ℝ), 0],
        ![1, ((k - 3 : ℕ) : ℝ), ((n - k + 1 : ℕ) : ℝ)],
        ![0, ((k - 2 : ℕ) : ℝ), ((n - k : ℕ) : ℝ)]] :=
  rfl

/-- Entrywise evaluation of `extremalQuotientMatrix`. -/
theorem extremalQuotientMatrix_apply (n k : ℕ) (i j : Fin 3) :
    extremalQuotientMatrix n k i j =
      ![![0, ((k - 2 : ℕ) : ℝ), 0],
        ![1, ((k - 3 : ℕ) : ℝ), ((n - k + 1 : ℕ) : ℝ)],
        ![0, ((k - 2 : ℕ) : ℝ), ((n - k : ℕ) : ℝ)]] i j :=
  rfl

/-- For `3 ≤ k`, `extremalPartition n k` is surjective onto `Fin 3`. -/
theorem surjective_extremalPartition {n k : ℕ} (hk : 3 ≤ k) :
    Function.Surjective (extremalPartition n k) := by
  intro c
  fin_cases c
  · exact ⟨.inr (.inr 0), rfl⟩
  · exact ⟨.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨0, by omega⟩), rfl⟩

/-- `extremalPartition n k` is an equitable partition of `extremalGraph n k` with quotient
matrix `extremalQuotientMatrix n k`. -/
theorem isEquitablePartition_extremalGraph (n k : ℕ) :
    IsEquitablePartition (extremalGraph n k) (extremalPartition n k)
      (extremalQuotientMatrix n k) := by
  rw [isEquitablePartition_iff]
  intro i b
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases i with a | (a | a) <;> rcases hb with rfl | rfl | rfl
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inl a)).filter
            (fun j ↦ extremalPartition n k j = 0) =
          {.inr (.inr 0)} := by
      ext j
      rcases j with x | (x | x)
      · simp
      · simp
      · simp [Fin.eq_zero x]
    rw [hfilt, Finset.card_singleton]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inl a)).filter
            (fun j ↦ extremalPartition n k j = 1) =
          (Finset.univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j
      rcases j with x | (x | x)
      · simp only [Finset.mem_filter, mem_neighborFinset, extremalGraph_adj,
          extremalPartition_inl, and_true, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
        exact ne_comm
      · simp
      · simp
    rw [hfilt, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [hsub]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inl a)).filter
            (fun j ↦ extremalPartition n k j = 2) =
          Finset.univ.map ⟨fun x ↦ .inr (.inl x),
            Sum.inr_injective.comp Sum.inl_injective⟩ := by
      ext j
      rcases j with x | (x | x) <;> simp
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inl a))).filter
            (fun j ↦ extremalPartition n k j = 0) = ∅ := by
      ext j
      rcases j with x | (x | x) <;> simp
    rw [hfilt, Finset.card_empty]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inl a))).filter
            (fun j ↦ extremalPartition n k j = 1) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j
      rcases j with x | (x | x) <;> simp
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inl a))).filter
            (fun j ↦ extremalPartition n k j = 2) =
          (Finset.univ.erase a).map ⟨fun x ↦ .inr (.inl x),
            Sum.inr_injective.comp Sum.inl_injective⟩ := by
      ext j
      rcases j with x | (x | x)
      · simp
      · simp only [Finset.mem_filter, mem_neighborFinset, extremalGraph_adj,
          extremalPartition_inr_inl, and_true, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Function.Embedding.coeFn_mk, Sum.inr.injEq, Sum.inl.injEq, exists_eq_right]
        exact ne_comm
      · simp
    rw [hfilt, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    have hsub : n - k + 1 - 1 = n - k := by omega
    rw [hsub]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inr a))).filter
            (fun j ↦ extremalPartition n k j = 0) = ∅ := by
      ext j
      rcases j with x | (x | x)
      · simp
      · simp
      · simp [Fin.eq_zero a, Fin.eq_zero x]
    rw [hfilt, Finset.card_empty]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inr a))).filter
            (fun j ↦ extremalPartition n k j = 1) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j
      rcases j with x | (x | x) <;> simp
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [extremalQuotientMatrix_apply]
  · have hfilt :
        ((extremalGraph n k).neighborFinset (.inr (.inr a))).filter
            (fun j ↦ extremalPartition n k j = 2) = ∅ := by
      ext j
      rcases j with x | (x | x) <;> simp
    rw [hfilt, Finset.card_empty]
    simp [extremalQuotientMatrix_apply]

/-- For `3 ≤ k`, the adjacency spectral radius of `extremalGraph n k` equals the real spectral
radius of `extremalQuotientMatrix n k`. -/
theorem adjSpectralRadius_extremalGraph_eq {n k : ℕ} (hk : 3 ≤ k) :
    (extremalGraph n k).adjSpectralRadius = (extremalQuotientMatrix n k).realSpectralRadius :=
  ((isEquitablePartition_extremalGraph n k).connected_realSpectralRadius_eq_adjSpectralRadius
    (connected_extremalGraph hk) (surjective_extremalPartition hk)).symm

/-- Explicit formula for the characteristic polynomial of `extremalQuotientMatrix n k`. -/
theorem charpoly_extremalQuotientMatrix {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    (extremalQuotientMatrix n k).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C ((n : ℝ) + (k : ℝ) - 4) * Polynomial.X +
        Polynomial.C (((k : ℝ) - 2) * ((n : ℝ) - (k : ℝ))) := by
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hk3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) :=
    Nat.cast_sub hkn
  have hnk1 : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, hnk, Nat.cast_one]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, Fin.isValue, Fin.reduceEq]
  simp only [extremalQuotientMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hk2, hk3, hnk1, hnk, map_zero, map_one, map_sub, map_add, map_mul,
    map_ofNat]
  ring

/-- Evaluation of `(extremalQuotientMatrix n k).charpoly` at `n - 2` equals `-(k - 2)^2`. -/
theorem charpoly_extremalQuotientMatrix_eval_sub_two {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    Polynomial.eval ((n : ℝ) - 2) (extremalQuotientMatrix n k).charpoly =
      -(((k : ℝ) - 2) ^ 2) := by
  rw [charpoly_extremalQuotientMatrix hk hkn]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- For `3 ≤ k` and `k ≤ n`, `(n : ℝ) - 2 < (extremalGraph n k).adjSpectralRadius`. -/
theorem sub_two_lt_adjSpectralRadius_extremalGraph {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) - 2) < (extremalGraph n k).adjSpectralRadius := by
  rw [adjSpectralRadius_extremalGraph_eq hk]
  let B := extremalQuotientMatrix n k
  let a : ℝ := (n : ℝ) - 2
  let M : ℝ := (n : ℝ) + (k : ℝ) + 1
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have haM : a ≤ M := by
    dsimp only [a, M]
    linarith
  have ha_neg : Polynomial.eval a B.charpoly < 0 := by
    dsimp only [B, a]
    rw [charpoly_extremalQuotientMatrix_eval_sub_two hk hkn]
    have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    nlinarith
  have hM_pos : 0 < Polynomial.eval M B.charpoly := by
    dsimp only [B, M]
    rw [charpoly_extremalQuotientMatrix hk hkn]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hprod1 : (0 : ℝ) ≤ ((k : ℝ) - 2) * ((n : ℝ) - (k : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (Polynomial.eval a B.charpoly) (Polynomial.eval M B.charpoly) :=
    ⟨ha_neg, hM_pos⟩
  obtain ⟨μ, hμ_mem, hμ_root⟩ :=
    intermediate_value_Ioo haM B.charpoly.continuousOn h0_mem
  have hμ_gt : a < μ := hμ_mem.1
  have hmem_spec : μ ∈ spectrum ℝ B :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_root
  obtain ⟨w, hw_ne, hBw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem_spec
  have hle_rad : μ ≤ B.realSpectralRadius :=
    (le_abs_self μ).trans (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hBw)
  exact lt_of_lt_of_le hμ_gt hle_rad

/-- Any graph `G` of order `n` maximizing `adjSpectralRadius` among $K_k$-factor-free graphs on `V`
satisfies `(n : ℝ) - 2 < G.adjSpectralRadius` for `3 ≤ k ≤ n`. -/
theorem sub_two_lt_adjSpectralRadius_of_maximal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      ¬ HasCliqueFactor H k → H.adjSpectralRadius ≤ G.adjSpectralRadius) :
    ((n : ℝ) - 2) < G.adjSpectralRadius := by
  classical
  have hcard_eq :
      Fintype.card V = Fintype.card (Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1)) := by
    rw [hcard, card_extremalGraph_verts (by omega) hkn]
  let e : V ≃ Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1) := Fintype.equivOfCardEq hcard_eq
  let H : SimpleGraph V := (extremalGraph n k).comap e
  let hIso : H ≃g extremalGraph n k := ⟨e, fun {u v} ↦ Iff.rfl⟩
  have hH_nofac : ¬ HasCliqueFactor H k := by
    rw [Iso.hasCliqueFactor_iff hIso k]
    exact not_hasCliqueFactor_extremalGraph hk
  have hle : H.adjSpectralRadius ≤ G.adjSpectralRadius := hmax H hH_nofac
  rw [hIso.adjSpectralRadius_eq] at hle
  exact lt_of_lt_of_le (sub_two_lt_adjSpectralRadius_extremalGraph hk hkn) hle

end LowerSpectral

/-! ### 2. Connectedness of Spectral-Maximal Graphs -/

section Connectedness

private lemma sum_equiv_set_sumCompl {V : Type*} [Fintype V] (S : Set V) [Fintype S]
    [Fintype (Sᶜ : Set V)] (f : V → ℝ) :
    (∑ u : V, f u) = (∑ u : S, f u.1) + ∑ u : (Sᶜ : Set V), f u.1 := by
  classical
  rw [(Fintype.sum_equiv (Equiv.Set.sumCompl S) (fun u ↦ f (Equiv.Set.sumCompl S u)) f
    (fun _ ↦ rfl)).symm, Fintype.sum_sum_type]
  rfl

/-- The adjacency spectral radius of any induced subgraph `G.induce S` is at most
`G.adjSpectralRadius`. -/
theorem adjSpectralRadius_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  by_cases hS : IsEmpty S
  · rw [SimpleGraph.adjSpectralRadius_isEmpty]
    exact G.adjSpectralRadius_nonneg
  · have : Nonempty S := not_isEmpty_iff.mp hS
    obtain ⟨y, -, hy_unit, hy_eig⟩ :=
      (G.induce S).exists_unit_nonneg_eigenvector_adjSpectralRadius
    let x : V → ℝ := fun u ↦ if hu : u ∈ S then y ⟨u, hu⟩ else 0
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_unit
    have hx_ne : x ≠ 0 := by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hy_ne
      exact Function.ne_iff.mpr ⟨u.1, by simpa [x, u.2] using hu⟩
    have hxx : x ⬝ᵥ x = y ⬝ᵥ y := by
      simp only [dotProduct]
      rw [sum_equiv_set_sumCompl S (fun u ↦ x u * x u)]
      have h1 : (∑ u : S, x u.1 * x u.1) = ∑ u : S, y u * y u :=
        Finset.sum_congr rfl fun u _ ↦ by simp [x, u.2]
      have h2 : (∑ u : (Sᶜ : Set V), x u.1 * x u.1) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hu : u.1 ∉ S := u.2
          simp [x, hu]
      rw [h1, h2, add_zero]
    have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = y ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [sum_equiv_set_sumCompl S (fun u ↦ x u * ∑ v : V, G.adjMatrix ℝ u v * x v)]
      have h2 : (∑ u : (Sᶜ : Set V), x u.1 * ∑ v : V, G.adjMatrix ℝ u.1 v * x v) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hu : u.1 ∉ S := u.2
          simp [x, hu]
      have h1 :
          (∑ u : S, x u.1 * ∑ v : V, G.adjMatrix ℝ u.1 v * x v) =
            ∑ u : S, y u * ∑ v : S, (G.induce S).adjMatrix ℝ u v * y v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hxu : x u.1 = y u := by simp [x, u.2]
        rw [hxu]
        congr 1
        rw [sum_equiv_set_sumCompl S (fun v ↦ G.adjMatrix ℝ u.1 v * x v)]
        have hv2 : (∑ v : (Sᶜ : Set V), G.adjMatrix ℝ u.1 v.1 * x v.1) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            have hv : v.1 ∉ S := v.2
            simp [x, hv]
        have hv1 :
            (∑ v : S, G.adjMatrix ℝ u.1 v.1 * x v.1) =
              ∑ v : S, (G.induce S).adjMatrix ℝ u v * y v :=
          Finset.sum_congr rfl fun v _ ↦ by
            simp [x, v.2, adjMatrix_apply]
        rw [hv1, hv2, add_zero]
      rw [h1, h2, add_zero]
    have hrc : (G.induce S).adjSpectralRadius * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [hxx, hxAx, hy_eig, dotProduct_smul, smul_eq_mul]
    exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hrc

/-- Every graph `G` on a nonempty finite vertex set `V` maximizing `adjSpectralRadius` among
$K_k$-factor-free graphs (for `3 ≤ k`) is connected. -/
theorem connected_of_maximal_not_hasCliqueFactor {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hnofac : ¬ HasCliqueFactor G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      ¬ HasCliqueFactor H k → H.adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.Connected := by
  classical
  by_contra hnotconn
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_unit
  obtain ⟨x₀, hx₀_ne⟩ := Function.ne_iff.mp hx_ne
  let C : Set V := {u : V | G.Reachable x₀ u}
  have hx₀C : x₀ ∈ C := Reachable.refl x₀
  have hC_closed : ∀ {u w : V}, u ∈ C → G.Adj u w → w ∈ C := fun {u w} hu hadj ↦
    hu.trans hadj.reachable
  have hGC_conn : (G.induce C).Connected := by
    have : Nonempty C := ⟨⟨x₀, hx₀C⟩⟩
    refine Connected.mk fun u v ↦ ?_
    obtain ⟨p⟩ := u.2.symm.trans v.2
    have hp : ∀ z ∈ p.support, z ∈ C := fun z hz ↦
      u.2.trans (p.reachable_of_mem_support p.start_mem_support hz)
    exact ⟨p.induce C hp⟩
  let xC : C → ℝ := fun u ↦ x u.1
  have hxC_nn : ∀ u : C, 0 ≤ xC u := fun u ↦ hx_nn u.1
  have hxC_ne : xC ≠ 0 := Function.ne_iff.mpr ⟨⟨x₀, hx₀C⟩, hx₀_ne⟩
  have hxC_eig : (G.induce C).adjMatrix ℝ *ᵥ xC = G.adjSpectralRadius • xC := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsplit :
        (∑ w : V, G.adjMatrix ℝ u.1 w * x w) =
          ∑ w : C, (G.induce C).adjMatrix ℝ u w * xC w := by
      rw [sum_equiv_set_sumCompl C (fun w ↦ G.adjMatrix ℝ u.1 w * x w)]
      have h2 : (∑ w : (Cᶜ : Set V), G.adjMatrix ℝ u.1 w.1 * x w.1) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          have hadj : ¬ G.Adj u.1 w.1 := fun h ↦ w.2 (hC_closed u.2 h)
          simp [adjMatrix_apply, hadj]
      have h1 :
          (∑ w : C, G.adjMatrix ℝ u.1 w.1 * x w.1) =
            ∑ w : C, (G.induce C).adjMatrix ℝ u w * xC w :=
        Finset.sum_congr rfl fun w _ ↦ by
          simp [xC, adjMatrix_apply]
      rw [h1, h2, add_zero]
    rw [← hsplit]
    simpa [xC, Matrix.mulVec, dotProduct] using congrFun hx_eig u.1
  have hρ_eq : G.adjSpectralRadius = (G.induce C).adjSpectralRadius :=
    hGC_conn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hxC_nn hxC_ne hxC_eig
  have hex_y₀ : ∃ y₀ : V, y₀ ∉ C := by
    by_contra hall
    push Not at hall
    apply hnotconn
    exact Connected.mk fun u v ↦ (hall u).symm.trans (hall v)
  obtain ⟨y₀, hy₀C⟩ := hex_y₀
  have hxy_ne : x₀ ≠ y₀ := fun heq ↦ hy₀C (heq ▸ hx₀C)
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(x₀, y₀)}
  have hG'_adj : ∀ u v : V, G'.Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ s(u, v) = s(x₀, y₀)) := by
    intro u v
    simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      and_comm]
  have hcliq_sub : ∀ s : Finset V, G'.IsNClique k s → G.IsNClique k s := by
    intro s hs
    refine ⟨fun u hu v hv huv ↦ ?_, hs.2⟩
    rcases (hG'_adj u v).mp (hs.1 hu hv huv) with hadj | ⟨-, hsym⟩
    · exact hadj
    · have hmem : x₀ ∈ s ∧ y₀ ∈ s := by
        have h1 : x₀ ∈ s(x₀, y₀) := Sym2.mem_mk_left x₀ y₀
        have h2 : y₀ ∈ s(x₀, y₀) := Sym2.mem_mk_right x₀ y₀
        rw [← hsym, Sym2.mem_iff] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      have hcard_er : 1 ≤ ((s.erase x₀).erase y₀).card := by
        have hx₀s : x₀ ∈ s := hmem.1
        have hy₀s : y₀ ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hxy_ne.symm, hmem.2⟩
        rw [Finset.card_erase_of_mem hy₀s, Finset.card_erase_of_mem hx₀s, hs.2]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
      rw [Finset.mem_erase, Finset.mem_erase] at hz
      have hzx₀ : z ≠ x₀ := hz.2.1
      have hzy₀ : z ≠ y₀ := hz.1
      have hzs : z ∈ s := hz.2.2
      have hzx_adj : G.Adj x₀ z := by
        rcases (hG'_adj x₀ z).mp (hs.1 hmem.1 hzs hzx₀.symm) with h | ⟨-, hsym'⟩
        · exact h
        · have hyz : y₀ ∈ s(x₀, z) := hsym'.symm ▸ Sym2.mem_mk_right x₀ y₀
          rw [Sym2.mem_iff] at hyz
          rcases hyz with rfl | rfl
          · exact absurd rfl hxy_ne
          · exact absurd rfl hzy₀.symm
      have hzy_adj : G.Adj z y₀ := by
        rcases (hG'_adj z y₀).mp (hs.1 hzs hmem.2 hzy₀) with h | ⟨-, hsym'⟩
        · exact h
        · have hxz : x₀ ∈ s(z, y₀) := hsym'.symm ▸ Sym2.mem_mk_left x₀ y₀
          rw [Sym2.mem_iff] at hxz
          rcases hxz with rfl | rfl
          · exact absurd rfl hzx₀.symm
          · exact absurd rfl hxy_ne
      exact absurd (hx₀C.trans (hzx_adj.reachable.trans hzy_adj.reachable)) hy₀C
  have hG'_nofac : ¬ HasCliqueFactor G' k := by
    intro hfac
    apply hnofac
    rw [hasCliqueFactor_iff] at hfac ⊢
    obtain ⟨m, P, hdisj, hunion, hcliq⟩ := hfac
    exact ⟨m, P, hdisj, hunion, fun i ↦ hcliq_sub (P i) (hcliq i)⟩
  let C' : Set V := insert y₀ C
  have hx₀C' : x₀ ∈ C' := Set.mem_insert_of_mem y₀ hx₀C
  have hy₀C' : y₀ ∈ C' := Set.mem_insert y₀ C
  have hG'C'_conn : (G'.induce C').Connected := by
    have : Nonempty C' := ⟨⟨x₀, hx₀C'⟩⟩
    let x₀' : C' := ⟨x₀, hx₀C'⟩
    have hreach : ∀ u : C', (G'.induce C').Reachable x₀' u := by
      intro u
      rcases u.2 with huy | huC
      · have hadj : (G'.induce C').Adj x₀' u := by
          rw [induce_adj, hG'_adj]
          exact Or.inr ⟨huy ▸ hxy_ne, huy ▸ rfl⟩
        exact hadj.reachable
      · obtain ⟨p⟩ := huC
        have hp : ∀ z ∈ p.support, z ∈ C' := fun z hz ↦
          Set.mem_insert_of_mem y₀ (hx₀C.trans (p.reachable_of_mem_support p.start_mem_support hz))
        exact ⟨(p.mapLe (le_sup_left : G ≤ G')).induce C'
          (fun z hz ↦ hp z (by simpa [Walk.support_map] using hz))⟩
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  let S₀ : Set C' := {u : C' | u.1 ∈ C}
  have hS₀_ne : S₀.Nonempty := ⟨⟨x₀, hx₀C'⟩, hx₀C⟩
  have hS₀_lt : S₀ ≠ Set.univ := by
    intro heq
    have hmem : (⟨y₀, hy₀C'⟩ : C') ∈ S₀ := by rw [heq]; trivial
    exact hy₀C hmem
  let eS : (G'.induce C').induce S₀ ≃g G.induce C :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, Set.mem_insert_of_mem y₀ u.2⟩, u.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, induce_adj, hG'_adj]
        constructor
        · exact fun h ↦ Or.inl h
        · rintro (h | ⟨-, hsym⟩)
          · exact h
          · have hyu : y₀ ∈ s(u.1.1, v.1.1) := hsym.symm ▸ Sym2.mem_mk_right x₀ y₀
            rw [Sym2.mem_iff] at hyu
            rcases hyu with hyu | hyv
            · exact absurd (hyu ▸ u.2) hy₀C
            · exact absurd (hyv ▸ v.2) hy₀C }
  have hlt_ind :
      ((G'.induce C').induce S₀).adjSpectralRadius < (G'.induce C').adjSpectralRadius :=
    hG'C'_conn.adjSpectralRadius_induce_lt_of_ssubset hS₀_ne hS₀_lt
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius :=
    calc G.adjSpectralRadius
        = (G.induce C).adjSpectralRadius := hρ_eq
      _ = ((G'.induce C').induce S₀).adjSpectralRadius := eS.adjSpectralRadius_eq.symm
      _ < (G'.induce C').adjSpectralRadius := hlt_ind
      _ ≤ G'.adjSpectralRadius := adjSpectralRadius_induce_le G' C'
  exact absurd (hmax G' hG'_nofac) (not_le_of_gt hlt)

end Connectedness

/-! ### 3. Complete Split Graph Spectral Bound -/

section CompleteSplitBound

/-- Two-part vertex partition of `completeSplitGraph a b` separating the `Fin a` clique (`0`)
from the `Fin b` independent set (`1`). -/
@[expose] def splitPartition (a b : ℕ) : Fin a ⊕ Fin b → Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `splitPartition`. -/
theorem splitPartition_def (a b : ℕ) :
    splitPartition a b = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) :=
  rfl

/-- Value of `splitPartition` on the clique part `Fin a`. -/
@[simp, grind =]
theorem splitPartition_inl (a b : ℕ) (x : Fin a) :
    splitPartition a b (.inl x) = 0 :=
  rfl

/-- Value of `splitPartition` on the independent part `Fin b`. -/
@[simp, grind =]
theorem splitPartition_inr (a b : ℕ) (y : Fin b) :
    splitPartition a b (.inr y) = 1 :=
  rfl

/-- Quotient matrix of `completeSplitGraph a b` with respect to `splitPartition a b`. -/
@[expose] def splitQuotientMatrix (a b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![((a - 1 : ℕ) : ℝ), (b : ℝ)], ![(a : ℝ), 0]]

/-- Definitional unfolding of `splitQuotientMatrix`. -/
theorem splitQuotientMatrix_def (a b : ℕ) :
    splitQuotientMatrix a b = ![![((a - 1 : ℕ) : ℝ), (b : ℝ)], ![(a : ℝ), 0]] :=
  rfl

/-- Entrywise evaluation of `splitQuotientMatrix`. -/
theorem splitQuotientMatrix_apply (a b : ℕ) (i j : Fin 2) :
    splitQuotientMatrix a b i j = ![![((a - 1 : ℕ) : ℝ), (b : ℝ)], ![(a : ℝ), 0]] i j :=
  rfl

/-- For `1 ≤ a` and `1 ≤ b`, `splitPartition a b` is surjective onto `Fin 2`. -/
theorem surjective_splitPartition {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Surjective (splitPartition a b) := by
  intro c
  fin_cases c
  · exact ⟨.inl ⟨0, ha⟩, rfl⟩
  · exact ⟨.inr ⟨0, hb⟩, rfl⟩

/-- `splitPartition a b` is an equitable partition of `completeSplitGraph a b` with quotient
matrix `splitQuotientMatrix a b`. -/
theorem isEquitablePartition_completeSplitGraph (a b : ℕ) :
    IsEquitablePartition (completeSplitGraph a b) (splitPartition a b)
      (splitQuotientMatrix a b) := by
  rw [isEquitablePartition_iff]
  intro i c
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases i with x | y <;> rcases hc with rfl | rfl
  · have hfilt :
        ((completeSplitGraph a b).neighborFinset (.inl x)).filter
            (fun j ↦ splitPartition a b j = 0) =
          (Finset.univ.erase x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j
      rcases j with z | z
      · simp only [Finset.mem_filter, mem_neighborFinset, completeSplitGraph_adj,
          splitPartition_inl, and_true, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
        exact ne_comm
      · simp
    rw [hfilt, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
    simp [splitQuotientMatrix_apply]
  · have hfilt :
        ((completeSplitGraph a b).neighborFinset (.inl x)).filter
            (fun j ↦ splitPartition a b j = 1) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext j
      rcases j with z | z <;> simp
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [splitQuotientMatrix_apply]
  · have hfilt :
        ((completeSplitGraph a b).neighborFinset (.inr y)).filter
            (fun j ↦ splitPartition a b j = 0) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j
      rcases j with z | z <;> simp
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [splitQuotientMatrix_apply]
  · have hfilt :
        ((completeSplitGraph a b).neighborFinset (.inr y)).filter
            (fun j ↦ splitPartition a b j = 1) = ∅ := by
      ext j
      rcases j with z | z <;> simp
    rw [hfilt, Finset.card_empty]
    simp [splitQuotientMatrix_apply]

/-- For `1 ≤ a` and `1 ≤ b`, the adjacency spectral radius of `completeSplitGraph a b` equals the
real spectral radius of `splitQuotientMatrix a b`. -/
theorem adjSpectralRadius_completeSplitGraph_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeSplitGraph a b).adjSpectralRadius = (splitQuotientMatrix a b).realSpectralRadius :=
  ((isEquitablePartition_completeSplitGraph a b).connected_realSpectralRadius_eq_adjSpectralRadius
    (connected_completeSplitGraph ha) (surjective_splitPartition ha hb)).symm

/-- Explicit formula for the characteristic polynomial of `splitQuotientMatrix a b` when `1 ≤ a`. -/
theorem charpoly_splitQuotientMatrix {a b : ℕ} (ha : 1 ≤ a) :
    (splitQuotientMatrix a b).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((a : ℝ) - 1) * Polynomial.X -
        Polynomial.C ((a : ℝ) * (b : ℝ)) := by
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, Fin.isValue, Fin.reduceEq]
  simp only [splitQuotientMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ha1, map_zero, map_sub, map_one, map_mul]
  ring

/-- For integers `k ≥ 3` and `m ≥ 2 * k - 1`, the adjacency spectral radius of the complete split
comparison graph `completeSplitGraph ((k - 1) * m - 1) (m + 1)` is strictly less than
`((k * m : ℕ) : ℝ) - 2`. -/
theorem adjSpectralRadius_completeSplitGraph_lt_sub_two {k m : ℕ} (hk : 3 ≤ k)
    (hm : 2 * k - 1 ≤ m) :
    (completeSplitGraph ((k - 1) * m - 1) (m + 1)).adjSpectralRadius <
      ((k * m : ℕ) : ℝ) - 2 := by
  let a : ℕ := (k - 1) * m - 1
  let b : ℕ := m + 1
  have hm_ge5 : 5 ≤ m := by omega
  have hkm1 : 1 ≤ (k - 1) * m := by
    have hk2 : 2 ≤ k - 1 := by omega
    have hmul : 2 * 5 ≤ (k - 1) * m := Nat.mul_le_mul hk2 hm_ge5
    omega
  have ha_ge1 : 1 ≤ a := by
    have hk2 : 2 ≤ k - 1 := by omega
    have hmul : 2 * 5 ≤ (k - 1) * m := Nat.mul_le_mul hk2 hm_ge5
    dsimp only [a]
    omega
  have hb_ge1 : 1 ≤ b := by omega
  rw [adjSpectralRadius_completeSplitGraph_eq ha_ge1 hb_ge1]
  let B := splitQuotientMatrix a b
  have hB_nn : ∀ i j : Fin 2, 0 ≤ B i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B, splitQuotientMatrix_apply]
  obtain ⟨r, hr0, hρ, v, -, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB_nn
  have hr_eq : B.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (B.map (↑) : Matrix (Fin 2) (Fin 2) ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hr_root : B.charpoly.IsRoot r :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩)
  have hr_poly : r ^ 2 - ((a : ℝ) - 1) * r - (a : ℝ) * (b : ℝ) = 0 := by
    have hcp := congrArg (Polynomial.eval r) (charpoly_splitQuotientMatrix (b := b) ha_ge1)
    have h0 : Polynomial.eval r B.charpoly = 0 := hr_root
    rw [h0] at hcp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hcp
    exact hcp.symm
  let θ : ℝ := ((k * m : ℕ) : ℝ) - 2
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_real : 2 * (k : ℝ) - 1 ≤ (m : ℝ) := by
    have : 2 * k - 1 ≤ m := hm
    have h2k : 1 ≤ 2 * k := by omega
    have hcast : ((2 * k - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact hcast
  have ha_real : (a : ℝ) = ((k : ℝ) - 1) * (m : ℝ) - 1 := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [a]
    rw [Nat.cast_sub hkm1, Nat.cast_mul, hk1, Nat.cast_one]
  have hb_real : (b : ℝ) = (m : ℝ) + 1 := by
    dsimp only [b]
    rw [Nat.cast_add, Nat.cast_one]
  have hθ_real : θ = (k : ℝ) * (m : ℝ) - 2 := by
    dsimp only [θ]
    rw [Nat.cast_mul]
  have hθ_poly :
      θ ^ 2 - ((a : ℝ) - 1) * θ - (a : ℝ) * (b : ℝ) =
        (m : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) + 1 := by
    rw [hθ_real, ha_real, hb_real]
    ring
  have hθ_pos : 0 < θ ^ 2 - ((a : ℝ) - 1) * θ - (a : ℝ) * (b : ℝ) := by
    rw [hθ_poly]
    have hmk : (k : ℝ) ≤ (m : ℝ) := by linarith
    nlinarith
  have hdiff :
      (r - θ) * (r + θ - ((a : ℝ) - 1)) =
        (r ^ 2 - ((a : ℝ) - 1) * r - (a : ℝ) * (b : ℝ)) -
          (θ ^ 2 - ((a : ℝ) - 1) * θ - (a : ℝ) * (b : ℝ)) := by
    ring
  have hprod_neg : (r - θ) * (r + θ - ((a : ℝ) - 1)) < 0 := by
    linarith [hdiff, hr_poly, hθ_pos]
  have hsecond_pos : 0 < r + θ - ((a : ℝ) - 1) := by
    have hθa : θ - ((a : ℝ) - 1) = (m : ℝ) := by
      rw [hθ_real, ha_real]
      ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    linarith
  have hr_lt : r < θ := by
    nlinarith
  rwa [hr_eq]

end CompleteSplitBound

end Papers.arxiv_2609_21529
