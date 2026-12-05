module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_04341.JacobiTrudiMaster
public import Papers.arxiv_2609_04341.SymmetricMatrices

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.Young.Partitions

/-!
# Aggregated `3 × 3` matrix formula and algorithmic complexity

Formalizes Section 6.1 (`eq:d3-aggregated`) and Section 7 (`thm:complexity`, `eq:max-block-size`,
`eq:general-complexity`, `eq:general-memory`) of `arXiv:2609.04341`:

1. **Aggregated `3 × 3` Schatten-norm matrix formula (`eq:d3-aggregated`)**: connects
   `twoRowPolyRep` from `JacobiTrudiMaster` with the explicit Kronecker-product matrix realization
   `symPowerMatrix` from `SymmetricMatrices`, yielding the exact key-aggregated matrix sum over
   `d3AggregatedKeys n`.
2. **Sparsity, partition counts, and block-order asymptotics (`eq:max-block-size`)**: proves
   at-most-one-nonzero-per-column sparsity of `sparseCoeffMatrix d k`, bounds
   `#(ActivePartitions d n) ≤ (n + 1)^(d - 1)`, relates `jtBlockOrder` to
   `Module.finrank ℂ (BPolyRep d lam r σ).obj`, and establishes `N_max = O(n^{(d - 1)^2})`.
3. **Worst-case complexity and storage (`thm:complexity`, `eq:general-complexity`,
   `eq:general-memory`)**: defines explicit stagewise operation counts `denseOnlineOps` and storage
   costs `sequentialDenseStorage` and `cachedDenseStorage` for direct dense evaluation (including
   determinant elimination via `cor:det-master`), proving `O(n^{3(d - 1)^2 + d - 1})` time and
   `O(n^{2(d - 1)^2})` storage (sequentially for all `d ≥ 1`, and with full symmetric-power
   caching for `d = 1` or `d ≥ 3`), plus the `d = 3` specialization `O(n^{14})` and `O(n^8)`.

## Main declarations

* `Phi_p_twoRowPolyRep_eq_matrix`, `Delta_twoRowPolyRep_eq_matrix`,
  `schattenRpow_linCombTensorPower_fin_three_aggregated`, `d3AggregatedKeys_mem_sum_eq`:
  explicit `3 × 3` aggregated matrix identity `eq:d3-aggregated`.
* `card_support_col_sparseCoeffMatrix_le_one`, `card_activePartitions_le`,
  `card_activePartitions_isBigO`, `jtBlockOrder`, `jtBlockOrder_eq_finrank_BPolyRep`,
  `maxBlockOrder`, `maxBlockOrder_isBigO`: sparsity and `eq:max-block-size`.
* `activeSymDegrees`, `sparseEvalOps`, `blockTermsOps`, `denseOnlineOps`,
  `sequentialDenseStorage`, `cachedDenseStorage`, `denseOnlineOps_isBigO`,
  `sequentialDenseStorage_isBigO`, `cachedDenseStorage_isBigO`,
  `not_cachedDenseStorage_isBigO_fin_two`, `denseComplexity_fin_three`:
  `thm:complexity` (`eq:general-complexity`, `eq:general-memory`).

## Source correspondence

Corresponds to `final_version.tex`, Section 6.1 (`L766–781`)
and Section 7 (`L809–888`):
* `\label{eq:d3-aggregated}`: `schattenRpow_linCombTensorPower_fin_three_aggregated`.
* `\label{eq:max-block-size}`: `maxBlockOrder`, `maxBlockOrder_isBigO`.
* `\label{thm:complexity}`, `\label{eq:general-memory}`:
  `denseOnlineOps_isBigO`, `sequentialDenseStorage_isBigO`, `cachedDenseStorage_isBigO`,
  `not_cachedDenseStorage_isBigO_fin_two`, `denseComplexity_fin_three`.

## Formalization notes

* Simultaneous symmetric-power caching (`final_version.tex:864–866`): while `thm:complexity` holds
  for all `d ≥ 1` sequentially (`sequentialDenseStorage_isBigO`), simultaneously caching all
  symmetric powers across `activeSymDegrees d n` preserves `O(n^{2(d - 1)^2})` only for `d = 1` or
  `d ≥ 3` (`cachedDenseStorage_isBigO`). For `d = 2` and `1 ≤ s`, simultaneous caching fails
  `O(n^2)` (`not_cachedDenseStorage_isBigO_fin_two`). See `Papers/arxiv_2609_04341/README.md`
  (`## Formalization Notes`).
-/

public section

open Filter
open scoped Asymptotics Kronecker Matrix Nat

namespace Papers.arxiv_2609_04341

section D3AggregatedMatrix

/-- Matrix bridge for `Phi_p` on `twoRowPolyRep d m u v`:
`Φ_p(twoRowPolyRep d m u v) = ‖∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i))‖_p^p`. -/
theorem Phi_p_twoRowPolyRep_eq_matrix {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    (m u v : ℕ) :
    Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep d m u v)) =
      Matrix.schattenNorm p
        (∑ i : Fin s, (t i * (A i).det ^ m) •
          ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i)))) ^ p := by
  obtain ⟨e⟩ := nonempty_equiv_twoRowPolyRep d m u v
  rw [Phi_p_eq_of_equiv A t p _ _ e]
  exact Phi_p_detPower_symPower_tprod_eq_matrix A t hp m u v

/-- Matrix bridge for `Delta` on `twoRowPolyRep d m u v`:
`Δ(twoRowPolyRep d m u v) = det(∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i)))`. -/
theorem Delta_twoRowPolyRep_eq_matrix {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (m u v : ℕ) :
    Delta A t (polyRep_isPolynomialRep (twoRowPolyRep d m u v)) =
      (∑ i : Fin s, (t i * (A i).det ^ m) •
        ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i)))).det := by
  obtain ⟨e⟩ := nonempty_equiv_twoRowPolyRep d m u v
  rw [Delta_eq_of_equiv A t _ _ e]
  exact Delta_detPower_symPower_tprod_eq_matrix A t m u v

/-- **Aggregated `3 × 3` matrix formula (`eq:d3-aggregated`)**:
`‖∑_i t_i A_i^{⊗ n}‖_p^p = ∑_{(m,u,v)} c_{m,u,v} ‖∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i))‖_p^p`
summed solely over keys with nonzero integer weight `c_{m,u,v}`. -/
theorem schattenRpow_linCombTensorPower_fin_three_aggregated {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ k ∈ d3AggregatedKeys n,
        (d3AggregatedWeight n k.1 k.2.1 k.2.2 : ℝ) *
          Matrix.schattenNorm p
            (∑ i : Fin s, (t i * (A i).det ^ k.1) •
              ((symPowerMatrix 3 k.2.1 (A i)) ⊗ₖ (symPowerMatrix 3 k.2.2 (A i)))) ^ p := by
  let f : ℕ → ℕ → ℕ → ℝ := fun m u v ↦
    Matrix.schattenNorm p
      (∑ i : Fin s, (t i * (A i).det ^ m) •
        ((symPowerMatrix 3 u (A i)) ⊗ₖ (symPowerMatrix 3 v (A i)))) ^ p
  have hagg := sum_d3AggregatedKeys_eq (α := ℝ) n f
  simp only [zsmul_eq_mul] at hagg
  rw [hagg, schattenRpow_linCombTensorPower_fin_three A t n hp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  dsimp only [f]
  rw [detTwistExp_succ]
  congr 1
  rw [Phi_p_twoRowPolyRep_eq_matrix A t hp]
  by_cases hb :
      (YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 = 0
  · rw [ite_eq_left hb, ite_eq_right (by omega)]
  · rw [ite_eq_right hb, ite_eq_left (Nat.pos_of_ne_zero hb),
      Phi_p_twoRowPolyRep_eq_matrix A t hp]

/-- Every key `(m, u, v)` in `d3AggregatedKeys n` satisfies `u + v + 3 * m = n`. -/
theorem d3AggregatedKeys_mem_sum_eq {n : ℕ} {k : ℕ × ℕ × ℕ} (hk : k ∈ d3AggregatedKeys n) :
    k.2.1 + k.2.2 + 3 * k.1 = n := by
  rw [d3AggregatedKeys_def, Finset.mem_filter] at hk
  obtain ⟨lam, _, hmem⟩ := Finset.mem_biUnion.mp hk.1
  let μ := YoungDiagram.ofPartition lam.1
  have hcard : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 = n := by
    have h := YoungDiagram.card_eq_sum_range_rowLen μ lam.2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [← h, YoungDiagram.card_ofPartition]
  have h01 := μ.rowLen_anti 0 1 (by omega)
  have h12 := μ.rowLen_anti 1 2 (by omega)
  dsimp only [μ] at hcard h01 h12 hmem
  split_ifs at hmem with hb
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · rw [h1]; dsimp only; omega
    · rw [h2]; dsimp only; omega
  · simp only [Finset.mem_singleton] at hmem
    rw [hmem]
    dsimp only
    omega

end D3AggregatedMatrix

section SparsityAndBlockBounds

private lemma rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Every nonzero entry `(p, γ)` of `sparseCoeffMatrix d k` satisfies row-sum `α` and column-sum
`β` matching `γ`. -/
theorem sparseCoeffMatrix_ne_zero_implies {d k : ℕ} {α β : occVectors d k}
    {γ : gammaIndices d k} (h : sparseCoeffMatrix d k (α, β) γ ≠ 0) :
    (∀ u : Fin d, ∑ v : Fin d, γ.1 (u, v) = α.1 u) ∧
      (∀ v : Fin d, ∑ u : Fin d, γ.1 (u, v) = β.1 v) := by
  classical
  rw [sparseCoeffMatrix_apply] at h
  have hsum :
      (∑ E ∈ contingencyTables α.1 β.1,
        if (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1 then
          (matrixFactorial E : ℂ)⁻¹
        else 0) ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨E, hE, hEne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hEeq : (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1 := by
    by_contra hne
    simp [hne] at hEne
  obtain ⟨hrow, hcol⟩ := mem_contingencyTables.mp hE
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · simpa [← hEeq] using hrow u
  · simpa [← hEeq] using hcol v

/-- **Column sparsity of `sparseCoeffMatrix`**: each column `γ` of `C_{d,k}` has at most one
nonzero entry. -/
theorem card_support_col_sparseCoeffMatrix_le_one (d k : ℕ) (γ : gammaIndices d k) :
    (Finset.univ.filter fun p : occVectors d k × occVectors d k ↦
      sparseCoeffMatrix d k p γ ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  have h1 := sparseCoeffMatrix_ne_zero_implies (Finset.mem_filter.mp hp₁).2
  have h2 := sparseCoeffMatrix_ne_zero_implies (Finset.mem_filter.mp hp₂).2
  refine Prod.ext (Subtype.ext <| funext fun u ↦ ?_) (Subtype.ext <| funext fun v ↦ ?_)
  · exact (h1.1 u).symm.trans (h2.1 u)
  · exact (h1.2 v).symm.trans (h2.2 v)

/-- Polynomial upper bound on active partitions: for `1 ≤ d`,
`#(ActivePartitions d n) ≤ (n + 1)^(d - 1)`. -/
theorem card_activePartitions_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Fintype.card (ActivePartitions d n) ≤ (n + 1) ^ (d - 1) := by
  let f : ActivePartitions d n → (Fin (d - 1) → Fin (n + 1)) := fun lam j ↦
    ⟨(YoungDiagram.ofPartition lam.1).rowLen j.1, by
      have hle : (YoungDiagram.ofPartition lam.1).rowLen j.1 ≤
          (YoungDiagram.ofPartition lam.1).card :=
        rowLen_le_card _ _
      rw [YoungDiagram.card_ofPartition] at hle
      omega⟩
  have hfinj : Function.Injective f := by
    intro lam₁ lam₂ hfeq
    let μ₁ := YoungDiagram.ofPartition lam₁.1
    let μ₂ := YoungDiagram.ofPartition lam₂.1
    have hlt : ∀ i < d - 1, μ₁.rowLen i = μ₂.rowLen i := fun i hi ↦
      congrArg Fin.val (congrFun hfeq ⟨i, hi⟩)
    have hsum₁ : ∑ i ∈ Finset.range d, μ₁.rowLen i = n := by
      rw [← YoungDiagram.card_eq_sum_range_rowLen μ₁ lam₁.2, YoungDiagram.card_ofPartition]
    have hsum₂ : ∑ i ∈ Finset.range d, μ₂.rowLen i = n := by
      rw [← YoungDiagram.card_eq_sum_range_rowLen μ₂ lam₂.2, YoungDiagram.card_ofPartition]
    have hsplit₁ :
        ∑ i ∈ Finset.range d, μ₁.rowLen i =
          (∑ i ∈ Finset.range (d - 1), μ₁.rowLen i) + μ₁.rowLen (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
    have hsplit₂ :
        ∑ i ∈ Finset.range d, μ₂.rowLen i =
          (∑ i ∈ Finset.range (d - 1), μ₂.rowLen i) + μ₂.rowLen (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
    have hprefix :
        ∑ i ∈ Finset.range (d - 1), μ₁.rowLen i = ∑ i ∈ Finset.range (d - 1), μ₂.rowLen i :=
      Finset.sum_congr rfl fun i hi ↦ hlt i (Finset.mem_range.mp hi)
    have hlast : μ₁.rowLen (d - 1) = μ₂.rowLen (d - 1) := by omega
    have hrows : μ₁.rowLen = μ₂.rowLen := funext fun i ↦ by
      rcases lt_trichotomy i (d - 1) with hi | rfl | hi
      · exact hlt i hi
      · exact hlast
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam₁.2.trans (by omega)),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (lam₂.2.trans (by omega))]
    exact Subtype.ext (YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective hrows))
  calc
    Fintype.card (ActivePartitions d n)
      ≤ Fintype.card (Fin (d - 1) → Fin (n + 1)) := Fintype.card_le_of_injective f hfinj
    _ = (n + 1) ^ (d - 1) := by simp

private lemma nat_add_const_pow_isBigO (c k : ℕ) :
    (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) ^ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ k := by
  refine Asymptotics.IsBigO.of_bound ((1 + c : ℝ) ^ k) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n + c : ℝ) ≤ (1 + c : ℝ) * (n : ℝ) := by nlinarith
  have hp : ((n + c : ℕ) : ℝ) ^ k ≤ ((1 + c : ℝ) * (n : ℝ)) ^ k := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hle k
  rw [mul_pow] at hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hp

/-- Asymptotic partition count bound: for any fixed `d`,
`#{λ ⊢ n : ℓ(λ) ≤ d} = O(n^{d - 1})`. -/
theorem card_activePartitions_isBigO (d : ℕ) :
    (fun n : ℕ ↦ (Fintype.card (ActivePartitions d n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hemp : IsEmpty (ActivePartitions 0 n) := ⟨fun lam ↦ by
      have hc : (YoungDiagram.ofPartition lam.1).card = 0 := by
        rw [YoungDiagram.card_eq_sum_range_rowLen _ lam.2, Finset.range_zero, Finset.sum_empty]
      rw [YoungDiagram.card_ofPartition] at hc
      omega⟩
    simp [Fintype.card_eq_zero]
  · refine Asymptotics.IsBigO.trans ?_ (nat_add_const_pow_isBigO 1 (d - 1))
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : (Fintype.card (ActivePartitions d n) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (d - 1) := by
      exact_mod_cast card_activePartitions_le hd n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    exact hle

/-- Symmetric-power dimension polynomial bound: `symDim d k ≤ (k + d - 1) ^ (d - 1)`. -/
theorem symDim_le_pow (d k : ℕ) :
    symDim d k ≤ (k + d - 1) ^ (d - 1) := by
  rw [symDim_def]
  exact Nat.choose_le_pow _ _

/-- Order of the matrix block `B_{λ,σ}(A)` (`0` when any Jacobi–Trudi exponent is negative). -/
def jtBlockOrder (d : ℕ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) : ℕ :=
  if ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j then
    ∏ j : Fin r, symDim d (jacobiTrudiExp (reducedDiagram d lam) r σ j).toNat
  else 0

/-- Definitional expansion of `jtBlockOrder`. -/
theorem jtBlockOrder_def (d : ℕ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    jtBlockOrder d lam r σ =
      if ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j then
        ∏ j : Fin r, symDim d (jacobiTrudiExp (reducedDiagram d lam) r σ j).toNat
      else 0 :=
  (rfl)

/-- Exact identification of `jtBlockOrder` with `Module.finrank ℂ (BPolyRep d lam r σ).obj`
when `1 ≤ d`. -/
theorem jtBlockOrder_eq_finrank_BPolyRep {d : ℕ} (hd : 1 ≤ d) (lam : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    jtBlockOrder d lam r σ = Module.finrank ℂ (BPolyRep d lam r σ).obj :=
  (finrank_BPolyRep hd lam r σ).symm

/-- Maximum dense matrix order `N_max` across all active partitions `λ ⊢ n` (`ℓ(λ) ≤ d`) and
Jacobi–Trudi permutations `σ ∈ S_{ℓ(μ)}`. -/
noncomputable def maxBlockOrder (d n : ℕ) : ℕ :=
  Finset.univ.sup fun lam : ActivePartitions d n ↦
    Finset.univ.sup fun σ : Equiv.Perm
        (Fin ((reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0)) ↦
      jtBlockOrder d (YoungDiagram.ofPartition lam.1) _ σ

/-- Definitional expansion of `maxBlockOrder`. -/
theorem maxBlockOrder_def (d n : ℕ) :
    maxBlockOrder d n =
      Finset.univ.sup fun lam : ActivePartitions d n ↦
        Finset.univ.sup fun σ : Equiv.Perm
            (Fin ((reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0)) ↦
          jtBlockOrder d (YoungDiagram.ofPartition lam.1) _ σ :=
  (rfl)

private theorem jacobiTrudiExp_reducedDiagram_le {d n : ℕ} (lam : ActivePartitions d n)
    {r : ℕ} (hr : r ≤ d - 1) (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    jacobiTrudiExp (reducedDiagram d (YoungDiagram.ofPartition lam.1)) r σ j ≤ (n + d : ℤ) := by
  rw [jacobiTrudiExp_def]
  have hrow : (reducedDiagram d (YoungDiagram.ofPartition lam.1)).rowLen j.1 ≤ n := by
    have h1 := rowLen_le_card
      (reducedDiagram d (YoungDiagram.ofPartition lam.1)) j.1
    have h2 : (reducedDiagram d (YoungDiagram.ofPartition lam.1)).card ≤ n := by
      have hc := card_reducedDiagram_add lam.2
      rw [YoungDiagram.card_ofPartition] at hc
      omega
    exact h1.trans h2
  have hsig : (σ j : ℕ) < r := (σ j).isLt
  omega

private theorem jtBlockOrder_le {d n : ℕ} (hd : 1 ≤ d) (lam : ActivePartitions d n)
    {r : ℕ} (hr : r ≤ d - 1) (σ : Equiv.Perm (Fin r)) :
    jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ≤ (n + 2 * d) ^ ((d - 1) ^ 2) := by
  rw [jtBlockOrder]
  split_ifs with h
  · have hfac (j : Fin r) :
        symDim d (jacobiTrudiExp (reducedDiagram d (YoungDiagram.ofPartition lam.1)) r σ j).toNat ≤
          (n + 2 * d) ^ (d - 1) := by
      have hexp := jacobiTrudiExp_reducedDiagram_le lam hr σ j
      have hnat :
          (jacobiTrudiExp (reducedDiagram d (YoungDiagram.ofPartition lam.1)) r σ j).toNat ≤
            n + d := by
        omega
      refine (symDim_le_pow d _).trans ?_
      exact Nat.pow_le_pow_left (by omega) _
    have hprod :
        (∏ j : Fin r,
            symDim d
              (jacobiTrudiExp (reducedDiagram d (YoungDiagram.ofPartition lam.1)) r σ j).toNat) ≤
          ((n + 2 * d) ^ (d - 1)) ^ r := by
      calc
        ∏ j : Fin r, _ ≤ ∏ _j : Fin r, (n + 2 * d) ^ (d - 1) :=
          Finset.prod_le_prod fun j _ ↦ hfac j
        _ = ((n + 2 * d) ^ (d - 1)) ^ r := by simp
    refine hprod.trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_le_mul_left (d - 1) hr)
  · exact Nat.zero_le _

/-- Explicit polynomial bound for `maxBlockOrder d n` (`1 ≤ d`). -/
theorem maxBlockOrder_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    maxBlockOrder d n ≤ (n + 2 * d) ^ ((d - 1) ^ 2) := by
  rw [maxBlockOrder]
  refine Finset.sup_le fun lam _ ↦ Finset.sup_le fun σ _ ↦ ?_
  exact jtBlockOrder_le hd lam (reducedDiagram_colLen_le d _) σ

/-- **Maximum block order (`eq:max-block-size`)**: for fixed `d`,
`N_max = O(n^{(d - 1)^2})`. -/
theorem maxBlockOrder_isBigO (d : ℕ) :
    (fun n : ℕ ↦ (maxBlockOrder d n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((d - 1) ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hemp : IsEmpty (ActivePartitions 0 n) := ⟨fun lam ↦ by
      have hc : (YoungDiagram.ofPartition lam.1).card = 0 := by
        rw [YoungDiagram.card_eq_sum_range_rowLen _ lam.2, Finset.range_zero, Finset.sum_empty]
      rw [YoungDiagram.card_ofPartition] at hc
      omega⟩
    have h0 : maxBlockOrder 0 n = 0 := by
      rw [maxBlockOrder, Finset.univ_eq_empty, Finset.sup_empty]
      rfl
    simp [h0]
  · refine Asymptotics.IsBigO.trans ?_ (nat_add_const_pow_isBigO (2 * d) ((d - 1) ^ 2))
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : (maxBlockOrder d n : ℝ) ≤ ((n + 2 * d : ℕ) : ℝ) ^ ((d - 1) ^ 2) := by
      exact_mod_cast maxBlockOrder_le hd n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    exact hle

end SparsityAndBlockBounds

section ComplexityBounds

/-- Set of all symmetric-power degrees `μ_j - j + σ(j)` requested across active Jacobi–Trudi
blocks for dimension `d` and tensor power `n`. -/
noncomputable def activeSymDegrees (d n : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (ActivePartitions d n)).biUnion fun lam ↦
    let μ := reducedDiagram d (YoungDiagram.ofPartition lam.1)
    let r := μ.colLen 0
    (Finset.univ : Finset (Equiv.Perm (Fin r))).biUnion fun σ ↦
      if ∀ j : Fin r, 0 ≤ jacobiTrudiExp μ r σ j then
        Finset.univ.image fun j : Fin r ↦ (jacobiTrudiExp μ r σ j).toNat
      else ∅

private theorem mem_activeSymDegrees_le {d n k : ℕ} (hk : k ∈ activeSymDegrees d n) :
    k ≤ n + d := by
  rw [activeSymDegrees, Finset.mem_biUnion] at hk
  obtain ⟨lam, _, hmem⟩ := hk
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨σ, _, hjmem⟩ := hmem
  split_ifs at hjmem with h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hjmem
    have hexp := jacobiTrudiExp_reducedDiagram_le lam (reducedDiagram_colLen_le d _) σ j
    omega
  · simp at hjmem

private theorem activeSymDegrees_fin_one (n : ℕ) : activeSymDegrees 1 n = ∅ := by
  ext k
  simp only [activeSymDegrees, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rintro ⟨lam, σ, hk⟩
  have hcol : (reducedDiagram 1 (YoungDiagram.ofPartition lam.1)).colLen 0 = 0 :=
    Nat.eq_zero_of_le_zero (reducedDiagram_colLen_le 1 _)
  split_ifs at hk
  · obtain ⟨j, -, -⟩ := Finset.mem_image.mp hk
    exact absurd j.isLt (by omega)
  · simp at hk

private theorem sum_gammaIndices_activeSymDegrees_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ k ∈ activeSymDegrees d n, (gammaIndices d k).card ≤
      Nat.choose (n + d + d * d) (d * d) := by
  have hd2 : 1 ≤ d * d := Nat.mul_pos hd hd
  have hsub : activeSymDegrees d n ⊆ Finset.range (n + d + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_activeSymDegrees_le hk))
  calc
    ∑ k ∈ activeSymDegrees d n, (gammaIndices d k).card
      ≤ ∑ k ∈ Finset.range (n + d + 1), (gammaIndices d k).card :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ k ∈ Finset.range (n + d + 1), Nat.choose (k + (d * d - 1)) (d * d - 1) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [card_gammaIndices hd k, Nat.add_sub_assoc hd2]
    _ = Nat.choose (n + d + (d * d - 1) + 1) (d * d - 1 + 1) := by
        simpa [add_assoc] using Nat.sum_range_add_choose (n + d) (d * d - 1)
    _ = Nat.choose (n + d + d * d) (d * d) := by
        rw [show d * d - 1 + 1 = d * d by omega]
        congr 1
        omega

/-- Arithmetic operations for the online sparse symmetric-power evaluation phase
(`eq:sparse-evaluation`). -/
noncomputable def sparseEvalOps (d s n : ℕ) : ℕ :=
  if d ≤ 1 then s
  else s * (d * d * (n + d) + ∑ k ∈ activeSymDegrees d n, (d * d + 2) * (gammaIndices d k).card)

/-- Arithmetic operations across all active partitions and Jacobi–Trudi terms (computing `f^λ`,
assembling `∑ t_i B_{λ,σ}(A_i)`, and computing dense SVD or Gaussian elimination of order
`N = jtBlockOrder`). -/
noncomputable def blockTermsOps (d s n : ℕ) : ℕ :=
  ∑ lam : ActivePartitions d n,
    ((if d ≤ 1 then 1 else n + d * d + d * (n + d)) +
      ∑ σ : Equiv.Perm (Fin ((reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0)),
        let N := jtBlockOrder d (YoungDiagram.ofPartition lam.1) _ σ
        if N = 0 then 1 else s * d * N * N + N ^ 3 + 1)

/-- Worst-case online arithmetic operation count (`Steps (1)–(5)` of `sec:complexity`) for fixed
`d, s`, excluding offline generation of `sparseCoeffMatrix d k`. -/
noncomputable def denseOnlineOps (d s n : ℕ) : ℕ :=
  sparseEvalOps d s n + blockTermsOps d s n + 1

/-- Sequential peak dense-matrix storage (`eq:general-memory`) holding the `s` inputs, up to
`d - 1` active symmetric-power factor matrices for the current term, and `s + 2` dense workspace
blocks of order `maxBlockOrder d n`. -/
noncomputable def sequentialDenseStorage (d s n : ℕ) : ℕ :=
  s * d * d + (s * d + s + 2) * maxBlockOrder d n ^ 2

/-- Peak dense-matrix storage when ALL symmetric-power matrices requested across `activeSymDegrees`
are retained simultaneously in cache (`L864–865`). -/
noncomputable def cachedDenseStorage (d s n : ℕ) : ℕ :=
  sequentialDenseStorage d s n + s * ∑ k ∈ activeSymDegrees d n, symDim d k ^ 2

private lemma two_le_exp_bound (d : ℕ) (hd : 2 ≤ d) :
    d * d ≤ 3 * (d - 1) ^ 2 + (d - 1) ∧ d ≤ 3 * (d - 1) ^ 2 + (d - 1) := by
  have h1 : d * d ≤ 3 * (d - 1) ^ 2 + (d - 1) := by
    zify [show 1 ≤ d by omega]
    nlinarith
  have h2 : d ≤ 3 * (d - 1) ^ 2 + (d - 1) := by
    zify [show 1 ≤ d by omega]
    nlinarith
  exact ⟨h1, h2⟩

private lemma blockTermsOps_le {d : ℕ} (hd : 1 ≤ d) (s n : ℕ) :
    blockTermsOps d s n ≤
      (n + 1) ^ (d - 1) *
        ((if d ≤ 1 then 1 else n + d * d + d * (n + d)) +
          Nat.factorial (d - 1) * ((s * d + 1) * maxBlockOrder d n ^ 3 + 1)) := by
  rw [blockTermsOps]
  have hcard : Fintype.card (ActivePartitions d n) ≤ (n + 1) ^ (d - 1) :=
    card_activePartitions_le hd n
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
      ((if d ≤ 1 then 1 else n + d * d + d * (n + d)) +
        Nat.factorial (d - 1) * ((s * d + 1) * maxBlockOrder d n ^ 3 + 1)) fun lam _ ↦ ?_) ?_
  · refine add_le_add le_rfl ?_
    let r := (reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0
    have hr : r ≤ d - 1 := reducedDiagram_colLen_le d _
    have hperm :
        (∑ σ : Equiv.Perm (Fin r),
            let N := jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ
            if N = 0 then 1 else s * d * N * N + N ^ 3 + 1) ≤
          Nat.factorial (d - 1) * ((s * d + 1) * maxBlockOrder d n ^ 3 + 1) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _
          ((s * d + 1) * maxBlockOrder d n ^ 3 + 1) fun σ _ ↦ ?_) ?_
      · dsimp only
        have hN : jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ≤ maxBlockOrder d n := by
          rw [maxBlockOrder]
          refine le_trans ?_ (Finset.le_sup (f := fun l : ActivePartitions d n ↦
            Finset.univ.sup fun τ : Equiv.Perm
                (Fin ((reducedDiagram d (YoungDiagram.ofPartition l.1)).colLen 0)) ↦
              jtBlockOrder d (YoungDiagram.ofPartition l.1) _ τ) (Finset.mem_univ lam))
          exact Finset.le_sup (Finset.mem_univ σ)
        split_ifs with h0
        · omega
        · have hN1 : 1 ≤ jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ :=
            Nat.pos_of_ne_zero h0
          have hsq :
              jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ *
                  jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ≤
                maxBlockOrder d n ^ 3 := by
            have h3 : jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 2 ≤
                jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 3 := by
              calc
                _ = jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 2 * 1 := by ring
                _ ≤ jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 2 *
                    jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ :=
                  Nat.mul_le_mul_left _ hN1
                _ = _ := by ring
            have hcube : jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 3 ≤
                maxBlockOrder d n ^ 3 := Nat.pow_le_pow_left hN 3
            simpa [sq] using h3.trans hcube
          calc
            s * d * jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ *
                  jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ +
                jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 3 + 1
              = s * d * (jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ *
                  jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ) +
                jtBlockOrder d (YoungDiagram.ofPartition lam.1) r σ ^ 3 + 1 := by ring
            _ ≤ s * d * maxBlockOrder d n ^ 3 + maxBlockOrder d n ^ 3 + 1 :=
              by gcongr
            _ = (s * d + 1) * maxBlockOrder d n ^ 3 + 1 := by ring
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.factorial_le hr)
    exact hperm
  · rw [Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard

/-- Helper lemma: `(f : ℕ → ℝ)` bounded by `C * (n + B)^k` is `O(n^k)` as `n → ∞`. -/
private lemma isBigO_pow_atTop_of_nat_le {f : ℕ → ℕ} (B k : ℕ) (C : ℕ)
    (hf : ∀ n : ℕ, f n ≤ C * (n + B) ^ k) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ k := by
  have h1 : (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ ((n + B : ℕ) : ℝ) ^ k := by
    refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : (f n : ℝ) ≤ (C : ℝ) * ((n + B : ℕ) : ℝ) ^ k := by exact_mod_cast hf n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hle
  exact h1.trans (nat_add_const_pow_isBigO B k)

/-- **Theorem `thm:complexity` (`eq:general-complexity`, `L846–857`)**:
for fixed `d ≥ 1` and `s`, a direct dense implementation of `eq:master-formula` (or dense
determinant elimination at generic inputs via `cor:det-master`) has worst-case online arithmetic
complexity `O(n^{3(d - 1)^2 + d - 1})`. -/
theorem denseOnlineOps_isBigO {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    (fun n : ℕ ↦ (denseOnlineOps d s n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 * (d - 1) ^ 2 + (d - 1)) := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    refine isBigO_pow_atTop_of_nat_le 1 0 (s + (s + 4) + 1) fun n ↦ ?_
    have hblk := blockTermsOps_le (d := 1) le_rfl s n
    have hmax := maxBlockOrder_le (d := 1) le_rfl n
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one, le_refl, ↓reduceIte,
      one_mul] at hblk hmax
    have hpow : maxBlockOrder 1 n ^ 3 ≤ 1 := by
      simpa using Nat.pow_le_pow_left hmax 3
    have hsparse : sparseEvalOps 1 s n = s := by simp [sparseEvalOps]
    dsimp only [denseOnlineOps]
    nlinarith
  · have ⟨hexp1, hexp2⟩ := two_le_exp_bound d hd2
    have hdnot : ¬d ≤ 1 := by omega
    let E := 3 * (d - 1) ^ 2 + (d - 1)
    let B := 2 * d + d * d + 1
    have hsparse : ∀ n : ℕ, sparseEvalOps d s n ≤
        s * (d * d + (d * d + 2) + 1) * (n + B) ^ E := fun n ↦ by
      rw [sparseEvalOps, ite_eq_right hdnot]
      have hlin : d * d * (n + d) ≤ d * d * (n + B) ^ E := by
        have h1 : n + d ≤ (n + B) ^ 1 := by rw [pow_one]; omega
        have h2 : (n + B) ^ 1 ≤ (n + B) ^ E :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul_left _ (h1.trans h2)
      have hsum :
          ∑ k ∈ activeSymDegrees d n, (d * d + 2) * (gammaIndices d k).card ≤
            (d * d + 2) * (n + B) ^ E := by
        rw [← Finset.mul_sum]
        have hc := (sum_gammaIndices_activeSymDegrees_le hd n).trans
          (Nat.choose_le_pow (n + d + d * d) (d * d))
        have hp1 : (n + d + d * d) ^ (d * d) ≤ (n + B) ^ (d * d) :=
          Nat.pow_le_pow_left (by omega) _
        have hp2 : (n + B) ^ (d * d) ≤ (n + B) ^ E :=
          Nat.pow_le_pow_right (by omega) hexp1
        exact Nat.mul_le_mul_left _ (hc.trans (hp1.trans hp2))
      have htot := Nat.add_le_add hlin hsum
      calc
        s * (d * d * (n + d) + ∑ k ∈ activeSymDegrees d n, (d * d + 2) * (gammaIndices d k).card)
          ≤ s * (d * d * (n + B) ^ E + (d * d + 2) * (n + B) ^ E) := Nat.mul_le_mul_left _ htot
        _ ≤ s * (d * d + (d * d + 2) + 1) * (n + B) ^ E := by
          have : d * d * (n + B) ^ E + (d * d + 2) * (n + B) ^ E ≤
              (d * d + (d * d + 2) + 1) * (n + B) ^ E := by nlinarith
          nlinarith
    have hblk : ∀ n : ℕ, blockTermsOps d s n ≤
        ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) * (n + B) ^ E := by
      intro n
      have h1 := blockTermsOps_le hd s n
      rw [ite_eq_right hdnot] at h1
      have hpart : (n + 1) ^ (d - 1) ≤ (n + B) ^ (d - 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hlin :
          n + d * d + d * (n + d) ≤ (2 * d + d * d + 1) * (n + B) ^ (3 * (d - 1) ^ 2) := by
        have hnb : n + d * d + d * (n + d) ≤ (d + 1) * (n + B) := by
          dsimp only [B]
          nlinarith
        have h3pos : 1 ≤ 3 * (d - 1) ^ 2 := by
          zify [show 1 ≤ d by omega]
          nlinarith
        have hp : n + B ≤ (n + B) ^ (3 * (d - 1) ^ 2) := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < n + B) h3pos
        calc
          n + d * d + d * (n + d) ≤ (d + 1) * (n + B) := hnb
          _ ≤ (2 * d + d * d + 1) * (n + B) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (2 * d + d * d + 1) * (n + B) ^ (3 * (d - 1) ^ 2) :=
            Nat.mul_le_mul_left _ hp
      have hmax : maxBlockOrder d n ^ 3 ≤ (n + B) ^ (3 * (d - 1) ^ 2) := by
        have hm := Nat.pow_le_pow_left (maxBlockOrder_le hd n) 3
        rw [← pow_mul] at hm
        have hmul : (d - 1) ^ 2 * 3 = 3 * (d - 1) ^ 2 := mul_comm _ _
        rw [hmul] at hm
        exact hm.trans (Nat.pow_le_pow_left (by omega) _)
      have hone : 1 ≤ (n + B) ^ (3 * (d - 1) ^ 2) := Nat.one_le_pow _ _ (by omega)
      have hinner :
          n + d * d + d * (n + d) +
              Nat.factorial (d - 1) * ((s * d + 1) * maxBlockOrder d n ^ 3 + 1) ≤
            ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) *
              (n + B) ^ (3 * (d - 1) ^ 2) := by
        calc
          _ ≤ (2 * d + d * d + 1) * (n + B) ^ (3 * (d - 1) ^ 2) +
              Nat.factorial (d - 1) * ((s * d + 1) * (n + B) ^ (3 * (d - 1) ^ 2) +
                (n + B) ^ (3 * (d - 1) ^ 2)) := by gcongr
          _ = _ := by ring
      calc
        blockTermsOps d s n
          ≤ (n + B) ^ (d - 1) * (((2 * d + d * d + 1) +
              Nat.factorial (d - 1) * ((s * d + 1) + 1)) * (n + B) ^ (3 * (d - 1) ^ 2)) :=
            h1.trans (Nat.mul_le_mul hpart hinner)
        _ = ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) *
            ((n + B) ^ (3 * (d - 1) ^ 2) * (n + B) ^ (d - 1)) := by ring
        _ = ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) * (n + B) ^ E := by
            rw [← pow_add]
    refine isBigO_pow_atTop_of_nat_le B E
        (s * (d * d + (d * d + 2) + 1) +
          ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) + 1) fun n ↦ ?_
    have honeE : 1 ≤ (n + B) ^ E := Nat.one_le_pow _ _ (by omega)
    calc
      denseOnlineOps d s n = sparseEvalOps d s n + blockTermsOps d s n + 1 := rfl
      _ ≤ s * (d * d + (d * d + 2) + 1) * (n + B) ^ E +
          ((2 * d + d * d + 1) + Nat.factorial (d - 1) * ((s * d + 1) + 1)) * (n + B) ^ E +
          1 * (n + B) ^ E := by
        rw [one_mul]
        exact Nat.add_le_add (Nat.add_le_add (hsparse n) (hblk n)) honeE
      _ = _ := by ring

/-- **Theorem `thm:complexity` (`eq:general-memory`, sequential dense storage)**:
for fixed `d ≥ 1` and `s`, sequential processing of the Jacobi–Trudi terms uses peak dense-matrix
storage `O(n^{2(d - 1)^2})`. -/
theorem sequentialDenseStorage_isBigO {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    (fun n : ℕ ↦ (sequentialDenseStorage d s n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 * (d - 1) ^ 2) := by
  refine isBigO_pow_atTop_of_nat_le (2 * d + 1) (2 * (d - 1) ^ 2)
      (s * d * d + (s * d + s + 2)) fun n ↦ ?_
  have h1 : 1 ≤ (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) := Nat.one_le_pow _ _ (by omega)
  have hmax_le : maxBlockOrder d n ≤ (n + (2 * d + 1)) ^ ((d - 1) ^ 2) :=
    (maxBlockOrder_le hd n).trans (Nat.pow_le_pow_left (by omega) ((d - 1) ^ 2))
  have hmax : maxBlockOrder d n ^ 2 ≤ (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) := by
    have hm := Nat.pow_le_pow_left hmax_le 2
    rwa [← pow_mul, mul_comm ((d - 1) ^ 2) 2] at hm
  calc
    sequentialDenseStorage d s n
      = s * d * d + (s * d + s + 2) * maxBlockOrder d n ^ 2 := rfl
    _ ≤ s * d * d * (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) +
        (s * d + s + 2) * (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) := by
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hmax)
      exact Nat.le_mul_of_pos_right _ h1
    _ = (s * d * d + (s * d + s + 2)) * (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) := by ring

/-- **Theorem `thm:complexity` (`eq:general-memory`, cached symmetric powers)**:
for `d = 1` or `3 ≤ d`, caching all requested symmetric powers simultaneously adds lower-order
storage `O(n^{2d - 1}) ⊆ O(n^{2(d - 1)^2})` and preserves the peak dense storage bound
`O(n^{2(d - 1)^2})`. -/
theorem cachedDenseStorage_isBigO {d : ℕ} (hd : d = 1 ∨ 3 ≤ d) (s : ℕ) :
    (fun n : ℕ ↦ (cachedDenseStorage d s n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 * (d - 1) ^ 2) := by
  rcases hd with rfl | hd3
  · have hseq : ∀ n : ℕ, cachedDenseStorage 1 s n = sequentialDenseStorage 1 s n := fun n ↦ by
      simp [cachedDenseStorage, activeSymDegrees_fin_one]
    simp_rw [hseq]
    exact sequentialDenseStorage_isBigO le_rfl s
  · have hd1 : 1 ≤ d := by omega
    have h2d : 1 ≤ 2 * d := by omega
    have hexp : 2 * d - 1 ≤ 2 * (d - 1) ^ 2 := by
      zify [hd1, h2d]
      nlinarith
    have hcache :
        (fun n : ℕ ↦ ((s * ∑ k ∈ activeSymDegrees d n, symDim d k ^ 2 : ℕ) : ℝ)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (2 * (d - 1) ^ 2) := by
      refine isBigO_pow_atTop_of_nat_le (2 * d + 1) (2 * (d - 1) ^ 2) s fun n ↦ ?_
      have hsub : activeSymDegrees d n ⊆ Finset.range (n + d + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_activeSymDegrees_le hk))
      have hterm : ∀ k ∈ Finset.range (n + d + 1), symDim d k ^ 2 ≤
          (n + (2 * d + 1)) ^ (2 * (d - 1)) := fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have hs : symDim d k ≤ (n + (2 * d + 1)) ^ (d - 1) :=
          (symDim_le_pow d k).trans (Nat.pow_le_pow_left (by omega) (d - 1))
        have hp := Nat.pow_le_pow_left hs 2
        rwa [← pow_mul, mul_comm (d - 1) 2] at hp
      have hsum :
          ∑ k ∈ activeSymDegrees d n, symDim d k ^ 2 ≤
            (n + d + 1) * (n + (2 * d + 1)) ^ (2 * (d - 1)) := by
        calc
          ∑ k ∈ activeSymDegrees d n, symDim d k ^ 2
            ≤ ∑ k ∈ Finset.range (n + d + 1), symDim d k ^ 2 :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ ∑ _k ∈ Finset.range (n + d + 1), (n + (2 * d + 1)) ^ (2 * (d - 1)) :=
              Finset.sum_le_sum hterm
          _ = (n + d + 1) * (n + (2 * d + 1)) ^ (2 * (d - 1)) := by simp
      have hpow :
          (n + d + 1) * (n + (2 * d + 1)) ^ (2 * (d - 1)) ≤
            (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) := by
        have h1 : n + d + 1 ≤ n + (2 * d + 1) := by omega
        calc
          _ ≤ (n + (2 * d + 1)) ^ 1 * (n + (2 * d + 1)) ^ (2 * (d - 1)) := by
            rw [pow_one]; exact Nat.mul_le_mul_right _ h1
          _ = (n + (2 * d + 1)) ^ (2 * d - 1) := by
            rw [← pow_add, show 1 + 2 * (d - 1) = 2 * d - 1 by omega]
          _ ≤ (n + (2 * d + 1)) ^ (2 * (d - 1) ^ 2) :=
            Nat.pow_le_pow_right (by omega) hexp
      exact Nat.mul_le_mul_left _ (hsum.trans hpow)
    have hsum := (sequentialDenseStorage_isBigO hd1 s).add hcache
    simpa [cachedDenseStorage] using hsum

private lemma sub_two_mul_mem_activeSymDegrees_fin_two {n m : ℕ} (hm : 2 * m < n) :
    n - 2 * m ∈ activeSymDegrees 2 n := by
  let l : List ℕ := [n - m, m]
  have hl_sum : (l : Multiset ℕ).sum = n := by
    have hcoe : (l : Multiset ℕ) = (n - m) ::ₘ m ::ₘ 0 := rfl
    rw [hcoe, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero]
    omega
  let part : n.Partition := Nat.Partition.ofSums n (l : Multiset ℕ) hl_sum
  have hcol : (YoungDiagram.ofPartition part).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    change (Multiset.filter (· ≠ 0) (l : Multiset ℕ)).card ≤ 2
    rw [Multiset.filter_coe, Multiset.coe_card]
    exact List.filter_sublist.length_le.trans (by simp [l])
  let lam : ActivePartitions 2 n := ⟨part, hcol⟩
  have hpair : l.Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    omega
  have hsort : (Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·) = l.filter (· ≠ 0) := by
    rw [Multiset.filter_coe, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (hpair.filter _)
  have hrow (i : ℕ) : (YoungDiagram.ofPartition lam.1).rowLen i = l.getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition]
    change ((Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·)).getD i 0 = l.getD i 0
    rw [hsort]
    have hne : n - m ≠ 0 := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have hn0 : n ≠ 0 := by omega
      have hfilt : ([n - 0, 0].filter (· ≠ 0)) = [n - 0] := by simp [hn0]
      rw [show l.filter (· ≠ 0) = [n - 0] from hfilt]
      rcases i with _ | _ | i <;> rfl
    · have hfilt : ([n - m, m].filter (· ≠ 0)) = [n - m, m] := by simp [hne, hm0]
      rw [show l.filter (· ≠ 0) = [n - m, m] from hfilt]
  have hred0 : (reducedDiagram 2 (YoungDiagram.ofPartition lam.1)).rowLen 0 = n - 2 * m := by
    rw [rowLen_reducedDiagram _ (by decide), detTwistExp_succ, hrow 0, hrow 1]
    change n - m - m = n - 2 * m
    omega
  have hcolPos : 0 < (reducedDiagram 2 (YoungDiagram.ofPartition lam.1)).colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hred0]
    omega
  rw [activeSymDegrees, Finset.mem_biUnion]
  refine ⟨lam, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩⟩
  let μ := reducedDiagram 2 (YoungDiagram.ofPartition lam.1)
  have hnonneg : ∀ j : Fin (μ.colLen 0), 0 ≤ jacobiTrudiExp μ (μ.colLen 0) 1 j := fun j ↦ by
    rw [jacobiTrudiExp_def]
    simp only [Equiv.Perm.coe_one, id_eq]
    omega
  rw [ite_eq_left hnonneg, Finset.mem_image]
  refine ⟨⟨0, hcolPos⟩, Finset.mem_univ _, ?_⟩
  rw [jacobiTrudiExp_def]
  simp only [Equiv.Perm.coe_one, id_eq, CharP.cast_eq_zero, sub_zero, add_zero]
  change (μ.rowLen 0 : ℤ).toNat = n - 2 * m
  simpa [Int.toNat_natCast] using hred0

/-- **Source-proof caching remark refutation (`d = 2`, `final_version.tex:864–866`)**:
for `d = 2` and any `1 ≤ s`, simultaneously retaining all symmetric powers in
`activeSymDegrees 2 n` requires `Ω(n^3)` storage and therefore does **not** satisfy the
`O(n^{2(d - 1)^2}) = O(n^2)` bound (`thm:complexity`, `eq:general-memory`).  Sequential
evaluation preserves `O(n^2)` storage for `d = 2` (`sequentialDenseStorage_isBigO`), while
simultaneous caching preserves `O(n^{2(d - 1)^2})` precisely when `d = 1` or `3 ≤ d`
(`cachedDenseStorage_isBigO`).  See `Papers/arxiv_2609_04341/README.md`
(`## Formalization Notes`). -/
theorem not_cachedDenseStorage_isBigO_fin_two {s : ℕ} (hs : 1 ≤ s) :
    ¬ ((fun n : ℕ ↦ (cachedDenseStorage 2 s n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hlower : ∀ n : ℕ, 4 ≤ n → n ^ 3 ≤ 16 * cachedDenseStorage 2 s n := fun n hn ↦ by
    let S : Finset ℕ := (Finset.range (n / 4 + 1)).image fun m ↦ n - 2 * m
    have hsub : S ⊆ activeSymDegrees 2 n := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range] at hm
      exact sub_two_mul_mem_activeSymDegrees_fin_two (by omega)
    have hinj : Set.InjOn (fun m ↦ n - 2 * m) (Finset.range (n / 4 + 1)) := by
      intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
      dsimp only at h
      omega
    have hcard : S.card = n / 4 + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hle : ∀ k ∈ S, (n + 1) / 2 ≤ symDim 2 k := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range] at hm
      rw [symDim_def, show n - 2 * m + 2 - 1 = n - 2 * m + 1 by omega,
        show 2 - 1 = 1 from rfl, Nat.choose_one_right]
      omega
    have hsum : (n / 4 + 1) * ((n + 1) / 2) ^ 2 ≤
        ∑ k ∈ activeSymDegrees 2 n, symDim 2 k ^ 2 := by
      calc
        (n / 4 + 1) * ((n + 1) / 2) ^ 2
          = ∑ _k ∈ S, ((n + 1) / 2) ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hcard]
        _ ≤ ∑ k ∈ S, symDim 2 k ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ Nat.pow_le_pow_left (hle k hk) 2
        _ ≤ ∑ k ∈ activeSymDegrees 2 n, symDim 2 k ^ 2 := Finset.sum_le_sum_of_subset hsub
    have hstor : ∑ k ∈ activeSymDegrees 2 n, symDim 2 k ^ 2 ≤ cachedDenseStorage 2 s n := by
      rw [cachedDenseStorage]
      exact (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_left _ _)
    have h4 : n ≤ 4 * (n / 4 + 1) := by omega
    have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
    calc
      n ^ 3 = n * (n * n) := by ring
      _ ≤ (4 * (n / 4 + 1)) * ((2 * ((n + 1) / 2)) * (2 * ((n + 1) / 2))) :=
          Nat.mul_le_mul h4 (Nat.mul_le_mul h2 h2)
      _ = 16 * ((n / 4 + 1) * ((n + 1) / 2) ^ 2) := by ring
      _ ≤ 16 * ∑ k ∈ activeSymDegrees 2 n, symDim 2 k ^ 2 := Nat.mul_le_mul_left 16 hsum
      _ ≤ 16 * cachedDenseStorage 2 s n := Nat.mul_le_mul_left 16 hstor
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  let C : ℕ := Nat.floor (max c 0) + 1
  let n : ℕ := max N (max 4 (16 * C + 1))
  have hn_ge_N : N ≤ n := le_max_left _ _
  have hn_ge_4 : 4 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_gt_C : 16 * C < n := by
    have h : 16 * C + 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hbd := hN n hn_ge_N
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hbd
  have h16 : (n : ℝ) ^ 3 ≤ 16 * (cachedDenseStorage 2 s n : ℝ) := by
    exact_mod_cast hlower n hn_ge_4
  have hc_lt : max c 0 < (C : ℝ) := by
    dsimp only [C]
    push_cast
    exact Nat.lt_floor_add_one (max c 0)
  have hC_lt_n : 16 * max c 0 < (n : ℝ) := by
    have h16C : (16 * C : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt_C
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hle_max : c * (n : ℝ) ^ 2 ≤ max c 0 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) hn2_pos.le
  have hstrict : 16 * max c 0 * (n : ℝ) ^ 2 < (n : ℝ) ^ 3 := by
    calc
      16 * max c 0 * (n : ℝ) ^ 2 < (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hC_lt_n hn2_pos
      _ = (n : ℝ) ^ 3 := by ring
  linarith

/-- `3 × 3` specialization of `thm:complexity` (`L876–880`): block order `O(n^4)`, dense
arithmetic cost `O(n^{14})`, and peak dense storage `O(n^8)`. -/
theorem denseComplexity_fin_three (s : ℕ) :
    ((fun n : ℕ ↦ (maxBlockOrder 3 n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 4) ∧
    ((fun n : ℕ ↦ (denseOnlineOps 3 s n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 14) ∧
    ((fun n : ℕ ↦ (cachedDenseStorage 3 s n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 8) :=
  ⟨maxBlockOrder_isBigO 3, denseOnlineOps_isBigO (by decide) s,
    cachedDenseStorage_isBigO (Or.inr le_rfl) s⟩

end ComplexityBounds

end Papers.arxiv_2609_04341
