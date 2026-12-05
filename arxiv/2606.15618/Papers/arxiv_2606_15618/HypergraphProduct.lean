module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chang, Hong Liu, Miao Liu, "A sharp
   $p$-biased product bound for $r$-cross-intersecting families", arXiv:2606.15618 (v1),
   https://arxiv.org/abs/2606.15618v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15618.ExtremalProduct
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.StrongIndep

import PaperLib.Optimization.FirstOrder.OptimalThresholding.Thresholding
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Log-Balanced Unequal-Bias and Index-Hypergraph Product Bounds

This module formalizes the unequal-bias log-balanced product bound and the index-hypergraph
generalizations from `arXiv:2606.15618v1`:

1. **Log-balanced unequal-bias product bound**: deducing $s = \lceil 1/(1 - q_0)\rceil \le r$
   from the log-balance hypothesis, proving $\prod_{i=1}^r \mu_{p_i}(\mathcal{F}_i) \le
   \prod_{i=1}^r p_i$, and establishing equality of biases in the top range
   $(r - 2)/(r - 1) < q_0 \le (r - 1)/r$.
2. **Index-hypergraph product bound**: weighted fractional cover number $\tau(\mathcal{H})$ and
   the sharp bound $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{\tau(\mathcal{H})}$.
3. **Fractional matching LP strong duality**: dual feasibility, existence of optimal primal and
   dual solutions, $\tau(\mathcal{H}) = \sup_y \sum_{e \in E(\mathcal{H})} |e|\, y_e$, and the
   $q$-uniform identity $\tau(\mathcal{H}) = q\,\nu^*(\mathcal{H})$.
4. **Strong-independence product bound**: proving $r - \alpha(\mathcal{H}) + q - 1 \le
   \tau(\mathcal{H})$ and $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{r - \alpha(\mathcal{H}) + q
   - 1}$ for nonempty $q$-uniform index hypergraphs ($q \ge 2$).
5. **$(k, q)$-piercing bound and tightness**: constructing `piercingIndexHypergraph`, proving
   $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{r - k + q}$, and exhibiting the exact tightness
   witness `piercingTightnessFamily`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_15618.ceil_one_div_one_sub_le_of_log_balanced`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_le_prod_of_log_balanced`,
  `Papers.arxiv_2606_15618.log_balanced_top_range_eq`
- `Papers.arxiv_2606_15618.HypergraphCoverFeasible`,
  `Papers.arxiv_2606_15618.hypergraphWeightedCoverNum`,
  `Papers.arxiv_2606_15618.hypergraphWeightedCoverNum_pos`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_le_pow_hypergraphCoverNum`
- `Papers.arxiv_2606_15618.HypergraphWeightedDualFeasible`,
  `Papers.arxiv_2606_15618.exists_hypergraphCover_and_weightedDual_optimal`,
  `Papers.arxiv_2606_15618.hypergraphWeightedCoverNum_eq_sSup_dual`,
  `Papers.arxiv_2606_15618.FracMatchingFeasible`,
  `Papers.arxiv_2606_15618.fracMatchingNum`,
  `Papers.arxiv_2606_15618.hypergraphWeightedCoverNum_toHypergraph_eq_mul_fracMatchingNum`
- `Papers.arxiv_2606_15618.strongIndepNum_lt_of_edges_nonempty`,
  `Papers.arxiv_2606_15618.sub_strongIndepNum_le_hypergraphWeightedCoverNum`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_le_pow_strongIndepNum`
- `Papers.arxiv_2606_15618.piercingIndexHypergraph`,
  `Papers.arxiv_2606_15618.piercingIndexHypergraph_edges_nonempty_and_strongIndepNum_le`,
  `Papers.arxiv_2606_15618.prod_pBiasedMeasure_le_pow_piercing`,
  `Papers.arxiv_2606_15618.piercingTightnessFamily`,
  `Papers.arxiv_2606_15618.piercingTightnessFamily_spec`

## Source correspondence

`cross-int-Jun12.tex` (`arXiv:2606.15618v1`), Sections 5.2–5.3:

- Corollary 5.3 (`\label{cor:log-balanced-unequal}`, lines 911–994):
  `ceil_one_div_one_sub_le_of_log_balanced`, `prod_pBiasedMeasure_le_prod_of_log_balanced`,
  `log_balanced_top_range_eq`.
- Theorem 5.4 (`\label{thm:index-hypergraph-product}`, lines 1001–1026):
  `HypergraphCoverFeasible`, `hypergraphWeightedCoverNum`, `hypergraphWeightedCoverNum_pos`,
  `prod_pBiasedMeasure_le_pow_hypergraphCoverNum`.
- Fractional matching LP duality, lines 1028–1036:
  `HypergraphWeightedDualFeasible`, `exists_hypergraphCover_and_weightedDual_optimal`,
  `hypergraphWeightedCoverNum_eq_sSup_dual`, `FracMatchingFeasible`, `fracMatchingNum`,
  `hypergraphWeightedCoverNum_toHypergraph_eq_mul_fracMatchingNum`.
- Corollary 5.5 (`\label{cor:index-hypergraph-alpha}`, lines 1038–1054):
  `strongIndepNum_lt_of_edges_nonempty`, `sub_strongIndepNum_le_hypergraphWeightedCoverNum`,
  `prod_pBiasedMeasure_le_pow_strongIndepNum`.
- $(k, q)$-piercing bound and tightness, lines 1056–1076:
  `piercingIndexHypergraph`, `piercingIndexHypergraph_edges_nonempty_and_strongIndepNum_le`,
  `prod_pBiasedMeasure_le_pow_piercing`, `piercingTightnessFamily`,
  `piercingTightnessFamily_spec`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15618

open BooleanFunction
open scoped Hypergraph Matrix

private lemma isCrossIntersectingTuple_of_equiv {ι κ X : Type*} (φ : κ ≃ ι)
    {ℱ : ι → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    Set.IsCrossIntersectingTuple (fun k ↦ ℱ (φ k)) := by
  rw [Set.isCrossIntersectingTuple_iff] at hℱ ⊢
  intro A hA
  obtain ⟨x, hx⟩ := hℱ (fun i ↦ A (φ.symm i)) fun i ↦ by simpa using hA (φ.symm i)
  exact ⟨x, fun k ↦ by simpa using hx (φ k)⟩

private lemma sum_log_div_log_ge_card_of_cross {X : Type*} [Fintype X] {r : ℕ} {p : ℝ}
    (hpPos : 0 < p) (hpLt1 : p < 1) {ℱ : Fin r → Set (Finset X)}
    (hμ : ∀ i : Fin r, 0 < pBiasedMeasure p (ℱ i)) {e : Finset (Fin r)} (he2 : 2 ≤ e.card)
    (hpCrit : p ≤ criticalBias e.card)
    (heCross : Set.IsCrossIntersectingTuple (fun i : e ↦ ℱ i.1)) :
    (e.card : ℝ) ≤ ∑ i ∈ e, Real.log (pBiasedMeasure p (ℱ i)) / Real.log p := by
  let φ : Fin e.card ≃ e := (e.orderIsoOfFin rfl).toEquiv
  have hProdLe := prod_pBiasedMeasure_le_pow he2 hpPos.le hpCrit
    (isCrossIntersectingTuple_of_equiv φ heCross)
  have hProdEq : ∏ k : Fin e.card, pBiasedMeasure p (ℱ (φ k).1) =
      ∏ i ∈ e, pBiasedMeasure p (ℱ i) := by
    rw [Fintype.prod_equiv φ (fun k ↦ pBiasedMeasure p (ℱ (φ k).1))
      (fun i : e ↦ pBiasedMeasure p (ℱ i.1)) (fun _ ↦ rfl)]
    exact Finset.prod_coe_sort e (fun i ↦ pBiasedMeasure p (ℱ i))
  have hLogLe := Real.log_le_log (Finset.prod_pos fun i _ ↦ hμ i) (hProdEq ▸ hProdLe)
  rw [Real.log_prod fun i _ ↦ (hμ i).ne', Real.log_pow] at hLogLe
  have hlogp_neg : Real.log p < 0 := Real.log_neg hpPos hpLt1
  have hMul := mul_le_mul_of_nonpos_right hLogLe (inv_nonpos.mpr hlogp_neg.le)
  simpa only [← div_eq_mul_inv, mul_div_cancel_right₀ _ hlogp_neg.ne, Finset.sum_div] using hMul

/-! ### 1. Log-balanced unequal-bias product bound -/

private lemma two_le_ceil_one_div_one_sub {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    2 ≤ Nat.ceil (1 / (1 - q₀)) := by
  have hgt : (1 : ℝ) < 1 / (1 - q₀) := (one_lt_div (sub_pos.mpr hq1)).mpr (by linarith)
  have hlt : 1 < Nat.ceil (1 / (1 - q₀)) := Nat.lt_ceil.mpr (by simpa using hgt)
  omega

private lemma le_criticalBias_ceil_one_div_one_sub {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    q₀ ≤ criticalBias (Nat.ceil (1 / (1 - q₀))) := by
  set s : ℕ := Nat.ceil (1 / (1 - q₀))
  have hs2 : 2 ≤ s := two_le_ceil_one_div_one_sub hq0 hq1
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : 1 ≤ (s : ℝ) * (1 - q₀) :=
    (div_le_iff₀ (sub_pos.mpr hq1)).mp (Nat.le_ceil (1 / (1 - q₀)))
  rw [criticalBias_apply, le_div_iff₀ hsPos]; linarith

/-- For $r \ge 2$ and $p_i \in (0, 1)$, the log-balance inequality already forces
$s = \lceil 1/(1 - q_0)\rceil \le r$. -/
theorem ceil_one_div_one_sub_le_of_log_balanced {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hBal : let q₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
            let s := Nat.ceil (1 / (1 - q₀))
            ∀ i : Fin r, -Real.log (p i) ≤ (∑ j : Fin r, -Real.log (p j)) / (s : ℝ)) :
    let q₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
    Nat.ceil (1 / (1 - q₀)) ≤ r := by
  set i0 : Fin r := ⟨0, by omega⟩
  set q₀ : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ p
  set s : ℕ := Nat.ceil (1 / (1 - q₀))
  have hq0_pos : 0 < q₀ := (hp i0).1.trans_le (Finset.le_sup' p (Finset.mem_univ i0))
  have hq0_lt : q₀ < 1 := (Finset.sup'_lt_iff ⟨i0, Finset.mem_univ _⟩).mpr fun i _ ↦ (hp i).2
  have hs2 : 2 ≤ s := two_le_ceil_one_div_one_sub hq0_pos hq0_lt
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℝ := ∑ j : Fin r, -Real.log (p j)
  have hL_pos : 0 < L := Finset.sum_pos
    (fun i _ ↦ neg_pos.mpr (Real.log_neg (hp i).1 (hp i).2)) ⟨i0, Finset.mem_univ _⟩
  have hSum : L ≤ (r : ℝ) * (L / (s : ℝ)) := by
    calc L = ∑ i : Fin r, -Real.log (p i) := rfl
      _ ≤ ∑ _i : Fin r, L / (s : ℝ) := Finset.sum_le_sum fun i _ ↦ hBal i
      _ = (r : ℝ) * (L / (s : ℝ)) := by simp [Finset.sum_const]
  have hsr : (s : ℝ) ≤ (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hSum hsPos.le
    rw [show (s : ℝ) * ((r : ℝ) * (L / (s : ℝ))) = (r : ℝ) * L by
      field_simp [hsPos.ne']] at hmul
    exact le_of_mul_le_mul_right hmul hL_pos
  exact_mod_cast hsr

/-- **Log-balanced unequal-bias product bound**: if $r \ge 2$, $p_i \in (0, 1)$,
$q_0 = \max_i p_i$, $s = \lceil 1/(1 - q_0)\rceil$, and
$-\log p_i \le \frac{1}{s}\sum_{j=1}^r (-\log p_j)$ for all $i$ (which implies $s \le r$ via
`ceil_one_div_one_sub_le_of_log_balanced`), then
$\prod_{i=1}^r \mu_{p_i}(\mathcal{F}_i) \le \prod_{i=1}^r p_i$ for every $r$-cross-intersecting
tuple $\mathcal{F}$. -/
theorem prod_pBiasedMeasure_le_prod_of_log_balanced {X : Type*} [Fintype X] {r : ℕ}
    (hr : 2 ≤ r) {p : Fin r → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hBal : let q₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
            let s := Nat.ceil (1 / (1 - q₀))
            ∀ i : Fin r, -Real.log (p i) ≤ (∑ j : Fin r, -Real.log (p j)) / (s : ℝ))
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) ≤ ∏ i : Fin r, p i := by
  classical
  set i0 : Fin r := ⟨0, by omega⟩
  set q₀ : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ p
  set s : ℕ := Nat.ceil (1 / (1 - q₀))
  have hq0_ge : ∀ i : Fin r, p i ≤ q₀ := fun i ↦ Finset.le_sup' p (Finset.mem_univ i)
  have hq0_pos : 0 < q₀ := (hp i0).1.trans_le (hq0_ge i0)
  have hq0_lt : q₀ < 1 := (Finset.sup'_lt_iff ⟨i0, Finset.mem_univ _⟩).mpr fun i _ ↦ (hp i).2
  have hs2 : 2 ≤ s := two_le_ceil_one_div_one_sub hq0_pos hq0_lt
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_crit : q₀ ≤ criticalBias s := le_criticalBias_ceil_one_div_one_sub hq0_pos hq0_lt
  have hq0_Icc : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0_pos.le, hq0_lt.le⟩
  have hp_Icc : ∀ i : Fin r, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hProdPos : 0 ≤ ∏ i : Fin r, p i := Finset.prod_nonneg fun i _ ↦ (hp i).1.le
  by_cases hNe : ∀ i : Fin r, (ℱ i).Nonempty
  · let 𝒢 : Fin r → Set (Finset X) := fun i ↦ (_root_.upperClosure (ℱ i) : Set (Finset X))
    have h𝒢Cross := hℱ.upperClosure
    have h𝒢Ne : ∀ i : Fin r, (𝒢 i).Nonempty := fun i ↦ (hNe i).mono subset_upperClosure
    by_cases hZero : ∃ i : Fin r, pBiasedMeasure q₀ (𝒢 i) = 0
    · obtain ⟨j, hj⟩ := hZero
      have hα_pos := div_pos_of_neg_of_neg (Real.log_neg (hp j).1 (hp j).2)
        (Real.log_neg hq0_pos hq0_lt)
      have hμj_le := (pBiasedMeasure_mono (hp_Icc j) (subset_upperClosure (s := ℱ j))).trans
        (comparison_lemma (hp j).1 (hq0_ge j) hq0_lt (_root_.upperClosure (ℱ j)).upper)
      rw [hj, Real.zero_rpow hα_pos.ne'] at hμj_le
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (le_antisymm hμj_le (pBiasedMeasure_nonneg (hp_Icc j) (ℱ j)))]
      exact hProdPos
    · push Not at hZero
      have hμq_pos : ∀ i : Fin r, 0 < pBiasedMeasure q₀ (𝒢 i) := fun i ↦
        lt_of_le_of_ne (pBiasedMeasure_nonneg hq0_Icc (𝒢 i)) (Ne.symm (hZero i))
      have hlogq_neg : Real.log q₀ < 0 := Real.log_neg hq0_pos hq0_lt
      let a : Fin r → ℝ := fun i ↦ Real.log (pBiasedMeasure q₀ (𝒢 i)) / Real.log q₀
      let α : Fin r → ℝ := fun i ↦ Real.log (p i) / Real.log q₀
      have hα_pos : ∀ i : Fin r, 0 < α i := fun i ↦
        div_pos_of_neg_of_neg (Real.log_neg (hp i).1 (hp i).2) hlogq_neg
      let A : ℝ := ∑ i : Fin r, α i
      have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ hα_pos i) ⟨i0, Finset.mem_univ _⟩
      let w : Fin r → ℝ := fun i ↦ (s : ℝ) * α i / A
      have hBal_α : ∀ i : Fin r, α i ≤ A / (s : ℝ) := fun i ↦ by
        have hbi := hBal i
        have hcancel : ∀ x : ℝ, (-Real.log q₀) * (x / Real.log q₀) = -x := fun x ↦ by
          field_simp [hlogq_neg.ne]
        have hL_eq : (∑ j : Fin r, -Real.log (p j)) = (-Real.log q₀) * A := by
          simp only [A, α, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (hcancel (Real.log (p j))).symm
        rw [← hcancel (Real.log (p i)), hL_eq, mul_div_assoc] at hbi
        exact (mul_le_mul_iff_right₀ (neg_pos.mpr hlogq_neg)).mp hbi
      have hw_mem : w ∈ PaperLib.Optimization.hypersimplex (Fin r) s := by
        rw [PaperLib.Optimization.mem_hypersimplex_iff]
        refine ⟨fun i ↦ ⟨div_nonneg (mul_nonneg hsPos.le (hα_pos i).le) hA_pos.le, ?_⟩, ?_⟩
        · dsimp only [w]; rw [div_le_one hA_pos]; exact (le_div_iff₀' hsPos).mp (hBal_α i)
        · dsimp only [w]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          change (s : ℝ) * A * A⁻¹ = (s : ℝ); rw [mul_assoc, mul_inv_cancel₀ hA_pos.ne', mul_one]
      obtain ⟨L, θ, v, hθ_nn, hθ_sum, hv_bin, hw_eq⟩ :=
        PaperLib.Optimization.exists_convex_comb_binarySelectionSet hw_mem
      have hv_sum : ∀ l : Fin L, (s : ℝ) ≤ ∑ i : Fin r, v l i * a i := fun l ↦ by
        obtain ⟨hv01, hvsum⟩ := (PaperLib.Optimization.mem_binarySelectionSet_iff).mp (hv_bin l)
        let E : Finset (Fin r) := Finset.univ.filter (fun i ↦ v l i = 1)
        have hv_ind : ∀ i : Fin r, v l i = if i ∈ E then (1 : ℝ) else 0 := fun i ↦ by
          rcases hv01 i with h | h <;> simp [E, h]
        have hEcard : E.card = s := Nat.cast_injective (R := ℝ) (by
          have : ∑ i : Fin r, v l i = (E.card : ℝ) := by
            simp_rw [hv_ind]; simp [Finset.sum_ite_mem]
          linarith)
        rw [show ∑ i : Fin r, v l i * a i = ∑ i ∈ E, a i by
          simp_rw [fun i ↦ show v l i * a i = if i ∈ E then a i else 0 by rw [hv_ind]; simp]
          simp [Finset.sum_ite_mem]]
        have hsum : (E.card : ℝ) ≤ ∑ i ∈ E, a i :=
          sum_log_div_log_ge_card_of_cross hq0_pos hq0_lt hμq_pos (by omega)
            (hEcard ▸ hq0_crit) (h𝒢Cross.comp_of_forall_nonempty h𝒢Ne Subtype.val_injective)
        rwa [← hEcard]
      have hw_dot : (s : ℝ) ≤ ∑ i : Fin r, w i * a i := by
        have hwi : ∀ i, w i = ∑ l : Fin L, θ l * v l i := fun i ↦ by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_eq i
        have hswap : ∑ i : Fin r, w i * a i = ∑ l : Fin L, θ l * ∑ i : Fin r, v l i * a i := by
          simp_rw [hwi, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
        calc (s : ℝ) = ∑ l : Fin L, θ l * (s : ℝ) := by rw [← Finset.sum_mul, hθ_sum, one_mul]
          _ ≤ ∑ l : Fin L, θ l * ∑ i : Fin r, v l i * a i :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hv_sum l) (hθ_nn l)
          _ = ∑ i : Fin r, w i * a i := hswap.symm
      have hExpLe : ∑ i : Fin r, α i ≤ ∑ i : Fin r, α i * a i := by
        have hmul := mul_le_mul_of_nonneg_left hw_dot (by positivity : 0 ≤ A / (s : ℝ))
        have hL_eq : (A / (s : ℝ)) * (s : ℝ) = ∑ i : Fin r, α i := div_mul_cancel₀ _ hsPos.ne'
        have hR_eq : (A / (s : ℝ)) * ∑ i : Fin r, w i * a i = ∑ i : Fin r, α i * a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w]; field_simp [hsPos.ne', hA_pos.ne']
        linarith
      have hrpow_log : ∀ {x : ℝ}, 0 < x → q₀ ^ (Real.log x / Real.log q₀) = x := fun hx ↦ by
        rw [Real.rpow_def_of_pos hq0_pos, mul_comm, div_mul_cancel₀ _ hlogq_neg.ne,
          Real.exp_log hx]
      calc ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i)
          ≤ ∏ i : Fin r, pBiasedMeasure (p i) (𝒢 i) :=
            Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg (hp_Icc i) (ℱ i)) fun i _ ↦
              pBiasedMeasure_mono (hp_Icc i) subset_upperClosure
        _ ≤ ∏ i : Fin r, (pBiasedMeasure q₀ (𝒢 i)) ^ α i :=
            Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg (hp_Icc i) (𝒢 i)) fun i _ ↦
              comparison_lemma (hp i).1 (hq0_ge i) hq0_lt (_root_.upperClosure (ℱ i)).upper
        _ = ∏ i : Fin r, q₀ ^ (α i * a i) := Finset.prod_congr rfl fun i _ ↦ by
            rw [← hrpow_log (hμq_pos i), ← Real.rpow_mul hq0_pos.le, mul_comm (a i) (α i)]
        _ = q₀ ^ (∑ i : Fin r, α i * a i) := (Real.rpow_sum_of_pos hq0_pos _ _).symm
        _ ≤ q₀ ^ (∑ i : Fin r, α i) := Real.rpow_le_rpow_of_exponent_ge hq0_pos hq0_lt.le hExpLe
        _ = ∏ i : Fin r, q₀ ^ α i := Real.rpow_sum_of_pos hq0_pos _ _
        _ = ∏ i : Fin r, p i := Finset.prod_congr rfl fun i _ ↦ hrpow_log (hp i).1
  · push Not at hNe; obtain ⟨j, hj⟩ := hNe
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]; exact hProdPos

/-- **Top-range equality for log-balanced biases**: for $r \ge 2$, if
$(r - 2)/(r - 1) < q_0 \le (r - 1)/r$, then $s = \lceil 1/(1 - q_0)\rceil = r$ and the
log-balance hypothesis forces $p_i = p_j$ for all $i, j$. -/
theorem log_balanced_top_range_eq {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq0_gt : ((r : ℝ) - 2) / ((r : ℝ) - 1) <
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p)
    (hq0_le : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p ≤
      ((r : ℝ) - 1) / (r : ℝ))
    (hBal : let q₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
            let s := Nat.ceil (1 / (1 - q₀))
            ∀ i : Fin r, -Real.log (p i) ≤ (∑ j : Fin r, -Real.log (p j)) / (s : ℝ)) :
    let q₀ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
    Nat.ceil (1 / (1 - q₀)) = r ∧ ∀ i j : Fin r, p i = p j := by
  set i0 : Fin r := ⟨0, by omega⟩
  set q₀ : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ p
  set s : ℕ := Nat.ceil (1 / (1 - q₀))
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq0_lt : q₀ < 1 := hq0_le.trans_lt ((div_lt_one hrPos).mpr (by linarith))
  have h1mPos : 0 < 1 - q₀ := sub_pos.mpr hq0_lt
  have hs_le : s ≤ r := Nat.ceil_le.mpr ((div_le_iff₀ h1mPos).mpr (by
    have := (le_div_iff₀ hrPos).mp hq0_le; linarith))
  have hs_gt : r - 1 < s := Nat.lt_ceil.mpr (by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, lt_div_iff₀ h1mPos]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - 1)).mp hq0_gt; linarith)
  have hs_eq : s = r := by omega
  refine ⟨hs_eq, ?_⟩
  let L : Fin r → ℝ := fun i ↦ -Real.log (p i)
  let Lavg : ℝ := (∑ j : Fin r, L j) / (r : ℝ)
  have hLe : ∀ i : Fin r, L i ≤ Lavg := fun i ↦ by
    have hi := hBal i; have hs_eq' : Nat.ceil (1 / (1 - q₀)) = r := hs_eq; rwa [hs_eq'] at hi
  have hDiffSum : ∑ i : Fin r, (Lavg - L i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; dsimp only [Lavg]; rw [mul_div_cancel₀ _ hrPos.ne', sub_self]
  have hEachZero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hLe i)).mp hDiffSum
  intro i j
  have hi := (sub_eq_zero.mp (hEachZero i (Finset.mem_univ i))).symm
  have hj := (sub_eq_zero.mp (hEachZero j (Finset.mem_univ j))).symm
  exact Real.log_injOn_pos (hp i).1 (hp j).1 (by dsimp only [L] at hi hj; linarith)

/-! ### 2. Index-hypergraph fractional cover and product bound -/

/-- Feasibility of a vertex weight vector `a : Fin r → ℝ` for the weighted fractional cover LP of
`H : Hypergraph (Fin r)`. -/
def HypergraphCoverFeasible {r : ℕ} (H : Hypergraph (Fin r)) (a : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ e ∈ E(H), (e.ncard : ℝ) ≤ ∑ i : Fin r, e.indicator a i

/-- Definitional unfolding of `HypergraphCoverFeasible`. -/
lemma hypergraphCoverFeasible_def {r : ℕ} (H : Hypergraph (Fin r)) (a : Fin r → ℝ) :
    HypergraphCoverFeasible H a =
      ((∀ i, 0 ≤ a i) ∧ ∀ e ∈ E(H), (e.ncard : ℝ) ≤ ∑ i : Fin r, e.indicator a i) := by rfl

/-- Characterization of `HypergraphCoverFeasible`. -/
@[simp, grind =]
lemma hypergraphCoverFeasible_iff {r : ℕ} {H : Hypergraph (Fin r)} {a : Fin r → ℝ} :
    HypergraphCoverFeasible H a ↔
      (∀ i, 0 ≤ a i) ∧ ∀ e ∈ E(H), (e.ncard : ℝ) ≤ ∑ i : Fin r, e.indicator a i := by rfl

private lemma sum_indicator_const_one {r : ℕ} (e : Set (Fin r)) :
    ∑ i : Fin r, e.indicator (fun _ ↦ (1 : ℝ)) i = (e.ncard : ℝ) := by
  classical
  have hf : e.Finite := Set.toFinite e
  have hfilter : Finset.univ.filter (· ∈ e) = hf.toFinset := by ext i; simp
  calc ∑ i : Fin r, e.indicator (fun _ ↦ (1 : ℝ)) i
      = ∑ i : Fin r, if i ∈ e then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ e <;> simp [Set.indicator, hi]
    _ = ((Finset.univ.filter (· ∈ e)).card : ℝ) := by simp
    _ = (e.ncard : ℝ) := by rw [hfilter, ← Set.ncard_eq_toFinset_card e hf]

private lemma sum_indicator_coe_finset {r : ℕ} (e : Finset (Fin r)) (a : Fin r → ℝ) :
    ∑ i : Fin r, (e : Set (Fin r)).indicator a i = ∑ i ∈ e, a i := by
  classical
  calc ∑ i : Fin r, (e : Set (Fin r)).indicator a i
      = ∑ i : Fin r, if i ∈ e then a i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ e <;> simp [Set.indicator, hi]
    _ = ∑ i ∈ e, a i := by simp [Finset.sum_ite_mem]

/-- The all-ones weight vector `fun _ ↦ 1` is always cover-feasible for `H`. -/
theorem hypergraphCoverFeasible_one {r : ℕ} (H : Hypergraph (Fin r)) :
    HypergraphCoverFeasible H (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_le_one, fun e _ ↦ (sum_indicator_const_one e).ge⟩

/-- The weighted fractional cover number $\tau(\mathcal{H})$ of `H : Hypergraph (Fin r)`. -/
def hypergraphWeightedCoverNum {r : ℕ} (H : Hypergraph (Fin r)) : ℝ :=
  sInf {s : ℝ | ∃ a : Fin r → ℝ, HypergraphCoverFeasible H a ∧ s = ∑ i : Fin r, a i}

/-- Definitional unfolding of `hypergraphWeightedCoverNum`. -/
lemma hypergraphWeightedCoverNum_def {r : ℕ} (H : Hypergraph (Fin r)) :
    hypergraphWeightedCoverNum H =
      sInf {s : ℝ | ∃ a : Fin r → ℝ, HypergraphCoverFeasible H a ∧ s = ∑ i : Fin r, a i} := by
  rfl

/-- The objective set defining `hypergraphWeightedCoverNum H` is bounded below by `0`. -/
theorem bddBelow_hypergraphCover {r : ℕ} (H : Hypergraph (Fin r)) :
    BddBelow {s : ℝ | ∃ a : Fin r → ℝ, HypergraphCoverFeasible H a ∧ s = ∑ i : Fin r, a i} :=
  ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ ha.1 i⟩

/-- `hypergraphWeightedCoverNum H` is always nonnegative. -/
theorem hypergraphWeightedCoverNum_nonneg {r : ℕ} (H : Hypergraph (Fin r)) :
    0 ≤ hypergraphWeightedCoverNum H := by
  rw [hypergraphWeightedCoverNum_def]
  exact le_csInf ⟨_, ⟨fun _ ↦ 1, hypergraphCoverFeasible_one H, rfl⟩⟩ fun _ ⟨a, ha, hs⟩ ↦
    hs ▸ Finset.sum_nonneg fun i _ ↦ ha.1 i

/-- Every cover-feasible vector `a` satisfies `hypergraphWeightedCoverNum H ≤ ∑ i, a i`. -/
theorem hypergraphWeightedCoverNum_le_of_feasible {r : ℕ} {H : Hypergraph (Fin r)}
    {a : Fin r → ℝ} (ha : HypergraphCoverFeasible H a) :
    hypergraphWeightedCoverNum H ≤ ∑ i : Fin r, a i :=
  csInf_le (bddBelow_hypergraphCover H) ⟨a, ha, rfl⟩

/-- Every hyperedge `e ∈ E(H)` lower-bounds `hypergraphWeightedCoverNum H` by `(e.ncard : ℝ)`. -/
theorem ncard_le_hypergraphWeightedCoverNum {r : ℕ} {H : Hypergraph (Fin r)} {e : Set (Fin r)}
    (he : e ∈ E(H)) : (e.ncard : ℝ) ≤ hypergraphWeightedCoverNum H := by
  rw [hypergraphWeightedCoverNum_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 1, hypergraphCoverFeasible_one H, rfl⟩⟩ fun _ ⟨a, ha, hs⟩ ↦ ?_
  calc (e.ncard : ℝ) ≤ ∑ i : Fin r, e.indicator a i := ha.2 e he
    _ ≤ ∑ i : Fin r, a i :=
      Finset.sum_le_sum fun i _ ↦ by by_cases hi : i ∈ e <;> simp [hi, ha.1 i]
    _ = _ := hs.symm

/-- If `E(H)` is nonempty and every edge has size `≥ 2`, `0 < hypergraphWeightedCoverNum H`. -/
theorem hypergraphWeightedCoverNum_pos {r : ℕ} {H : Hypergraph (Fin r)} (hNe : E(H).Nonempty)
    (hCard : ∀ e ∈ E(H), 2 ≤ e.ncard) : 0 < hypergraphWeightedCoverNum H := by
  obtain ⟨e, he⟩ := hNe
  have h2 : (2 : ℝ) ≤ (e.ncard : ℝ) := by exact_mod_cast hCard e he
  exact (by linarith : (0 : ℝ) < (e.ncard : ℝ)).trans_le (ncard_le_hypergraphWeightedCoverNum he)

/-- **Index-hypergraph product bound**: if `E(H)` is nonempty, every `e ∈ E(H)` has
`|e| ≥ 2`, `0 ≤ p ≤ criticalBias e.ncard`, and `{ℱ i | i ∈ e}` is `|e|`-cross-intersecting for
every `e ∈ E(H)`, then $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{\tau(\mathcal{H})}$. -/
theorem prod_pBiasedMeasure_le_pow_hypergraphCoverNum {X : Type*} [Fintype X] {r : ℕ}
    {H : Hypergraph (Fin r)} (hNe : E(H).Nonempty) (hCard : ∀ e ∈ E(H), 2 ≤ e.ncard)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ e ∈ E(H), p ≤ criticalBias e.ncard)
    {ℱ : Fin r → Set (Finset X)}
    (hCross : ∀ e ∈ E(H), Set.IsCrossIntersectingTuple (fun i : e ↦ ℱ i.1)) :
    ∏ i : Fin r, pBiasedMeasure p (ℱ i) ≤ p ^ hypergraphWeightedCoverNum H := by
  classical
  have hτPos := hypergraphWeightedCoverNum_pos hNe hCard
  obtain ⟨e₀, he₀⟩ := hNe
  rcases hp0.eq_or_lt with rfl | hpPos
  · have hNonempty : Nonempty e₀ :=
      ((Set.ncard_pos (Set.toFinite e₀)).mp (lt_of_lt_of_le (by omega) (hCard e₀ he₀))).to_subtype
    have hNotAllEmpty := (hCross e₀ he₀).not_forall_empty_mem
    push Not at hNotAllEmpty; obtain ⟨i₀, hi₀⟩ := hNotAllEmpty
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀.1) (by simp [hi₀]), Real.zero_rpow hτPos.ne']
  · have hpLt1 : p < 1 :=
      (hp e₀ he₀).trans_lt (criticalBias_lt_one (by have := hCard e₀ he₀; omega))
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hpPos.le, hpLt1.le⟩
    have hlogp_neg : Real.log p < 0 := Real.log_neg hpPos hpLt1
    by_cases hZero : ∃ i : Fin r, pBiasedMeasure p (ℱ i) = 0
    · obtain ⟨j, hj⟩ := hZero
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; exact Real.rpow_nonneg hpPos.le _
    · push Not at hZero
      have hμ_pos : ∀ i : Fin r, 0 < pBiasedMeasure p (ℱ i) := fun i ↦
        lt_of_le_of_ne (pBiasedMeasure_nonneg hpIcc (ℱ i)) (Ne.symm (hZero i))
      let a : Fin r → ℝ := fun i ↦ Real.log (pBiasedMeasure p (ℱ i)) / Real.log p
      have ha_feas : HypergraphCoverFeasible H a := by
        refine ⟨fun i ↦ div_nonneg_of_nonpos (Real.log_nonpos (hμ_pos i).le
          (pBiasedMeasure_le_one hpIcc (ℱ i))) hlogp_neg.le, fun e he ↦ ?_⟩
        have heFin := Set.toFinite e
        let eFin : Finset (Fin r) := heFin.toFinset
        have heCard : eFin.card = e.ncard := (Set.ncard_eq_toFinset_card e heFin).symm
        let φ : eFin ≃ e := ⟨fun i ↦ ⟨i.1, heFin.mem_toFinset.mp i.2⟩,
          fun i ↦ ⟨i.1, heFin.mem_toFinset.mpr i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hGe := sum_log_div_log_ge_card_of_cross hpPos hpLt1 hμ_pos
          (heCard.symm ▸ hCard e he) (heCard.symm ▸ hp e he)
          (isCrossIntersectingTuple_of_equiv φ (hCross e he))
        have hset : e = (eFin : Set (Fin r)) := by ext x; simp [eFin]
        rwa [heCard, ← sum_indicator_coe_finset eFin a, ← hset] at hGe
      have hPowEq : ∀ i : Fin r, pBiasedMeasure p (ℱ i) = p ^ a i := fun i ↦ by
        rw [Real.rpow_def_of_pos hpPos, mul_comm, div_mul_cancel₀ _ hlogp_neg.ne,
          Real.exp_log (hμ_pos i)]
      calc ∏ i : Fin r, pBiasedMeasure p (ℱ i)
          = ∏ i : Fin r, p ^ a i := Finset.prod_congr rfl fun i _ ↦ hPowEq i
        _ = p ^ (∑ i : Fin r, a i) := (Real.rpow_sum_of_pos hpPos _ _).symm
        _ ≤ p ^ hypergraphWeightedCoverNum H := Real.rpow_le_rpow_of_exponent_ge hpPos hpLt1.le
            (hypergraphWeightedCoverNum_le_of_feasible ha_feas)

/-! ### 3. Fractional matching LP duality -/

/-- Dual feasibility for the weighted fractional cover linear program of `H : Hypergraph (Fin r)`.
-/
def HypergraphWeightedDualFeasible {r : ℕ} (H : Hypergraph (Fin r))
    (y : H.edgeSet → ℝ) : Prop :=
  (∀ e : H.edgeSet, 0 ≤ y e) ∧ ∀ i : Fin r, ∑ᶠ e : H.edgeSet, e.1.indicator (fun _ ↦ y e) i ≤ 1

/-- Definitional unfolding of `HypergraphWeightedDualFeasible`. -/
lemma hypergraphWeightedDualFeasible_def {r : ℕ} (H : Hypergraph (Fin r)) (y : H.edgeSet → ℝ) :
    HypergraphWeightedDualFeasible H y = ((∀ e : H.edgeSet, 0 ≤ y e) ∧
      ∀ i : Fin r, ∑ᶠ e : H.edgeSet, e.1.indicator (fun _ ↦ y e) i ≤ 1) := by rfl

/-- Characterization of `HypergraphWeightedDualFeasible`. -/
@[simp, grind =]
lemma hypergraphWeightedDualFeasible_iff {r : ℕ} {H : Hypergraph (Fin r)} {y : H.edgeSet → ℝ} :
    HypergraphWeightedDualFeasible H y ↔ (∀ e : H.edgeSet, 0 ≤ y e) ∧
      ∀ i : Fin r, ∑ᶠ e : H.edgeSet, e.1.indicator (fun _ ↦ y e) i ≤ 1 := by rfl

/-- The zero edge weight vector is always dual-feasible for `H`. -/
theorem hypergraphWeightedDualFeasible_zero {r : ℕ} (H : Hypergraph (Fin r)) :
    HypergraphWeightedDualFeasible H 0 := ⟨fun _ ↦ le_rfl, fun i ↦ by simp⟩

private noncomputable def hypergraphIncidenceMatrix {r : ℕ} (H : Hypergraph (Fin r)) :
    Matrix H.edgeSet (Fin r) ℝ :=
  Matrix.of fun e i ↦ e.1.indicator (fun _ ↦ (1 : ℝ)) i

private lemma hypergraphIncidenceMatrix_mulVec {r : ℕ} (H : Hypergraph (Fin r))
    (a : Fin r → ℝ) (e : H.edgeSet) :
    (hypergraphIncidenceMatrix H *ᵥ a) e = ∑ i : Fin r, e.1.indicator a i := by
  classical
  simp only [hypergraphIncidenceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ e.1 <;> simp [hi]

private lemma hypergraphIncidenceMatrix_transpose_mulVec {r : ℕ} (H : Hypergraph (Fin r))
    [Fintype H.edgeSet] (y : H.edgeSet → ℝ) (i : Fin r) :
    ((hypergraphIncidenceMatrix H)ᵀ *ᵥ y) i =
      ∑ᶠ e : H.edgeSet, e.1.indicator (fun _ ↦ y e) i := by
  classical
  rw [finsum_eq_sum_of_fintype]
  simp only [hypergraphIncidenceMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases hi : i ∈ e.1 <;> simp [hi]

private lemma dualObj_le_coverSum {r : ℕ} {H : Hypergraph (Fin r)}
    {a : Fin r → ℝ} (ha : HypergraphCoverFeasible H a)
    {y : H.edgeSet → ℝ} (hy : HypergraphWeightedDualFeasible H y) :
    (∑ᶠ e : H.edgeSet, (e.1.ncard : ℝ) * y e) ≤ ∑ i : Fin r, a i := by
  classical
  let _ : Fintype H.edgeSet := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).fintype
  rw [finsum_eq_sum_of_fintype]
  calc ∑ e : H.edgeSet, (e.1.ncard : ℝ) * y e
      ≤ ∑ e : H.edgeSet, (∑ i : Fin r, e.1.indicator a i) * y e :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (ha.2 e.1 e.2) (hy.1 e)
    _ = ∑ i : Fin r, a i * ∑ e : H.edgeSet, e.1.indicator (fun _ ↦ y e) i := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hi : i ∈ e.1 <;> simp [hi, mul_comm]
    _ ≤ ∑ i : Fin r, a i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by simpa only [finsum_eq_sum_of_fintype] using hy.2 i) (ha.1 i)
    _ = ∑ i : Fin r, a i := by simp

/-- **LP strong duality and attainment for `hypergraphWeightedCoverNum`**: primal-optimal cover
weights `a` and dual-optimal edge weights `y` both attain `hypergraphWeightedCoverNum H`. -/
theorem exists_hypergraphCover_and_weightedDual_optimal {r : ℕ} (H : Hypergraph (Fin r)) :
    ∃ (a : Fin r → ℝ) (y : H.edgeSet → ℝ),
      HypergraphCoverFeasible H a ∧ HypergraphWeightedDualFeasible H y ∧
      (∑ i : Fin r, a i) = hypergraphWeightedCoverNum H ∧
      (∑ᶠ e : H.edgeSet, (e.1.ncard : ℝ) * y e) = hypergraphWeightedCoverNum H := by
  let _ : Fintype H.edgeSet := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).fintype
  let A := hypergraphIncidenceMatrix H
  let b : H.edgeSet → ℝ := fun e ↦ (e.1.ncard : ℝ)
  let c : Fin r → ℝ := fun _ ↦ 1
  have hP_iff : ∀ a, LinearProgramming.IsIneqPrimalFeasible A b a ↔ HypergraphCoverFeasible H a :=
    fun a ↦ by
      rw [LinearProgramming.isIneqPrimalFeasible_iff, hypergraphCoverFeasible_iff, and_comm]
      exact and_congr Iff.rfl ⟨fun h e he ↦ by
        simpa only [A, b, hypergraphIncidenceMatrix_mulVec] using h ⟨e, he⟩,
        fun h e ↦ by simpa only [A, b, hypergraphIncidenceMatrix_mulVec] using h e.1 e.2⟩
  have hD_iff : ∀ y,
      LinearProgramming.IsIneqDualFeasible A c y ↔ HypergraphWeightedDualFeasible H y :=
    fun y ↦ by
    rw [LinearProgramming.isIneqDualFeasible_iff, hypergraphWeightedDualFeasible_iff, and_comm]
    exact and_congr Iff.rfl (forall_congr' fun i ↦ by
      simp only [A, c, hypergraphIncidenceMatrix_transpose_mulVec])
  obtain ⟨a, y, ha_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨fun _ ↦ 1, (hP_iff _).mpr (hypergraphCoverFeasible_one H)⟩
      ⟨0, (hD_iff _).mpr (hypergraphWeightedDualFeasible_zero H)⟩
  have hc_dot : ∀ x : Fin r → ℝ, c ⬝ᵥ x = ∑ i : Fin r, x i := fun x ↦ by simp [c, dotProduct]
  have hb_dot : ∀ z : H.edgeSet → ℝ, b ⬝ᵥ z = ∑ᶠ e : H.edgeSet, (e.1.ncard : ℝ) * z e :=
    fun z ↦ by rw [finsum_eq_sum_of_fintype]; rfl
  have ha_val : ∑ i : Fin r, a i = hypergraphWeightedCoverNum H := by
    rw [← hc_dot a, ha_opt.dotProduct_eq_sInf, hypergraphWeightedCoverNum_def]; congr 1; ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, hP_iff, hc_dot]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  exact ⟨a, y, (hP_iff a).mp ha_opt.isIneqPrimalFeasible,
    (hD_iff y).mp hy_opt.isIneqDualFeasible, ha_val, by rw [← hb_dot y, ← hEq, hc_dot a, ha_val]⟩

/-- **Weighted fractional cover LP strong duality**: `hypergraphWeightedCoverNum H` equals the
supremum of `∑ᶠ e, |e| * y e` over all dual-feasible edge weights `y`. -/
theorem hypergraphWeightedCoverNum_eq_sSup_dual {r : ℕ} (H : Hypergraph (Fin r)) :
    hypergraphWeightedCoverNum H =
      sSup ((fun y : H.edgeSet → ℝ ↦ ∑ᶠ e : H.edgeSet, (e.1.ncard : ℝ) * y e) ''
        {y | HypergraphWeightedDualFeasible H y}) := by
  obtain ⟨a, y, ha, hy, ha_val, hy_val⟩ := exists_hypergraphCover_and_weightedDual_optimal H
  have hGreatest : IsGreatest ((fun z : H.edgeSet → ℝ ↦ ∑ᶠ e : H.edgeSet,
      (e.1.ncard : ℝ) * z e) '' {z | HypergraphWeightedDualFeasible H z})
      (hypergraphWeightedCoverNum H) :=
    ⟨⟨y, hy, hy_val⟩, fun _ ⟨_, hz, hs⟩ ↦ hs ▸ (dualObj_le_coverSum ha hz).trans_eq ha_val⟩
  exact hGreatest.csSup_eq.symm

/-- Feasibility of a fractional matching `y : Finset (Fin r) → ℝ` on `H`. -/
def FracMatchingFeasible {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r))
    (y : Finset (Fin r) → ℝ) : Prop :=
  (∀ e ∈ H.edges, 0 ≤ y e) ∧ ∀ i : Fin r, (∑ e ∈ H.edges with i ∈ e, y e) ≤ 1

/-- Definitional unfolding of `FracMatchingFeasible`. -/
lemma fracMatchingFeasible_def {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r))
    (y : Finset (Fin r) → ℝ) : FracMatchingFeasible H y =
      ((∀ e ∈ H.edges, 0 ≤ y e) ∧ ∀ i : Fin r, (∑ e ∈ H.edges with i ∈ e, y e) ≤ 1) := by rfl

/-- Characterization of `FracMatchingFeasible`. -/
@[simp, grind =]
lemma fracMatchingFeasible_iff {q r : ℕ} {H : TauCeti.UniformHypergraph q (Fin r)}
    {y : Finset (Fin r) → ℝ} : FracMatchingFeasible H y ↔
      (∀ e ∈ H.edges, 0 ≤ y e) ∧ ∀ i : Fin r, (∑ e ∈ H.edges with i ∈ e, y e) ≤ 1 := by rfl

/-- The zero weight function is always a feasible fractional matching. -/
theorem fracMatchingFeasible_zero {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r)) :
    FracMatchingFeasible H 0 := ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- The fractional matching number $\nu^*(H)$ of a `q`-uniform hypergraph `H`. -/
def fracMatchingNum {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r)) : ℝ :=
  sSup ((fun y : Finset (Fin r) → ℝ ↦ ∑ e ∈ H.edges, y e) '' {y | FracMatchingFeasible H y})

/-- Definitional unfolding of `fracMatchingNum`. -/
lemma fracMatchingNum_def {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r)) :
    fracMatchingNum H = sSup ((fun y : Finset (Fin r) → ℝ ↦ ∑ e ∈ H.edges, y e) ''
      {y | FracMatchingFeasible H y}) := by rfl

private noncomputable def uniformEdgesEquiv {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r)) :
    H.edges ≃ H.toHypergraph.edgeSet where
  toFun e := ⟨(e.1 : Set (Fin r)), H.coe_mem_toHypergraph_edgeSet.mpr e.2⟩
  invFun e := ⟨(Set.toFinite e.1).toFinset, H.coe_mem_toHypergraph_edgeSet.mp (by simp)⟩
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

private lemma sum_uniform_eq_finsum {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r))
    [Fintype H.toHypergraph.edgeSet] (z : H.toHypergraph.edgeSet → ℝ) (w : Finset (Fin r) → ℝ)
    (hw : ∀ e : H.edges, z (uniformEdgesEquiv H e) = w e.1) :
    (∑ e : H.toHypergraph.edgeSet, z e) = ∑ e ∈ H.edges, w e := by
  rw [← Fintype.sum_equiv (uniformEdgesEquiv H) (fun e ↦ z (uniformEdgesEquiv H e)) z
      (fun _ ↦ rfl), ← Finset.sum_attach H.edges w]
  exact Finset.sum_congr rfl fun e _ ↦ hw e

private lemma sum_uniform_inc_eq_finsum {q r : ℕ} (H : TauCeti.UniformHypergraph q (Fin r))
    (z : H.toHypergraph.edgeSet → ℝ) (w : Finset (Fin r) → ℝ)
    (hw : ∀ e : H.edges, z (uniformEdgesEquiv H e) = w e.1) (i : Fin r) :
    (∑ᶠ e : H.toHypergraph.edgeSet, e.1.indicator (fun _ ↦ z e) i) =
      ∑ e ∈ H.edges with i ∈ e, w e := by
  classical
  let _ : Fintype H.toHypergraph.edgeSet :=
    (H.toHypergraph.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).fintype
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_equiv (uniformEdgesEquiv H)
    (fun e ↦ (e.1 : Set (Fin r)).indicator (fun _ ↦ z (uniformEdgesEquiv H e)) i)
    (fun e ↦ e.1.indicator (fun _ ↦ z e) i) (fun _ ↦ rfl)]
  calc ∑ e : H.edges, (e.1 : Set (Fin r)).indicator (fun _ ↦ z (uniformEdgesEquiv H e)) i
      = ∑ e ∈ H.edges.attach, if i ∈ e.1 then w e.1 else 0 := Finset.sum_congr rfl fun e _ ↦ by
        by_cases hi : i ∈ e.1 <;> simp [hi, hw e]
    _ = ∑ e ∈ H.edges, if i ∈ e then w e else 0 :=
        Finset.sum_attach H.edges (fun e ↦ if i ∈ e then w e else 0)
    _ = ∑ e ∈ H.edges with i ∈ e, w e := by simp [Finset.sum_filter]

/-- For a `q`-uniform hypergraph (`q ≥ 2`), $\tau(H) = q\,\nu^*(H)$. -/
theorem hypergraphWeightedCoverNum_toHypergraph_eq_mul_fracMatchingNum {q r : ℕ}
    (hq : 2 ≤ q) (H : TauCeti.UniformHypergraph q (Fin r)) :
    hypergraphWeightedCoverNum H.toHypergraph = (q : ℝ) * fracMatchingNum H := by
  classical
  let _ : Fintype H.toHypergraph.edgeSet :=
    (H.toHypergraph.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).fintype
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hObj_eq : ∀ z : H.toHypergraph.edgeSet → ℝ,
      (∑ᶠ e : H.toHypergraph.edgeSet, (e.1.ncard : ℝ) * z e) =
        (q : ℝ) * ∑ e : H.toHypergraph.edgeSet, z e := fun z ↦ by
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [H.isUniform_toHypergraph.ncard_eq e.2]
  obtain ⟨a, y, ha_feas, hy_feas, ha_val, hy_val⟩ :=
    exists_hypergraphCover_and_weightedDual_optimal H.toHypergraph
  let yF : Finset (Fin r) → ℝ := fun e ↦
    if he : e ∈ H.edges then y (uniformEdgesEquiv H ⟨e, he⟩) else 0
  have hyF_hw : ∀ e : H.edges, y (uniformEdgesEquiv H e) = yF e.1 := fun e ↦ by simp [yF, e.2]
  have hyF_feas : FracMatchingFeasible H yF :=
    ⟨fun e he ↦ by simp only [yF]; split_ifs; exact hy_feas.1 _,
     fun i ↦ (sum_uniform_inc_eq_finsum H y yF hyF_hw i) ▸ hy_feas.2 i⟩
  have hyF_sum : (q : ℝ) * (∑ e ∈ H.edges, yF e) = hypergraphWeightedCoverNum H.toHypergraph := by
    rw [← sum_uniform_eq_finsum H y yF hyF_hw, ← hObj_eq y, hy_val]
  have hGreatest : IsGreatest ((fun z : Finset (Fin r) → ℝ ↦ ∑ e ∈ H.edges, z e) ''
      {z | FracMatchingFeasible H z}) (∑ e ∈ H.edges, yF e) := by
    refine ⟨⟨yF, hyF_feas, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    let zH : H.toHypergraph.edgeSet → ℝ := fun e ↦ z (Set.toFinite e.1).toFinset
    have hzH_hw : ∀ e : H.edges, zH (uniformEdgesEquiv H e) = z e.1 := fun e ↦ by
      simp [zH, uniformEdgesEquiv]
    have hzH_feas : HypergraphWeightedDualFeasible H.toHypergraph zH :=
      ⟨fun e ↦ hz.1 _ (H.coe_mem_toHypergraph_edgeSet.mp (by simp)),
       fun i ↦ (sum_uniform_inc_eq_finsum H zH z hzH_hw i).symm ▸ hz.2 i⟩
    have hObjLe : (q : ℝ) * (∑ e ∈ H.edges, z e) ≤ (q : ℝ) * (∑ e ∈ H.edges, yF e) := by
      rw [← sum_uniform_eq_finsum H zH z hzH_hw, ← hObj_eq zH, hyF_sum, ← ha_val]
      exact dualObj_le_coverSum ha_feas hzH_feas
    exact (mul_le_mul_iff_right₀ hqPos).mp hObjLe
  rw [fracMatchingNum_def, hGreatest.csSup_eq, hyF_sum]

/-! ### 4. Strong-independence product bound -/

private def finSegment (r a b : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun k : Fin r ↦ a ≤ k.1 ∧ k.1 < b

private lemma mem_finSegment_iff {r a b : ℕ} {k : Fin r} :
    k ∈ finSegment r a b ↔ a ≤ k.1 ∧ k.1 < b := by simp [finSegment]

private lemma card_finSegment {r a b : ℕ} (hbr : b ≤ r) : (finSegment r a b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_Ico.mpr (mem_finSegment_iff.mp hk)) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, by rw [Finset.mem_Ico] at hm; omega⟩,
      mem_finSegment_iff.mpr (Finset.mem_Ico.mp hm), rfl⟩

/-- For a nonempty `q`-uniform hypergraph (`q ≥ 1`) on `Fin r`, `H.strongIndepNum < r`. -/
theorem strongIndepNum_lt_of_edges_nonempty {q r : ℕ} (hq : 1 ≤ q)
    {H : TauCeti.UniformHypergraph q (Fin r)} (hNe : H.edges.Nonempty) :
    H.strongIndepNum < r := by
  by_contra! hge
  have heq : H.strongIndepNum = r := le_antisymm (by simpa using H.strongIndepNum_le_card) hge
  obtain ⟨I, hI, hIcard⟩ := H.exists_isStrongIndep_card_eq_strongIndepNum hq
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [heq] using hIcard)
  obtain ⟨e, he⟩ := hNe
  exact (TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI) e he (hIuniv ▸ Finset.subset_univ e)

/-- For a nonempty `q`-uniform hypergraph (`q ≥ 2`) on `Fin r`,
`r - H.strongIndepNum + q - 1 ≤ hypergraphWeightedCoverNum H.toHypergraph`. -/
theorem sub_strongIndepNum_le_hypergraphWeightedCoverNum {q r : ℕ} (hq : 2 ≤ q)
    {H : TauCeti.UniformHypergraph q (Fin r)} (hNe : H.edges.Nonempty) :
    ((r - H.strongIndepNum + q - 1 : ℕ) : ℝ) ≤ hypergraphWeightedCoverNum H.toHypergraph := by
  set α : ℕ := H.strongIndepNum
  have hα_lt : α < r := strongIndepNum_lt_of_edges_nonempty (by omega) hNe
  have hqr : q ≤ r := let ⟨e, he⟩ := hNe; (H.edge_card e he).symm.trans_le
    (e.card_le_univ.trans_eq (Fintype.card_fin r))
  have hα_lb : q - 1 ≤ α := by
    have h := H.pred_le_strongIndepNum (by omega) (by rw [Fintype.card_fin]; omega)
    omega
  rw [hypergraphWeightedCoverNum_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 1, hypergraphCoverFeasible_one H.toHypergraph, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  let σ : Equiv.Perm (Fin r) := Tuple.sort a
  let b : Fin r → ℝ := a ∘ σ
  have hb_mono : Monotone b := Tuple.monotone_sort a
  let T₀ := finSegment r 0 (α + 1)
  let S : Finset (Fin r) := T₀.map σ.toEmbedding
  have hS_card : S.card = α + 1 := by simp [S, T₀, card_finSegment (by omega : α + 1 ≤ r)]
  have hS_not : ¬ H.IsStrongIndep S := fun hI ↦ by have := hI.card_le_strongIndepNum; omega
  rw [TauCeti.UniformHypergraph.isStrongIndep_iff] at hS_not; push Not at hS_not
  obtain ⟨e, he, heS⟩ := hS_not
  have he_card : e.card = q := H.edge_card e he
  let ePre : Finset (Fin r) := e.map σ.symm.toEmbedding
  have hePre_sub : ePre ⊆ T₀ := fun k hk ↦ by
    rcases Finset.mem_map.mp hk with ⟨v, hv, rfl⟩
    rcases Finset.mem_map.mp (heS hv) with ⟨k', hk', hk'eq⟩
    simpa [σ.symm_apply_eq.mpr hk'eq.symm] using hk'
  let Ttop := finSegment r (α + 1 - q) (α + 1)
  have hTtop_card : Ttop.card = q := by rw [card_finSegment (by omega : α + 1 ≤ r)]; omega
  let k0 : Fin r := ⟨α + 1 - q, by omega⟩
  have hePre_le_Ttop : ∑ k ∈ ePre, b k ≤ ∑ k ∈ Ttop, b k := by
    have hcard_sdiff : (ePre \ Ttop).card = (Ttop \ ePre).card := by
      have h1 := Finset.card_sdiff_add_card_inter ePre Ttop
      have h2 := Finset.card_sdiff_add_card_inter Ttop ePre
      rw [Finset.inter_comm Ttop ePre] at h2
      have hePre_card : ePre.card = q := by simp [ePre, he_card]
      omega
    have hs1 : ∑ k ∈ ePre \ Ttop, b k ≤ (ePre \ Ttop).card • b k0 :=
      Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ by
        rcases Finset.mem_sdiff.mp hk with ⟨hk_e, hk_top⟩
        have hk_T0 := (mem_finSegment_iff.mp (hePre_sub hk_e)).2
        rw [mem_finSegment_iff, not_and_or, not_le, not_lt] at hk_top
        exact hb_mono (Fin.le_def.mpr (by change k.1 ≤ α + 1 - q; omega))
    have hs2 : (Ttop \ ePre).card • b k0 ≤ ∑ m ∈ Ttop \ ePre, b m :=
      Finset.card_nsmul_le_sum _ _ _ fun m hm ↦ hb_mono (Fin.le_def.mpr (by
        have := (mem_finSegment_iff.mp (Finset.mem_sdiff.mp hm).1).1
        change α + 1 - q ≤ m.1; omega))
    have hL : ∑ k ∈ ePre, b k = (∑ k ∈ ePre \ Ttop, b k) + ∑ k ∈ ePre ∩ Ttop, b k := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter ePre Ttop), Finset.sdiff_union_inter]
    have hR : ∑ k ∈ Ttop, b k = (∑ k ∈ Ttop \ ePre, b k) + ∑ k ∈ ePre ∩ Ttop, b k := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Ttop ePre),
        Finset.sdiff_union_inter]
    linarith [hs1.trans (hcard_sdiff ▸ hs2)]
  have hTtop_ge : (q : ℝ) ≤ ∑ k ∈ Ttop, b k := by
    have hcov := ha.2 (e : Set (Fin r)) (H.coe_mem_toHypergraph_edgeSet.mpr he)
    rw [Set.ncard_coe_finset, he_card, sum_indicator_coe_finset] at hcov
    have he_eq : ∑ i ∈ e, a i = ∑ k ∈ ePre, b k := by
      rw [show e = ePre.map σ.toEmbedding by ext i; simp [ePre], Finset.sum_map]; rfl
    linarith
  have hbkα_ge : 1 ≤ b ⟨α, by omega⟩ := by
    have hsum_le : ∑ k ∈ Ttop, b k ≤ (q : ℝ) * b ⟨α, by omega⟩ := calc
      ∑ k ∈ Ttop, b k ≤ ∑ _k ∈ Ttop, b ⟨α, by omega⟩ := Finset.sum_le_sum fun k hk ↦
          hb_mono (Fin.le_def.mpr (by
            have := (mem_finSegment_iff.mp hk).2; change k.1 ≤ α; omega))
      _ = (q : ℝ) * b ⟨α, by omega⟩ := by simp [hTtop_card]
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  let Ttail := finSegment r (α + 1) r
  have hTtail_card : Ttail.card = r - (α + 1) := card_finSegment le_rfl
  have hDisj : Disjoint Ttop Ttail := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [Ttop, Ttail, mem_finSegment_iff] at hk1 hk2; omega
  have hTtail_ge : ((r - (α + 1) : ℕ) : ℝ) ≤ ∑ k ∈ Ttail, b k := calc
    ((r - (α + 1) : ℕ) : ℝ) = ∑ _k ∈ Ttail, (1 : ℝ) := by simp [hTtail_card]
    _ ≤ ∑ k ∈ Ttail, b k := Finset.sum_le_sum fun k hk ↦
        hbkα_ge.trans (hb_mono (Fin.le_def.mpr (by
          have := (mem_finSegment_iff.mp hk).1; change α ≤ k.1; omega)))
  calc ((r - α + q - 1 : ℕ) : ℝ)
      = (q : ℝ) + ((r - (α + 1) : ℕ) : ℝ) := by
        rw [show r - α + q - 1 = q + (r - (α + 1)) by omega, Nat.cast_add]
    _ ≤ (∑ k ∈ Ttop, b k) + ∑ k ∈ Ttail, b k := add_le_add hTtop_ge hTtail_ge
    _ = ∑ k ∈ Ttop ∪ Ttail, b k := (Finset.sum_union hDisj).symm
    _ ≤ ∑ k : Fin r, b k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ ha.1 (σ k)
    _ = ∑ i : Fin r, a i := by simpa [b] using Equiv.sum_comp σ a

/-- **Strong-independence product bound**: for a nonempty $q$-uniform hypergraph
`H : TauCeti.UniformHypergraph q (Fin r)` (`q ≥ 2`) and `0 ≤ p ≤ criticalBias q`, if
`{ℱ i | i ∈ e}` is `q`-cross-intersecting for every `e ∈ H.edges`, then
$\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{r - \alpha(\mathcal{H}) + q - 1}$. -/
theorem prod_pBiasedMeasure_le_pow_strongIndepNum {X : Type*} [Fintype X] {q r : ℕ}
    (hq : 2 ≤ q) {H : TauCeti.UniformHypergraph q (Fin r)} (hNe : H.edges.Nonempty)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ criticalBias q) {ℱ : Fin r → Set (Finset X)}
    (hCross : ∀ e ∈ H.edges, Set.IsCrossIntersectingTuple (fun i : e ↦ ℱ i.1)) :
    ∏ i : Fin r, pBiasedMeasure p (ℱ i) ≤ p ^ (r - H.strongIndepNum + q - 1) := by
  have hNe' : E(H.toHypergraph).Nonempty :=
    let ⟨e, he⟩ := hNe; ⟨(e : Set (Fin r)), H.coe_mem_toHypergraph_edgeSet.mpr he⟩
  have hMain := prod_pBiasedMeasure_le_pow_hypergraphCoverNum hNe'
    (fun e he ↦ by rw [H.isUniform_toHypergraph.ncard_eq he]; exact hq) hp0
    (fun e he ↦ by rwa [H.isUniform_toHypergraph.ncard_eq he])
    fun e he ↦ by
      rw [H.toHypergraph_edgeSet] at he; obtain ⟨f, hf, rfl⟩ := he
      let φ : f ≃ (f : Set (Fin r)) :=
        ⟨fun i ↦ ⟨i.1, Finset.mem_coe.mpr i.2⟩, fun i ↦ ⟨i.1, Finset.mem_coe.mp i.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact isCrossIntersectingTuple_of_equiv φ (hCross f hf)
  have hp1 : p ≤ 1 := (hp.trans_lt (criticalBias_lt_one (by omega))).le
  have hPow :
      p ^ hypergraphWeightedCoverNum H.toHypergraph ≤ p ^ (r - H.strongIndepNum + q - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (Nat.cast_nonneg _)
      (sub_strongIndepNum_le_hypergraphWeightedCoverNum hq hNe)
  exact hMain.trans hPow

/-! ### 5. $(k, q)$-piercing product bound and tightness witness -/

/-- The $q$-uniform piercing index hypergraph of `ℱ : Fin r → Set (Finset X)`, whose edges are all
$q$-subsets `Q ⊆ Fin r` on which `{ℱ i | i ∈ Q}` is $q$-cross-intersecting. -/
def piercingIndexHypergraph {X : Type*} (r q : ℕ) (ℱ : Fin r → Set (Finset X)) :
    TauCeti.UniformHypergraph q (Fin r) where
  edges := by
    classical
    exact (Finset.univ : Finset (Fin r)).powersetCard q |>.filter fun Q ↦
      Set.IsCrossIntersectingTuple (fun i : Q ↦ ℱ i.1)
  edge_card _ he := by
    classical
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `piercingIndexHypergraph`. -/
lemma piercingIndexHypergraph_def {X : Type*} (r q : ℕ) (ℱ : Fin r → Set (Finset X)) :
    piercingIndexHypergraph r q ℱ =
      { edges := by
          classical
          exact (Finset.univ : Finset (Fin r)).powersetCard q |>.filter fun Q ↦
            Set.IsCrossIntersectingTuple (fun i : Q ↦ ℱ i.1)
        edge_card := fun _ he ↦ by
          classical
          exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 } := by rfl

/-- Membership characterization for hyperedges of `piercingIndexHypergraph`. -/
@[simp, grind =]
lemma mem_piercingIndexHypergraph_edges_iff {X : Type*} {r q : ℕ}
    {ℱ : Fin r → Set (Finset X)} {Q : Finset (Fin r)} :
    Q ∈ (piercingIndexHypergraph r q ℱ).edges ↔
      Q.card = q ∧ Set.IsCrossIntersectingTuple (fun i : Q ↦ ℱ i.1) := by
  classical
  simp [piercingIndexHypergraph_def]

/-- Under the $(k, q)$-piercing hypothesis ($2 \le q$, $k \le r$), `piercingIndexHypergraph r q ℱ`
is nonempty and has strong independence number at most `k - 1`. -/
theorem piercingIndexHypergraph_edges_nonempty_and_strongIndepNum_le {X : Type*}
    {r k q : ℕ} (hq : 2 ≤ q) (hkr : k ≤ r) {ℱ : Fin r → Set (Finset X)}
    (hPierce : ∀ S : Finset (Fin r), S.card = k →
      ∃ Q ⊆ S, Q.card = q ∧ Set.IsCrossIntersectingTuple (fun i : Q ↦ ℱ i.1)) :
    (piercingIndexHypergraph r q ℱ).edges.Nonempty ∧
      (piercingIndexHypergraph r q ℱ).strongIndepNum ≤ k - 1 := by
  obtain ⟨S₀, -, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (by simpa using hkr : k ≤ (Finset.univ : Finset (Fin r)).card)
  obtain ⟨Q₀, -, hQ₀_card, hQ₀_cross⟩ := hPierce S₀ hS₀_card
  refine ⟨⟨Q₀, mem_piercingIndexHypergraph_edges_iff.mpr ⟨hQ₀_card, hQ₀_cross⟩⟩, ?_⟩
  rw [(piercingIndexHypergraph r q ℱ).strongIndepNum_le_iff (by omega)]
  intro I hI; by_contra! hgt
  obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ I.card)
  obtain ⟨Q, hQS, hQcard, hQcross⟩ := hPierce S hScard
  exact (TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI) Q
    (mem_piercingIndexHypergraph_edges_iff.mpr ⟨hQcard, hQcross⟩) (hQS.trans hSI)

/-- **$(k, q)$-piercing $p$-biased product bound**: if $2 \le q \le k \le r$, $0 \le p \le
(q - 1)/q$, and among every $k$ of the families some $q$ are $q$-cross-intersecting, then
$\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^{r - k + q}$. -/
theorem prod_pBiasedMeasure_le_pow_piercing {X : Type*} [Fintype X]
    {r k q : ℕ} (hq : 2 ≤ q) (hqk : q ≤ k) (hkr : k ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ criticalBias q) {ℱ : Fin r → Set (Finset X)}
    (hPierce : ∀ S : Finset (Fin r), S.card = k →
      ∃ Q ⊆ S, Q.card = q ∧ Set.IsCrossIntersectingTuple (fun i : Q ↦ ℱ i.1)) :
    ∏ i : Fin r, pBiasedMeasure p (ℱ i) ≤ p ^ (r - k + q) := by
  obtain ⟨hNe, hα⟩ := piercingIndexHypergraph_edges_nonempty_and_strongIndepNum_le hq hkr hPierce
  have hMain := prod_pBiasedMeasure_le_pow_strongIndepNum hq hNe hp0 hp fun e he ↦
    (mem_piercingIndexHypergraph_edges_iff.mp he).2
  have hp1 : p ≤ 1 := (hp.trans_lt (criticalBias_lt_one (by omega))).le
  have hExp : r - k + q ≤ r - (piercingIndexHypergraph r q ℱ).strongIndepNum + q - 1 := by omega
  exact hMain.trans (pow_le_pow_of_le_one hp0 hp1 hExp)

/-- Tightness family for the $(k, q)$-piercing bound: `k - q` copies of `Set.univ` and
`r - k + q` copies of the principal $1$-star `principalStar j`. -/
def piercingTightnessFamily {X : Type*} (r k q : ℕ) (j : X) : Fin r → Set (Finset X) :=
  fun i ↦ if i.1 < k - q then Set.univ else principalStar j

/-- Definitional unfolding of `piercingTightnessFamily`. -/
lemma piercingTightnessFamily_def {X : Type*} (r k q : ℕ) (j : X) :
    piercingTightnessFamily r k q j =
      fun i : Fin r ↦ if i.1 < k - q then Set.univ else principalStar j := by rfl

/-- Coordinatewise evaluation of `piercingTightnessFamily`. -/
@[simp, grind =]
lemma piercingTightnessFamily_apply {X : Type*} (r k q : ℕ) (j : X) (i : Fin r) :
    piercingTightnessFamily r k q j i =
      if i.1 < k - q then Set.univ else principalStar j := by rfl

/-- The witness `piercingTightnessFamily r k q j` satisfies $(k, q)$-piercing and attains
$\prod_{i=1}^r \mu_p(\mathcal{F}_i) = p^{r - k + q}$. -/
theorem piercingTightnessFamily_spec {X : Type*} [Fintype X]
    {r k q : ℕ} (hqk : q ≤ k) (hkr : k ≤ r) (j : X) (p : ℝ) :
    (∀ S : Finset (Fin r), S.card = k →
      ∃ Q ⊆ S, Q.card = q ∧
        Set.IsCrossIntersectingTuple (fun i : Q ↦ piercingTightnessFamily r k q j i)) ∧
    ∏ i : Fin r, pBiasedMeasure p (piercingTightnessFamily r k q j i) = p ^ (r - k + q) := by
  let U₀ := finSegment r 0 (k - q)
  let U₁ := finSegment r (k - q) r
  have hU₀_card : U₀.card = k - q := by
    dsimp only [U₀]; rw [card_finSegment (by omega : k - q ≤ r), Nat.sub_zero]
  have hU₁_card : U₁.card = r - k + q := by rw [card_finSegment le_rfl]; omega
  refine ⟨fun S hScard ↦ ?_, ?_⟩
  · let S₀ := S.filter (fun i ↦ i.1 < k - q)
    let S₁ := S.filter (fun i ↦ ¬ i.1 < k - q)
    have hPart : S₀.card + S₁.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin r ↦ i.1 < k - q)
    have hS₀_le : S₀.card ≤ k - q := (Finset.card_le_card fun i hi ↦
      mem_finSegment_iff.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hi).2⟩).trans_eq hU₀_card
    obtain ⟨Q, hQS₁, hQcard⟩ := Finset.exists_subset_card_eq (by omega : q ≤ S₁.card)
    refine ⟨Q, hQS₁.trans (Finset.filter_subset _ _), hQcard, ?_⟩
    rw [show (fun i : Q ↦ piercingTightnessFamily r k q j i.1) = fun _ : Q ↦ principalStar j by
      ext i A; simp [(Finset.mem_filter.mp (hQS₁ i.2)).2]]
    exact isCrossIntersectingTuple_const_principalStar j
  · have hDisj : Disjoint U₀ U₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦ by
      simp only [U₀, U₁, mem_finSegment_iff] at hi0 hi1; omega
    have hUnion : U₀ ∪ U₁ = Finset.univ := by
      ext i; simp only [U₀, U₁, Finset.mem_union, mem_finSegment_iff, Finset.mem_univ, iff_true]
      exact (lt_or_ge i.1 (k - q)).imp (fun h ↦ ⟨Nat.zero_le _, h⟩) (fun h ↦ ⟨h, i.isLt⟩)
    have hP₀ : ∏ i ∈ U₀, pBiasedMeasure p (piercingTightnessFamily r k q j i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [(mem_finSegment_iff.mp hi).2, pBiasedMeasure_univ]
    have hP₁ : ∏ i ∈ U₁, pBiasedMeasure p (piercingTightnessFamily r k q j i) =
        p ^ (r - k + q) := calc
      ∏ i ∈ U₁, pBiasedMeasure p (piercingTightnessFamily r k q j i)
          = ∏ _i ∈ U₁, p := Finset.prod_congr rfl fun i hi ↦ by
            have hnot : ¬ i.1 < k - q := by have := (mem_finSegment_iff.mp hi).1; omega
            simp [hnot, pBiasedMeasure_principalStar]
      _ = p ^ U₁.card := by simp
      _ = p ^ (r - k + q) := by rw [hU₁_card]
    rw [← hUnion, Finset.prod_union hDisj, hP₀, hP₁, one_mul]

end Papers.arxiv_2606_15618
