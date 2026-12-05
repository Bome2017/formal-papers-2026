module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Meiqin Wei, Gang Yang, "A
   complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the
   discrepancy game", arXiv:2606.13309, https://arxiv.org/abs/2606.13309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13309.Game
public import Papers.arxiv_2606_13309.Factors

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases

/-!
# Biased Discrepancy Criterion (Main Theorem)

This module formalizes the one-edge exchange estimate, the simultaneous $p$-subset selection lemma,
the upper and lower multiplicative round potentials $\Phi^+_{e,i}$ and $\Phi^-_{e,i}$, the general
complete-round and incomplete-round potential theorems on finite boards, the biased discrepancy
criterion on finite hypergraphs (`Hypergraph V`), and concrete unbiased and biased non-vacuity
witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_13309.exchangeTerm`,
  `Papers.arxiv_2606_13309.one_edge_potential_le_zero`: one-edge exchange term $H_C(i, j)$ and
  its upper bound $C^i M^j - 1 + H_C(i, j) / q \le 0$ whenever $p C + M^q \le p + 1$.
- `Papers.arxiv_2606_13309.simultaneous_potential_le_zero`,
  `Papers.arxiv_2606_13309.exists_min_simultaneous_potential_le_zero`: simultaneous $p$-subset
  selection bound $\sum_{r \in I} w_r (C_r^{|E_r \cap S|} M_r^{|E_r \cap T|} - 1) \le 0$ for any
  minimizing $p$-subset $S \subseteq X$ and any $q$-subset $T \subseteq X \setminus S$.
- `Papers.arxiv_2606_13309.upperEdgePotential`,
  `Papers.arxiv_2606_13309.lowerEdgePotential`, `Papers.arxiv_2606_13309.totalPotential`:
  exponential-normalizing edge potentials and their sum across an arbitrary finite edge family.
- `Papers.arxiv_2606_13309.balancerComplete_potential_le_one`,
  `Papers.arxiv_2606_13309.balancerGameWins_potential_le_one_tight`,
  `Papers.arxiv_2606_13309.balancerGameWins_potential_le_one`: invariant-based complete-round
  potential theorem and full-game density-deviation bounds (with tight incomplete-round error and
  the $p + q - 1$ perturbation bound) without divisibility or nonempty-edge assumptions.
- `Papers.arxiv_2606_13309.biased_discrepancy_criterion`,
  `Papers.arxiv_2606_13309.biased_discrepancy_criterion_wins`,
  `Papers.arxiv_2606_13309.biased_discrepancy_criterion_share`,
  `Papers.arxiv_2606_13309.biased_discrepancy_criterion_share_wins`: biased discrepancy criterion
  for `Hypergraph V` in both signed-discrepancy and density-deviation forms.
- `Papers.arxiv_2606_13309.nonneg_targets_of_potential_le_one`,
  `Papers.arxiv_2606_13309.exists_hypergraph_fin_four_criterion_witness`,
  `Papers.arxiv_2606_13309.exists_hypergraph_fin_three_biased_criterion_witness`: nonnegativity of
  admissible targets forced by the potential condition, together with nontrivial unbiased $(1:1)$
  and biased $(2:1)$ non-vacuity witnesses.

## Source correspondence

- Section 1 (`biased.tex`, Theorem 1.4 / `\label{thm:main}`, lines 281–305):
  `biased_discrepancy_criterion`, `biased_discrepancy_criterion_wins`,
  `biased_discrepancy_criterion_share`, `biased_discrepancy_criterion_share_wins`. The statements
  here generalize Theorem 1.4 by omitting the edge-nonemptiness hypothesis (`H.HasNonemptyEdges`)
  and the explicit nonnegativity hypothesis $0 \le L_e^+, L_e^-$ (which follows from the exponential
  sum bound via `nonneg_targets_of_potential_le_one`).
- Section 2 (`biased.tex`, lines 390–429, `\eqref{hcij}` and Lemma 2.1 / `\label{lem-1}`):
  `exchangeTerm` and `one_edge_potential_le_zero`.
- Section 2 (`biased.tex`, lines 434–559, Lemma 2.2 / `\label{lem2-2}`):
  `simultaneous_potential_le_zero` (strictly generalized by omitting the redundant `E_r ⊆ X` and
  `|X| \ge p + q` assumptions when `S` and `T` are given) and
  `exists_min_simultaneous_potential_le_zero`.
- Section 2 (`biased.tex`, lines 647–965, potential definition and round-by-round induction):
  `upperEdgePotential`, `lowerEdgePotential`, `totalPotential`, `balancerComplete_potential_le_one`,
  and `discrepancy_bounds_of_totalPotential_le_one`.
- Section 3 (`biased.tex`, lines 1524–1530, final incomplete-round perturbation):
  `balancerGameWins_potential_le_one_tight`, `balancerGameWins_potential_le_one`, and
  `incomplete_round_card_diff_le`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_2606_13309

/-! ### One-edge exchange term and estimate -/

section OneEdge

/-- The one-edge exchange quantity
`H_C(i, j) = (C - 1) ((p - i) j C^i - i (q - j) C^{i - 1})`
measuring the total single-swap variation of `C^{|e ∩ S|}` over pairs `(x, y) ∈ S × T`. -/
noncomputable def exchangeTerm (p q : ℕ) (C : ℝ) (i j : ℕ) : ℝ :=
  (C - 1) * (((p - i : ℕ) : ℝ) * (j : ℝ) * C ^ i - (i : ℝ) * ((q - j : ℕ) : ℝ) * C ^ (i - 1))

/-- Definitional unfolding of `exchangeTerm`. -/
lemma exchangeTerm_def (p q : ℕ) (C : ℝ) (i j : ℕ) :
    exchangeTerm p q C i j =
      (C - 1) *
        (((p - i : ℕ) : ℝ) * (j : ℝ) * C ^ i - (i : ℝ) * ((q - j : ℕ) : ℝ) * C ^ (i - 1)) := by
  rfl

/-- Evaluative rewrite for `exchangeTerm`. -/
@[simp, grind =]
theorem exchangeTerm_apply (p q : ℕ) (C : ℝ) (i j : ℕ) :
    exchangeTerm p q C i j =
      (C - 1) *
        (((p - i : ℕ) : ℝ) * (j : ℝ) * C ^ i - (i : ℝ) * ((q - j : ℕ) : ℝ) * C ^ (i - 1)) := by
  rfl

private lemma one_edge_concavity_bound {p q j : ℕ} (hq : 0 < q) (hj : j ≤ q)
    {C M : ℝ} (hM : 0 < M) (hcond : (p : ℝ) * C + M ^ q ≤ (p : ℝ) + 1) :
    M ^ j ≤ 1 - ((j : ℝ) / (q : ℝ)) * (p : ℝ) * (C - 1) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let w₁ : ℝ := (j : ℝ) / (q : ℝ)
  let w₂ : ℝ := ((q - j : ℕ) : ℝ) / (q : ℝ)
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hwSum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂, Nat.cast_sub hj]
    field_simp [hqPos.ne']
    ring
  have hGeom :=
    Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (pow_nonneg hM.le q) zero_le_one hwSum
  have hLHS : (M ^ q) ^ w₁ * (1 : ℝ) ^ w₂ = M ^ j := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_natCast M q, ← Real.rpow_mul hM.le]
    have hExp : (q : ℝ) * w₁ = (j : ℝ) := by
      simp only [w₁]
      field_simp [hqPos.ne']
    rw [hExp, Real.rpow_natCast]
  have hMqLe : M ^ q ≤ (p : ℝ) + 1 - (p : ℝ) * C := by linarith
  have hRHS : w₁ * (M ^ q) + w₂ * 1 ≤ 1 - w₁ * (p : ℝ) * (C - 1) := by
    have hMul : w₁ * (M ^ q) ≤ w₁ * ((p : ℝ) + 1 - (p : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hMqLe hw₁
    have hw₂Eq : w₂ = 1 - w₁ := by linarith
    rw [mul_one, hw₂Eq]
    linarith
  exact (hLHS ▸ hGeom).trans hRHS

private lemma pow_sub_one_le_exchange_tail {C : ℝ} (hC : 0 < C) {i j q : ℕ} (hq : 0 < q) :
    C ^ i - 1 - (i : ℝ) * (C - 1) * C ^ (i - 1) * (1 + ((j : ℝ) / (q : ℝ)) * (C - 1)) ≤ 0 := by
  cases i with
  | zero => simp
  | succ k =>
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hρNonneg : 0 ≤ (j : ℝ) / (q : ℝ) := by positivity
    simp only [Nat.add_sub_cancel]
    have hGeom : (∑ m ∈ Finset.range (k + 1), C ^ m) * (C - 1) = C ^ (k + 1) - 1 :=
      geom_sum_mul C (k + 1)
    rcases le_or_gt 1 C with hCge | hClt
    · have hSumLe : ∑ m ∈ Finset.range (k + 1), C ^ m ≤ ((k + 1 : ℕ) : ℝ) * C ^ k := by
        calc
          ∑ m ∈ Finset.range (k + 1), C ^ m
              ≤ ∑ _m ∈ Finset.range (k + 1), C ^ k := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                exact pow_le_pow_right₀ hCge hmk
          _ = ((k + 1 : ℕ) : ℝ) * C ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
      have hSubLe : C ^ (k + 1) - 1 ≤ ((k + 1 : ℕ) : ℝ) * (C - 1) * C ^ k := by
        rw [← hGeom]
        have h1 : (∑ m ∈ Finset.range (k + 1), C ^ m) * (C - 1) ≤
            (((k + 1 : ℕ) : ℝ) * C ^ k) * (C - 1) :=
          mul_le_mul_of_nonneg_right hSumLe (sub_nonneg.mpr hCge)
        linarith
      have hFactorGe : 1 ≤ 1 + ((j : ℝ) / (q : ℝ)) * (C - 1) := by
        have h0 : 0 ≤ ((j : ℝ) / (q : ℝ)) * (C - 1) := mul_nonneg hρNonneg (sub_nonneg.mpr hCge)
        linarith
      have hTailLe :
          ((k + 1 : ℕ) : ℝ) * (C - 1) * C ^ k ≤
            ((k + 1 : ℕ) : ℝ) * (C - 1) * C ^ k * (1 + ((j : ℝ) / (q : ℝ)) * (C - 1)) := by
        have hNonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (C - 1) * C ^ k :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hCge)) (pow_nonneg hC.le k)
        exact le_mul_of_one_le_right hNonneg hFactorGe
      linarith
    · have hSumGe : ((k + 1 : ℕ) : ℝ) * C ^ k ≤ ∑ m ∈ Finset.range (k + 1), C ^ m := by
        calc
          ((k + 1 : ℕ) : ℝ) * C ^ k
              = ∑ _m ∈ Finset.range (k + 1), C ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ Finset.range (k + 1), C ^ m := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                exact pow_le_pow_of_le_one hC.le hClt.le hmk
      have hOneMinus : (∑ m ∈ Finset.range (k + 1), C ^ m) * (1 - C) = 1 - C ^ (k + 1) := by
        linarith [hGeom]
      have hSubGe : ((k + 1 : ℕ) : ℝ) * (1 - C) * C ^ k ≤ 1 - C ^ (k + 1) := by
        rw [← hOneMinus]
        have h1 : (((k + 1 : ℕ) : ℝ) * C ^ k) * (1 - C) ≤
            (∑ m ∈ Finset.range (k + 1), C ^ m) * (1 - C) :=
          mul_le_mul_of_nonneg_right hSumGe (sub_nonneg.mpr hClt.le)
        linarith
      have hFactorLe : 1 + ((j : ℝ) / (q : ℝ)) * (C - 1) ≤ 1 := by
        have h0 : ((j : ℝ) / (q : ℝ)) * (C - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hρNonneg (sub_nonpos.mpr hClt.le)
        linarith
      have hTailLe :
          ((k + 1 : ℕ) : ℝ) * (1 - C) * C ^ k * (1 + ((j : ℝ) / (q : ℝ)) * (C - 1)) ≤
            ((k + 1 : ℕ) : ℝ) * (1 - C) * C ^ k := by
        have hNonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - C) * C ^ k :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hClt.le))
            (pow_nonneg hC.le k)
        exact mul_le_of_le_one_right hNonneg hFactorLe
      linarith

/-- One-edge potential estimate: for `0 < q`, `0 < C`, `0 < M`, `i ≤ p`, `j ≤ q`, and
`p * C + M ^ q ≤ p + 1`, the exchange-adjusted multiplicative increment satisfies
`C ^ i * M ^ j - 1 + exchangeTerm p q C i j / q ≤ 0`. -/
theorem one_edge_potential_le_zero {p q : ℕ} (hq : 0 < q) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    {i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (hcond : (p : ℝ) * C + M ^ q ≤ (p : ℝ) + 1) :
    C ^ i * M ^ j - 1 + exchangeTerm p q C i j / (q : ℝ) ≤ 0 := by
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hMj : M ^ j ≤ 1 - ((j : ℝ) / (q : ℝ)) * (p : ℝ) * (C - 1) :=
    one_edge_concavity_bound hq hj hM hcond
  have hCiNonneg : 0 ≤ C ^ i := pow_nonneg hC.le i
  have hFirst :
      C ^ i * M ^ j - 1 ≤ C ^ i - 1 - ((j : ℝ) / (q : ℝ)) * (p : ℝ) * (C - 1) * C ^ i := by
    have hMul := mul_le_mul_of_nonneg_left hMj hCiNonneg
    linarith
  have hExch :
      exchangeTerm p q C i j / (q : ℝ) =
        (C - 1) * ((((p : ℝ) - (i : ℝ)) * ((j : ℝ) / (q : ℝ))) * C ^ i -
          (i : ℝ) * (1 - (j : ℝ) / (q : ℝ)) * C ^ (i - 1)) := by
    rw [exchangeTerm_apply, Nat.cast_sub hi, Nat.cast_sub hj]
    field_simp [hqPos.ne']
  have hComb :
      C ^ i - 1 - ((j : ℝ) / (q : ℝ)) * (p : ℝ) * (C - 1) * C ^ i +
          exchangeTerm p q C i j / (q : ℝ) =
        C ^ i - 1 - (i : ℝ) * (C - 1) * C ^ (i - 1) * (1 + ((j : ℝ) / (q : ℝ)) * (C - 1)) := by
    rw [hExch]
    cases i with
    | zero => simp; ring
    | succ k =>
      have hPow : C ^ (k + 1) = C * C ^ k := by ring
      simp only [Nat.add_sub_cancel]
      rw [hPow]
      ring
  have hTail := pow_sub_one_le_exchange_tail hC (i := i) (j := j) hq
  linarith

end OneEdge

/-! ### Simultaneous `p`-subset selection lemma -/

section SimultaneousSelection

private lemma mem_inter_insert_erase_of_notMem_of_mem {V : Type*} [DecidableEq V]
    {E S : Finset V} {x y : V} (hxE : x ∉ E) (hyE : y ∈ E) :
    E ∩ insert y (S.erase x) = insert y (E ∩ S) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hzE, rfl | ⟨_, hzS⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hzE, hzS⟩
  · rintro (rfl | ⟨hzE, hzS⟩)
    · exact ⟨hyE, Or.inl rfl⟩
    · exact ⟨hzE, Or.inr ⟨fun hzx ↦ hxE (hzx ▸ hzE), hzS⟩⟩

private lemma mem_inter_insert_erase_of_mem_of_notMem {V : Type*} [DecidableEq V]
    {E S : Finset V} {x y : V} (hyE : y ∉ E) :
    E ∩ insert y (S.erase x) = (E ∩ S).erase x := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hzE, rfl | ⟨hzx, hzS⟩⟩
    · exact absurd hzE hyE
    · exact ⟨hzx, hzE, hzS⟩
  · rintro ⟨hzx, hzE, hzS⟩
    exact ⟨hzE, Or.inr ⟨hzx, hzS⟩⟩

private lemma mem_inter_insert_erase_of_mem_of_mem {V : Type*} [DecidableEq V]
    {E S : Finset V} {x y : V} (hyE : y ∈ E) :
    E ∩ insert y (S.erase x) = insert y ((E ∩ S).erase x) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hzE, rfl | ⟨hzx, hzS⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hzx, hzE, hzS⟩
  · rintro (rfl | ⟨hzx, hzE, hzS⟩)
    · exact ⟨hyE, Or.inl rfl⟩
    · exact ⟨hzE, Or.inr ⟨hzx, hzS⟩⟩

private lemma mem_inter_insert_erase_of_notMem_of_notMem {V : Type*} [DecidableEq V]
    {E S : Finset V} {x y : V} (hxE : x ∉ E) (hyE : y ∉ E) :
    E ∩ insert y (S.erase x) = E ∩ S := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hzE, rfl | ⟨_, hzS⟩⟩
    · exact absurd hzE hyE
    · exact ⟨hzE, hzS⟩
  · rintro ⟨hzE, hzS⟩
    exact ⟨hzE, Or.inr ⟨fun hzx ↦ hxE (hzx ▸ hzE), hzS⟩⟩

private lemma inner_swap_term {V : Type*} [DecidableEq V]
    (E S T : Finset V) (hDisj : Disjoint S T) (c : ℝ) {x y : V} (hx : x ∈ S) (hy : y ∈ T) :
    c ^ (E ∩ insert y (S.erase x)).card - c ^ (E ∩ S).card =
      if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
      else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0) := by
  have hyNotS : y ∉ S := Finset.disjoint_right.mp hDisj hy
  have hyNotES : y ∉ E ∩ S := fun h ↦ hyNotS (Finset.mem_inter.mp h).2
  by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
  · simp only [hxE, hyE, ↓reduceIte]
    rw [mem_inter_insert_erase_of_mem_of_mem hyE]
    have hxES : x ∈ E ∩ S := Finset.mem_inter.mpr ⟨hxE, hx⟩
    have hyErase : y ∉ (E ∩ S).erase x := fun h ↦ hyNotES (Finset.erase_subset x (E ∩ S) h)
    rw [Finset.card_insert_of_notMem hyErase, Finset.card_erase_of_mem hxES]
    have hPos : 1 ≤ (E ∩ S).card := Finset.card_pos.mpr ⟨x, hxES⟩
    rw [Nat.sub_add_cancel hPos, sub_self]
  · simp only [hxE, hyE, ↓reduceIte]
    rw [mem_inter_insert_erase_of_mem_of_notMem hyE]
    have hxES : x ∈ E ∩ S := Finset.mem_inter.mpr ⟨hxE, hx⟩
    rw [Finset.card_erase_of_mem hxES]
    have hPos : 1 ≤ (E ∩ S).card := Finset.card_pos.mpr ⟨x, hxES⟩
    have hPow : c ^ (E ∩ S).card = c * c ^ ((E ∩ S).card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hPos, pow_succ']
    rw [hPow]; ring
  · simp only [hxE, hyE, ↓reduceIte]
    rw [mem_inter_insert_erase_of_notMem_of_mem hxE hyE, Finset.card_insert_of_notMem hyNotES,
      pow_succ']
    ring
  · simp only [hxE, hyE, ↓reduceIte]
    rw [mem_inter_insert_erase_of_notMem_of_notMem hxE hyE, sub_self]

private lemma inner_swap_sum_eq_exchangeTerm {V : Type*} [DecidableEq V]
    {p q : ℕ} {E S T : Finset V} (hSCard : S.card = p) (hTCard : T.card = q)
    (hDisj : Disjoint S T) (c : ℝ) :
    ∑ x ∈ S, ∑ y ∈ T, (c ^ (E ∩ insert y (S.erase x)).card - c ^ (E ∩ S).card) =
      exchangeTerm p q c (E ∩ S).card (E ∩ T).card := by
  have hCongr :
      ∑ x ∈ S, ∑ y ∈ T, (c ^ (E ∩ insert y (S.erase x)).card - c ^ (E ∩ S).card) =
        ∑ x ∈ S, ∑ y ∈ T,
          (if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
           else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0)) := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    exact inner_swap_term E S T hDisj c hx hy
  rw [hCongr]
  have hSplitX :=
    (Finset.sum_filter_add_sum_filter_not S (· ∈ E)
      (fun x ↦ ∑ y ∈ T,
        if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
        else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0))).symm
  rw [hSplitX]
  have hFirst :
      ∑ x ∈ S.filter (· ∈ E), ∑ y ∈ T,
          (if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
           else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0)) =
        -(((E ∩ S).card : ℝ) * ((q - (E ∩ T).card : ℕ) : ℝ) * (c - 1) *
          c ^ ((E ∩ S).card - 1)) := by
    have h1 :
        ∑ x ∈ S.filter (· ∈ E), ∑ y ∈ T,
            (if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
             else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0)) =
          ∑ _x ∈ S.filter (· ∈ E), ∑ y ∈ T,
            (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1))) := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    have hY :
        (∑ y ∈ T, if y ∈ E then (0 : ℝ) else -((c - 1) * c ^ ((E ∩ S).card - 1))) =
          -((q - (E ∩ T).card : ℕ) : ℝ) * ((c - 1) * c ^ ((E ∩ S).card - 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ E)]
      have hYes :
          ∑ y ∈ T.filter (· ∈ E),
              (if y ∈ E then (0 : ℝ) else -((c - 1) * c ^ ((E ∩ S).card - 1))) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        simp [(Finset.mem_filter.mp hy).2]
      have hNo :
          ∑ y ∈ T.filter (· ∉ E),
              (if y ∈ E then (0 : ℝ) else -((c - 1) * c ^ ((E ∩ S).card - 1))) =
            ∑ _y ∈ T.filter (· ∉ E), -((c - 1) * c ^ ((E ∩ S).card - 1)) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [(Finset.mem_filter.mp hy).2]
      have hFilterNo : T.filter (· ∉ E) = T \ (E ∩ T) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; grind
      have hCardNo : (T.filter (· ∉ E)).card = q - (E ∩ T).card := by
        rw [hFilterNo, Finset.card_sdiff_of_subset Finset.inter_subset_right, hTCard]
      rw [hYes, zero_add, hNo, Finset.sum_const, hCardNo, nsmul_eq_mul]
      ring
    have hFilterYes : S.filter (· ∈ E) = E ∩ S := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm
    rw [h1]
    simp_rw [hY]
    rw [Finset.sum_const, hFilterYes, nsmul_eq_mul]
    ring
  have hSecond :
      ∑ x ∈ S.filter (· ∉ E), ∑ y ∈ T,
          (if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
           else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0)) =
        ((p - (E ∩ S).card : ℕ) : ℝ) * ((E ∩ T).card : ℝ) * (c - 1) * c ^ (E ∩ S).card := by
    have h1 :
        ∑ x ∈ S.filter (· ∉ E), ∑ y ∈ T,
            (if x ∈ E then (if y ∈ E then 0 else -((c - 1) * c ^ ((E ∩ S).card - 1)))
             else (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0)) =
          ∑ _x ∈ S.filter (· ∉ E), ∑ y ∈ T,
            (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    have hY :
        (∑ y ∈ T, if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0) =
          ((E ∩ T).card : ℝ) * ((c - 1) * c ^ (E ∩ S).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ E)]
      have hYes :
          ∑ y ∈ T.filter (· ∈ E), (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0) =
            ∑ _y ∈ T.filter (· ∈ E), ((c - 1) * c ^ (E ∩ S).card) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [(Finset.mem_filter.mp hy).2]
      have hNo :
          ∑ y ∈ T.filter (· ∉ E), (if y ∈ E then (c - 1) * c ^ (E ∩ S).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        simp [(Finset.mem_filter.mp hy).2]
      have hFilterYes : T.filter (· ∈ E) = E ∩ T := by
        ext y; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm
      rw [hYes, hNo, add_zero, Finset.sum_const, hFilterYes, nsmul_eq_mul]
    have hFilterNo : S.filter (· ∉ E) = S \ (E ∩ S) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; grind
    have hCardNo : (S.filter (· ∉ E)).card = p - (E ∩ S).card := by
      rw [hFilterNo, Finset.card_sdiff_of_subset Finset.inter_subset_right, hSCard]
    rw [h1]
    simp_rw [hY]
    rw [Finset.sum_const, hCardNo, nsmul_eq_mul]
    ring
  rw [hFirst, hSecond, exchangeTerm_apply]
  ring

/-- Simultaneous `p`-subset selection bound: if `S ⊆ X` has size `p` and minimizes
`∑ r ∈ I, w r * (C r) ^ |E r ∩ A|` among all `p`-subsets `A ⊆ X`, where `w r ≥ 0`,
`C r, M r > 0`, and `p * C r + (M r) ^ q ≤ p + 1` for each `r ∈ I`, then for every
`q`-subset `T ⊆ X \ S`,
`∑ r ∈ I, w r * ((C r) ^ |E r ∩ S| * (M r) ^ |E r ∩ T| - 1) ≤ 0`. -/
theorem simultaneous_potential_le_zero {V ι : Type*} [DecidableEq V] {p q : ℕ} (hq : 0 < q)
    {X : Finset V} {I : Finset ι} {E : ι → Finset V}
    {w C M : ι → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r) (hC : ∀ r ∈ I, 0 < C r) (hM : ∀ r ∈ I, 0 < M r)
    (hcond : ∀ r ∈ I, (p : ℝ) * C r + (M r) ^ q ≤ (p : ℝ) + 1)
    {S : Finset V} (hSSub : S ⊆ X) (hSCard : S.card = p)
    (hMin : ∀ A ∈ X.powersetCard p,
      ∑ r ∈ I, w r * (C r) ^ (E r ∩ S).card ≤ ∑ r ∈ I, w r * (C r) ^ (E r ∩ A).card) :
    ∀ T ⊆ X \ S, T.card = q →
      ∑ r ∈ I, w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1) ≤ 0 := by
  intro T hTSub hTCard
  have hDisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_sdiff.mp (hTSub hxT)).2 hxS
  have hDeltaNonneg :
      0 ≤ ∑ x ∈ S, ∑ y ∈ T,
        ((∑ r ∈ I, w r * (C r) ^ (E r ∩ insert y (S.erase x)).card) -
          ∑ r ∈ I, w r * (C r) ^ (E r ∩ S).card) := by
    refine Finset.sum_nonneg fun x hxS ↦ Finset.sum_nonneg fun y hyT ↦ ?_
    have hySub : y ∈ X \ S := hTSub hyT
    have hyX : y ∈ X := (Finset.mem_sdiff.mp hySub).1
    have hyNotS : y ∉ S := (Finset.mem_sdiff.mp hySub).2
    have hyNotErase : y ∉ S.erase x := fun h ↦ hyNotS (Finset.erase_subset x S h)
    have hSwapMem : insert y (S.erase x) ∈ X.powersetCard p := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hyX, (Finset.erase_subset x S).trans hSSub⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hyNotErase, Finset.card_erase_of_mem hxS, hSCard]
      have hPos : 1 ≤ p := hSCard ▸ Finset.card_pos.mpr ⟨x, hxS⟩
      omega
    exact sub_nonneg.mpr (hMin _ hSwapMem)
  have hSwapEq :
      (∑ x ∈ S, ∑ y ∈ T,
        ((∑ r ∈ I, w r * (C r) ^ (E r ∩ insert y (S.erase x)).card) -
          ∑ r ∈ I, w r * (C r) ^ (E r ∩ S).card)) =
        ∑ r ∈ I, w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card := by
    calc
      (∑ x ∈ S, ∑ y ∈ T,
          ((∑ r ∈ I, w r * (C r) ^ (E r ∩ insert y (S.erase x)).card) -
            ∑ r ∈ I, w r * (C r) ^ (E r ∩ S).card))
          = ∑ x ∈ S, ∑ y ∈ T, ∑ r ∈ I,
              w r * ((C r) ^ (E r ∩ insert y (S.erase x)).card - (C r) ^ (E r ∩ S).card) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
      _ = ∑ x ∈ S, ∑ r ∈ I, ∑ y ∈ T,
            w r * ((C r) ^ (E r ∩ insert y (S.erase x)).card - (C r) ^ (E r ∩ S).card) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ r ∈ I, ∑ x ∈ S, ∑ y ∈ T,
            w r * ((C r) ^ (E r ∩ insert y (S.erase x)).card - (C r) ^ (E r ∩ S).card) :=
            Finset.sum_comm
      _ = ∑ r ∈ I, w r *
            (∑ x ∈ S, ∑ y ∈ T,
              ((C r) ^ (E r ∩ insert y (S.erase x)).card - (C r) ^ (E r ∩ S).card)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [← Finset.mul_sum]
      _ = ∑ r ∈ I, w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [inner_swap_sum_eq_exchangeTerm hSCard hTCard hDisj (C r)]
  have hExchSumNonneg :
      0 ≤ ∑ r ∈ I, w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card :=
    hSwapEq ▸ hDeltaNonneg
  have hTermLe :
      ∑ r ∈ I, w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1) ≤
        -((1 : ℝ) / (q : ℝ)) *
          ∑ r ∈ I, w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hi : (E r ∩ S).card ≤ p :=
      (Finset.card_le_card Finset.inter_subset_right).trans hSCard.le
    have hj : (E r ∩ T).card ≤ q :=
      (Finset.card_le_card Finset.inter_subset_right).trans hTCard.le
    have hOne :=
      one_edge_potential_le_zero hq (hC r hr) (hM r hr) hi hj (hcond r hr)
    have hDivEq :
        -((1 : ℝ) / (q : ℝ)) * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card =
          -(exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card / (q : ℝ)) := by
      ring
    have hInner :
        (C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1 ≤
          -((1 : ℝ) / (q : ℝ)) * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card := by
      rw [hDivEq]
      linarith
    calc
      w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1)
          ≤ w r * (-((1 : ℝ) / (q : ℝ)) * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card) :=
            mul_le_mul_of_nonneg_left hInner (hw r hr)
      _ = -((1 : ℝ) / (q : ℝ)) * (w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card) := by
            ring
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hNegNonpos : -((1 : ℝ) / (q : ℝ)) ≤ 0 := by
    have hDivPos : 0 < (1 : ℝ) / (q : ℝ) := by positivity
    linarith
  have hRhsNonpos :
      -((1 : ℝ) / (q : ℝ)) *
          ∑ r ∈ I, w r * exchangeTerm p q (C r) (E r ∩ S).card (E r ∩ T).card ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hNegNonpos hExchSumNonneg
  exact hTermLe.trans hRhsNonpos

/-- Existence form of the simultaneous `p`-subset selection bound: whenever `p + q ≤ X.card`
and `0 < q`, there exists a `p`-subset `S ⊆ X` whose simultaneous weighted variation against every
`q`-subset `T ⊆ X \ S` is nonpositive. -/
theorem exists_min_simultaneous_potential_le_zero {V ι : Type*} [DecidableEq V] {p q : ℕ}
    (hq : 0 < q) {X : Finset V} (hAvail : p + q ≤ X.card) {I : Finset ι} {E : ι → Finset V}
    {w C M : ι → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r) (hC : ∀ r ∈ I, 0 < C r) (hM : ∀ r ∈ I, 0 < M r)
    (hcond : ∀ r ∈ I, (p : ℝ) * C r + (M r) ^ q ≤ (p : ℝ) + 1) :
    ∃ S ⊆ X, S.card = p ∧ ∀ T ⊆ X \ S, T.card = q →
      ∑ r ∈ I, w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1) ≤ 0 := by
  have hpLe : p ≤ X.card := by omega
  obtain ⟨A₀, hA₀Sub, hA₀Card⟩ := Finset.exists_subset_card_eq hpLe
  have hNonempty : (X.powersetCard p).Nonempty :=
    ⟨A₀, Finset.mem_powersetCard.mpr ⟨hA₀Sub, hA₀Card⟩⟩
  obtain ⟨S, hSMem, hSMin⟩ :=
    Finset.exists_min_image (X.powersetCard p) (fun A ↦ ∑ r ∈ I, w r * (C r) ^ (E r ∩ A).card)
      hNonempty
  rw [Finset.mem_powersetCard] at hSMem
  exact ⟨S, hSMem.1, hSMem.2,
    simultaneous_potential_le_zero hq hw hC hM hcond hSMem.1 hSMem.2 hSMin⟩

end SimultaneousSelection

/-! ### Multiplicative round potentials and complete-round / full-game induction -/

section PotentialInduction

variable {V : Type*} [DecidableEq V]

/-- Upper-tail multiplicative potential of an edge `e` at state `(B, U)`:
`exp (-t e * LPlus e) * (rPlus p q (t e)) ^ |(e \ (B ∪ U))| * exp (t e * D_e(B, U))`. -/
noncomputable def upperEdgePotential (p q : ℕ) (LPlus t : Finset V → ℝ)
    (B U e : Finset V) : ℝ :=
  Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ (e \ (B ∪ U)).card *
    Real.exp (t e * (edgeDiscrepancy p q B U e : ℝ))

/-- Definitional unfolding of `upperEdgePotential`. -/
lemma upperEdgePotential_def (p q : ℕ) (LPlus t : Finset V → ℝ) (B U e : Finset V) :
    upperEdgePotential p q LPlus t B U e =
      Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ (e \ (B ∪ U)).card *
        Real.exp (t e * (edgeDiscrepancy p q B U e : ℝ)) := by
  rfl

/-- Evaluative rewrite for `upperEdgePotential`. -/
@[simp, grind =]
theorem upperEdgePotential_apply (p q : ℕ) (LPlus t : Finset V → ℝ) (B U e : Finset V) :
    upperEdgePotential p q LPlus t B U e =
      Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ (e \ (B ∪ U)).card *
        Real.exp (t e * (edgeDiscrepancy p q B U e : ℝ)) := by
  rfl

/-- `upperEdgePotential` is strictly positive for all parameters and states. -/
theorem upperEdgePotential_pos (p q : ℕ) (LPlus t : Finset V → ℝ) (B U e : Finset V) :
    0 < upperEdgePotential p q LPlus t B U e := by
  rw [upperEdgePotential_def]
  exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos (rPlus_pos p q (t e)) _)) (Real.exp_pos _)

/-- `upperEdgePotential` is nonnegative for all parameters and states. -/
theorem upperEdgePotential_nonneg (p q : ℕ) (LPlus t : Finset V → ℝ) (B U e : Finset V) :
    0 ≤ upperEdgePotential p q LPlus t B U e :=
  (upperEdgePotential_pos p q LPlus t B U e).le

/-- Initial value of `upperEdgePotential` at `(∅, ∅)`. -/
theorem upperEdgePotential_empty_claims (p q : ℕ) (LPlus t : Finset V → ℝ) (e : Finset V) :
    upperEdgePotential p q LPlus t ∅ ∅ e =
      Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ e.card := by
  simp

/-- Lower-tail multiplicative potential of an edge `e` at state `(B, U)`:
`exp (-s e * LMinus e) * (rMinus p q (s e)) ^ |(e \ (B ∪ U))| * exp (-s e * D_e(B, U))`. -/
noncomputable def lowerEdgePotential (p q : ℕ) (LMinus s : Finset V → ℝ)
    (B U e : Finset V) : ℝ :=
  Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ (e \ (B ∪ U)).card *
    Real.exp (-(s e) * (edgeDiscrepancy p q B U e : ℝ))

/-- Definitional unfolding of `lowerEdgePotential`. -/
lemma lowerEdgePotential_def (p q : ℕ) (LMinus s : Finset V → ℝ) (B U e : Finset V) :
    lowerEdgePotential p q LMinus s B U e =
      Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ (e \ (B ∪ U)).card *
        Real.exp (-(s e) * (edgeDiscrepancy p q B U e : ℝ)) := by
  rfl

/-- Evaluative rewrite for `lowerEdgePotential`. -/
@[simp, grind =]
theorem lowerEdgePotential_apply (p q : ℕ) (LMinus s : Finset V → ℝ) (B U e : Finset V) :
    lowerEdgePotential p q LMinus s B U e =
      Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ (e \ (B ∪ U)).card *
        Real.exp (-(s e) * (edgeDiscrepancy p q B U e : ℝ)) := by
  rfl

/-- `lowerEdgePotential` is strictly positive for all parameters and states. -/
theorem lowerEdgePotential_pos (p q : ℕ) (LMinus s : Finset V → ℝ) (B U e : Finset V) :
    0 < lowerEdgePotential p q LMinus s B U e := by
  rw [lowerEdgePotential_def]
  exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos (rMinus_pos p q (s e)) _)) (Real.exp_pos _)

/-- `lowerEdgePotential` is nonnegative for all parameters and states. -/
theorem lowerEdgePotential_nonneg (p q : ℕ) (LMinus s : Finset V → ℝ) (B U e : Finset V) :
    0 ≤ lowerEdgePotential p q LMinus s B U e :=
  (lowerEdgePotential_pos p q LMinus s B U e).le

/-- Initial value of `lowerEdgePotential` at `(∅, ∅)`. -/
theorem lowerEdgePotential_empty_claims (p q : ℕ) (LMinus s : Finset V → ℝ) (e : Finset V) :
    lowerEdgePotential p q LMinus s ∅ ∅ e =
      Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ e.card := by
  simp

/-- Total round potential summed over a finite edge family `edges`. -/
noncomputable def totalPotential (p q : ℕ) (edges : Finset (Finset V))
    (LPlus LMinus t s : Finset V → ℝ) (B U : Finset V) : ℝ :=
  ∑ e ∈ edges,
    (upperEdgePotential p q LPlus t B U e + lowerEdgePotential p q LMinus s B U e)

/-- Definitional unfolding of `totalPotential`. -/
lemma totalPotential_def (p q : ℕ) (edges : Finset (Finset V))
    (LPlus LMinus t s : Finset V → ℝ) (B U : Finset V) :
    totalPotential p q edges LPlus LMinus t s B U =
      ∑ e ∈ edges,
        (upperEdgePotential p q LPlus t B U e + lowerEdgePotential p q LMinus s B U e) := by
  rfl

/-- Evaluative rewrite for `totalPotential`. -/
@[simp, grind =]
theorem totalPotential_apply (p q : ℕ) (edges : Finset (Finset V))
    (LPlus LMinus t s : Finset V → ℝ) (B U : Finset V) :
    totalPotential p q edges LPlus LMinus t s B U =
      ∑ e ∈ edges,
        (upperEdgePotential p q LPlus t B U e + lowerEdgePotential p q LMinus s B U e) := by
  rfl

/-- `totalPotential` is nonnegative for all parameters and states. -/
theorem totalPotential_nonneg (p q : ℕ) (edges : Finset (Finset V))
    (LPlus LMinus t s : Finset V → ℝ) (B U : Finset V) :
    0 ≤ totalPotential p q edges LPlus LMinus t s B U := by
  rw [totalPotential_def]
  exact Finset.sum_nonneg fun e _ ↦
    add_nonneg (upperEdgePotential_nonneg p q LPlus t B U e)
      (lowerEdgePotential_nonneg p q LMinus s B U e)

/-- Initial value of `totalPotential` at `(∅, ∅)`. -/
theorem totalPotential_empty_claims (p q : ℕ) (edges : Finset (Finset V))
    (LPlus LMinus t s : Finset V → ℝ) :
    totalPotential p q edges LPlus LMinus t s ∅ ∅ =
      (∑ e ∈ edges, Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ e.card) +
        (∑ e ∈ edges, Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ e.card) := by
  rw [totalPotential_def, Finset.sum_add_distrib]
  simp only [upperEdgePotential_empty_claims, lowerEdgePotential_empty_claims]

private lemma card_sdiff_step_eq {e B U S T : Finset V}
    (hBUS : Disjoint (B ∪ U) S) (hBUT : Disjoint (B ∪ U) T) (hST : Disjoint S T) :
    (e \ (B ∪ U)).card =
      (e \ ((B ∪ S) ∪ (U ∪ T))).card + (e ∩ S).card + (e ∩ T).card := by
  have hSdiff : e \ ((B ∪ S) ∪ (U ∪ T)) = (e \ (B ∪ U)) \ (S ∪ T) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; grind
  have hSub : e ∩ (S ∪ T) ⊆ e \ (B ∪ U) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    refine Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩
    rcases Finset.mem_union.mp hx.2 with hxS | hxT
    · exact Finset.disjoint_right.mp hBUS hxS
    · exact Finset.disjoint_right.mp hBUT hxT
  have hSdiff' : (e \ (B ∪ U)) \ (S ∪ T) = (e \ (B ∪ U)) \ (e ∩ (S ∪ T)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; grind
  have hDisjE : Disjoint (e ∩ S) (e ∩ T) :=
    hST.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [hSdiff, hSdiff', Finset.card_sdiff_of_subset hSub]
  have hInter : e ∩ (S ∪ T) = (e ∩ S) ∪ (e ∩ T) := Finset.inter_union_distrib_left e S T
  have hLe : (e ∩ (S ∪ T)).card ≤ (e \ (B ∪ U)).card := Finset.card_le_card hSub
  rw [hInter, Finset.card_union_of_disjoint hDisjE] at hLe ⊢
  omega

private lemma upperEdgePotential_step (p q : ℕ) (LPlus t : Finset V → ℝ)
    {B U S T : Finset V} (hBUS : Disjoint (B ∪ U) S) (hBUT : Disjoint (B ∪ U) T)
    (hST : Disjoint S T) (e : Finset V) :
    upperEdgePotential p q LPlus t (B ∪ S) (U ∪ T) e =
      upperEdgePotential p q LPlus t B U e *
        (Real.exp ((q : ℝ) * t e) / rPlus p q (t e)) ^ (e ∩ S).card *
        (Real.exp (-(p : ℝ) * t e) / rPlus p q (t e)) ^ (e ∩ T).card := by
  have hBS : Disjoint B S := hBUS.mono_left Finset.subset_union_left
  have hUT : Disjoint U T := hBUT.mono_left Finset.subset_union_right
  have hCard := card_sdiff_step_eq (e := e) hBUS hBUT hST
  have hDisc := edgeDiscrepancy_union p q hBS hUT e
  have hRPos : 0 < rPlus p q (t e) := rPlus_pos p q (t e)
  have hRNe : rPlus p q (t e) ≠ 0 := hRPos.ne'
  rw [upperEdgePotential_def, upperEdgePotential_def, hCard, hDisc,
    Finset.inter_comm S e, Finset.inter_comm T e]
  push_cast
  rw [pow_add, pow_add, div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  field_simp [hRNe]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma lowerEdgePotential_step (p q : ℕ) (LMinus s : Finset V → ℝ)
    {B U S T : Finset V} (hBUS : Disjoint (B ∪ U) S) (hBUT : Disjoint (B ∪ U) T)
    (hST : Disjoint S T) (e : Finset V) :
    lowerEdgePotential p q LMinus s (B ∪ S) (U ∪ T) e =
      lowerEdgePotential p q LMinus s B U e *
        (Real.exp (-(q : ℝ) * s e) / rMinus p q (s e)) ^ (e ∩ S).card *
        (Real.exp ((p : ℝ) * s e) / rMinus p q (s e)) ^ (e ∩ T).card := by
  have hBS : Disjoint B S := hBUS.mono_left Finset.subset_union_left
  have hUT : Disjoint U T := hBUT.mono_left Finset.subset_union_right
  have hCard := card_sdiff_step_eq (e := e) hBUS hBUT hST
  have hDisc := edgeDiscrepancy_union p q hBS hUT e
  have hRPos : 0 < rMinus p q (s e) := rMinus_pos p q (s e)
  have hRNe : rMinus p q (s e) ≠ 0 := hRPos.ne'
  rw [lowerEdgePotential_def, lowerEdgePotential_def, hCard, hDisc,
    Finset.inter_comm S e, Finset.inter_comm T e]
  push_cast
  rw [pow_add, pow_add, div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  field_simp [hRNe]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma exists_step_totalPotential_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} (edges : Finset (Finset V)) (LPlus LMinus t s : Finset V → ℝ)
    {B U : Finset V} (hAvail : p + q ≤ (board \ (B ∪ U)).card) :
    ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
      ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q →
        totalPotential p q edges LPlus LMinus t s (B ∪ S) (U ∪ T) ≤
          totalPotential p q edges LPlus LMinus t s B U := by
  let X : Finset V := board \ (B ∪ U)
  let I : Finset (Finset V × Bool) := edges ×ˢ (Finset.univ : Finset Bool)
  let E : Finset V × Bool → Finset V := Prod.fst
  let w : Finset V × Bool → ℝ := fun r ↦
    if r.2 then upperEdgePotential p q LPlus t B U r.1
    else lowerEdgePotential p q LMinus s B U r.1
  let C : Finset V × Bool → ℝ := fun r ↦
    if r.2 then Real.exp ((q : ℝ) * t r.1) / rPlus p q (t r.1)
    else Real.exp (-(q : ℝ) * s r.1) / rMinus p q (s r.1)
  let M : Finset V × Bool → ℝ := fun r ↦
    if r.2 then Real.exp (-(p : ℝ) * t r.1) / rPlus p q (t r.1)
    else Real.exp ((p : ℝ) * s r.1) / rMinus p q (s r.1)
  have hw : ∀ r ∈ I, 0 ≤ w r := by
    rintro ⟨e, b⟩ _; cases b
    · exact lowerEdgePotential_nonneg p q LMinus s B U e
    · exact upperEdgePotential_nonneg p q LPlus t B U e
  have hC : ∀ r ∈ I, 0 < C r := by
    rintro ⟨e, b⟩ _; cases b
    · exact div_pos (Real.exp_pos _) (rMinus_pos p q (s e))
    · exact div_pos (Real.exp_pos _) (rPlus_pos p q (t e))
  have hM : ∀ r ∈ I, 0 < M r := by
    rintro ⟨e, b⟩ _; cases b
    · exact div_pos (Real.exp_pos _) (rMinus_pos p q (s e))
    · exact div_pos (Real.exp_pos _) (rPlus_pos p q (t e))
  have hcond : ∀ r ∈ I, (p : ℝ) * C r + (M r) ^ q ≤ (p : ℝ) + 1 := by
    rintro ⟨e, b⟩ _; cases b
    · simp only [C, M, Bool.false_eq_true, ↓reduceIte]
      exact (rMinus_eq hp hq (s e)).le
    · simp only [C, M, ↓reduceIte]
      exact (rPlus_eq hp hq (t e)).le
  obtain ⟨S, hSSub, hSCard, hSel⟩ :=
    exists_min_simultaneous_potential_le_zero (X := X) (I := I) (E := E) hq hAvail hw hC hM hcond
  refine ⟨S, hSSub, hSCard, fun T hTSub hTCard ↦ ?_⟩
  have hSelT := hSel T hTSub hTCard
  have hBUS : Disjoint (B ∪ U) S := Finset.disjoint_right.mpr fun x hxS hxBU ↦
    (Finset.mem_sdiff.mp (hSSub hxS)).2 hxBU
  have hBUT : Disjoint (B ∪ U) T := Finset.disjoint_right.mpr fun x hxT hxBU ↦
    (Finset.mem_sdiff.mp (Finset.sdiff_subset (hTSub hxT))).2 hxBU
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_sdiff.mp (hTSub hxT)).2 hxS
  have hDiffEq :
      totalPotential p q edges LPlus LMinus t s (B ∪ S) (U ∪ T) -
          totalPotential p q edges LPlus LMinus t s B U =
        ∑ r ∈ I, w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1) := by
    have hProd :
        (∑ r ∈ I, w r * ((C r) ^ (E r ∩ S).card * (M r) ^ (E r ∩ T).card - 1)) =
          ∑ e ∈ edges,
            (upperEdgePotential p q LPlus t B U e *
                ((Real.exp ((q : ℝ) * t e) / rPlus p q (t e)) ^ (e ∩ S).card *
                  (Real.exp (-(p : ℝ) * t e) / rPlus p q (t e)) ^ (e ∩ T).card - 1) +
              lowerEdgePotential p q LMinus s B U e *
                ((Real.exp (-(q : ℝ) * s e) / rMinus p q (s e)) ^ (e ∩ S).card *
                  (Real.exp ((p : ℝ) * s e) / rMinus p q (s e)) ^ (e ∩ T).card - 1)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [w, C, M, E, add_comm]
    rw [hProd, totalPotential_def, totalPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [upperEdgePotential_step p q LPlus t hBUS hBUT hST e,
      lowerEdgePotential_step p q LMinus s hBUS hBUT hST e]
    ring
  linarith

/-- At any claimed state `(B, U)` with `totalPotential ≤ 1`, every edge `e ∈ edges` with positive
parameters `t e, s e > 0` already satisfies `-LMinus e ≤ D_e(B, U) ≤ LPlus e`, even before the
remaining vertices of `e` are claimed. -/
theorem discrepancy_bounds_of_totalPotential_le_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {edges : Finset (Finset V)} {LPlus LMinus t s : Finset V → ℝ}
    (hts : ∀ e ∈ edges, 0 < t e ∧ 0 < s e) {B U : Finset V}
    (hPot : totalPotential p q edges LPlus LMinus t s B U ≤ 1) :
    ∀ e ∈ edges,
      -LMinus e ≤ (edgeDiscrepancy p q B U e : ℝ) ∧
        (edgeDiscrepancy p q B U e : ℝ) ≤ LPlus e := by
  intro e he
  obtain ⟨ht, hs⟩ := hts e he
  have hEdgeLe :
      upperEdgePotential p q LPlus t B U e + lowerEdgePotential p q LMinus s B U e ≤
        totalPotential p q edges LPlus LMinus t s B U := by
    rw [totalPotential_def]
    exact Finset.single_le_sum
      (f := fun f ↦ upperEdgePotential p q LPlus t B U f + lowerEdgePotential p q LMinus s B U f)
      (fun f _ ↦ add_nonneg (upperEdgePotential_nonneg p q LPlus t B U f)
        (lowerEdgePotential_nonneg p q LMinus s B U f)) he
  have hUpperLe : upperEdgePotential p q LPlus t B U e ≤ 1 := by
    have hLowNonneg := lowerEdgePotential_nonneg p q LMinus s B U e
    linarith
  have hLowerLe : lowerEdgePotential p q LMinus s B U e ≤ 1 := by
    have hUpNonneg := upperEdgePotential_nonneg p q LPlus t B U e
    linarith
  have hRPlusGe : 1 ≤ (rPlus p q (t e)) ^ (e \ (B ∪ U)).card :=
    one_le_pow₀ (one_lt_rPlus hp hq ht).le
  have hRMinusGe : 1 ≤ (rMinus p q (s e)) ^ (e \ (B ∪ U)).card :=
    one_le_pow₀ (one_lt_rMinus hp hq hs).le
  have hExpUpper :
      Real.exp (t e * ((edgeDiscrepancy p q B U e : ℝ) - LPlus e)) ≤ 1 := by
    calc
      Real.exp (t e * ((edgeDiscrepancy p q B U e : ℝ) - LPlus e))
          = Real.exp (-(t e) * LPlus e) * 1 * Real.exp (t e * (edgeDiscrepancy p q B U e : ℝ)) := by
            rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ upperEdgePotential p q LPlus t B U e := by
            rw [upperEdgePotential_def]
            gcongr
      _ ≤ 1 := hUpperLe
  have hExpLower :
      Real.exp (-(s e) * ((edgeDiscrepancy p q B U e : ℝ) + LMinus e)) ≤ 1 := by
    calc
      Real.exp (-(s e) * ((edgeDiscrepancy p q B U e : ℝ) + LMinus e))
          = Real.exp (-(s e) * LMinus e) * 1 *
              Real.exp (-(s e) * (edgeDiscrepancy p q B U e : ℝ)) := by
            rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ lowerEdgePotential p q LMinus s B U e := by
            rw [lowerEdgePotential_def]
            gcongr
      _ ≤ 1 := hLowerLe
  rw [Real.exp_le_one_iff] at hExpUpper hExpLower
  have hDiffUpper : (edgeDiscrepancy p q B U e : ℝ) - LPlus e ≤ 0 :=
    nonpos_of_mul_nonpos_right hExpUpper ht
  have hDiffLower : 0 ≤ (edgeDiscrepancy p q B U e : ℝ) + LMinus e := by
    have hsNeg : -(s e) < 0 := neg_lt_zero.mpr hs
    exact nonneg_of_mul_nonpos_right hExpLower hsNeg
  exact ⟨by linarith, by linarith⟩

/-- General complete-round potential theorem on an arbitrary finite vertex board `board`: whenever
`0 < p`, `0 < q`, `t e, s e > 0` for all `e ∈ edges`, and `totalPotential ... ∅ ∅ ≤ 1`,
Balancer has a complete-round winning strategy keeping `totalPotential ≤ 1` and forcing
`-LMinus e ≤ D_e(B, U) ≤ LPlus e` for every `e ∈ edges` at the terminal complete-round state. -/
theorem balancerComplete_potential_le_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} {edges : Finset (Finset V)} {LPlus LMinus t s : Finset V → ℝ}
    (hts : ∀ e ∈ edges, 0 < t e ∧ 0 < s e)
    (hInit : totalPotential p q edges LPlus LMinus t s ∅ ∅ ≤ 1) :
    BalancerComplete p q board
      (fun B U ↦ B ⊆ board ∧ U ⊆ board ∧ Disjoint B U ∧
        totalPotential p q edges LPlus LMinus t s B U ≤ 1 ∧
        ∀ e ∈ edges,
          -LMinus e ≤ (edgeDiscrepancy p q B U e : ℝ) ∧
            (edgeDiscrepancy p q B U e : ℝ) ≤ LPlus e) := by
  refine BalancerComplete.of_invariant hp hq
    (Inv := fun B U ↦ totalPotential p q edges LPlus LMinus t s B U ≤ 1) hInit ?_ ?_
  · intro B U _ _ _ hAvail hPot
    obtain ⟨S, hSSub, hSCard, hNext⟩ :=
      exists_step_totalPotential_le hp hq edges LPlus LMinus t s hAvail
    exact ⟨S, hSSub, hSCard, fun T hTSub hTCard ↦ (hNext T hTSub hTCard).trans hPot⟩
  · intro B U hB hU hDisj _ _ hPot
    exact ⟨hB, hU, hDisj, hPot, discrepancy_bounds_of_totalPotential_le_one hp hq hts hPot⟩

/-- Perturbation bounds on claimed-vertex counts across a single final incomplete round. -/
theorem incomplete_round_card_diff_le {p q : ℕ} (hq : 0 < q)
    {B₀ B₁ U₀ U₁ : Finset V} (hB : B₀ ⊆ B₁) (hBCard : (B₁ \ B₀).card ≤ p)
    (hUCard : (U₁ \ U₀).card < q) (e : Finset V) :
    ((B₁ ∩ e).card : ℤ) - ((B₀ ∩ e).card : ℤ) ≤ p ∧
      (B₁ ∩ e).card - (B₀ ∩ e).card ≤ p + q - 1 ∧
      (B₁ \ B₀).card + (U₁ \ U₀).card ≤ p + q - 1 := by
  have hDiffEq : B₁ ∩ e = (B₀ ∩ e) ∪ ((B₁ \ B₀) ∩ e) := by
    rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hB]
  have hDisj : Disjoint (B₀ ∩ e) ((B₁ \ B₀) ∩ e) :=
    Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
  have hCardEq : (B₁ ∩ e).card = (B₀ ∩ e).card + ((B₁ \ B₀) ∩ e).card := by
    rw [hDiffEq, Finset.card_union_of_disjoint hDisj]
  have hInc : ((B₁ \ B₀) ∩ e).card ≤ p :=
    (Finset.card_le_card Finset.inter_subset_left).trans hBCard
  refine ⟨?_, by omega, by omega⟩
  rw [hCardEq]
  push_cast
  have hIncZ : (((B₁ \ B₀) ∩ e).card : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hInc
  omega

/-- General full-game density-deviation bound (with tight incomplete-round error) on an arbitrary
finite board `board`, requiring neither divisibility `(p + q) ∣ board.card` nor nonempty
edges. -/
theorem balancerGameWins_potential_le_one_tight {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} {edges : Finset (Finset V)} (he : ∀ e ∈ edges, e ⊆ board)
    {LPlus LMinus t s : Finset V → ℝ} (hts : ∀ e ∈ edges, 0 < t e ∧ 0 < s e)
    (hInit : totalPotential p q edges LPlus LMinus t s ∅ ∅ ≤ 1) :
    BalancerGameWins p q board
      (fun B U ↦ B ∪ U = board ∧ Disjoint B U ∧
        ∀ e ∈ edges,
          -(LMinus e / ((p : ℝ) + (q : ℝ))) -
              ((p : ℝ) * ((q - 1 : ℕ) : ℝ)) / ((p : ℝ) + (q : ℝ)) ≤
            ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.card : ℝ) ∧
          ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.card : ℝ) ≤
            LPlus e / ((p : ℝ) + (q : ℝ)) + ((p : ℝ) * (q : ℝ)) / ((p : ℝ) + (q : ℝ))) := by
  have hComp := balancerComplete_potential_le_one hp hq (board := board) hts hInit
  refine balancerGameWins_of_balancerComplete hp hq hComp ?_
  intro B₀ U₀ B₁ U₁ hTerm hB₀₁ hU₀₁ hPart hDisj hBCard hUCard
  refine ⟨hPart, hDisj, fun e heMem ↦ ?_⟩
  have hDisc := hTerm.2.2.2.2 e heMem
  have hPert := edgeDiscrepancy_perturbation_bounds hq hB₀₁ hU₀₁ hBCard hUCard e
  have hLow : -(LMinus e + (p : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤ (edgeDiscrepancy p q B₁ U₁ e : ℝ) := by
    have hPert0 : (edgeDiscrepancy p q B₀ U₀ e : ℝ) - (p : ℝ) * ((q - 1 : ℕ) : ℝ) ≤
        (edgeDiscrepancy p q B₁ U₁ e : ℝ) := by exact_mod_cast hPert.1
    linarith [hDisc.1]
  have hHigh : (edgeDiscrepancy p q B₁ U₁ e : ℝ) ≤ LPlus e + (p : ℝ) * (q : ℝ) := by
    have hPert1 : (edgeDiscrepancy p q B₁ U₁ e : ℝ) ≤
        (edgeDiscrepancy p q B₀ U₀ e : ℝ) + (p : ℝ) * (q : ℝ) := by exact_mod_cast hPert.2
    linarith [hDisc.2]
  have hpqPos : 0 < p + q := Nat.add_pos_left hp q
  have hEquiv :=
    (edgeDiscrepancy_bounds_iff_density_bounds hpqPos hPart hDisj (he e heMem)
      (LMinus e + (p : ℝ) * ((q - 1 : ℕ) : ℝ)) (LPlus e + (p : ℝ) * (q : ℝ))).mp
      ⟨hLow, hHigh⟩
  have hpqNe : ((p : ℝ) + (q : ℝ)) ≠ 0 := by positivity
  have hL :
      -((LMinus e + (p : ℝ) * ((q - 1 : ℕ) : ℝ)) / ((p : ℝ) + (q : ℝ))) =
        -(LMinus e / ((p : ℝ) + (q : ℝ))) -
          ((p : ℝ) * ((q - 1 : ℕ) : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
    field_simp [hpqNe]
    ring
  have hR :
      (LPlus e + (p : ℝ) * (q : ℝ)) / ((p : ℝ) + (q : ℝ)) =
        LPlus e / ((p : ℝ) + (q : ℝ)) + ((p : ℝ) * (q : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
    field_simp [hpqNe]
  rw [← hL, ← hR]
  exact hEquiv

/-- General full-game density-deviation bound on an arbitrary finite board `board` with explicit
`p + q - 1` incomplete-round slack, requiring neither divisibility `(p + q) ∣ board.card` nor
nonempty edges. -/
theorem balancerGameWins_potential_le_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} {edges : Finset (Finset V)} (he : ∀ e ∈ edges, e ⊆ board)
    {LPlus LMinus t s : Finset V → ℝ} (hts : ∀ e ∈ edges, 0 < t e ∧ 0 < s e)
    (hInit : totalPotential p q edges LPlus LMinus t s ∅ ∅ ≤ 1) :
    BalancerGameWins p q board
      (fun B U ↦ B ∪ U = board ∧ Disjoint B U ∧
        ∀ e ∈ edges,
          -(LMinus e / ((p : ℝ) + q)) - ((p : ℝ) + q - 1) ≤
            ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (e.card : ℝ) ∧
          ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (e.card : ℝ) ≤
            LPlus e / ((p : ℝ) + q) + ((p : ℝ) + q - 1)) := by
  refine BalancerGameWins.mono (fun B U h ↦ ?_)
    (balancerGameWins_potential_le_one_tight hp hq he hts hInit)
  refine ⟨h.1, h.2.1, fun e heMem ↦ ?_⟩
  obtain ⟨hLow, hHigh⟩ := h.2.2 e heMem
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hDivQ : ((p : ℝ) * (q : ℝ)) / ((p : ℝ) + q) ≤ (p : ℝ) + q - 1 := by
    rw [div_le_iff₀ hpqPos]
    nlinarith
  have hDivQm1 : ((p : ℝ) * ((q - 1 : ℕ) : ℝ)) / ((p : ℝ) + q) ≤ (p : ℝ) + q - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
    have hSub : (p : ℝ) * ((q : ℝ) - 1) ≤ (p : ℝ) * (q : ℝ) := by nlinarith
    exact (div_le_div_of_nonneg_right hSub hpqPos.le).trans hDivQ
  exact ⟨by linarith, by linarith⟩

end PotentialInduction

/-! ### Main biased discrepancy criterion on `Hypergraph V` -/

section MainTheoremHypergraph

/-- Any edge targets `LPlus`, `LMinus` and positive parameters `t`, `s` satisfying the exponential
sum criterion automatically satisfy `0 ≤ LPlus e ∧ 0 ≤ LMinus e` on every hyperedge `e ∈ E(H)`. -/
theorem nonneg_targets_of_potential_le_one {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (LPlus LMinus t s : Set V → ℝ)
    (hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < s e)
    (hSum :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (e : Set V)) * LPlus (e : Set V)) *
            (rPlus p q (t (e : Set V))) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (e : Set V)) * LMinus (e : Set V)) *
            (rMinus p q (s (e : Set V))) ^ e.card) ≤ 1) :
    ∀ e ∈ E(H), 0 ≤ LPlus e ∧ 0 ≤ LMinus e := by
  intro e he
  have heFin : (H.finite_of_mem_edgeSet hV he).toFinset ∈ hyperedgeFinsets H hV := by
    rw [mem_hyperedgeFinsets_iff, Set.Finite.coe_toFinset]
    exact he
  set eFin := (H.finite_of_mem_edgeSet hV he).toFinset
  have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
  obtain ⟨ht, hs⟩ := hts e he
  have hTermUp :
      Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ eFin.card ≤
        ∑ f ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (f : Set V)) * LPlus (f : Set V)) *
            (rPlus p q (t (f : Set V))) ^ f.card := by
    rw [← heCoe]
    exact Finset.single_le_sum
      (f := fun f : Finset V ↦
        Real.exp (-(t (f : Set V)) * LPlus (f : Set V)) *
          (rPlus p q (t (f : Set V))) ^ f.card)
      (fun f _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (rPlus_pos p q _).le _)) heFin
  have hTermDown :
      Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ eFin.card ≤
        ∑ f ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (f : Set V)) * LMinus (f : Set V)) *
            (rMinus p q (s (f : Set V))) ^ f.card := by
    rw [← heCoe]
    exact Finset.single_le_sum
      (f := fun f : Finset V ↦
        Real.exp (-(s (f : Set V)) * LMinus (f : Set V)) *
          (rMinus p q (s (f : Set V))) ^ f.card)
      (fun f _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (rMinus_pos p q _).le _)) heFin
  have hSumUpNonneg :
      0 ≤ ∑ f ∈ hyperedgeFinsets H hV,
        Real.exp (-(t (f : Set V)) * LPlus (f : Set V)) *
          (rPlus p q (t (f : Set V))) ^ f.card :=
    Finset.sum_nonneg fun f _ ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (rPlus_pos p q _).le _)
  have hSumDownNonneg :
      0 ≤ ∑ f ∈ hyperedgeFinsets H hV,
        Real.exp (-(s (f : Set V)) * LMinus (f : Set V)) *
          (rMinus p q (s (f : Set V))) ^ f.card :=
    Finset.sum_nonneg fun f _ ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (rMinus_pos p q _).le _)
  have hRPlusGe : 1 ≤ (rPlus p q (t e)) ^ eFin.card :=
    one_le_pow₀ (one_lt_rPlus hp hq ht).le
  have hRMinusGe : 1 ≤ (rMinus p q (s e)) ^ eFin.card :=
    one_le_pow₀ (one_lt_rMinus hp hq hs).le
  have hExpUp : Real.exp (-(t e) * LPlus e) ≤ 1 := by
    calc
      Real.exp (-(t e) * LPlus e)
          ≤ Real.exp (-(t e) * LPlus e) * (rPlus p q (t e)) ^ eFin.card :=
            le_mul_of_one_le_right (Real.exp_pos _).le hRPlusGe
      _ ≤ 1 := by linarith
  have hExpDown : Real.exp (-(s e) * LMinus e) ≤ 1 := by
    calc
      Real.exp (-(s e) * LMinus e)
          ≤ Real.exp (-(s e) * LMinus e) * (rMinus p q (s e)) ^ eFin.card :=
            le_mul_of_one_le_right (Real.exp_pos _).le hRMinusGe
      _ ≤ 1 := by linarith
  rw [Real.exp_le_one_iff] at hExpUp hExpDown
  exact ⟨nonneg_of_mul_nonpos_right hExpUp (neg_lt_zero.mpr ht),
    nonneg_of_mul_nonpos_right hExpDown (neg_lt_zero.mpr hs)⟩

/-- **Biased discrepancy criterion** (complete-round `HypergraphBalancerComplete` formulation):
on any finite hypergraph `H` (`hV : V(H).Finite`) whose order is divisible by `p + q` (`0 < p`,
`0 < q`), if edge-dependent parameters `t e, s e > 0` satisfy
`∑ e, exp (-t e * LPlus e) * (rPlus p q (t e)) ^ |e| +`
`∑ e, exp (-s e * LMinus e) * (rMinus p q (s e)) ^ |e| ≤ 1`,
then Balancer has a complete-round strategy guaranteeing a partition `B ∪ U = V(H)` satisfying
`-LMinus e ≤ q |B ∩ e| - p |U ∩ e| ≤ LPlus e` for every `e ∈ E(H)`.
This strictly generalizes the finite-hypergraph criterion by omitting the edge-nonemptiness and
explicit target-nonnegativity hypotheses (the latter being forced by the sum condition via
`nonneg_targets_of_potential_le_one`). -/
theorem biased_discrepancy_criterion {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : (p + q) ∣ H.order)
    (LPlus LMinus t s : Set V → ℝ) (hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < s e)
    (hSum :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (e : Set V)) * LPlus (e : Set V)) *
            (rPlus p q (t (e : Set V))) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (e : Set V)) * LMinus (e : Set V)) *
            (rMinus p q (s (e : Set V))) ^ e.card) ≤ 1) :
    HypergraphBalancerComplete p q H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          -LMinus e ≤
              (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
                (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) ∧
            (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
                (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) ≤
              LPlus e) := by
  let edges := hyperedgeFinsets H hV
  let LP : Finset V → ℝ := fun e ↦ LPlus (e : Set V)
  let LM : Finset V → ℝ := fun e ↦ LMinus (e : Set V)
  let tF : Finset V → ℝ := fun e ↦ t (e : Set V)
  let sF : Finset V → ℝ := fun e ↦ s (e : Set V)
  have htsF : ∀ e ∈ edges, 0 < tF e ∧ 0 < sF e := fun e he ↦
    hts (e : Set V) (mem_hyperedgeFinsets_iff.mp he)
  have hInit : totalPotential p q edges LP LM tF sF ∅ ∅ ≤ 1 := by
    rw [totalPotential_empty_claims]
    exact hSum
  have hComp := balancerComplete_potential_le_one hp hq (board := hV.toFinset) htsF hInit
  have hdvdBoard : (p + q) ∣ hV.toFinset.card := by simpa using hdvd
  rw [hypergraphBalancerComplete_iff]
  refine BalancerComplete.mono_partition hdvdBoard (fun B U hPart hDisj hWin ↦ ?_) hComp
  refine ⟨hPart, hDisj, fun e he ↦ ?_⟩
  let eFin := (H.finite_of_mem_edgeSet hV he).toFinset
  have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
  have heMem : eFin ∈ edges := by
    rw [mem_hyperedgeFinsets_iff, heCoe]
    exact he
  have hDisc := hWin.2.2.2.2 eFin heMem
  have hBCard : ((B : Set V) ∩ e).ncard = (B ∩ eFin).card := by
    rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
  have hUCard : ((U : Set V) ∩ e).ncard = (U ∩ eFin).card := by
    rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
  have hCast :
      (edgeDiscrepancy p q B U eFin : ℝ) =
        (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
          (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) := by
    rw [edgeDiscrepancy_def, hBCard, hUCard]
    push_cast
    ring
  rw [← hCast]
  simpa [LP, LM, heCoe] using hDisc

/-- Full-game `HypergraphBalancerWins` form of `biased_discrepancy_criterion` when
`(p + q) ∣ H.order`. -/
theorem biased_discrepancy_criterion_wins {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : (p + q) ∣ H.order)
    (LPlus LMinus t s : Set V → ℝ) (hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < s e)
    (hSum :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (e : Set V)) * LPlus (e : Set V)) *
            (rPlus p q (t (e : Set V))) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (e : Set V)) * LMinus (e : Set V)) *
            (rMinus p q (s (e : Set V))) ^ e.card) ≤ 1) :
    HypergraphBalancerWins p q H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          -LMinus e ≤
              (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
                (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) ∧
            (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
                (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) ≤
              LPlus e) := by
  exact (hypergraphBalancerComplete_iff_wins_of_dvd hp hq H hV hdvd _).mp
    (biased_discrepancy_criterion hV hp hq hdvd LPlus LMinus t s hts hSum)

/-- **Biased discrepancy criterion** (normalized density-deviation formulation in
`HypergraphBalancerComplete`): under the hypotheses of `biased_discrepancy_criterion`, Balancer
guarantees a partition `B ∪ U = V(H)` satisfying
`-LMinus e / (p + q) ≤ |(B : Set V) ∩ e| - (p / (p + q)) * |e| ≤ LPlus e / (p + q)` for every
`e ∈ E(H)`. -/
theorem biased_discrepancy_criterion_share {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : (p + q) ∣ H.order)
    (LPlus LMinus t s : Set V → ℝ) (hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < s e)
    (hSum :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (e : Set V)) * LPlus (e : Set V)) *
            (rPlus p q (t (e : Set V))) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (e : Set V)) * LMinus (e : Set V)) *
            (rMinus p q (s (e : Set V))) ^ e.card) ≤ 1) :
    HypergraphBalancerComplete p q H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          -(LMinus e / ((p : ℝ) + (q : ℝ))) ≤
              (((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.ncard : ℝ) ∧
            (((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.ncard : ℝ) ≤
              LPlus e / ((p : ℝ) + (q : ℝ))) := by
  have hMain := biased_discrepancy_criterion hV hp hq hdvd LPlus LMinus t s hts hSum
  rw [hypergraphBalancerComplete_iff] at hMain ⊢
  refine BalancerComplete.mono (fun B U ⟨hPart, hDisj, hBounds⟩ ↦ ⟨hPart, hDisj, fun e he ↦ ?_⟩)
    hMain
  let eFin := (H.finite_of_mem_edgeSet hV he).toFinset
  have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
  have heMem : eFin ∈ hyperedgeFinsets H hV := by
    rw [mem_hyperedgeFinsets_iff, heCoe]
    exact he
  have heSub : eFin ⊆ hV.toFinset := subset_toFinset_of_mem_hyperedgeFinsets heMem
  have hBCard : ((B : Set V) ∩ e).ncard = (B ∩ eFin).card := by
    rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
  have hUCard : ((U : Set V) ∩ e).ncard = (U ∩ eFin).card := by
    rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
  have hECard : e.ncard = eFin.card := by
    rw [← heCoe, Set.ncard_coe_finset]
  have hCast :
      (edgeDiscrepancy p q B U eFin : ℝ) =
        (q : ℝ) * (((B : Set V) ∩ e).ncard : ℝ) -
          (p : ℝ) * (((U : Set V) ∩ e).ncard : ℝ) := by
    rw [edgeDiscrepancy_def, hBCard, hUCard]
    push_cast
    ring
  have hDiscBounds :
      -LMinus e ≤ (edgeDiscrepancy p q B U eFin : ℝ) ∧
        (edgeDiscrepancy p q B U eFin : ℝ) ≤ LPlus e := by
    rw [hCast]
    exact hBounds e he
  have hpqPos : 0 < p + q := Nat.add_pos_left hp q
  have hEquiv :=
    (edgeDiscrepancy_bounds_iff_density_bounds hpqPos hPart hDisj heSub (LMinus e) (LPlus e)).mp
      hDiscBounds
  simpa [hBCard, hECard] using hEquiv

/-- Full-game `HypergraphBalancerWins` form of `biased_discrepancy_criterion_share` when
`(p + q) ∣ H.order`. -/
theorem biased_discrepancy_criterion_share_wins {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : (p + q) ∣ H.order)
    (LPlus LMinus t s : Set V → ℝ) (hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < s e)
    (hSum :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(t (e : Set V)) * LPlus (e : Set V)) *
            (rPlus p q (t (e : Set V))) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(s (e : Set V)) * LMinus (e : Set V)) *
            (rMinus p q (s (e : Set V))) ^ e.card) ≤ 1) :
    HypergraphBalancerWins p q H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          -(LMinus e / ((p : ℝ) + (q : ℝ))) ≤
              (((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.ncard : ℝ) ∧
            (((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.ncard : ℝ) ≤
              LPlus e / ((p : ℝ) + (q : ℝ))) := by
  exact (hypergraphBalancerComplete_iff_wins_of_dvd hp hq H hV hdvd _).mp
    (biased_discrepancy_criterion_share hV hp hq hdvd LPlus LMinus t s hts hSum)

end MainTheoremHypergraph

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Unbiased `(1 : 1)` non-vacuity witness on `Fin 4`: on the `4`-uniform single-edge hypergraph
`H` on `Fin 4`, taking `LPlus = LMinus = 3` and `t = s = 1` satisfies the exponential sum
criterion `2 * exp (-3) * (cosh 1) ^ 4 ≤ 1` and yields nontrivial discrepancy bounds
`-3 ≤ |B ∩ e| - |U ∩ e| ≤ 3` via `biased_discrepancy_criterion` and
`biased_discrepancy_criterion_share`. -/
theorem exists_hypergraph_fin_four_criterion_witness :
    ∃ (H : Hypergraph (Fin 4)) (hV : V(H).Finite),
      H.HasNonemptyEdges ∧ H.IsUniform 4 ∧ (1 + 1) ∣ H.order ∧
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rPlus 1 1 1) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rMinus 1 1 1) ^ e.card) ≤ 1 ∧
      HypergraphBalancerComplete 1 1 H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            -(3 : ℝ) ≤
                (1 : ℝ) * (((B : Set (Fin 4)) ∩ e).ncard : ℝ) -
                  (1 : ℝ) * (((U : Set (Fin 4)) ∩ e).ncard : ℝ) ∧
              (1 : ℝ) * (((B : Set (Fin 4)) ∩ e).ncard : ℝ) -
                  (1 : ℝ) * (((U : Set (Fin 4)) ∩ e).ncard : ℝ) ≤
                (3 : ℝ)) ∧
      HypergraphBalancerComplete 1 1 H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            -((3 : ℝ) / ((1 : ℝ) + (1 : ℝ))) ≤
                (((B : Set (Fin 4)) ∩ e).ncard : ℝ) -
                  (1 : ℝ) / ((1 : ℝ) + (1 : ℝ)) * (e.ncard : ℝ) ∧
              (((B : Set (Fin 4)) ∩ e).ncard : ℝ) -
                  (1 : ℝ) / ((1 : ℝ) + (1 : ℝ)) * (e.ncard : ℝ) ≤
                (3 : ℝ) / ((1 : ℝ) + (1 : ℝ))) := by
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let hV : V(H).Finite := Set.finite_univ
  have hOrder : H.order = 4 := by simp [H, Hypergraph.order_def]
  have hEdges : hyperedgeFinsets H hV = {Finset.univ} := by
    ext e
    rw [mem_hyperedgeFinsets_iff]
    simp only [H, Set.mem_singleton_iff, Finset.mem_singleton]
    constructor
    · intro he
      ext x
      have hx : x ∈ (e : Set (Fin 4)) := he.symm ▸ Set.mem_univ x
      simpa using hx
    · rintro rfl
      simp
  have hExpGt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hExpLt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hExpNeg1 : Real.exp (-1) < (10 / 27 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    have h1 : (1 : ℝ) / Real.exp 1 < 1 / (2.7 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) hExpGt
    linarith
  have hCoshLt : Real.cosh 1 < (8 / 5 : ℝ) := by
    rw [Real.cosh_eq]
    linarith
  have hCoshPos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hCoshPow : Real.cosh 1 ^ 4 < (8 / 5 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hCoshLt hCoshPos.le (by decide)
  have hExpNeg3 : Real.exp (-3) < (10 / 27 : ℝ) ^ 3 := by
    have hEq : Real.exp (-3) = Real.exp (-1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_lt_pow_left₀ hExpNeg1 (Real.exp_pos _).le (by decide)
  have hSumLe :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rPlus 1 1 1) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rMinus 1 1 1) ^ e.card) ≤ 1 := by
    rw [hEdges, Finset.sum_singleton, Finset.sum_singleton, Finset.card_fin,
      rPlus_one_one, rMinus_one_one]
    have hProd :
        Real.exp (-(1 : ℝ) * (3 : ℝ)) * Real.cosh 1 ^ 4 ≤
          (10 / 27 : ℝ) ^ 3 * (8 / 5 : ℝ) ^ 4 := by
      have hNeg3Eq : Real.exp (-(1 : ℝ) * (3 : ℝ)) = Real.exp (-3) := by ring_nf
      rw [hNeg3Eq]
      exact (mul_lt_mul'' hExpNeg3 hCoshPow (Real.exp_pos _).le (pow_nonneg hCoshPos.le 4)).le
    have hNegEq : Real.exp ((-1 : ℝ) * 3) = Real.exp (-(1 : ℝ) * (3 : ℝ)) := by ring_nf
    calc
      Real.exp ((-1 : ℝ) * 3) * Real.cosh 1 ^ 4 + Real.exp ((-1 : ℝ) * 3) * Real.cosh 1 ^ 4
          = Real.exp (-(1 : ℝ) * (3 : ℝ)) * Real.cosh 1 ^ 4 +
              Real.exp (-(1 : ℝ) * (3 : ℝ)) * Real.cosh 1 ^ 4 := by rw [hNegEq]
      _ ≤ (10 / 27 : ℝ) ^ 3 * (8 / 5 : ℝ) ^ 4 + (10 / 27 : ℝ) ^ 3 * (8 / 5 : ℝ) ^ 4 :=
            add_le_add hProd hProd
      _ ≤ 1 := by norm_num
  have hMain :=
    biased_discrepancy_criterion hV zero_lt_one zero_lt_one ⟨2, hOrder⟩
      (fun _ ↦ 3) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩) hSumLe
  have hShare :=
    biased_discrepancy_criterion_share hV zero_lt_one zero_lt_one ⟨2, hOrder⟩
      (fun _ ↦ 3) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩) hSumLe
  simp only [Nat.cast_one] at hMain hShare
  refine ⟨H, hV, ?_, ?_, ⟨2, hOrder⟩, hSumLe, ?_, ?_⟩
  · rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    intro hMem
    have hEq : (∅ : Set (Fin 4)) = Set.univ := by simpa [H] using hMem
    exact Set.notMem_empty (0 : Fin 4) (hEq ▸ Set.mem_univ 0)
  · rintro e rfl
    exact ⟨Set.finite_univ, by simp⟩
  · exact hMain
  · exact hShare

/-- Biased `(2 : 1)` non-vacuity witness on `Fin 3`: on the `3`-uniform single-edge hypergraph `H`
on `Fin 3`, taking `LPlus = 3`, `LMinus = 4`, and `t = s = 1` satisfies the exponential sum
criterion and yields nontrivial biased discrepancy bounds `-4 ≤ |B ∩ e| - 2 |U ∩ e| ≤ 3` via
`biased_discrepancy_criterion`. -/
theorem exists_hypergraph_fin_three_biased_criterion_witness :
    ∃ (H : Hypergraph (Fin 3)) (hV : V(H).Finite),
      H.HasNonemptyEdges ∧ H.IsUniform 3 ∧ (2 + 1) ∣ H.order ∧
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rPlus 2 1 1) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (4 : ℝ)) * (rMinus 2 1 1) ^ e.card) ≤ 1 ∧
      HypergraphBalancerComplete 2 1 H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            -(4 : ℝ) ≤
                (1 : ℝ) * (((B : Set (Fin 3)) ∩ e).ncard : ℝ) -
                  (2 : ℝ) * (((U : Set (Fin 3)) ∩ e).ncard : ℝ) ∧
              (1 : ℝ) * (((B : Set (Fin 3)) ∩ e).ncard : ℝ) -
                  (2 : ℝ) * (((U : Set (Fin 3)) ∩ e).ncard : ℝ) ≤
                (3 : ℝ)) := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let hV : V(H).Finite := Set.finite_univ
  have hOrder : H.order = 3 := by simp [H, Hypergraph.order_def]
  have hEdges : hyperedgeFinsets H hV = {Finset.univ} := by
    ext e
    rw [mem_hyperedgeFinsets_iff]
    simp only [H, Set.mem_singleton_iff, Finset.mem_singleton]
    constructor
    · intro he
      ext x
      have hx : x ∈ (e : Set (Fin 3)) := he.symm ▸ Set.mem_univ x
      simpa using hx
    · rintro rfl
      simp
  have hExpGt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hExpLt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hExpNeg1 : Real.exp (-1) < (10 / 27 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    have h1 : (1 : ℝ) / Real.exp 1 < 1 / (2.7 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) hExpGt
    linarith
  have hExpNeg2 : Real.exp (-2) < (10 / 27 : ℝ) ^ 2 := by
    have hEq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_lt_pow_left₀ hExpNeg1 (Real.exp_pos _).le (by decide)
  have hExp2 : Real.exp 2 < (2.72 : ℝ) ^ 2 := by
    have hEq : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_lt_pow_left₀ hExpLt (Real.exp_pos _).le (by decide)
  have hRPlusLe : rPlus 2 1 1 ≤ 2 := by
    rw [rPlus_le_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) zero_lt_two]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, pow_one]
    linarith
  have hRMinusLe : rMinus 2 1 1 ≤ 3 := by
    rw [rMinus_le_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by positivity)]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, pow_one]
    linarith
  have hExpNeg3 : Real.exp (-3) < (10 / 27 : ℝ) ^ 3 := by
    have hEq : Real.exp (-3) = Real.exp (-1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_lt_pow_left₀ hExpNeg1 (Real.exp_pos _).le (by decide)
  have hExpNeg4 : Real.exp (-4) < (10 / 27 : ℝ) ^ 4 := by
    have hEq : Real.exp (-4) = Real.exp (-1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hEq]
    exact pow_lt_pow_left₀ hExpNeg1 (Real.exp_pos _).le (by decide)
  have hSumLe :
      (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (3 : ℝ)) * (rPlus 2 1 1) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV,
          Real.exp (-(1 : ℝ) * (4 : ℝ)) * (rMinus 2 1 1) ^ e.card) ≤ 1 := by
    rw [hEdges, Finset.sum_singleton, Finset.sum_singleton, Finset.card_fin]
    have hRPow : rPlus 2 1 1 ^ 3 ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (rPlus_pos 2 1 1).le hRPlusLe 3
    have hMPow : rMinus 2 1 1 ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (rMinus_pos 2 1 1).le hRMinusLe 3
    have h1 :
        Real.exp (-(1 : ℝ) * (3 : ℝ)) * rPlus 2 1 1 ^ 3 ≤
          (10 / 27 : ℝ) ^ 3 * (2 : ℝ) ^ 3 := by
      have hNeg3Eq : Real.exp (-(1 : ℝ) * (3 : ℝ)) = Real.exp (-3) := by ring_nf
      rw [hNeg3Eq]
      exact (mul_le_mul_of_nonneg_right hExpNeg3.le (pow_nonneg (rPlus_pos 2 1 1).le 3)).trans
        (mul_le_mul_of_nonneg_left hRPow (by positivity))
    have h2 :
        Real.exp (-(1 : ℝ) * (4 : ℝ)) * rMinus 2 1 1 ^ 3 ≤
          (10 / 27 : ℝ) ^ 4 * (3 : ℝ) ^ 3 := by
      have hNeg4Eq : Real.exp (-(1 : ℝ) * (4 : ℝ)) = Real.exp (-4) := by ring_nf
      rw [hNeg4Eq]
      exact (mul_le_mul_of_nonneg_right hExpNeg4.le (pow_nonneg (rMinus_pos 2 1 1).le 3)).trans
        (mul_le_mul_of_nonneg_left hMPow (by positivity))
    have hNeg3 : Real.exp ((-1 : ℝ) * 3) = Real.exp (-(1 : ℝ) * (3 : ℝ)) := by ring_nf
    have hNeg4 : Real.exp ((-1 : ℝ) * 4) = Real.exp (-(1 : ℝ) * (4 : ℝ)) := by ring_nf
    calc
      Real.exp ((-1 : ℝ) * 3) * rPlus 2 1 1 ^ 3 + Real.exp ((-1 : ℝ) * 4) * rMinus 2 1 1 ^ 3
          = Real.exp (-(1 : ℝ) * (3 : ℝ)) * rPlus 2 1 1 ^ 3 +
              Real.exp (-(1 : ℝ) * (4 : ℝ)) * rMinus 2 1 1 ^ 3 := by rw [hNeg3, hNeg4]
      _ ≤ (10 / 27 : ℝ) ^ 3 * (2 : ℝ) ^ 3 + (10 / 27 : ℝ) ^ 4 * (3 : ℝ) ^ 3 :=
            add_le_add h1 h2
      _ ≤ 1 := by norm_num
  have hMain :=
    biased_discrepancy_criterion hV (by decide : 0 < 2) zero_lt_one ⟨1, hOrder⟩
      (fun _ ↦ 3) (fun _ ↦ 4) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩) hSumLe
  simp only [Nat.cast_one, Nat.cast_ofNat] at hMain
  refine ⟨H, hV, ?_, ?_, ⟨1, hOrder⟩, hSumLe, ?_⟩
  · rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    intro hMem
    have hEq : (∅ : Set (Fin 3)) = Set.univ := by simpa [H] using hMem
    exact Set.notMem_empty (0 : Fin 3) (hEq ▸ Set.mem_univ 0)
  · rintro e rfl
    exact ⟨Set.finite_univ, by simp⟩
  · exact hMain

end NonVacuityWitnesses

end Papers.arxiv_2606_13309
