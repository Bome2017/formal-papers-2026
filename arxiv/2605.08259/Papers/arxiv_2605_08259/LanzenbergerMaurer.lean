module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pete Rigas, "Multiplayer parallel
   repetition without dependency-breaking and anchoring variables: monotonic, concave
   amplification", arXiv:2605.08259 (v1), https://arxiv.org/abs/2605.08259. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08259.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Lanzenberger–Maurer [10] Concave Amplification Results and Section 1.4.1 Discrepancies

Formalizes all sound results from Section 1.4.1 of `arXiv:2605.08259v1` (recounting
Lanzenberger–Maurer, TCC 2021, `[10]`):
- `theorem1_lanzenberger_maurer` (`Theorem 1, [10]`, `L452–464`), proved even under the source's
  literal `ψ'[δ]` notation on the second inequality.
- `theorem2_lanzenberger_maurer` (`Theorem 2, [10]`, `L467–481`) in its valid form with universal
  quantification over `i`, concave nondecreasing `ψ_i`, and outer coordinate expectation
  `coordOuterExp`.
- `theorem3_lanzenberger_maurer` (`Theorem 3, [10]`, `L484–497`).
- `corollary4_lanzenberger_maurer` (`Corollary 4, [10]`, `L500–512`).
- `exists_sharpness_proposition1_lanzenberger_maurer` (`Proposition 1, [10]` existential
  sharpness witness).
- `corollary2_lanzenberger_maurer` (`Corollary 2, [10]`, `L534–538`) for $\xi(x) = x \psi(x)$.

Also formally refutes under standard Lean axioms the two misstated claims in Section 1.4.1:
- `not_proposition1_literal` (`L515–528`, universally quantified `> ε ε'` fails at `μ ≡ 0`).
- `not_theorem2_lanzenberger_maurer_literal` (`L467–481`, fixed index `i` and non-concave `ψ_i`)
  and `not_theorem2_lanzenberger_maurer_concave_fixed` (fixed index `i` even with concavity
  restored), plus `exists_counterexample_coordInnerExp_theorem2` showing why `coordOuterExp` cannot
  be replaced by `coordInnerExp` at `n = 3`.

## Main declarations

- `Papers.arxiv_2605_08259.xiMul`, `Papers.arxiv_2605_08259.xiMulInv`: auxiliary function
  $\xi(x) = x \psi(x)$ and its inverse on $[0, \psi(1)]$.
- `Papers.arxiv_2605_08259.theorem1_lanzenberger_maurer`,
  `Papers.arxiv_2605_08259.theorem2_lanzenberger_maurer`,
  `Papers.arxiv_2605_08259.theorem3_lanzenberger_maurer`,
  `Papers.arxiv_2605_08259.corollary4_lanzenberger_maurer`,
  `Papers.arxiv_2605_08259.exists_sharpness_proposition1_lanzenberger_maurer`,
  `Papers.arxiv_2605_08259.corollary2_lanzenberger_maurer`: sound Section 1.4.1 theorems.
- `Papers.arxiv_2605_08259.not_proposition1_literal`,
  `Papers.arxiv_2605_08259.not_theorem2_lanzenberger_maurer_literal`,
  `Papers.arxiv_2605_08259.not_theorem2_lanzenberger_maurer_concave_fixed`,
  `Papers.arxiv_2605_08259.exists_counterexample_coordInnerExp_theorem2`: formal refutations of
  the misstated Section 1.4.1 claims.

## Source correspondence

Corresponds to `sn-article.tex`, Section 1.4.1 (`L449–539`).

## Formalization Notes

- `Proposition 1, [10]` (`L515–528`) drops the existential quantifier, yielding an invalid universal
  claim refuted by `not_proposition1_literal`; true existential form proved in
  `exists_sharpness_proposition1_lanzenberger_maurer`.
- `Theorem 2, [10]` (`L467–481`) fixes a single index `i`, omits concavity of `ψ_i`, and writes
  `X_1 × ... × X_n` inside `ψ_i`; literal and concave fixed-index statements are refuted in
  `not_theorem2_lanzenberger_maurer_literal` and `not_theorem2_lanzenberger_maurer_concave_fixed`,
  and the valid multiplayer theorem is proved in `theorem2_lanzenberger_maurer`.
- `Theorem 1, [10]` (`L456`) writes `ψ'[δ]` on the second inequality; the implication remains true
  as formalized in `theorem1_lanzenberger_maurer`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08259

open scoped BigOperators ENNReal
open ProbabilityTheory

/-! ### 1. Concave Markov-tail splitting helper and `Fubini` identities -/

section ConcaveHelpers

private lemma fin2PMF_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 2, (if i = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private def fin2PMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i ↦ if i = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (fin2PMF_sum hp0 hp1)

private lemma toReal_fin2PMF_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (fin2PMF p hp0 hp1 0).toReal = p := by
  rw [fin2PMF, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal hp0]

private lemma toReal_fin2PMF_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (fin2PMF p hp0 hp1 1).toReal = 1 - p := by
  rw [fin2PMF, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma concave_pos_on_Ioc {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ)
    (hnn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) (hpos1 : 0 < ψ 1) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) : 0 < ψ t := by
  by_cases ht1 : t = 1
  · rwa [ht1]
  · have ht0 : 0 < t := ht.1
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hineq := hconc.2 h0mem h1mem (sub_nonneg.mpr ht.2) ht0.le (by ring)
    have hcomb : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp [smul_eq_mul]
    rw [hcomb] at hineq
    have h00 : 0 ≤ (1 - t) * ψ 0 := mul_nonneg (sub_nonneg.mpr ht.2) (hnn 0 h0mem)
    have h11 : 0 < t * ψ 1 := mul_pos ht0 hpos1
    linarith [show (1 - t) • ψ 0 + t • ψ 1 = (1 - t) * ψ 0 + t * ψ 1 by simp [smul_eq_mul]]

private lemma concave_lower_piecewise {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ)
    (hmono : MonotoneOn ψ (Set.Icc 0 1)) (hnn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ∈ Set.Icc 0 1) :
    ψ δ * (if t ≤ δ then t / δ else 1) ≤ ψ t := by
  have hδmem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, hδ1⟩
  split_ifs with hle
  · have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ha : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ0).mpr hle)
    have hb : 0 ≤ t / δ := div_nonneg ht.1 hδ0.le
    have hineq := hconc.2 h0mem hδmem ha hb (by ring)
    have hcomb : (1 - t / δ) • (0 : ℝ) + (t / δ) • δ = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hδ0.ne']
    rw [hcomb] at hineq
    have h00 : 0 ≤ (1 - t / δ) * ψ 0 := mul_nonneg ha (hnn 0 h0mem)
    have hrhs : (1 - t / δ) • ψ 0 + (t / δ) • ψ δ = (1 - t / δ) * ψ 0 + (t / δ) * ψ δ := by
      simp [smul_eq_mul]
    rw [hrhs] at hineq
    linarith [show ψ δ * (t / δ) = (t / δ) * ψ δ by ring]
  · rw [mul_one]
    exact hmono hδmem ht (le_of_not_ge hle)

private lemma exists_threshold_split {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ)
    (hmono : MonotoneOn ψ (Set.Icc 0 1)) (hnn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t)
    (hpos1 : 0 < ψ 1) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hle : pmfExp p (fun x ↦ ψ (f x)) ≤ ε * ψ δ) :
    ∃ A : Finset X,
      (∑ x ∈ A, (p x).toReal ≤ ε) ∧
      (∑ x ∈ Finset.univ \ A, (p x).toReal * f x ≤ (ε - ∑ x ∈ A, (p x).toReal) * δ) := by
  by_cases hδpos : 0 < δ
  · let A : Finset X := Finset.univ.filter fun x ↦ δ < f x
    have hψδpos : 0 < ψ δ := concave_pos_on_Ioc hconc hnn hpos1 ⟨hδpos, hδ1⟩
    have hpiece :
        ψ δ * ((∑ x ∈ A, (p x).toReal) + (∑ x ∈ Finset.univ \ A, (p x).toReal * f x) / δ) ≤
          ε * ψ δ := by
      calc ψ δ * ((∑ x ∈ A, (p x).toReal) + (∑ x ∈ Finset.univ \ A, (p x).toReal * f x) / δ)
          = (∑ x ∈ A, (p x).toReal * ψ δ) +
              (∑ x ∈ Finset.univ \ A, (p x).toReal * (ψ δ * (f x / δ))) := by
            simp only [mul_add, Finset.mul_sum, Finset.sum_div]
            congr 1
            · refine Finset.sum_congr rfl fun x _ ↦ by ring
            · refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ (∑ x ∈ A, (p x).toReal * ψ (f x)) +
              (∑ x ∈ Finset.univ \ A, (p x).toReal * ψ (f x)) := by
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum fun x hx ↦ ?_
              have hfx : δ < f x := (Finset.mem_filter.mp hx).2
              exact mul_le_mul_of_nonneg_left
                (hmono ⟨hδpos.le, hδ1⟩ (hf x) hfx.le) ENNReal.toReal_nonneg
            · refine Finset.sum_le_sum fun x hx ↦ ?_
              have hfx : f x ≤ δ := by
                have hx' := (Finset.mem_sdiff.mp hx).2
                exact le_of_not_gt fun hgt ↦ hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
              have hlow := concave_lower_piecewise hconc hmono hnn hδpos hδ1 (hf x)
              rw [ite_eq_left hfx] at hlow
              exact mul_le_mul_of_nonneg_left hlow ENNReal.toReal_nonneg
        _ = pmfExp p (fun x ↦ ψ (f x)) := by
            rw [pmfExp_def, add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
        _ ≤ ε * ψ δ := hle
    have hdiv :
        (∑ x ∈ A, (p x).toReal) + (∑ x ∈ Finset.univ \ A, (p x).toReal * f x) / δ ≤ ε := by
      have h' :
          ψ δ * ((∑ x ∈ A, (p x).toReal) +
            (∑ x ∈ Finset.univ \ A, (p x).toReal * f x) / δ) ≤ ψ δ * ε := by
        linarith
      exact le_of_mul_le_mul_left h' hψδpos
    have hsum_nn : 0 ≤ (∑ x ∈ Finset.univ \ A, (p x).toReal * f x) / δ :=
      div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x).1) hδpos.le
    refine ⟨A, le_trans (le_add_of_nonneg_right hsum_nn) hdiv, ?_⟩
    rw [← div_le_iff₀ hδpos]
    linarith
  · have hδzero : δ = 0 := le_antisymm (le_of_not_gt hδpos) hδ0
    subst hδzero
    by_cases hεone : ε = 1
    · subst hεone
      refine ⟨Finset.univ, ?_, ?_⟩
      · simp [PMF.sum_toReal_eq_one]
      · rw [Finset.sdiff_self, Finset.sum_empty]
        simp
    · have hεlt : ε < 1 := lt_of_le_of_ne hε1 hεone
      have hψ0_le : ψ 0 ≤ pmfExp p (fun x ↦ ψ (f x)) := by
        rw [pmfExp_def]
        calc ψ 0 = ∑ x : X, (p x).toReal * ψ 0 := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          _ ≤ ∑ x : X, (p x).toReal * ψ (f x) :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul_of_nonneg_left
                  (hmono ⟨le_rfl, zero_le_one⟩ (hf x) (hf x).1) ENNReal.toReal_nonneg
      have hψ0_nn : 0 ≤ ψ 0 := hnn 0 ⟨le_rfl, zero_le_one⟩
      have hψ0_eq : ψ 0 = 0 := by nlinarith
      have hsum_zero : ∑ x : X, (p x).toReal * ψ (f x) = 0 := by
        have hle0 : pmfExp p (fun x ↦ ψ (f x)) ≤ 0 := by simpa [hψ0_eq] using hle
        rw [pmfExp_def] at hle0
        exact le_antisymm hle0 (Finset.sum_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (hnn _ (hf x)))
      refine ⟨∅, by simp [hε0], ?_⟩
      simp only [Finset.sdiff_empty, Finset.sum_empty, sub_zero, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)
      have hterm0 : (p x).toReal * ψ (f x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn _ (hf y)))).mp hsum_zero x
          (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm0 with hp0 | hψx0
      · simp [hp0]
      · by_cases hfx0 : f x = 0
        · simp [hfx0]
        · exfalso
          have hpos := concave_pos_on_Ioc hconc hnn hpos1
            ⟨lt_of_le_of_ne (hf x).1 (Ne.symm hfx0), (hf x).2⟩
          linarith

end ConcaveHelpers

/-! ### 2. Sound Section 1.4.1 theorems from Lanzenberger–Maurer `[10]` -/

section LanzenbergerMaurerValid

/-- **Theorem 3, `[10]`** (`sn-article.tex`, L484–497): two-player concave amplification bound
$\mathbf{E}_{XY}[\mu] \le
\max(\varepsilon\varepsilon', \varepsilon\delta + \varepsilon'\delta')$. -/
theorem theorem3_lanzenberger_maurer {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∀ x y, μ x y ≤ 1)
    (ψ ψ' : ℝ → ℝ)
    (hψ_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ) (hψ'_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ')
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ'_mono : MonotoneOn ψ' (Set.Icc 0 1))
    (hψ_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) (hψ'_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ' t)
    (hψ_pos : 0 < ψ 1) (hψ'_pos : 0 < ψ' 1)
    {ε ε' δ δ' : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (h1 : pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ ε * ψ δ)
    (h2 : pmfExp pY (fun y ↦ ψ' (rightMarginalExp pX μ y)) ≤ ε' * ψ' δ') :
    twoPlayerJointExp pX pY μ ≤ max (ε * ε') (ε * δ + ε' * δ') := by
  classical
  obtain ⟨A, hA_le, hAc_le⟩ := exists_threshold_split pX (leftMarginalExp pY μ)
    (leftMarginalExp_mem_Icc pY hμ0 hμ1) hψ_conc hψ_mono hψ_nn hψ_pos hε0 hε1 hδ0 hδ1 h1
  obtain ⟨B, hB_le, hBc_le⟩ := exists_threshold_split pY (rightMarginalExp pX μ)
    (rightMarginalExp_mem_Icc pX hμ0 hμ1) hψ'_conc hψ'_mono hψ'_nn hψ'_pos hε'0 hε'1 hδ'0 hδ'1 h2
  let ε₁ : ℝ := ∑ x ∈ A, (pX x).toReal
  let ε'₁ : ℝ := ∑ y ∈ B, (pY y).toReal
  have hε₁_nn : 0 ≤ ε₁ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hε'₁_nn : 0 ≤ ε'₁ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hjoint :
      twoPlayerJointExp pX pY μ ≤
        ε₁ * ε'₁ + (ε - ε₁) * δ + (ε' - ε'₁) * δ' := by
    rw [twoPlayerJointExp_def, ← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
    have hA_split :
        (∑ x ∈ A, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y) =
          (∑ x ∈ A, ∑ y ∈ B, (pX x).toReal * (pY y).toReal * μ x y) +
            (∑ x ∈ A, ∑ y ∈ Finset.univ \ B, (pX x).toReal * (pY y).toReal * μ x y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ B)]
    have hAB : (∑ x ∈ A, ∑ y ∈ B, (pX x).toReal * (pY y).toReal * μ x y) ≤ ε₁ * ε'₁ := by
      calc (∑ x ∈ A, ∑ y ∈ B, (pX x).toReal * (pY y).toReal * μ x y)
          ≤ ∑ x ∈ A, ∑ y ∈ B, (pX x).toReal * (pY y).toReal * 1 := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hμ1 x y)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = ε₁ * ε'₁ := by
            simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ε₁, ε'₁]
    have hABc :
        (∑ x ∈ A, ∑ y ∈ Finset.univ \ B, (pX x).toReal * (pY y).toReal * μ x y) ≤
          (ε' - ε'₁) * δ' := by
      calc (∑ x ∈ A, ∑ y ∈ Finset.univ \ B, (pX x).toReal * (pY y).toReal * μ x y)
          ≤ ∑ x : X, ∑ y ∈ Finset.univ \ B, (pX x).toReal * (pY y).toReal * μ x y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ ↦ ?_
            exact Finset.sum_nonneg fun y _ ↦
              mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hμ0 x y)
        _ = ∑ y ∈ Finset.univ \ B, (pY y).toReal * rightMarginalExp pX μ y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [rightMarginalExp_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ (ε' - ε'₁) * δ' := hBc_le
    have hAc :
        (∑ x ∈ Finset.univ \ A, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y) ≤
          (ε - ε₁) * δ := by
      calc (∑ x ∈ Finset.univ \ A, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y)
          = ∑ x ∈ Finset.univ \ A, (pX x).toReal * leftMarginalExp pY μ x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [leftMarginalExp_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ (ε - ε₁) * δ := hAc_le
    linarith
  have hcorner : ε₁ * ε'₁ + (ε - ε₁) * δ + (ε' - ε'₁) * δ' ≤
      max (ε * ε') (ε * δ + ε' * δ') := by
    have hA_le' : ε₁ ≤ ε := hA_le
    have hB_le' : ε'₁ ≤ ε' := hB_le
    by_cases hlin : δ ≤ ε'₁
    · have h1' : ε₁ * (ε'₁ - δ) ≤ ε * (ε'₁ - δ) :=
        mul_le_mul_of_nonneg_right hA_le' (sub_nonneg.mpr hlin)
      have hstep : ε₁ * ε'₁ + (ε - ε₁) * δ + (ε' - ε'₁) * δ' ≤
          ε * ε'₁ + (ε' - ε'₁) * δ' := by linarith
      by_cases hlin2 : δ' ≤ ε
      · have h2' : ε'₁ * (ε - δ') ≤ ε' * (ε - δ') :=
          mul_le_mul_of_nonneg_right hB_le' (sub_nonneg.mpr hlin2)
        have hstep2 : ε * ε'₁ + (ε' - ε'₁) * δ' ≤ ε * ε' := by linarith
        exact le_trans hstep (le_trans hstep2 (le_max_left _ _))
      · have h2' : 0 ≤ (δ' - ε) * ε'₁ :=
          mul_nonneg (sub_nonneg.mpr (le_of_not_ge hlin2)) hε'₁_nn
        have hstep2 : ε * ε'₁ + (ε' - ε'₁) * δ' ≤ ε' * δ' := by linarith
        have hεδ : 0 ≤ ε * δ := mul_nonneg hε0 hδ0
        exact le_trans hstep (le_trans (by linarith) (le_max_right _ _))
    · have hlin' : ε'₁ ≤ δ := le_of_not_ge hlin
      have h1' : 0 ≤ ε₁ * (δ - ε'₁) := mul_nonneg hε₁_nn (sub_nonneg.mpr hlin')
      have hstep : ε₁ * ε'₁ + (ε - ε₁) * δ + (ε' - ε'₁) * δ' ≤
          ε * δ + (ε' - ε'₁) * δ' := by linarith
      have h2' : 0 ≤ ε'₁ * δ' := mul_nonneg hε'₁_nn hδ'0
      exact le_trans hstep (le_trans (by linarith) (le_max_right _ _))
  exact le_trans hjoint hcorner

/-- **Theorem 1, `[10]`** (`sn-article.tex`, L452–464): remains true even under the literal
`ψ'[δ]` notation on the second inequality. -/
theorem theorem1_lanzenberger_maurer {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∀ x y, μ x y ≤ 1)
    (ψ ψ' : ℝ → ℝ)
    (hψ_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ) (hψ'_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ')
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ'_mono : MonotoneOn ψ' (Set.Icc 0 1))
    (hψ_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) (hψ'_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ' t)
    (hψ_pos : 0 < ψ 1) (hψ'_pos : 0 < ψ' 1)
    {ε ε' δ δ' : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ')
    (h1 : pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ ε * ψ δ)
    (h2 : pmfExp pY (fun y ↦ ψ' (rightMarginalExp pX μ y)) ≤ ε' * ψ' δ) :
    twoPlayerJointExp pX pY μ ≤ ε * ε' + δ + δ' := by
  have h3 := theorem3_lanzenberger_maurer pX pY μ hμ0 hμ1 ψ ψ' hψ_conc hψ'_conc hψ_mono hψ'_mono
    hψ_nn hψ'_nn hψ_pos hψ'_pos hε0 hε1 hε'0 hε'1 hδ0 hδ1 hδ0 hδ1 h1 h2
  have halg : ε * δ + ε' * δ ≤ ε * ε' + δ := by
    by_cases hsum : ε + ε' ≤ 1
    · have : (ε + ε') * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hsum hδ0
      nlinarith [mul_nonneg hε0 hε'0]
    · have h1_le : (1 - ε) * (1 - ε') ≥ 0 := mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hε'1)
      have hmul : (ε + ε' - 1) * δ ≤ (ε + ε' - 1) * 1 :=
        mul_le_mul_of_nonneg_left hδ1 (by linarith)
      linarith
  refine le_trans h3 (max_le ?_ ?_)
  · linarith
  · linarith

/-- **Corollary 4, `[10]`** (`sn-article.tex`, L500–512): factor-2 amplification upper bound
$\mathbf{E}_{XY}[\mu] \le 2 \varepsilon \varepsilon'$. -/
theorem corollary4_lanzenberger_maurer {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∀ x y, μ x y ≤ 1)
    (ψ ψ' : ℝ → ℝ)
    (hψ_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ) (hψ'_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ')
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ'_mono : MonotoneOn ψ' (Set.Icc 0 1))
    (hψ_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) (hψ'_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ' t)
    (hψ_pos : 0 < ψ 1) (hψ'_pos : 0 < ψ' 1)
    {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (h1 : pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ ε * ψ ε')
    (h2 : pmfExp pY (fun y ↦ ψ' (rightMarginalExp pX μ y)) ≤ ε' * ψ' ε) :
    twoPlayerJointExp pX pY μ ≤ 2 * ε * ε' := by
  have h3 := theorem3_lanzenberger_maurer pX pY μ hμ0 hμ1 ψ ψ' hψ_conc hψ'_conc hψ_mono hψ'_mono
    hψ_nn hψ'_nn hψ_pos hψ'_pos hε0 hε1 hε'0 hε'1 hε'0 hε'1 hε0 hε1 h1 h2
  refine le_trans h3 (max_le ?_ ?_)
  · nlinarith [mul_nonneg hε0 hε'0]
  · linarith

/-- **Theorem 2, `[10]`** (`sn-article.tex`, L467–481) in its valid multiplayer form: universal
quantification over all coordinates `i : Fin n`, concave nondecreasing `ψ_i`, and outer
coordinate expectation `coordOuterExp`. -/
theorem theorem2_lanzenberger_maurer {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, PMF (X i)) (μ : (∀ i, X i) → ℝ)
    (hμ0 : ∀ q, 0 ≤ μ q) (hμ1 : ∀ q, μ q ≤ 1)
    (ψ : Fin n → ℝ → ℝ)
    (hψ_conc : ∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i))
    (hψ_mono : ∀ i, MonotoneOn (ψ i) (Set.Icc 0 1))
    (hψ_nn : ∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t)
    (hψ_pos : ∀ i, 0 < ψ i 1)
    {ε δ : Fin n → ℝ}
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hle : ∀ i, pmfExp (p i) (fun qi ↦ ψ i (coordOuterExp p i μ qi)) ≤ ε i * ψ i (δ i)) :
    multJointExp p μ ≤ (∏ i : Fin n, ε i) + ∑ i : Fin n, δ i := by
  classical
  have hsplit : ∀ i : Fin n, ∃ A : Finset (X i),
      (∑ qi ∈ A, (p i qi).toReal ≤ ε i) ∧
      (∑ qi ∈ Finset.univ \ A, (p i qi).toReal * coordOuterExp p i μ qi ≤ δ i) := by
    intro i
    obtain ⟨A, hA, hAc⟩ := exists_threshold_split (p i) (coordOuterExp p i μ)
      (coordOuterExp_mem_Icc p i hμ0 hμ1) (hψ_conc i) (hψ_mono i) (hψ_nn i) (hψ_pos i)
      (hε0 i) (hε1 i) (hδ0 i) (hδ1 i) (hle i)
    have hsum_nn : 0 ≤ ∑ qi ∈ A, (p i qi).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hAc' : ∑ qi ∈ Finset.univ \ A, (p i qi).toReal * coordOuterExp p i μ qi ≤ δ i :=
      le_trans hAc (mul_le_of_le_one_left (hδ0 i) (by linarith [hε1 i, hsum_nn]))
    exact ⟨A, hA, hAc'⟩
  choose A hA_le hAc_le using hsplit
  let G : Finset (∀ i, X i) := Finset.univ.filter fun q ↦ ∀ i, q i ∈ A i
  have hG_eq : G = Fintype.piFinset A := by
    ext q
    simp [G, Fintype.mem_piFinset]
  rw [multJointExp_def, ← Finset.sum_sdiff (Finset.subset_univ G), add_comm]
  have hgood : (∑ q ∈ G, (prodPMF p q).toReal * μ q) ≤ ∏ i : Fin n, ε i := by
    calc (∑ q ∈ G, (prodPMF p q).toReal * μ q)
        ≤ ∑ q ∈ G, (prodPMF p q).toReal := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hμ1 q)
      _ = ∑ q ∈ Fintype.piFinset A, ∏ i : Fin n, (p i (q i)).toReal := by
          rw [hG_eq]
          refine Finset.sum_congr rfl fun q _ ↦ toReal_prodPMF_apply p q
      _ = ∏ i : Fin n, ∑ qi ∈ A i, (p i qi).toReal := by
          have hsum_ite (i : Fin n) :
              (∑ qi ∈ A i, (p i qi).toReal) =
                ∑ qi : X i, if qi ∈ A i then (p i qi).toReal else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          simp_rw [hsum_ite]
          rw [Fintype.prod_sum]
          have hterm_eq (q : ∀ i, X i) :
              (∏ i : Fin n, if q i ∈ A i then (p i (q i)).toReal else 0) =
                if q ∈ Fintype.piFinset A then ∏ i : Fin n, (p i (q i)).toReal else 0 := by
            by_cases hq : q ∈ Fintype.piFinset A
            · rw [ite_eq_left hq]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact ite_eq_left (Fintype.mem_piFinset.mp hq i)
            · rw [ite_eq_right hq]
              have hnot : ¬ ∀ i, q i ∈ A i := fun h ↦ hq (Fintype.mem_piFinset.mpr h)
              push Not at hnot
              obtain ⟨i₀, hi₀⟩ := hnot
              refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              exact ite_eq_right hi₀
          simp_rw [hterm_eq, Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∏ i : Fin n, ε i := by
          refine Finset.prod_le_prod₀
            (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ hA_le i
  have hbad : (∑ q ∈ Finset.univ \ G, (prodPMF p q).toReal * μ q) ≤ ∑ i : Fin n, δ i := by
    have hsubset :
        (∑ q ∈ Finset.univ \ G, (prodPMF p q).toReal * μ q) ≤
          ∑ i : Fin n, ∑ q ∈ (Finset.univ.filter fun q : ∀ j, X j ↦ q i ∈ Finset.univ \ A i),
            (prodPMF p q).toReal * μ q := by
      have hterm (q : ∀ j, X j) :
          (if q ∈ Finset.univ \ G then (prodPMF p q).toReal * μ q else 0) ≤
            ∑ i : Fin n, if q i ∈ Finset.univ \ A i then (prodPMF p q).toReal * μ q else 0 := by
        by_cases hq : q ∈ Finset.univ \ G
        · have hnot : ¬ ∀ i, q i ∈ A i := by
            intro h
            exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          push Not at hnot
          obtain ⟨i₀, hi₀⟩ := hnot
          rw [ite_eq_left hq]
          refine Finset.single_le_sum (fun i _ ↦ by
              split_ifs
              · exact mul_nonneg ENNReal.toReal_nonneg (hμ0 q)
              · exact le_rfl)
            (Finset.mem_univ i₀) |>.trans' ?_
          simp [hi₀]
        · rw [ite_eq_right hq]
          exact Finset.sum_nonneg fun i _ ↦ by
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg (hμ0 q)
            · exact le_rfl
      calc (∑ q ∈ Finset.univ \ G, (prodPMF p q).toReal * μ q)
          = ∑ q : ∀ j, X j, if q ∈ Finset.univ \ G then (prodPMF p q).toReal * μ q else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ ∑ q : ∀ j, X j, ∑ i : Fin n,
              if q i ∈ Finset.univ \ A i then (prodPMF p q).toReal * μ q else 0 :=
            Finset.sum_le_sum fun q _ ↦ hterm q
        _ = ∑ i : Fin n, ∑ q : ∀ j, X j,
              if q i ∈ Finset.univ \ A i then (prodPMF p q).toReal * μ q else 0 := Finset.sum_comm
        _ = ∑ i : Fin n,
              ∑ q ∈ (Finset.univ.filter fun q : ∀ j, X j ↦ q i ∈ Finset.univ \ A i),
                (prodPMF p q).toReal * μ q := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_filter]
    refine le_trans hsubset (Finset.sum_le_sum fun i _ ↦ ?_)
    have heq :
        (∑ q ∈ (Finset.univ.filter fun q : ∀ j, X j ↦ q i ∈ Finset.univ \ A i),
            (prodPMF p q).toReal * μ q) =
          ∑ qi ∈ Finset.univ \ A i, (p i qi).toReal * coordOuterExp p i μ qi := by
      rw [Finset.sum_filter, sum_typeProfile_eq_sum_otherTypes i]
      have hterm (qi : X i) :
          (∑ xo : OtherTypes X i,
              if (extendProfile i qi xo) i ∈ Finset.univ \ A i then
                (prodPMF p (extendProfile i qi xo)).toReal * μ (extendProfile i qi xo)
              else 0) =
            if qi ∈ Finset.univ \ A i then (p i qi).toReal * coordOuterExp p i μ qi else 0 := by
        simp only [extendProfile_self]
        split_ifs with hqi
        · rw [coordOuterExp_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xo _ ↦ ?_
          rw [← PMF.toProbDist_apply (prodPMF p), toProbDist_prodPMF, prodTypeDist_extendProfile,
            PMF.toProbDist_apply (p i)]
          ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [heq]
    exact hAc_le i
  exact add_le_add hgood hbad

/-- Auxiliary function $\xi(x) = x \psi(x)$ from Corollary 2 `[10]` (`sn-article.tex`, L534). -/
def xiMul (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * ψ x

/-- Unfolding formula for `xiMul`. -/
lemma xiMul_def (ψ : ℝ → ℝ) (x : ℝ) :
    xiMul ψ x = x * ψ x := by
  rfl

/-- Strictly increasing property of `xiMul ψ` on `[0, 1]` when `ψ` is concave, monotone,
nonnegative on `[0, 1]`, and `0 < ψ 1`. -/
lemma strictMonoOn_xiMul {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ)
    (hmono : MonotoneOn ψ (Set.Icc 0 1)) (hnn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t)
    (hpos1 : 0 < ψ 1) :
    StrictMonoOn (xiMul ψ) (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [xiMul_def, xiMul_def]
  have hbpos : 0 < b := lt_of_le_of_lt ha.1 hab
  have hψb : 0 < ψ b := concave_pos_on_Ioc hconc hnn hpos1 ⟨hbpos, hb.2⟩
  calc a * ψ a ≤ a * ψ b := mul_le_mul_of_nonneg_left (hmono ha hb hab.le) ha.1
    _ < b * ψ b := mul_lt_mul_of_pos_right hab hψb

/-- Inverse $\xi^{-1}(y)$ on $[0, \psi(1)]$ via `Function.invFunOn (xiMul ψ) (Set.Icc 0 1)`. -/
def xiMulInv (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (xiMul ψ) (Set.Icc 0 1) y

/-- Unfolding formula for `xiMulInv`. -/
lemma xiMulInv_def (ψ : ℝ → ℝ) (y : ℝ) :
    xiMulInv ψ y = Function.invFunOn (xiMul ψ) (Set.Icc 0 1) y := by
  rfl

private lemma continuousOn_xiMul {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ψ)
    (hmono : MonotoneOn ψ (Set.Icc 0 1)) (hnn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) :
    ContinuousOn (xiMul ψ) (Set.Icc 0 1) := by
  have h1 : ContinuousWithinAt ψ (Set.Iic 1) 1 := by
    have hlow : Filter.Tendsto (fun t : ℝ ↦ (1 - t) * ψ 0 + t * ψ 1)
        (nhdsWithin (1 : ℝ) (Set.Iic 1)) (nhds (ψ 1)) := by
      have h : Filter.Tendsto (fun t : ℝ ↦ (1 - t) * ψ 0 + t * ψ 1) (nhds (1 : ℝ))
          (nhds ((1 - (1 : ℝ)) * ψ 0 + (1 : ℝ) * ψ 1)) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).tendsto 1
      simpa using h.mono_left nhdsWithin_le_nhds
    have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iic 1) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi 0, Ioi_mem_nhds zero_lt_one, fun t ⟨ht0, ht1⟩ ↦ ⟨ht0, ht1⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hmem] with t ht
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hineq := hconc.2 h0mem h1mem (sub_nonneg.mpr ht.2) ht.1.le (by ring)
      have hcomb : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp [smul_eq_mul]
      rw [hcomb] at hineq
      simpa only [smul_eq_mul] using hineq
    · filter_upwards [hmem] with t ht
      exact hmono ⟨ht.1.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2
  have hconc_Ioc : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) ψ :=
    ⟨convex_Ioc 0 1, fun _ hx _ hy _ _ ha hb hab ↦
      hconc.2 ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ ha hb hab⟩
  have hIoc : ContinuousOn ψ (Set.Ioc 0 1) := hconc_Ioc.continuousOn_Ioc h1
  have hxi_Ioc : ContinuousOn (xiMul ψ) (Set.Ioc 0 1) := by
    have heq : xiMul ψ = fun x ↦ x * ψ x := by funext x; rw [xiMul_def]
    rw [heq]
    exact continuousOn_id.mul hIoc
  have h0 : ContinuousWithinAt (xiMul ψ) (Set.Icc 0 1) 0 := by
    have h0eq : xiMul ψ 0 = 0 := by rw [xiMul_def, zero_mul]
    rw [ContinuousWithinAt, h0eq]
    have hup : Filter.Tendsto (fun x : ℝ ↦ x * ψ 1)
        (nhdsWithin (0 : ℝ) (Set.Icc 0 1)) (nhds 0) := by
      have h : Filter.Tendsto (fun x : ℝ ↦ x * ψ 1) (nhds (0 : ℝ)) (nhds ((0 : ℝ) * ψ 1)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [xiMul_def]
      exact mul_nonneg hx.1 (hnn x hx)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [xiMul_def]
      exact mul_le_mul_of_nonneg_left (hmono hx ⟨zero_le_one, le_rfl⟩ hx.2) hx.1
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact h0
  · exact (hxi_Ioc x ⟨hx0, hx.2⟩).mono_left
      (nhdsWithin_le_iff.mpr <| mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Ioi 0, Ioi_mem_nhds hx0, fun t ⟨ht0, ht1⟩ ↦ ⟨ht0, ht1.2⟩⟩)

/-- **Corollary 2, `[10]`** (`sn-article.tex`, L534–538): upper bounding $\mathbf{E}_{XY}[\mu]$ by
$4 \cdot \xi^{-1}(\frac{1}{2} \max\{\mathbf{E}_X[\psi(\mathbf{E}_Y[\mu])],
\mathbf{E}_Y[\psi(\mathbf{E}_X[\mu])]\})^2$ for concave nondecreasing $\psi$. -/
theorem corollary2_lanzenberger_maurer {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∀ x y, μ x y ≤ 1)
    (ψ : ℝ → ℝ)
    (hψ_conc : ConcaveOn ℝ (Set.Icc 0 1) ψ) (hψ_mono : MonotoneOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t) (hψ_pos : 0 < ψ 1) :
    twoPlayerJointExp pX pY μ ≤
      4 * (xiMulInv ψ
        ((1 / 2 : ℝ) * max
          (pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)))
          (pmfExp pY (fun y ↦ ψ (rightMarginalExp pX μ y))))) ^ 2 := by
  let M : ℝ := max
    (pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)))
    (pmfExp pY (fun y ↦ ψ (rightMarginalExp pX μ y)))
  have hM_nn : 0 ≤ M := by
    refine le_max_of_le_left ?_
    rw [pmfExp_def]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (hψ_nn _ (leftMarginalExp_mem_Icc pY hμ0 hμ1 x))
  have hM_le : M ≤ ψ 1 := by
    refine max_le ?_ ?_
    · rw [pmfExp_def]
      calc ∑ x : X, (pX x).toReal * ψ (leftMarginalExp pY μ x)
          ≤ ∑ x : X, (pX x).toReal * ψ 1 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hx := leftMarginalExp_mem_Icc pY hμ0 hμ1 x
            exact mul_le_mul_of_nonneg_left
              (hψ_mono hx ⟨zero_le_one, le_rfl⟩ hx.2) ENNReal.toReal_nonneg
        _ = ψ 1 := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    · rw [pmfExp_def]
      calc ∑ y : Y, (pY y).toReal * ψ (rightMarginalExp pX μ y)
          ≤ ∑ y : Y, (pY y).toReal * ψ 1 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hy := rightMarginalExp_mem_Icc pX hμ0 hμ1 y
            exact mul_le_mul_of_nonneg_left
              (hψ_mono hy ⟨zero_le_one, le_rfl⟩ hy.2) ENNReal.toReal_nonneg
        _ = ψ 1 := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hcont_xi : ContinuousOn (xiMul ψ) (Set.Icc 0 1) :=
    continuousOn_xiMul hψ_conc hψ_mono hψ_nn
  have hrange : Set.Icc (xiMul ψ 0) (xiMul ψ 1) ⊆ xiMul ψ '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hcont_xi
  have hmem_Icc : (1 / 2 : ℝ) * M ∈ Set.Icc (xiMul ψ 0) (xiMul ψ 1) := by
    rw [xiMul_def, xiMul_def, zero_mul, one_mul]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hrange hmem_Icc
  have hstrict : StrictMonoOn (xiMul ψ) (Set.Icc 0 1) :=
    strictMonoOn_xiMul hψ_conc hψ_mono hψ_nn hψ_pos
  have hyinv : xiMulInv ψ ((1 / 2 : ℝ) * M) = y₀ := by
    rw [xiMulInv_def, ← hy₀_eq]
    have hinj : Set.InjOn (xiMul ψ) (Set.Icc 0 1) := hstrict.injOn
    exact hinj (Function.invFunOn_mem ⟨y₀, hy₀_mem, rfl⟩) hy₀_mem
      (Function.invFunOn_eq ⟨y₀, hy₀_mem, rfl⟩)
  rw [hyinv]
  by_cases hy_half : y₀ ≤ 1 / 2
  · have hxi_eq : (2 * y₀) * ψ y₀ = M := by
      have : y₀ * ψ y₀ = (1 / 2 : ℝ) * M := by simpa [xiMul_def] using hy₀_eq
      linarith
    have h1' : pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ (2 * y₀) * ψ y₀ := by
      rw [hxi_eq]
      exact le_max_left _ _
    have h2' : pmfExp pY (fun y ↦ ψ (rightMarginalExp pX μ y)) ≤ (2 * y₀) * ψ y₀ := by
      rw [hxi_eq]
      exact le_max_right _ _
    have h3 := theorem3_lanzenberger_maurer (ε := 2 * y₀) (ε' := 2 * y₀) (δ := y₀) (δ' := y₀)
      pX pY μ hμ0 hμ1 ψ ψ hψ_conc hψ_conc hψ_mono hψ_mono hψ_nn hψ_nn hψ_pos hψ_pos
      (by linarith [hy₀_mem.1]) (by linarith) (by linarith [hy₀_mem.1]) (by linarith)
      hy₀_mem.1 hy₀_mem.2 hy₀_mem.1 hy₀_mem.2 h1' h2'
    refine le_trans h3 (max_le ?_ ?_)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  · have hy_gt : 1 / 2 < y₀ := lt_of_not_ge hy_half
    have hjoint_le_one : twoPlayerJointExp pX pY μ ≤ 1 := by
      rw [twoPlayerJointExp_def]
      calc ∑ x : X, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y
          ≤ ∑ x : X, ∑ y : Y, (pX x).toReal * (pY y).toReal * 1 := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hμ1 x y)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = 1 := by
            simp only [mul_one, ← Finset.mul_sum, PMF.sum_toReal_eq_one]
    nlinarith

/-- **Existential sharpness for Proposition 1, `[10]`** (`sn-article.tex`, L515–528): there exist
finite distributions `pX, pY`, payoff `μ : X × Y → [0, 1]`, concave monotone `ψ, ψ'`, and
distinct `ε ≠ ε' ∈ (0, 1]` satisfying the Corollary 4 hypotheses with `E[μ] > ε * ε'`. -/
theorem exists_sharpness_proposition1_lanzenberger_maurer :
    ∃ (pX pY : PMF (Fin 2)) (μ : Fin 2 → Fin 2 → ℝ) (ψ ψ' : ℝ → ℝ) (ε ε' : ℝ),
      (∀ x y, 0 ≤ μ x y ∧ μ x y ≤ 1) ∧
      ConcaveOn ℝ (Set.Icc 0 1) ψ ∧ ConcaveOn ℝ (Set.Icc 0 1) ψ' ∧
      MonotoneOn ψ (Set.Icc 0 1) ∧ MonotoneOn ψ' (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t ∧ 0 ≤ ψ' t) ∧
      0 < ψ 1 ∧ 0 < ψ' 1 ∧
      0 < ε ∧ ε ≤ 1 ∧ 0 < ε' ∧ ε' ≤ 1 ∧ ε ≠ ε' ∧
      pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ ε * ψ ε' ∧
      pmfExp pY (fun y ↦ ψ' (rightMarginalExp pX μ y)) ≤ ε' * ψ' ε ∧
      twoPlayerJointExp pX pY μ > ε * ε' := by
  let p : PMF (Fin 2) := fin2PMF (1 / 4) (by norm_num) (by norm_num)
  let μ : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = 0 ∨ y = 0 then 1 else 0
  let ψ : ℝ → ℝ := fun t ↦ min ((3 / 2 : ℝ) * t) 1
  let ψ' : ℝ → ℝ := fun t ↦ min ((5 / 3 : ℝ) * t) 1
  have hconc (c : ℝ) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ min (c * t) 1) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · have hlin : c * (a • x + b • y) = a * (c * x) + b * (c * y) := by
        simp only [smul_eq_mul]; ring
      rw [hlin]
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · simp only [smul_eq_mul]
      calc a * min (c * x) 1 + b * min (c * y) 1
          ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = 1 := by linarith
  have hmono (c : ℝ) (hc : 0 ≤ c) : MonotoneOn (fun t ↦ min (c * t) 1) (Set.Icc (0 : ℝ) 1) :=
    fun _ _ _ _ hxy ↦ min_le_min (mul_le_mul_of_nonneg_left hxy hc) le_rfl
  refine ⟨p, p, μ, ψ, ψ', 3 / 5, 2 / 3, fun x y ↦ by dsimp [μ]; split_ifs <;> norm_num,
    hconc _, hconc _, hmono _ (by norm_num), hmono _ (by norm_num),
    fun t ht ↦ ⟨le_min (mul_nonneg (by norm_num) ht.1) zero_le_one,
      le_min (mul_nonneg (by norm_num) ht.1) zero_le_one⟩,
    by norm_num [ψ], by norm_num [ψ'], by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · have hp0 : (p 0).toReal = 1 / 4 := toReal_fin2PMF_zero (by norm_num) (by norm_num)
    have hp1 : (p 1).toReal = 3 / 4 := by
      have h := toReal_fin2PMF_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      norm_num at h
      exact h
    have hm0 : leftMarginalExp p μ 0 = 1 := by
      rw [leftMarginalExp_def, Fin.sum_univ_two, hp0, hp1]
      norm_num [μ]
    have hm1 : leftMarginalExp p μ 1 = 1 / 4 := by
      rw [leftMarginalExp_def, Fin.sum_univ_two, hp0, hp1]
      norm_num [μ]
    rw [pmfExp_def, Fin.sum_univ_two, hp0, hp1, hm0, hm1]
    norm_num [ψ]
  · have hp0 : (p 0).toReal = 1 / 4 := toReal_fin2PMF_zero (by norm_num) (by norm_num)
    have hp1 : (p 1).toReal = 3 / 4 := by
      have h := toReal_fin2PMF_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      norm_num at h
      exact h
    have hm0 : rightMarginalExp p μ 0 = 1 := by
      rw [rightMarginalExp_def, Fin.sum_univ_two, hp0, hp1]
      norm_num [μ]
    have hm1 : rightMarginalExp p μ 1 = 1 / 4 := by
      rw [rightMarginalExp_def, Fin.sum_univ_two, hp0, hp1]
      norm_num [μ]
    rw [pmfExp_def, Fin.sum_univ_two, hp0, hp1, hm0, hm1]
    norm_num [ψ']
  · have hp0 : (p 0).toReal = 1 / 4 := toReal_fin2PMF_zero (by norm_num) (by norm_num)
    have hp1 : (p 1).toReal = 3 / 4 := by
      have h := toReal_fin2PMF_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      norm_num at h
      exact h
    rw [twoPlayerJointExp_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hp0, hp1]
    norm_num [μ]

end LanzenbergerMaurerValid

/-! ### 3. Formal refutations of misstated Section 1.4.1 claims -/

section SectionOneFourOneRefutations

/-- **Refutation of literal `Proposition 1, [10]`** (`sn-article.tex`, L515–528): the paper
states Proposition 1 universally without an existential quantifier; taking `μ ≡ 0` satisfies the
Corollary 4 hypotheses while `E[μ] = 0 ≤ ε * ε'`. -/
theorem not_proposition1_literal :
    ¬ (∀ (pX pY : PMF (Fin 2)) (μ : Fin 2 → Fin 2 → ℝ) (ψ ψ' : ℝ → ℝ) (ε ε' : ℝ),
        (∀ x y, 0 ≤ μ x y ∧ μ x y ≤ 1) →
        ConcaveOn ℝ (Set.Icc 0 1) ψ → ConcaveOn ℝ (Set.Icc 0 1) ψ' →
        MonotoneOn ψ (Set.Icc 0 1) → MonotoneOn ψ' (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc 0 1, 0 ≤ ψ t ∧ 0 ≤ ψ' t) →
        0 < ψ 1 → 0 < ψ' 1 →
        0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 → ε ≠ ε' →
        pmfExp pX (fun x ↦ ψ (leftMarginalExp pY μ x)) ≤ ε * ψ ε' →
        pmfExp pY (fun y ↦ ψ' (rightMarginalExp pX μ y)) ≤ ε' * ψ' ε →
        twoPlayerJointExp pX pY μ > ε * ε') := by
  intro h
  let p : PMF (Fin 2) := PMF.pure 0
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) id := concaveOn_id (convex_Icc (0 : ℝ) 1)
  have hmono : MonotoneOn id (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ hxy ↦ hxy
  have hgt := h p p (fun _ _ ↦ 0) id id (1 / 3) (1 / 2)
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) hconc hconc hmono hmono
    (fun t ht ↦ ⟨ht.1, ht.1⟩) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp [pmfExp_def, leftMarginalExp_def])
    (by simp [pmfExp_def, rightMarginalExp_def])
  have h0 : twoPlayerJointExp p p (fun _ _ ↦ 0) = 0 := by
    simp [twoPlayerJointExp_def]
  rw [h0] at hgt
  norm_num at hgt

/-- **Refutation of literal `Theorem 2, [10]`** (`sn-article.tex`, L467–481): even under the
standing assumptions `0 ≤ μ ≤ 1`, `∀ j, MonotoneOn (ψ j) [0,1]`, `∀ j, ∀ t ∈ [0,1], 0 ≤ ψ j t`,
`∀ j, 0 < ψ j 1`, identically distributed coordinates `p`, and strict parameters
`0 < ε j, δ j < 1` with `ε j ≠ δ j`, fixing a single coordinate `i`, omitting concavity of `ψ_i`,
and placing `multJointExp` inside `ψ_i` makes the conclusion false. -/
theorem not_theorem2_lanzenberger_maurer_literal :
    ¬ (∀ {n : ℕ} (i : Fin n) (p : PMF (Fin 2)) (μ : (Fin n → Fin 2) → ℝ),
        (∀ q, 0 ≤ μ q ∧ μ q ≤ 1) →
        ∀ (ψ : Fin n → ℝ → ℝ),
        (∀ j, MonotoneOn (ψ j) (Set.Icc 0 1)) →
        (∀ j, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ j t) →
        (∀ j, 0 < ψ j 1) →
        ∀ (ε δ : Fin n → ℝ),
        (∀ j, 0 < ε j ∧ ε j < 1 ∧ 0 < δ j ∧ δ j < 1 ∧ ε j ≠ δ j) →
        let P : Fin n → PMF (Fin 2) := fun _ ↦ p
        pmfExp (P i) (fun _ ↦ ψ i (multJointExp P μ)) ≤ ε i * ψ i (δ i) →
        multJointExp P μ ≤ (∏ j : Fin n, ε j) + ∑ j : Fin n, δ j) := by
  intro h
  let p : PMF (Fin 2) := fin2PMF (1 / 2) (by norm_num) (by norm_num)
  let P : Fin 2 → PMF (Fin 2) := fun _ ↦ p
  let ψ : Fin 2 → ℝ → ℝ := fun _ t ↦ max (t - 1 / 2) 0
  let ε : Fin 2 → ℝ := ![1 / 5, 1 / 4]
  let δ : Fin 2 → ℝ := ![1 / 8, 1 / 7]
  have hmono : ∀ j, MonotoneOn (ψ j) (Set.Icc (0 : ℝ) 1) :=
    fun _ _ _ _ _ hxy ↦ max_le_max (sub_le_sub_right hxy _) le_rfl
  have hnn : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ j t := fun _ _ _ ↦ le_max_right _ _
  have hpos : ∀ j, 0 < ψ j 1 := fun _ ↦ by norm_num [ψ]
  have hle := h 0 p (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) ψ hmono hnn hpos ε δ
    (fun j ↦ by fin_cases j <;> norm_num [ε, δ])
    (by
      have h12 : multJointExp P (fun _ ↦ 1 / 2) = 1 / 2 := multJointExp_const P (1 / 2)
      dsimp only [P]
      rw [h12]
      norm_num [ψ, ε, δ, pmfExp_def])
  have h12 : multJointExp P (fun _ ↦ 1 / 2) = 1 / 2 := multJointExp_const P (1 / 2)
  change multJointExp P (fun _ ↦ 1 / 2) ≤ (∏ j : Fin 2, ε j) + ∑ j : Fin 2, δ j at hle
  rw [h12, Fin.prod_univ_two, Fin.sum_univ_two] at hle
  norm_num [ε, δ] at hle

/-- **Refutation of fixed-index `Theorem 2, [10]` even with `ConcaveOn` restored**: keeping
concavity, `ψ j 0 = 0`, `ψ j 1 = 1`, identically distributed coordinates `p`, and
`ε j, δ j ∈ (0, 1]` with `ε j ≠ δ j`, fixing a single coordinate `i` alone still fails. -/
theorem not_theorem2_lanzenberger_maurer_concave_fixed :
    ¬ (∀ {n : ℕ} (i : Fin n) (p : PMF (Fin 2)) (μ : (Fin n → Fin 2) → ℝ),
        (∀ q, 0 ≤ μ q ∧ μ q ≤ 1) →
        ∀ (ψ : Fin n → ℝ → ℝ),
        (∀ j, ConcaveOn ℝ (Set.Icc 0 1) (ψ j)) →
        (∀ j, MonotoneOn (ψ j) (Set.Icc 0 1)) →
        (∀ j, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ j t) →
        (∀ j, 0 < ψ j 1) →
        ∀ (ε δ : Fin n → ℝ),
        (∀ j, 0 < ε j ∧ ε j ≤ 1 ∧ 0 < δ j ∧ δ j ≤ 1 ∧ ε j ≠ δ j) →
        let P : Fin n → PMF (Fin 2) := fun _ ↦ p
        pmfExp (P i) (fun _ ↦ ψ i (multJointExp P μ)) ≤ ε i * ψ i (δ i) →
        multJointExp P μ ≤ (∏ j : Fin n, ε j) + ∑ j : Fin n, δ j) := by
  intro h
  let p : PMF (Fin 2) := fin2PMF (1 / 2) (by norm_num) (by norm_num)
  let P : Fin 2 → PMF (Fin 2) := fun _ ↦ p
  let ψ : Fin 2 → ℝ → ℝ := fun _ t ↦ min (8 * t) 1
  let ε : Fin 2 → ℝ := ![1, 1 / 8]
  let δ : Fin 2 → ℝ := ![1 / 8, 1 / 4]
  have hconc : ∀ j, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (ψ j) := by
    intro _
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · simp only [smul_eq_mul]
      calc 8 * (a * x + b * y) = a * (8 * x) + b * (8 * y) := by ring
        _ ≥ a * min (8 * x) 1 + b * min (8 * y) 1 := by
          nlinarith [min_le_left (8 * x) 1, min_le_left (8 * y) 1]
    · simp only [smul_eq_mul]
      nlinarith [min_le_right (8 * x) 1, min_le_right (8 * y) 1]
  have hmono : ∀ j, MonotoneOn (ψ j) (Set.Icc (0 : ℝ) 1) :=
    fun _ _ _ _ _ hxy ↦ min_le_min (mul_le_mul_of_nonneg_left hxy (by norm_num)) le_rfl
  have hnn : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ j t :=
    fun _ _ ht ↦ le_min (mul_nonneg (by norm_num) ht.1) zero_le_one
  have hpos : ∀ j, 0 < ψ j 1 := fun _ ↦ by norm_num [ψ]
  have hle := h 0 p (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) ψ hconc hmono hnn hpos ε δ
    (fun j ↦ by fin_cases j <;> norm_num [ε, δ])
    (by
      have h1 : multJointExp P (fun _ ↦ 1) = 1 := multJointExp_const P 1
      dsimp only [P]
      rw [h1]
      norm_num [ψ, ε, δ, pmfExp_def, PMF.sum_toReal_eq_one])
  have h1 : multJointExp P (fun _ ↦ 1) = 1 := multJointExp_const P 1
  change multJointExp P (fun _ ↦ 1) ≤ (∏ j : Fin 2, ε j) + ∑ j : Fin 2, δ j at hle
  rw [h1, Fin.prod_univ_two, Fin.sum_univ_two] at hle
  norm_num [ε, δ] at hle

/-- **Counterexample showing `coordOuterExp` cannot be replaced by `coordInnerExp` in `Theorem 2,
[10]` at `n = 3`**: for uniform bits `Q_0 = Q_1 = Q_2 = Fin 2` and `μ(q) = 1_{q_0 = q_1 = q_2}`,
every coordinate `i` satisfies `E_{Q_{-i}}[ψ_i(E_{Q_i}[μ])] ≤ ε_i ψ_i(δ_i)` with
`∏ ε_i + ∑ δ_i < E[μ]`. -/
theorem exists_counterexample_coordInnerExp_theorem2 :
    ∃ (p : Fin 3 → PMF (Fin 2)) (μ : (Fin 3 → Fin 2) → ℝ) (ψ : Fin 3 → ℝ → ℝ)
      (ε δ : Fin 3 → ℝ),
      (∀ q, 0 ≤ μ q ∧ μ q ≤ 1) ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1 ∧ 0 < δ i ∧ δ i ≤ 1) ∧
      (∀ i, multJointExp p (fun q ↦ ψ i (coordInnerExp p i μ (restrictOther i q))) ≤
        ε i * ψ i (δ i)) ∧
      (∏ i : Fin 3, ε i) + ∑ i : Fin 3, δ i < multJointExp p μ := by
  let pu : PMF (Fin 2) := fin2PMF (1 / 2) (by norm_num) (by norm_num)
  let p : Fin 3 → PMF (Fin 2) := fun _ ↦ pu
  let μ : (Fin 3 → Fin 2) → ℝ := fun q ↦ if q 0 = q 1 ∧ q 1 = q 2 then 1 else 0
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (100 * t) 1
  let ε : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let δ : Fin 3 → ℝ := fun _ ↦ 1 / 100
  have hpu0 : (pu 0).toReal = 1 / 2 := toReal_fin2PMF_zero (by norm_num) (by norm_num)
  have hpu1 : (pu 1).toReal = 1 / 2 := by
    have h := toReal_fin2PMF_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    norm_num at h
    exact h
  have hprob (q : Fin 3 → Fin 2) : (prodPMF p q).toReal = 1 / 8 := by
    rw [toReal_prodPMF_apply, Fin.prod_univ_three]
    have hpt (x : Fin 2) : (pu x).toReal = 1 / 2 := by fin_cases x <;> assumption
    simp only [p, hpt]
    norm_num
  have hconc (i : Fin 3) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (ψ i) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · simp only [smul_eq_mul]
      calc 100 * (a * x + b * y) = a * (100 * x) + b * (100 * y) := by ring
        _ ≥ a * min (100 * x) 1 + b * min (100 * y) 1 := by
          nlinarith [min_le_left (100 * x) 1, min_le_left (100 * y) 1]
    · simp only [smul_eq_mul]
      nlinarith [min_le_right (100 * x) 1, min_le_right (100 * y) 1]
  have hmono (i : Fin 3) : MonotoneOn (ψ i) (Set.Icc (0 : ℝ) 1) :=
    fun _ _ _ _ hxy ↦ min_le_min (mul_le_mul_of_nonneg_left hxy (by norm_num)) le_rfl
  refine ⟨p, μ, ψ, ε, δ, fun q ↦ by dsimp [μ]; split_ifs <;> norm_num,
    hconc, hmono, fun _ t ht ↦ le_min (mul_nonneg (by norm_num) ht.1) zero_le_one,
    fun _ ↦ by norm_num [ψ], fun _ ↦ by norm_num [ε, δ], ?_, ?_⟩
  · intro i
    rw [multJointExp_def]
    simp_rw [hprob]
    have hsum :
        (∑ q : Fin 3 → Fin 2,
            (1 / 8 : ℝ) * ψ i (coordInnerExp p i μ (restrictOther i q))) ≤ 1 / 2 := by
      have hid (q : Fin 3 → Fin 2) :
          (1 / 8 : ℝ) * ψ i (coordInnerExp p i μ (restrictOther i q)) ≤
            if ∀ a b : Fin 3, a ≠ i → b ≠ i → q a = q b then (1 / 8 : ℝ) else 0 := by
        split_ifs with heq
        · exact mul_le_of_le_one_right (by norm_num) (min_le_right _ 1)
        · have hzero : coordInnerExp p i μ (restrictOther i q) = 0 := by
            rw [coordInnerExp_def]
            refine Finset.sum_eq_zero fun qi _ ↦ ?_
            have hnot : ¬ (extendProfile i qi (restrictOther i q) 0 =
                extendProfile i qi (restrictOther i q) 1 ∧
                extendProfile i qi (restrictOther i q) 1 =
                extendProfile i qi (restrictOther i q) 2) := by
              push Not at heq
              obtain ⟨a, b, hai, hbi, hab⟩ := heq
              intro ⟨h01, h12⟩
              have ha : extendProfile i qi (restrictOther i q) a = q a := by
                rw [extendProfile_ne hai, restrictOther_apply]
              have hb : extendProfile i qi (restrictOther i q) b = q b := by
                rw [extendProfile_ne hbi, restrictOther_apply]
              fin_cases a <;> fin_cases b <;> simp_all
            simp [μ, hnot]
          simp [ψ, hzero]
      refine le_trans (Finset.sum_le_sum fun q _ ↦ hid q) ?_
      fin_cases i
      · have hcard :
            (Finset.univ.filter fun q : Fin 3 → Fin 2 ↦
              ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → q a = q b).card = 4 := by decide
        simp [Finset.sum_ite, hcard]
        norm_num
      · have hcard :
            (Finset.univ.filter fun q : Fin 3 → Fin 2 ↦
              ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 → q a = q b).card = 4 := by decide
        simp [Finset.sum_ite, hcard]
        norm_num
      · have hcard :
            (Finset.univ.filter fun q : Fin 3 → Fin 2 ↦
              ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → q a = q b).card = 4 := by decide
        simp [Finset.sum_ite, hcard]
        norm_num
    have hrhs : ε i * ψ i (δ i) = 1 / 2 := by norm_num [ε, ψ, δ]
    linarith
  · rw [multJointExp_def]
    simp_rw [hprob]
    have hcard :
        (Finset.univ.filter fun q : Fin 3 → Fin 2 ↦ q 0 = q 1 ∧ q 1 = q 2).card = 2 := by
      decide
    have hval : (∑ q : Fin 3 → Fin 2, (1 / 8 : ℝ) * μ q) = 1 / 4 := by
      simp only [μ, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const,
        add_zero, nsmul_eq_mul, hcard]
      norm_num
    rw [hval, Fin.prod_univ_three, Fin.sum_univ_three]
    norm_num [ε, δ]

end SectionOneFourOneRefutations

end Papers.arxiv_2605_08259

end
