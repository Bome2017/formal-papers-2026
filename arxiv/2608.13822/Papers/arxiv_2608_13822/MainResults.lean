module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.BoundedReduction
public import Papers.arxiv_2608_13822.SecondOrderLowerBound
public import Papers.arxiv_2608_13822.SecondOrderUpperBound
public import Papers.arxiv_2608_13822.StandardProcedures

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2608_13822.RademacherBinomial

/-!
# Main Theorems and Worst-Case Characterizations (`arXiv:2608.13822`)

Integrates the exact minimax reductions, second-order Airy upper and lower bounds, and finite-sample
risk calculations for standard procedures into the headline theorems and corollaries of
`arXiv:2608.13822`:
- Exact equivalence between the reduced binomial model on `ReducedPoint n` and the signed
  reparameterized model on `SignedPoint n`, plus the first-order `1/n` rate of `X / n`
  (`main.tex`, lines 195–201);
- Largest-negative-zero characterization of `airyMinimaxConst` and the main second-order expansion
  `ρ_n^* = 1/n - C_A n^{-4/3} + o(n^{-4/3})` (`thm:second_order_minimax_risk_behavior`), together
  with binary, bounded `[L, U]^{2n}`, and first-order `n ρ_n^* → 1` corollaries;
- Equivalence of `DIM`, `HT`, and `cHT` risks under `CRE`, non-dominance between `(BRE, Opt)` and
  `(CRE, DIM)` (`main.tex`, lines 58 and 263), first-order minimaxity ratios (`1` vs `4`), and
  exact second-order suboptimality gaps of size `C_A n^{-4/3}`;
- Count-vector invariance of `(BRE, Opt)` risk, exact worst-case characterizations for `(BRE, HT)`,
  `(BRE, cHT)`, `(CRE, DIM)` (even `n ≥ 2`), and `(BRE, DIM)` (even `n ≥ 4`), and the explicit
  `n = 2` counterexample showing non-uniqueness for `(BRE, DIM)` at `n = 2` (`main.tex`, lines
  275–276 and Appendix C).

## Source correspondence

* `main.tex`:
  - Section 1 (`sec:introduction`, lines 54 and 58) and Section 3 (`sec:second_order_risk`, lines
    186–201): `reducedToSigned`, `secondOrderMinimaxRisk_eq_reducedMinimaxRisk`,
    `secondOrderRisk_unbiased_eq`, `iSup_secondOrderRisk_unbiased`,
    `airyMinimaxConst_eq_largest_neg_zero`, `second_order_minimax_risk_behavior`,
    `second_order_binaryMinimaxRisk_behavior`, `second_order_boundedMinimaxRisk_behavior`,
    `no_dominance_bre_opt_cre_dim`.
  - Section 4 (`sec:comparison_to_standard_methods`, lines 263 and 275–276) and Appendix C (lines
    944, 963, 975, 990): `experimentRisk_cre_dim_eq_ht`, `experimentRisk_cre_dim_eq_cht`,
    `tendsto_binaryMaxRisk_cre_dim_div_minimax`, `tendsto_binaryMaxRisk_bre_dim_div_minimax`,
    `tendsto_binaryMaxRisk_bre_cht_div_minimax`, `tendsto_binaryMaxRisk_bre_ht_div_minimax`,
    `second_order_gap_cre_dim`, `second_order_gap_bre_dim`, `second_order_gap_bre_cht`,
    `experimentRisk_bre_opt_eq_of_counts_eq`, `experimentRisk_bre_ht_eq_binaryMaxRisk_iff`,
    `experimentRisk_bre_cht_eq_binaryMaxRisk_iff`, `experimentRisk_cre_dim_eq_binaryMaxRisk_iff`,
    `experimentRisk_bre_dim_eq_binaryMaxRisk_iff`, `bre_dim_worstCase_two_counterexample`.

## Formalization Notes

* `main.tex`, Section 4 (line 275): states that for procedures
  using `DIM` with even `n` (where Proposition 1 covers `n ≥ 2`), worst-case configurations have
  `n/2` units `(1, 1)` and `n/2` units `(0, 0)`, zero SATE, and uniqueness up to relabeling.
  For `(BRE, DIM)` at `n = 2`, `n a_n / (2n - 2) = 1/2 = 2^{1-n}`, so `(1, 0)` and `(0, 1)` also
  achieve `binaryMaxRisk` with `sate = ±1` (`bre_dim_worstCase_two_counterexample`). Uniqueness
  holds for `(CRE, DIM)` for all even `n ≥ 2` and for `(BRE, DIM)` for all even `n ≥ 4`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_13822

/-! ### Part 1: Equivalence Between `ReducedPoint` and `SignedPoint` Models -/

/-- Equivalence between `ℐ_n = {(p, q, r) : p + q + r = n}` and
`Θ_n = {(θ, r) : 0 ≤ r ≤ n, |θ| + r ≤ n, θ + r ≡ n mod 2}` via `(p, q, r) ↦ (p - q, r)`. -/
def reducedToSigned (n : ℕ) : ReducedPoint n ≃ SignedPoint n where
  toFun s :=
    ⟨(s.p : ℤ) - (s.q : ℤ), s.r, by have := s.sum_eq; omega,
      by
        have hsum := s.sum_eq
        have h1 : |(s.p : ℤ) - (s.q : ℤ)| ≤ (s.p : ℤ) + (s.q : ℤ) :=
          abs_le.mpr ⟨by omega, by omega⟩
        omega,
      by
        have hsum := s.sum_eq
        have heq :
            ((s.p : ℤ) - (s.q : ℤ) + (s.r : ℤ)) = (n : ℤ) + 2 * (-(s.q : ℤ)) := by omega
        rw [heq, Int.add_mul_emod_self_left]⟩
  invFun p :=
    ⟨(((n : ℤ) - (p.r : ℤ) + p.theta) / 2).toNat,
     (((n : ℤ) - (p.r : ℤ) - p.theta) / 2).toNat, p.r, by
       have hr : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
       have hle : |p.theta| ≤ (n : ℤ) - (p.r : ℤ) := by linarith [p.abs_add_le]
       have habs := abs_le.mp hle
       have hpar := p.parity_eq
       omega⟩
  left_inv s := by
    have hsum := s.sum_eq
    ext <;> dsimp <;> omega
  right_inv p := by
    have hle : |p.theta| ≤ (n : ℤ) - (p.r : ℤ) := by linarith [p.abs_add_le]
    have habs := abs_le.mp hle
    have hpar := p.parity_eq
    have hr : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
    ext
    · dsimp; omega
    · rfl

/-- First coordinate `θ = p - q` under `reducedToSigned`. -/
@[simp]
lemma reducedToSigned_theta (n : ℕ) (s : ReducedPoint n) :
    (reducedToSigned n s).theta = (s.p : ℤ) - (s.q : ℤ) := by
  simp [reducedToSigned]

/-- Second coordinate `r` under `reducedToSigned`. -/
@[simp]
lemma reducedToSigned_r (n : ℕ) (s : ReducedPoint n) :
    (reducedToSigned n s).r = s.r := by
  simp [reducedToSigned]

private lemma secondOrderObsPMF_toReal_apply' {n : ℕ} (p : SignedPoint n) (x : ℤ) :
    (secondOrderObsPMF p x).toReal = (rademacherSumPMF p.r (x - p.theta)).toReal := by
  rw [secondOrderObsPMF_def, PMF.map_apply]
  congr 1
  rw [tsum_eq_single (x - p.theta)]
  · split_ifs with h
    · rfl
    · exact absurd (show x = p.theta + (x - p.theta) by omega) h
  · intro u hu
    split_ifs with h
    · exact absurd h (by omega)
    · rfl

/-- Under `X = 2 S - n` and `(θ, r) = (p - q, r)`, the observation law `secondOrderObsPMF` at
`2k - n` matches `reducedObsPMF` at `k`. -/
theorem secondOrderObsPMF_reducedToSigned_eq (n : ℕ) (s : ReducedPoint n) (k : Fin (n + 1)) :
    (secondOrderObsPMF (reducedToSigned n s) (2 * (k.1 : ℤ) - (n : ℤ))).toReal =
      (reducedObsPMF s k).toReal := by
  rw [secondOrderObsPMF_toReal_apply', reducedToSigned_theta, reducedToSigned_r,
    rademacherSumPMF_toReal_eq, reducedObsPMF_def, shiftedBinomialPMF_toReal_apply]
  have hsum := s.sum_eq
  by_cases hk : s.p ≤ k.1 ∧ k.1 ≤ s.p + s.r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    let j₀ : ℕ := s.p + s.r - k.1
    have hj₀ : j₀ ∈ Finset.range (s.r + 1) := by
      simp only [Finset.mem_range, j₀]; omega
    rw [Finset.sum_eq_single j₀]
    · have heq : (2 * (k.1 : ℤ) - (n : ℤ)) - ((s.p : ℤ) - (s.q : ℤ)) =
          (s.r : ℤ) - 2 * (j₀ : ℤ) := by
        dsimp only [j₀]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
        show s.r.choose j₀ = s.r.choose (k.1 - s.p) by
          simpa [j₀, show s.r - (s.p + s.r - k.1) = k.1 - s.p by omega] using
            (Nat.choose_symm (by omega : j₀ ≤ s.r)).symm]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd (by dsimp only [j₀]; omega) hne]
    · intro hnot; exact absurd hj₀ hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hk]

/-- Vanishing of `secondOrderObsPMF (reducedToSigned n s)` off the affine grid
`{2k - n : k ∈ Fin (n + 1)}`. -/
lemma secondOrderObsPMF_eq_zero_of_not_image (n : ℕ) (s : ReducedPoint n) {x : ℤ}
    (hx : ∀ k : Fin (n + 1), x ≠ 2 * (k.1 : ℤ) - (n : ℤ)) :
    (secondOrderObsPMF (reducedToSigned n s) x).toReal = 0 := by
  rw [secondOrderObsPMF_toReal_apply', reducedToSigned_theta, reducedToSigned_r,
    rademacherSumPMF_toReal_eq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_right_iff]
  intro heq
  exfalso
  have hsum := s.sum_eq
  let k : Fin (n + 1) := ⟨s.p + s.r - j, by omega⟩
  exact hx k (by dsimp [k]; omega)

/-- Exact risk identity linking `secondOrderRisk` and `reducedRisk`. -/
theorem secondOrderRisk_reducedToSigned_eq (n : ℕ) (δ : ℝ → ℝ) (s : ReducedPoint n) :
    secondOrderRisk n δ (reducedToSigned n s) =
      reducedRisk (fun k : Fin (n + 1) ↦ δ ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ)) s := by
  rw [secondOrderRisk_def, reducedRisk_apply]
  have hsupp :
      (∑' x : ℤ, (secondOrderObsPMF (reducedToSigned n s) x).toReal *
          (δ (x : ℝ) - ((reducedToSigned n s).theta : ℝ) / n) ^ 2) =
        ∑ x ∈ Finset.univ.image (fun k : Fin (n + 1) ↦ 2 * (k.1 : ℤ) - (n : ℤ)),
          (secondOrderObsPMF (reducedToSigned n s) x).toReal *
            (δ (x : ℝ) - ((reducedToSigned n s).theta : ℝ) / n) ^ 2 := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
    rw [secondOrderObsPMF_eq_zero_of_not_image n s fun k ↦ Ne.symm (hx k), zero_mul]
  rw [hsupp, Finset.sum_image (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [secondOrderObsPMF_reducedToSigned_eq, reducedToSigned_theta, reducedEstimand_apply]
  push_cast; rfl

private lemma secondOrderRisk_nonneg (n : ℕ) (δ : ℝ → ℝ) (p : SignedPoint n) :
    0 ≤ secondOrderRisk n δ p := by
  rw [secondOrderRisk_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Exact equality of minimax risks between the reparameterized model on `SignedPoint n` and
the reduced binomial model on `ReducedPoint n` (`main.tex`, lines 195–200). -/
theorem secondOrderMinimaxRisk_eq_reducedMinimaxRisk (n : ℕ) :
    (⨅ δ : ℝ → ℝ, ⨆ p : SignedPoint n, secondOrderRisk n δ p) = reducedMinimaxRisk n := by
  let p₀ : SignedPoint n := ⟨0, n, le_rfl, by simp, by simp⟩
  let s₀ : ReducedPoint n := ⟨0, 0, n, by omega⟩
  have hb_so : BddBelow (Set.range fun δ : ℝ → ℝ ↦ ⨆ p : SignedPoint n, secondOrderRisk n δ p) :=
    ⟨0, by
      rintro _ ⟨δ, rfl⟩
      exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range (secondOrderRisk n δ)))
        p₀ (secondOrderRisk_nonneg n δ p₀)⟩
  have hb_red :
      BddBelow (Set.range fun f : Fin (n + 1) → ℝ ↦ ⨆ s : ReducedPoint n, reducedRisk f s) :=
    ⟨0, by
      rintro _ ⟨f, rfl⟩
      exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range (reducedRisk f))) s₀
        (by
          rw [reducedRisk_apply]
          exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))⟩
  refine le_antisymm ?_ ?_
  · rw [reducedMinimaxRisk_def, ProbabilityTheory.finiteQuadMinimaxValue_def]
    refine le_ciInf fun f ↦ ?_
    let δf : ℝ → ℝ := fun x ↦
      if hx : ∃ k : Fin (n + 1), ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) = x then f hx.choose
      else 0
    refine (ciInf_le hb_so δf).trans (ciSup_le fun p ↦ ?_)
    have hδf_eq : ∀ k : Fin (n + 1),
        δf ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) = f k := fun k ↦ by
      have hex : ∃ k' : Fin (n + 1),
          ((2 * (k'.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) = ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) := ⟨k, rfl⟩
      rw [show δf ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) = f hex.choose from dite_eq_left hex]
      congr 1
      have hcast : (2 * (hex.choose.1 : ℤ) - (n : ℤ)) = 2 * (k.1 : ℤ) - (n : ℤ) := by
        exact_mod_cast hex.choose_spec
      exact Fin.ext (by omega)
    let s : ReducedPoint n := (reducedToSigned n).symm p
    have hp : p = reducedToSigned n s := ((reducedToSigned n).apply_symm_apply p).symm
    rw [hp, secondOrderRisk_reducedToSigned_eq]
    simp_rw [hδf_eq]
    rw [show (fun k : Fin (n + 1) ↦ f k) = f from rfl]
    simpa only [reducedRisk_def] using
      le_ciSup (Set.Finite.bddAbove (Set.finite_range fun θ : ReducedPoint n ↦ reducedRisk f θ)) s
  · refine le_ciInf fun δ ↦ ?_
    let fδ : Fin (n + 1) → ℝ := fun k ↦ δ ((2 * (k.1 : ℤ) - (n : ℤ) : ℤ) : ℝ)
    have h1 : reducedMinimaxRisk n ≤ ⨆ s : ReducedPoint n, reducedRisk fδ s := by
      rw [reducedMinimaxRisk_def, ProbabilityTheory.finiteQuadMinimaxValue_def]
      simpa only [reducedRisk_def] using ciInf_le hb_red fδ
    refine h1.trans (ciSup_le fun s ↦ ?_)
    rw [← secondOrderRisk_reducedToSigned_eq]
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range (secondOrderRisk n δ)))
      (reducedToSigned n s)

/-- Exact risk `r / n^2` of the natural unbiased estimator `x ↦ x / n` in `Θ_n`
(`main.tex`, line 201). -/
theorem secondOrderRisk_unbiased_eq {n : ℕ} (hn : 1 ≤ n) (p : SignedPoint n) :
    secondOrderRisk n (fun x : ℝ ↦ x / n) p = (p.r : ℝ) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [secondOrderRisk_def]
  have hsum :
      (∑' x : ℤ, (secondOrderObsPMF p x).toReal * ((x : ℝ) / n - (p.theta : ℝ) / n) ^ 2) =
        ∑ u ∈ Finset.Icc (-(p.r : ℤ)) p.r, (rademacherSumPMF p.r u).toReal * ((u : ℝ) / n) ^ 2 := by
    rw [← (Equiv.addLeft p.theta).tsum_eq]
    have hpt : ∀ u : ℤ,
        (secondOrderObsPMF p (p.theta + u)).toReal *
            (((p.theta + u : ℤ) : ℝ) / n - (p.theta : ℝ) / n) ^ 2 =
          (rademacherSumPMF p.r u).toReal * ((u : ℝ) / n) ^ 2 := fun u ↦ by
      rw [secondOrderObsPMF_toReal_apply', show p.theta + u - p.theta = u by omega]
      push_cast; ring_nf
    simp_rw [Equiv.coe_addLeft, hpt]
    exact tsum_eq_sum fun u hu ↦ by
      rw [rademacherSumPMF_toReal_eq_zero_of_not_mem p.r hu, zero_mul]
  rw [hsum]
  have hfactor :
      ∑ u ∈ Finset.Icc (-(p.r : ℤ)) p.r, (rademacherSumPMF p.r u).toReal * ((u : ℝ) / n) ^ 2 =
        (∑ u ∈ Finset.Icc (-(p.r : ℤ)) p.r, (rademacherSumPMF p.r u).toReal * (u : ℝ) ^ 2) /
          (n : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hfactor, rademacherSumPMF_second_moment_Icc p.r]

/-- Worst-case risk `1/n` of the unbiased estimator `x ↦ x / n` (`main.tex`, line 201). -/
theorem iSup_secondOrderRisk_unbiased {n : ℕ} (hn : 1 ≤ n) :
    (⨆ p : SignedPoint n, secondOrderRisk n (fun x : ℝ ↦ x / n) p) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  refine le_antisymm (ciSup_le fun p ↦ ?_) ?_
  · rw [secondOrderRisk_unbiased_eq hn p]
    have hr : (p.r : ℝ) ≤ n := by exact_mod_cast p.r_le
    calc (p.r : ℝ) / (n : ℝ) ^ 2 ≤ (n : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hr (by positivity)
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  · let p₀ : SignedPoint n := ⟨0, n, le_rfl, by simp, by simp⟩
    have hp₀ : secondOrderRisk n (fun x : ℝ ↦ x / n) p₀ = 1 / (n : ℝ) := by
      rw [secondOrderRisk_unbiased_eq hn p₀]; dsimp [p₀]; field_simp [hn_pos.ne']
    exact hp₀ ▸ le_ciSup (Set.finite_range _).bddAbove p₀

/-- Elementary first-order upper bound `ρ_n^* ≤ 1/n` for all `n ≥ 1`. -/
theorem reducedMinimaxRisk_le_inv {n : ℕ} (hn : 1 ≤ n) : reducedMinimaxRisk n ≤ 1 / (n : ℝ) := by
  rw [← secondOrderMinimaxRisk_eq_reducedMinimaxRisk]
  let p₀ : SignedPoint n := ⟨0, n, le_rfl, by simp, by simp⟩
  have hb : BddBelow (Set.range fun δ : ℝ → ℝ ↦ ⨆ p : SignedPoint n, secondOrderRisk n δ p) :=
    ⟨0, by
      rintro _ ⟨δ, rfl⟩
      exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range (secondOrderRisk n δ)))
        p₀ (secondOrderRisk_nonneg n δ p₀)⟩
  exact (ciInf_le hb (fun x : ℝ ↦ x / n)).trans_eq (iSup_secondOrderRisk_unbiased hn)

/-! ### Part 2: Second-Order Minimax Risk Expansion (`thm:second_order_minimax_risk_behavior`) -/

/-- Exact characterization of `airyMinimaxConst` as `-4^{1/3} a_1'`, where `a_1'` is the largest
negative zero of `deriv Real.airyAi` (`thm:second_order_minimax_risk_behavior`). -/
theorem airyMinimaxConst_eq_largest_neg_zero :
    ∃ a₁' : ℝ, a₁' < 0 ∧ deriv Real.airyAi a₁' = 0 ∧
      (∀ x : ℝ, x < 0 → deriv Real.airyAi x = 0 → x ≤ a₁') ∧
      airyMinimaxConst = -(4 : ℝ) ^ (1 / 3 : ℝ) * a₁' := by
  refine ⟨-Real.derivAiryAiNegZero 1, neg_lt_zero.mpr (Real.derivAiryAiNegZero_pos le_rfl),
    Real.deriv_airyAi_neg_derivAiryAiNegZero le_rfl, fun x hx hdx ↦ ?_, ?_⟩
  · have hiff : deriv Real.airyAi (-(-x)) = 0 := by simpa only [neg_neg] using hdx
    obtain ⟨m, hm, hsm⟩ := (Real.deriv_airyAi_neg_eq_zero_iff (-x)).mp hiff
    have hle : Real.derivAiryAiNegZero 1 ≤ -x := by
      rw [hsm]; exact Real.strictMono_derivAiryAiNegZero.monotone hm
    linarith
  · rw [airyMinimaxConst_def]; ring

/-- Sharp second-order asymptotic expansion of the minimax risk
(`thm:second_order_minimax_risk_behavior`, `main.tex` lines 54 and 186–193):
`ρ_n^* = 1/n - C_A / n^{4/3} + o(n^{-4/3})`. -/
theorem second_order_minimax_risk_behavior :
    (fun n : ℕ ↦ reducedMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ) := by
  obtain ⟨rem_up, hup_o, hup⟩ := second_order_minimax_risk_upper_bound
  obtain ⟨rem_lo, hlo_o, hlo⟩ := second_order_minimax_risk_lower_bound
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖reducedMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ))‖ ≤
        max ‖rem_up n‖ ‖rem_lo n‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let q₀ : SignedPoint n := ⟨0, n, le_rfl, by simp, by simp⟩
    have hupper : reducedMinimaxRisk n ≤
        1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + rem_up n := by
      rw [← secondOrderMinimaxRisk_eq_reducedMinimaxRisk]
      have hb : BddBelow (Set.range fun δ : ℝ → ℝ ↦ ⨆ p : SignedPoint n, secondOrderRisk n δ p) :=
        ⟨0, by
          rintro _ ⟨δ, rfl⟩
          exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range (secondOrderRisk n δ)))
            q₀ (secondOrderRisk_nonneg n δ q₀)⟩
      exact (ciInf_le hb (airyEstimator n)).trans (hup n hn)
    have hlower :
        1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + rem_lo n ≤
          reducedMinimaxRisk n := by
      rw [← secondOrderMinimaxRisk_eq_reducedMinimaxRisk]
      exact le_ciInf fun δ ↦ hlo n hn δ
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := neg_abs_le (rem_lo n)
      rw [← Real.norm_eq_abs] at h1
      linarith [le_max_right ‖rem_up n‖ ‖rem_lo n‖]
    · have h2 := le_abs_self (rem_up n)
      rw [← Real.norm_eq_abs] at h2
      linarith [le_max_left ‖rem_up n‖ ‖rem_lo n‖]
  rw [Asymptotics.isLittleO_iff] at hup_o hlo_o ⊢
  intro c hc
  filter_upwards [hup_o hc, hlo_o hc, hbound] with n hu hl hbn
  exact hbn.trans (max_le hu hl)

/-- Combined statement of `thm:second_order_minimax_risk_behavior` pairing the largest negative
zero `a_1'` of `Ai'` with the `1/n - C_A n^{-4/3} + o(n^{-4/3})` expansion. -/
theorem second_order_minimax_risk_behavior_with_zero :
    ∃ a₁' : ℝ, a₁' < 0 ∧ deriv Real.airyAi a₁' = 0 ∧
      (∀ x : ℝ, x < 0 → deriv Real.airyAi x = 0 → x ≤ a₁') ∧
      airyMinimaxConst = -(4 : ℝ) ^ (1 / 3 : ℝ) * a₁' ∧
      ((fun n : ℕ ↦ reducedMinimaxRisk n -
          (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)))
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  obtain ⟨a₁', ha1, ha2, ha3, ha4⟩ := airyMinimaxConst_eq_largest_neg_zero
  exact ⟨a₁', ha1, ha2, ha3, ha4, second_order_minimax_risk_behavior⟩

/-- Second-order minimax risk expansion over binary potential outcomes `{0, 1}^{2n}`
(`eq:second_order_risk_minimax_intro`). -/
theorem second_order_binaryMinimaxRisk_behavior :
    (fun n : ℕ ↦ binaryMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ) := by
  simpa only [binaryMinimaxRisk_eq_reducedMinimaxRisk] using second_order_minimax_risk_behavior

/-- Second-order minimax risk expansion over bounded potential outcomes `[L, U]^{2n}` for any
`L < U`. -/
theorem second_order_boundedMinimaxRisk_behavior {L U : ℝ} (hLU : L < U) :
    (fun n : ℕ ↦ (boundedMinimaxRisk n L U).toReal -
        (U - L) ^ 2 * (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ) := by
  have hmul := second_order_minimax_risk_behavior.const_mul_left ((U - L) ^ 2)
  refine hmul.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [boundedMinimaxRisk_toReal_eq n hLU]; ring

private lemma tendsto_nat_mul_rpow_neg_four_thirds :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-4 / 3 : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  simp only [Function.comp_apply]
  conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]
  congr 1; norm_num

/-- First-order asymptotic limit `n ρ_n^* → 1` (`main.tex`, line 201). -/
theorem tendsto_nat_mul_reducedMinimaxRisk :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * reducedMinimaxRisk n) atTop (𝓝 1) := by
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO
    second_order_minimax_risk_behavior
  have hrem0 :
      Tendsto (fun n : ℕ ↦ (n : ℝ) *
          (reducedMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ))))
        atTop (𝓝 0) :=
    hmul.trans_tendsto tendsto_nat_mul_rpow_neg_four_thirds
  have hca0 :
      Tendsto (fun n : ℕ ↦ airyMinimaxConst * ((n : ℝ) * (n : ℝ) ^ (-4 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_nat_mul_rpow_neg_four_thirds.const_mul airyMinimaxConst
  have hsum :
      Tendsto (fun n : ℕ ↦
          ((n : ℝ) * (reducedMinimaxRisk n -
            (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)))) +
          (1 - airyMinimaxConst * ((n : ℝ) * (n : ℝ) ^ (-4 / 3 : ℝ)))) atTop (𝓝 1) := by
    simpa using hrem0.add (tendsto_const_nhds.sub hca0)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hinv : airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) =
      airyMinimaxConst * (n : ℝ) ^ (-4 / 3 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_div]
  rw [hinv]
  field_simp [hn_pos.ne']
  ring

/-- First-order asymptotic limit `n * binaryMinimaxRisk n → 1`. -/
theorem tendsto_nat_mul_binaryMinimaxRisk :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * binaryMinimaxRisk n) atTop (𝓝 1) := by
  simpa only [binaryMinimaxRisk_eq_reducedMinimaxRisk] using tendsto_nat_mul_reducedMinimaxRisk

/-! ### Part 3: Standard Procedures Comparisons, Non-Dominance, and Second-Order Gaps -/

private lemma creDesign_toReal' {n : ℕ} (a : Fin n → Bool) :
    (creDesign n a).toReal = if a ∈ creSupport n then ((creSupport n).card : ℝ)⁻¹ else 0 := by
  rw [creDesign_apply, ite_eq_left_iff.mpr fun h ↦ absurd (creSupport_nonempty n) h]
  split_ifs <;> simp

/-- Under balanced `CRE` with even `n ≥ 2`, `(CRE, DIM)` has identical risk to `(CRE, HT)`
(`main.tex`, line 263). -/
theorem experimentRisk_cre_dim_eq_ht {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    (P : PotentialOutcomes n) :
    experimentRisk (creDesign n) dimEstimator P = experimentRisk (creDesign n) htEstimator P := by
  rw [experimentRisk_def, experimentRisk_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ creSupport n
  · rw [dimEstimator_eq_htEstimator_of_mem_creSupport hn2 hne ha]
  · rw [creDesign_toReal']; simp [ha]

/-- Under balanced `CRE` with even `n ≥ 2`, `(CRE, DIM)` has identical risk to `(CRE, cHT)`
(`main.tex`, line 263). -/
theorem experimentRisk_cre_dim_eq_cht {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    (P : PotentialOutcomes n) :
    experimentRisk (creDesign n) dimEstimator P = experimentRisk (creDesign n) chtEstimator P := by
  rw [experimentRisk_def, experimentRisk_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ creSupport n
  · rw [dimEstimator_eq_chtEstimator_of_mem_creSupport hn2 hne ha]
  · rw [creDesign_toReal']; simp [ha]

/-- Neither `(BRE, Opt)` nor `(CRE, DIM)` dominates the other on binary potential outcomes for
even `n ≥ 2` (`main.tex`, line 58). -/
theorem no_dominance_bre_opt_cre_dim {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    ∃ fStar : Fin (n + 1) → ℝ,
      (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n ∧
      ¬ Dominates (breDesign n) (optEstimator fStar) (creDesign n) dimEstimator ∧
      ¬ Dominates (creDesign n) dimEstimator (breDesign n) (optEstimator fStar) := by
  obtain ⟨fStar, hfStar, _, _, hadm⟩ := minimax_risk_reduction n
  have hcre := isAdmissible_cre_dim hn2 hne
  rw [isAdmissibleProcedure_iff] at hadm hcre
  exact ⟨fStar, hfStar,
    fun h ↦ hcre ⟨breDesign n, optEstimator fStar, h⟩,
    fun h ↦ hadm ⟨creDesign n, dimEstimator, h⟩⟩

/-- Exact scaled maximum risk `n * binaryMaxRisk (breDesign n) chtEstimator = 1` for `n ≥ 1`. -/
theorem nat_mul_binaryMaxRisk_bre_cht {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * binaryMaxRisk (breDesign n) chtEstimator = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [binaryMaxRisk_bre_cht hn, mul_one_div_cancel hn_pos.ne']

/-- Exact scaled maximum risk `n * binaryMaxRisk (breDesign n) htEstimator = 4` for `n ≥ 1`. -/
theorem nat_mul_binaryMaxRisk_bre_ht {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * binaryMaxRisk (breDesign n) htEstimator = 4 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [binaryMaxRisk_bre_ht hn]; field_simp [hn_pos.ne']

/-- First-order scaling `n * binaryMaxRisk (creDesign n) dimEstimator → 1` along even `n`. -/
theorem tendsto_nat_mul_binaryMaxRisk_cre_dim :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * binaryMaxRisk (creDesign n) dimEstimator)
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((1 : ℝ) - 1 / (n : ℝ))) atTop (𝓝 1) := by
      have hdiv1 := (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero
      rw [div_one] at hdiv1
      exact hdiv1.congr fun _ ↦ rfl
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
  refine (hdiv.mono_left inf_le_left).congr' ?_
  filter_upwards [(eventually_ge_atTop 2).filter_mono inf_le_left,
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hn ↦ hn)] with n hn2 hne
  rw [binaryMaxRisk_cre_dim hn2 hne, mul_one_div]

/-- First-order scaling `n * binaryMaxRisk (breDesign n) dimEstimator → 1` along even `n`. -/
theorem tendsto_nat_mul_binaryMaxRisk_bre_dim :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * binaryMaxRisk (breDesign n) dimEstimator)
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 1) := by
  have hp := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) (atTop ⊓ principal {n : ℕ | Even n})).mul
    binaryMaxRisk_bre_dim_asymptotics
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-3 : ℤ))
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℤ)) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).inv_tendsto_atTop.congr
        fun x ↦ by simp [zpow_neg]
    refine ((h2.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left).congr' ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, zpow_neg, zpow_ofNat]
    field_simp [hn_pos.ne']
  have hrem0 := hp.trans_tendsto hpow
  have h2n0 :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 0) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mono_left
      inf_le_left
  refine ((hrem0.add ((tendsto_const_nhds (x := (1 : ℝ))).add h2n0)).congr' ?_).trans_eq
    (by simp)
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [hn_pos.ne']; ring

/-- First-order minimax optimality of `(CRE, DIM)`: `binaryMaxRisk (creDesign n) dimEstimator /
binaryMinimaxRisk n → 1` along even `n`. -/
theorem tendsto_binaryMaxRisk_cre_dim_div_minimax :
    Tendsto (fun n : ℕ ↦ binaryMaxRisk (creDesign n) dimEstimator / binaryMinimaxRisk n)
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 1) := by
  have h := tendsto_nat_mul_binaryMaxRisk_cre_dim.div
    (tendsto_nat_mul_binaryMinimaxRisk.mono_left inf_le_left) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- First-order minimax optimality of `(BRE, DIM)`: `binaryMaxRisk (breDesign n) dimEstimator /
binaryMinimaxRisk n → 1` along even `n`. -/
theorem tendsto_binaryMaxRisk_bre_dim_div_minimax :
    Tendsto (fun n : ℕ ↦ binaryMaxRisk (breDesign n) dimEstimator / binaryMinimaxRisk n)
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 1) := by
  have h := tendsto_nat_mul_binaryMaxRisk_bre_dim.div
    (tendsto_nat_mul_binaryMinimaxRisk.mono_left inf_le_left) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- First-order minimax optimality of `(BRE, cHT)`: `binaryMaxRisk (breDesign n) chtEstimator /
binaryMinimaxRisk n → 1`. -/
theorem tendsto_binaryMaxRisk_bre_cht_div_minimax :
    Tendsto (fun n : ℕ ↦ binaryMaxRisk (breDesign n) chtEstimator / binaryMinimaxRisk n)
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * binaryMaxRisk (breDesign n) chtEstimator) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (nat_mul_binaryMaxRisk_bre_cht hn).symm)
  have h := h1.div tendsto_nat_mul_binaryMinimaxRisk one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- Failure of first-order minimaxity for `(BRE, HT)`: `binaryMaxRisk (breDesign n) htEstimator /
binaryMinimaxRisk n → 4` (`main.tex`, line 263). -/
theorem tendsto_binaryMaxRisk_bre_ht_div_minimax :
    Tendsto (fun n : ℕ ↦ binaryMaxRisk (breDesign n) htEstimator / binaryMinimaxRisk n)
      atTop (𝓝 4) := by
  have h4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * binaryMaxRisk (breDesign n) htEstimator) atTop (𝓝 4) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (nat_mul_binaryMaxRisk_bre_ht hn).symm)
  have h := h4.div tendsto_nat_mul_binaryMinimaxRisk one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- Second-order excess risk of `(BRE, cHT)` over `binaryMinimaxRisk n`:
`n^{4/3} (R_max(BRE, cHT) - ρ_n^*) → C_A > 0` (`main.tex`, lines 58 and 263). -/
theorem second_order_gap_bre_cht :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (4 / 3 : ℝ) * (binaryMaxRisk (breDesign n) chtEstimator - binaryMinimaxRisk n))
      atTop (𝓝 airyMinimaxConst) := by
  have h0 :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) *
          (binaryMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ))))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo := (Asymptotics.isLittleO_iff.mp second_order_binaryMinimaxRisk_behavior) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlo
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbd := hN n ((le_max_left N 1).trans hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hbd
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    have hprod : (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-4 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, show (4 / 3 : ℝ) + -4 / 3 = 0 by norm_num, Real.rpow_zero]
    calc (n : ℝ) ^ (4 / 3 : ℝ) *
            |binaryMinimaxRisk n - (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ))|
        ≤ (n : ℝ) ^ (4 / 3 : ℝ) * ((ε / 2) * (n : ℝ) ^ (-4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hn_pos.le _)
      _ = ε / 2 := by rw [← mul_assoc, mul_comm ((n : ℝ) ^ (4 / 3 : ℝ)) (ε / 2), mul_assoc, hprod,
          mul_one]
      _ < ε := half_lt_self hε
  refine (((tendsto_const_nhds (x := airyMinimaxConst)).sub h0).congr' ?_).trans_eq
    (by simp)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_ne : (n : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [binaryMaxRisk_bre_cht hn]
  field_simp [hpow_ne]; ring

/-- Second-order excess risk of `(CRE, DIM)` over `binaryMinimaxRisk n`:
`n^{4/3} (R_max(CRE, DIM) - ρ_n^*) → C_A > 0` (`main.tex`, lines 58 and 263). -/
theorem second_order_gap_cre_dim :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (4 / 3 : ℝ) * (binaryMaxRisk (creDesign n) dimEstimator - binaryMinimaxRisk n))
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 airyMinimaxConst) := by
  have h1 :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)))
        atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
      rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num]
      exact tendsto_rpow_neg_atTop (by norm_num)
    refine squeeze_zero' ?_ ?_
      (by simpa [mul_zero] using (hpow.comp tendsto_natCast_atTop_atTop).const_mul 2)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : 0 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) this
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) ≤ 2 / (n : ℝ) ^ 2 := by
        rw [div_sub_div _ _ (by linarith) hn_pos.ne', one_mul, mul_one,
          div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      have hpow_eq : (n : ℝ) ^ (4 / 3 : ℝ) * (2 / (n : ℝ) ^ 2) = 2 * (n : ℝ) ^ (-2 / 3 : ℝ) := by
        have : (n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_natCast (n : ℝ) 2]
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
          congr 1; norm_num
        linarith [show (n : ℝ) ^ (4 / 3 : ℝ) * (2 / (n : ℝ) ^ 2) =
          2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hn_pos.le _)).trans_eq hpow_eq
  have hsum := (h1.mono_left (inf_le_left (b := principal {n : ℕ | Even n}))).add
    (second_order_gap_bre_cht.mono_left (inf_le_left (b := principal {n : ℕ | Even n})))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [(eventually_ge_atTop 2).filter_mono inf_le_left,
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hn ↦ hn)] with n hn2 hne
  rw [binaryMaxRisk_cre_dim hn2 hne, binaryMaxRisk_bre_cht (by omega : 1 ≤ n)]; ring

/-- Second-order excess risk of `(BRE, DIM)` over `binaryMinimaxRisk n`:
`n^{4/3} (R_max(BRE, DIM) - ρ_n^*) → C_A > 0` (`main.tex`, lines 58 and 263). -/
theorem second_order_gap_bre_dim :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (4 / 3 : ℝ) * (binaryMaxRisk (breDesign n) dimEstimator - binaryMinimaxRisk n))
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 airyMinimaxConst) := by
  have hp := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ))
    (atTop ⊓ principal {n : ℕ | Even n})).mul binaryMaxRisk_bre_dim_asymptotics
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-3 : ℤ))
      (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-5 / 3 : ℝ)) atTop (𝓝 0) := by
      rw [show (-5 / 3 : ℝ) = -(5 / 3) by norm_num]
      exact tendsto_rpow_neg_atTop (by norm_num)
    refine ((h1.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left).congr' ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [zpow_neg, zpow_ofNat, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have h0 := hp.trans_tendsto hpow
  have h2n :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * (2 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun x : ℝ ↦ 2 * x ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
      rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num]
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num)).const_mul 2
    refine (hpow2.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow_eq : (n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1; norm_num
    simp only [Function.comp_apply]
    rw [← hpow_eq]; ring
  have hdiff :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) *
          (binaryMaxRisk (breDesign n) dimEstimator - binaryMaxRisk (breDesign n) chtEstimator))
        (atTop ⊓ principal {n : ℕ | Even n}) (𝓝 0) := by
    have hsum := h0.add (h2n.mono_left inf_le_left)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
    rw [binaryMaxRisk_bre_cht hn]; ring
  have htot := hdiff.add (second_order_gap_bre_cht.mono_left inf_le_left)
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono inf_le_left] with n _
  ring

/-! ### Part 4: Count Invariance for `(BRE, Opt)` and Exact Worst-Case Characterizations -/

/-- Any two binary potential outcome tables with identical `(p, q, r)` counts share the same
`(BRE, Opt)` risk (`main.tex`, line 275). -/
theorem experimentRisk_bre_opt_eq_of_counts_eq {n : ℕ} (f : Fin (n + 1) → ℝ)
    {P₁ P₂ : PotentialOutcomes n} (hP₁ : IsBinaryOutcomes P₁) (hP₂ : IsBinaryOutcomes P₂)
    (hp : (Finset.univ.filter fun i : Fin n ↦ P₁ i = (1, 0)).card =
      (Finset.univ.filter fun i : Fin n ↦ P₂ i = (1, 0)).card)
    (hq : (Finset.univ.filter fun i : Fin n ↦ P₁ i = (0, 1)).card =
      (Finset.univ.filter fun i : Fin n ↦ P₂ i = (0, 1)).card)
    (hr : (Finset.univ.filter fun i : Fin n ↦ P₁ i = (0, 0) ∨ P₁ i = (1, 1)).card =
      (Finset.univ.filter fun i : Fin n ↦ P₂ i = (0, 0) ∨ P₂ i = (1, 1)).card) :
    experimentRisk (breDesign n) (optEstimator f) P₁ =
      experimentRisk (breDesign n) (optEstimator f) P₂ := by
  let s : ReducedPoint n := iteToReduced (binaryToIte P₁)
  rw [experimentRisk_bre_opt f hP₁ s (iteToReduced_binaryToIte_p P₁)
      (iteToReduced_binaryToIte_q P₁) (iteToReduced_binaryToIte_r hP₁),
    experimentRisk_bre_opt f hP₂ s ((iteToReduced_binaryToIte_p P₁).trans hp)
      ((iteToReduced_binaryToIte_q P₁).trans hq)
      ((iteToReduced_binaryToIte_r hP₁).trans hr)]

/-- Worst-case configuration characterization for `(BRE, HT)` (`main.tex`, lines 275 and 975):
binary `P` attains `4 / n` iff `P i = (1, 1)` for all `i`. -/
theorem experimentRisk_bre_ht_eq_binaryMaxRisk_iff {n : ℕ} (hn : 1 ≤ n)
    {P : PotentialOutcomes n} (hP : IsBinaryOutcomes P) :
    experimentRisk (breDesign n) htEstimator P = binaryMaxRisk (breDesign n) htEstimator ↔
      ∀ i : Fin n, P i = (1, 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [experimentRisk_bre_ht hn P, binaryMaxRisk_bre_ht hn]
  have hle : ∀ i : Fin n, ((P i).1 + (P i).2) ^ 2 ≤ 4 := fun i ↦ by
    rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> norm_num [h1, h2]
  have h4eq : 4 / (n : ℝ) = (1 / (n : ℝ) ^ 2) * ∑ _i : Fin n, (4 : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  rw [h4eq, mul_right_inj' (by positivity : (1 / (n : ℝ) ^ 2) ≠ 0),
    Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i]; norm_num⟩
  have hi := h i (Finset.mem_univ i)
  rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩
  · simp [h1, h2] at hi
  · simp [h1, h2] at hi
  · simp [h1, h2] at hi
  · exact Prod.ext h1 h2

/-- Worst-case configuration characterization for `(BRE, cHT)` (`main.tex`, lines 275 and 990):
binary `P` attains `1 / n` iff `P i = (1, 1) ∨ P i = (0, 0)` (equivalently `(P i).1 - (P i).2 = 0`)
for all `i`. -/
theorem experimentRisk_bre_cht_eq_binaryMaxRisk_iff {n : ℕ} (hn : 1 ≤ n)
    {P : PotentialOutcomes n} (hP : IsBinaryOutcomes P) :
    experimentRisk (breDesign n) chtEstimator P = binaryMaxRisk (breDesign n) chtEstimator ↔
      ∀ i : Fin n, (P i).1 - (P i).2 = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [experimentRisk_bre_cht hn P, binaryMaxRisk_bre_cht hn]
  have hle : ∀ i : Fin n, ((P i).1 + (P i).2 - 1) ^ 2 ≤ 1 := fun i ↦ by
    rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> norm_num [h1, h2]
  have h1eq : 1 / (n : ℝ) = (1 / (n : ℝ) ^ 2) * ∑ _i : Fin n, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  rw [h1eq, mul_right_inj' (by positivity : (1 / (n : ℝ) ^ 2) ≠ 0),
    Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2] at hi ⊢
  · have := h i
    rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2] at this ⊢

private lemma binary_finPopVar_eq {n : ℕ} (hn2 : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    finPopVar x = ((n : ℝ) / ((n : ℝ) - 1)) *
      (((∑ j : Fin n, x j) / (n : ℝ)) * (1 - (∑ j : Fin n, x j) / (n : ℝ))) := by
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let μ : ℝ := (∑ j : Fin n, x j) / (n : ℝ)
  have hsum : ∑ j : Fin n, x j = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn_pos.ne']
  have hsq : ∑ i : Fin n, x i ^ 2 = ∑ i : Fin n, x i :=
    Finset.sum_congr rfl fun i _ ↦ by rcases hx i with h | h <;> simp [h]
  have hid : ∑ i : Fin n, (x i - μ) ^ 2 = (∑ i : Fin n, x i ^ 2) - (n : ℝ) * μ ^ 2 := by
    simp_rw [show ∀ i : Fin n, (x i - μ) ^ 2 = x i ^ 2 - 2 * μ * x i + μ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hsum]
    ring
  rw [finPopVar_def, show (∑ j : Fin n, x j) / (n : ℝ) = μ from rfl, hid, hsq, hsum]
  field_simp [hn1_pos.ne']

private lemma binary_mean_half_iff_card {n : ℕ} (hne : Even n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1)
    (hpos : 0 < n) :
    (∑ i : Fin n, x i) / (n : ℝ) = 1 / 2 ↔
      (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = n / 2 := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hpos
  have hsum : ∑ i : Fin n, x i = ((Finset.univ.filter fun i : Fin n ↦ x i = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hx i with h | h <;> simp [h]
  rw [hsum, div_eq_iff hn_pos.ne']
  rcases hne with ⟨k, rfl⟩
  have hhalf : (k + k) / 2 = k := by omega
  constructor
  · intro heq
    have hnat : ((Finset.univ.filter fun i : Fin (k + k) ↦ x i = 1).card : ℝ) = k := by
      push_cast at heq; linarith
    rw [hhalf]
    exact_mod_cast hnat
  · intro hc
    rw [hhalf] at hc
    rw [hc]; push_cast; ring

private lemma two_pow_one_sub_lt_mul_binom {n : ℕ} (hn3 : 3 ≤ n) :
    (2 : ℝ) ^ (1 - (n : ℤ)) < (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2) := by
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hterm : (2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ≤ binomialInverseMoment n := by
    rw [binomialInverseMoment_def]
    simpa [Nat.choose_one_right] using
      Finset.single_le_sum (f := fun k ↦ (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / (k : ℝ))
        (fun _ _ ↦ by positivity) (show 1 ∈ Finset.Ioo 0 n by simp only [Finset.mem_Ioo]; omega)
  have hquad : 2 * (2 * (n : ℝ) - 2) < (n : ℝ) ^ 2 := by
    have : 0 < ((n : ℝ) - 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have htwo_eq : (2 : ℝ) ^ (1 - (n : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) * 2 := by
    rw [sub_eq_neg_add, zpow_add₀ (by norm_num), zpow_one]
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ) - 2), htwo_eq]
  have h1 := mul_lt_mul_of_pos_left hquad (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)))
  have h2 := mul_le_mul_of_nonneg_left hterm (by linarith : (0 : ℝ) ≤ (n : ℝ))
  nlinarith [show (2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ 2 = (n : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ))
    by ring]

private lemma binary_worstCase_from_moments {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    {P : PotentialOutcomes n} (hP : IsBinaryOutcomes P)
    (hsate : sate P = 0)
    (hmean_sum : (∑ i : Fin n, (P i).1) / (n : ℝ) + (∑ i : Fin n, (P i).2) / (n : ℝ) = 1)
    (hvar : itePopVar P = 0) :
    (∀ i : Fin n, P i = (1, 1) ∨ P i = (0, 0)) ∧
      (Finset.univ.filter fun i : Fin n ↦ P i = (1, 1)).card = n / 2 := by
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiff_mean : (∑ i : Fin n, (P i).1) / (n : ℝ) - (∑ i : Fin n, (P i).2) / (n : ℝ) = 0 := by
    rw [← hsate, sate_def, Finset.sum_sub_distrib, sub_div]
  have hmu1 : (∑ i : Fin n, (P i).1) / (n : ℝ) = 1 / 2 := by linarith
  have hsum_sq0 : ∑ i : Fin n, ((P i).1 - (P i).2 - 0) ^ 2 = 0 := by
    rw [itePopVar_def, finPopVar_def, ← sate_def, hsate, div_eq_zero_iff] at hvar
    simpa using hvar.resolve_right hn1_pos.ne'
  have hpt : ∀ i : Fin n, (P i).1 - (P i).2 = 0 := fun i ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_sq0 i
      (Finset.mem_univ i)
    simpa using sq_eq_zero_iff.mp h1
  have hdiag : ∀ i : Fin n, P i = (1, 1) ∨ P i = (0, 0) := fun i ↦ by
    have hi := hpt i
    rcases (isBinaryOutcomes_iff P).mp hP i with ⟨h1 | h1, h2 | h2⟩
    · right; exact Prod.ext h1 h2
    · exfalso; simp [h1, h2] at hi
    · exfalso; simp [h1, h2] at hi
    · left; exact Prod.ext h1 h2
  have hcard : (Finset.univ.filter fun i : Fin n ↦ P i = (1, 1)).card = n / 2 := by
    have hc1 := (binary_mean_half_iff_card hne (fun i ↦ (P i).1)
      (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.1) (by omega)).mp hmu1
    convert hc1 using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdiag i with h | h <;> simp [h]
  exact ⟨hdiag, hcard⟩

/-- Any binary table with `P i ∈ {(1, 1), (0, 0)}` for all `i` has zero `sate P` (`main.tex`,
line 275). -/
theorem sate_eq_zero_of_diag_pairs {n : ℕ} {P : PotentialOutcomes n}
    (hdiag : ∀ i : Fin n, P i = (1, 1) ∨ P i = (0, 0)) : sate P = 0 := by
  rw [sate_def]
  have h0 : ∀ i : Fin n, (P i).1 - (P i).2 = 0 := fun i ↦ by
    rcases hdiag i with h | h <;> simp [h]
  simp [h0]

/-- Exact worst-case characterization for `(CRE, DIM)` with even `n ≥ 2` (`main.tex`, lines 275
and 944): `P` attains `1 / (n - 1)` iff `P` takes values in `{(1, 1), (0, 0)}` with `n / 2`
units of each type (which in particular has `sate P = 0`). -/
theorem experimentRisk_cre_dim_eq_binaryMaxRisk_iff {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n)
    {P : PotentialOutcomes n} (hP : IsBinaryOutcomes P) :
    experimentRisk (creDesign n) dimEstimator P = binaryMaxRisk (creDesign n) dimEstimator ↔
      (∀ i : Fin n, P i = (1, 1) ∨ P i = (0, 0)) ∧
        (Finset.univ.filter fun i : Fin n ↦ P i = (1, 1)).card = n / 2 := by
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let μ₁ : ℝ := (∑ j : Fin n, (P j).1) / (n : ℝ)
  let μ₀ : ℝ := (∑ j : Fin n, (P j).2) / (n : ℝ)
  have htau : sate P = μ₁ - μ₀ := by
    rw [sate_def]; simp only [μ₁, μ₀, Finset.sum_sub_distrib, sub_div]
  have hS12 : treatedPopVar P + controlPopVar P =
      ((n : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - sate P ^ 2 - (μ₁ + μ₀ - 1) ^ 2) := by
    rw [treatedPopVar_def, controlPopVar_def,
      binary_finPopVar_eq hn2 _ (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.1),
      binary_finPopVar_eq hn2 _ (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.2)]
    change ((n : ℝ) / ((n : ℝ) - 1)) * (μ₁ * (1 - μ₁)) +
        ((n : ℝ) / ((n : ℝ) - 1)) * (μ₀ * (1 - μ₀)) = _
    rw [htau]
    field_simp [hn1_pos.ne']; ring
  have hgap :
      binaryMaxRisk (creDesign n) dimEstimator - experimentRisk (creDesign n) dimEstimator P =
        (1 / ((n : ℝ) - 1)) * (sate P ^ 2 + (μ₁ + μ₀ - 1) ^ 2) +
          (1 / (n : ℝ)) * itePopVar P := by
    rw [binaryMaxRisk_cre_dim hn2 hne, experimentRisk_cre_dim hn2 hne P, hS12]
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hStau_nn : 0 ≤ itePopVar P := by
    rw [itePopVar_def, finPopVar_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn1_pos.le
  constructor
  · intro heq
    have hzero : (1 / ((n : ℝ) - 1)) * (sate P ^ 2 + (μ₁ + μ₀ - 1) ^ 2) +
        (1 / (n : ℝ)) * itePopVar P = 0 := by linarith [hgap]
    have hc1 : 0 < 1 / ((n : ℝ) - 1) := div_pos zero_lt_one hn1_pos
    have hc2 : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
    have ht1 : 0 ≤ 1 / ((n : ℝ) - 1) * (sate P ^ 2 + (μ₁ + μ₀ - 1) ^ 2) := by positivity
    have ht2 : 0 ≤ 1 / (n : ℝ) * itePopVar P := by positivity
    have hmul1 : 1 / ((n : ℝ) - 1) * (sate P ^ 2 + (μ₁ + μ₀ - 1) ^ 2) = 0 := by linarith
    have hmul2 : 1 / (n : ℝ) * itePopVar P = 0 := by linarith
    have h1 : sate P ^ 2 + (μ₁ + μ₀ - 1) ^ 2 = 0 := (mul_eq_zero.mp hmul1).resolve_left hc1.ne'
    have hs : sate P = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (μ₁ + μ₀ - 1)])
    have h2 : (μ₁ + μ₀ - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (sate P), sq_nonneg (μ₁ + μ₀ - 1)]
    have hm : μ₁ + μ₀ = 1 := by linarith [sq_eq_zero_iff.mp h2]
    have hv : itePopVar P = 0 := (mul_eq_zero.mp hmul2).resolve_left hc2.ne'
    exact binary_worstCase_from_moments hn2 hne hP hs hm hv
  · rintro ⟨hdiag, hcard⟩
    have hs : sate P = 0 := sate_eq_zero_of_diag_pairs hdiag
    have hv : itePopVar P = 0 := by
      have h0 : ∀ i : Fin n, (P i).1 - (P i).2 = 0 := fun i ↦ by
        rcases hdiag i with h | h <;> simp [h]
      simp [itePopVar_def, h0]
    have hcard1 : (Finset.univ.filter fun i : Fin n ↦ (P i).1 = 1).card = n / 2 := by
      convert hcard using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdiag i with h | h <;> simp [h]
    have hmu1 : μ₁ = 1 / 2 :=
      (binary_mean_half_iff_card hne (fun i ↦ (P i).1)
        (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.1) (by omega)).mpr hcard1
    have hmu0 : μ₀ = 1 / 2 := by
      have : μ₁ - μ₀ = 0 := htau.symm.trans hs
      linarith
    have hzero : binaryMaxRisk (creDesign n) dimEstimator -
        experimentRisk (creDesign n) dimEstimator P = 0 := by
      rw [hgap, hs, hv, hmu1, hmu0]; norm_num
    linarith

/-- Exact worst-case characterization for `(BRE, DIM)` with even `n ≥ 4` (`main.tex`, lines 275
and 963): `P` attains `n a_n / (2n - 2)` iff `P` takes values in `{(1, 1), (0, 0)}` with `n / 2`
units of each type (which in particular has `sate P = 0`). -/
theorem experimentRisk_bre_dim_eq_binaryMaxRisk_iff {n : ℕ} (hn4 : 4 ≤ n) (hne : Even n)
    {P : PotentialOutcomes n} (hP : IsBinaryOutcomes P) :
    experimentRisk (breDesign n) dimEstimator P = binaryMaxRisk (breDesign n) dimEstimator ↔
      (∀ i : Fin n, P i = (1, 1) ∨ P i = (0, 0)) ∧
        (Finset.univ.filter fun i : Fin n ↦ P i = (1, 1)).card = n / 2 := by
  have hn2 : 2 ≤ n := by omega
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let K : ℝ := (n : ℝ) * binomialInverseMoment n / (2 * (n : ℝ) - 2)
  let μ₁ : ℝ := (∑ j : Fin n, (P j).1) / (n : ℝ)
  let μ₀ : ℝ := (∑ j : Fin n, (P j).2) / (n : ℝ)
  have htau : sate P = μ₁ - μ₀ := by
    rw [sate_def]; simp only [μ₁, μ₀, Finset.sum_sub_distrib, sub_div]
  have hS12 : treatedPopVar P + controlPopVar P =
      ((n : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - sate P ^ 2 - (μ₁ + μ₀ - 1) ^ 2) := by
    rw [treatedPopVar_def, controlPopVar_def,
      binary_finPopVar_eq hn2 _ (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.1),
      binary_finPopVar_eq hn2 _ (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.2)]
    change ((n : ℝ) / ((n : ℝ) - 1)) * (μ₁ * (1 - μ₁)) +
        ((n : ℝ) / ((n : ℝ) - 1)) * (μ₀ * (1 - μ₀)) = _
    rw [htau]
    field_simp [hn1_pos.ne']; ring
  have hgap :
      binaryMaxRisk (breDesign n) dimEstimator - experimentRisk (breDesign n) dimEstimator P =
        K * (μ₁ + μ₀ - 1) ^ 2 +
          ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
          (K - (2 : ℝ) ^ (1 - (n : ℤ))) * sate P ^ 2 := by
    rw [binaryMaxRisk_bre_dim_exact hn2 hne, experimentRisk_bre_dim hn2 P, hS12]
    change K - (binomialInverseMoment n *
        ((n : ℝ) / (2 * ((n : ℝ) - 1)) * (1 - sate P ^ 2 - (μ₁ + μ₀ - 1) ^ 2)) -
        ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
        (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2) = _
    have hK_eq : binomialInverseMoment n * ((n : ℝ) / (2 * ((n : ℝ) - 1))) = K := by
      dsimp only [K]; field_simp [hn1_pos.ne', show 2 * (n : ℝ) - 2 ≠ 0 by linarith]
    calc K - (binomialInverseMoment n *
            ((n : ℝ) / (2 * ((n : ℝ) - 1)) * (1 - sate P ^ 2 - (μ₁ + μ₀ - 1) ^ 2)) -
            ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
            (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2)
        = K - (K * (1 - sate P ^ 2 - (μ₁ + μ₀ - 1) ^ 2) -
            ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
            (2 : ℝ) ^ (1 - (n : ℤ)) * sate P ^ 2) := by rw [← mul_assoc, hK_eq]
      _ = _ := by ring
  have hK_gt : (2 : ℝ) ^ (1 - (n : ℤ)) < K := two_pow_one_sub_lt_mul_binom (by omega)
  have hK_pos : 0 < K := lt_of_le_of_lt (by positivity) hK_gt
  have h12_pos : 0 < (1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ) := by
    have hlt : (2 : ℝ) ^ (1 - (n : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    exact div_pos (sub_pos.mpr hlt) hn_pos
  have hStau_nn : 0 ≤ itePopVar P := by
    rw [itePopVar_def, finPopVar_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn1_pos.le
  constructor
  · intro heq
    have hzero : K * (μ₁ + μ₀ - 1) ^ 2 +
        ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P +
        (K - (2 : ℝ) ^ (1 - (n : ℤ))) * sate P ^ 2 = 0 := by linarith [hgap]
    have hdiff_pos : 0 < K - (2 : ℝ) ^ (1 - (n : ℤ)) := sub_pos.mpr hK_gt
    have ht1 : 0 ≤ K * (μ₁ + μ₀ - 1) ^ 2 := by positivity
    have ht2 : 0 ≤ ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P := by positivity
    have ht3 : 0 ≤ (K - (2 : ℝ) ^ (1 - (n : ℤ))) * sate P ^ 2 := by positivity
    have hmul1 : K * (μ₁ + μ₀ - 1) ^ 2 = 0 := by linarith
    have hmul2 : ((1 - (2 : ℝ) ^ (1 - (n : ℤ))) / (n : ℝ)) * itePopVar P = 0 := by linarith
    have hmul3 : (K - (2 : ℝ) ^ (1 - (n : ℤ))) * sate P ^ 2 = 0 := by linarith
    have hs : sate P = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul3).resolve_left hdiff_pos.ne')
    have hm : μ₁ + μ₀ = 1 := by
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul1).resolve_left hK_pos.ne')]
    have hv : itePopVar P = 0 := (mul_eq_zero.mp hmul2).resolve_left h12_pos.ne'
    exact binary_worstCase_from_moments hn2 hne hP hs hm hv
  · rintro ⟨hdiag, hcard⟩
    have hs : sate P = 0 := sate_eq_zero_of_diag_pairs hdiag
    have hv : itePopVar P = 0 := by
      have h0 : ∀ i : Fin n, (P i).1 - (P i).2 = 0 := fun i ↦ by
        rcases hdiag i with h | h <;> simp [h]
      simp [itePopVar_def, h0]
    have hcard1 : (Finset.univ.filter fun i : Fin n ↦ (P i).1 = 1).card = n / 2 := by
      convert hcard using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdiag i with h | h <;> simp [h]
    have hmu1 : μ₁ = 1 / 2 :=
      (binary_mean_half_iff_card hne (fun i ↦ (P i).1)
        (fun i ↦ (isBinaryOutcomes_iff P).mp hP i |>.1) (by omega)).mpr hcard1
    have hmu0 : μ₀ = 1 / 2 := by
      have : μ₁ - μ₀ = 0 := htau.symm.trans hs
      linarith
    have hzero : binaryMaxRisk (breDesign n) dimEstimator -
        experimentRisk (breDesign n) dimEstimator P = 0 := by
      rw [hgap, hs, hv, hmu1, hmu0]; norm_num
    linarith

/-- Explicit counterexample at `n = 2` showing that for `(BRE, DIM)` the worst-case uniqueness
and zero-SATE claim in `main.tex` line 275 fails at `n = 2` (it holds for all even `n ≥ 4`):
`P₁ := fun _ ↦ (1, 0)` achieves `binaryMaxRisk (breDesign 2) dimEstimator = 1/2` while having
`sate P₁ = 1 ≠ 0` and zero `(1, 1)` units. -/
theorem bre_dim_worstCase_two_counterexample :
    let P₁ : PotentialOutcomes 2 := fun _ ↦ (1, 0)
    IsBinaryOutcomes P₁ ∧
      experimentRisk (breDesign 2) dimEstimator P₁ = binaryMaxRisk (breDesign 2) dimEstimator ∧
      sate P₁ = 1 ∧
      (Finset.univ.filter fun i : Fin 2 ↦ P₁ i = (1, 1)).card = 0 := by
  intro P₁
  have hbin : IsBinaryOutcomes P₁ := (isBinaryOutcomes_iff P₁).mpr fun _ ↦ ⟨Or.inr rfl, Or.inl rfl⟩
  have hsate : sate P₁ = 1 := by simp [P₁]
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦ P₁ i = (1, 1)).card = 0 := by
    simp [P₁]
  have ha2 : binomialInverseMoment 2 = 1 / 2 := by
    rw [binomialInverseMoment_def, show Finset.Ioo 0 2 = {1} by ext k; simp; omega,
      Finset.sum_singleton]
    norm_num
  have hmax : binaryMaxRisk (breDesign 2) dimEstimator = 1 / 2 := by
    rw [binaryMaxRisk_bre_dim_exact le_rfl (by decide : Even 2), ha2]; norm_num
  have hrisk : experimentRisk (breDesign 2) dimEstimator P₁ = 1 / 2 := by
    rw [experimentRisk_bre_dim le_rfl P₁, hsate]
    have h1 : treatedPopVar P₁ = 0 := by simp [P₁, treatedPopVar_def]
    have h0 : controlPopVar P₁ = 0 := by simp [P₁, controlPopVar_def]
    have ht : itePopVar P₁ = 0 := by simp [P₁, itePopVar_def]
    rw [h1, h0, ht]; norm_num
  exact ⟨hbin, hrisk.trans hmax.symm, hsate, hcard⟩

end Papers.arxiv_2608_13822
