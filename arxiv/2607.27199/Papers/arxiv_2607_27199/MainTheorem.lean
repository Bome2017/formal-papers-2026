module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haowei Lin, Shanda Li, "Settling the
   Optimal Exponent Relating Sumsets and Difference Sets", arXiv:2607.27199,
   https://arxiv.org/abs/2607.27199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumDiffExponent
public import Papers.arxiv_2607_27199.CRTConstruction
public import Papers.arxiv_2607_27199.CarryAutomaton

/-!
# Optimal Universal Sum–Difference Exponent

Formalizes the classical sum–difference inequalities, the Section 2.6 parameter estimates (`α`
and `β`), the main lower bound `C(A_K) > 2K / (K + 3)` for positive even `K`, the optimality of
the universal exponent `2` over both `ℤ` and arbitrary additive commutative groups, and the
supremum and non-attainment corollaries from Haowei Lin and Shanda Li, *Settling the Optimal
Exponent Relating Sumsets and Difference Sets* (`main.tex`,
lines 130–186, 529–618, and 736–747).

## Main declarations

* `Additive.SumDiff.classical_sum_diff_ineq`, `Additive.SumDiff.addSubExponent_le_two_int`,
  `Additive.SumDiff.addSubExponent_lt_two_int`: classical Ruzsa sum–difference inequalities and the
  strict torsion-free upper bound `addSubExponent A < 2` on finite integer sets with `2 ≤ #A`.
* `Additive.SumDiff.alphaParam`, `Additive.SumDiff.betaParam`, `Additive.SumDiff.alphaParam_def`,
  `Additive.SumDiff.betaParam_def`, `Additive.SumDiff.alphaParam_eq_two_zpow`,
  `Additive.SumDiff.alphaParam_pos`, `Additive.SumDiff.alphaParam_lt_half`,
  `Additive.SumDiff.betaParam_pos`, `Additive.SumDiff.betaParam_lt_two_zpow`: the small parameters
  `α = (ρ - 1) * 6 ^ d / n` and `β = t_d / n`, their positivity, and exponential upper bounds.
* `Additive.SumDiff.card_witnessSet_real`, `Additive.SumDiff.qOuter_lt_addConst_witnessSet`,
  `Additive.SumDiff.subConst_witnessSet_lt_five_mul_sub_two`,
  `Additive.SumDiff.subConst_witnessSet_lt_five_mul`,
  `Additive.SumDiff.subConst_witnessSet_lt`: real cardinality of `witnessSet K` and the bounds
  `Q < σ[witnessSet K]` and `δ[witnessSet K] < 5 * s - 2 < 5 * s < 8 * s`.
* `Additive.SumDiff.addSubExponent_witnessSet_gt`,
  `Additive.SumDiff.forall_addConst_le_subConst_rpow_iff`,
  `Additive.SumDiff.isLeast_universal_sumDiffExponent_int`,
  `Additive.SumDiff.sInf_universal_sumDiffExponent_int`,
  `Additive.SumDiff.isLeast_universal_sumDiffExponent`,
  `Additive.SumDiff.sInf_universal_sumDiffExponent`: main exponent lower bound `2K / (K + 3)` and
  characterization of `2` as the least universal sum–difference exponent.
* `Additive.SumDiff.tendsto_addSubExponent_witnessSet`,
  `Additive.SumDiff.isLUB_addSubExponent_int`, `Additive.SumDiff.sSup_addSubExponent_int`,
  `Additive.SumDiff.not_exists_attaining_supremum_int`,
  `Additive.SumDiff.witnessSet_two_sanity`: convergence to `2`, supremum `2` without attainment,
  and the `K = 2` witness sanity check.

## Source correspondence

* `main.tex` (Sections 1, 2.6, and 4, lines 130–186, 529–618,
  736–747):
  * `\label{eq:classical-sum-difference}`: `Additive.SumDiff.classical_sum_diff_ineq`.
  * `\label{eq:upper-bound}`: `Additive.SumDiff.addSubExponent_le_two_int`,
    `Additive.SumDiff.addSubExponent_lt_two_int`.
  * `\label{eq:alpha}`: `Additive.SumDiff.alphaParam`, `Additive.SumDiff.alphaParam_def`,
    `Additive.SumDiff.alphaParam_eq_two_zpow`, `Additive.SumDiff.alphaParam_pos`,
    `Additive.SumDiff.alphaParam_lt_half`.
  * `\label{eq:beta}`: `Additive.SumDiff.betaParam`, `Additive.SumDiff.betaParam_def`,
    `Additive.SumDiff.betaParam_pos`, `Additive.SumDiff.betaParam_lt_two_zpow`.
  * Section 2.6 estimates: `Additive.SumDiff.card_witnessSet_real`,
    `Additive.SumDiff.qOuter_lt_addConst_witnessSet`,
    `Additive.SumDiff.subConst_witnessSet_lt_five_mul_sub_two`,
    `Additive.SumDiff.subConst_witnessSet_lt_five_mul`,
    `Additive.SumDiff.subConst_witnessSet_lt`.
  * `\label{thm:main}`: `Additive.SumDiff.addSubExponent_witnessSet_gt`,
    `Additive.SumDiff.forall_addConst_le_subConst_rpow_iff`,
    `Additive.SumDiff.isLeast_universal_sumDiffExponent_int`,
    `Additive.SumDiff.sInf_universal_sumDiffExponent_int`,
    `Additive.SumDiff.isLeast_universal_sumDiffExponent`,
    `Additive.SumDiff.sInf_universal_sumDiffExponent`.
  * `\label{cor:supremum}`: `Additive.SumDiff.tendsto_addSubExponent_witnessSet`,
    `Additive.SumDiff.isLUB_addSubExponent_int`, `Additive.SumDiff.sSup_addSubExponent_int`,
    `Additive.SumDiff.not_exists_attaining_supremum_int`,
    `Additive.SumDiff.witnessSet_two_sanity`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Additive.SumDiff

/-! ### Classical sum–difference inequalities and integer upper bound -/

/-- The classical sum–difference inequalities `σ[A] ^ (1 / 2) ≤ δ[A] ≤ σ[A] ^ 2` for any finite
subset `A` of an additive commutative group. -/
theorem classical_sum_diff_ineq {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (σ[A] : ℝ) ^ (1 / 2 : ℝ) ≤ (δ[A] : ℝ) ∧ (δ[A] : ℝ) ≤ (σ[A] : ℝ) ^ (2 : ℝ) :=
  ⟨Finset.rpow_half_le_subConst A, Finset.subConst_le_rpow_two A⟩

/-- Non-strict upper bound `addSubExponent A ≤ 2` for finite integer sets `A` with `2 ≤ #A`. -/
theorem addSubExponent_le_two_int (A : Finset ℤ) (hA : 2 ≤ #A) : A.addSubExponent ≤ 2 :=
  Finset.addSubExponent_le_two_of_isAddTorsionFree hA

/-- Strict upper bound `addSubExponent A < 2` for finite integer sets `A` with `2 ≤ #A`
(used in `\label{cor:supremum}`). -/
theorem addSubExponent_lt_two_int (A : Finset ℤ) (hA : 2 ≤ #A) : A.addSubExponent < 2 :=
  Finset.addSubExponent_lt_two_of_isAddTorsionFree hA

/-! ### Section 2.6 small parameters (`α` and `β`) and witness bounds -/

/-- The small error parameter `α = (ρ - 1) * 6 ^ d / n` in the cardinality of `witnessSet K`. -/
noncomputable def alphaParam (K : ℕ) : ℝ :=
  ((rhoParam K - 1 : ℕ) : ℝ) * (6 : ℝ) ^ (dParam K) / (nParam K : ℝ)

/-- Definitional unfolding of `Additive.SumDiff.alphaParam`. -/
theorem alphaParam_def (K : ℕ) :
    alphaParam K = ((rhoParam K - 1 : ℕ) : ℝ) * (6 : ℝ) ^ (dParam K) / (nParam K : ℝ) :=
  rfl

/-- The small error parameter `β = t_d / n` bounding the inner difference-set density. -/
noncomputable def betaParam (K : ℕ) : ℝ :=
  (gadgetDiffCount (dParam K) : ℝ) / (nParam K : ℝ)

/-- Definitional unfolding of `Additive.SumDiff.betaParam`. -/
theorem betaParam_def (K : ℕ) :
    betaParam K = (gadgetDiffCount (dParam K) : ℝ) / (nParam K : ℝ) :=
  rfl

/-- Exact power-of-two formula `alphaParam K = 2 ^ (-(21 * K + 43))` for positive `K`. -/
theorem alphaParam_eq_two_zpow {K : ℕ} (hK : 0 < K) :
    alphaParam K = (2 : ℝ) ^ (-(21 * (K : ℤ) + 43)) := by
  have hrho : rhoParam K - 1 = 2 ^ (K + 1) := by
    rw [rhoParam_eq hK, sParam_def]
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  rw [alphaParam_def, hrho, nParam_def, gadgetMod_def]
  have hn_eq : ((12 ^ dParam K : ℕ) : ℝ) = (2 : ℝ) ^ (dParam K) * (6 : ℝ) ^ (dParam K) := by
    push_cast
    rw [← mul_pow]
    norm_num
  have hsix_ne : (6 : ℝ) ^ (dParam K) ≠ 0 := by positivity
  rw [hn_eq]
  push_cast
  have hcancel : (2 : ℝ) ^ (K + 1) * (6 : ℝ) ^ (dParam K) /
      ((2 : ℝ) ^ (dParam K) * (6 : ℝ) ^ (dParam K)) =
      (2 : ℝ) ^ (K + 1) / (2 : ℝ) ^ (dParam K) := by
    field_simp [hsix_ne]
  rw [hcancel, ← zpow_natCast (2 : ℝ) (K + 1), ← zpow_natCast (2 : ℝ) (dParam K),
    ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  rw [dParam_def]
  push_cast
  ring

/-- For every positive `K`, `alphaParam K` is strictly positive. -/
theorem alphaParam_pos {K : ℕ} (hK : 0 < K) : 0 < alphaParam K := by
  rw [alphaParam_eq_two_zpow hK]
  positivity

/-- For every positive `K`, `alphaParam K < 1 / 2`. -/
theorem alphaParam_lt_half {K : ℕ} (hK : 0 < K) : alphaParam K < 1 / 2 := by
  rw [alphaParam_eq_two_zpow hK]
  have hexp : -(21 * (K : ℤ) + 43) < (-1 : ℤ) := by omega
  have hpow : (2 : ℝ) ^ (-(21 * (K : ℤ) + 43)) < (2 : ℝ) ^ (-1 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) hexp
  rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hpow

/-- For every `K : ℕ`, `betaParam K` is strictly positive. -/
theorem betaParam_pos (K : ℕ) : 0 < betaParam K := by
  rw [betaParam_def]
  have hmem : (0 : ℤ) ∈ gadgetSet (dParam K) - gadgetSet (dParam K) := by
    simpa only [sub_self] using
      Finset.sub_mem_sub (zero_mem_gadgetSet (dParam K)) (zero_mem_gadgetSet (dParam K))
  have ht_pos : 0 < gadgetDiffCount (dParam K) := by
    rw [gadgetDiffCount_def]
    exact Finset.card_pos.mpr ⟨((0 : ℤ) : ZMod (gadgetMod (dParam K))),
      Finset.mem_image_of_mem _ hmem⟩
  have hn_pos : 0 < nParam K := nParam_pos K
  positivity

/-- Exponential upper bound `betaParam K < 2 ^ (-(K + 2))`. -/
theorem betaParam_lt_two_zpow (K : ℕ) : betaParam K < (2 : ℝ) ^ (-(K + 2 : ℤ)) := by
  rw [betaParam_def, nParam_def, gadgetMod_def]
  have hd_pos : 1 ≤ dParam K := dParam_pos K
  have ht_lt : (gadgetDiffCount (dParam K) : ℝ) < lambdaRoot ^ (dParam K) :=
    gadgetDiffCount_lt_lambdaRoot_pow hd_pos
  have hn_pos : (0 : ℝ) < ((12 ^ dParam K : ℕ) : ℝ) := by positivity
  have hstep1 : (gadgetDiffCount (dParam K) : ℝ) / ((12 ^ dParam K : ℕ) : ℝ) <
      (lambdaRoot / 12) ^ (dParam K) := by
    calc
      (gadgetDiffCount (dParam K) : ℝ) / ((12 ^ dParam K : ℕ) : ℝ)
        < lambdaRoot ^ (dParam K) / ((12 ^ dParam K : ℕ) : ℝ) :=
          div_lt_div_of_pos_right ht_lt hn_pos
      _ = (lambdaRoot / 12) ^ (dParam K) := by
          push_cast
          rw [div_pow]
  have hlam_nonneg : 0 ≤ lambdaRoot / 12 := div_nonneg lambdaRoot_pos.le (by norm_num)
  have hstep2 : (lambdaRoot / 12) ^ (dParam K) < (31 / 32 : ℝ) ^ (dParam K) :=
    pow_lt_pow_left₀ lambdaRoot_div_twelve_lt hlam_nonneg (by omega)
  have hstep3 : (31 / 32 : ℝ) ^ (dParam K) < (2 : ℝ) ^ (-(K + 2 : ℤ)) := by
    rw [dParam_def, pow_mul]
    have hpow22_nonneg : 0 ≤ (31 / 32 : ℝ) ^ 22 := by positivity
    have hpow_lt : ((31 / 32 : ℝ) ^ 22) ^ (K + 2) < (1 / 2 : ℝ) ^ (K + 2) :=
      pow_lt_pow_left₀ thirtyone_div_thirtytwo_pow_22_lt_half hpow22_nonneg (by omega)
    have hhalf : (1 / 2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ (-(K + 2 : ℤ)) := by
      rw [one_div, inv_pow, ← zpow_natCast (2 : ℝ) (K + 2), ← zpow_neg]
      norm_cast
    exact hhalf ▸ hpow_lt
  exact hstep1.trans (hstep2.trans hstep3)

/-- Real cardinality formula `#(witnessSet K) = 2 * n * (1 + α)` for positive even `K`. -/
theorem card_witnessSet_real {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (#(witnessSet K) : ℝ) = 2 * (nParam K : ℝ) * (1 + alphaParam K) := by
  have hn_ne : (nParam K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nParam_pos K).ne'
  rw [card_witnessSet_eq hKpos hKeven, alphaParam_def]
  push_cast
  field_simp [hn_ne]

/-- Lower bound `Q < σ[witnessSet K]` on the doubling constant of `witnessSet K` for positive
even `K`. -/
theorem qOuter_lt_addConst_witnessSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (qOuter K : ℝ) < (σ[witnessSet K] : ℝ) := by
  have hlift : 3 * #((rSet K + rSet K).image ((↑) : ℤ → ZMod (qParam K))) ≤
      #(witnessSet K + witnessSet K) := by
    rw [witnessSet_def]
    exact three_mul_card_zmod_add_le_card_add (qParam K) (rSet K) fun _ hx ↦ rSet_bounds hx
  rw [card_zmod_add_rSet hKpos hKeven, qParam_def] at hlift
  have hlift_r : 3 * ((qOuter K : ℝ) * (nParam K : ℝ)) ≤
      (#(witnessSet K + witnessSet K) : ℝ) := by
    exact_mod_cast hlift
  rw [← mul_assoc] at hlift_r
  have hcard_pos : (0 : ℝ) < (#(witnessSet K) : ℝ) := by
    have h2 := two_le_card_witnessSet hKpos hKeven
    exact_mod_cast (by omega : 0 < #(witnessSet K))
  have hσ_ge : 3 * (qOuter K : ℝ) / (2 * (1 + alphaParam K)) ≤ (σ[witnessSet K] : ℝ) := by
    rw [Finset.cast_addConst, le_div_iff₀ hcard_pos, card_witnessSet_real hKpos hKeven]
    have halpha_pos : 0 < 1 + alphaParam K := by linarith [alphaParam_pos hKpos]
    have hn_pos : (0 : ℝ) < (nParam K : ℝ) := Nat.cast_pos.mpr (nParam_pos K)
    have hden_ne : 2 * (1 + alphaParam K) ≠ 0 := by positivity
    calc
      3 * (qOuter K : ℝ) / (2 * (1 + alphaParam K)) * (2 * (nParam K : ℝ) * (1 + alphaParam K))
        = 3 * (qOuter K : ℝ) * (nParam K : ℝ) := by
          field_simp [hden_ne]
      _ ≤ (#(witnessSet K + witnessSet K) : ℝ) := hlift_r
  have hQ_pos : (0 : ℝ) < (qOuter K : ℝ) := Nat.cast_pos.mpr (qOuter_pos K)
  have halpha_lt : 2 * (1 + alphaParam K) < 3 := by linarith [alphaParam_lt_half hKpos]
  have halpha_pos : 0 < 2 * (1 + alphaParam K) := by linarith [alphaParam_pos hKpos]
  have hlt : (qOuter K : ℝ) < 3 * (qOuter K : ℝ) / (2 * (1 + alphaParam K)) := by
    rw [lt_div_iff₀ halpha_pos]
    nlinarith
  exact hlt.trans_le hσ_ge

/-- Tight upper bound `δ[witnessSet K] < 5 * s - 2` for positive even `K`. -/
theorem subConst_witnessSet_lt_five_mul_sub_two {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (δ[witnessSet K] : ℝ) < 5 * (sParam K : ℝ) - 2 := by
  have hlift : #(witnessSet K - witnessSet K) ≤
      4 * #((rSet K - rSet K).image ((↑) : ℤ → ZMod (qParam K))) := by
    rw [witnessSet_def]
    exact card_sub_le_four_mul_card_zmod_sub (qParam K) (rSet K) fun _ hx ↦ rSet_bounds hx
  rw [card_zmod_sub_rSet hKpos hKeven] at hlift
  have hrho_lt : rhoParam K < qOuter K := rhoParam_lt_qOuter hKpos
  have hlift_r : (#(witnessSet K - witnessSet K) : ℝ) ≤
      4 * ((rhoParam K : ℝ) * (nParam K : ℝ) +
        ((qOuter K : ℝ) - (rhoParam K : ℝ)) * (gadgetDiffCount (dParam K) : ℝ)) := by
    have hsub_cast : ((qOuter K - rhoParam K : ℕ) : ℝ) = (qOuter K : ℝ) - (rhoParam K : ℝ) := by
      rw [Nat.cast_sub hrho_lt.le]
    rw [← hsub_cast]
    exact_mod_cast hlift
  have hcard_pos : (0 : ℝ) < (#(witnessSet K) : ℝ) := by
    have h2 := two_le_card_witnessSet hKpos hKeven
    exact_mod_cast (by omega : 0 < #(witnessSet K))
  have hn_pos : (0 : ℝ) < (nParam K : ℝ) := Nat.cast_pos.mpr (nParam_pos K)
  have halpha_pos : 0 < alphaParam K := alphaParam_pos hKpos
  have hdelta_le : (δ[witnessSet K] : ℝ) ≤
      2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) * betaParam K) /
        (1 + alphaParam K) := by
    rw [Finset.cast_subConst, div_le_iff₀ hcard_pos, card_witnessSet_real hKpos hKeven,
      betaParam_def]
    have hden_pos : 0 < 1 + alphaParam K := by linarith
    have hn_ne : (nParam K : ℝ) ≠ 0 := hn_pos.ne'
    have hden_ne : 1 + alphaParam K ≠ 0 := hden_pos.ne'
    calc
      (#(witnessSet K - witnessSet K) : ℝ)
        ≤ 4 * ((rhoParam K : ℝ) * (nParam K : ℝ) +
            ((qOuter K : ℝ) - (rhoParam K : ℝ)) * (gadgetDiffCount (dParam K) : ℝ)) := hlift_r
      _ = 2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) *
              ((gadgetDiffCount (dParam K) : ℝ) / (nParam K : ℝ))) /
            (1 + alphaParam K) * (2 * (nParam K : ℝ) * (1 + alphaParam K)) := by
          field_simp [hn_ne, hden_ne]
          ring
  have hrho_eq : (rhoParam K : ℝ) = 2 * (sParam K : ℝ) - 1 := by
    have hs3 : 3 ≤ sParam K := three_le_sParam hKpos
    rw [rhoParam_eq hKpos, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hs_pos : (0 : ℝ) < (sParam K : ℝ) := Nat.cast_pos.mpr (sParam_pos K)
  have hrho_pos : (0 : ℝ) < (rhoParam K : ℝ) := by
    rw [hrho_eq]
    have hs3 : (3 : ℝ) ≤ (sParam K : ℝ) := by exact_mod_cast three_le_sParam hKpos
    linarith
  have hbeta_pos : 0 < betaParam K := betaParam_pos K
  have hnum_pos :
      0 < 2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) * betaParam K) := by
    have hdiff_nonneg : 0 ≤ (qOuter K : ℝ) - (rhoParam K : ℝ) := by
      have : (rhoParam K : ℝ) < (qOuter K : ℝ) := Nat.cast_lt.mpr hrho_lt
      linarith
    nlinarith
  have hstep1 :
      2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) * betaParam K) /
          (1 + alphaParam K) <
        2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) * betaParam K) := by
    exact div_lt_self hnum_pos (by linarith)
  have hstep2 :
      2 * ((rhoParam K : ℝ) + ((qOuter K : ℝ) - (rhoParam K : ℝ)) * betaParam K) <
        2 * (rhoParam K : ℝ) + 2 * (qOuter K : ℝ) * betaParam K := by
    nlinarith
  have hQ_beta : (qOuter K : ℝ) * betaParam K < (sParam K : ℝ) / 2 := by
    have hs_lt : (sParam K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      exact_mod_cast sParam_lt_two_pow_succ hKpos
    have hbeta_lt : betaParam K < (2 : ℝ) ^ (-(K + 2 : ℤ)) := betaParam_lt_two_zpow K
    have hmul : (qOuter K : ℝ) * betaParam K <
        (sParam K : ℝ) * (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (-(K + 2 : ℤ)) := by
      rw [qOuter_def]
      push_cast
      rw [sq, mul_assoc]
      have hsq_lt : (sParam K : ℝ) * betaParam K < (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (-(K + 2 : ℤ)) :=
        mul_lt_mul'' hs_lt hbeta_lt hs_pos.le hbeta_pos.le
      have hsq_lt' : (sParam K : ℝ) * ((sParam K : ℝ) * betaParam K) <
          (sParam K : ℝ) * ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (-(K + 2 : ℤ))) :=
        mul_lt_mul_of_pos_left hsq_lt hs_pos
      simpa only [mul_assoc] using hsq_lt'
    have hpow_eq : (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (-(K + 2 : ℤ)) = 1 / 2 := by
      rw [← zpow_natCast (2 : ℝ) (K + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((K + 1 : ℕ) : ℤ) + -(K + 2 : ℤ) = (-1 : ℤ) := by
        push_cast
        ring
      rw [hexp]
      norm_num
    rw [mul_assoc, hpow_eq] at hmul
    linarith
  linarith [hdelta_le, hstep1, hstep2, hrho_eq, hQ_beta]

/-- Upper bound `δ[witnessSet K] < 5 * s` on the difference constant of `witnessSet K`. -/
theorem subConst_witnessSet_lt_five_mul {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (δ[witnessSet K] : ℝ) < 5 * (sParam K : ℝ) :=
  (subConst_witnessSet_lt_five_mul_sub_two hKpos hKeven).trans (by linarith)

/-- Upper bound `δ[witnessSet K] < 8 * s` on the difference constant of `witnessSet K`. -/
theorem subConst_witnessSet_lt {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (δ[witnessSet K] : ℝ) < 8 * (sParam K : ℝ) := by
  have hs_pos : (0 : ℝ) < (sParam K : ℝ) := Nat.cast_pos.mpr (sParam_pos K)
  exact (subConst_witnessSet_lt_five_mul hKpos hKeven).trans (by linarith)

/-! ### Main theorem and universal sum–difference exponent -/

/-- For every positive even integer `K`, the witness set `witnessSet K` satisfies
`2 * K / (K + 3) < (witnessSet K).addSubExponent`. -/
theorem addSubExponent_witnessSet_gt {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (2 * (K : ℝ)) / ((K : ℝ) + 3) < (witnessSet K).addSubExponent := by
  have hs3 : (3 : ℝ) ≤ (sParam K : ℝ) := by exact_mod_cast three_le_sParam hKpos
  have hs_pos : (0 : ℝ) < (sParam K : ℝ) := by linarith
  have hlogs_pos : 0 < Real.log (sParam K : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ_lt : (sParam K : ℝ) ^ 2 < (σ[witnessSet K] : ℝ) := by
    have h := qOuter_lt_addConst_witnessSet hKpos hKeven
    rwa [qOuter_def, Nat.cast_pow] at h
  have hσ_pos : (0 : ℝ) < (σ[witnessSet K] : ℝ) := by
    have hsq_pos : (0 : ℝ) < (sParam K : ℝ) ^ 2 := by positivity
    linarith
  have hnum_lt : 2 * Real.log (sParam K : ℝ) < Real.log (σ[witnessSet K] : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) hQ_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hcard2 : 2 ≤ #(witnessSet K) := two_le_card_witnessSet hKpos hKeven
  have hδ_gt1 : (1 : ℝ) < (δ[witnessSet K] : ℝ) := by
    exact_mod_cast Finset.one_lt_subConst_of_isAddTorsionFree hcard2
  have hδ_pos : (0 : ℝ) < (δ[witnessSet K] : ℝ) := by linarith
  have hlogδ_pos : 0 < Real.log (δ[witnessSet K] : ℝ) := Real.log_pos hδ_gt1
  have hden_lt : Real.log (δ[witnessSet K] : ℝ) < Real.log (sParam K : ℝ) + 3 * Real.log 2 := by
    have hsub_lt := subConst_witnessSet_lt hKpos hKeven
    have hlog := Real.log_lt_log hδ_pos hsub_lt
    have hlog8s : Real.log (8 * (sParam K : ℝ)) = Real.log (sParam K : ℝ) + 3 * Real.log 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [Real.log_mul (by norm_num) hs_pos.ne', h8, Real.log_pow, Nat.cast_ofNat]
      ring
    rwa [hlog8s] at hlog
  have hfrac1 : 2 * Real.log (sParam K : ℝ) / (Real.log (sParam K : ℝ) + 3 * Real.log 2) <
      (witnessSet K).addSubExponent := by
    rw [Finset.addSubExponent_def]
    calc
      2 * Real.log (sParam K : ℝ) / (Real.log (sParam K : ℝ) + 3 * Real.log 2)
        < Real.log (σ[witnessSet K] : ℝ) / (Real.log (sParam K : ℝ) + 3 * Real.log 2) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
      _ < Real.log (σ[witnessSet K] : ℝ) / Real.log (δ[witnessSet K] : ℝ) :=
          div_lt_div_of_pos_left (by linarith) hlogδ_pos hden_lt
  have hKlog2_lt : (K : ℝ) * Real.log 2 < Real.log (sParam K : ℝ) := by
    have hpow_lt : (2 : ℝ) ^ K < (sParam K : ℝ) := by
      rw [sParam_def]
      push_cast
      linarith
    have hlog := Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow] at hlog
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hfrac2 : (2 * (K : ℝ)) / ((K : ℝ) + 3) <
      2 * Real.log (sParam K : ℝ) / (Real.log (sParam K : ℝ) + 3 * Real.log 2) := by
    have h1 : (2 * (K : ℝ)) / ((K : ℝ) + 3) =
        2 * ((K : ℝ) * Real.log 2) / ((K : ℝ) * Real.log 2 + 3 * Real.log 2) := by
      field_simp [hlog2_pos.ne']
    rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hKlog2_lt, hlog2_pos]
  exact hfrac2.trans hfrac1

private lemma exists_witnessSet_rpow_lt {c : ℝ} (hc : c < 2) :
    ∃ K : ℕ, 0 < K ∧ Even K ∧ (δ[witnessSet K] : ℝ) ^ c < (σ[witnessSet K] : ℝ) := by
  have h2c : 0 < 2 - c := sub_pos.mpr hc
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * c / (2 - c))
  refine ⟨2 * (m + 1), by omega, ⟨m + 1, by ring⟩, ?_⟩
  have hKpos : 0 < 2 * (m + 1) := by omega
  have hKeven : Even (2 * (m + 1)) := ⟨m + 1, by ring⟩
  have hK_gt : 3 * c / (2 - c) < ((2 * (m + 1) : ℕ) : ℝ) := by
    have hm1 : (m : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact hm.trans_le hm1
  have hc_lt_ratio : c < 2 * ((2 * (m + 1) : ℕ) : ℝ) / (((2 * (m + 1) : ℕ) : ℝ) + 3) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : 3 * c < ((2 * (m + 1) : ℕ) : ℝ) * (2 - c) := (div_lt_iff₀ h2c).mp hK_gt
    linarith
  have hc_lt_exp : c < (witnessSet (2 * (m + 1))).addSubExponent :=
    hc_lt_ratio.trans (addSubExponent_witnessSet_gt hKpos hKeven)
  have hcard2 : 2 ≤ #(witnessSet (2 * (m + 1))) := two_le_card_witnessSet hKpos hKeven
  have hδ_gt1 : (1 : ℝ) < (δ[witnessSet (2 * (m + 1))] : ℝ) := by
    exact_mod_cast Finset.one_lt_subConst_of_isAddTorsionFree hcard2
  have hδ_pos : (0 : ℝ) < (δ[witnessSet (2 * (m + 1))] : ℝ) := by linarith
  have hlogδ_pos : 0 < Real.log (δ[witnessSet (2 * (m + 1))] : ℝ) := Real.log_pos hδ_gt1
  have hσ_pos : (0 : ℝ) < (σ[witnessSet (2 * (m + 1))] : ℝ) := by
    have hAne : (witnessSet (2 * (m + 1))).Nonempty := Finset.card_pos.mp (by omega)
    exact_mod_cast zero_lt_one.trans_le (Finset.nonneg_addConst_self hAne)
  rw [Finset.addSubExponent_def, lt_div_iff₀ hlogδ_pos, ← Real.log_rpow hδ_pos] at hc_lt_exp
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hδ_pos c) hσ_pos).mp hc_lt_exp

/-- Universal exponent characterization over `ℤ`: `(σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c` holds for all
finite nonempty `A : Finset ℤ` if and only if `2 ≤ c`. -/
theorem forall_addConst_le_subConst_rpow_iff (c : ℝ) :
    (∀ A : Finset ℤ, A.Nonempty → (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c) ↔ 2 ≤ c := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    obtain ⟨K, hKpos, hKeven, hstrict⟩ := exists_witnessSet_rpow_lt hc
    have hAne : (witnessSet K).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide) (two_le_card_witnessSet hKpos hKeven))
    exact (not_le_of_gt hstrict) (h (witnessSet K) hAne)
  · intro hc A hA
    have hδ1 : (1 : ℝ) ≤ (δ[A] : ℝ) := by
      exact_mod_cast Finset.nonneg_subConst_self hA
    exact (Finset.addConst_le_rpow_two A).trans (Real.rpow_le_rpow_of_exponent_le hδ1 hc)

/-- `2` is the least universal exponent `c` such that `σ[A] ≤ δ[A] ^ c` holds for every finite
nonempty subset `A` of `ℤ`. -/
theorem isLeast_universal_sumDiffExponent_int :
    IsLeast { c : ℝ | ∀ A : Finset ℤ, A.Nonempty → (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c } 2 :=
  ⟨(forall_addConst_le_subConst_rpow_iff 2).mpr le_rfl,
    fun _ hc ↦ (forall_addConst_le_subConst_rpow_iff _).mp hc⟩

/-- The infimum of universal sum–difference exponents over `ℤ` equals `2`. -/
theorem sInf_universal_sumDiffExponent_int :
    sInf { c : ℝ | ∀ A : Finset ℤ, A.Nonempty → (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c } = 2 :=
  isLeast_universal_sumDiffExponent_int.csInf_eq

/-- `2` is the least universal exponent `c` such that `σ[A] ≤ δ[A] ^ c` holds for every finite
nonempty subset `A` of every additive commutative group `G : Type u`. -/
theorem isLeast_universal_sumDiffExponent.{u} :
    IsLeast
      { c : ℝ | ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty → (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c }
      2 := by
  refine ⟨fun G _ _ A hA ↦ ?_, fun c hc ↦ ?_⟩
  · have hδ1 : (1 : ℝ) ≤ (δ[A] : ℝ) := by
      exact_mod_cast Finset.nonneg_subConst_self hA
    exact (Finset.addConst_le_rpow_two A).trans (Real.rpow_le_rpow_of_exponent_le hδ1 le_rfl)
  · by_contra hc2
    rw [not_le] at hc2
    obtain ⟨K, hKpos, hKeven, hstrict⟩ := exists_witnessSet_rpow_lt hc2
    let f : ℤ ↪ ULift.{u} ℤ := ⟨ULift.up, ULift.up_injective⟩
    let uA : Finset (ULift.{u} ℤ) := (witnessSet K).map f
    have huAne : uA.Nonempty := by
      have hAne : (witnessSet K).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by decide) (two_le_card_witnessSet hKpos hKeven))
      exact hAne.map (f := f)
    have hadd_eq : uA + uA = (witnessSet K + witnessSet K).map f := by
      ext z
      simp only [uA, Finset.mem_add, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, rfl⟩
    have hsub_eq : uA - uA = (witnessSet K - witnessSet K).map f := by
      ext z
      simp only [uA, Finset.mem_sub, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, rfl⟩
    have hσ_eq : (σ[uA] : ℝ) = (σ[witnessSet K] : ℝ) := by
      rw [Finset.cast_addConst, Finset.cast_addConst, hadd_eq,
        Finset.card_map, Finset.card_map]
    have hδ_eq : (δ[uA] : ℝ) = (δ[witnessSet K] : ℝ) := by
      rw [Finset.cast_subConst, Finset.cast_subConst, hsub_eq,
        Finset.card_map, Finset.card_map]
    have hle := hc (ULift.{u} ℤ) uA huAne
    rw [hσ_eq, hδ_eq] at hle
    exact (not_le_of_gt hstrict) hle

/-- The infimum of universal sum–difference exponents over all additive commutative groups in
universe `u` equals `2`. -/
theorem sInf_universal_sumDiffExponent.{u} :
    sInf
      { c : ℝ | ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty → (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ c } = 2 :=
  (isLeast_universal_sumDiffExponent.{u}).csInf_eq

/-! ### Supremum corollary and non-attainment -/

/-- As `k → ∞`, the sum–difference exponent of `witnessSet (2 * (k + 1))` converges to `2`. -/
theorem tendsto_addSubExponent_witnessSet :
    Filter.Tendsto (fun k : ℕ ↦ (witnessSet (2 * (k + 1))).addSubExponent)
      Filter.atTop (nhds 2) := by
  have hlim_lo : Filter.Tendsto
      (fun k : ℕ ↦ (2 * ((2 * (k + 1) : ℕ) : ℝ)) / (((2 * (k + 1) : ℕ) : ℝ) + 3))
      Filter.atTop (nhds 2) := by
    have hbase := tendsto_add_mul_div_add_mul_atTop_nhds (4 : ℝ) 5 4 (by norm_num : (2 : ℝ) ≠ 0)
    have heq : (fun k : ℕ ↦ (4 + 4 * (k : ℝ)) / (5 + 2 * (k : ℝ))) =
        (fun k : ℕ ↦ (2 * ((2 * (k + 1) : ℕ) : ℝ)) / (((2 * (k + 1) : ℕ) : ℝ) + 3)) := by
      ext k
      push_cast
      ring
    rw [heq] at hbase
    simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds ?_ ?_
  · intro k
    exact (addSubExponent_witnessSet_gt (by omega) ⟨k + 1, by ring⟩).le
  · intro k
    exact addSubExponent_le_two_int _ (two_le_card_witnessSet (by omega) ⟨k + 1, by ring⟩)

/-- `2` is the least upper bound of `{ A.addSubExponent | A : Finset ℤ, 2 ≤ #A }`. -/
theorem isLUB_addSubExponent_int :
    IsLUB { c : ℝ | ∃ A : Finset ℤ, 2 ≤ #A ∧ c = A.addSubExponent } 2 := by
  constructor
  · rintro c ⟨A, hA, rfl⟩
    exact addSubExponent_le_two_int A hA
  · intro u hu
    refine le_of_tendsto tendsto_addSubExponent_witnessSet ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    exact hu ⟨witnessSet (2 * (k + 1)), two_le_card_witnessSet (by omega) ⟨k + 1, by ring⟩, rfl⟩

/-- The supremum of `A.addSubExponent` over finite integer sets `A` with `2 ≤ #A` equals `2`. -/
theorem sSup_addSubExponent_int :
    sSup { c : ℝ | ∃ A : Finset ℤ, 2 ≤ #A ∧ c = A.addSubExponent } = 2 := by
  have hne : { c : ℝ | ∃ A : Finset ℤ, 2 ≤ #A ∧ c = A.addSubExponent }.Nonempty :=
    ⟨(witnessSet 2).addSubExponent, witnessSet 2,
      two_le_card_witnessSet (by decide) (by decide), rfl⟩
  exact isLUB_addSubExponent_int.csSup_eq hne

/-- No finite integer set `A` with `2 ≤ #A` attains the supremum `A.addSubExponent = 2`. -/
theorem not_exists_attaining_supremum_int :
    ¬ ∃ A : Finset ℤ, 2 ≤ #A ∧ A.addSubExponent = 2 := by
  rintro ⟨A, hA, hEq⟩
  exact (addSubExponent_lt_two_int A hA).ne hEq

/-- Concrete sanity check on `witnessSet 2`: `2 ≤ #(witnessSet 2)` and
`4 / 5 < (witnessSet 2).addSubExponent < 2`. -/
theorem witnessSet_two_sanity :
    2 ≤ #(witnessSet 2) ∧ (4 / 5 : ℝ) < (witnessSet 2).addSubExponent ∧
      (witnessSet 2).addSubExponent < 2 := by
  have hcard : 2 ≤ #(witnessSet 2) := two_le_card_witnessSet (by decide) (by decide)
  have hgt : (4 / 5 : ℝ) < (witnessSet 2).addSubExponent := by
    have h := addSubExponent_witnessSet_gt (K := 2) (by decide) (by decide)
    norm_num at h
    exact h
  exact ⟨hcard, hgt, addSubExponent_lt_two_int _ hcard⟩

end Additive.SumDiff
