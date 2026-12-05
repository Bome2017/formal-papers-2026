module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_15294.BalancedForms
public import Papers.arxiv_2607_15294.CentralizerFormula
public import Papers.arxiv_2607_15294.RankDuality
public import Papers.arxiv_2607_15294.TypeEnumeration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Sharp Exponential Asymptotics for Normal Sign and Zero-One Matrices

This module completes the formalization of `arXiv:2607.15294` under standard Lean axioms:

* Lemma `symmTypeCount_le_two_zpow`: `S(Λ) ≤ 2 ^ (N + s(Λ) - c(Λ) + n)` for every rational
  canonical type `Λ` of size `n`, together with an `O(n)` formulation.
* Proposition `commutingSymmPairsCount_le_two_rpow_add_bigO`: exact type decomposition
  `commutingSymmPairsCount n = ∑ Λ, symmTypeCount Λ * 2 ^ symmBalancedDim Λ`, explicit bounds
  `C_n ≤ exp(8 / 3) * 2 ^ (N + 4 * n)` and `C_n ≤ 2 ^ (N + 4 * n + 4)`, and `C_n ≤ 2 ^ (N + O(n))`.
* Equivalence `rademacherMatrixMeasure_eq_uniformSignMatrixMeasure` between independent
  Rademacher entries and the uniform probability measure on `{±1}^{n × n}`.
* Main Theorem `normalSignProb_bounds`, `normalSignProb_eq_two_rpow_add_bigO`, and
  `normalSignProb_eq_two_rpow_quadratic`: `2 ^ (-N) ≤ p_n ≤ 2 ^ (-N + O(n))`,
  `p_n = 2 ^ (-N + O(n))`, and `p_n = 2 ^ (-(1/2 + o(1)) n^2)`, along with Rademacher-measure
  equivalents.
* Zero-One Model Corollary `normalZeroOneProb_bounds`, `normalZeroOneProb_eq_two_rpow_add_bigO`,
  and `normalZeroOneProb_eq_two_rpow_quadratic`: the affine injection `M = 2U - J` sending normal
  `{0, 1}`-matrices to normal sign matrices (`rowSum = colSum`), the matching sharp exponential
  order, and the explicit `2 × 2` counterexample `counterexampleZeroOneMatrix` demonstrating that
  the converse fails.
* Non-vacuity witnesses (`exists_nonSymm_normalSignMatrix`, `exists_nonDiagonal_commutingSymmPair`,
  and `exists_nontrivial_rationalCanonicalType_with_symm`).

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Sections 1, 5.3, 5.4, 6, and 7 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open scoped Matrix ENNReal

/-! ## Arithmetic and analytic helpers -/

private theorem two_mul_choose_two_add (n : ℕ) :
    2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]

private theorem exp_eight_thirds_le_sixteen :
    Real.exp (8 / 3 : ℝ) ≤ (16 : ℝ) := by
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow : (Real.exp (8 / 3 : ℝ)) ^ 3 < (16 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hlt : (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 8 < (4096 : ℝ) := by norm_num
    exact hlt.trans hnum
  by_contra hgt
  push Not at hgt
  have hpow' : (16 : ℝ) ^ 3 < (Real.exp (8 / 3 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private theorem choose_two_cast_eq (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (1 / 2 : ℝ) * (n : ℝ) ^ 2 - (1 / 2 : ℝ) * (n : ℝ) := by
  have h : (2 : ℝ) * (Nat.choose n 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add n
  linarith

private theorem rpow_two_sub_choose_add_logb {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + (Real.logb 2 p + (Nat.choose n 2 : ℝ))) = p := by
  have hsum : -(Nat.choose n 2 : ℝ) + (Real.logb 2 p + (Nat.choose n 2 : ℝ)) = Real.logb 2 p := by
    ring
  rw [hsum, Real.rpow_logb (by norm_num) (by norm_num) hp]

private theorem isBigO_logb_add_choose_of_bounds {p : ℕ → ℝ} (C D : ℝ) (hD : 0 ≤ D)
    (hlo : ∀ n : ℕ, (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤ p n)
    (hhi : ∀ n : ℕ, p n ≤ (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ) + C * (n : ℤ) + D)) :
    (fun n : ℕ ↦ Real.logb 2 (p n) + (Nat.choose n 2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (C + D) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  have hp : 0 < p n := lt_of_lt_of_le (by positivity) (hlo n)
  have hlo' : -(Nat.choose n 2 : ℝ) ≤ Real.logb 2 (p n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hp]
    simpa [Real.rpow_intCast] using hlo n
  have hhi' : Real.logb 2 (p n) ≤ -(Nat.choose n 2 : ℝ) + C * (n : ℝ) + D := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hp]
    have hexp :
        (-(Nat.choose n 2 : ℝ) + C * (n : ℝ) + D) =
          ((-(Nat.choose n 2 : ℤ) : ℝ) + C * ((n : ℤ) : ℝ) + D) := by
      simp
    rw [hexp]
    exact hhi n
  have hnonneg : 0 ≤ Real.logb 2 (p n) + (Nat.choose n 2 : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : Real.logb 2 (p n) + (Nat.choose n 2 : ℝ) ≤ (C + D) * (n : ℝ) := by
    nlinarith
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hle

private theorem isLittleO_quadratic_of_isBigO_linear {p : ℕ → ℝ}
    (hp_pos : ∀ n : ℕ, 0 < p n) (hp_zero : p 0 = 1)
    (hO : (fun n : ℕ ↦ Real.logb 2 (p n) + (Nat.choose n 2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))) :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, p n = (2 : ℝ) ^ (-((1 / 2 : ℝ) + ε n) * (n : ℝ) ^ 2) := by
  let E : ℕ → ℝ := fun n ↦ Real.logb 2 (p n) + (Nat.choose n 2 : ℝ)
  let ε : ℕ → ℝ := fun n ↦ -(E n) / (n : ℝ) ^ 2 - (1 / 2 : ℝ) / (n : ℝ)
  refine ⟨ε, ?_, fun n ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC ⊢
    rcases hC with ⟨N₀, hN₀⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((|C| + 1) / δ)
    refine ⟨max N₀ (max N₁ 1), fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_one : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
    have hEn : |E n| ≤ C * (n : ℝ) := by
      simpa [Real.norm_eq_abs, Real.norm_of_nonneg hn_pos.le] using hN₀ n hn0
    have hEn_abs : |E n| ≤ |C| * (n : ℝ) :=
      hEn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hn_pos.le)
    have hε_abs : |ε n| ≤ (|C| + 1) / (n : ℝ) := by
      have htri : |ε n| ≤ |-(E n) / (n : ℝ) ^ 2| + |(1 / 2 : ℝ) / (n : ℝ)| := abs_sub _ _
      have h1 : |-(E n) / (n : ℝ) ^ 2| ≤ |C| / (n : ℝ) := by
        rw [abs_div, abs_neg, abs_pow, abs_of_pos hn_pos]
        calc
          |E n| / (n : ℝ) ^ 2 ≤ (|C| * (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hEn_abs (sq_nonneg _)
          _ = |C| / (n : ℝ) := by
            rw [sq, mul_div_mul_right _ _ hn_pos.ne']
      have h2 : |(1 / 2 : ℝ) / (n : ℝ)| ≤ (1 : ℝ) / (n : ℝ) := by
        rw [abs_div, abs_of_pos hn_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      calc
        |ε n| ≤ |C| / (n : ℝ) + 1 / (n : ℝ) := htri.trans (add_le_add h1 h2)
        _ = (|C| + 1) / (n : ℝ) := by ring
    have hltN : (|C| + 1) / δ < (n : ℝ) :=
      hN₁.trans_le (by exact_mod_cast hn1)
    have hdiv_le : (|C| + 1) / (n : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn_pos]
      linarith [(div_lt_iff₀ hδ).mp hltN]
    simpa [Real.norm_eq_abs] using hε_abs.trans hdiv_le
  · by_cases hn : n = 0
    · subst hn
      simp [hp_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hexp : -((1 / 2 : ℝ) + ε n) * (n : ℝ) ^ 2 = Real.logb 2 (p n) := by
        dsimp only [ε, E]
        rw [choose_two_cast_eq n]
        field_simp [hn_pos.ne']
        ring
      rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) (hp_pos n)]

/-! ## Symmetric type upper bound (`lem:symmetric-type-bound`) -/

/-- Upper bound `S(Λ) ≤ 2 ^ (N + s(Λ) - c(Λ) + n)` on the number of symmetric `n × n` matrices
over `𝔽₂` of rational canonical type `Λ`. -/
theorem symmTypeCount_le_two_zpow {n : ℕ} (Λ : RationalCanonicalType n) :
    (symmTypeCount Λ : ℝ) ≤
      (2 : ℝ) ^
        ((Nat.choose n 2 : ℤ) + (symmBalancedDim Λ : ℤ) - (centralizerDim Λ : ℤ) + (n : ℤ)) := by
  rcases exists_matrix_hasRationalCanonicalType Λ with ⟨T, hT⟩
  have hmul_le :
      (symmTypeCount Λ : ℝ) * (2 : ℝ) ^ ((centralizerDim Λ : ℤ) - (n : ℤ)) ≤
        (2 : ℝ) ^ ((symmBalancedDim Λ + Nat.choose n 2 : ℕ) : ℤ) := by
    calc
      (symmTypeCount Λ : ℝ) * (2 : ℝ) ^ ((centralizerDim Λ : ℤ) - (n : ℤ))
          ≤ (symmTypeCount Λ : ℝ) * (Nat.card (glCentralizer T) : ℝ) :=
            mul_le_mul_of_nonneg_left (two_zpow_sub_le_natCard_glCentralizer hT)
              (Nat.cast_nonneg _)
      _ = ((symmConjFinset T).card : ℝ) := by
            norm_cast
            exact (card_symmConjFinset_eq hT).symm
      _ ≤ (2 : ℝ) ^ ((symmBalancedDim Λ + Nat.choose n 2 : ℕ) : ℤ) := by
            rw [zpow_natCast]
            exact_mod_cast card_symmConjFinset_le_two_pow hT
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - (centralizerDim Λ : ℤ)) := by positivity
  calc
    (symmTypeCount Λ : ℝ)
        = (symmTypeCount Λ : ℝ) * (2 : ℝ) ^ ((centralizerDim Λ : ℤ) - (n : ℤ)) *
            (2 : ℝ) ^ ((n : ℤ) - (centralizerDim Λ : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num)]
          have h0 : ((centralizerDim Λ : ℤ) - (n : ℤ)) + ((n : ℤ) - (centralizerDim Λ : ℤ)) =
              0 := by ring
          rw [h0, zpow_zero, mul_one]
    _ ≤ (2 : ℝ) ^ ((symmBalancedDim Λ + Nat.choose n 2 : ℕ) : ℤ) *
            (2 : ℝ) ^ ((n : ℤ) - (centralizerDim Λ : ℤ)) :=
          mul_le_mul_of_nonneg_right hmul_le hpos.le
    _ = (2 : ℝ) ^
          ((Nat.choose n 2 : ℤ) + (symmBalancedDim Λ : ℤ) - (centralizerDim Λ : ℤ) + (n : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]
          congr 1
          push_cast
          ring

/-- Asymptotic form `S(Λ) ≤ 2 ^ (N + s(Λ) - c(Λ) + O(n))` of `symmTypeCount_le_two_zpow`. -/
theorem symmTypeCount_le_two_rpow_add_bigO :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (n : ℕ) (Λ : RationalCanonicalType n),
        (symmTypeCount Λ : ℝ) ≤
          (2 : ℝ) ^ ((Nat.choose n 2 : ℝ) + symmBalancedDim Λ - centralizerDim Λ + E n) := by
  refine ⟨fun n : ℕ ↦ (n : ℝ), Asymptotics.isBigO_refl _ _, fun n Λ ↦ ?_⟩
  refine (symmTypeCount_le_two_zpow Λ).trans_eq ?_
  rw [← Real.rpow_intCast]
  congr 1
  push_cast
  ring

/-! ## Summing over rational canonical types (`prop:commuting-pairs`) -/

/-- Exact decomposition `C_n = ∑ Λ, S(Λ) * 2 ^ s(Λ)` of commuting symmetric matrix pairs over `𝔽₂`
by rational canonical type `Λ`. -/
theorem commutingSymmPairsCount_eq_sum_types (n : ℕ) :
    commutingSymmPairsCount n =
      ∑ Λ : RationalCanonicalType n, symmTypeCount Λ * 2 ^ symmBalancedDim Λ := by
  classical
  rw [commutingSymmPairsCount_def,
    Finset.card_eq_sum_card_fiberwise
      (f := fun XY : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) ↦
        rationalCanonicalTypeOf XY.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  let fib := (commutingSymmPairsFinset n).filter
    fun XY ↦ rationalCanonicalTypeOf XY.1 = Λ
  let target := Σ X : symmTypeFinset Λ,
    {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y.IsSymm ∧ Y * X.1 = X.1 * Y}
  let e : fib ≃ target :=
    { toFun := fun XY ↦
        have hmem := Finset.mem_filter.mp XY.2
        have hpairs := mem_commutingSymmPairsFinset_iff.mp hmem.1
        have htype : HasRationalCanonicalType XY.1.1 Λ :=
          rationalCanonicalTypeOf_eq_iff.mp hmem.2
        ⟨⟨XY.1.1, mem_symmTypeFinset_iff.mpr ⟨hpairs.1, htype⟩⟩,
          ⟨XY.1.2, hpairs.2.1, hpairs.2.2.symm⟩⟩
      invFun := fun XY ↦
        have hX := mem_symmTypeFinset_iff.mp XY.1.2
        ⟨(XY.1.1, XY.2.1), Finset.mem_filter.mpr
          ⟨mem_commutingSymmPairsFinset_iff.mpr ⟨hX.1, XY.2.2.1, XY.2.2.2.symm⟩,
            rationalCanonicalTypeOf_eq_iff.mpr hX.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ X : symmTypeFinset Λ,
      Fintype.card {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y.IsSymm ∧ Y * X.1 = X.1 * Y} =
        2 ^ symmBalancedDim Λ := fun X ↦ by
    have hX := mem_symmTypeFinset_iff.mp X.2
    rw [← card_symm_commuting_eq_two_pow hX.1 hX.2, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun Y ↦ by simp)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    ← symmTypeCount_def]

/-- Per-type bound `S(Λ) * 2 ^ s(Λ) ≤ 2 ^ (N + 2 * n)`. -/
theorem symmTypeCount_mul_two_pow_le {n : ℕ} (Λ : RationalCanonicalType n) :
    (symmTypeCount Λ : ℝ) * (2 : ℝ) ^ symmBalancedDim Λ ≤
      (2 : ℝ) ^ (Nat.choose n 2 + 2 * n) := by
  have h1 := mul_le_mul_of_nonneg_right (symmTypeCount_le_two_zpow Λ)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ symmBalancedDim Λ)
  refine h1.trans_eq ?_
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
  have h2s : 2 * symmBalancedDim Λ = n + centralizerDim Λ := two_mul_symmBalancedDim Λ
  have hexp :
      ((Nat.choose n 2 : ℤ) + (symmBalancedDim Λ : ℤ) - (centralizerDim Λ : ℤ) + (n : ℤ)) +
          (symmBalancedDim Λ : ℤ) =
        ((Nat.choose n 2 + 2 * n : ℕ) : ℤ) := by
    have h2s' : 2 * (symmBalancedDim Λ : ℤ) = (n : ℤ) + (centralizerDim Λ : ℤ) := by
      exact_mod_cast h2s
    push_cast
    linarith
  rw [hexp, zpow_natCast]

/-- Explicit bound `C_n ≤ exp(8 / 3) * 2 ^ (N + 4 * n)` on commuting symmetric pairs over `𝔽₂`. -/
theorem commutingSymmPairsCount_le_exp_mul (n : ℕ) :
    (commutingSymmPairsCount n : ℝ) ≤ Real.exp (8 / 3) * (2 : ℝ) ^ (Nat.choose n 2 + 4 * n) := by
  have hsum :
      (commutingSymmPairsCount n : ℝ) ≤
        (rationalCanonicalTypeCount n : ℝ) * (2 : ℝ) ^ (Nat.choose n 2 + 2 * n) := by
    rw [commutingSymmPairsCount_eq_sum_types, Nat.cast_sum]
    have hle :
        (∑ Λ : RationalCanonicalType n, ((symmTypeCount Λ * 2 ^ symmBalancedDim Λ : ℕ) : ℝ)) ≤
          ∑ _Λ : RationalCanonicalType n, (2 : ℝ) ^ (Nat.choose n 2 + 2 * n) := by
      refine Finset.sum_le_sum fun Λ _ ↦ ?_
      push_cast
      exact symmTypeCount_mul_two_pow_le Λ
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rationalCanonicalTypeCount_def]
  have hk := mul_le_mul_of_nonneg_right (rationalCanonicalTypeCount_le_exp_mul_four_pow n)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.choose n 2 + 2 * n))
  refine (hsum.trans hk).trans_eq ?_
  have hfour : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]
    norm_num
  rw [mul_assoc, hfour, ← pow_add]
  congr 2
  ring

/-- Explicit binary-power bound `C_n ≤ 2 ^ (N + 4 * n + 4)` on commuting symmetric pairs over
`𝔽₂`. -/
theorem commutingSymmPairsCount_le_two_pow (n : ℕ) :
    (commutingSymmPairsCount n : ℝ) ≤ (2 : ℝ) ^ (Nat.choose n 2 + 4 * n + 4) := by
  have h1 := (commutingSymmPairsCount_le_exp_mul n).trans
    (mul_le_mul_of_nonneg_right exp_eight_thirds_le_sixteen (by positivity))
  refine h1.trans_eq ?_
  have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  rw [h16, ← pow_add]
  congr 1
  ring

/-- Proposition (`prop:commuting-pairs`): `C_n ≤ 2 ^ (N + O(n))`. -/
theorem commutingSymmPairsCount_le_two_rpow_add_bigO :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (commutingSymmPairsCount n : ℝ) ≤ (2 : ℝ) ^ ((Nat.choose n 2 : ℝ) + E n) := by
  refine ⟨fun n : ℕ ↦ 4 * (n : ℝ) + 4, ?_, fun n ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    linarith
  · refine (commutingSymmPairsCount_le_two_pow n).trans_eq ?_
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring

/-! ## Rademacher model and main theorem (`thm:main`) -/

private theorem measurable_of_piProd (n : ℕ) :
    Measurable (fun f : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
  Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)

/-- Independent Rademacher entries define the exact same law on `n × n` real matrices as the
uniform probability measure on `{±1}^{n × n}`. -/
theorem rademacherMatrixMeasure_eq_uniformSignMatrixMeasure (n : ℕ) :
    rademacherMatrixMeasure n = uniformSignMatrixMeasure n := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (rademacherMatrixMeasure n) := by
    rw [rademacherMatrixMeasure_def,
      MeasureTheory.Measure.isProbabilityMeasure_map_iff (measurable_of_piProd n).aemeasurable]
    infer_instance
  have : MeasureTheory.IsProbabilityMeasure (uniformSignMatrixMeasure n) := by
    rw [uniformSignMatrixMeasure_def]
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.uniformOfFinset_apply]
    have hcard_ne : ((signMatrixFinset n).card : ℝ≥0∞) ≠ 0 := by
      rw [card_signMatrixFinset]
      positivity
    convert ENNReal.div_self hcard_ne (ENNReal.natCast_ne_top _)
    ext M
    simp
  let w : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ :=
    fun M ↦ if M ∈ signMatrixFinset n then ((2 ^ (n ^ 2) : ℕ) : ℝ≥0∞)⁻¹ else 0
  have hw_tsum : ∑' M : Matrix (Fin n) (Fin n) ℝ, w M = 1 := by
    rw [tsum_eq_sum (s := signMatrixFinset n) fun M hM ↦ by simp only [w, hM, ↓reduceIte]]
    have hsum : ∑ M ∈ signMatrixFinset n, w M =
        ((signMatrixFinset n).card : ℝ≥0∞) * ((2 ^ (n ^ 2) : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun M hM ↦ by simp only [w, hM, ↓reduceIte]
    rw [hsum, card_signMatrixFinset]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)
  refine MeasureTheory.Measure.ext_of_singleton_of_tsum_eq_one hw_tsum ?_ ?_
  · intro M
    rw [rademacherMatrixMeasure_def,
      MeasureTheory.Measure.map_apply (measurable_of_piProd n) (measurableSet_singleton M)]
    have hpre :
        (fun f : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) ⁻¹' {M} =
          {fun p : Fin n × Fin n ↦ M p.1 p.2} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        ext p
        exact congr_fun₂ h p.1 p.2
      · intro h
        ext i j
        exact congr_fun h (i, j)
    rw [hpre, MeasureTheory.Measure.pi_singleton]
    by_cases hM : M ∈ signMatrixFinset n
    · rw [show w M = ((2 ^ (n ^ 2) : ℕ) : ℝ≥0∞)⁻¹ from by simp only [w, hM, ↓reduceIte]]
      have hsign : IsSignMatrix M := mem_signMatrixFinset_iff.mp hM
      rw [isSignMatrix_iff] at hsign
      have hfac : ∀ p : Fin n × Fin n,
          TauCeti.Probability.rademacherMeasure {M p.1 p.2} = (1 / 2 : ℝ≥0∞) := by
        intro p
        rw [TauCeti.Probability.rademacherMeasure_singleton]
        rcases hsign p.1 p.2 with h1 | hneg
        · simp [h1]
        · simp [hneg]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [one_div, ← ENNReal.inv_pow, ← sq]
      norm_cast
    · rw [show w M = 0 from by simp only [w, hM, ↓reduceIte]]
      have hnot : ¬IsSignMatrix M := fun h ↦ hM (mem_signMatrixFinset_iff.mpr h)
      rw [isSignMatrix_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨i, j, hi1, hineg⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
      rw [TauCeti.Probability.rademacherMeasure_singleton]
      simp [hi1, hineg]
  · intro M
    rw [uniformSignMatrixMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply_singleton,
      card_signMatrixFinset]
    by_cases hM : M ∈ signMatrixFinset n <;> simp only [w, hM, ↓reduceIte]

/-- The normality probability under `rademacherMatrixMeasure n` coincides with
`normalSignProb n`. -/
theorem normalSignProb_eq_rademacher (n : ℕ) :
    normalSignProb n =
      (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal := by
  rw [normalSignProb_def, rademacherMatrixMeasure_eq_uniformSignMatrixMeasure]

/-- Counting symmetric sign matrices gives at least `2 ^ (N + n)` normal `n × n` sign matrices. -/
theorem two_pow_le_card_normalSignMatrixFinset (n : ℕ) :
    2 ^ (Nat.choose n 2 + n) ≤ (normalSignMatrixFinset n).card := by
  have hcard :
      Fintype.card ((UpperPair n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (Nat.choose n 2 + n) := by
    simp [Fintype.card_prod, card_upperPair, pow_add]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun xz : (UpperPair n → ZMod 2) × (Fin n → ZMod 2) ↦
      signMatrixOfCode (R := ℝ) 0 xz.1 xz.2) ?_ ?_
  · intro xz _
    refine Finset.mem_coe.mpr (mem_normalSignMatrixFinset_iff.mpr
      ⟨isSignMatrix_signMatrixOfCode 0 xz.1 xz.2, isNormalMatrix_of_isSymm ?_⟩)
    ext i j
    dsimp only
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [Matrix.transpose_apply, signMatrixOfCode_of_gt 0 xz.1 xz.2 hlt,
        signMatrixOfCode_of_lt 0 xz.1 xz.2 hlt, Pi.zero_apply, add_zero]
    · rfl
    · rw [Matrix.transpose_apply, signMatrixOfCode_of_lt 0 xz.1 xz.2 hgt,
        signMatrixOfCode_of_gt 0 xz.1 xz.2 hgt, Pi.zero_apply, add_zero]
  · intro xz₁ _ xz₂ _ heq
    have hx := congrArg upperSignOf heq
    have hz := congrArg diagSignOf heq
    simp only [upperSignOf_signMatrixOfCode, diagSignOf_signMatrixOfCode] at hx hz
    exact Prod.ext hx hz

/-- Symmetric sign matrices yield the lower bound `2 ^ (-N) ≤ normalSignProb n`. -/
theorem two_zpow_neg_choose_le_normalSignProb (n : ℕ) :
    (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤ normalSignProb n := by
  rw [normalSignProb_eq_card_div]
  have hlow : (2 : ℝ) ^ (Nat.choose n 2 + n) ≤ ((normalSignMatrixFinset n).card : ℝ) := by
    exact_mod_cast two_pow_le_card_normalSignMatrixFinset n
  have hdiv :
      (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) =
        (2 : ℝ) ^ (Nat.choose n 2 + n) / (2 : ℝ) ^ (n ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
    congr 1
    have hsq : 2 * Nat.choose n 2 + n = n ^ 2 := two_mul_choose_two_add n
    omega
  rw [hdiv]
  exact div_le_div_of_nonneg_right hlow (by positivity)

/-- Upper bound `#{M ∈ {±1}^{n×n} : M normal} ≤ 2 ^ (N + 5 * n + 4)`. -/
theorem card_normalSignMatrixFinset_le_two_pow (n : ℕ) :
    ((normalSignMatrixFinset n).card : ℝ) ≤ (2 : ℝ) ^ (Nat.choose n 2 + 5 * n + 4) := by
  have h1 : ((normalSignMatrixFinset n).card : ℝ) ≤
      (2 : ℝ) ^ n * (commutingSymmPairsCount n : ℝ) := by
    exact_mod_cast card_normalSignMatrixFinset_le_two_pow_mul_commutingSymmPairsCount n
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (commutingSymmPairsCount_le_two_pow n)
    (by positivity))
  refine h2.trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

/-- Upper bound `normalSignProb n ≤ 2 ^ (-N + 4 * n + 4)`. -/
theorem normalSignProb_le_two_zpow (n : ℕ) :
    normalSignProb n ≤ (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ) + 4 * (n : ℤ) + 4) := by
  rw [normalSignProb_eq_card_div]
  have hdiv :
      ((normalSignMatrixFinset n).card : ℝ) / (2 : ℝ) ^ (n ^ 2) ≤
        (2 : ℝ) ^ (Nat.choose n 2 + 5 * n + 4) / (2 : ℝ) ^ (n ^ 2) :=
    div_le_div_of_nonneg_right (card_normalSignMatrixFinset_le_two_pow n) (by positivity)
  refine hdiv.trans_eq ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
  congr 1
  have hsq : 2 * Nat.choose n 2 + n = n ^ 2 := two_mul_choose_two_add n
  omega

/-- Main Theorem (`thm:main`, two-sided inequality form):
`2 ^ (-N) ≤ normalSignProb n ≤ 2 ^ (-N + O(n))`. -/
theorem normalSignProb_bounds :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ,
        (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤ normalSignProb n ∧
          normalSignProb n ≤ (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  refine ⟨fun n : ℕ ↦ 4 * (n : ℝ) + 4, ?_, fun n ↦
    ⟨two_zpow_neg_choose_le_normalSignProb n, ?_⟩⟩
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    linarith
  · refine (normalSignProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring

/-- Main Theorem (`thm:main`, `2 ^ (-N + O(n))` equality form):
`normalSignProb n = 2 ^ (-Nat.choose n 2 + E n)` for `E = O(n)`. -/
theorem normalSignProb_eq_two_rpow_add_bigO :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, normalSignProb n = (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  refine ⟨fun n : ℕ ↦ Real.logb 2 (normalSignProb n) + (Nat.choose n 2 : ℝ), ?_, fun n ↦ ?_⟩
  · refine isBigO_logb_add_choose_of_bounds 4 4 (by norm_num)
      two_zpow_neg_choose_le_normalSignProb fun n ↦ ?_
    refine (normalSignProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  · have hp : 0 < normalSignProb n :=
      lt_of_lt_of_le (by positivity) (two_zpow_neg_choose_le_normalSignProb n)
    exact (rpow_two_sub_choose_add_logb hp n).symm

/-- Main Theorem (`thm:main`, `2 ^ (-(1 / 2 + o(1)) n^2)` form):
`normalSignProb n = 2 ^ (-(1 / 2 + ε n) * n^2)` with `ε = o(1)`. -/
theorem normalSignProb_eq_two_rpow_quadratic :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, normalSignProb n = (2 : ℝ) ^ (-((1 / 2 : ℝ) + ε n) * (n : ℝ) ^ 2) := by
  have hp_pos : ∀ n : ℕ, 0 < normalSignProb n := fun n ↦
    lt_of_lt_of_le (by positivity) (two_zpow_neg_choose_le_normalSignProb n)
  have hp_zero : normalSignProb 0 = 1 := by
    have hlo := two_zpow_neg_choose_le_normalSignProb 0
    have hhi : normalSignProb 0 ≤ 1 := by
      rw [normalSignProb_eq_card_div]
      have hle : (normalSignMatrixFinset 0).card ≤ (signMatrixFinset 0).card :=
        Finset.card_le_card fun M hM ↦
          mem_signMatrixFinset_iff.mpr (mem_normalSignMatrixFinset_iff.mp hM).1
      rw [card_signMatrixFinset] at hle
      have hle' : ((normalSignMatrixFinset 0).card : ℝ) ≤ (2 : ℝ) ^ (0 ^ 2) := by
        exact_mod_cast hle
      exact (div_le_div_of_nonneg_right hle' (by positivity)).trans_eq (by norm_num)
    norm_num at hlo
    linarith
  have hO :
      (fun n : ℕ ↦ Real.logb 2 (normalSignProb n) + (Nat.choose n 2 : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    refine isBigO_logb_add_choose_of_bounds 4 4 (by norm_num)
      two_zpow_neg_choose_le_normalSignProb fun n ↦ ?_
    refine (normalSignProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  exact isLittleO_quadratic_of_isBigO_linear hp_pos hp_zero hO

/-- Rademacher-measure restatement of `thm:main` (two-sided inequality form):
`2 ^ (-N) ≤ (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal ≤ 2 ^ (-N + O(n))`. -/
theorem rademacherNormalProb_bounds :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ,
        (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤
            (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal ∧
          (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal ≤
            (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  simpa only [← normalSignProb_eq_rademacher] using normalSignProb_bounds

/-- Rademacher-measure restatement of `thm:main`:
`(rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal = 2 ^ (-N + O(n))`. -/
theorem rademacherNormalProb_eq_two_rpow_add_bigO :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ,
        (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal =
          (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  simpa only [← normalSignProb_eq_rademacher] using normalSignProb_eq_two_rpow_add_bigO

/-- Rademacher-measure restatement of `thm:main`:
`(rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal = 2 ^ (-(1 / 2 + o(1)) n^2)`. -/
theorem rademacherNormalProb_eq_two_rpow_quadratic :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (rademacherMatrixMeasure n {M | M * Mᵀ = Mᵀ * M}).toReal =
          (2 : ℝ) ^ (-((1 / 2 : ℝ) + ε n) * (n : ℝ) ^ 2) := by
  simpa only [← normalSignProb_eq_rademacher] using normalSignProb_eq_two_rpow_quadratic

/-! ## Connection with the zero-one model (`sec:zero-one`, `cor:zero-one`) -/

/-- Every normal `{0, 1}`-matrix has equal row sums and column sums: `∑ k, U i k = ∑ k, U k i`. -/
theorem rowSum_eq_colSum_of_isZeroOneMatrix_isNormalMatrix {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZeroOneMatrix U) (hnorm : IsNormalMatrix U)
    (i : Fin n) :
    ∑ k : Fin n, U i k = ∑ k : Fin n, U k i := by
  rw [isZeroOneMatrix_iff] at hU
  have hdiag : (U * Uᵀ) i i = (Uᵀ * U) i i := congr_fun₂ (isNormalMatrix_iff.mp hnorm) i i
  have hrow : (U * Uᵀ) i i = ∑ k : Fin n, U i k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hU i k with h | h <;> simp [h]
  have hcol : (Uᵀ * U) i i = ∑ k : Fin n, U k i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hU k i with h | h <;> simp [h]
  rw [← hrow, ← hcol, hdiag]

/-- Exact commutator expansion for the affine map `M = 2U - J`:
`M Mᵀ - Mᵀ M = 4 (U Uᵀ - Uᵀ U) - 2 (U J + J Uᵀ - Uᵀ J - J U)`. -/
theorem zeroOneToSign_mul_transpose_sub {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    let M := zeroOneToSign U
    let J := allOnesMatrix (Fin n) ℝ
    M * Mᵀ - Mᵀ * M =
      (4 : ℝ) • (U * Uᵀ - Uᵀ * U) -
        (2 : ℝ) • (U * J + J * Uᵀ - Uᵀ * J - J * U) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, zeroOneToSign_apply, allOnesMatrix_apply, smul_eq_mul,
    mul_one, one_mul, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ x : Fin n, ((2 * U i x - 1) * (2 * U j x - 1) -
        (2 * U x i - 1) * (2 * U x j - 1))) =
        ∑ x : Fin n, (4 * (U i x * U j x - U x i * U x j) -
          2 * (U i x + U j x - U x i - U x j)) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Every normal `{0, 1}`-matrix is mapped by `U ↦ 2U - J` to a normal sign matrix. -/
theorem isNormalMatrix_zeroOneToSign_of_isZeroOneMatrix {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZeroOneMatrix U) (hnorm : IsNormalMatrix U) :
    IsNormalMatrix (zeroOneToSign U) := by
  rw [isNormalMatrix_iff, ← sub_eq_zero, zeroOneToSign_mul_transpose_sub U,
    sub_eq_zero.mpr (isNormalMatrix_iff.mp hnorm), smul_zero, zero_sub, neg_eq_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, allOnesMatrix_apply, mul_one, one_mul, Matrix.zero_apply, smul_eq_mul]
  have hri := rowSum_eq_colSum_of_isZeroOneMatrix_isNormalMatrix hU hnorm i
  have hrj := rowSum_eq_colSum_of_isZeroOneMatrix_isNormalMatrix hU hnorm j
  linarith

/-- Every `{0, 1}`-matrix is mapped by `U ↦ 2U - J` to a sign matrix. -/
theorem isSignMatrix_zeroOneToSign_of_isZeroOneMatrix {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZeroOneMatrix U) :
    IsSignMatrix (zeroOneToSign U) := by
  rw [isZeroOneMatrix_iff] at hU
  rw [isSignMatrix_iff]
  intro i j
  rw [zeroOneToSign_apply]
  rcases hU i j with h | h
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num

/-- The affine map `U ↦ 2U - J` on `n × n` real matrices is injective. -/
theorem zeroOneToSign_injective (n : ℕ) :
    Function.Injective (zeroOneToSign (n := Fin n) (R := ℝ)) := by
  intro U₁ U₂ h
  ext i j
  have hij := congr_fun₂ h i j
  simp only [zeroOneToSign_apply] at hij
  linarith

/-- The affine map `U ↦ 2U - J` restricts to a bijection from `zeroOneMatrixFinset n` to
`signMatrixFinset n`. -/
theorem bijOn_zeroOneToSign_zeroOneMatrixFinset (n : ℕ) :
    Set.BijOn (zeroOneToSign (n := Fin n) (R := ℝ))
      (zeroOneMatrixFinset n : Set (Matrix (Fin n) (Fin n) ℝ))
      (signMatrixFinset n : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨fun U hU ↦ ?_, (zeroOneToSign_injective n).injOn, fun M hM ↦ ?_⟩
  · exact Finset.mem_coe.mpr (mem_signMatrixFinset_iff.mpr
      (isSignMatrix_zeroOneToSign_of_isZeroOneMatrix (mem_zeroOneMatrixFinset_iff.mp hU)))
  · have hsign : IsSignMatrix M := mem_signMatrixFinset_iff.mp (Finset.mem_coe.mp hM)
    rw [isSignMatrix_iff] at hsign
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (M i j + 1) / 2
    refine ⟨U, Finset.mem_coe.mpr (mem_zeroOneMatrixFinset_iff.mpr ?_), ?_⟩
    · rw [isZeroOneMatrix_iff]
      intro i j
      rcases hsign i j with h | h
      · right; simp [U, h]
      · left; simp [U, h]
    · ext i j
      simp [U, zeroOneToSign_apply]
      ring

/-- There are at most as many normal `{0, 1}`-matrices as normal `{±1}`-matrices. -/
theorem card_normalZeroOneMatrixFinset_le_card_normalSignMatrixFinset (n : ℕ) :
    (normalZeroOneMatrixFinset n).card ≤ (normalSignMatrixFinset n).card := by
  refine Finset.card_le_card_of_injOn (zeroOneToSign (n := Fin n) (R := ℝ)) ?_
    (zeroOneToSign_injective n).injOn
  intro U hU
  rcases mem_normalZeroOneMatrixFinset_iff.mp (Finset.mem_coe.mp hU) with ⟨h01, hnorm⟩
  exact Finset.mem_coe.mpr (mem_normalSignMatrixFinset_iff.mpr
    ⟨isSignMatrix_zeroOneToSign_of_isZeroOneMatrix h01,
      isNormalMatrix_zeroOneToSign_of_isZeroOneMatrix h01 hnorm⟩)

/-- Counting symmetric `{0, 1}`-matrices gives at least `2 ^ (N + n)` normal
`{0, 1}`-matrices. -/
theorem two_pow_le_card_normalZeroOneMatrixFinset (n : ℕ) :
    2 ^ (Nat.choose n 2 + n) ≤ (normalZeroOneMatrixFinset n).card := by
  let symmZeroOne : (UpperPair n → ZMod 2) × (Fin n → ZMod 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun xz ↦ Matrix.of fun i j ↦
      if h : i < j then if xz.1 ⟨(i, j), h⟩ = 0 then 0 else 1
      else if h' : j < i then if xz.1 ⟨(j, i), h'⟩ = 0 then 0 else 1
      else if xz.2 i = 0 then 0 else 1
  have hcard :
      Fintype.card ((UpperPair n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (Nat.choose n 2 + n) := by
    simp [Fintype.card_prod, card_upperPair, pow_add]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn symmZeroOne ?_ ?_
  · intro xz _
    refine Finset.mem_coe.mpr
      (mem_normalZeroOneMatrixFinset_iff.mpr ⟨?_, isNormalMatrix_of_isSymm ?_⟩)
    · rw [isZeroOneMatrix_iff]
      intro i j
      dsimp only [symmZeroOne, Matrix.of_apply]
      split_ifs <;> simp
    · ext i j
      rw [Matrix.transpose_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hni : ¬j < i := lt_asymm hlt
        simp [symmZeroOne, hlt, hni]
      · rfl
      · have hni : ¬i < j := lt_asymm hgt
        simp [symmZeroOne, hgt, hni]
  · intro xz₁ _ xz₂ _ heq
    refine Prod.ext (funext fun p ↦ ?_) (funext fun i ↦ ?_)
    · have hij := congr_fun₂ heq p.1.1 p.1.2
      simp only [symmZeroOne, Matrix.of_apply, p.2, ↓reduceDIte] at hij
      rcases zmod2_cases' (xz₁.1 p) with h1 | h1 <;> rcases zmod2_cases' (xz₂.1 p) with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2] at hij
      · simp [h1, h2] at hij
      · exact h1.trans h2.symm
    · have hii := congr_fun₂ heq i i
      simp only [symmZeroOne, Matrix.of_apply, lt_irrefl, ↓reduceDIte] at hii
      rcases zmod2_cases' (xz₁.2 i) with h1 | h1 <;> rcases zmod2_cases' (xz₂.2 i) with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2] at hii
      · simp [h1, h2] at hii
      · exact h1.trans h2.symm
where
  zmod2_cases' (u : ZMod 2) : u = 0 ∨ u = 1 := by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Symmetric `{0, 1}`-matrices yield `2 ^ (-N) ≤ normalZeroOneProb n`. -/
theorem two_zpow_neg_choose_le_normalZeroOneProb (n : ℕ) :
    (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤ normalZeroOneProb n := by
  rw [normalZeroOneProb_eq_card_div]
  have hlow : (2 : ℝ) ^ (Nat.choose n 2 + n) ≤ ((normalZeroOneMatrixFinset n).card : ℝ) := by
    exact_mod_cast two_pow_le_card_normalZeroOneMatrixFinset n
  have hdiv :
      (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) =
        (2 : ℝ) ^ (Nat.choose n 2 + n) / (2 : ℝ) ^ (n ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
    congr 1
    have hsq : 2 * Nat.choose n 2 + n = n ^ 2 := two_mul_choose_two_add n
    omega
  rw [hdiv]
  exact div_le_div_of_nonneg_right hlow (by positivity)

/-- Upper bound `normalZeroOneProb n ≤ 2 ^ (-N + 4 * n + 4)`. -/
theorem normalZeroOneProb_le_two_zpow (n : ℕ) :
    normalZeroOneProb n ≤ (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ) + 4 * (n : ℤ) + 4) := by
  have hle : normalZeroOneProb n ≤ normalSignProb n := by
    rw [normalZeroOneProb_eq_card_div, normalSignProb_eq_card_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_normalZeroOneMatrixFinset_le_card_normalSignMatrixFinset n)
      (by positivity)
  exact hle.trans (normalSignProb_le_two_zpow n)

/-- Corollary (`cor:zero-one`, two-sided inequality form):
`2 ^ (-N) ≤ normalZeroOneProb n ≤ 2 ^ (-N + O(n))`. -/
theorem normalZeroOneProb_bounds :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ,
        (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) ≤ normalZeroOneProb n ∧
          normalZeroOneProb n ≤ (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  refine ⟨fun n : ℕ ↦ 4 * (n : ℝ) + 4, ?_, fun n ↦
    ⟨two_zpow_neg_choose_le_normalZeroOneProb n, ?_⟩⟩
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    linarith
  · refine (normalZeroOneProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring

/-- Corollary (`cor:zero-one`, `2 ^ (-N + O(n))` equality form):
`normalZeroOneProb n = 2 ^ (-Nat.choose n 2 + E n)` for `E = O(n)`. -/
theorem normalZeroOneProb_eq_two_rpow_add_bigO :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, normalZeroOneProb n = (2 : ℝ) ^ (-(Nat.choose n 2 : ℝ) + E n) := by
  refine ⟨fun n : ℕ ↦ Real.logb 2 (normalZeroOneProb n) + (Nat.choose n 2 : ℝ), ?_, fun n ↦ ?_⟩
  · refine isBigO_logb_add_choose_of_bounds 4 4 (by norm_num)
      two_zpow_neg_choose_le_normalZeroOneProb fun n ↦ ?_
    refine (normalZeroOneProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  · have hp : 0 < normalZeroOneProb n :=
      lt_of_lt_of_le (by positivity) (two_zpow_neg_choose_le_normalZeroOneProb n)
    exact (rpow_two_sub_choose_add_logb hp n).symm

/-- Corollary (`cor:zero-one`, `2 ^ (-(1 / 2 + o(1)) n^2)` form):
`normalZeroOneProb n = 2 ^ (-(1 / 2 + ε n) * n^2)` with `ε = o(1)`. -/
theorem normalZeroOneProb_eq_two_rpow_quadratic :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, normalZeroOneProb n = (2 : ℝ) ^ (-((1 / 2 : ℝ) + ε n) * (n : ℝ) ^ 2) := by
  have hp_pos : ∀ n : ℕ, 0 < normalZeroOneProb n := fun n ↦
    lt_of_lt_of_le (by positivity) (two_zpow_neg_choose_le_normalZeroOneProb n)
  have hp_zero : normalZeroOneProb 0 = 1 := by
    have hlo := two_zpow_neg_choose_le_normalZeroOneProb 0
    have hhi : normalZeroOneProb 0 ≤ 1 := by
      rw [normalZeroOneProb_eq_card_div]
      have hle : (normalZeroOneMatrixFinset 0).card ≤ (zeroOneMatrixFinset 0).card :=
        Finset.card_le_card fun U hU ↦
          mem_zeroOneMatrixFinset_iff.mpr (mem_normalZeroOneMatrixFinset_iff.mp hU).1
      rw [card_zeroOneMatrixFinset] at hle
      have hle' : ((normalZeroOneMatrixFinset 0).card : ℝ) ≤ (2 : ℝ) ^ (0 ^ 2) := by
        exact_mod_cast hle
      exact (div_le_div_of_nonneg_right hle' (by positivity)).trans_eq (by norm_num)
    norm_num at hlo
    linarith
  have hO :
      (fun n : ℕ ↦ Real.logb 2 (normalZeroOneProb n) + (Nat.choose n 2 : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    refine isBigO_logb_add_choose_of_bounds 4 4 (by norm_num)
      two_zpow_neg_choose_le_normalZeroOneProb fun n ↦ ?_
    refine (normalZeroOneProb_le_two_zpow n).trans_eq ?_
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  exact isLittleO_quadratic_of_isBigO_linear hp_pos hp_zero hO

/-- Explicit `2 × 2` zero-one counterexample matrix `[[0, 0], [1, 0]]` showing that `M = 2U - J`
can be normal even when `U` is not normal. -/
def counterexampleZeroOneMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `counterexampleZeroOneMatrix`. -/
theorem counterexampleZeroOneMatrix_def :
    counterexampleZeroOneMatrix = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `counterexampleZeroOneMatrix`. -/
@[simp]
theorem counterexampleZeroOneMatrix_apply (i j : Fin 2) :
    counterexampleZeroOneMatrix i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- `counterexampleZeroOneMatrix` is a zero-one matrix. -/
theorem isZeroOneMatrix_counterexampleZeroOneMatrix :
    IsZeroOneMatrix counterexampleZeroOneMatrix := by
  rw [isZeroOneMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `counterexampleZeroOneMatrix` is not normal. -/
theorem not_isNormalMatrix_counterexampleZeroOneMatrix :
    ¬IsNormalMatrix counterexampleZeroOneMatrix := by
  intro hnorm
  have h00 := congr_fun₂ (isNormalMatrix_iff.mp hnorm) 0 0
  simp [Matrix.mul_apply] at h00

/-- `zeroOneToSign counterexampleZeroOneMatrix` is a sign matrix. -/
theorem isSignMatrix_zeroOneToSign_counterexampleZeroOneMatrix :
    IsSignMatrix (zeroOneToSign counterexampleZeroOneMatrix) :=
  isSignMatrix_zeroOneToSign_of_isZeroOneMatrix isZeroOneMatrix_counterexampleZeroOneMatrix

/-- `zeroOneToSign counterexampleZeroOneMatrix` is a normal sign matrix even though
`counterexampleZeroOneMatrix` is not normal. -/
theorem isNormalMatrix_zeroOneToSign_counterexampleZeroOneMatrix :
    IsNormalMatrix (zeroOneToSign counterexampleZeroOneMatrix) := by
  rw [isNormalMatrix_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, zeroOneToSign_apply, Fin.sum_univ_two] <;> norm_num

/-- Remark 7.2: the converse of the zero-one-to-sign normality transfer is false; there exists
a non-normal `{0, 1}`-matrix `U` such that `2U - J` is a normal sign matrix. -/
theorem remark_zeroOne_converse_false :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
      IsZeroOneMatrix U ∧ ¬IsNormalMatrix U ∧
        IsSignMatrix (zeroOneToSign U) ∧ IsNormalMatrix (zeroOneToSign U) :=
  ⟨counterexampleZeroOneMatrix,
    isZeroOneMatrix_counterexampleZeroOneMatrix,
    not_isNormalMatrix_counterexampleZeroOneMatrix,
    isSignMatrix_zeroOneToSign_counterexampleZeroOneMatrix,
    isNormalMatrix_zeroOneToSign_counterexampleZeroOneMatrix⟩

/-! ## Non-vacuity and nontriviality sanity checks -/

/-- `zeroOneToSign counterexampleZeroOneMatrix` is non-symmetric, confirming that normal sign
matrices strictly include non-symmetric matrices. -/
theorem not_isSymm_zeroOneToSign_counterexampleZeroOneMatrix :
    ¬(zeroOneToSign counterexampleZeroOneMatrix).IsSymm := by
  intro hsym
  have h01 := congr_fun₂ hsym.eq 0 1
  simp [zeroOneToSign_apply] at h01

/-- Explicit `2 × 2` witness of a non-symmetric normal sign matrix. -/
theorem exists_nonSymm_normalSignMatrix :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsSignMatrix M ∧ IsNormalMatrix M ∧ ¬M.IsSymm :=
  ⟨zeroOneToSign counterexampleZeroOneMatrix,
    isSignMatrix_zeroOneToSign_counterexampleZeroOneMatrix,
    isNormalMatrix_zeroOneToSign_counterexampleZeroOneMatrix,
    not_isSymm_zeroOneToSign_counterexampleZeroOneMatrix⟩

/-- Explicit `2 × 2` witness of distinct nontrivial commuting symmetric matrices over `𝔽₂`. -/
theorem exists_nonDiagonal_commutingSymmPair :
    ∃ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2),
      X ≠ Y ∧ X ≠ 0 ∧ Y ≠ 0 ∧ (X, Y) ∈ commutingSymmPairsFinset 2 := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 2) := allOnesMatrix (Fin 2) (ZMod 2)
  refine ⟨X, Y, ?_, ?_, ?_, mem_commutingSymmPairsFinset_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro h
    have h00 := congr_fun₂ h 0 0
    simp [X, Y] at h00
  · intro h
    have h01 := congr_fun₂ h 0 1
    simp [X] at h01
  · intro h
    have h00 := congr_fun₂ h 0 0
    simp [Y] at h00
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · ext i j
    simp [Y]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `2 × 2` nontrivial rational canonical type over `𝔽₂` realized by a symmetric matrix
with positive symmetric-type count and positive centralizer dimension. -/
theorem exists_nontrivial_rationalCanonicalType_with_symm :
    ∃ Λ : RationalCanonicalType 2,
      1 ≤ symmTypeCount Λ ∧ 0 < centralizerDim Λ ∧ 0 < symmBalancedDim Λ := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Λ : RationalCanonicalType 2 := rationalCanonicalTypeOf X
  have hXsymm : X.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hXtype : HasRationalCanonicalType X Λ := rationalCanonicalTypeOf_spec X
  have hmem : X ∈ symmTypeFinset Λ := mem_symmTypeFinset_iff.mpr ⟨hXsymm, hXtype⟩
  have hS : 1 ≤ symmTypeCount Λ := by
    rw [symmTypeCount_def, Finset.one_le_card]
    exact ⟨X, hmem⟩
  have hc : 0 < centralizerDim Λ := by
    rw [← finrank_matrixCentralizerSubmodule hXtype, Module.finrank_pos_iff]
    refine ⟨⟨1, mem_matrixCentralizerSubmodule_iff.mpr (by simp)⟩, 0, ?_⟩
    intro h
    have h00 := congr_fun₂ (congrArg Subtype.val h) 0 0
    simp at h00
  have hs : 0 < symmBalancedDim Λ := by
    have h2s := two_mul_symmBalancedDim Λ
    omega
  exact ⟨Λ, hS, hc, hs⟩

end Papers.arxiv_2607_15294
