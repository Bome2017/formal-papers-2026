module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma and Dhiren Kumar Basnet,
   "On Consecutive Non-primitive Elements over Finite Fields", arXiv:2608.27318v1,
   https://arxiv.org/abs/2608.27318v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Papers.arxiv_2608_27318.Defs

import PaperLib.FieldTheory.Finite.PowerWaring

/-!
# Character-Sum Decomposition and the $9\ell^4$ Existence Bound for Consecutive Non-trivial Powers

Section 2 formalization for Bidushi Sharma and Dhiren Kumar Basnet,
*On Consecutive Non-primitive Elements over Finite Fields*
(`main.tex`, lines 102–178).

## Main declarations

- `FiniteField.powIndicator`: the indicator function $g_\ell(\beta)$ detecting non-trivial
  $\ell$-th powers in $\mathbb{F}_q \setminus \{0, 1\}$, together with evaluations at $0$, $1$, the
  exact indicator identity `FiniteField.powIndicator_eq_ite`, and the cardinality sum
  `FiniteField.card_ntlSet_eq_sum_powIndicator`.
- `FiniteField.sumC1`, `FiniteField.sumC2`, `FiniteField.sumC3`: the character sums $C_1, C_2, C_3$
  in the expansion of $\#M_\ell(q)\,\ell^2$, with exact evaluations `FiniteField.sumC1_eq` and
  `FiniteField.sumC2_eq_of_even_card`, the decomposition `FiniteField.card_ntlSet_mul_sq_eq` and
  `FiniteField.card_ntlSet_mul_sq_eq_sub`, the Jacobi-sum identification
  `FiniteField.sumC3_eq_sum_jacobiSum`, and the Weil bound `FiniteField.norm_sumC3_le`.
- `FiniteField.section_two_odd_card_counterexample`: concrete witness over `ZMod 5` at $\ell = 2$
  showing that both $C_2 = -(\ell - 1)$ and $\#M_\ell(q)\,\ell^2 = q - 2 + C_1 + C_2 + C_3$ fail
  in odd characteristic.
- `FiniteField.ntlSet_nonempty_of_gt_nine_mul_pow_four`,
  `FiniteField.exists_isNTLPair_of_gt_nine_mul_pow_four`: existence of a consecutive non-trivial
  $\ell$-th power pair in even-order finite fields satisfying $9\ell^4 < q$, with explicit
  corollaries `FiniteField.exists_isNTLPair_three_of_card_gt`,
  `FiniteField.exists_isNTLPair_five_of_card_gt`,
  `FiniteField.exists_isNTLPair_seven_of_card_gt`, and
  `FiniteField.exists_isNTLPair_eleven_of_card_gt`.

## Source correspondence

- Section 2 (lines 109–127): `FiniteField.powIndicator`, `FiniteField.powIndicator_def`,
  `FiniteField.powIndicator_zero`, `FiniteField.powIndicator_one`,
  `FiniteField.powIndicator_eq_ite`, `FiniteField.card_ntlSet_eq_sum_powIndicator`.
- Section 2 (lines 128–163): `FiniteField.sumC1`, `FiniteField.sumC2`, `FiniteField.sumC3`,
  `FiniteField.sumC1_eq`, `FiniteField.sumC2_eq_of_even_card`, `FiniteField.card_ntlSet_mul_sq_eq`,
  `FiniteField.card_ntlSet_mul_sq_eq_sub`, `FiniteField.sumC3_eq_sum_jacobiSum`,
  `FiniteField.norm_sumC3_le`.
- Section 2 (`\label{T2.1}`, lines 166–178):
  `FiniteField.ntlSet_nonempty_of_gt_nine_mul_pow_four`,
  `FiniteField.exists_isNTLPair_of_gt_nine_mul_pow_four`,
  `FiniteField.exists_isNTLPair_three_of_card_gt`,
  `FiniteField.exists_isNTLPair_five_of_card_gt`,
  `FiniteField.exists_isNTLPair_seven_of_card_gt`,
  `FiniteField.exists_isNTLPair_eleven_of_card_gt`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_27318.FiniteField

/-! ### 1. Non-trivial $\ell$-th power indicator $g_\ell$ -/

section PowIndicator

/-- The indicator function $g_\ell(\beta) = \frac{1}{\ell} \sum_{i=0}^{\ell-1} \chi^i(\beta) -
\delta_1(\beta)$ for non-trivial $\ell$-th powers in a field `F`. -/
noncomputable def powIndicator {F : Type*} [Field F] (χ : MulChar F ℂ) (ℓ : ℕ) (β : F) : ℂ :=
  let _ := Classical.decEq F
  (1 / (ℓ : ℂ)) * (∑ i ∈ Finset.range ℓ, (χ ^ i) β) - (if β = 1 then 1 else 0)

/-- Definitional formula for `FiniteField.powIndicator`. -/
theorem powIndicator_def {F : Type*} [Field F] [DecidableEq F] (χ : MulChar F ℂ) (ℓ : ℕ)
    (β : F) :
    powIndicator χ ℓ β =
      (1 / (ℓ : ℂ)) * (∑ i ∈ Finset.range ℓ, (χ ^ i) β) - (if β = 1 then 1 else 0) := by
  dsimp only [powIndicator]
  split_ifs <;> rfl

/-- Evaluating `powIndicator` at `0` gives `0`. -/
@[simp, grind =]
theorem powIndicator_zero {F : Type*} [Field F] (χ : MulChar F ℂ) (ℓ : ℕ) :
    powIndicator χ ℓ 0 = 0 := by
  classical
  rw [powIndicator_def]
  have hsum : ∑ i ∈ Finset.range ℓ, (χ ^ i) (0 : F) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (χ ^ i).map_zero
  rw [hsum, mul_zero, ite_eq_right zero_ne_one, sub_zero]

/-- Evaluating `powIndicator` at `1` gives `0` whenever `1 ≤ ℓ`. -/
@[simp, grind =]
theorem powIndicator_one {F : Type*} [Field F] (χ : MulChar F ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    powIndicator χ ℓ 1 = 0 := by
  classical
  rw [powIndicator_def]
  have hsum : ∑ i ∈ Finset.range ℓ, (χ ^ i) (1 : F) = (ℓ : ℂ) := by
    have hterm : ∀ i ∈ Finset.range ℓ, (χ ^ i) (1 : F) = 1 := fun i _ ↦ (χ ^ i).map_one
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, one_div_mul_cancel hℓ0, ite_eq_left rfl, sub_self]

private lemma mulChar_apply_eq_one_iff_exists_pow {F : Type*} [Field F] [Finite F]
    {χ : MulChar F ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) {β : F} (hβ : β ≠ 0) :
    χ β = 1 ↔ ∃ y : F, y ^ ℓ = β := by
  have hχpow : χ ^ ℓ = 1 := hχ ▸ pow_orderOf_eq_one χ
  constructor
  · intro h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf (χ (g : F)) = ℓ := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨?_, fun m hm hm0 hpow ↦ ?_⟩
      · rw [← MulChar.pow_apply_coe, hχpow, MulChar.one_apply_coe]
      · have hxm : χ ^ m = 1 := (MulChar.eq_iff hg (χ ^ m) 1).mpr <| by
          rw [MulChar.pow_apply_coe, hpow, MulChar.one_apply_coe]
        exact absurd (Nat.le_of_dvd hm0 (hχ ▸ orderOf_dvd_of_pow_eq_one hxm)) (not_le_of_gt hm)
    have hprim : IsPrimitiveRoot (χ (g : F)) ℓ := by
      rw [IsPrimitiveRoot.iff_orderOf]
      exact hord_g
    let u : Fˣ := Units.mk0 β hβ
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hzk : (χ (g : F)) ^ k = 1 := by
      have hmap := congrArg (fun x : Fˣ ↦ ((χ.toUnitHom x : ℂˣ) : ℂ)) hk
      rw [map_zpow, Units.val_zpow_eq_zpow_val] at hmap
      have hu_val : ((χ.toUnitHom u : ℂˣ) : ℂ) = χ β := rfl
      have hg_val : ((χ.toUnitHom g : ℂˣ) : ℂ) = χ (g : F) := rfl
      rw [hu_val, hg_val, h1] at hmap
      exact hmap
    obtain ⟨m, hm⟩ := (hprim.zpow_eq_one_iff_dvd k).mp hzk
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (g ^ m) ℓ, ← zpow_mul, mul_comm, ← hm, hk]
    rfl
  · rintro ⟨y, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hβ (by rw [h0, zero_pow (by omega)])
    let yu : Fˣ := Units.mk0 y hy0
    have hyu : (yu : F) = y := rfl
    rw [map_pow, ← hyu, ← MulChar.pow_apply_coe, hχpow, MulChar.one_apply_coe]

/-- When `χ` is a complex multiplicative character of order `ℓ ≥ 1` on a finite field `F`,
`powIndicator χ ℓ` equals the `{0, 1}`-valued indicator function of `IsNontrivialPow F ℓ`. -/
theorem powIndicator_eq_ite {F : Type*} [Field F] [Finite F] {χ : MulChar F ℂ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) (β : F) [Decidable (IsNontrivialPow F ℓ β)] :
    powIndicator χ ℓ β = if IsNontrivialPow F ℓ β then 1 else 0 := by
  by_cases hβ0 : β = 0
  · subst hβ0
    have hnot : ¬ IsNontrivialPow F ℓ (0 : F) :=
      fun h ↦ (isNontrivialPow_iff ℓ (0 : F)).mp h |>.1 rfl
    rw [powIndicator_zero, ite_eq_right hnot]
  · by_cases hβ1 : β = 1
    · subst hβ1
      have hnot : ¬ IsNontrivialPow F ℓ (1 : F) :=
        fun h ↦ (isNontrivialPow_iff ℓ (1 : F)).mp h |>.2.1 rfl
      rw [powIndicator_one χ hℓ, ite_eq_right hnot]
    · classical
      rw [powIndicator_def, ite_eq_right hβ1, sub_zero]
      let u : Fˣ := Units.mk0 β hβ0
      have hu : (u : F) = β := rfl
      have hterm : ∀ i ∈ Finset.range ℓ, (χ ^ i) β = (χ β) ^ i := fun i _ ↦ by
        rw [← hu, MulChar.pow_apply_coe]
      rw [Finset.sum_congr rfl hterm]
      have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hpow : ∃ y : F, y ^ ℓ = β
      · have hntl : IsNontrivialPow F ℓ β := (isNontrivialPow_iff ℓ β).mpr ⟨hβ0, hβ1, hpow⟩
        have hχβ : χ β = 1 := (mulChar_apply_eq_one_iff_exists_pow hℓ hχ hβ0).mpr hpow
        simp_rw [hχβ, one_pow]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          one_div_mul_cancel hℓ0, ite_eq_left hntl]
      · have hnot : ¬ IsNontrivialPow F ℓ β :=
          fun h ↦ hpow ((isNontrivialPow_iff ℓ β).mp h).2.2
        have hne1 : χ β ≠ 1 := mt (mulChar_apply_eq_one_iff_exists_pow hℓ hχ hβ0).mp hpow
        have hχpow : (χ β) ^ ℓ = 1 := by
          have hord : χ ^ ℓ = 1 := hχ ▸ pow_orderOf_eq_one χ
          rw [← hu, ← MulChar.pow_apply_coe, hord, MulChar.one_apply_coe]
        rw [geom_sum_eq hne1, hχpow, sub_self, zero_div, mul_zero, ite_eq_right hnot]

/-- When `χ` has order `ℓ ≥ 1` on a finite field `F`, the cardinality of `ntlSet F ℓ` equals
the sum of `powIndicator χ ℓ β * powIndicator χ ℓ (β + 1)` over `β ∈ Finset.univ \ {0, 1}`. -/
theorem card_ntlSet_eq_sum_powIndicator {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : MulChar F ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) :
    ((ntlSet F ℓ).card : ℂ) =
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F),
        powIndicator χ ℓ β * powIndicator χ ℓ (β + 1) := by
  classical
  have hterm : ∀ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F),
      powIndicator χ ℓ β * powIndicator χ ℓ (β + 1) =
        if β ∈ ntlSet F ℓ then (1 : ℂ) else 0 := fun β _ ↦ by
    rw [powIndicator_eq_ite hℓ hχ β, powIndicator_eq_ite hℓ hχ (β + 1)]
    by_cases hmem : β ∈ ntlSet F ℓ
    · have hpair := mem_ntlSet.mp hmem
      rw [ite_eq_left hpair.1, ite_eq_left hpair.2, ite_eq_left hmem, mul_one]
    · have hpair : ¬ (IsNontrivialPow F ℓ β ∧ IsNontrivialPow F ℓ (β + 1)) := by
        rwa [← mem_ntlSet]
      rw [ite_eq_right hmem]
      by_cases h1 : IsNontrivialPow F ℓ β
      · have h2 : ¬ IsNontrivialPow F ℓ (β + 1) := fun h2 ↦ hpair ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hsub : ntlSet F ℓ ⊆ (Finset.univ : Finset F) \ ({0, 1} : Finset F) := by
    intro β hβ
    obtain ⟨h1, _⟩ := mem_ntlSet.mp hβ
    obtain ⟨h0, h1', _⟩ := (isNontrivialPow_iff ℓ β).mp h1
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and]
    exact ⟨h0, h1'⟩
  have hfilter : ((Finset.univ : Finset F) \ ({0, 1} : Finset F)).filter (· ∈ ntlSet F ℓ) =
      ntlSet F ℓ := by
    ext β
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hβ ↦ hsub hβ
  rw [hfilter]

end PowIndicator

/-! ### 2. Character-sum decomposition $C_1, C_2, C_3$ -/

section CharacterSumDecomp

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The first auxiliary character sum
$C_1 = \sum_{i=1}^{\ell-1} \sum_{\beta \in F \setminus \{0,1\}} \chi^i(\beta)$. -/
noncomputable def sumC1 (χ : MulChar F ℂ) (ℓ : ℕ) : ℂ :=
  let _ := Classical.decEq F
  ∑ i ∈ Finset.Ico 1 ℓ,
    ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ i) β

variable (F) in
/-- Definitional formula for `FiniteField.sumC1`. -/
theorem sumC1_def [DecidableEq F] (χ : MulChar F ℂ) (ℓ : ℕ) :
    sumC1 F χ ℓ = ∑ i ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ i) β := by
  dsimp only [sumC1]
  rw [Subsingleton.elim (Classical.decEq F) ‹DecidableEq F›]

variable (F) in
/-- The second auxiliary character sum
$C_2 = \sum_{j=1}^{\ell-1} \sum_{\beta \in F \setminus \{0,1\}} \chi^j(\beta + 1)$. -/
noncomputable def sumC2 (χ : MulChar F ℂ) (ℓ : ℕ) : ℂ :=
  let _ := Classical.decEq F
  ∑ j ∈ Finset.Ico 1 ℓ,
    ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ j) (β + 1)

variable (F) in
/-- Definitional formula for `FiniteField.sumC2`. -/
theorem sumC2_def [DecidableEq F] (χ : MulChar F ℂ) (ℓ : ℕ) :
    sumC2 F χ ℓ = ∑ j ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ j) (β + 1) := by
  dsimp only [sumC2]
  rw [Subsingleton.elim (Classical.decEq F) ‹DecidableEq F›]

variable (F) in
/-- The third character sum $C_3 = \sum_{i=1}^{\ell-1} \sum_{j=1}^{\ell-1}
\sum_{\beta \in F \setminus \{0,1\}} \chi^i(\beta)\chi^j(\beta + 1)$. -/
noncomputable def sumC3 (χ : MulChar F ℂ) (ℓ : ℕ) : ℂ :=
  let _ := Classical.decEq F
  ∑ i ∈ Finset.Ico 1 ℓ, ∑ j ∈ Finset.Ico 1 ℓ,
    ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ i) β * (χ ^ j) (β + 1)

variable (F) in
/-- Definitional formula for `FiniteField.sumC3`. -/
theorem sumC3_def [DecidableEq F] (χ : MulChar F ℂ) (ℓ : ℕ) :
    sumC3 F χ ℓ = ∑ i ∈ Finset.Ico 1 ℓ, ∑ j ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F),
        (χ ^ i) β * (χ ^ j) (β + 1) := by
  dsimp only [sumC3]
  rw [Subsingleton.elim (Classical.decEq F) ‹DecidableEq F›]

/-- Over any finite field `F`, if `orderOf χ = ℓ` and `1 ≤ ℓ`, then `sumC1 F χ ℓ = -(ℓ - 1)`. -/
theorem sumC1_eq {χ : MulChar F ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) :
    sumC1 F χ ℓ = -((ℓ : ℂ) - 1) := by
  classical
  rw [sumC1_def]
  have hinner : ∀ i ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ i) β = -1 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hne : χ ^ i ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hχ]; exact hi.2)
    have htot : ∑ β : F, (χ ^ i) β = 0 := MulChar.sum_eq_zero_of_ne_one hne
    have hsplit := Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset F))
      (f := fun β : F ↦ (χ ^ i) β)
    rw [Finset.sum_pair zero_ne_one, (χ ^ i).map_zero, (χ ^ i).map_one, zero_add, htot] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hℓ, Nat.cast_one]
  ring

/-- Over an even-cardinality finite field `F`, if `orderOf χ = ℓ` and `1 ≤ ℓ`, then
`sumC2 F χ ℓ = -(ℓ - 1)`. -/
theorem sumC2_eq_of_even_card (hq : Even (Fintype.card F)) {χ : MulChar F ℂ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) :
    sumC2 F χ ℓ = -((ℓ : ℂ) - 1) := by
  classical
  rw [sumC2_def]
  have h2 : (1 : F) + 1 = 0 := by
    have hsub := add_eq_sub_of_even_card hq (1 : F) (1 : F)
    rwa [sub_self] at hsub
  have hinner : ∀ j ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ (Finset.univ : Finset F) \ ({0, 1} : Finset F), (χ ^ j) (β + 1) = -1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hne : χ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hχ]; exact hj.2)
    have hshift : ∑ β : F, (χ ^ j) (β + 1) = ∑ γ : F, (χ ^ j) γ :=
      Equiv.sum_comp (Equiv.addRight (1 : F)) fun γ ↦ (χ ^ j) γ
    have htot : ∑ β : F, (χ ^ j) (β + 1) = 0 := hshift.trans (MulChar.sum_eq_zero_of_ne_one hne)
    have hsplit := Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset F))
      (f := fun β : F ↦ (χ ^ j) (β + 1))
    rw [Finset.sum_pair zero_ne_one, zero_add, h2, (χ ^ j).map_one, (χ ^ j).map_zero, add_zero,
      htot] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hℓ, Nat.cast_one]
  ring

/-- Character-sum identity for `(ntlSet F ℓ).card * ℓ ^ 2` over a finite field `F` of even
cardinality when `orderOf χ = ℓ` and `1 ≤ ℓ`. -/
theorem card_ntlSet_mul_sq_eq (hq : Even (Fintype.card F)) {χ : MulChar F ℂ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) :
    ((ntlSet F ℓ).card : ℂ) * (ℓ : ℂ) ^ 2 =
      (Fintype.card F : ℂ) - 2 + sumC1 F χ ℓ + sumC2 F χ ℓ + sumC3 F χ ℓ := by
  classical
  rw [card_ntlSet_eq_sum_powIndicator hℓ hχ]
  set S : Finset F := (Finset.univ : Finset F) \ ({0, 1} : Finset F)
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ β ∈ S,
      (powIndicator χ ℓ β * powIndicator χ ℓ (β + 1)) * (ℓ : ℂ) ^ 2 =
        (∑ i ∈ Finset.range ℓ, (χ ^ i) β) * (∑ j ∈ Finset.range ℓ, (χ ^ j) (β + 1)) := by
    intro β hβ
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hβ
    have hβ0 : β ≠ 0 := hβ.1
    have hβ1 : β ≠ 1 := hβ.2
    have hβadd1 : β + 1 ≠ 1 := fun h ↦ hβ0 (by linear_combination h)
    rw [powIndicator_def, powIndicator_def, ite_eq_right hβ1, ite_eq_right hβadd1,
      sub_zero, sub_zero]
    field_simp [hℓ0]
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
  have hswap : ∑ β ∈ S, (∑ i ∈ Finset.range ℓ, (χ ^ i) β) *
        (∑ j ∈ Finset.range ℓ, (χ ^ j) (β + 1)) =
      ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ, ∑ β ∈ S, (χ ^ i) β * (χ ^ j) (β + 1) := by
    have hexp : ∀ β ∈ S,
        (∑ i ∈ Finset.range ℓ, (χ ^ i) β) * (∑ j ∈ Finset.range ℓ, (χ ^ j) (β + 1)) =
          ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ, (χ ^ i) β * (χ ^ j) (β + 1) := by
      intro β _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap]
  have hrange : Finset.range ℓ = insert 0 (Finset.Ico 1 ℓ) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 ℓ := by simp
  rw [hrange, Finset.sum_insert h0_notin]
  simp_rw [Finset.sum_insert h0_notin, pow_zero]
  rw [Finset.sum_add_distrib]
  have h2 : (1 : F) + 1 = 0 := by
    have hsub := add_eq_sub_of_even_card hq (1 : F) (1 : F)
    rwa [sub_self] at hsub
  have hβ_unit : ∀ β ∈ S, (1 : MulChar F ℂ) β = 1 := by
    intro β hβ
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hβ
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hβ.1)
  have hβ1_unit : ∀ β ∈ S, (1 : MulChar F ℂ) (β + 1) = 1 := by
    intro β hβ
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hβ
    have hne : β + 1 ≠ 0 := fun h0 ↦ hβ.2 (by linear_combination h0 - h2)
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)
  have h00 : ∑ β ∈ S, (1 : MulChar F ℂ) β * (1 : MulChar F ℂ) (β + 1) =
      (Fintype.card F : ℂ) - 2 := by
    have h1 : ∑ β ∈ S, (1 : MulChar F ℂ) β * (1 : MulChar F ℂ) (β + 1) = ∑ _β ∈ S, (1 : ℂ) :=
      Finset.sum_congr rfl fun β hβ ↦ by rw [hβ_unit β hβ, hβ1_unit β hβ, mul_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS_card : S.card = Fintype.card F - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair zero_ne_one]
    have h2le : 2 ≤ Fintype.card F := by
      rcases even_card_iff_exists_two_pow.mp hq with ⟨k, hk, hcard⟩
      rw [hcard]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [hS_card, Nat.cast_sub h2le, Nat.cast_two]
  have h0j : ∑ j ∈ Finset.Ico 1 ℓ, ∑ β ∈ S, (1 : MulChar F ℂ) β * (χ ^ j) (β + 1) =
      sumC2 F χ ℓ := by
    rw [sumC2_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [hβ_unit β hβ, one_mul]
  have hi0 : ∑ i ∈ Finset.Ico 1 ℓ, ∑ β ∈ S, (χ ^ i) β * (1 : MulChar F ℂ) (β + 1) =
      sumC1 F χ ℓ := by
    rw [sumC1_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [hβ1_unit β hβ, mul_one]
  have hij : ∑ i ∈ Finset.Ico 1 ℓ, ∑ j ∈ Finset.Ico 1 ℓ,
      ∑ β ∈ S, (χ ^ i) β * (χ ^ j) (β + 1) = sumC3 F χ ℓ :=
    (sumC3_def F χ ℓ).symm
  rw [h00, h0j, hi0, hij]
  ring

/-- Simplified character-sum identity `(ntlSet F ℓ).card * ℓ ^ 2 = |F| - 2 * ℓ + sumC3 F χ ℓ`
over a finite field `F` of even cardinality when `orderOf χ = ℓ` and `1 ≤ ℓ`. -/
theorem card_ntlSet_mul_sq_eq_sub (hq : Even (Fintype.card F)) {χ : MulChar F ℂ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : orderOf χ = ℓ) :
    ((ntlSet F ℓ).card : ℂ) * (ℓ : ℂ) ^ 2 =
      (Fintype.card F : ℂ) - 2 * (ℓ : ℂ) + sumC3 F χ ℓ := by
  rw [card_ntlSet_mul_sq_eq hq hℓ hχ, sumC1_eq hℓ hχ, sumC2_eq_of_even_card hq hℓ hχ]
  ring

/-- Over an even-cardinality finite field `F` and for `1 ≤ ℓ`, `sumC3 F χ ℓ` equals the double
sum of Jacobi sums `jacobiSum (χ ^ i) (χ ^ j)` over `i, j ∈ Finset.Ico 1 ℓ`. -/
theorem sumC3_eq_sum_jacobiSum (hq : Even (Fintype.card F)) (χ : MulChar F ℂ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    sumC3 F χ ℓ =
      ∑ i ∈ Finset.Ico 1 ℓ, ∑ j ∈ Finset.Ico 1 ℓ, _root_.jacobiSum (χ ^ i) (χ ^ j) := by
  classical
  rcases eq_or_lt_of_le hℓ with rfl | _
  · rw [sumC3_def, Finset.Ico_self, Finset.sum_empty, Finset.sum_empty]
  · rw [sumC3_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.jacobiSum_eq_sum_sdiff]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [add_comm β 1, add_eq_sub_of_even_card hq 1 β]

/-- Weil archimedean bound for `sumC3`: over an even-cardinality finite field `F`, if `1 ≤ ℓ` and
`orderOf χ = ℓ`, then `‖sumC3 F χ ℓ‖ ≤ (ℓ - 1) ^ 2 * √|F|`. -/
theorem norm_sumC3_le (hq : Even (Fintype.card F)) {χ : MulChar F ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hχ : orderOf χ = ℓ) :
    ‖sumC3 F χ ℓ‖ ≤ ((ℓ : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card F) := by
  rw [sumC3_eq_sum_jacobiSum hq χ hℓ]
  refine (norm_sum_le (Finset.Ico 1 ℓ) _).trans ?_
  have hinner : ∀ i ∈ Finset.Ico 1 ℓ,
      ‖∑ j ∈ Finset.Ico 1 ℓ, _root_.jacobiSum (χ ^ i) (χ ^ j)‖ ≤
        ((ℓ : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hχi : χ ^ i ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hχ]; exact hi.2)
    refine (norm_sum_le (Finset.Ico 1 ℓ) _).trans ?_
    have hterm : ∀ j ∈ Finset.Ico 1 ℓ,
        ‖_root_.jacobiSum (χ ^ i) (χ ^ j)‖ ≤ Real.sqrt (Fintype.card F) := fun _ _ ↦
      MulChar.norm_jacobiSum_le_sqrt_card (Or.inl hχi)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hℓ, Nat.cast_one]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hℓ, Nat.cast_one]
  ring_nf
  exact le_rfl

end CharacterSumDecomp

/-! ### 3. Odd-characteristic counterexample (`ZMod 5`, $\ell = 2$) -/

section OddCharacteristicCounterexample

/-- Odd-cardinality counterexample over `ZMod 5` at `ℓ = 2`: `5` is odd and `2` is a prime
divisor of `5 - 1`, yet there exists a quadratic multiplicative character
`χ : MulChar (ZMod 5) ℂ` of order `2` for which both `sumC2 (ZMod 5) χ 2 = -(2 - 1)` and
`(ntlSet (ZMod 5) 2).card * 2 ^ 2 = 5 - 2 + sumC1 + sumC2 + sumC3` fail. -/
theorem section_two_odd_card_counterexample :
    let h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ Even (Fintype.card (ZMod 5)) ∧ Nat.Prime 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      ∃ χ : MulChar (ZMod 5) ℂ, orderOf χ = 2 ∧
        sumC2 (ZMod 5) χ 2 ≠ -((2 : ℂ) - 1) ∧
        ((ntlSet (ZMod 5) 2).card : ℂ) * (2 : ℂ) ^ 2 ≠
          (Fintype.card (ZMod 5) : ℂ) - 2 + sumC1 (ZMod 5) χ 2 + sumC2 (ZMod 5) χ 2 +
            sumC3 (ZMod 5) χ 2 := by
  let h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by rw [ZMod.card 5]; decide, Nat.prime_two, by rw [ZMod.card 5]; decide, ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 5)ˣ)
  have hdvd : 2 ∣ Nat.card (ZMod 5) - 1 := by rw [Nat.card_zmod 5]; decide
  let χ : MulChar (ZMod 5) ℂ := _root_.FiniteField.orderPowChar (by decide : 1 ≤ 2) hdvd hg
  have hord : orderOf χ = 2 :=
    _root_.FiniteField.orderOf_orderPowChar (by decide : 1 ≤ 2) hdvd hg
  have hχsq : χ ^ 2 = 1 :=
    _root_.FiniteField.orderPowChar_pow_eq_one (by decide : 1 ≤ 2) hdvd hg
  have hval_sq : ∀ x : ZMod 5, x ≠ 0 → χ x = 1 ∨ χ x = -1 := fun x hx ↦ by
    have hpow : χ x ^ 2 = 1 := by
      have hx_eq : x = ((Units.mk0 x hx : (ZMod 5)ˣ) : ZMod 5) := rfl
      rw [hx_eq, ← MulChar.pow_apply_coe, hχsq, MulChar.one_apply_coe]
    exact sq_eq_one_iff.mp hpow
  have hχ0 : χ (0 : ZMod 5) = 0 := χ.map_zero
  have hχ2 : χ (2 : ZMod 5) = -1 := by
    have hne1 : χ (2 : ZMod 5) ≠ 1 := by
      intro h1
      have hex : ∃ u : ZMod 5, u ^ 2 = 2 :=
        (_root_.FiniteField.orderPowChar_apply_eq_one_iff
          (by decide : 1 ≤ 2) hdvd hg (by decide)).mp h1
      exact absurd hex (by decide)
    exact (hval_sq 2 (by decide)).resolve_left hne1
  have hχ3 : χ (3 : ZMod 5) = -1 := by
    have hne1 : χ (3 : ZMod 5) ≠ 1 := by
      intro h1
      have hex : ∃ u : ZMod 5, u ^ 2 = 3 :=
        (_root_.FiniteField.orderPowChar_apply_eq_one_iff
          (by decide : 1 ≤ 2) hdvd hg (by decide)).mp h1
      exact absurd hex (by decide)
    exact (hval_sq 3 (by decide)).resolve_left hne1
  have hχ4 : χ (4 : ZMod 5) = 1 :=
    (_root_.FiniteField.orderPowChar_apply_eq_one_iff
      (by decide : 1 ≤ 2) hdvd hg (by decide)).mpr ⟨2, by decide⟩
  have hS : (Finset.univ : Finset (ZMod 5)) \ ({0, 1} : Finset (ZMod 5)) = {2, 3, 4} := by decide
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hC1 : sumC1 (ZMod 5) χ 2 = -1 := by
    rw [sumC1_eq (by decide : 1 ≤ 2) hord]
    norm_num
  have hC2 : sumC2 (ZMod 5) χ 2 = 0 := by
    rw [sumC2_def, hIco, Finset.sum_singleton, pow_one, hS]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h21 : (2 : ZMod 5) + 1 = 3 := by decide
    have h31 : (3 : ZMod 5) + 1 = 4 := by decide
    have h41 : (4 : ZMod 5) + 1 = 0 := by decide
    rw [h21, h31, h41, hχ3, hχ4, hχ0]
    norm_num
  have hC3 : sumC3 (ZMod 5) χ 2 = 0 := by
    rw [sumC3_def, hIco, Finset.sum_singleton, Finset.sum_singleton, pow_one, hS]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h21 : (2 : ZMod 5) + 1 = 3 := by decide
    have h31 : (3 : ZMod 5) + 1 = 4 := by decide
    have h41 : (4 : ZMod 5) + 1 = 0 := by decide
    rw [h21, h31, h41, hχ2, hχ3, hχ4, hχ0]
    norm_num
  have hM : ntlSet (ZMod 5) 2 = ∅ := by
    have h_all : ∀ β : ZMod 5, ¬ ((β ≠ 0 ∧ β ≠ 1 ∧ ∃ y : ZMod 5, y ^ 2 = β) ∧
        (β + 1 ≠ 0 ∧ β + 1 ≠ 1 ∧ ∃ y : ZMod 5, y ^ 2 = β + 1)) := by decide
    rw [Finset.eq_empty_iff_forall_notMem]
    intro β hβ
    have hpair := mem_ntlSet.mp hβ
    rw [isNontrivialPow_iff, isNontrivialPow_iff] at hpair
    exact h_all β hpair
  refine ⟨χ, hord, ?_, ?_⟩
  · rw [hC2]
    norm_num
  · rw [hM, Finset.card_empty, Nat.cast_zero, zero_mul, ZMod.card 5, hC1, hC2, hC3]
    norm_num

end OddCharacteristicCounterexample

/-! ### 4. The $9\ell^4 < q$ existence theorem and explicit prime thresholds -/

section NineMulPowFour

private lemma sub_one_sq_mul_sqrt_add_two_mul_lt {ℓ q : ℕ} (hℓ : 2 ≤ ℓ)
    (hbound : 9 * ℓ ^ 4 < q) :
    ((ℓ : ℝ) - 1) ^ 2 * Real.sqrt q + 2 * (ℓ : ℝ) < (q : ℝ) := by
  set t : ℝ := Real.sqrt q
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg q
  have ht_sq : t ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hbound_real : (3 * (ℓ : ℝ) ^ 2) ^ 2 < t ^ 2 := by
    rw [ht_sq]
    have h : ((9 * ℓ ^ 4 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hbound
    push_cast at h
    linarith
  have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h3ℓ2_lt_t : 3 * (ℓ : ℝ) ^ 2 < t := by nlinarith
  have ht_gt12 : (12 : ℝ) < t := by nlinarith
  have hterm1 : 3 * (((ℓ : ℝ) - 1) ^ 2 * t) < (q : ℝ) := by
    have h1 : ((ℓ : ℝ) - 1) ^ 2 < (ℓ : ℝ) ^ 2 := by nlinarith
    have h2 : 3 * ((ℓ : ℝ) - 1) ^ 2 < t := by linarith
    have h3 : 3 * (((ℓ : ℝ) - 1) ^ 2 * t) < t * t := by nlinarith
    linarith [show t * t = (q : ℝ) by rw [← ht_sq, sq]]
  have hterm2 : 3 * (2 * (ℓ : ℝ)) < (q : ℝ) := by
    have h1 : 2 * (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have h2 : 3 * (2 * (ℓ : ℝ)) < t := by linarith
    have h3 : t < t * t := by nlinarith
    linarith [show t * t = (q : ℝ) by rw [← ht_sq, sq]]
  linarith

/-- If `F` is a finite field of even cardinality, `ℓ` is a prime divisor of `|F| - 1`, and
`9 * ℓ ^ 4 < |F|`, then `ntlSet F ℓ` is nonempty. -/
theorem ntlSet_nonempty_of_gt_nine_mul_pow_four {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ Fintype.card F - 1) (hbound : 9 * ℓ ^ 4 < Fintype.card F) :
    (ntlSet F ℓ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hdvd' : ℓ ∣ Nat.card F - 1 := by rw [Nat.card_eq_fintype_card]; exact hdvd
  let χ : MulChar F ℂ := _root_.FiniteField.orderPowChar hℓ.one_le hdvd' hg
  have hord : orderOf χ = ℓ := _root_.FiniteField.orderOf_orderPowChar hℓ.one_le hdvd' hg
  have hdecomp := card_ntlSet_mul_sq_eq_sub hq hℓ.one_le hord
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul] at hdecomp
  have hC3_eq : sumC3 F χ ℓ = -((Fintype.card F : ℂ) - 2 * (ℓ : ℂ)) :=
    eq_neg_of_add_eq_zero_right hdecomp.symm
  have hnorm_C3 : ‖sumC3 F χ ℓ‖ = |(Fintype.card F : ℝ) - 2 * (ℓ : ℝ)| := by
    rw [hC3_eq, norm_neg]
    have hreal : ((Fintype.card F : ℂ) - 2 * (ℓ : ℂ)) =
        (((Fintype.card F : ℝ) - 2 * (ℓ : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have hweil := norm_sumC3_le hq hℓ.one_le hord
  rw [hnorm_C3] at hweil
  have hbound_real := sub_one_sq_mul_sqrt_add_two_mul_lt hℓ.two_le hbound
  have hle := (abs_le.mp hweil).2
  linarith

/-- If `F` is a finite field of even cardinality, `ℓ` is a prime divisor of `|F| - 1`, and
`9 * ℓ ^ 4 < |F|`, then `F` contains an `NTℓ` pair. -/
theorem exists_isNTLPair_of_gt_nine_mul_pow_four {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ Fintype.card F - 1) (hbound : 9 * ℓ ^ 4 < Fintype.card F) :
    ∃ a b : F, IsNTLPair F ℓ a b :=
  (ntlSet_nonempty_iff_exists_isNTLPair ℓ).mp
    (ntlSet_nonempty_of_gt_nine_mul_pow_four hq hℓ hdvd hbound)

/-- If `F` is a finite field of even cardinality with `3 ∣ |F| - 1` and `729 < |F|`, then `F`
contains an `NT3` pair. -/
theorem exists_isNTLPair_three_of_card_gt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (hdvd : 3 ∣ Fintype.card F - 1)
    (hbound : 729 < Fintype.card F) : ∃ a b : F, IsNTLPair F 3 a b :=
  exists_isNTLPair_of_gt_nine_mul_pow_four hq (by decide : Nat.Prime 3) hdvd
    (by omega)

/-- If `F` is a finite field of even cardinality with `5 ∣ |F| - 1` and `5625 < |F|`, then `F`
contains an `NT5` pair. -/
theorem exists_isNTLPair_five_of_card_gt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (hdvd : 5 ∣ Fintype.card F - 1)
    (hbound : 5625 < Fintype.card F) : ∃ a b : F, IsNTLPair F 5 a b :=
  exists_isNTLPair_of_gt_nine_mul_pow_four hq (by decide : Nat.Prime 5) hdvd
    (by omega)

/-- If `F` is a finite field of even cardinality with `7 ∣ |F| - 1` and `21609 < |F|`, then `F`
contains an `NT7` pair. -/
theorem exists_isNTLPair_seven_of_card_gt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (hdvd : 7 ∣ Fintype.card F - 1)
    (hbound : 21609 < Fintype.card F) : ∃ a b : F, IsNTLPair F 7 a b :=
  exists_isNTLPair_of_gt_nine_mul_pow_four hq (by decide : Nat.Prime 7) hdvd
    (by omega)

/-- If `F` is a finite field of even cardinality with `11 ∣ |F| - 1` and `131769 < |F|`, then
`F` contains an `NT11` pair. -/
theorem exists_isNTLPair_eleven_of_card_gt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (hdvd : 11 ∣ Fintype.card F - 1)
    (hbound : 131769 < Fintype.card F) : ∃ a b : F, IsNTLPair F 11 a b :=
  exists_isNTLPair_of_gt_nine_mul_pow_four hq (by decide : Nat.Prime 11) hdvd
    (by omega)

end NineMulPowFour

end Papers.arxiv_2608_27318.FiniteField
