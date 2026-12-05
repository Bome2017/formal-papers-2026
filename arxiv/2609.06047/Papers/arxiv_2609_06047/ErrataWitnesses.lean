module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Mackay, "Representation of arbitrary
   rational functions and polynomials by non-Foster resistor-capacitor-inductor networks",
   arXiv:2609.06047 (v1), https://arxiv.org/abs/2609.06047v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.LCRCircuit
public import PaperLib.FieldTheory.RatFunc.RealPartialFractions
public import Mathlib.Data.Nat.Log

import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Source Discrepancy Witnesses and $4^k$ Wheatstone Halving Lower Bound

Formalizes the mathematical counterexamples, algebraic repairs, and exponential component-count
lower bound associated with `arXiv:2609.06047v1`:

1. **Exponential $4^k$ lower bound for $Z_b$-halving Wheatstone trees** (Sections 2, 6, 7):
   each recursive Wheatstone bridge node `wheatstone r₀ hr₀ cb cL` replicates the bridge subcircuit
   `cb` four times (`count = 4 + 4 * cb.count + cL.count`), forcing `4 ^ k ≤ c.count` at bridge
   nesting depth `k` (`(2 ^ k) ^ 2 ≤ c.count`), realized concretely for `X ^ (2 ^ k)` and refuting
   any `C * N * (Nat.log 2 N + 1)` log-linear component-count bound.
2. **Section 7 Example 2 exponent discrepancy and repair**:
   for `Z_{b,2} = R₀ Q₁^2 / Q₂^2` and stated `Z_{L,2} = (a₂ s + b₂) / Q₂`, the bridge yields
   `Q₁^4 (a₂ s + b₂) / Q₂^5` rather than `Q₁^3 (a₂ s + b₂) / Q₂^4` (disproved on irreducible
   `Q₁ = X^2 + 1`, `Q₂ = X^2 + 2` over `ℝ`); replacing `Q₂` by `Q₁` in `Z_{L,2}` repairs it.
3. **Section 6 quadratic even-power typo and swapped bridge assignment**:
   `g(s) = A s + b` differs from `(A s + B)` when `b ≠ B` (witnessed on `(X + 2) / (X^2 + 1)^2`),
   and identifying `f = Z_L`, `g = (Z_b / R₀)^2` yields `(Z_b / R₀)^2 * Z_L = g * f ≠ f` whenever
   `f ≠ 0` and `g ≠ 1`.
4. **Section 5 parity-split quotient with repeated roots**:
   `f = (X^3 + X^2 + 1) / (X + 1)` has squarefree numerator and denominator over `ℝ`, yet its
   polynomial quotient `f.num / f.denom = X^2` is not squarefree.
5. **Section 3 vanishing-coefficient topology gaps**:
   the parallel `RC` unit cannot realize `D / X` (`D ≠ 0`), and neither parallel
   association of `RRC_type2` Configuration 1 or Configuration 2 can realize `B / (X^2 + a X +
   b)` (`B ≠ 0`), nor can Configuration 2 realize
   `X / (X^2 + 1)`.

## Main declarations

- `Papers.arxiv_2609_06047.zbNestDepth`, `Papers.arxiv_2609_06047.IsZbHalvingTree`,
  `Papers.arxiv_2609_06047.pow_four_zbNestDepth_le_count`,
  `Papers.arxiv_2609_06047.pow_four_le_count_of_isZbHalvingTree`,
  `Papers.arxiv_2609_06047.halvingPow2Circuit`,
  `Papers.arxiv_2609_06047.not_logLinear_bound_for_pow_four`,
  `Papers.arxiv_2609_06047.halvingPow2Circuit_refutes_logLinear_bound`:
  exponential $4^k$ lower bound and log-linear refutation.
- `Papers.arxiv_2609_06047.sec7_ex2_stated_bridge_eq`,
  `Papers.arxiv_2609_06047.sec7_ex2_stated_bridge_counterexample`,
  `Papers.arxiv_2609_06047.sec7_ex2_repaired_bridge_eq`: Section 7 Example 2 discrepancy & repair.
- `Papers.arxiv_2609_06047.sec6_even_power_g_counterexample`,
  `Papers.arxiv_2609_06047.sec6_swapped_bridge_identification_ne`,
  `Papers.arxiv_2609_06047.sec6_swapped_bridge_counterexample`: Section 6 statement witnesses.
- `Papers.arxiv_2609_06047.sec5_squarefree_quotient_repeated_root`:
  Section 5 non-squarefree quotient witness.
- `Papers.arxiv_2609_06047.parallelRCCircuit`, `Papers.arxiv_2609_06047.rrcConfig1Right`,
  `Papers.arxiv_2609_06047.rrcConfig1Left`, `Papers.arxiv_2609_06047.rrcConfig2Right`,
  `Papers.arxiv_2609_06047.rrcConfig2Left`,
  `Papers.arxiv_2609_06047.gap1_parallelRC_ne_div_X`,
  `Papers.arxiv_2609_06047.gap2_rrcConfig1Right_ne_const_div_quadratic`,
  `Papers.arxiv_2609_06047.gap2_rrcConfig1Left_ne_const_div_quadratic`,
  `Papers.arxiv_2609_06047.gap3_rrcConfig2Right_ne_const_div_quadratic`,
  `Papers.arxiv_2609_06047.gap3_rrcConfig2Left_ne_const_div_quadratic`,
  `Papers.arxiv_2609_06047.gap3_rrcConfig2Right_ne_X_div_sq_add_one`,
  `Papers.arxiv_2609_06047.gap3_rrcConfig2Left_ne_X_div_sq_add_one`:
  Section 3 topology gap impossibilities.

## Source correspondence

`rational_non_foster.tex` (`arXiv:2609.06047v1`):
- Sections 2, 6, 7 (lines 134-136, 369-375, 429-432): `halvingPow2Circuit_refutes_logLinear_bound`.
- Section 3: Gaps 1, 2, 3.
- Section 5 (lines 313-322): `sec5_squarefree_quotient_repeated_root`.
- Section 6 (lines 356-357):
  `sec6_even_power_g_counterexample`, `sec6_swapped_bridge_counterexample`.
- Section 7 Example 2 (lines 389-401): `sec7_ex2_stated_bridge_counterexample`.

## Formalization Notes

Documents five compiled statement discrepancies in `arXiv:2609.06047v1`: the claimed
`max(N, M) log max(N, M)` scaling for iterated `Z_b`-halving bridges (true scaling at least
`4^k = N^2`), the Section 7 Example 2 `Q₂` denominator in `Z_{L,2}`, the Section 6
`g(s) = A s + b` typo and swapped `Z_L / Z_b` assignment, the Section 5 non-squarefree polynomial
quotient possibility under parity splitting, and the Section 3 topology gaps at vanishing `d_i`,
`A_i`, or `A_i a_i - B_i`.
-/

public section

namespace Papers.arxiv_2609_06047

open ElectricalNetwork

private lemma ratFuncC_ne_zero {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (RatFunc.C a : RatFunc F) ≠ 0 := by
  rw [← map_zero RatFunc.C]
  exact RatFunc.C_injective.ne ha

private lemma ratFunc_algebraMap_ne_zero {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    algebraMap (Polynomial F) (RatFunc F) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero hp

private lemma poly_eq_of_ratFunc_div_eq_div {F : Type*} [Field F]
    {a b p q : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) p =
      algebraMap (Polynomial F) (RatFunc F) b / algebraMap (Polynomial F) (RatFunc F) q) :
    a * q = b * p := by
  have hp' : algebraMap (Polynomial F) (RatFunc F) p ≠ 0 := ratFunc_algebraMap_ne_zero hp
  have hq' : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 := ratFunc_algebraMap_ne_zero hq
  have hm := (div_eq_div_iff hp' hq').mp heq
  rw [← map_mul, ← map_mul] at hm
  exact RatFunc.algebraMap_injective F hm

section HalvingLowerBound

/-- Maximum nesting depth along the bridge arm `cb` of unbalanced Wheatstone nodes in an
`LCRCircuit`. -/
def zbNestDepth {F : Type*} [Zero F] : LCRCircuit F → ℕ
  | .elem _ => 0
  | .series c₁ c₂ => max (zbNestDepth c₁) (zbNestDepth c₂)
  | .parallel c₁ c₂ => max (zbNestDepth c₁) (zbNestDepth c₂)
  | .wheatstone _ _ cb _ => zbNestDepth cb + 1

@[simp, grind =] theorem zbNestDepth_elem {F : Type*} [Zero F] (e : LCRElement F) :
    zbNestDepth (LCRCircuit.elem e) = 0 := by rfl

@[simp, grind =] theorem zbNestDepth_series {F : Type*} [Zero F] (c₁ c₂ : LCRCircuit F) :
    zbNestDepth (LCRCircuit.series c₁ c₂) = max (zbNestDepth c₁) (zbNestDepth c₂) := by rfl

@[simp, grind =] theorem zbNestDepth_parallel {F : Type*} [Zero F] (c₁ c₂ : LCRCircuit F) :
    zbNestDepth (LCRCircuit.parallel c₁ c₂) = max (zbNestDepth c₁) (zbNestDepth c₂) := by rfl

@[simp, grind =] theorem zbNestDepth_wheatstone {F : Type*} [Zero F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) :
    zbNestDepth (LCRCircuit.wheatstone r₀ hr₀ cb cL) = zbNestDepth cb + 1 := by rfl

/-- Every `LCRCircuit` satisfies `4 ^ zbNestDepth c ≤ c.count`, since each Wheatstone bridge node
replicates its bridge arm `cb` four times. -/
theorem pow_four_zbNestDepth_le_count {F : Type*} [Zero F] (c : LCRCircuit F) :
    4 ^ zbNestDepth c ≤ c.count := by
  induction c with
  | elem e => simp
  | series c₁ c₂ ih₁ ih₂ =>
    simp only [zbNestDepth_series, LCRCircuit.count_series]
    rcases le_total (zbNestDepth c₁) (zbNestDepth c₂) with h | h
    · rw [max_eq_right h]; exact ih₂.trans (Nat.le_add_left _ _)
    · rw [max_eq_left h]; exact ih₁.trans (Nat.le_add_right _ _)
  | parallel c₁ c₂ ih₁ ih₂ =>
    simp only [zbNestDepth_parallel, LCRCircuit.count_parallel]
    rcases le_total (zbNestDepth c₁) (zbNestDepth c₂) with h | h
    · rw [max_eq_right h]; exact ih₂.trans (Nat.le_add_left _ _)
    · rw [max_eq_left h]; exact ih₁.trans (Nat.le_add_right _ _)
  | wheatstone r₀ hr₀ cb cL ihb _ =>
    simp only [zbNestDepth_wheatstone, LCRCircuit.count_wheatstone, pow_succ']
    omega

/-- Predicate asserting that `c` contains a `k`-generation nested chain of Wheatstone bridge arms
`cb` at the root. -/
def IsZbHalvingTree {F : Type*} [Zero F] : ℕ → LCRCircuit F → Prop
  | 0, _ => True
  | k + 1, .wheatstone _ _ cb _ => IsZbHalvingTree k cb
  | _ + 1, _ => False

@[simp, grind =] theorem isZbHalvingTree_zero {F : Type*} [Zero F] (c : LCRCircuit F) :
    IsZbHalvingTree 0 c ↔ True := by rfl

@[simp, grind =] theorem isZbHalvingTree_succ_elem {F : Type*} [Zero F] (k : ℕ)
    (e : LCRElement F) : IsZbHalvingTree (k + 1) (.elem e) ↔ False := by rfl

@[simp, grind =] theorem isZbHalvingTree_succ_series {F : Type*} [Zero F] (k : ℕ)
    (c₁ c₂ : LCRCircuit F) : IsZbHalvingTree (k + 1) (.series c₁ c₂) ↔ False := by rfl

@[simp, grind =] theorem isZbHalvingTree_succ_parallel {F : Type*} [Zero F] (k : ℕ)
    (c₁ c₂ : LCRCircuit F) : IsZbHalvingTree (k + 1) (.parallel c₁ c₂) ↔ False := by rfl

@[simp, grind =] theorem isZbHalvingTree_succ_wheatstone {F : Type*} [Zero F] (k : ℕ)
    (r₀ : F) (hr₀ : r₀ ≠ 0) (cb cL : LCRCircuit F) :
    IsZbHalvingTree (k + 1) (.wheatstone r₀ hr₀ cb cL) ↔ IsZbHalvingTree k cb := by rfl

/-- Characterization of `IsZbHalvingTree (k + 1)` by root Wheatstone bridge existence. -/
theorem isZbHalvingTree_succ_iff {F : Type*} [Zero F] (k : ℕ) (c : LCRCircuit F) :
    IsZbHalvingTree (k + 1) c ↔
      ∃ r₀ hr₀ cb cL, c = .wheatstone r₀ hr₀ cb cL ∧ IsZbHalvingTree k cb := by
  cases c with
  | elem e => simp
  | series c₁ c₂ => simp
  | parallel c₁ c₂ => simp
  | wheatstone r₀ hr₀ cb cL =>
    simp only [isZbHalvingTree_succ_wheatstone]
    constructor
    · intro h; exact ⟨r₀, hr₀, cb, cL, rfl, h⟩
    · rintro ⟨_, _, _, _, heq, h⟩
      cases heq; exact h

/-- A `k`-generation `Z_b`-halving Wheatstone tree has bridge nesting depth at least `k`. -/
theorem IsZbHalvingTree.le_zbNestDepth {F : Type*} [Zero F] {k : ℕ} {c : LCRCircuit F}
    (h : IsZbHalvingTree k c) : k ≤ zbNestDepth c := by
  induction k generalizing c with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨r₀, hr₀, cb, cL, rfl, hcb⟩ := (isZbHalvingTree_succ_iff k c).mp h
    simp only [zbNestDepth_wheatstone]
    exact Nat.succ_le_succ (ih hcb)

/-- Every `k`-generation `Z_b`-halving Wheatstone tree has at least `4 ^ k` components. -/
theorem pow_four_le_count_of_isZbHalvingTree {F : Type*} [Zero F] {k : ℕ} {c : LCRCircuit F}
    (h : IsZbHalvingTree k c) : 4 ^ k ≤ c.count :=
  (Nat.pow_le_pow_right (by decide : 0 < 4) h.le_zbNestDepth).trans
    (pow_four_zbNestDepth_le_count c)

/-- Every `k`-generation `Z_b`-halving Wheatstone tree has at least `(2 ^ k) ^ 2` components. -/
theorem sq_two_pow_le_count_of_isZbHalvingTree {F : Type*} [Zero F] {k : ℕ} {c : LCRCircuit F}
    (h : IsZbHalvingTree k c) : (2 ^ k) ^ 2 ≤ c.count := by
  have hsq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hsq]
  exact pow_four_le_count_of_isZbHalvingTree h

/-- Explicit `k`-generation `Z_b`-halving Wheatstone circuit over `ℝ` realizing `X ^ (2 ^ k)`
from a unit inductor at generation `0` and unit resistors as reference and load elements. -/
noncomputable def halvingPow2Circuit : ℕ → LCRCircuit ℝ
  | 0 => .elem (.inductor 1)
  | k + 1 => .wheatstone 1 one_ne_zero (halvingPow2Circuit k) (.elem (.resistor 1))

@[simp, grind =] theorem halvingPow2Circuit_zero :
    halvingPow2Circuit 0 = .elem (.inductor 1) := by rfl

@[simp, grind =] theorem halvingPow2Circuit_succ (k : ℕ) :
    halvingPow2Circuit (k + 1) =
      .wheatstone 1 one_ne_zero (halvingPow2Circuit k) (.elem (.resistor 1)) := by rfl

/-- `halvingPow2Circuit k` realizes the monomial impedance `RatFunc.X ^ (2 ^ k)`. -/
theorem halvingPow2Circuit_impedance (k : ℕ) :
    (halvingPow2Circuit k).impedance = RatFunc.X ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ, pow_mul]

/-- `halvingPow2Circuit k` has bridge nesting depth `k` and satisfies `IsZbHalvingTree k`. -/
theorem halvingPow2Circuit_zbNestDepth (k : ℕ) :
    zbNestDepth (halvingPow2Circuit k) = k ∧ IsZbHalvingTree k (halvingPow2Circuit k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every `halvingPow2Circuit k` is parallel-admissible (`ParallelNonzero`). -/
theorem halvingPow2Circuit_parallelNonzero (k : ℕ) :
    (halvingPow2Circuit k).ParallelNonzero := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- `halvingPow2Circuit k` has at least `(2 ^ k) ^ 2 = 4 ^ k` components. -/
theorem halvingPow2Circuit_count_ge (k : ℕ) :
    (2 ^ k) ^ 2 ≤ (halvingPow2Circuit k).count :=
  sq_two_pow_le_count_of_isZbHalvingTree (halvingPow2Circuit_zbNestDepth k).2

/-- `halvingPow2Circuit k` is realized by an explicit finite `LCRNetwork` over `ℝ`. -/
theorem halvingPow2Circuit_exists_lcrNetwork (k : ℕ) :
    ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin (halvingPow2Circuit k).count) ℝ),
      N.HasImpedance (RatFunc.X ^ (2 ^ k)) := by
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0)
    (halvingPow2Circuit_parallelNonzero k)
  exact ⟨nV, N, (halvingPow2Circuit_impedance k) ▸ hN⟩

private lemma linear_mul_lt_two_pow_aux (C : ℕ) :
    C * (2 * C + 5) < 2 ^ (2 * C + 4) := by
  induction C with
  | zero => norm_num
  | succ C ih =>
    rcases C with _ | C
    · norm_num
    · have hpow : 2 ^ (2 * (C + 2) + 4) = 4 * 2 ^ (2 * (C + 1) + 4) := by
        rw [show 2 * (C + 2) + 4 = (2 * (C + 1) + 4) + 2 by omega, pow_add]
        ring
      have hquad : (C + 2) * (2 * (C + 2) + 5) ≤ 4 * ((C + 1) * (2 * (C + 1) + 5)) := by
        nlinarith
      nlinarith

/-- No log-linear bound `C * N * (Nat.log 2 N + 1)` with `N = 2 ^ k` can upper-bound `4 ^ k`. -/
theorem not_logLinear_bound_for_pow_four :
    ∀ C : ℕ, ∃ k : ℕ, C * (2 ^ k) * (Nat.log 2 (2 ^ k) + 1) < 4 ^ k := by
  intro C
  refine ⟨2 * C + 4, ?_⟩
  rw [Nat.log_pow (by decide : 1 < 2)]
  have h4 : (4 : ℕ) ^ (2 * C + 4) = 2 ^ (2 * C + 4) * 2 ^ (2 * C + 4) := by
    rw [← mul_pow]
    norm_num
  rw [h4, show C * 2 ^ (2 * C + 4) * (2 * C + 4 + 1) =
    C * (2 * C + 5) * 2 ^ (2 * C + 4) by ring]
  exact Nat.mul_lt_mul_of_pos_right (linear_mul_lt_two_pow_aux C) (Nat.two_pow_pos _)

/-- Concrete refutation of the `max(N, M) * log max(N, M)` component-count claim: for every
constant `C : ℕ`, there exists `k : ℕ` such that the parallel-admissible circuit
`halvingPow2Circuit k` realizes `f = RatFunc.X ^ (2 ^ k)` of numerator degree `N = 2 ^ k` and
denominator degree `M = 0` while strictly exceeding `C * (2 ^ k) * (Nat.log 2 (2 ^ k) + 1)`
components. -/
theorem halvingPow2Circuit_refutes_logLinear_bound :
    ∀ C : ℕ, ∃ k : ℕ,
      (halvingPow2Circuit k).ParallelNonzero ∧
      (halvingPow2Circuit k).impedance = RatFunc.X ^ (2 ^ k) ∧
      (RatFunc.X ^ (2 ^ k) : RatFunc ℝ).num.natDegree = 2 ^ k ∧
      (RatFunc.X ^ (2 ^ k) : RatFunc ℝ).denom.natDegree = 0 ∧
      C * (2 ^ k) * (Nat.log 2 (2 ^ k) + 1) < (halvingPow2Circuit k).count := by
  intro C
  obtain ⟨k, hk⟩ := not_logLinear_bound_for_pow_four C
  have hpow : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have halg : (RatFunc.X ^ (2 ^ k) : RatFunc ℝ) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ (2 ^ k)) := by
    simp
  have hnum : (RatFunc.X ^ (2 ^ k) : RatFunc ℝ).num.natDegree = 2 ^ k := by
    rw [halg, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]
  have hden : (RatFunc.X ^ (2 ^ k) : RatFunc ℝ).denom.natDegree = 0 := by
    rw [halg, RatFunc.denom_algebraMap, Polynomial.natDegree_one]
  refine ⟨k, halvingPow2Circuit_parallelNonzero k, halvingPow2Circuit_impedance k,
    hnum, hden, hk.trans_le ?_⟩
  rw [hpow]
  exact halvingPow2Circuit_count_ge k

end HalvingLowerBound

section Section7Example2

/-- With `Z_{b,2} = R₀ Q₁^2 / Q₂^2` and stated `Z_{L,2} = (a₂ X + b₂) / Q₂`, the Wheatstone bridge
produces `Q₁^4 (a₂ X + b₂) / Q₂^5`. -/
theorem sec7_ex2_stated_bridge_eq {F : Type*} [Field F] {R₀ a₂ b₂ : F} (hR₀ : R₀ ≠ 0)
    {Q₁ Q₂ : RatFunc F} (hQ₂ : Q₂ ≠ 0) :
    let Zb2 : RatFunc F := RatFunc.C R₀ * (Q₁ ^ 2 / Q₂ ^ 2)
    let ZL2 : RatFunc F := (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) / Q₂
    (Zb2 / RatFunc.C R₀) ^ 2 * ZL2 =
      Q₁ ^ 4 * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) / Q₂ ^ 5 := by
  have hR₀C : (RatFunc.C R₀ : RatFunc F) ≠ 0 := ratFuncC_ne_zero hR₀
  dsimp only
  field_simp [hR₀C, hQ₂]

/-- Concrete witness over `ℝ` (`R₀ = 1`, `Q₁ = X^2 + 1`, `Q₂ = X^2 + 2`, `a₂ = 0`, `b₂ = 1`, both
quadratics irreducible with negative discriminant) refuting the Section 7 Example 2 claim that
`Z_{b,2} = R₀ Q₁^2 / Q₂^2` and `Z_{L,2} = (a₂ s + b₂) / Q₂` yield `Q₁^3 (a₂ s + b₂) / Q₂^4`. -/
theorem sec7_ex2_stated_bridge_counterexample :
    let Q₁ : RatFunc ℝ := RatFunc.X ^ 2 + 1
    let Q₂ : RatFunc ℝ := RatFunc.X ^ 2 + 2
    let Zb2 : RatFunc ℝ := RatFunc.C (1 : ℝ) * (Q₁ ^ 2 / Q₂ ^ 2)
    let ZL2 : RatFunc ℝ := (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) / Q₂
    ((0 : ℝ) ^ 2 - 4 * 1 < 0 ∧ (0 : ℝ) ^ 2 - 4 * 2 < 0) ∧
      Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ∧
      Irreducible (Polynomial.X ^ 2 + 2 : Polynomial ℝ) ∧
      (Zb2 / RatFunc.C (1 : ℝ)) ^ 2 * ZL2 ≠
        Q₁ ^ 3 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) / Q₂ ^ 4 := by
  have hq₁ : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
    have h := (Polynomial.monic_irreducible_quadratic_iff (R := ℝ)).mpr ⟨0, 1, by norm_num, rfl⟩
    simpa using h.2.1
  have hq₂ : Irreducible (Polynomial.X ^ 2 + 2 : Polynomial ℝ) := by
    have h := (Polynomial.monic_irreducible_quadratic_iff (R := ℝ)).mpr ⟨0, 2, by norm_num, rfl⟩
    simpa [map_ofNat] using h.2.1
  have hQ₁ : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ≠ 0 := by
    simpa using ratFunc_algebraMap_ne_zero hq₁.ne_zero
  have hQ₂ : (RatFunc.X ^ 2 + 2 : RatFunc ℝ) ≠ 0 := by
    simpa [map_ofNat] using ratFunc_algebraMap_ne_zero hq₂.ne_zero
  refine ⟨⟨by norm_num, by norm_num⟩, hq₁, hq₂, ?_⟩
  intro heq
  rw [sec7_ex2_stated_bridge_eq one_ne_zero hQ₂] at heq
  have hmul := congrArg (· * (RatFunc.X ^ 2 + 2 : RatFunc ℝ) ^ 5) heq
  have hpow5 : (RatFunc.X ^ 2 + 2 : RatFunc ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 hQ₂
  have hpow4 : (RatFunc.X ^ 2 + 2 : RatFunc ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hQ₂
  have hdiff : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 3 *
      ((RatFunc.X ^ 2 + 1) - (RatFunc.X ^ 2 + 2)) = 0 := by
    have hlin : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 4 *
          (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) =
        (RatFunc.X ^ 2 + 1) ^ 3 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) *
          (RatFunc.X ^ 2 + 2) := by
      calc (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 4 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1)
          = (RatFunc.X ^ 2 + 1) ^ 4 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) /
              (RatFunc.X ^ 2 + 2) ^ 5 * (RatFunc.X ^ 2 + 2) ^ 5 := by
            rw [div_mul_cancel₀ _ hpow5]
        _ = (RatFunc.X ^ 2 + 1) ^ 3 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) /
              (RatFunc.X ^ 2 + 2) ^ 4 * (RatFunc.X ^ 2 + 2) ^ 5 := hmul
        _ = (RatFunc.X ^ 2 + 1) ^ 3 * (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1) *
              (RatFunc.X ^ 2 + 2) := by
            rw [show (RatFunc.X ^ 2 + 2 : RatFunc ℝ) ^ 5 =
              (RatFunc.X ^ 2 + 2) ^ 4 * (RatFunc.X ^ 2 + 2) by ring,
              ← mul_assoc, div_mul_cancel₀ _ hpow4]
    simp only [map_zero, zero_mul, map_one, zero_add, mul_one] at hlin
    linear_combination hlin
  have hsub : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) - (RatFunc.X ^ 2 + 2) = -1 := by ring
  rw [hsub, mul_neg_one, neg_eq_zero] at hdiff
  exact (pow_ne_zero 3 hQ₁) hdiff

/-- Algebraic repair of Section 7 Example 2: setting `Z_{L,2} = (a₂ X + b₂) / Q₁` (with `Q₁` in the
denominator instead of `Q₂`) yields the target rational function `Q₁^3 (a₂ X + b₂) / Q₂^4`. -/
theorem sec7_ex2_repaired_bridge_eq {F : Type*} [Field F] {R₀ a₂ b₂ : F} (hR₀ : R₀ ≠ 0)
    {Q₁ Q₂ : RatFunc F} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    let Zb2 : RatFunc F := RatFunc.C R₀ * (Q₁ ^ 2 / Q₂ ^ 2)
    let ZL2 : RatFunc F := (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) / Q₁
    (Zb2 / RatFunc.C R₀) ^ 2 * ZL2 =
      Q₁ ^ 3 * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) / Q₂ ^ 4 := by
  have hR₀C : (RatFunc.C R₀ : RatFunc F) ≠ 0 := ratFuncC_ne_zero hR₀
  dsimp only
  field_simp [hR₀C, hQ₁, hQ₂]

end Section7Example2

section Section6Discrepancies

/-- Concrete counterexample to the Section 6 typo `g(s) = A s + b` (for `p = 2` even, taking
`A = 1`, `B = 2`, `a = 0`, `b = 1` with `a^2 - 4b < 0`): `(A X + b) * (1 / (X^2 + a X + b)^2)`
does not equal `(A X + B) / (X^2 + a X + b)^2`. -/
theorem sec6_even_power_g_counterexample :
    let A : ℝ := 1
    let B : ℝ := 2
    let a : ℝ := 0
    let b : ℝ := 1
    a ^ 2 - 4 * b < 0 ∧
      Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial ℝ) ∧
      (RatFunc.C A * RatFunc.X + RatFunc.C b) *
          (1 / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ 2) ≠
        (RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ 2 := by
  have hq : Irreducible (Polynomial.X ^ 2 + Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C 1 :
      Polynomial ℝ) :=
    ((Polynomial.monic_irreducible_quadratic_iff (R := ℝ)).mpr ⟨0, 1, by norm_num, rfl⟩).2.1
  have hQ : (RatFunc.X ^ 2 + RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1 : RatFunc ℝ) ≠ 0 := by
    simpa using ratFunc_algebraMap_ne_zero hq.ne_zero
  refine ⟨by norm_num, hq, ?_⟩
  intro heq
  have hpow : (RatFunc.X ^ 2 + RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1 : RatFunc ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hQ
  have hmul := congrArg
    (· * (RatFunc.X ^ 2 + RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C 1 : RatFunc ℝ) ^ 2) heq
  rw [mul_assoc, one_div_mul_cancel hpow, mul_one, div_mul_cancel₀ _ hpow] at hmul
  have h12 : (RatFunc.C (1 : ℝ) : RatFunc ℝ) = RatFunc.C 2 := by linear_combination hmul
  have hbad : (1 : ℝ) = 2 := RatFunc.C_injective h12
  norm_num at hbad

/-- If `Z_L = f` and `(Z_b / R₀)^2 = g` as in the swapped Section 6 identification, then the
Wheatstone bridge impedance `(Z_b / R₀)^2 * Z_L` fails to equal `f` whenever `f ≠ 0` and `g ≠ 1`. -/
theorem sec6_swapped_bridge_identification_ne {F : Type*} [Field F]
    {f g Zb ZL : RatFunc F} {R₀ : F}
    (hf : f ≠ 0) (hg : g ≠ 1) (hZL : f = ZL) (hZb : g = (Zb / RatFunc.C R₀) ^ 2) :
    (Zb / RatFunc.C R₀) ^ 2 * ZL ≠ f := by
  rw [← hZL, ← hZb]
  intro heq
  have hfac : (g - 1) * f = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with hg1 | hf0
  · exact hg (sub_eq_zero.mp hg1)
  · exact hf hf0

/-- Concrete instance of the Section 6 swapped identification (`A = 1`, `B = 2`, `a = 0`, `b = 1`,
`p = 2`, `R₀ = 1`): setting `f = (X + 2) / (X^2 + 1)^2` and `g = X + 2`, assigning `Z_L = f` and
`(Z_b / R₀)^2 = 1 / (X^2 + 1)^2` gives bridge impedance `(Z_b / R₀)^2 * Z_L ≠ f`. -/
theorem sec6_swapped_bridge_counterexample :
    let f : RatFunc ℝ := (RatFunc.X + RatFunc.C 2) / (RatFunc.X ^ 2 + 1) ^ 2
    let g : RatFunc ℝ := RatFunc.X + RatFunc.C 2
    let Zb : RatFunc ℝ := 1 / (RatFunc.X ^ 2 + 1)
    let ZL : RatFunc ℝ := f
    f ≠ 0 ∧ g ≠ 1 ∧ (Zb / RatFunc.C (1 : ℝ)) ^ 2 * ZL ≠ f := by
  have hq : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
    have h := (Polynomial.monic_irreducible_quadratic_iff (R := ℝ)).mpr ⟨0, 1, by norm_num, rfl⟩
    simpa using h.2.1
  have hQ : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ≠ 0 := by
    simpa using ratFunc_algebraMap_ne_zero hq.ne_zero
  have hg_ne0 : (RatFunc.X + RatFunc.C (2 : ℝ) : RatFunc ℝ) ≠ 0 := by
    have hlin : (Polynomial.X + Polynomial.C (2 : ℝ) : Polynomial ℝ) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h
      simp at hc
    simpa using ratFunc_algebraMap_ne_zero hlin
  have hf : ((RatFunc.X + RatFunc.C (2 : ℝ)) / (RatFunc.X ^ 2 + 1) ^ 2 : RatFunc ℝ) ≠ 0 :=
    div_ne_zero hg_ne0 (pow_ne_zero 2 hQ)
  have hg1 : (RatFunc.X + RatFunc.C (2 : ℝ) : RatFunc ℝ) ≠ 1 := by
    intro h
    have heq : algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X + Polynomial.C 2) =
        algebraMap (Polynomial ℝ) (RatFunc ℝ) 1 := by
      simpa using h
    have hpoly := RatFunc.algebraMap_injective ℝ heq
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hpoly
    simp [Polynomial.coeff_one] at hc
  refine ⟨hf, hg1, ?_⟩
  have hZb : (1 / (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 2) =
      (1 / (RatFunc.X ^ 2 + 1) / RatFunc.C (1 : ℝ)) ^ 2 := by
    rw [map_one, div_one, one_div, one_div, inv_pow]
  have hne1 : (1 / (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 2 : RatFunc ℝ) ≠ 1 := by
    intro h
    have hm := congrArg (· * (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ^ 2) h
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hQ), one_mul] at hm
    have halg : algebraMap (Polynomial ℝ) (RatFunc ℝ) 1 =
        algebraMap (Polynomial ℝ) (RatFunc ℝ) ((Polynomial.X ^ 2 + 1) ^ 2) := by
      simpa using hm
    have hpoly := RatFunc.algebraMap_injective ℝ halg
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 4) hpoly
    have hpow4 : ((Polynomial.X ^ 2 + 1 : Polynomial ℝ) ^ 2).coeff 4 = 1 := by
      have hsq' : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ^ 2 =
          Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1 := by ring
      rw [hsq']
      simp [Polynomial.coeff_one]
    rw [hpow4] at hc
    simp [Polynomial.coeff_one] at hc
  exact sec6_swapped_bridge_identification_ne hf hne1 rfl hZb

end Section6Discrepancies

section Section5SquarefreeQuotient

/-- Counterexample to the Section 5 assumption that a rational function `g` with squarefree
numerator and denominator automatically yields a squarefree polynomial quotient `P_g`:
`f = (X^3 + X^2 + 1) / (X + 1)` over `ℝ` has squarefree `f.num = X^3 + X^2 + 1` and squarefree
`f.denom = X + 1`, yet `f.num / f.denom = X^2`, which is not squarefree. -/
theorem sec5_squarefree_quotient_repeated_root :
    let f : RatFunc ℝ := (RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) / (RatFunc.X + 1)
    f.num = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 ∧
      f.denom = Polynomial.X + 1 ∧
      Squarefree f.num ∧
      Squarefree f.denom ∧
      f.num / f.denom = Polynomial.X ^ 2 ∧
      ¬ Squarefree (f.num / f.denom) := by
  let N : Polynomial ℝ := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  let D : Polynomial ℝ := Polynomial.X + 1
  have hcop : IsCoprime N D := ⟨1, -Polynomial.X ^ 2, by dsimp [N, D]; ring⟩
  have hD : D = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    dsimp [D]
    simp [sub_neg_eq_add]
  have hmon : D.Monic := by
    rw [hD]
    exact Polynomial.monic_X_sub_C (-1 : ℝ)
  have hf_eq : ((RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) / (RatFunc.X + 1) : RatFunc ℝ) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) N / algebraMap (Polynomial ℝ) (RatFunc ℝ) D := by
    simp [N, D]
  obtain ⟨hnum, hden⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop hmon).mpr hf_eq
  have hsq_num : Squarefree N := by
    have hderiv : Polynomial.derivative N = 3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
      dsimp [N]
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_one, Nat.cast_ofNat, map_ofNat]
      ring
    have h279 : (54 * Polynomial.X + 279) * N -
        (18 * Polynomial.X ^ 2 + 99 * Polynomial.X + 27) * Polynomial.derivative N =
        Polynomial.C (279 : ℝ) := by
      rw [hderiv]
      dsimp [N]
      simp only [map_ofNat]
      ring
    have hbez : (Polynomial.C (279⁻¹ : ℝ) * (54 * Polynomial.X + 279)) * N +
        (-(Polynomial.C (279⁻¹ : ℝ) * (18 * Polynomial.X ^ 2 + 99 * Polynomial.X + 27))) *
          Polynomial.derivative N = 1 := by
      calc (Polynomial.C (279⁻¹ : ℝ) * (54 * Polynomial.X + 279)) * N +
            (-(Polynomial.C (279⁻¹ : ℝ) * (18 * Polynomial.X ^ 2 + 99 * Polynomial.X + 27))) *
              Polynomial.derivative N
          = Polynomial.C (279⁻¹ : ℝ) * ((54 * Polynomial.X + 279) * N -
              (18 * Polynomial.X ^ 2 + 99 * Polynomial.X + 27) * Polynomial.derivative N) := by
            ring
        _ = Polynomial.C (279⁻¹ : ℝ) * Polynomial.C (279 : ℝ) := by rw [h279]
        _ = 1 := by rw [← Polynomial.C_mul]; norm_num
    exact ((Polynomial.separable_def N).mpr ⟨_, _, hbez⟩).squarefree
  have hsq_den : Squarefree D := by
    rw [hD]
    exact (Polynomial.irreducible_X_sub_C (-1 : ℝ)).squarefree
  have hquo : N / D = Polynomial.X ^ 2 := by
    rw [← Polynomial.divByMonic_eq_div N hmon]
    have hdiv : N %ₘ D + D * (N /ₘ D) = N := Polynomial.modByMonic_add_div N D
    have hN : N = D * Polynomial.X ^ 2 + 1 := by dsimp [N, D]; ring
    have hdiff : D * (N /ₘ D - Polynomial.X ^ 2) = 1 - N %ₘ D := by
      linear_combination hdiv - hN
    have hD_deg : D.degree = 1 := by rw [hD]; exact Polynomial.degree_X_sub_C (-1 : ℝ)
    have hmod_deg : (N %ₘ D).degree < 1 := by
      rw [← hD_deg]
      exact Polynomial.degree_modByMonic_lt N hmon
    have hsub_deg : (1 - N %ₘ D).degree < 1 :=
      (Polynomial.degree_sub_le 1 (N %ₘ D)).trans_lt
        (max_lt (Polynomial.degree_one_le.trans_lt (by decide)) hmod_deg)
    have hzero : N /ₘ D - Polynomial.X ^ 2 = 0 := by
      by_contra hne
      have hge : (1 : WithBot ℕ) ≤ (D * (N /ₘ D - Polynomial.X ^ 2)).degree := by
        rw [Polynomial.degree_mul, hD_deg]
        exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hne)
      rw [hdiff] at hge
      exact not_lt_of_ge hge hsub_deg
    exact sub_eq_zero.mp hzero
  have hnot_sq : ¬ Squarefree (Polynomial.X ^ 2 : Polynomial ℝ) := by
    intro hsq
    have hu : IsUnit (Polynomial.X : Polynomial ℝ) := hsq Polynomial.X (by rw [← sq])
    exact Polynomial.irreducible_X.not_isUnit hu
  refine ⟨hnum, hden, ?_, ?_, ?_, ?_⟩
  · rwa [hnum]
  · rwa [hden]
  · rwa [hnum, hden]
  · rwa [hnum, hden, hquo]

end Section5SquarefreeQuotient

section Section3TopologyGaps

/-! ### Gap 1: Parallel RC Unit Cannot Realize `D / s` (`d_i = 0`) -/

/-- Parallel RC circuit (`C || R`) from Section 3. -/
noncomputable def parallelRCCircuit (C : ℝ) (hC : C ≠ 0) (R : ℝ) : LCRCircuit ℝ :=
  .parallel (.elem (.capacitor C hC)) (.elem (.resistor R))

@[simp, grind =] theorem parallelRCCircuit_def (C : ℝ) (hC : C ≠ 0) (R : ℝ) :
    parallelRCCircuit C hC R = .parallel (.elem (.capacitor C hC)) (.elem (.resistor R)) := by rfl

private lemma one_add_C_mul_X_ne_zero (a : ℝ) :
    (1 + Polynomial.C a * Polynomial.X : Polynomial ℝ) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h
  simp at hc

private lemma cap_sum_eq {C : ℝ} (hC : C ≠ 0) (Z : RatFunc ℝ) :
    (RatFunc.X * RatFunc.C C)⁻¹ + Z =
      (1 + RatFunc.X * RatFunc.C C * Z) / (RatFunc.X * RatFunc.C C) := by
  have hXC : (RatFunc.X * RatFunc.C C : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC)
  rw [inv_eq_one_div, div_add' _ _ _ hXC]
  ring

private lemma cap_parallel_eq {C : ℝ} (hC : C ≠ 0) {Z : RatFunc ℝ}
    (hden : 1 + RatFunc.X * RatFunc.C C * Z ≠ 0) :
    (RatFunc.X * RatFunc.C C)⁻¹ * Z / ((RatFunc.X * RatFunc.C C)⁻¹ + Z) =
      Z / (1 + RatFunc.X * RatFunc.C C * Z) := by
  have hXC : (RatFunc.X * RatFunc.C C : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC)
  rw [cap_sum_eq hC Z, inv_eq_one_div, div_eq_div_iff (div_ne_zero hden hXC) hden]
  field_simp [hXC]

private lemma one_add_cap_res_ne_zero (C R : ℝ) :
    (1 + RatFunc.X * RatFunc.C C * RatFunc.C R : RatFunc ℝ) ≠ 0 := by
  have h : (1 + RatFunc.X * RatFunc.C C * RatFunc.C R : RatFunc ℝ) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 + Polynomial.C (C * R) * Polynomial.X) := by
    simp only [map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    ring
  rw [h]
  exact ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C * R))

private lemma rc_sum_ne_zero {C : ℝ} (hC : C ≠ 0) (R : ℝ) :
    (RatFunc.X * RatFunc.C C : RatFunc ℝ)⁻¹ + RatFunc.C R ≠ 0 := by
  rw [cap_sum_eq hC (RatFunc.C R)]
  exact div_ne_zero (one_add_cap_res_ne_zero C R)
    (mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC))

/-- Every parallel RC circuit (`C ≠ 0`, `R : ℝ`) is unconditionally parallel-admissible. -/
theorem parallelRCCircuit_parallelNonzero (C : ℝ) (hC : C ≠ 0) (R : ℝ) :
    (parallelRCCircuit C hC R).ParallelNonzero := by
  simp only [parallelRCCircuit_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_elem, LCRCircuit.impedance_elem, LCRElement.impedance_capacitor,
    LCRElement.impedance_resistor, true_and]
  exact rc_sum_ne_zero hC R

/-- Exact rational impedance `R / (1 + C * R * X)` of `parallelRCCircuit`. -/
theorem parallelRCCircuit_impedance (C : ℝ) (hC : C ≠ 0) (R : ℝ) :
    (parallelRCCircuit C hC R).impedance =
      RatFunc.C R / (1 + RatFunc.C (C * R) * RatFunc.X) := by
  simp only [parallelRCCircuit_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor]
  rw [cap_parallel_eq hC (one_add_cap_res_ne_zero C R)]
  congr 1
  simp only [map_mul]
  ring

/-- **Gap 1**: For all `C ≠ 0`, `R : ℝ`, and `D ≠ 0`, the parallel RC unit `C || R` never realizes
`D / X`. -/
theorem gap1_parallelRC_ne_div_X {C : ℝ} (hC : C ≠ 0) (R : ℝ) {D : ℝ} (hD : D ≠ 0) :
    (parallelRCCircuit C hC R).impedance ≠ RatFunc.C D / RatFunc.X := by
  rw [parallelRCCircuit_impedance C hC R]
  intro heq
  have heq' : algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C R) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 + Polynomial.C (C * R) * Polynomial.X) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C D) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X := by
    simpa using heq
  have hpoly := poly_eq_of_ratFunc_div_eq_div (one_add_C_mul_X_ne_zero (C * R))
    Polynomial.X_ne_zero heq'
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hpoly
  simp at hc0
  exact hD hc0.symm

/-! ### Gap 2: `RRC_type2` Configuration 1 Cannot Realize `B / (X^2 + a X + b)` (`A_i = 0`) -/

/-- `RRC_type2` Configuration 1 in right-associated parallel form `C₁ || (R₁ || (C₂ + R₂))`. -/
noncomputable def rrcConfig1Right (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) : LCRCircuit ℝ :=
  .parallel (.elem (.capacitor C₁ hC₁))
    (.parallel (.elem (.resistor R₁))
      (.series (.elem (.capacitor C₂ hC₂)) (.elem (.resistor R₂))))

/-- `RRC_type2` Configuration 1 in left-associated parallel form `(C₁ || R₁) || (C₂ + R₂)`. -/
noncomputable def rrcConfig1Left (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) : LCRCircuit ℝ :=
  .parallel
    (.parallel (.elem (.capacitor C₁ hC₁)) (.elem (.resistor R₁)))
    (.series (.elem (.capacitor C₂ hC₂)) (.elem (.resistor R₂)))

@[simp, grind =] theorem rrcConfig1Right_def (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ)
    (hC₂ : C₂ ≠ 0) (R₂ : ℝ) :
    rrcConfig1Right C₁ hC₁ R₁ C₂ hC₂ R₂ =
      .parallel (.elem (.capacitor C₁ hC₁))
        (.parallel (.elem (.resistor R₁))
          (.series (.elem (.capacitor C₂ hC₂)) (.elem (.resistor R₂)))) := by rfl

@[simp, grind =] theorem rrcConfig1Left_def (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ)
    (hC₂ : C₂ ≠ 0) (R₂ : ℝ) :
    rrcConfig1Left C₁ hC₁ R₁ C₂ hC₂ R₂ =
      .parallel
        (.parallel (.elem (.capacitor C₁ hC₁)) (.elem (.resistor R₁)))
        (.series (.elem (.capacitor C₂ hC₂)) (.elem (.resistor R₂))) := by rfl

private lemma coeff_quad (c₀ c₁ c₂ : ℝ) :
    let p : Polynomial ℝ := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2
    p.coeff 0 = c₀ ∧ p.coeff 1 = c₁ ∧ p.coeff 2 = c₂ ∧ p.coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private lemma coeff_cubic (c₀ c₁ c₂ c₃ : ℝ) :
    let p : Polynomial ℝ := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3
    p.coeff 0 = c₀ ∧ p.coeff 1 = c₁ ∧ p.coeff 2 = c₂ ∧ p.coeff 3 = c₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private noncomputable def rrcConfig1DenomPoly (C₁ R₁ C₂ R₂ : ℝ) : Polynomial ℝ :=
  Polynomial.C 1 + Polynomial.C (C₂ * (R₁ + R₂) + C₁ * R₁) * Polynomial.X +
    Polynomial.C (C₁ * C₂ * R₁ * R₂) * Polynomial.X ^ 2

private lemma rrcConfig1DenomPoly_ne_zero (C₁ R₁ C₂ R₂ : ℝ) :
    rrcConfig1DenomPoly C₁ R₁ C₂ R₂ ≠ 0 := by
  intro h
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h
  have hq0 : (rrcConfig1DenomPoly C₁ R₁ C₂ R₂).coeff 0 = 1 :=
    (coeff_quad 1 (C₂ * (R₁ + R₂) + C₁ * R₁) (C₁ * C₂ * R₁ * R₂)).1
  rw [hq0, Polynomial.coeff_zero] at hc0
  norm_num at hc0

private lemma monic_quadratic_ne_zero (a b : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℝ) ≠ 0 := by
  intro h
  have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h
  simp at hc2

private lemma rrcConfig1_inner_right_sum_eq {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₁ R₂ : ℝ) :
    RatFunc.C R₁ + ((RatFunc.X * RatFunc.C C₂)⁻¹ + RatFunc.C R₂) =
      (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X) / (RatFunc.X * RatFunc.C C₂) := by
  rw [add_comm (RatFunc.C R₁), add_assoc, ← map_add, add_comm R₂ R₁,
    cap_sum_eq hC₂ (RatFunc.C (R₁ + R₂))]
  congr 1
  simp only [map_mul]
  ring

private lemma rrcConfig1_inner_right_ne_zero {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₁ R₂ : ℝ) :
    RatFunc.C R₁ + ((RatFunc.X * RatFunc.C C₂)⁻¹ + RatFunc.C R₂) ≠ 0 := by
  rw [rrcConfig1_inner_right_sum_eq hC₂ R₁ R₂]
  have hnum : (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X : RatFunc ℝ) ≠ 0 := by
    simpa [map_mul, map_add] using
      ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C₂ * (R₁ + R₂)))
  exact div_ne_zero hnum (mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₂))

private lemma rrcConfig1_inner_right_imp {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₁ R₂ : ℝ) :
    RatFunc.C R₁ * ((RatFunc.X * RatFunc.C C₂)⁻¹ + RatFunc.C R₂) /
        (RatFunc.C R₁ + ((RatFunc.X * RatFunc.C C₂)⁻¹ + RatFunc.C R₂)) =
      RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
        (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X) := by
  have hXC₂ : (RatFunc.X * RatFunc.C C₂ : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₂)
  have hlin : (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X : RatFunc ℝ) ≠ 0 := by
    simpa [map_mul, map_add] using
      ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C₂ * (R₁ + R₂)))
  rw [rrcConfig1_inner_right_sum_eq hC₂ R₁ R₂, cap_sum_eq hC₂ (RatFunc.C R₂),
    div_eq_div_iff (div_ne_zero hlin hXC₂) hlin]
  simp only [map_mul]
  field_simp [hXC₂]

private lemma rrcConfig1_cap1_prod_eq (C₁ R₁ C₂ R₂ : ℝ) :
    1 + RatFunc.X * RatFunc.C C₁ *
        (RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
          (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X)) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig1DenomPoly C₁ R₁ C₂ R₂) /
        (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X) := by
  have hlin : (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X : RatFunc ℝ) ≠ 0 := by
    simpa [map_mul, map_add] using
      ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C₂ * (R₁ + R₂)))
  rw [eq_div_iff hlin, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hlin]
  simp only [rrcConfig1DenomPoly, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  ring

private lemma rrcConfig1_cap1_prod_ne_zero (C₁ R₁ C₂ R₂ : ℝ) :
    1 + RatFunc.X * RatFunc.C C₁ *
        (RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
          (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X)) ≠ 0 := by
  have hlin : (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X : RatFunc ℝ) ≠ 0 := by
    simpa [map_mul, map_add] using
      ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C₂ * (R₁ + R₂)))
  have hden := ratFunc_algebraMap_ne_zero (rrcConfig1DenomPoly_ne_zero C₁ R₁ C₂ R₂)
  rw [rrcConfig1_cap1_prod_eq C₁ R₁ C₂ R₂]
  exact div_ne_zero hden hlin

private lemma rrcConfig1_left_sum_eq (C₁ R₁ : ℝ) {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₂ : ℝ) :
    RatFunc.C R₁ / (1 + RatFunc.X * RatFunc.C C₁ * RatFunc.C R₁) +
        (1 + RatFunc.X * RatFunc.C C₂ * RatFunc.C R₂) / (RatFunc.X * RatFunc.C C₂) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig1DenomPoly C₁ R₁ C₂ R₂) /
        ((1 + RatFunc.X * RatFunc.C C₁ * RatFunc.C R₁) * (RatFunc.X * RatFunc.C C₂)) := by
  have hlin₁ := one_add_cap_res_ne_zero C₁ R₁
  have hXC₂ : (RatFunc.X * RatFunc.C C₂ : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₂)
  rw [div_add_div _ _ hlin₁ hXC₂]
  congr 1
  simp only [rrcConfig1DenomPoly, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  ring

/-- Every right-associated `RRC_type2` Configuration 1 circuit (`C₁ ≠ 0`, `C₂ ≠ 0`) is
unconditionally parallel-admissible. -/
theorem rrcConfig1Right_parallelNonzero (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) : (rrcConfig1Right C₁ hC₁ R₁ C₂ hC₂ R₂).ParallelNonzero := by
  simp only [rrcConfig1Right_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_series, LCRCircuit.parallelNonzero_elem,
    LCRCircuit.impedance_parallel, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, true_and]
  refine ⟨rrcConfig1_inner_right_ne_zero hC₂ R₁ R₂, ?_⟩
  rw [rrcConfig1_inner_right_imp hC₂ R₁ R₂, cap_sum_eq hC₁]
  exact div_ne_zero (rrcConfig1_cap1_prod_ne_zero C₁ R₁ C₂ R₂)
    (mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₁))

/-- Every left-associated `RRC_type2` Configuration 1 circuit (`C₁ ≠ 0`, `C₂ ≠ 0`) is
unconditionally parallel-admissible. -/
theorem rrcConfig1Left_parallelNonzero (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) : (rrcConfig1Left C₁ hC₁ R₁ C₂ hC₂ R₂).ParallelNonzero := by
  simp only [rrcConfig1Left_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_series, LCRCircuit.parallelNonzero_elem,
    LCRCircuit.impedance_parallel, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, true_and]
  have hlin₁ := one_add_cap_res_ne_zero C₁ R₁
  have hden := ratFunc_algebraMap_ne_zero (rrcConfig1DenomPoly_ne_zero C₁ R₁ C₂ R₂)
  have hXC₂ : (RatFunc.X * RatFunc.C C₂ : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₂)
  refine ⟨rc_sum_ne_zero hC₁ R₁, ?_⟩
  rw [cap_parallel_eq hC₁ hlin₁, cap_sum_eq hC₂ (RatFunc.C R₂),
    rrcConfig1_left_sum_eq C₁ R₁ hC₂ R₂]
  exact div_ne_zero hden (mul_ne_zero hlin₁ hXC₂)

/-- Exact impedance of `rrcConfig1Right`. -/
theorem rrcConfig1Right_impedance (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) :
    (rrcConfig1Right C₁ hC₁ R₁ C₂ hC₂ R₂).impedance =
      RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
        (1 + RatFunc.C (C₂ * (R₁ + R₂) + C₁ * R₁) * RatFunc.X +
          RatFunc.C (C₁ * C₂ * R₁ * R₂) * RatFunc.X ^ 2) := by
  have hlin : (1 + RatFunc.C (C₂ * (R₁ + R₂)) * RatFunc.X : RatFunc ℝ) ≠ 0 := by
    simpa [map_mul, map_add] using
      ratFunc_algebraMap_ne_zero (one_add_C_mul_X_ne_zero (C₂ * (R₁ + R₂)))
  simp only [rrcConfig1Right_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_series,
    LCRCircuit.impedance_elem, LCRElement.impedance_capacitor, LCRElement.impedance_resistor]
  rw [rrcConfig1_inner_right_imp hC₂ R₁ R₂,
    cap_parallel_eq hC₁ (rrcConfig1_cap1_prod_ne_zero C₁ R₁ C₂ R₂),
    rrcConfig1_cap1_prod_eq C₁ R₁ C₂ R₂, div_div_eq_mul_div, div_mul_cancel₀ _ hlin]
  congr 1
  simp only [rrcConfig1DenomPoly, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]

/-- Exact impedance of `rrcConfig1Left` (coinciding with `rrcConfig1Right`). -/
theorem rrcConfig1Left_impedance (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁ : ℝ) (C₂ : ℝ) (hC₂ : C₂ ≠ 0)
    (R₂ : ℝ) :
    (rrcConfig1Left C₁ hC₁ R₁ C₂ hC₂ R₂).impedance =
      RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
        (1 + RatFunc.C (C₂ * (R₁ + R₂) + C₁ * R₁) * RatFunc.X +
          RatFunc.C (C₁ * C₂ * R₁ * R₂) * RatFunc.X ^ 2) := by
  have hlin₁ := one_add_cap_res_ne_zero C₁ R₁
  have hXC₂ : (RatFunc.X * RatFunc.C C₂ : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₂)
  have hden : (1 + RatFunc.C (C₂ * (R₁ + R₂) + C₁ * R₁) * RatFunc.X +
      RatFunc.C (C₁ * C₂ * R₁ * R₂) * RatFunc.X ^ 2 : RatFunc ℝ) ≠ 0 := by
    simpa [rrcConfig1DenomPoly] using
      ratFunc_algebraMap_ne_zero (rrcConfig1DenomPoly_ne_zero C₁ R₁ C₂ R₂)
  have hden' := ratFunc_algebraMap_ne_zero (rrcConfig1DenomPoly_ne_zero C₁ R₁ C₂ R₂)
  simp only [rrcConfig1Left_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_series,
    LCRCircuit.impedance_elem, LCRElement.impedance_capacitor, LCRElement.impedance_resistor]
  rw [cap_parallel_eq hC₁ hlin₁, cap_sum_eq hC₂ (RatFunc.C R₂),
    rrcConfig1_left_sum_eq C₁ R₁ hC₂ R₂,
    div_eq_div_iff (div_ne_zero hden' (mul_ne_zero hlin₁ hXC₂)) hden]
  field_simp [hlin₁, hXC₂]
  simp only [rrcConfig1DenomPoly, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  ring

private lemma rrcConfig1_impedance_ne_const_div_quadratic (C₁ R₁ : ℝ) {C₂ : ℝ} (hC₂ : C₂ ≠ 0)
    (R₂ a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    RatFunc.C R₁ * (1 + RatFunc.C (C₂ * R₂) * RatFunc.X) /
        (1 + RatFunc.C (C₂ * (R₁ + R₂) + C₁ * R₁) * RatFunc.X +
          RatFunc.C (C₁ * C₂ * R₁ * R₂) * RatFunc.X ^ 2) ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  intro heq
  have heq' : algebraMap (Polynomial ℝ) (RatFunc ℝ)
        (Polynomial.C R₁ * (1 + Polynomial.C (C₂ * R₂) * Polynomial.X)) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig1DenomPoly C₁ R₁ C₂ R₂) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C B) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ)
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simpa only [rrcConfig1DenomPoly, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C] using heq
  have hpoly := poly_eq_of_ratFunc_div_eq_div (rrcConfig1DenomPoly_ne_zero C₁ R₁ C₂ R₂)
    (monic_quadratic_ne_zero a b) heq'
  have hl_eq : Polynomial.C R₁ * (1 + Polynomial.C (C₂ * R₂) * Polynomial.X) *
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) =
      Polynomial.C (R₁ * b) + Polynomial.C (R₁ * a + R₁ * (C₂ * R₂) * b) * Polynomial.X +
        Polynomial.C (R₁ + R₁ * (C₂ * R₂) * a) * Polynomial.X ^ 2 +
        Polynomial.C (R₁ * (C₂ * R₂)) * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul]
    ring
  have hquad := coeff_quad 1 (C₂ * (R₁ + R₂) + C₁ * R₁) (C₁ * C₂ * R₁ * R₂)
  have hcub := coeff_cubic (R₁ * b) (R₁ * a + R₁ * (C₂ * R₂) * b)
    (R₁ + R₁ * (C₂ * R₂) * a) (R₁ * (C₂ * R₂))
  have hc3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hpoly
  rw [hl_eq, hcub.2.2.2, Polynomial.coeff_C_mul] at hc3
  change R₁ * (C₂ * R₂) = B * (rrcConfig1DenomPoly C₁ R₁ C₂ R₂).coeff 3 at hc3
  rw [show (rrcConfig1DenomPoly C₁ R₁ C₂ R₂).coeff 3 = 0 from hquad.2.2.2, mul_zero] at hc3
  have hR₁_or_R₂ : R₁ = 0 ∨ R₂ = 0 := by
    rcases mul_eq_zero.mp hc3 with hR₁ | h2
    · exact .inl hR₁
    · exact .inr ((mul_eq_zero.mp h2).resolve_left hC₂)
  have hR₁_zero : R₁ = 0 := by
    rcases hR₁_or_R₂ with hR₁ | hR₂
    · exact hR₁
    · subst hR₂
      have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hpoly
      rw [hl_eq, hcub.2.2.1, Polynomial.coeff_C_mul] at hc2
      change R₁ + R₁ * (C₂ * 0) * a = B * (rrcConfig1DenomPoly C₁ R₁ C₂ 0).coeff 2 at hc2
      have hq2 := (coeff_quad 1 (C₂ * (R₁ + 0) + C₁ * R₁) (C₁ * C₂ * R₁ * 0)).2.2.1
      change (rrcConfig1DenomPoly C₁ R₁ C₂ 0).coeff 2 = C₁ * C₂ * R₁ * 0 at hq2
      rw [hq2] at hc2
      linarith
  subst hR₁_zero
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hpoly
  rw [hl_eq, hcub.1, Polynomial.coeff_C_mul] at hc0
  change 0 * b = B * (rrcConfig1DenomPoly C₁ 0 C₂ R₂).coeff 0 at hc0
  have hq0 := (coeff_quad 1 (C₂ * (0 + R₂) + C₁ * 0) (C₁ * C₂ * 0 * R₂)).1
  change (rrcConfig1DenomPoly C₁ 0 C₂ R₂).coeff 0 = 1 at hq0
  rw [hq0, zero_mul, mul_one] at hc0
  exact hB hc0.symm

/-- **Gap 2 (right-associated)**: For all `C₁ ≠ 0`, `C₂ ≠ 0`, `R₁ R₂ a b : ℝ`, and `B ≠ 0`,
`RRC_type2` Configuration 1 (`C₁ || (R₁ || (C₂ + R₂))`) never realizes `B / (X^2 + a X + b)`. -/
theorem gap2_rrcConfig1Right_ne_const_div_quadratic {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁ : ℝ)
    {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₂ a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    (rrcConfig1Right C₁ hC₁ R₁ C₂ hC₂ R₂).impedance ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  rw [rrcConfig1Right_impedance]
  exact rrcConfig1_impedance_ne_const_div_quadratic C₁ R₁ hC₂ R₂ a hB

/-- **Gap 2 (left-associated)**: For all `C₁ ≠ 0`, `C₂ ≠ 0`, `R₁ R₂ a b : ℝ`, and `B ≠ 0`,
`RRC_type2` Configuration 1 (`(C₁ || R₁) || (C₂ + R₂)`) never realizes `B / (X^2 + a X + b)`. -/
theorem gap2_rrcConfig1Left_ne_const_div_quadratic {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁ : ℝ)
    {C₂ : ℝ} (hC₂ : C₂ ≠ 0) (R₂ a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    (rrcConfig1Left C₁ hC₁ R₁ C₂ hC₂ R₂).impedance ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  rw [rrcConfig1Left_impedance]
  exact rrcConfig1_impedance_ne_const_div_quadratic C₁ R₁ hC₂ R₂ a hB

/-! ### Gap 3: `RRC_type2` Config 2 Cannot Realize `B / (X^2 + a X + b)` or `X / (X^2 + 1)` -/

/-- `RRC_type2` Configuration 2 in right-associated parallel form `C₁ || (R₁' || (L₁' + R₂'))`. -/
noncomputable def rrcConfig2Right (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ) : LCRCircuit ℝ :=
  .parallel (.elem (.capacitor C₁ hC₁))
    (.parallel (.elem (.resistor R₁'))
      (.series (.elem (.inductor L₁')) (.elem (.resistor R₂'))))

/-- `RRC_type2` Configuration 2 in left-associated parallel form `(C₁ || R₁') || (L₁' + R₂')`. -/
noncomputable def rrcConfig2Left (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ) : LCRCircuit ℝ :=
  .parallel
    (.parallel (.elem (.capacitor C₁ hC₁)) (.elem (.resistor R₁')))
    (.series (.elem (.inductor L₁')) (.elem (.resistor R₂')))

@[simp, grind =] theorem rrcConfig2Right_def (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ) :
    rrcConfig2Right C₁ hC₁ R₁' L₁' R₂' =
      .parallel (.elem (.capacitor C₁ hC₁))
        (.parallel (.elem (.resistor R₁'))
          (.series (.elem (.inductor L₁')) (.elem (.resistor R₂')))) := by rfl

@[simp, grind =] theorem rrcConfig2Left_def (C₁ : ℝ) (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ) :
    rrcConfig2Left C₁ hC₁ R₁' L₁' R₂' =
      .parallel
        (.parallel (.elem (.capacitor C₁ hC₁)) (.elem (.resistor R₁')))
        (.series (.elem (.inductor L₁')) (.elem (.resistor R₂'))) := by rfl

private noncomputable def rrcConfig2DenomPoly (C₁ R₁' L₁' R₂' : ℝ) : Polynomial ℝ :=
  Polynomial.C (R₁' + R₂') + Polynomial.C (L₁' + C₁ * R₁' * R₂') * Polynomial.X +
    Polynomial.C (C₁ * R₁' * L₁') * Polynomial.X ^ 2

private lemma rrcConfig2DenomPoly_ne_zero_of_ne_zero {C₁ : ℝ} (hC₁ : C₁ ≠ 0) {R₁' : ℝ}
    (hR₁' : R₁' ≠ 0) (L₁' R₂' : ℝ) :
    rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0 := by
  intro h
  have hquad := coeff_quad (R₁' + R₂') (L₁' + C₁ * R₁' * R₂') (C₁ * R₁' * L₁')
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h
  have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h
  have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h
  rw [show (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 0 = R₁' + R₂' from hquad.1,
    Polynomial.coeff_zero] at hc0
  rw [show (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 1 = L₁' + C₁ * R₁' * R₂' from hquad.2.1,
    Polynomial.coeff_zero] at hc1
  rw [show (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 2 = C₁ * R₁' * L₁' from hquad.2.2.1,
    Polynomial.coeff_zero] at hc2
  have hL : L₁' = 0 := (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero hC₁ hR₁')
  subst hL
  rw [zero_add] at hc1
  have hR₂ : R₂' = 0 := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hC₁ hR₁')
  subst hR₂
  rw [add_zero] at hc0
  exact hR₁' hc0

private lemma rrcConfig2_outer_left_sum_eq {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ) :
    (RatFunc.X * RatFunc.C C₁)⁻¹ * RatFunc.C R₁' /
          ((RatFunc.X * RatFunc.C C₁)⁻¹ + RatFunc.C R₁') +
        (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') /
        (1 + RatFunc.X * RatFunc.C C₁ * RatFunc.C R₁') := by
  have hlin₁ := one_add_cap_res_ne_zero C₁ R₁'
  rw [cap_parallel_eq hC₁ hlin₁, div_add' _ _ _ hlin₁]
  congr 1
  simp only [rrcConfig2DenomPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  ring

/-- Left-associated `RRC_type2` Configuration 2 is automatically parallel-admissible whenever
`C₁ ≠ 0` and `R₁' ≠ 0`. -/
theorem rrcConfig2Left_parallelNonzero_of_ne_zero {C₁ : ℝ} (hC₁ : C₁ ≠ 0) {R₁' : ℝ}
    (hR₁' : R₁' ≠ 0) (L₁' R₂' : ℝ) :
    (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').ParallelNonzero := by
  simp only [rrcConfig2Left_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_series, LCRCircuit.parallelNonzero_elem,
    LCRCircuit.impedance_parallel, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, LCRElement.impedance_inductor,
    true_and]
  have hden := ratFunc_algebraMap_ne_zero (rrcConfig2DenomPoly_ne_zero_of_ne_zero hC₁ hR₁' L₁' R₂')
  refine ⟨rc_sum_ne_zero hC₁ R₁', ?_⟩
  rw [rrcConfig2_outer_left_sum_eq hC₁ R₁' L₁' R₂']
  exact div_ne_zero hden (one_add_cap_res_ne_zero C₁ R₁')

private lemma rrcConfig2Right_denom_and_impedance {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ)
    (hpn : (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) :
    rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0 ∧
      (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').impedance =
        RatFunc.C R₁' * (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') := by
  simp only [rrcConfig2Right_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_series, LCRCircuit.parallelNonzero_elem,
    LCRCircuit.impedance_parallel, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, LCRElement.impedance_inductor,
    true_and] at hpn
  obtain ⟨hinner, houter⟩ := hpn
  have hXC₁ : (RatFunc.X * RatFunc.C C₁ : RatFunc ℝ) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hC₁)
  have houter_rew : (RatFunc.X * RatFunc.C C₁)⁻¹ +
        RatFunc.C R₁' * (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') /
          (RatFunc.C R₁' + (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂')) =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') /
        (RatFunc.X * RatFunc.C C₁ *
          (RatFunc.C R₁' + (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂'))) := by
    rw [cap_sum_eq hC₁, div_eq_div_iff hXC₁ (mul_ne_zero hXC₁ hinner)]
    field_simp [hXC₁, hinner]
    simp only [rrcConfig2DenomPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    ring
  have houter' : algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') /
        (RatFunc.X * RatFunc.C C₁ *
          (RatFunc.C R₁' + (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂'))) ≠ 0 := by
    rwa [← houter_rew]
  have hdenC : algebraMap (Polynomial ℝ) (RatFunc ℝ)
      (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') ≠ 0 := by
    intro h0
    rw [h0, zero_div] at houter'
    exact houter' rfl
  have hden : rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0 := fun h ↦ by
    apply hdenC
    rw [h, map_zero]
  refine ⟨hden, ?_⟩
  simp only [rrcConfig2Right_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_series,
    LCRCircuit.impedance_elem, LCRElement.impedance_capacitor, LCRElement.impedance_resistor,
    LCRElement.impedance_inductor]
  rw [houter_rew, inv_eq_one_div, div_eq_div_iff houter' hdenC]
  field_simp [hXC₁, hinner]

private lemma rrcConfig2Left_denom_and_impedance {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ)
    (hpn : (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) :
    rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0 ∧
      (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').impedance =
        RatFunc.C R₁' * (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') := by
  simp only [rrcConfig2Left_def, LCRCircuit.parallelNonzero_parallel,
    LCRCircuit.parallelNonzero_series, LCRCircuit.parallelNonzero_elem,
    LCRCircuit.impedance_parallel, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, LCRElement.impedance_inductor,
    true_and] at hpn
  obtain ⟨_, houter⟩ := hpn
  have hlin₁ := one_add_cap_res_ne_zero C₁ R₁'
  have houter' : algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') /
        (1 + RatFunc.X * RatFunc.C C₁ * RatFunc.C R₁') ≠ 0 := by
    rwa [← rrcConfig2_outer_left_sum_eq hC₁ R₁' L₁' R₂']
  have hdenC : algebraMap (Polynomial ℝ) (RatFunc ℝ)
      (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') ≠ 0 := by
    intro h0
    rw [h0, zero_div] at houter'
    exact houter' rfl
  have hden : rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0 := fun h ↦ by
    apply hdenC
    rw [h, map_zero]
  refine ⟨hden, ?_⟩
  simp only [rrcConfig2Left_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_series,
    LCRCircuit.impedance_elem, LCRElement.impedance_capacitor, LCRElement.impedance_resistor,
    LCRElement.impedance_inductor]
  rw [rrcConfig2_outer_left_sum_eq hC₁ R₁' L₁' R₂', cap_parallel_eq hC₁ hlin₁]
  rw [div_eq_div_iff (div_ne_zero hdenC hlin₁) hdenC]
  field_simp [hlin₁]

private lemma rrcConfig2_impedance_ne_const_div_quadratic (C₁ R₁' L₁' R₂' : ℝ)
    (hden : rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0) (a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    RatFunc.C R₁' * (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  intro heq
  have heq' : algebraMap (Polynomial ℝ) (RatFunc ℝ)
        (Polynomial.C R₁' * (Polynomial.X * Polynomial.C L₁' + Polynomial.C R₂')) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C B) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ)
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simpa only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using heq
  have hpoly := poly_eq_of_ratFunc_div_eq_div hden (monic_quadratic_ne_zero a b) heq'
  have hl_eq : Polynomial.C R₁' * (Polynomial.X * Polynomial.C L₁' + Polynomial.C R₂') *
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) =
      Polynomial.C (R₁' * R₂' * b) + Polynomial.C (R₁' * R₂' * a + R₁' * L₁' * b) * Polynomial.X +
        Polynomial.C (R₁' * R₂' + R₁' * L₁' * a) * Polynomial.X ^ 2 +
        Polynomial.C (R₁' * L₁') * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul]
    ring
  have hquad := coeff_quad (R₁' + R₂') (L₁' + C₁ * R₁' * R₂') (C₁ * R₁' * L₁')
  have hcub := coeff_cubic (R₁' * R₂' * b) (R₁' * R₂' * a + R₁' * L₁' * b)
    (R₁' * R₂' + R₁' * L₁' * a) (R₁' * L₁')
  have hc3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hpoly
  rw [hl_eq, hcub.2.2.2, Polynomial.coeff_C_mul] at hc3
  change R₁' * L₁' = B * (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 3 at hc3
  rw [show (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 3 = 0 from hquad.2.2.2, mul_zero] at hc3
  have hlhs_zero : Polynomial.C R₁' * (Polynomial.X * Polynomial.C L₁' + Polynomial.C R₂') = 0 := by
    rcases mul_eq_zero.mp hc3 with hR | hL
    · simp [hR]
    · subst hL
      have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hpoly
      rw [hl_eq, hcub.2.2.1, Polynomial.coeff_C_mul] at hc2
      change R₁' * R₂' + R₁' * 0 * a = B * (rrcConfig2DenomPoly C₁ R₁' 0 R₂').coeff 2 at hc2
      have hq2 := (coeff_quad (R₁' + R₂') (0 + C₁ * R₁' * R₂') (C₁ * R₁' * 0)).2.2.1
      change (rrcConfig2DenomPoly C₁ R₁' 0 R₂').coeff 2 = C₁ * R₁' * 0 at hq2
      rw [hq2] at hc2
      have hprod : R₁' * R₂' = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hR | hR₂
      · simp [hR]
      · simp [hR₂]
  rw [hlhs_zero, zero_mul] at hpoly
  have hB0 : Polynomial.C B = 0 ∨ rrcConfig2DenomPoly C₁ R₁' L₁' R₂' = 0 :=
    mul_eq_zero.mp hpoly.symm
  rcases hB0 with hCB | hden0
  · exact hB (Polynomial.C_eq_zero.mp hCB)
  · exact hden hden0

private lemma rrcConfig2_impedance_ne_X_div_sq_add_one (C₁ R₁' L₁' R₂' : ℝ)
    (hden : rrcConfig2DenomPoly C₁ R₁' L₁' R₂' ≠ 0) :
    RatFunc.C R₁' * (RatFunc.X * RatFunc.C L₁' + RatFunc.C R₂') /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') ≠
      RatFunc.X / (RatFunc.X ^ 2 + 1) := by
  intro heq
  have hq : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := by
    simpa using monic_quadratic_ne_zero (0 : ℝ) 1
  have heq' : algebraMap (Polynomial ℝ) (RatFunc ℝ)
        (Polynomial.C R₁' * (Polynomial.X * Polynomial.C L₁' + Polynomial.C R₂')) /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (rrcConfig2DenomPoly C₁ R₁' L₁' R₂') =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 + 1) := by
    simpa only [map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C] using heq
  have hpoly := poly_eq_of_ratFunc_div_eq_div hden hq heq'
  have hl_eq : Polynomial.C R₁' * (Polynomial.X * Polynomial.C L₁' + Polynomial.C R₂') *
      (Polynomial.X ^ 2 + 1) =
      Polynomial.C (R₁' * R₂') + Polynomial.C (R₁' * L₁') * Polynomial.X +
        Polynomial.C (R₁' * R₂') * Polynomial.X ^ 2 +
        Polynomial.C (R₁' * L₁') * Polynomial.X ^ 3 := by
    simp only [map_mul]
    ring
  have hquad := coeff_quad (R₁' + R₂') (L₁' + C₁ * R₁' * R₂') (C₁ * R₁' * L₁')
  have hcub := coeff_cubic (R₁' * R₂') (R₁' * L₁') (R₁' * R₂') (R₁' * L₁')
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hpoly
  rw [hl_eq, hcub.1, Polynomial.coeff_X_mul_zero] at hc0
  have hR₁R₂ : R₁' = 0 ∨ R₂' = 0 := mul_eq_zero.mp hc0
  have hq1 : (rrcConfig2DenomPoly C₁ R₁' L₁' R₂').coeff 1 = L₁' + C₁ * R₁' * R₂' := hquad.2.1
  have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hpoly
  rw [hl_eq, hcub.2.2.1, Polynomial.coeff_X_mul, hq1, hc0, mul_assoc, hc0, mul_zero,
    add_zero] at hc2
  have hL0 : L₁' = 0 := hc2.symm
  subst hL0
  have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hpoly
  rw [hl_eq, hcub.2.1, Polynomial.coeff_X_mul] at hc1
  have hq0 := (coeff_quad (R₁' + R₂') (0 + C₁ * R₁' * R₂') (C₁ * R₁' * 0)).1
  change (rrcConfig2DenomPoly C₁ R₁' 0 R₂').coeff 0 = R₁' + R₂' at hq0
  rw [hq0] at hc1
  rcases hR₁R₂ with hR₁ | hR₂
  · subst hR₁
    have hR₂ : R₂' = 0 := by simpa using hc1.symm
    subst hR₂
    apply hden
    simp [rrcConfig2DenomPoly]
  · subst hR₂
    have hR₁ : R₁' = 0 := by simpa using hc1.symm
    subst hR₁
    apply hden
    simp [rrcConfig2DenomPoly]

/-- **Gap 3 (`A = 0`, right-associated)**: For all `C₁ ≠ 0`, `R₁' L₁' R₂' a b : ℝ`, and `B ≠ 0`,
any parallel-admissible `RRC_type2` Configuration 2 (`C₁ || (R₁' || (L₁' + R₂'))`) never realizes
`B / (X^2 + a X + b)`. -/
theorem gap3_rrcConfig2Right_ne_const_div_quadratic {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ)
    (hpn : (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) (a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').impedance ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  obtain ⟨hden, himp⟩ := rrcConfig2Right_denom_and_impedance hC₁ R₁' L₁' R₂' hpn
  rw [himp]
  exact rrcConfig2_impedance_ne_const_div_quadratic C₁ R₁' L₁' R₂' hden a hB

/-- **Gap 3 (`A = 0`, left-associated, general)**: For all `C₁ ≠ 0`, `R₁' L₁' R₂' a b : ℝ`, and
`B ≠ 0`, any parallel-admissible `RRC_type2` Configuration 2 (`(C₁ || R₁') || (L₁' + R₂')`) never
realizes `B / (X^2 + a X + b)`. -/
theorem gap3_rrcConfig2Left_ne_const_div_quadratic_of_parallelNonzero {C₁ : ℝ} (hC₁ : C₁ ≠ 0)
    (R₁' L₁' R₂' : ℝ) (hpn : (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) (a : ℝ)
    {B b : ℝ} (hB : B ≠ 0) :
    (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').impedance ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  obtain ⟨hden, himp⟩ := rrcConfig2Left_denom_and_impedance hC₁ R₁' L₁' R₂' hpn
  rw [himp]
  exact rrcConfig2_impedance_ne_const_div_quadratic C₁ R₁' L₁' R₂' hden a hB

/-- **Gap 3 (`A = 0`, left-associated, `R₁' ≠ 0`)**: For all `C₁ ≠ 0`, `R₁' ≠ 0`, `L₁' R₂' a b : ℝ`,
and `B ≠ 0`, `(C₁ || R₁') || (L₁' + R₂')` never realizes `B / (X^2 + a X + b)`. -/
theorem gap3_rrcConfig2Left_ne_const_div_quadratic {C₁ : ℝ} (hC₁ : C₁ ≠ 0) {R₁' : ℝ}
    (hR₁' : R₁' ≠ 0) (L₁' R₂' a : ℝ) {B b : ℝ} (hB : B ≠ 0) :
    (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').impedance ≠
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) :=
  gap3_rrcConfig2Left_ne_const_div_quadratic_of_parallelNonzero hC₁ R₁' L₁' R₂'
    (rrcConfig2Left_parallelNonzero_of_ne_zero hC₁ hR₁' L₁' R₂') a hB

/-- **Gap 3 (`A a - B = 0`, right-associated)**: For all `C₁ ≠ 0` and `R₁' L₁' R₂' : ℝ`, any
parallel-admissible `RRC_type2` Configuration 2 (`C₁ || (R₁' || (L₁' + R₂'))`) never realizes
`X / (X^2 + 1)`. -/
theorem gap3_rrcConfig2Right_ne_X_div_sq_add_one {C₁ : ℝ} (hC₁ : C₁ ≠ 0) (R₁' L₁' R₂' : ℝ)
    (hpn : (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) :
    (rrcConfig2Right C₁ hC₁ R₁' L₁' R₂').impedance ≠ RatFunc.X / (RatFunc.X ^ 2 + 1) := by
  obtain ⟨hden, himp⟩ := rrcConfig2Right_denom_and_impedance hC₁ R₁' L₁' R₂' hpn
  rw [himp]
  exact rrcConfig2_impedance_ne_X_div_sq_add_one C₁ R₁' L₁' R₂' hden

/-- **Gap 3 (`A a - B = 0`, left-associated, general)**: For all `C₁ ≠ 0` and `R₁' L₁' R₂' : ℝ`,
any parallel-admissible `(C₁ || R₁') || (L₁' + R₂')` never realizes `X / (X^2 + 1)`. -/
theorem gap3_rrcConfig2Left_ne_X_div_sq_add_one_of_parallelNonzero {C₁ : ℝ} (hC₁ : C₁ ≠ 0)
    (R₁' L₁' R₂' : ℝ) (hpn : (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').ParallelNonzero) :
    (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').impedance ≠ RatFunc.X / (RatFunc.X ^ 2 + 1) := by
  obtain ⟨hden, himp⟩ := rrcConfig2Left_denom_and_impedance hC₁ R₁' L₁' R₂' hpn
  rw [himp]
  exact rrcConfig2_impedance_ne_X_div_sq_add_one C₁ R₁' L₁' R₂' hden

/-- **Gap 3 (`A a - B = 0`, left-associated, `R₁' ≠ 0`)**: For all `C₁ ≠ 0`, `R₁' ≠ 0`, and
`L₁' R₂' : ℝ`, `(C₁ || R₁') || (L₁' + R₂')` never realizes `X / (X^2 + 1)`. -/
theorem gap3_rrcConfig2Left_ne_X_div_sq_add_one {C₁ : ℝ} (hC₁ : C₁ ≠ 0) {R₁' : ℝ}
    (hR₁' : R₁' ≠ 0) (L₁' R₂' : ℝ) :
    (rrcConfig2Left C₁ hC₁ R₁' L₁' R₂').impedance ≠ RatFunc.X / (RatFunc.X ^ 2 + 1) :=
  gap3_rrcConfig2Left_ne_X_div_sq_add_one_of_parallelNonzero hC₁ R₁' L₁' R₂'
    (rrcConfig2Left_parallelNonzero_of_ne_zero hC₁ hR₁' L₁' R₂')

end Section3TopologyGaps

end Papers.arxiv_2609_06047
