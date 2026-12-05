module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29748.Defs
public import Papers.arxiv_2609_29748.Estimates
public import Papers.arxiv_2609_29748.StieltjesEstimate
public import Papers.arxiv_2609_29748.MainTheorem
public import Papers.arxiv_2609_29748.AbelianGroupClass
public import Papers.arxiv_2609_29748.AbelianGroups
public import Papers.arxiv_2609_29748.SemisimpleRingClass
public import Papers.arxiv_2609_29748.SemisimpleRingZeta
public import Papers.arxiv_2609_29748.SemisimpleRings
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth Elements in Arithmetic Semigroups (`arXiv:2609.29748`)

Root entry point re-exporting all modules of the Lean 4 formalization of Giovanna De Lauri,
Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`),
under standard Lean axioms.

## Main declarations

- `smoothCount_isEquivalent_of_satisfiesAxiomA`: asymptotic `(1 + o(1))` form of Theorem 4.1
  $\Psi_G(x, y) \sim A_0 x^\delta \rho(\log x / \log y)$
- `exists_abs_smoothCount_abelianGroup_sub_le`, `smoothCount_abelianGroup_sub_isBigO`,
  `smoothCount_abelianGroup_isEquivalent`,
  `smoothCount_abelianGroup_div_elemCount_sub_dickmanRho_isBigO`:
  Section 5, Example 1 ($G_{\mathrm{ab}}$)
- `exists_abs_smoothCount_semisimpleRing_sub_le`, `smoothCount_semisimpleRing_sub_isBigO`,
  `smoothCount_semisimpleRing_isEquivalent`,
  `smoothCount_semisimpleRing_div_elemCount_sub_dickmanRho_isBigO`:
  Section 5, Example 2 ($G_{\mathrm{sar}}$)
- `main_theorem_joint_models_nonempty`: joint non-vacuity witness across $\mathbb{N}_+$,
  $G_{\mathrm{ab}}$, and $G_{\mathrm{sar}}$

## Source correspondence

Corresponds to `arXiv:2609.29748`:
- Introduction unnumbered theorem & Theorem 4.1:
  `smoothCount_isEquivalent_of_satisfiesAxiomA`
- Section 5, Example 1 ($G_{\mathrm{ab}}$):
  `smoothCount_abelianGroup_isEquivalent`,
  `smoothCount_abelianGroup_div_elemCount_sub_dickmanRho_isBigO`
- Section 5, Example 2 ($G_{\mathrm{sar}}$):
  `smoothCount_semisimpleRing_isEquivalent`,
  `smoothCount_semisimpleRing_div_elemCount_sub_dickmanRho_isBigO`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

open Asymptotics Filter NumberTheory Set
open scoped Topology

/-! ### Asymptotic Equivalence Form of Theorem 4.1 -/

section Applications

/-- **Theorem 4.1 (`thm:main`, `(1 + o(1))` asymptotic equivalence form)**: for any arithmetic
semigroup `G` satisfying Axiom A with parameters `(A₀, δ, η)` and any fixed `U > 0`,
$$\Psi_G(x, y) \sim A_0 x^\delta \rho\!\left(\frac{\log x}{\log y}\right)$$
uniformly along `x → ∞`, `y ≥ 2`, `log x / log y ≤ U`. -/
theorem smoothCount_isEquivalent_of_satisfiesAxiomA {G : Type*} [CommMonoid G]
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount A p.1 p.2 : ℝ))
      ~[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ A₀ * p.1 ^ δ * dickmanRho (Real.log p.1 / Real.log p.2) := by
  have hA₀ : 0 < A₀ := h.1
  have hrhoU : 0 < dickmanRho U := dickmanRho_pos U
  have hc₀ : 0 < A₀ * dickmanRho U := mul_pos hA₀ hrhoU
  let l : Filter (ℝ × ℝ) :=
    atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}
  have hbigO := smoothCount_sub_isBigO h hU
  have hlog_inv : Tendsto (fun p : ℝ × ℝ ↦ (Real.log p.1)⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).comp
      (tendsto_fst.mono_left inf_le_left)
  have hlhs_littleO :
      (fun p : ℝ × ℝ ↦ p.1 ^ δ / Real.log p.1) =o[l]
        fun p : ℝ × ℝ ↦ A₀ * p.1 ^ δ * dickmanRho (Real.log p.1 / Real.log p.2) := by
    rw [isLittleO_iff]
    intro c hc
    have hev_inv : ∀ᶠ p : ℝ × ℝ in l, (Real.log p.1)⁻¹ ≤ c * (A₀ * dickmanRho U) :=
      hlog_inv (Iic_mem_nhds (mul_pos hc hc₀))
    have hev1 : ∀ᶠ p : ℝ × ℝ in l, (2 : ℝ) ≤ p.1 ∧ 2 ≤ p.2 :=
      ((eventually_ge_atTop (2 : ℝ)).prod_mk
        (eventually_principal.mpr fun _ hy ↦ hy)).filter_mono inf_le_left
    have hev2 : ∀ᶠ p : ℝ × ℝ in l, Real.log p.1 / Real.log p.2 ≤ U :=
      (eventually_principal.mpr fun _ hp ↦ hp).filter_mono inf_le_right
    filter_upwards [hev_inv, hev1, hev2] with p hinv ⟨hx2, _⟩ huU
    have hx_pos : 0 < p.1 := by linarith
    have hlogx : 0 < Real.log p.1 := Real.log_pos (by linarith)
    have hrpow_nn : 0 ≤ p.1 ^ δ := Real.rpow_nonneg hx_pos.le _
    have hrho_le : dickmanRho U ≤ dickmanRho (Real.log p.1 / Real.log p.2) :=
      antitone_dickmanRho huU
    have hmain_nn : 0 ≤ A₀ * p.1 ^ δ * dickmanRho (Real.log p.1 / Real.log p.2) :=
      mul_nonneg (mul_nonneg hA₀.le hrpow_nn) (dickmanRho_nonneg _)
    rw [Real.norm_of_nonneg (div_nonneg hrpow_nn hlogx.le),
      Real.norm_of_nonneg hmain_nn, div_eq_mul_inv]
    calc p.1 ^ δ * (Real.log p.1)⁻¹
        ≤ p.1 ^ δ * (c * (A₀ * dickmanRho U)) := mul_le_mul_of_nonneg_left hinv hrpow_nn
      _ = c * (A₀ * p.1 ^ δ * dickmanRho U) := by ring
      _ ≤ c * (A₀ * p.1 ^ δ * dickmanRho (Real.log p.1 / Real.log p.2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrho_le (mul_nonneg hA₀.le hrpow_nn)) hc.le
  exact hbigO.trans_isLittleO hlhs_littleO

/-! ### Section 5, Example 1: Smooth Elements in $G_{\mathrm{ab}}$ -/

/-- **Section 5, Example 1 (quantitative uniform bound for $G_{\mathrm{ab}}$)**: for fixed `U > 0`,
$$\left|\Psi_{G_{\mathrm{ab}}}(x, y) - A_{G_{\mathrm{ab}}} x\,
  \rho\!\left(\frac{\log x}{\log y}\right)\right| \le C \frac{x}{\log x}$$
uniformly for `x ≥ X₀`, `y ≥ 2`, `log x / log y ≤ U`. -/
theorem exists_abs_smoothCount_abelianGroup_sub_le {U : ℝ} (hU : 0 < U) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      (∀ x : ℝ, X₀ ≤ x → ∃ y : ℝ, 2 ≤ y ∧ Real.log x / Real.log y ≤ U) ∧
      ∀ x y : ℝ, X₀ ≤ x → 2 ≤ y → Real.log x / Real.log y ≤ U →
        |(smoothCount abelianGroupArithmeticSemigroup x y : ℝ) -
          abelianGroupConstant * x * dickmanRho (Real.log x / Real.log y)| ≤
          C * (x / Real.log x) := by
  simpa only [Real.rpow_one] using exists_abs_smoothCount_sub_le abelianGroup_satisfiesAxiomA hU

/-- **Section 5, Example 1 (`IsBigO` error form for $G_{\mathrm{ab}}$)**. -/
theorem smoothCount_abelianGroup_sub_isBigO {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount abelianGroupArithmeticSemigroup p.1 p.2 : ℝ) -
        abelianGroupConstant * p.1 * dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ p.1 / Real.log p.1 := by
  simpa only [Real.rpow_one] using smoothCount_sub_isBigO abelianGroup_satisfiesAxiomA hU

/-- **Section 5, Example 1 (`arXiv:2609.29748`, Section 5)**:
$$\Psi_{G_{\mathrm{ab}}}(x, y) = (1 + o(1))
  \left(\prod_{r \ge 2} \zeta(r)\right) x\,\rho(u), \qquad u = \frac{\log x}{\log y},$$
uniformly for $y \ge 2$ and $0 < u \le U$ as $x \to \infty$. -/
theorem smoothCount_abelianGroup_isEquivalent {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount abelianGroupArithmeticSemigroup p.1 p.2 : ℝ))
      ~[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ abelianGroupConstant * p.1 * dickmanRho (Real.log p.1 / Real.log p.2) := by
  simpa only [Real.rpow_one] using
    smoothCount_isEquivalent_of_satisfiesAxiomA abelianGroup_satisfiesAxiomA hU

/-- **Section 5, Example 1 (proportion of smooth finite abelian groups)**. -/
theorem smoothCount_abelianGroup_div_elemCount_sub_dickmanRho_isBigO {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount abelianGroupArithmeticSemigroup p.1 p.2 : ℝ) /
        (abelianGroupArithmeticSemigroup.elemCount p.1 : ℝ) -
        dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ 1 / Real.log p.1 :=
  smoothCount_div_elemCount_sub_dickmanRho_isBigO abelianGroup_satisfiesAxiomA hU

/-! ### Section 5, Example 2: Smooth Elements in $G_{\mathrm{sar}}$ -/

/-- **Section 5, Example 2 (quantitative uniform bound for $G_{\mathrm{sar}}$)**: for fixed `U > 0`,
$$\left|\Psi_{G_{\mathrm{sar}}}(x, y) - \alpha_1 x\,
  \rho\!\left(\frac{\log x}{\log y}\right)\right| \le C \frac{x}{\log x}$$
uniformly for `x ≥ X₀`, `y ≥ 2`, `log x / log y ≤ U`. -/
theorem exists_abs_smoothCount_semisimpleRing_sub_le {U : ℝ} (hU : 0 < U) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      (∀ x : ℝ, X₀ ≤ x → ∃ y : ℝ, 2 ≤ y ∧ Real.log x / Real.log y ≤ U) ∧
      ∀ x y : ℝ, X₀ ≤ x → 2 ≤ y → Real.log x / Real.log y ≤ U →
        |(smoothCount semisimpleRingArithmeticSemigroup x y : ℝ) -
          semisimpleRingAlpha1 * x * dickmanRho (Real.log x / Real.log y)| ≤
          C * (x / Real.log x) := by
  simpa only [Real.rpow_one] using exists_abs_smoothCount_sub_le semisimpleRing_satisfiesAxiomA hU

/-- **Section 5, Example 2 (`IsBigO` error form for $G_{\mathrm{sar}}$)**. -/
theorem smoothCount_semisimpleRing_sub_isBigO {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount semisimpleRingArithmeticSemigroup p.1 p.2 : ℝ) -
        semisimpleRingAlpha1 * p.1 * dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ p.1 / Real.log p.1 := by
  simpa only [Real.rpow_one] using smoothCount_sub_isBigO semisimpleRing_satisfiesAxiomA hU

/-- **Section 5, Example 2 (`arXiv:2609.29748`, Section 5)**:
$$\Psi_{G_{\mathrm{sar}}}(x, y) = (1 + o(1))\,\alpha_1\,x\,\rho(u),
  \qquad u = \frac{\log x}{\log y},$$
uniformly for $y \ge 2$ and $0 < u \le U$ as $x \to \infty$. -/
theorem smoothCount_semisimpleRing_isEquivalent {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount semisimpleRingArithmeticSemigroup p.1 p.2 : ℝ))
      ~[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ semisimpleRingAlpha1 * p.1 * dickmanRho (Real.log p.1 / Real.log p.2) := by
  simpa only [Real.rpow_one] using
    smoothCount_isEquivalent_of_satisfiesAxiomA semisimpleRing_satisfiesAxiomA hU

/-- **Section 5, Example 2 (proportion of smooth finite semisimple associative rings)**. -/
theorem smoothCount_semisimpleRing_div_elemCount_sub_dickmanRho_isBigO {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount semisimpleRingArithmeticSemigroup p.1 p.2 : ℝ) /
        (semisimpleRingArithmeticSemigroup.elemCount p.1 : ℝ) -
        dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ 1 / Real.log p.1 :=
  smoothCount_div_elemCount_sub_dickmanRho_isBigO semisimpleRing_satisfiesAxiomA hU

/-! ### Joint Model Non-Vacuity Verification -/

/-- Joint non-vacuity check on canonical arithmetic semigroup models (`pnatArithmeticSemigroup`,
`abelianGroupArithmeticSemigroup`, `semisimpleRingArithmeticSemigroup`): all three models jointly
satisfy Axiom A, both `G_{ab}` and `G_{sar}` are non-additively graded, the uniform `(x, y)` domain
filter is `NeBot` for any `U > 0`, and explicit smooth elements exist in both `G_{ab}` and
`G_{sar}`. -/
theorem main_theorem_joint_models_nonempty :
    NumberTheory.pnatArithmeticSemigroup.SatisfiesAxiomA 1 1 0 ∧
      abelianGroupArithmeticSemigroup.SatisfiesAxiomA abelianGroupConstant 1 (1 / 2) ∧
      semisimpleRingArithmeticSemigroup.SatisfiesAxiomA semisimpleRingAlpha1 1 (1 / 2) ∧
      (atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓
        𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ (2 : ℝ)}).NeBot ∧
      IsSmooth abelianGroupArithmeticSemigroup 4
        (FiniteAbelianGroupClass.cyclicPrimePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 1 *
          FiniteAbelianGroupClass.cyclicPrimePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 2) ∧
      IsSmooth semisimpleRingArithmeticSemigroup 4
        (simpleRingPrime 1 (⟨2, Nat.prime_two⟩ : Nat.Primes) 1 *
          simpleRingPrime 1 (⟨2, Nat.prime_two⟩ : Nat.Primes) 2) := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨NumberTheory.satisfiesAxiomA_pnat, abelianGroup_satisfiesAxiomA,
    semisimpleRing_satisfiesAxiomA, smoothCount_filter_neBot (by norm_num : (0 : ℝ) < 2), ?_, ?_⟩
  · have h2_p : FiniteAbelianGroupClass.cyclicPrimePower p2 1 ∈
        abelianGroupArithmeticSemigroup.primes := by
      rw [abelianGroupArithmeticSemigroup_primes, mem_abelianGroupPrimes]; exact ⟨_, _, rfl⟩
    have h4_p : FiniteAbelianGroupClass.cyclicPrimePower p2 2 ∈
        abelianGroupArithmeticSemigroup.primes := by
      rw [abelianGroupArithmeticSemigroup_primes, mem_abelianGroupPrimes]; exact ⟨_, _, rfl⟩
    refine (isSmooth_mul_iff abelianGroupArithmeticSemigroup (by norm_num : (1 : ℝ) ≤ 4) _ _).mpr
      ⟨(isSmooth_prime_iff abelianGroupArithmeticSemigroup (by norm_num) h2_p).mpr ?_,
       (isSmooth_prime_iff abelianGroupArithmeticSemigroup (by norm_num) h4_p).mpr ?_⟩ <;>
      · rw [abelianGroupArithmeticSemigroup_norm, FiniteAbelianGroupClass.natNorm_cyclicPrimePower]
        norm_num [p2]
  · have h2_p : simpleRingPrime 1 p2 1 ∈ semisimpleRingArithmeticSemigroup.primes :=
      mem_semisimpleRingArithmeticSemigroup_primes.mpr ⟨_, _, _, rfl⟩
    have h4_p : simpleRingPrime 1 p2 2 ∈ semisimpleRingArithmeticSemigroup.primes :=
      mem_semisimpleRingArithmeticSemigroup_primes.mpr ⟨_, _, _, rfl⟩
    refine (isSmooth_mul_iff semisimpleRingArithmeticSemigroup (by norm_num : (1 : ℝ) ≤ 4) _ _).mpr
      ⟨(isSmooth_prime_iff semisimpleRingArithmeticSemigroup (by norm_num) h2_p).mpr ?_,
       (isSmooth_prime_iff semisimpleRingArithmeticSemigroup (by norm_num) h4_p).mpr ?_⟩ <;>
      · rw [norm_semisimpleRingArithmeticSemigroup, card_simpleRingPrime]
        norm_num [p2]

end Applications

end Papers.arxiv_2609_29748
