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
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Rational and Polynomial LCR Realizations

Formalization of Sections 3 and 4 of Andrew Mackay's *Representation of arbitrary rational functions
and polynomials by non-Foster resistor-capacitor-inductor networks* (`arXiv:2609.06047v1`),
covering the non-degenerate synthesis algorithm via parallel RC units, two-representation RLC
quadratic units, reciprocal series-parallel duality for squarefree polynomials, arbitrary
polynomial synthesis via squarefree scalar shift, and the quadratic root-coalescence example.

## Main declarations

- `Papers.arxiv_2609_06047.{rcUnitCircuit, rcTermCircuit, seriesChain, rcChainCircuit}`:
  parallel RC units (`Fig. RC`), degeneracies, list chaining, and `2m`-chains (`Fig. RCchain`).
- `Papers.arxiv_2609_06047.{quadForm_pos, rrcType2Config1, rrcType2Config2, rrcType2TermCircuit}`:
  positivity of `A^2 b - A B a + B^2`, both `4`-component quadratic units (`Fig. RRC_type2`), and
  degenerate-coefficient quadratic units (`≤ 5` components).
- `Papers.arxiv_2609_06047.{seriesInvertible_of_distinct_terms, squarefreePolyCircuit,
  polySeriesParallelCircuit}`: invertibility of partial-fraction chains, reciprocal-dual squarefree
  polynomial realization (`Fig. P_form`), and scalar-shifted arbitrary polynomial realization.
- `Papers.arxiv_2609_06047.{nonDegenerate_realizable, squarefreeDenom_realizable}`: linear-size
  series-parallel `LCRCircuit` and finite `LCRNetwork` realizations for squarefree denominators.
- `Papers.arxiv_2609_06047.{quadPolyCircuit, quadPolyCircuit_count,
  quadPolyCircuit_parallelNonzero_iff, quadPolyCircuit_realizes, quadPolyCircuit_tendsto_zero}`:
  `4`-component RL realization of `(s + a)(s + b)` (`Fig. P_quad`) and `a → b` degeneration.

## Source correspondence

`rational_non_foster.tex` (`arXiv:2609.06047v1`):
- Section 3: `rcUnitCircuit` through `nonDegenerate_realizable`.
- Section 4: `quadPolyCircuit` through `quadPolyCircuit_tendsto_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06047

open ElectricalNetwork
open scoped Polynomial

/-! ### Auxiliary `RatFunc ℝ` and `List` helpers -/

private lemma ratFuncC_ne_zero {a : ℝ} (ha : a ≠ 0) : RatFunc.C a ≠ 0 := by
  rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne ha

private lemma ratFunc_linear_ne_zero {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    RatFunc.C A * RatFunc.X + RatFunc.C B ≠ 0 := by
  intro h
  have hpoly : algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C A * Polynomial.X + Polynomial.C B) = 0 := by
    simpa only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have hp : Polynomial.C A * Polynomial.X + Polynomial.C B = 0 :=
    (RatFunc.algebraMap_injective ℝ) (hpoly.trans (map_zero _).symm)
  rcases hAB with hA | hB
  · have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hc1
    exact hA (by simpa using hc1)
  · have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero] at hc0
    exact hB (by simpa using hc0)

private lemma ratFunc_X_sub_C_ne_zero (d : ℝ) : RatFunc.X - RatFunc.C d ≠ 0 := by
  have h : RatFunc.X - RatFunc.C d = RatFunc.C (1 : ℝ) * RatFunc.X + RatFunc.C (-d) := by
    simp only [map_one, one_mul, map_neg, sub_eq_add_neg]
  exact h ▸ ratFunc_linear_ne_zero (.inl one_ne_zero)

private lemma ratFunc_quad_ne_zero (a b : ℝ) :
    RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b ≠ 0 := by
  intro h
  have hpoly : algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 := by
    simpa only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have hp := (RatFunc.algebraMap_injective ℝ) (hpoly.trans (map_zero _).symm)
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
  norm_num at hc2

private lemma cap_inv_eq {c : ℝ} :
    (RatFunc.X * RatFunc.C c)⁻¹ = RatFunc.C c⁻¹ / RatFunc.X := by
  simp only [map_inv₀, mul_inv_rev, div_eq_mul_inv]

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    omega

private lemma ofFn_ne_nil {α : Type*} {m : ℕ} (hm : 0 < m) (f : Fin m → α) :
    List.ofFn f ≠ [] := by
  intro h; have hlen := congrArg List.length h
  simp only [List.length_ofFn, List.length_nil] at hlen; omega

/-! ### Section 3.1: First Sum `T_i^(1) = D_i / (s - d_i)` -/

section FirstSum

/-- Two-component parallel RC unit with `C = 1 / D` and `R = -D / d`, realizing `D / (s - d)`
when `D ≠ 0` and `d ≠ 0`. -/
noncomputable def rcUnitCircuit (D d : ℝ) (hD : D ≠ 0) (_hd : d ≠ 0) : LCRCircuit ℝ :=
  .parallel (.elem (.capacitor (1 / D) (one_div_ne_zero hD))) (.elem (.resistor (-D / d)))

theorem rcUnitCircuit_def (D d : ℝ) (hD : D ≠ 0) (hd : d ≠ 0) :
    rcUnitCircuit D d hD hd =
      .parallel (.elem (.capacitor (1 / D) (one_div_ne_zero hD)))
        (.elem (.resistor (-D / d))) := by rfl

/-- Component count of `rcUnitCircuit` is `2`. -/
@[simp] theorem rcUnitCircuit_count (D d : ℝ) (hD : D ≠ 0) (hd : d ≠ 0) :
    (rcUnitCircuit D d hD hd).count = 2 := by simp [rcUnitCircuit_def]

/-- Every `rcUnitCircuit` is series-parallel. -/
theorem rcUnitCircuit_isSeriesParallel (D d : ℝ) (hD : D ≠ 0) (hd : d ≠ 0) :
    (rcUnitCircuit D d hD hd).IsSeriesParallel := by simp [rcUnitCircuit_def]

private lemma rcUnit_sum_eq {D d : ℝ} (hd : d ≠ 0) :
    (RatFunc.X * RatFunc.C (1 / D))⁻¹ + RatFunc.C (-D / d) =
      (-RatFunc.C D * (RatFunc.X - RatFunc.C d)) / (RatFunc.X * RatFunc.C d) := by
  rw [cap_inv_eq, one_div, inv_inv, map_div₀, map_neg,
    div_add_div _ _ RatFunc.X_ne_zero (ratFuncC_ne_zero hd)]
  congr 1; ring

/-- Every `rcUnitCircuit` is invertible when `D ≠ 0` and `d ≠ 0`. -/
theorem rcUnitCircuit_isInvertible (D d : ℝ) (hD : D ≠ 0) (hd : d ≠ 0) :
    (rcUnitCircuit D d hD hd).IsInvertible := by
  rw [rcUnitCircuit_def, LCRCircuit.isInvertible_parallel, LCRCircuit.isInvertible_elem,
    LCRCircuit.isInvertible_elem, LCRElement.isInvertible_capacitor_iff,
    LCRElement.isInvertible_resistor_iff]
  refine ⟨trivial, div_ne_zero (neg_ne_zero.mpr hD) hd, ?_⟩
  simp only [LCRCircuit.impedance_elem, LCRElement.impedance_capacitor,
    LCRElement.impedance_resistor, rcUnit_sum_eq hd]
  exact div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (ratFuncC_ne_zero hD)) (ratFunc_X_sub_C_ne_zero d))
    (mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hd))

/-- `rcUnitCircuit D d` realizes the rational impedance `D / (s - d)`. -/
theorem rcUnitCircuit_impedance (D d : ℝ) (hD : D ≠ 0) (hd : d ≠ 0) :
    (rcUnitCircuit D d hD hd).impedance = RatFunc.C D / (RatFunc.X - RatFunc.C d) := by
  have hD' : RatFunc.C D ≠ 0 := ratFuncC_ne_zero hD
  have hd' : RatFunc.C d ≠ 0 := ratFuncC_ne_zero hd
  rw [rcUnitCircuit_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_elem,
    LCRCircuit.impedance_elem, LCRElement.impedance_capacitor, LCRElement.impedance_resistor,
    rcUnit_sum_eq hd, cap_inv_eq, one_div, inv_inv, map_div₀, map_neg, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero RatFunc.X_ne_zero hd'),
    mul_comm (RatFunc.C D) (-RatFunc.C D), mul_div_mul_left _ _ (neg_ne_zero.mpr hD')]

/-- Series-parallel realization of a single simple real-pole term `D / (s - d)` covering the
degenerate residue (`D = 0`) and origin-pole (`d = 0`, single capacitor `1 / D`) cases. -/
noncomputable def rcTermCircuit (D d : ℝ) : LCRCircuit ℝ := by
  classical
  exact if hD : D = 0 then .elem (.resistor 0)
    else if hd : d = 0 then .elem (.capacitor (1 / D) (one_div_ne_zero hD))
    else rcUnitCircuit D d hD hd

private lemma rcTermCircuit_spec (D d : ℝ) :
    (rcTermCircuit D d).count ≤ 2 ∧ (D ≠ 0 → d ≠ 0 → (rcTermCircuit D d).count = 2) ∧
      (rcTermCircuit D d).IsSeriesParallel ∧ (rcTermCircuit D d).ParallelNonzero ∧
      (D ≠ 0 → (rcTermCircuit D d).IsInvertible) ∧
      (rcTermCircuit D d).impedance = RatFunc.C D / (RatFunc.X - RatFunc.C d) := by
  classical
  by_cases hD : D = 0
  · subst hD; simp [rcTermCircuit]
  · by_cases hd : d = 0
    · subst hd
      have himp : (LCRCircuit.elem (LCRElement.capacitor (1 / D) (one_div_ne_zero hD))).impedance =
          RatFunc.C D / (RatFunc.X - RatFunc.C 0) := by simp [div_eq_mul_inv]
      refine ⟨by simp [rcTermCircuit, hD], fun _ h0 ↦ absurd rfl h0,
        by simp [rcTermCircuit, hD], by simp [rcTermCircuit, hD],
        fun _ ↦ by simp [rcTermCircuit, hD], by simpa [rcTermCircuit, hD] using himp⟩
    · refine ⟨by simp [rcTermCircuit, hD, hd], fun _ _ ↦ by simp [rcTermCircuit, hD, hd],
        by simpa [rcTermCircuit, hD, hd] using rcUnitCircuit_isSeriesParallel D d hD hd,
        by simpa [rcTermCircuit, hD, hd] using
          (rcUnitCircuit_isInvertible D d hD hd).parallelNonzero,
        fun _ ↦ by simpa [rcTermCircuit, hD, hd] using rcUnitCircuit_isInvertible D d hD hd,
        by simpa [rcTermCircuit, hD, hd] using rcUnitCircuit_impedance D d hD hd⟩

/-- Component count of `rcTermCircuit` is at most `2`. -/
theorem rcTermCircuit_count_le (D d : ℝ) : (rcTermCircuit D d).count ≤ 2 :=
  (rcTermCircuit_spec D d).1

/-- Component count of `rcTermCircuit` equals `2` when `D ≠ 0` and `d ≠ 0`. -/
theorem rcTermCircuit_count_eq {D d : ℝ} (hD : D ≠ 0) (hd : d ≠ 0) :
    (rcTermCircuit D d).count = 2 := (rcTermCircuit_spec D d).2.1 hD hd

/-- Every `rcTermCircuit` is series-parallel. -/
theorem rcTermCircuit_isSeriesParallel (D d : ℝ) : (rcTermCircuit D d).IsSeriesParallel :=
  (rcTermCircuit_spec D d).2.2.1

/-- Every `rcTermCircuit` satisfies `ParallelNonzero`. -/
theorem rcTermCircuit_parallelNonzero (D d : ℝ) : (rcTermCircuit D d).ParallelNonzero :=
  (rcTermCircuit_spec D d).2.2.2.1

/-- `rcTermCircuit D d` is invertible whenever `D ≠ 0`. -/
theorem rcTermCircuit_isInvertible {D : ℝ} (hD : D ≠ 0) (d : ℝ) :
    (rcTermCircuit D d).IsInvertible := (rcTermCircuit_spec D d).2.2.2.2.1 hD

/-- `rcTermCircuit D d` realizes `D / (s - d)`. -/
theorem rcTermCircuit_impedance (D d : ℝ) :
    (rcTermCircuit D d).impedance = RatFunc.C D / (RatFunc.X - RatFunc.C d) :=
  (rcTermCircuit_spec D d).2.2.2.2.2

/-- Series combination of a list of `LCRCircuit ℝ`, returning a zero resistor on `[]` and
preserving exact invertibility on nonempty lists without inserting a zero resistor. -/
def seriesChain : List (LCRCircuit ℝ) → LCRCircuit ℝ
  | [] => .elem (.resistor 0)
  | c :: cs => match cs with | [] => c | _ :: _ => .series c (seriesChain cs)

@[simp] theorem seriesChain_nil : seriesChain [] = .elem (.resistor 0) := by rfl
@[simp] theorem seriesChain_singleton (c : LCRCircuit ℝ) : seriesChain [c] = c := by rfl
@[simp] theorem seriesChain_cons_cons (c₁ c₂ : LCRCircuit ℝ) (cs : List (LCRCircuit ℝ)) :
    seriesChain (c₁ :: c₂ :: cs) = .series c₁ (seriesChain (c₂ :: cs)) := by rfl

/-- On a nonempty list, the component count of `seriesChain` equals the sum of component counts. -/
theorem count_seriesChain_of_ne_nil {cs : List (LCRCircuit ℝ)} (hcs : cs ≠ []) :
    (seriesChain cs).count = (cs.map LCRCircuit.count).sum := by
  match cs with
  | [] => exact absurd rfl hcs
  | [c] => simp
  | c₁ :: c₂ :: rest =>
    have ih := count_seriesChain_of_ne_nil (cs := c₂ :: rest) (List.cons_ne_nil _ _)
    simp only [seriesChain_cons_cons, LCRCircuit.count_series, ih, List.map_cons, List.sum_cons]

/-- Component count of `seriesChain cs` is at most the sum of component counts plus `1`. -/
theorem count_seriesChain (cs : List (LCRCircuit ℝ)) :
    (seriesChain cs).count ≤ (cs.map LCRCircuit.count).sum + 1 := by
  by_cases hcs : cs = []
  · subst hcs; simp
  · rw [count_seriesChain_of_ne_nil hcs]; omega

/-- `seriesChain` preserves `IsSeriesParallel`. -/
theorem isSeriesParallel_seriesChain {cs : List (LCRCircuit ℝ)}
    (hsp : ∀ c ∈ cs, c.IsSeriesParallel) : (seriesChain cs).IsSeriesParallel := by
  match cs with
  | [] => simp
  | [c] => exact hsp c List.mem_cons_self
  | c₁ :: c₂ :: rest =>
    rw [seriesChain_cons_cons, LCRCircuit.isSeriesParallel_series]
    exact ⟨hsp c₁ List.mem_cons_self,
      isSeriesParallel_seriesChain fun c hc ↦ hsp c (List.mem_cons_of_mem c₁ hc)⟩

/-- `seriesChain` preserves `ParallelNonzero`. -/
theorem parallelNonzero_seriesChain {cs : List (LCRCircuit ℝ)}
    (hpn : ∀ c ∈ cs, c.ParallelNonzero) : (seriesChain cs).ParallelNonzero := by
  match cs with
  | [] => simp
  | [c] => exact hpn c List.mem_cons_self
  | c₁ :: c₂ :: rest =>
    rw [seriesChain_cons_cons, LCRCircuit.parallelNonzero_series]
    exact ⟨hpn c₁ List.mem_cons_self,
      parallelNonzero_seriesChain fun c hc ↦ hpn c (List.mem_cons_of_mem c₁ hc)⟩

/-- The impedance of `seriesChain cs` equals the sum of element impedances in `cs`. -/
theorem impedance_seriesChain (cs : List (LCRCircuit ℝ)) :
    (seriesChain cs).impedance = (cs.map LCRCircuit.impedance).sum := by
  match cs with
  | [] => simp
  | [c] => simp
  | c₁ :: c₂ :: rest =>
    have ih := impedance_seriesChain (c₂ :: rest)
    simp only [seriesChain_cons_cons, LCRCircuit.impedance_series, ih, List.map_cons, List.sum_cons]

/-- Series chain of `m` simple real-pole RC units realizing `∑ i, D i / (s - d i)`. -/
noncomputable def rcChainCircuit {m : ℕ} (D d : Fin m → ℝ) : LCRCircuit ℝ :=
  seriesChain (List.ofFn fun i : Fin m ↦ rcTermCircuit (D i) (d i))

theorem rcChainCircuit_def {m : ℕ} (D d : Fin m → ℝ) :
    rcChainCircuit D d =
      seriesChain (List.ofFn fun i : Fin m ↦ rcTermCircuit (D i) (d i)) := by rfl

private lemma sum_map_count_rcChain {m : ℕ} (D d : Fin m → ℝ) :
    ((List.ofFn fun i : Fin m ↦ rcTermCircuit (D i) (d i)).map LCRCircuit.count).sum ≤ 2 * m := by
  have h := list_sum_map_le (List.ofFn fun i : Fin m ↦ rcTermCircuit (D i) (d i))
    LCRCircuit.count 2 fun c hc ↦ by
      rw [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact rcTermCircuit_count_le _ _
  simpa [List.length_ofFn] using h

/-- Component count of `rcChainCircuit` is at most `2 * m + 1`. -/
theorem rcChainCircuit_count_le {m : ℕ} (D d : Fin m → ℝ) :
    (rcChainCircuit D d).count ≤ 2 * m + 1 :=
  (count_seriesChain _).trans (Nat.add_le_add_right (sum_map_count_rcChain D d) 1)

/-- For `0 < m`, the component count of `rcChainCircuit` is at most `2 * m`. -/
theorem rcChainCircuit_count_le_of_pos {m : ℕ} (hm : 0 < m) (D d : Fin m → ℝ) :
    (rcChainCircuit D d).count ≤ 2 * m := by
  rw [rcChainCircuit_def, count_seriesChain_of_ne_nil (ofFn_ne_nil hm _)]
  exact sum_map_count_rcChain D d

/-- When `0 < m` and every `D i ≠ 0` and `d i ≠ 0`, `rcChainCircuit` has `2 * m` components. -/
theorem rcChainCircuit_count_eq {m : ℕ} (hm : 0 < m) (D d : Fin m → ℝ)
    (hDd : ∀ i, D i ≠ 0 ∧ d i ≠ 0) : (rcChainCircuit D d).count = 2 * m := by
  rw [rcChainCircuit_def, count_seriesChain_of_ne_nil (ofFn_ne_nil hm _),
    List.map_ofFn, List.sum_ofFn]
  have h2 : ∀ i : Fin m, (rcTermCircuit (D i) (d i)).count = 2 :=
    fun i ↦ rcTermCircuit_count_eq (hDd i).1 (hDd i).2
  simp [h2, mul_comm]

/-- Every `rcChainCircuit` is series-parallel. -/
theorem rcChainCircuit_isSeriesParallel {m : ℕ} (D d : Fin m → ℝ) :
    (rcChainCircuit D d).IsSeriesParallel := isSeriesParallel_seriesChain fun _ hc ↦ by
  rw [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact rcTermCircuit_isSeriesParallel _ _

/-- Every `rcChainCircuit` satisfies `ParallelNonzero`. -/
theorem rcChainCircuit_parallelNonzero {m : ℕ} (D d : Fin m → ℝ) :
    (rcChainCircuit D d).ParallelNonzero := parallelNonzero_seriesChain fun _ hc ↦ by
  rw [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact rcTermCircuit_parallelNonzero _ _

/-- `rcChainCircuit D d` realizes `∑ i : Fin m, D i / (s - d i)`. -/
theorem rcChainCircuit_impedance {m : ℕ} (D d : Fin m → ℝ) :
    (rcChainCircuit D d).impedance =
      ∑ i : Fin m, RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i)) := by
  rw [rcChainCircuit_def, impedance_seriesChain, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ ↦ rcTermCircuit_impedance (D i) (d i)

end FirstSum

/-! ### Section 3.2: Second Sum `T_i^(2) = (A_i s + B_i) / (s^2 + a_i s + b_i)` -/

section SecondSum

/-- When `a^2 - 4b < 0` and `(A, B) ≠ (0, 0)`, both `b > 0` and the quadratic form
`A^2 b - A B a + B^2 > 0` hold strictly. -/
theorem quadForm_pos {a b A B : ℝ} (hdisc : a ^ 2 - 4 * b < 0) (hAB : A ≠ 0 ∨ B ≠ 0) :
    0 < b ∧ 0 < A ^ 2 * b - A * B * a + B ^ 2 := by
  have hid : 4 * (A ^ 2 * b - A * B * a + B ^ 2) =
      (2 * B - A * a) ^ 2 + A ^ 2 * (4 * b - a ^ 2) := by ring
  refine ⟨by nlinarith [sq_nonneg a], ?_⟩
  by_cases hA : A = 0
  · subst hA; nlinarith [sq_pos_of_ne_zero (hAB.resolve_left (fun h ↦ h rfl))]
  · have : 0 < A ^ 2 * (4 * b - a ^ 2) := mul_pos (sq_pos_of_ne_zero hA) (by linarith)
    linarith [sq_nonneg (2 * B - A * a)]

private lemma delta_neg {a b A B : ℝ} (hdisc : a ^ 2 - 4 * b < 0) (hAB : A ≠ 0 ∨ B ≠ 0) :
    B * (A * a - B) - b * A ^ 2 < 0 := by linarith [(quadForm_pos hdisc hAB).2]

private lemma parallel_cap_res_spec {A r : ℝ} (hA : A ≠ 0) (hr : r ≠ 0) :
    let c := LCRCircuit.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
      (.elem (.resistor r))
    c.IsInvertible ∧
      c.impedance = RatFunc.C (A * r) / (RatFunc.C r * RatFunc.X + RatFunc.C A) := by
  intro c
  have hlin : RatFunc.C r * RatFunc.X + RatFunc.C A ≠ 0 := ratFunc_linear_ne_zero (.inr hA)
  have hsum_eq : (RatFunc.X * RatFunc.C (1 / A))⁻¹ + RatFunc.C r =
      (RatFunc.C r * RatFunc.X + RatFunc.C A) / RatFunc.X := by
    rw [cap_inv_eq, one_div, inv_inv, div_add' _ _ _ RatFunc.X_ne_zero, add_comm]
  refine ⟨?_, ?_⟩
  · rw [LCRCircuit.isInvertible_parallel, LCRCircuit.isInvertible_elem,
      LCRCircuit.isInvertible_elem, LCRElement.isInvertible_capacitor_iff,
      LCRElement.isInvertible_resistor_iff]
    refine ⟨trivial, hr, ?_⟩
    simpa only [LCRCircuit.impedance_elem, LCRElement.impedance_capacitor,
      LCRElement.impedance_resistor, hsum_eq] using div_ne_zero hlin RatFunc.X_ne_zero
  · rw [LCRCircuit.impedance_parallel, LCRCircuit.impedance_elem, LCRCircuit.impedance_elem,
      LCRElement.impedance_capacitor, LCRElement.impedance_resistor, hsum_eq, cap_inv_eq, one_div,
      inv_inv, div_mul_eq_mul_div, div_div_div_cancel_right₀ RatFunc.X_ne_zero, ← map_mul]

/-- Representation 1 (`C₁ || R₁ || (C₂ + R₂)`) realizing `(A s + B) / (s^2 + a s + b)` when
`A ≠ 0`, `B ≠ 0`, and `a^2 - 4b < 0`. -/
noncomputable def rrcType2Config1 (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : LCRCircuit ℝ :=
  let Δ := B * (A * a - B) - b * A ^ 2
  have hC₂ : Δ / (A * B ^ 2) ≠ 0 :=
    div_ne_zero (delta_neg hdisc (.inl hA)).ne (mul_ne_zero hA (pow_ne_zero 2 hB))
  .parallel (.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
      (.elem (.resistor (B / b))))
    (.series (.elem (.capacitor (Δ / (A * B ^ 2)) hC₂)) (.elem (.resistor (B * A ^ 2 / Δ))))

private theorem rrcType2Config1_def (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    let Δ := B * (A * a - B) - b * A ^ 2
    rrcType2Config1 a b A B hA hB hdisc =
      .parallel (.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
          (.elem (.resistor (B / b))))
        (.series (.elem (.capacitor (Δ / (A * B ^ 2)) (div_ne_zero
          (delta_neg hdisc (.inl hA)).ne (mul_ne_zero hA (pow_ne_zero 2 hB)))))
          (.elem (.resistor (B * A ^ 2 / Δ)))) := by rfl

/-- Component count of `rrcType2Config1` is `4`. -/
@[simp] theorem rrcType2Config1_count (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config1 a b A B hA hB hdisc).count = 4 := by
  simp [rrcType2Config1_def]

/-- Every `rrcType2Config1` is series-parallel. -/
theorem rrcType2Config1_isSeriesParallel (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config1 a b A B hA hB hdisc).IsSeriesParallel := by
  simp [rrcType2Config1_def]

private lemma config1_parts {a b A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    let Δ := B * (A * a - B) - b * A ^ 2
    let c₁ := LCRCircuit.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
      (.elem (.resistor (B / b)))
    let c₂ := LCRCircuit.series (.elem (.capacitor (Δ / (A * B ^ 2))
      (div_ne_zero (delta_neg hdisc (.inl hA)).ne (mul_ne_zero hA (pow_ne_zero 2 hB)))))
      (.elem (.resistor (B * A ^ 2 / Δ)))
    c₁.IsInvertible ∧ c₂.IsInvertible ∧ c₁.impedance + c₂.impedance ≠ 0 ∧
      (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance) =
        (RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  intro Δ c₁ c₂
  have hb : b ≠ 0 := (quadForm_pos (A := A) (B := B) hdisc (.inl hA)).1.ne'
  have hΔ : Δ ≠ 0 := (delta_neg hdisc (.inl hA)).ne
  have hbC : RatFunc.C b ≠ 0 := ratFuncC_ne_zero hb
  have hΔC : RatFunc.C Δ ≠ 0 := ratFuncC_ne_zero hΔ
  obtain ⟨hc₁_inv, hc₁_imp⟩ := parallel_cap_res_spec hA (div_ne_zero hB hb)
  have hc₂_imp : c₂.impedance =
      (RatFunc.C (A * B) * (RatFunc.C A * RatFunc.X + RatFunc.C B)) /
        (RatFunc.C Δ * RatFunc.X) := by
    rw [eq_div_iff (mul_ne_zero hΔC RatFunc.X_ne_zero)]
    simp only [c₂, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
      LCRElement.impedance_capacitor, LCRElement.impedance_resistor, cap_inv_eq, inv_div]
    rw [div_add' _ _ RatFunc.X RatFunc.X_ne_zero, mul_comm (RatFunc.C Δ) RatFunc.X, ← mul_assoc,
      div_mul_cancel₀ _ RatFunc.X_ne_zero]
    simp only [map_div₀]; field_simp [hΔC]; simp only [map_mul, map_pow]; ring
  have hc₂_inv : c₂.IsInvertible := by
    rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem, LCRCircuit.isInvertible_elem,
      LCRElement.isInvertible_capacitor_iff, LCRElement.isInvertible_resistor_iff,
      ← LCRCircuit.impedance_series, hc₂_imp]
    exact ⟨trivial, div_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hA)) hΔ,
      div_ne_zero (mul_ne_zero (ratFuncC_ne_zero (mul_ne_zero hA hB))
        (ratFunc_linear_ne_zero (.inl hA))) (mul_ne_zero hΔC RatFunc.X_ne_zero)⟩
  have hlin : RatFunc.C (B / b) * RatFunc.X + RatFunc.C A ≠ 0 := ratFunc_linear_ne_zero (.inr hA)
  have hsum_eq : c₁.impedance + c₂.impedance =
      (RatFunc.C (A ^ 2 * B ^ 2 / b) * (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b)) /
        (RatFunc.C Δ * RatFunc.X * (RatFunc.C (B / b) * RatFunc.X + RatFunc.C A)) := by
    rw [hc₁_imp, hc₂_imp, div_add_div _ _ hlin (mul_ne_zero hΔC RatFunc.X_ne_zero),
      mul_comm (RatFunc.C (B / b) * RatFunc.X + RatFunc.C A) (RatFunc.C Δ * RatFunc.X)]
    congr 1; simp only [Δ, map_sub, map_div₀, map_mul, map_pow]; field_simp [hbC]; ring
  have hsc_ne : RatFunc.C (A ^ 2 * B ^ 2 / b) ≠ 0 :=
    ratFuncC_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hB)) hb)
  have hsum : c₁.impedance + c₂.impedance ≠ 0 := hsum_eq ▸
    div_ne_zero (mul_ne_zero hsc_ne (ratFunc_quad_ne_zero a b))
      (mul_ne_zero (mul_ne_zero hΔC RatFunc.X_ne_zero) hlin)
  have himp : (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance) =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
    rw [hsum_eq, hc₁_imp, hc₂_imp, div_mul_div_comm,
      mul_comm (RatFunc.C (B / b) * RatFunc.X + RatFunc.C A) (RatFunc.C Δ * RatFunc.X),
      div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero hΔC RatFunc.X_ne_zero) hlin),
      ← mul_assoc, ← map_mul, show A * (B / b) * (A * B) = A ^ 2 * B ^ 2 / b by ring,
      mul_div_mul_left _ _ hsc_ne]
  exact ⟨hc₁_inv, hc₂_inv, hsum, himp⟩

/-- `rrcType2Config1` is invertible whenever `A ≠ 0`, `B ≠ 0`, and `a^2 - 4b < 0`. -/
theorem rrcType2Config1_isInvertible (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config1 a b A B hA hB hdisc).IsInvertible := by
  obtain ⟨h₁, h₂, hsum, _⟩ := config1_parts hA hB hdisc
  rw [rrcType2Config1_def, LCRCircuit.isInvertible_parallel]; exact ⟨h₁, h₂, hsum⟩

/-- `rrcType2Config1` realizes `(A s + B) / (s^2 + a s + b)`. -/
theorem rrcType2Config1_impedance (a b A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2Config1 a b A B hA hB hdisc).impedance =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  obtain ⟨_, _, _, himp⟩ := config1_parts hA hB hdisc
  rw [rrcType2Config1_def, LCRCircuit.impedance_parallel]; exact himp

/-- Representation 2 (`C₁ || R₁' || (L₁' + R₂')`) realizing `(A s + B) / (s^2 + a s + b)` when
`A ≠ 0`, `A * a - B ≠ 0`, and `a^2 - 4b < 0`. -/
noncomputable def rrcType2Config2 (a b A B : ℝ) (hA : A ≠ 0) (_hAaB : A * a - B ≠ 0)
    (_hdisc : a ^ 2 - 4 * b < 0) : LCRCircuit ℝ :=
  let Δ := B * (A * a - B) - b * A ^ 2
  .parallel (.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
      (.elem (.resistor (A ^ 2 / (A * a - B)))))
    (.series (.elem (.inductor (A ^ 3 / (A ^ 2 * b - B * (A * a - B)))))
      (.elem (.resistor (-(B * A ^ 2 / Δ)))))

private theorem rrcType2Config2_def (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    let Δ := B * (A * a - B) - b * A ^ 2
    rrcType2Config2 a b A B hA hAaB hdisc =
      .parallel (.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
          (.elem (.resistor (A ^ 2 / (A * a - B)))))
        (.series (.elem (.inductor (A ^ 3 / (A ^ 2 * b - B * (A * a - B)))))
          (.elem (.resistor (-(B * A ^ 2 / Δ))))) := by rfl

/-- Component count of `rrcType2Config2` is `4`. -/
@[simp] theorem rrcType2Config2_count (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config2 a b A B hA hAaB hdisc).count = 4 := by
  simp [rrcType2Config2_def]

/-- Every `rrcType2Config2` is series-parallel. -/
theorem rrcType2Config2_isSeriesParallel (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config2 a b A B hA hAaB hdisc).IsSeriesParallel := by
  simp [rrcType2Config2_def]

private lemma config2_parts {a b A B : ℝ} (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    let Δ := B * (A * a - B) - b * A ^ 2
    let c₁ := LCRCircuit.parallel (.elem (.capacitor (1 / A) (one_div_ne_zero hA)))
      (.elem (.resistor (A ^ 2 / (A * a - B))))
    let c₂ := LCRCircuit.series (.elem (.inductor (A ^ 3 / (A ^ 2 * b - B * (A * a - B)))))
      (.elem (.resistor (-(B * A ^ 2 / Δ))))
    c₁.IsInvertible ∧ c₂.ParallelNonzero ∧ c₂.impedance ≠ 0 ∧
      c₁.impedance + c₂.impedance ≠ 0 ∧
      (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance) =
        (RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  intro Δ c₁ c₂
  have hΔ : Δ ≠ 0 := (delta_neg hdisc (.inl hA)).ne
  have hM : A ^ 2 * b - B * (A * a - B) ≠ 0 := fun h ↦
    hΔ (by linarith [show Δ = -(A ^ 2 * b - B * (A * a - B)) by ring])
  have hAaBC := ratFuncC_ne_zero hAaB; have hMC := ratFuncC_ne_zero hM
  obtain ⟨hc₁_inv, hc₁_imp⟩ := parallel_cap_res_spec hA (div_ne_zero (pow_ne_zero 2 hA) hAaB)
  have hc₂_imp : c₂.impedance = RatFunc.C (A ^ 2 / (A ^ 2 * b - B * (A * a - B))) *
      (RatFunc.C A * RatFunc.X + RatFunc.C B) := by
    have hΔM : RatFunc.C Δ = -RatFunc.C (A ^ 2 * b - B * (A * a - B)) := by
      rw [← map_neg]; congr 1; ring
    simp only [c₂, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
      LCRElement.impedance_inductor, LCRElement.impedance_resistor, map_neg, map_div₀, map_mul,
      map_pow, hΔM]
    field_simp [hMC]
  have hc₂_ne : c₂.impedance ≠ 0 := hc₂_imp ▸ mul_ne_zero
    (ratFuncC_ne_zero (div_ne_zero (pow_ne_zero 2 hA) hM)) (ratFunc_linear_ne_zero (.inl hA))
  have hlin : RatFunc.C (A ^ 2 / (A * a - B)) * RatFunc.X + RatFunc.C A ≠ 0 :=
    ratFunc_linear_ne_zero (.inr hA)
  have hC1 : RatFunc.C (A * (A ^ 2 / (A * a - B))) =
      RatFunc.C (A ^ 3) / RatFunc.C (A * a - B) := by
    rw [show A * (A ^ 2 / (A * a - B)) = A ^ 3 / (A * a - B) by ring, map_div₀]
  have hsum_eq : c₁.impedance + c₂.impedance =
      (RatFunc.C (A ^ 5 / ((A * a - B) * (A ^ 2 * b - B * (A * a - B)))) *
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b)) /
        (RatFunc.C (A ^ 2 / (A * a - B)) * RatFunc.X + RatFunc.C A) := by
    rw [hc₁_imp, hc₂_imp, div_add' _ _ _ hlin, hC1]; congr 1
    simp only [map_div₀]; rw [map_mul _ (A * a - B)]
    field_simp [hAaBC, hMC]; simp only [map_sub, map_mul, map_pow]; ring
  have hsc_ne : RatFunc.C (A ^ 5 / ((A * a - B) * (A ^ 2 * b - B * (A * a - B)))) ≠ 0 :=
    ratFuncC_ne_zero (div_ne_zero (pow_ne_zero 5 hA) (mul_ne_zero hAaB hM))
  have hsum : c₁.impedance + c₂.impedance ≠ 0 :=
    hsum_eq ▸ div_ne_zero (mul_ne_zero hsc_ne (ratFunc_quad_ne_zero a b)) hlin
  have himp : (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance) =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
    rw [hsum_eq, hc₁_imp, hc₂_imp, div_mul_eq_mul_div, div_div_div_cancel_right₀ hlin,
      ← mul_assoc, ← map_mul,
      show A * (A ^ 2 / (A * a - B)) * (A ^ 2 / (A ^ 2 * b - B * (A * a - B))) =
        A ^ 5 / ((A * a - B) * (A ^ 2 * b - B * (A * a - B))) by field_simp [hAaB, hM],
      mul_div_mul_left _ _ hsc_ne]
  exact ⟨hc₁_inv, by simp [c₂], hc₂_ne, hsum, himp⟩

/-- Every `rrcType2Config2` satisfies `ParallelNonzero`. -/
theorem rrcType2Config2_parallelNonzero (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) : (rrcType2Config2 a b A B hA hAaB hdisc).ParallelNonzero := by
  obtain ⟨h₁, h₂, _, hsum, _⟩ := config2_parts hA hAaB hdisc
  rw [rrcType2Config2_def, LCRCircuit.parallelNonzero_parallel]
  exact ⟨h₁.parallelNonzero, h₂, hsum⟩

/-- `rrcType2Config2` is invertible whenever `B ≠ 0`. -/
theorem rrcType2Config2_isInvertible (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) (hB : B ≠ 0) :
    (rrcType2Config2 a b A B hA hAaB hdisc).IsInvertible := by
  have hΔ : B * (A * a - B) - b * A ^ 2 ≠ 0 := (delta_neg hdisc (.inl hA)).ne
  have hM : A ^ 2 * b - B * (A * a - B) ≠ 0 := fun h ↦
    hΔ (by linarith [show B * (A * a - B) - b * A ^ 2 = -(A ^ 2 * b - B * (A * a - B)) by ring])
  obtain ⟨h₁, _, hc₂_ne, hsum, _⟩ := config2_parts hA hAaB hdisc
  rw [rrcType2Config2_def, LCRCircuit.isInvertible_parallel]
  refine ⟨h₁, ?_, hsum⟩
  rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem, LCRCircuit.isInvertible_elem,
    LCRElement.isInvertible_inductor_iff, LCRElement.isInvertible_resistor_iff,
    ← LCRCircuit.impedance_series]
  exact ⟨div_ne_zero (pow_ne_zero 3 hA) hM,
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hA)) hΔ), hc₂_ne⟩

/-- `rrcType2Config2` realizes `(A s + B) / (s^2 + a s + b)`. -/
theorem rrcType2Config2_impedance (a b A B : ℝ) (hA : A ≠ 0) (hAaB : A * a - B ≠ 0)
    (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2Config2 a b A B hA hAaB hdisc).impedance =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  obtain ⟨_, _, _, _, himp⟩ := config2_parts hA hAaB hdisc
  rw [rrcType2Config2_def, LCRCircuit.impedance_parallel]; exact himp

private lemma dual_quad_of_inv {a b A : ℝ} (pre : LCRCircuit ℝ)
    (hsp : pre.IsSeriesParallel) (hcnt : pre.count ≤ 3)
    (himp : pre.impedance =
      (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C A * RatFunc.X))
    (hinv : pre.IsInvertible) :
    ∃ c : LCRCircuit ℝ, c.count ≤ 3 ∧ c.IsSeriesParallel ∧ c.IsInvertible ∧
      c.impedance = (RatFunc.C A * RatFunc.X) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  obtain ⟨hdimp, hdsp, hdinv⟩ := LCRCircuit.dual_impedance pre hsp hinv
  exact ⟨pre.dual hsp hinv, (LCRCircuit.dual_count pre hsp hinv).trans_le hcnt, hdsp, hdinv,
    by rw [hdimp, himp, inv_div]⟩

private lemma exists_rrc_zeroB (a b A : ℝ) (hA : A ≠ 0) (hdisc : a ^ 2 - 4 * b < 0) :
    ∃ c : LCRCircuit ℝ, c.count ≤ 3 ∧ c.IsSeriesParallel ∧ c.IsInvertible ∧
      c.impedance = (RatFunc.C A * RatFunc.X) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  have hb : b ≠ 0 := (quadForm_pos (A := A) (B := 0) hdisc (.inl hA)).1.ne'
  have hAC := ratFuncC_ne_zero hA; have hq := ratFunc_quad_ne_zero a b; have hC := div_ne_zero hA hb
  by_cases ha : a = 0
  · let pre := LCRCircuit.series (.elem (.inductor (1 / A))) (.elem (.capacitor (A / b) hC))
    have himp : pre.impedance =
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C A * RatFunc.X) := by
      simp only [pre, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
        LCRElement.impedance_inductor, LCRElement.impedance_capacitor, cap_inv_eq, inv_div, ha,
        map_zero, zero_mul, add_zero]
      rw [add_div' _ _ RatFunc.X RatFunc.X_ne_zero,
        div_eq_div_iff RatFunc.X_ne_zero (mul_ne_zero hAC RatFunc.X_ne_zero)]
      simp only [map_div₀, map_one]; field_simp [hAC]
    have hinv : pre.IsInvertible := by
      rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
        LCRCircuit.isInvertible_elem, LCRElement.isInvertible_inductor_iff,
        LCRElement.isInvertible_capacitor_iff, ← LCRCircuit.impedance_series, himp]
      exact ⟨one_div_ne_zero hA, trivial, div_ne_zero hq (mul_ne_zero hAC RatFunc.X_ne_zero)⟩
    exact dual_quad_of_inv pre (by simp [pre]) (by simp [pre]) himp hinv
  · let c₀ := LCRCircuit.series (.elem (.resistor (a / A))) (.elem (.capacitor (A / b) hC))
    have hc₀_imp : c₀.impedance = (RatFunc.C a * RatFunc.X + RatFunc.C b) /
        (RatFunc.C A * RatFunc.X) := by
      simp only [c₀, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
        LCRElement.impedance_resistor, LCRElement.impedance_capacitor, cap_inv_eq, inv_div]
      rw [add_div' _ _ RatFunc.X RatFunc.X_ne_zero,
        div_eq_div_iff RatFunc.X_ne_zero (mul_ne_zero hAC RatFunc.X_ne_zero)]
      simp only [map_div₀]; field_simp [hAC]
    have hc₀_inv : c₀.IsInvertible := by
      rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
        LCRCircuit.isInvertible_elem, LCRElement.isInvertible_resistor_iff,
        LCRElement.isInvertible_capacitor_iff, ← LCRCircuit.impedance_series, hc₀_imp]
      exact ⟨div_ne_zero ha hA, trivial,
        div_ne_zero (ratFunc_linear_ne_zero (.inl ha)) (mul_ne_zero hAC RatFunc.X_ne_zero)⟩
    let pre := LCRCircuit.series (.elem (.inductor (1 / A))) c₀
    have himp : pre.impedance =
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C A * RatFunc.X) := by
      simp only [pre, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
        LCRElement.impedance_inductor, hc₀_imp, add_div' _ _ _ (mul_ne_zero hAC RatFunc.X_ne_zero)]
      congr 1; simp only [map_div₀, map_one]; field_simp [hAC]; ring
    have hinv : pre.IsInvertible := by
      rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
        LCRElement.isInvertible_inductor_iff, ← LCRCircuit.impedance_series, himp]
      exact ⟨one_div_ne_zero hA, hc₀_inv, div_ne_zero hq (mul_ne_zero hAC RatFunc.X_ne_zero)⟩
    exact dual_quad_of_inv pre (by simp [pre, c₀]) (by simp [pre, c₀]) himp hinv

private lemma rrc_zeroA_step {a b B r : ℝ} (hB : B ≠ 0) (hr : r ≠ 0) (c : LCRCircuit ℝ)
    (hc_cnt : c.count ≤ 4) (hc_sp : c.IsSeriesParallel) (hc_inv : c.IsInvertible)
    (hc_imp : c.impedance =
      RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C (b - r * B))) :
    ∃ c' : LCRCircuit ℝ, c'.count ≤ 5 ∧ c'.IsSeriesParallel ∧ c'.IsInvertible ∧
      c'.impedance = RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  have hBC := ratFuncC_ne_zero hB
  obtain ⟨hdimp, hdsp, hdinv⟩ := LCRCircuit.dual_impedance c hc_sp hc_inv
  let pre := (c.dual hc_sp hc_inv).series (.elem (.resistor r))
  have hpre_imp : pre.impedance =
      (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) / RatFunc.C B := by
    simp only [pre, LCRCircuit.impedance_series, hdimp, hc_imp, inv_div, LCRCircuit.impedance_elem,
      LCRElement.impedance_resistor, div_add' _ _ _ hBC]
    congr 1; simp only [map_sub, map_mul]; ring
  have hpre_sp : pre.IsSeriesParallel := by simp [pre, hdsp]
  have hpre_inv : pre.IsInvertible := by
    rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
      LCRElement.isInvertible_resistor_iff, ← LCRCircuit.impedance_series, hpre_imp]
    exact ⟨hdinv, hr, div_ne_zero (ratFunc_quad_ne_zero a b) hBC⟩
  obtain ⟨hdimp2, hdsp2, hdinv2⟩ := LCRCircuit.dual_impedance pre hpre_sp hpre_inv
  refine ⟨pre.dual hpre_sp hpre_inv, ?_, hdsp2, hdinv2, by rw [hdimp2, hpre_imp, inv_div]⟩
  rw [LCRCircuit.dual_count]; simp only [pre, LCRCircuit.count_series, LCRCircuit.count_elem,
    LCRCircuit.dual_count]; omega

private lemma exists_rrc_zeroA (a b B : ℝ) (hB : B ≠ 0) (hdisc : a ^ 2 - 4 * b < 0) :
    ∃ c : LCRCircuit ℝ, c.count ≤ 5 ∧ c.IsSeriesParallel ∧ c.IsInvertible ∧
      c.impedance = RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  have hb_pos := (quadForm_pos (A := 0) (B := B) hdisc (.inr hB)).1
  by_cases ha : a = 0
  · let c₁ := (rcUnitCircuit (B / 2) 1 (div_ne_zero hB two_ne_zero) one_ne_zero).series
      (rcUnitCircuit (-B / 2) (-1) (div_ne_zero (neg_ne_zero.mpr hB) two_ne_zero) (by norm_num))
    have hb_eq : b - ((b + 1) / B) * B = -1 := by field_simp [hB]; ring
    have hc₁_imp : c₁.impedance = RatFunc.C B /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C (b - ((b + 1) / B) * B)) := by
      have hX1 := ratFunc_X_sub_C_ne_zero (1 : ℝ); have hXm1 := ratFunc_X_sub_C_ne_zero (-1 : ℝ)
      rw [hb_eq]; simp only [c₁, LCRCircuit.impedance_series, rcUnitCircuit_impedance,
        div_add_div _ _ hX1 hXm1, ha, map_zero, zero_mul, add_zero]
      congr 1 <;> [simp only [map_neg, map_div₀, map_one, map_ofNat]; simp only [map_neg, map_one]]
        <;> ring
    exact rrc_zeroA_step hB (div_ne_zero (by linarith) hB) c₁ (by simp [c₁])
      (by simp [c₁, rcUnitCircuit_isSeriesParallel]) (by
        rw [LCRCircuit.isInvertible_series, ← LCRCircuit.impedance_series, hc₁_imp]
        exact ⟨rcUnitCircuit_isInvertible _ _ _ _, rcUnitCircuit_isInvertible _ _ _ _,
          div_ne_zero (ratFuncC_ne_zero hB) (ratFunc_quad_ne_zero a _)⟩) hc₁_imp
  · have haC := ratFuncC_ne_zero ha
    let c₀ := (LCRCircuit.elem (.capacitor (a / B) (div_ne_zero ha hB))).series
      (rcUnitCircuit (-B / a) (-a) (div_ne_zero (neg_ne_zero.mpr hB) ha) (neg_ne_zero.mpr ha))
    have hb_eq : b - (b / B) * B = 0 := by field_simp [hB]; ring
    have hc₀_imp : c₀.impedance = RatFunc.C B /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C (b - (b / B) * B)) := by
      have hXa := ratFunc_X_sub_C_ne_zero (-a); rw [hb_eq]
      simp only [c₀, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
        LCRElement.impedance_capacitor, rcUnitCircuit_impedance, cap_inv_eq,
        div_add_div _ _ RatFunc.X_ne_zero hXa, map_zero, add_zero]
      congr 1
      · simp only [map_neg, map_div₀, map_inv₀]; field_simp [haC]; ring
      · simp only [map_neg]; ring
    exact rrc_zeroA_step hB (div_ne_zero hb_pos.ne' hB) c₀ (by simp [c₀])
      (by simp [c₀, rcUnitCircuit_isSeriesParallel]) (by
        rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
          LCRElement.isInvertible_capacitor_iff, ← LCRCircuit.impedance_series, hc₀_imp]
        exact ⟨trivial, rcUnitCircuit_isInvertible _ _ _ _,
          div_ne_zero (ratFuncC_ne_zero hB) (ratFunc_quad_ne_zero a _)⟩) hc₀_imp

/-- Series-parallel realization of `(A s + B) / (s^2 + a s + b)` for any `a, b, A, B : ℝ` with
`a^2 - 4b < 0`, using `4` components when `A ≠ 0 ∧ B ≠ 0` and at most `5` components overall. -/
noncomputable def rrcType2TermCircuit (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    LCRCircuit ℝ := by
  classical
  exact if hA : A = 0 then
    if hB : B = 0 then .elem (.resistor 0)
    else Classical.choose (exists_rrc_zeroA a b B hB hdisc)
  else
    if hB : B = 0 then Classical.choose (exists_rrc_zeroB a b A hA hdisc)
    else rrcType2Config1 a b A B hA hB hdisc

private lemma rrcType2TermCircuit_spec (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2TermCircuit a b A B hdisc).count ≤ 5 ∧
      (A ≠ 0 → B ≠ 0 → (rrcType2TermCircuit a b A B hdisc).count = 4) ∧
      (rrcType2TermCircuit a b A B hdisc).IsSeriesParallel ∧
      (A ≠ 0 ∨ B ≠ 0 → (rrcType2TermCircuit a b A B hdisc).IsInvertible) ∧
      (rrcType2TermCircuit a b A B hdisc).ParallelNonzero ∧
      (rrcType2TermCircuit a b A B hdisc).impedance = (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) := by
  classical
  by_cases hA : A = 0 <;> by_cases hB : B = 0
  · subst hA; subst hB; simp [rrcType2TermCircuit]
  · subst hA; have hs := Classical.choose_spec (exists_rrc_zeroA a b B hB hdisc)
    have hdef : rrcType2TermCircuit a b 0 B hdisc =
        Classical.choose (exists_rrc_zeroA a b B hB hdisc) := by simp [rrcType2TermCircuit, hB]
    refine ⟨hdef ▸ hs.1, fun h0 _ ↦ absurd rfl h0, hdef ▸ hs.2.1, fun _ ↦ hdef ▸ hs.2.2.1,
      hdef ▸ hs.2.2.1.parallelNonzero, by simpa [hdef] using hs.2.2.2⟩
  · subst hB; have hs := Classical.choose_spec (exists_rrc_zeroB a b A hA hdisc)
    have hdef : rrcType2TermCircuit a b A 0 hdisc =
        Classical.choose (exists_rrc_zeroB a b A hA hdisc) := by simp [rrcType2TermCircuit, hA]
    refine ⟨hdef ▸ hs.1.trans (by norm_num), fun _ h0 ↦ absurd rfl h0, hdef ▸ hs.2.1,
      fun _ ↦ hdef ▸ hs.2.2.1, hdef ▸ hs.2.2.1.parallelNonzero, by simpa [hdef] using hs.2.2.2⟩
  · have hdef : rrcType2TermCircuit a b A B hdisc = rrcType2Config1 a b A B hA hB hdisc := by
      simp [rrcType2TermCircuit, hA, hB]
    refine ⟨by simp [hdef], fun _ _ ↦ by simp [hdef],
      hdef ▸ rrcType2Config1_isSeriesParallel a b A B hA hB hdisc,
      fun _ ↦ hdef ▸ rrcType2Config1_isInvertible a b A B hA hB hdisc,
      hdef ▸ (rrcType2Config1_isInvertible a b A B hA hB hdisc).parallelNonzero,
      hdef ▸ rrcType2Config1_impedance a b A B hA hB hdisc⟩

/-- Component count of `rrcType2TermCircuit` is at most `5`. -/
theorem rrcType2TermCircuit_count_le (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2TermCircuit a b A B hdisc).count ≤ 5 := (rrcType2TermCircuit_spec a b A B hdisc).1

/-- Component count of `rrcType2TermCircuit` equals `4` when `A ≠ 0` and `B ≠ 0`. -/
theorem rrcType2TermCircuit_count_eq (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (hA : A ≠ 0) (hB : B ≠ 0) : (rrcType2TermCircuit a b A B hdisc).count = 4 :=
  (rrcType2TermCircuit_spec a b A B hdisc).2.1 hA hB

/-- Every `rrcType2TermCircuit` is series-parallel. -/
theorem rrcType2TermCircuit_isSeriesParallel (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2TermCircuit a b A B hdisc).IsSeriesParallel :=
  (rrcType2TermCircuit_spec a b A B hdisc).2.2.1

/-- `rrcType2TermCircuit` is invertible whenever `A ≠ 0 ∨ B ≠ 0`. -/
theorem rrcType2TermCircuit_isInvertible (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (hAB : A ≠ 0 ∨ B ≠ 0) : (rrcType2TermCircuit a b A B hdisc).IsInvertible :=
  (rrcType2TermCircuit_spec a b A B hdisc).2.2.2.1 hAB

/-- Every `rrcType2TermCircuit` satisfies `ParallelNonzero`. -/
theorem rrcType2TermCircuit_parallelNonzero (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2TermCircuit a b A B hdisc).ParallelNonzero :=
  (rrcType2TermCircuit_spec a b A B hdisc).2.2.2.2.1

/-- `rrcType2TermCircuit` realizes `(A s + B) / (s^2 + a s + b)`. -/
theorem rrcType2TermCircuit_impedance (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) :
    (rrcType2TermCircuit a b A B hdisc).impedance =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) :=
  (rrcType2TermCircuit_spec a b A B hdisc).2.2.2.2.2

end SecondSum

/-! ### Section 3.3: Reciprocal Dual for Squarefree and Arbitrary Polynomials -/

section PolynomialDual

private lemma sum_fintype_ite_of_nodup {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [AddCommMonoid R] (g : α → R) (l : List α) (hl : l.Nodup) :
    (l.map g).sum = ∑ x : α, (if x ∈ l then g x else 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [List.mem_cons, true_or, ↓reduceIte, hl.1, zero_add]
    congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]

private lemma sum_distinct_terms_eq {m n : ℕ} {d : Fin m → ℝ} {a b : Fin n → ℝ}
    (D : Fin m → ℝ) (A B : Fin n → ℝ) (items : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ))
    (hnodup : (items.map Prod.fst).Nodup)
    (hitems : ∀ p ∈ items, match p.1 with
      | .inl i => p.2.impedance = RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))
      | .inr l => p.2.impedance = (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
          (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) :
    ((items.map Prod.snd).map LCRCircuit.impedance).sum =
      (∑ i : Fin m, RatFunc.C (if .inl i ∈ items.map Prod.fst then D i else 0) /
          (RatFunc.X - RatFunc.C (d i))) +
        (∑ l : Fin n, (RatFunc.C (if .inr l ∈ items.map Prod.fst then A l else 0) * RatFunc.X +
            RatFunc.C (if .inr l ∈ items.map Prod.fst then B l else 0)) /
          (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) := by
  classical
  let g : Fin m ⊕ Fin n → RatFunc ℝ
    | .inl i => RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))
    | .inr l => (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
        (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))
  have hmap : (items.map Prod.snd).map LCRCircuit.impedance = (items.map Prod.fst).map g := by
    rw [List.map_map, List.map_map]; refine List.map_congr_left fun p hp ↦ ?_
    have hp' := hitems p hp
    cases hp1 : p.1 <;> simp only [Function.comp_apply, g, hp1] at hp' ⊢ <;> exact hp'
  rw [hmap, sum_fintype_ite_of_nodup g _ hnodup, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : .inl i ∈ items.map Prod.fst <;> simp [g, h]
  · exact Finset.sum_congr rfl fun l _ ↦ by
      by_cases h : .inr l ∈ items.map Prod.fst <;> simp [g, h]

private lemma realPartialFraction_unique_simple {m n : ℕ} {d : Fin m → ℝ} {a b : Fin n → ℝ}
    (hd : Function.Injective d) (hab : Function.Injective (fun l ↦ (a l, b l)))
    (hdisc : ∀ l, a l ^ 2 - 4 * b l < 0) (D : Fin m → ℝ) (A B : Fin n → ℝ)
    (hzero : (∑ i : Fin m, RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))) +
      (∑ l : Fin n, (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
        (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) = 0) :
    (∀ i, D i = 0) ∧ (∀ l, A l = 0 ∧ B l = 0) := by
  have hpf : algebraMap ℝ[X] (RatFunc ℝ) 0 +
      (∑ i : Fin m, ∑ r : Fin 1, RatFunc.C ((fun i _ ↦ D i) i r) /
        (RatFunc.X - RatFunc.C (d i)) ^ (r.1 + 1)) +
      (∑ l : Fin n, ∑ r : Fin 1,
        (RatFunc.C ((fun l _ ↦ A l) l r) * RatFunc.X + RatFunc.C ((fun l _ ↦ B l) l r)) /
        (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.1 + 1)) =
      algebraMap ℝ[X] (RatFunc ℝ) 0 +
      (∑ i : Fin m, ∑ r : Fin 1, RatFunc.C (0 : ℝ) / (RatFunc.X - RatFunc.C (d i)) ^ (r.1 + 1)) +
      (∑ l : Fin n, ∑ r : Fin 1, (RatFunc.C (0 : ℝ) * RatFunc.X + RatFunc.C (0 : ℝ)) /
        (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.1 + 1)) := by
    simp only [map_zero, zero_mul, zero_add, zero_div, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_one, Fin.val_zero, pow_one]; exact hzero
  obtain ⟨_, hD0, hA0, hB0⟩ :=
    RatFunc.realPartialFraction_unique (R := ℝ) (j := fun _ ↦ 1) (k := fun _ ↦ 1) hd hab hdisc
      (P₁ := 0) (P₂ := 0) (D₁ := fun i _ ↦ D i) (D₂ := fun _ _ ↦ 0)
      (A₁ := fun l _ ↦ A l) (A₂ := fun _ _ ↦ 0) (B₁ := fun l _ ↦ B l) (B₂ := fun _ _ ↦ 0) hpf
  exact ⟨fun i ↦ hD0 i 0, fun l ↦ ⟨hA0 l 0, hB0 l 0⟩⟩

/-- Given a nonempty duplicate-free list of invertible series-parallel circuits whose impedances
belong to distinct simple real-pole or simple negative-discriminant quadratic partial-fraction
terms, every suffix impedance sum is nonzero by `RatFunc.realPartialFraction_unique`, so chaining
them in series yields an invertible series-parallel circuit. -/
theorem seriesInvertible_of_distinct_terms
    {m n : ℕ} {d : Fin m → ℝ} {a b : Fin n → ℝ}
    (hd : Function.Injective d)
    (hab : Function.Injective (fun l ↦ (a l, b l)))
    (hdisc : ∀ l, a l ^ 2 - 4 * b l < 0)
    (D : Fin m → ℝ) (A B : Fin n → ℝ)
    (items : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ))
    (hne : items ≠ [])
    (hnodup : (items.map Prod.fst).Nodup)
    (hitems : ∀ p ∈ items, p.2.IsSeriesParallel ∧ p.2.IsInvertible ∧
      match p.1 with
      | .inl i => D i ≠ 0 ∧ p.2.impedance = RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))
      | .inr l => (A l ≠ 0 ∨ B l ≠ 0) ∧ p.2.impedance =
          (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) :
    (seriesChain (items.map Prod.snd)).IsSeriesParallel ∧
      (seriesChain (items.map Prod.snd)).IsInvertible := by
  classical
  match items with
  | [] => exact absurd rfl hne
  | [p] => exact ⟨(hitems p List.mem_cons_self).1, (hitems p List.mem_cons_self).2.1⟩
  | p :: q :: rest =>
    have hnodup' : ((q :: rest).map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have ih := seriesInvertible_of_distinct_terms hd hab hdisc D A B (q :: rest)
      (List.cons_ne_nil _ _) hnodup' fun r hr ↦ hitems r (List.mem_cons_of_mem p hr)
    have hp := hitems p List.mem_cons_self
    have hne_sum : p.2.impedance + (seriesChain ((q :: rest).map Prod.snd)).impedance ≠ 0 := by
      intro hzero; rw [impedance_seriesChain] at hzero
      have hsum := sum_distinct_terms_eq D A B (p :: q :: rest) hnodup fun r hr ↦ by
        have hr' := (hitems r hr).2.2
        cases hr1 : r.1 <;> simp only [hr1] at hr' ⊢ <;> exact hr'.2
      have hzero' : (∑ i : Fin m, RatFunc.C (if .inl i ∈ (p :: q :: rest).map Prod.fst
            then D i else 0) / (RatFunc.X - RatFunc.C (d i))) +
          (∑ l : Fin n,
            (RatFunc.C (if .inr l ∈ (p :: q :: rest).map Prod.fst then A l else 0) * RatFunc.X +
              RatFunc.C (if .inr l ∈ (p :: q :: rest).map Prod.fst then B l else 0)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) = 0 := by
        rw [← hsum]; simpa only [List.map_cons, List.sum_cons] using hzero
      obtain ⟨hD0, hAB0⟩ := realPartialFraction_unique_simple hd hab hdisc _ _ _ hzero'
      have hp_spec := hp.2.2
      cases hp1 : p.1 with
      | inl i =>
        rw [hp1] at hp_spec
        have hmem : .inl i ∈ (p :: q :: rest).map Prod.fst :=
          List.mem_map.mpr ⟨p, List.mem_cons_self, hp1⟩
        have hDi := hD0 i; simp only [hmem, ↓reduceIte] at hDi; exact hp_spec.1 hDi
      | inr l =>
        rw [hp1] at hp_spec
        have hmem : .inr l ∈ (p :: q :: rest).map Prod.fst :=
          List.mem_map.mpr ⟨p, List.mem_cons_self, hp1⟩
        obtain ⟨hAl, hBl⟩ := hAB0 l; simp only [hmem, ↓reduceIte] at hAl hBl
        exact hp_spec.1.elim (· hAl) (· hBl)
    simp only [List.map_cons, seriesChain_cons_cons, LCRCircuit.isSeriesParallel_series,
      LCRCircuit.isInvertible_series]
    exact ⟨⟨hp.1, ih.1⟩, ⟨hp.2.1, ih.2, hne_sum⟩⟩

private lemma inv_algebraMap_denom_spec {P : ℝ[X]} (hP : Squarefree P) :
    let f : RatFunc ℝ := (algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹
    Squarefree f.denom ∧ f.denom.natDegree = P.natDegree ∧ f.num.natDegree = 0 := by
  intro f; have hP0 : P ≠ 0 := hP.ne_zero
  have hcross : f.num * P = f.denom := by
    apply RatFunc.algebraMap_injective ℝ
    have hfrac : algebraMap ℝ[X] (RatFunc ℝ) f.num / algebraMap ℝ[X] (RatFunc ℝ) f.denom =
        1 / algebraMap ℝ[X] (RatFunc ℝ) P := by rw [RatFunc.num_div_denom, one_div]
    rwa [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
      (RatFunc.algebraMap_ne_zero hP0), one_mul, ← map_mul] at hfrac
  have hunit : IsUnit f.num :=
    (RatFunc.isCoprime_num_denom f).isUnit_of_dvd' dvd_rfl ⟨P, hcross.symm⟩
  have hnum0 : f.num.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg : f.denom.natDegree = P.natDegree := by
    rw [← hcross, Polynomial.natDegree_mul hunit.ne_zero hP0, hnum0, zero_add]
  obtain ⟨u, hu⟩ := hunit
  exact ⟨hP.squarefree_of_dvd ⟨(u⁻¹ : ℝ[X]ˣ), by
    rw [← hcross, ← hu]; simp [mul_assoc, mul_left_comm]⟩, hdeg, hnum0⟩

private lemma exists_invSquarefree (P : ℝ[X]) (hP : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.IsInvertible ∧ c.count ≤ 5 * P.natDegree ∧
      c.impedance = (algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹ := by
  classical
  let f : RatFunc ℝ := (algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹
  have hf_spec := inv_algebraMap_denom_spec hP
  obtain ⟨Q, m, n, d, a, b, D, A, B, hd, hab, hdisc, hmn, hQlt, _, hf_eq⟩ :=
    RatFunc.exists_realPartialFraction_of_squarefree hf_spec.1
  have hQ0 : Q = 0 := hQlt (by rw [hf_spec.2.1, hf_spec.2.2]; exact hdeg)
  let lLin : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ) :=
    ((List.finRange m).filter (fun i ↦ D i ≠ 0)).map fun i ↦ (.inl i, rcTermCircuit (D i) (d i))
  let lQuad : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ) :=
    ((List.finRange n).filter (fun l ↦ A l ≠ 0 ∨ B l ≠ 0)).map
      fun l ↦ (.inr l, rrcType2TermCircuit (a l) (b l) (A l) (B l) (hdisc l))
  let items := lLin ++ lQuad
  have hne : items ≠ [] := by
    intro hnil; obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hnil
    have hD0 : ∀ i : Fin m, D i = 0 := fun i ↦ by
      by_contra h
      have hmem : (.inl i, rcTermCircuit (D i) (d i)) ∈ lLin := List.mem_map.mpr
        ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩, rfl⟩
      rw [h1] at hmem; cases hmem
    have hAB0 : ∀ l : Fin n, A l = 0 ∧ B l = 0 := fun l ↦ by
      by_contra h; have hAB' : A l ≠ 0 ∨ B l ≠ 0 := by tauto
      have hmem : (.inr l, rrcType2TermCircuit (a l) (b l) (A l) (B l) (hdisc l)) ∈ lQuad :=
        List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hAB'⟩, rfl⟩
      rw [h2] at hmem; cases hmem
    have hf0 : f = 0 := by
      dsimp only [f]; rw [hf_eq, hQ0, map_zero, zero_add]
      simp [hD0, fun l ↦ (hAB0 l).1, fun l ↦ (hAB0 l).2]
    exact inv_ne_zero (RatFunc.algebraMap_ne_zero hP.ne_zero) hf0
  have hnodup : (items.map Prod.fst).Nodup := by
    rw [List.map_append]; refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.map_map]; exact ((List.nodup_finRange m).filter _).map fun _ _ h ↦ Sum.inl.inj h
    · rw [List.map_map]; exact ((List.nodup_finRange n).filter _).map fun _ _ h ↦ Sum.inr.inj h
    · intro x hx₁ y hy hxy; rw [List.mem_map] at hx₁ hy
      obtain ⟨p₁, hp₁, rfl⟩ := hx₁; obtain ⟨p₂, hp₂, rfl⟩ := hy; rw [List.mem_map] at hp₁ hp₂
      obtain ⟨i, _, rfl⟩ := hp₁; obtain ⟨l, _, rfl⟩ := hp₂; cases hxy
  have hitems : ∀ p ∈ items, p.2.IsSeriesParallel ∧ p.2.IsInvertible ∧
      match p.1 with
      | .inl i => D i ≠ 0 ∧ p.2.impedance = RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))
      | .inr l => (A l ≠ 0 ∨ B l ≠ 0) ∧ p.2.impedance =
          (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) := by
    intro p hp; rcases List.mem_append.mp hp with hp | hp <;> rw [List.mem_map] at hp
    · obtain ⟨i, hi, rfl⟩ := hp; have hDi : D i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
      exact ⟨rcTermCircuit_isSeriesParallel _ _, rcTermCircuit_isInvertible hDi _,
        hDi, rcTermCircuit_impedance _ _⟩
    · obtain ⟨l, hl, rfl⟩ := hp
      have hABl : A l ≠ 0 ∨ B l ≠ 0 := by simpa using (List.mem_filter.mp hl).2
      exact ⟨rrcType2TermCircuit_isSeriesParallel _ _ _ _ _,
        rrcType2TermCircuit_isInvertible _ _ _ _ _ hABl, hABl,
        rrcType2TermCircuit_impedance _ _ _ _ _⟩
  obtain ⟨hsp, hinv⟩ :=
    seriesInvertible_of_distinct_terms hd hab hdisc D A B items hne hnodup hitems
  have himp : (seriesChain (items.map Prod.snd)).impedance = f := by
    rw [impedance_seriesChain, sum_distinct_terms_eq D A B items hnodup fun r hr ↦ by
      have hr' := (hitems r hr).2.2; cases hr1 : r.1 <;> simp only [hr1] at hr' ⊢ <;> exact hr'.2]
    dsimp only [f]; rw [hf_eq, hQ0, map_zero, zero_add]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hDi : D i = 0
      · simp [hDi]
      · have hmem : .inl i ∈ items.map Prod.fst := List.mem_map.mpr
          ⟨(.inl i, rcTermCircuit (D i) (d i)), List.mem_append_left _ (List.mem_map.mpr
            ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hDi⟩, rfl⟩), rfl⟩
        simp [hmem]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hABl : A l ≠ 0 ∨ B l ≠ 0
      · have hmem : .inr l ∈ items.map Prod.fst := List.mem_map.mpr
          ⟨(.inr l, rrcType2TermCircuit (a l) (b l) (A l) (B l) (hdisc l)),
            List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr
              ⟨List.mem_finRange l, decide_eq_true hABl⟩, rfl⟩), rfl⟩
        simp [hmem]
      · push Not at hABl; simp [hABl.1, hABl.2]
  have hcnt : (seriesChain (items.map Prod.snd)).count ≤ 5 * P.natDegree := by
    rw [count_seriesChain_of_ne_nil (by simp [hne]), List.map_map, List.map_append, List.sum_append]
    have hcnt1 : (lLin.map (LCRCircuit.count ∘ Prod.snd)).sum ≤ 2 * m :=
      (list_sum_map_le lLin (LCRCircuit.count ∘ Prod.snd) 2 fun p hp ↦ by
        dsimp only [lLin] at hp; rw [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
        exact rcTermCircuit_count_le _ _).trans (Nat.mul_le_mul_left 2
          (by simpa [lLin, List.length_finRange] using
            List.length_filter_le (fun i ↦ decide (D i ≠ 0)) (List.finRange m)))
    have hcnt2 : (lQuad.map (LCRCircuit.count ∘ Prod.snd)).sum ≤ 5 * n :=
      (list_sum_map_le lQuad (LCRCircuit.count ∘ Prod.snd) 5 fun p hp ↦ by
        dsimp only [lQuad] at hp; rw [List.mem_map] at hp; obtain ⟨l, _, rfl⟩ := hp
        exact rrcType2TermCircuit_count_le _ _ _ _ _).trans (Nat.mul_le_mul_left 5
          (by simpa [lQuad, List.length_finRange] using
            List.length_filter_le (fun l ↦ decide (A l ≠ 0 ∨ B l ≠ 0)) (List.finRange n)))
    have hm_eq : m + 2 * n = P.natDegree := hmn.trans hf_spec.2.1; omega
  exact ⟨seriesChain (items.map Prod.snd), hsp, hinv, hcnt, himp⟩

/-- Reciprocal-dual series-parallel LCR realization of any squarefree polynomial `P : ℝ[X]`
(`Fig. P_form`). -/
noncomputable def squarefreePolyCircuit (P : ℝ[X]) (hP : Squarefree P) : LCRCircuit ℝ := by
  classical
  exact if hdeg : P.natDegree = 0 then .elem (.resistor (P.coeff 0))
  else
    let ex := exists_invSquarefree P hP (Nat.pos_of_ne_zero hdeg)
    let h := Classical.choose_spec ex
    (Classical.choose ex).dual h.1 h.2.1

private lemma squarefreePolyCircuit_spec (P : ℝ[X]) (hP : Squarefree P) :
    (squarefreePolyCircuit P hP).IsSeriesParallel ∧ (squarefreePolyCircuit P hP).IsInvertible ∧
      (squarefreePolyCircuit P hP).count ≤ 5 * P.natDegree + 1 ∧
      (1 ≤ P.natDegree → (squarefreePolyCircuit P hP).count ≤ 5 * P.natDegree) ∧
      (squarefreePolyCircuit P hP).impedance = algebraMap ℝ[X] (RatFunc ℝ) P := by
  classical
  by_cases hdeg : P.natDegree = 0
  · have hdef : squarefreePolyCircuit P hP = .elem (.resistor (P.coeff 0)) := by
      simp [squarefreePolyCircuit, hdeg]
    have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP.ne_zero
      (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, Polynomial.C_0])
    have himp : (LCRCircuit.elem (LCRElement.resistor (P.coeff 0))).impedance =
        algebraMap ℝ[X] (RatFunc ℝ) P := by
      rw [LCRCircuit.impedance_elem, LCRElement.impedance_resistor]
      conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C]
    refine ⟨by simp [hdef], by simpa [hdef] using hc0, by simp [hdef], fun h1 ↦ by omega,
      hdef ▸ himp⟩
  · have hpos := Nat.pos_of_ne_zero hdeg
    let ex := exists_invSquarefree P hP hpos; have hs := Classical.choose_spec ex
    have hdef : squarefreePolyCircuit P hP = (Classical.choose ex).dual hs.1 hs.2.1 := by
      simp [squarefreePolyCircuit, hdeg]
    have hd := LCRCircuit.dual_impedance (Classical.choose ex) hs.1 hs.2.1
    rw [hdef]
    refine ⟨hd.2.1, hd.2.2, ?_, fun _ ↦ ?_, by rw [hd.1, hs.2.2.2, inv_inv]⟩
    · rw [LCRCircuit.dual_count]; exact hs.2.2.1.trans (Nat.le_succ _)
    · rw [LCRCircuit.dual_count]; exact hs.2.2.1

/-- Every `squarefreePolyCircuit` is series-parallel. -/
theorem squarefreePolyCircuit_isSeriesParallel (P : ℝ[X]) (hP : Squarefree P) :
    (squarefreePolyCircuit P hP).IsSeriesParallel := (squarefreePolyCircuit_spec P hP).1

/-- Every `squarefreePolyCircuit` is invertible. -/
theorem squarefreePolyCircuit_isInvertible (P : ℝ[X]) (hP : Squarefree P) :
    (squarefreePolyCircuit P hP).IsInvertible := (squarefreePolyCircuit_spec P hP).2.1

/-- Component count of `squarefreePolyCircuit P` is at most `5 * P.natDegree + 1`. -/
theorem squarefreePolyCircuit_count_le (P : ℝ[X]) (hP : Squarefree P) :
    (squarefreePolyCircuit P hP).count ≤ 5 * P.natDegree + 1 :=
  (squarefreePolyCircuit_spec P hP).2.2.1

/-- For `1 ≤ P.natDegree`, component count of `squarefreePolyCircuit P` is at most
`5 * P.natDegree`. -/
theorem squarefreePolyCircuit_count_le_of_pos {P : ℝ[X]} (hP : Squarefree P)
    (hdeg : 1 ≤ P.natDegree) : (squarefreePolyCircuit P hP).count ≤ 5 * P.natDegree :=
  (squarefreePolyCircuit_spec P hP).2.2.2.1 hdeg

/-- `squarefreePolyCircuit P` realizes `algebraMap ℝ[X] (RatFunc ℝ) P`. -/
theorem squarefreePolyCircuit_impedance (P : ℝ[X]) (hP : Squarefree P) :
    (squarefreePolyCircuit P hP).impedance = algebraMap ℝ[X] (RatFunc ℝ) P :=
  (squarefreePolyCircuit_spec P hP).2.2.2.2

private lemma exists_ne_zero_squarefree_sub_C {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree) :
    ∃ c : ℝ, c ≠ 0 ∧ Squarefree (P - Polynomial.C c) := by
  classical
  let D : ℝ[X] := Polynomial.derivative P
  have hD0 : D ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  let S : Finset ℝ[X] := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  let pick : ℝ[X] → ℝ := fun q ↦ if h : ∃ c : ℝ, q ∣ P - Polynomial.C c then h.choose else 0
  obtain ⟨c, hc_not⟩ := Infinite.exists_notMem_finset (insert 0 (S.image pick))
  have hc0 : c ≠ 0 := fun h ↦ hc_not (by simp [h])
  have hcop : IsCoprime (P - Polynomial.C c) D := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ hD0 h.2) fun z hz_nu hz0 hzP hzD ↦ ?_
    obtain ⟨q, hq_irr, hqz⟩ := WfDvdMonoid.exists_irreducible_factor hz_nu hz0
    obtain ⟨q', hq'_mem, hqq'⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hD0 hq_irr (hqz.trans hzD)
    have hq'P : q' ∣ P - Polynomial.C c := hqq'.symm.dvd.trans (hqz.trans hzP)
    have hpick : q' ∣ P - Polynomial.C (pick q') := by
      have hex : ∃ c', q' ∣ P - Polynomial.C c' := ⟨c, hq'P⟩
      simpa [pick, hex] using hex.choose_spec
    have hdiff : q' ∣ Polynomial.C (c - pick q') := by
      have hsub := dvd_sub hpick hq'P; rwa [sub_sub_sub_cancel_left, ← Polynomial.C_sub] at hsub
    have hc_eq : c = pick q' := by
      by_contra hne
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q' hq'_mem).not_isUnit
        (isUnit_of_dvd_unit hdiff (Polynomial.isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit))
    exact hc_not (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q', Multiset.mem_toFinset.mpr hq'_mem, hc_eq.symm⟩))
  exact ⟨c, hc0, Polynomial.Separable.squarefree (by
    rwa [Polynomial.separable_def, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero])⟩

/-- Series-parallel LCR realization of an arbitrary polynomial `P : ℝ[X]`, shifting non-constant
polynomials by a nonzero scalar `c` so that `P - C c` is squarefree. -/
noncomputable def polySeriesParallelCircuit (P : ℝ[X]) : LCRCircuit ℝ := by
  classical
  exact if hP : P = 0 then .elem (.resistor 0)
  else if hdeg : P.natDegree = 0 then .elem (.resistor (P.coeff 0))
  else
    let ex := exists_ne_zero_squarefree_sub_C (Nat.pos_of_ne_zero hdeg)
    let c := Classical.choose ex
    let hspec := Classical.choose_spec ex
    (squarefreePolyCircuit (P - Polynomial.C c) hspec.2).series (.elem (.resistor c))

private lemma polySeriesParallelCircuit_spec (P : ℝ[X]) :
    (polySeriesParallelCircuit P).IsSeriesParallel ∧ (polySeriesParallelCircuit P).ParallelNonzero ∧
      (P ≠ 0 → (polySeriesParallelCircuit P).IsInvertible) ∧
      (polySeriesParallelCircuit P).count ≤ 6 * P.natDegree + 1 ∧
      (1 ≤ P.natDegree → (polySeriesParallelCircuit P).count ≤ 6 * P.natDegree) ∧
      (polySeriesParallelCircuit P).impedance = algebraMap ℝ[X] (RatFunc ℝ) P := by
  classical
  by_cases hP : P = 0
  · subst hP; simp [polySeriesParallelCircuit]
  · by_cases hdeg : P.natDegree = 0
    · have hdef : polySeriesParallelCircuit P = .elem (.resistor (P.coeff 0)) := by
        simp [polySeriesParallelCircuit, hP, hdeg]
      have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, Polynomial.C_0])
      have himp : (LCRCircuit.elem (LCRElement.resistor (P.coeff 0))).impedance =
          algebraMap ℝ[X] (RatFunc ℝ) P := by
        rw [LCRCircuit.impedance_elem, LCRElement.impedance_resistor]
        conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C]
      refine ⟨by simp [hdef], by simp [hdef], fun _ ↦ by simpa [hdef] using hc0,
        by simp [hdef], fun h1 ↦ by omega, hdef ▸ himp⟩
    · have hpos := Nat.pos_of_ne_zero hdeg
      have hspec := Classical.choose_spec (exists_ne_zero_squarefree_sub_C hpos)
      have hdef : polySeriesParallelCircuit P =
          (squarefreePolyCircuit (P - Polynomial.C
            (Classical.choose (exists_ne_zero_squarefree_sub_C hpos))) hspec.2).series
            (.elem (.resistor (Classical.choose (exists_ne_zero_squarefree_sub_C hpos)))) := by
        simp [polySeriesParallelCircuit, hP, hdeg]
      have himp : (polySeriesParallelCircuit P).impedance = algebraMap ℝ[X] (RatFunc ℝ) P := by
        rw [hdef, LCRCircuit.impedance_series, squarefreePolyCircuit_impedance,
          LCRCircuit.impedance_elem, LCRElement.impedance_resistor, map_sub, RatFunc.algebraMap_C,
          sub_add_cancel]
      have hcnt_le : (polySeriesParallelCircuit P).count ≤ 6 * P.natDegree := by
        rw [hdef, LCRCircuit.count_series, LCRCircuit.count_elem]
        have hcnt := squarefreePolyCircuit_count_le_of_pos hspec.2
          (by rw [Polynomial.natDegree_sub_C]; exact hpos)
        rw [Polynomial.natDegree_sub_C] at hcnt; omega
      refine ⟨?_, ?_, ?_, hcnt_le.trans (Nat.le_succ _), fun _ ↦ hcnt_le, himp⟩
      · rw [hdef, LCRCircuit.isSeriesParallel_series]
        exact ⟨squarefreePolyCircuit_isSeriesParallel _ _, by simp⟩
      · rw [hdef, LCRCircuit.parallelNonzero_series]
        exact ⟨(squarefreePolyCircuit_isInvertible _ _).parallelNonzero, by simp⟩
      · intro _; rw [hdef, LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
          LCRElement.isInvertible_resistor_iff, ← LCRCircuit.impedance_series, ← hdef, himp]
        exact ⟨squarefreePolyCircuit_isInvertible _ hspec.2, hspec.1,
          RatFunc.algebraMap_ne_zero hP⟩

/-- Every `polySeriesParallelCircuit` is series-parallel. -/
theorem polySeriesParallelCircuit_isSeriesParallel (P : ℝ[X]) :
    (polySeriesParallelCircuit P).IsSeriesParallel := (polySeriesParallelCircuit_spec P).1

/-- Every `polySeriesParallelCircuit` satisfies `ParallelNonzero`. -/
theorem polySeriesParallelCircuit_parallelNonzero (P : ℝ[X]) :
    (polySeriesParallelCircuit P).ParallelNonzero := (polySeriesParallelCircuit_spec P).2.1

/-- `polySeriesParallelCircuit P` is invertible whenever `P ≠ 0`. -/
theorem polySeriesParallelCircuit_isInvertible {P : ℝ[X]} (hP : P ≠ 0) :
    (polySeriesParallelCircuit P).IsInvertible := (polySeriesParallelCircuit_spec P).2.2.1 hP

/-- Component count of `polySeriesParallelCircuit P` is at most `6 * P.natDegree + 1`. -/
theorem polySeriesParallelCircuit_count_le (P : ℝ[X]) :
    (polySeriesParallelCircuit P).count ≤ 6 * P.natDegree + 1 :=
  (polySeriesParallelCircuit_spec P).2.2.2.1

/-- For `1 ≤ P.natDegree`, component count of `polySeriesParallelCircuit P` is at most
`6 * P.natDegree`. -/
theorem polySeriesParallelCircuit_count_le_of_pos {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree) :
    (polySeriesParallelCircuit P).count ≤ 6 * P.natDegree :=
  (polySeriesParallelCircuit_spec P).2.2.2.2.1 hdeg

/-- `polySeriesParallelCircuit P` realizes `algebraMap ℝ[X] (RatFunc ℝ) P`. -/
theorem polySeriesParallelCircuit_impedance (P : ℝ[X]) :
    (polySeriesParallelCircuit P).impedance = algebraMap ℝ[X] (RatFunc ℝ) P :=
  (polySeriesParallelCircuit_spec P).2.2.2.2.2

end PolynomialDual

/-! ### Section 3.4: Main Non-Degenerate Realization Theorems -/

section MainRealization

private lemma properPart_denom_spec (f : RatFunc ℝ) (hf : Squarefree f.denom)
    (hrem0 : f.num % f.denom ≠ 0) :
    let g := algebraMap ℝ[X] (RatFunc ℝ) (f.num % f.denom) /
      algebraMap ℝ[X] (RatFunc ℝ) f.denom
    Squarefree g.denom ∧ g.denom.natDegree = f.denom.natDegree ∧
      g.num.natDegree < g.denom.natDegree := by
  intro g; have hd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hcop_rem : IsCoprime (f.num % f.denom) f.denom := by
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom f
    refine ⟨u, u * (f.num / f.denom) + v, ?_⟩
    calc u * (f.num % f.denom) + (u * (f.num / f.denom) + v) * f.denom
        = u * (f.denom * (f.num / f.denom) + f.num % f.denom) + v * f.denom := by ring
      _ = u * f.num + v * f.denom := by rw [EuclideanDomain.div_add_mod]
      _ = 1 := huv
  have hcross : g.num * f.denom = (f.num % f.denom) * g.denom := by
    apply RatFunc.algebraMap_injective ℝ
    have hfrac : algebraMap ℝ[X] (RatFunc ℝ) g.num / algebraMap ℝ[X] (RatFunc ℝ) g.denom =
        algebraMap ℝ[X] (RatFunc ℝ) (f.num % f.denom) /
          algebraMap ℝ[X] (RatFunc ℝ) f.denom := by rw [RatFunc.num_div_denom]
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g))
      (RatFunc.algebraMap_ne_zero hd0)).mp hfrac
  have hdvd1 : g.denom ∣ f.denom :=
    (RatFunc.isCoprime_num_denom g).symm.dvd_of_dvd_mul_left
      ⟨f.num % f.denom, by rw [hcross, mul_comm]⟩
  have hdvd2 : f.denom ∣ g.denom :=
    hcop_rem.symm.dvd_of_dvd_mul_left ⟨g.num, by rw [← hcross, mul_comm]⟩
  have hden_pos : f.denom.natDegree ≠ 0 := by
    intro h0; have hmon : f.denom = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have hlc : f.denom.coeff 0 = 1 := by
        simpa only [Polynomial.leadingCoeff, h0] using (RatFunc.monic_denom f).leadingCoeff
      rw [hlc, Polynomial.C_1]
    exact hrem0 (by rw [hmon, EuclideanDomain.mod_one])
  have hrem_deg : (f.num % f.denom).natDegree < f.denom.natDegree :=
    Polynomial.natDegree_mod_lt f.num hden_pos
  have hg_ne : g ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hrem0) (RatFunc.algebraMap_ne_zero hd0)
  have hnum_deg : g.num.natDegree < g.denom.natDegree := by
    have hm1 := Polynomial.natDegree_mul (RatFunc.num_ne_zero hg_ne) hd0
    have hm2 := Polynomial.natDegree_mul hrem0 (RatFunc.denom_ne_zero g)
    rw [hcross] at hm1; omega
  exact ⟨hf.squarefree_of_dvd hdvd1,
    le_antisymm (Polynomial.natDegree_le_of_dvd hdvd1 hd0)
      (Polynomial.natDegree_le_of_dvd hdvd2 (RatFunc.denom_ne_zero g)), hnum_deg⟩

private lemma poly_div_natDegree_le (p q : ℝ[X]) : (p / q).natDegree ≤ p.natDegree := by
  by_cases hp : p / q = 0
  · simp [hp]
  · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_div_le p q)

private lemma realizable_of_poly_circuit (f : RatFunc ℝ) (hf : Squarefree f.denom)
    {k : ℕ} (hk_poly : f.num / f.denom ≠ 0 →
      ∃ cP : LCRCircuit ℝ, cP.IsSeriesParallel ∧ cP.ParallelNonzero ∧
        cP.impedance = algebraMap ℝ[X] (RatFunc ℝ) (f.num / f.denom) ∧
        cP.count ≤ k * (f.num / f.denom).natDegree + 1) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.ParallelNonzero ∧ c.impedance = f ∧
      c.count ≤ k * f.num.natDegree + 5 * f.denom.natDegree + 1 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f := by
  classical
  have hproper : ∃ cs : List (LCRCircuit ℝ),
      (∀ c ∈ cs, c.IsSeriesParallel ∧ c.ParallelNonzero) ∧
      (cs.map LCRCircuit.count).sum ≤ 5 * f.denom.natDegree ∧
      (cs.map LCRCircuit.impedance).sum =
        algebraMap ℝ[X] (RatFunc ℝ) (f.num % f.denom) / algebraMap ℝ[X] (RatFunc ℝ) f.denom := by
    by_cases hrem0 : f.num % f.denom = 0
    · refine ⟨[], (by simp), by simp, by simp [hrem0]⟩
    · have hg := properPart_denom_spec f hf hrem0
      obtain ⟨Q, m, n, d, a, b, D, A, B, _, _, hdisc, hmn, hQlt, _, hg_eq⟩ :=
        RatFunc.exists_realPartialFraction_of_squarefree hg.1
      have hQ0 : Q = 0 := hQlt hg.2.2
      let rcList := List.ofFn fun i : Fin m ↦ rcTermCircuit (D i) (d i)
      let rrcList := List.ofFn fun l : Fin n ↦ rrcType2TermCircuit (a l) (b l) (A l) (B l) (hdisc l)
      refine ⟨rcList ++ rrcList, fun c hc ↦ ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hc with hc | hc <;> rw [List.mem_ofFn] at hc <;>
          obtain ⟨i, rfl⟩ := hc
        · exact ⟨rcTermCircuit_isSeriesParallel _ _, rcTermCircuit_parallelNonzero _ _⟩
        · exact ⟨rrcType2TermCircuit_isSeriesParallel _ _ _ _ _,
            rrcType2TermCircuit_parallelNonzero _ _ _ _ _⟩
      · rw [List.map_append, List.sum_append]
        have h1 : (rcList.map LCRCircuit.count).sum ≤ 2 * m := sum_map_count_rcChain D d
        have h2 : (rrcList.map LCRCircuit.count).sum ≤ 5 * n := by
          simpa [rrcList, List.length_ofFn] using list_sum_map_le rrcList LCRCircuit.count 5
            fun c hc ↦ by
              rw [List.mem_ofFn] at hc; obtain ⟨l, rfl⟩ := hc
              exact rrcType2TermCircuit_count_le _ _ _ _ _
        have hmn' : m + 2 * n = f.denom.natDegree := hmn.trans hg.2.1; omega
      · rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, List.map_ofFn,
          List.sum_ofFn, hg_eq, hQ0, map_zero, zero_add]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
          first | exact rcTermCircuit_impedance _ _ | exact rrcType2TermCircuit_impedance _ _ _ _ _
  obtain ⟨cs, hcs_ok, hcs_cnt, hcs_imp⟩ := hproper
  let P := f.num / f.denom
  let pList : List (LCRCircuit ℝ) := if hP0 : P = 0 then [] else [Classical.choose (hk_poly hP0)]
  let c := seriesChain (pList ++ cs)
  have hc_mem : ∀ x ∈ pList ++ cs, x.IsSeriesParallel ∧ x.ParallelNonzero := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hP0 : P = 0
      · simp [pList, hP0] at hx
      · simp only [pList, hP0, ↓reduceDIte, List.mem_singleton] at hx; subst hx
        have hs := Classical.choose_spec (hk_poly hP0); exact ⟨hs.1, hs.2.1⟩
    · exact hcs_ok x hx
  have hc_sp : c.IsSeriesParallel := isSeriesParallel_seriesChain fun x hx ↦ (hc_mem x hx).1
  have hc_pn : c.ParallelNonzero := parallelNonzero_seriesChain fun x hx ↦ (hc_mem x hx).2
  have hc_imp : c.impedance = f := by
    have hd0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    have hsplit : f = algebraMap ℝ[X] (RatFunc ℝ) P +
        algebraMap ℝ[X] (RatFunc ℝ) (f.num % f.denom) / algebraMap ℝ[X] (RatFunc ℝ) f.denom := by
      calc f = algebraMap ℝ[X] (RatFunc ℝ) f.num / algebraMap ℝ[X] (RatFunc ℝ) f.denom :=
            (RatFunc.num_div_denom f).symm
        _ = algebraMap ℝ[X] (RatFunc ℝ) (f.denom * P + f.num % f.denom) /
              algebraMap ℝ[X] (RatFunc ℝ) f.denom := by rw [EuclideanDomain.div_add_mod]
        _ = _ := by rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hd0]
    rw [impedance_seriesChain, List.map_append, List.sum_append, hcs_imp]
    conv_rhs => rw [hsplit]
    congr 1; by_cases hP0 : P = 0
    · simp [pList, hP0, P]
    · simp only [pList, hP0, ↓reduceDIte, List.map_singleton, List.sum_singleton]
      exact (Classical.choose_spec (hk_poly hP0)).2.2.1
  have hc_cnt : c.count ≤ k * f.num.natDegree + 5 * f.denom.natDegree + 1 := by
    have hP_deg : P.natDegree ≤ f.num.natDegree := poly_div_natDegree_le f.num f.denom
    by_cases hnil : pList ++ cs = []
    · simp only [c, hnil, seriesChain_nil, LCRCircuit.count_elem]; omega
    · rw [count_seriesChain_of_ne_nil hnil, List.map_append, List.sum_append]
      by_cases hP0 : P = 0
      · simp only [pList, hP0, ↓reduceDIte, List.map_nil, List.sum_nil, zero_add]; omega
      · simp only [pList, hP0, ↓reduceDIte, List.map_singleton, List.sum_singleton]
        have hpcnt : (Classical.choose (hk_poly hP0)).count ≤ k * P.natDegree + 1 :=
          (Classical.choose_spec (hk_poly hP0)).2.2.2
        have hkm : k * P.natDegree ≤ k * f.num.natDegree := Nat.mul_le_mul_left k hP_deg; omega
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork_of_isSeriesParallel hc_pn hc_sp
  exact ⟨c, hc_sp, hc_pn, hc_imp, hc_cnt, nV, N, hc_imp ▸ hN⟩

/-- **Non-Degenerate Rational Realization Theorem.** Every rational function `f : RatFunc ℝ`
whose denominator is squarefree and whose polynomial quotient `P := f.num / f.denom` is zero or
squarefree is realized by a series-parallel `LCRCircuit ℝ` with at most
`5 * f.num.natDegree + 5 * f.denom.natDegree + 1` components and by a concrete finite
`LCRNetwork (Fin nV) (Fin c.count) ℝ`. -/
theorem nonDegenerate_realizable (f : RatFunc ℝ) (hf : Squarefree f.denom)
    (hP : f.num / f.denom = 0 ∨ Squarefree (f.num / f.denom)) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.ParallelNonzero ∧ c.impedance = f ∧
      c.count ≤ 5 * f.num.natDegree + 5 * f.denom.natDegree + 1 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f :=
  realizable_of_poly_circuit f hf fun hP0 ↦
    let hsq := hP.resolve_left hP0
    ⟨squarefreePolyCircuit _ hsq, squarefreePolyCircuit_isSeriesParallel _ hsq,
      (squarefreePolyCircuit_isInvertible _ hsq).parallelNonzero,
      squarefreePolyCircuit_impedance _ hsq, squarefreePolyCircuit_count_le _ hsq⟩

/-- Every rational function `f : RatFunc ℝ` with squarefree denominator (and arbitrary polynomial
quotient) is realized by a series-parallel `LCRCircuit ℝ` with at most
`6 * f.num.natDegree + 5 * f.denom.natDegree + 1` components and by a finite
`LCRNetwork (Fin nV) (Fin c.count) ℝ`. -/
theorem squarefreeDenom_realizable (f : RatFunc ℝ) (hf : Squarefree f.denom) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.ParallelNonzero ∧ c.impedance = f ∧
      c.count ≤ 6 * f.num.natDegree + 5 * f.denom.natDegree + 1 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f :=
  realizable_of_poly_circuit f hf fun _ ↦
    ⟨polySeriesParallelCircuit _, polySeriesParallelCircuit_isSeriesParallel _,
      polySeriesParallelCircuit_parallelNonzero _,
      polySeriesParallelCircuit_impedance _, polySeriesParallelCircuit_count_le _⟩

end MainRealization

/-! ### Section 4: Simple Non-Degenerate Example `(s + a)(s + b)` -/

section QuadraticExample

/-- Four-component parallel RL realization of `(s + a)(s + b)` (`Fig. P_quad`):
`(R₁ + L₁) || (R₂ + L₂)` with `L₁ = b - a`, `L₂ = a - b`, `R₁ = a(b - a)`, `R₂ = b(a - b)`. -/
noncomputable def quadPolyCircuit (a b : ℝ) : LCRCircuit ℝ :=
  ((LCRCircuit.elem (.resistor (a * (b - a)))).series (.elem (.inductor (b - a)))).parallel
    ((LCRCircuit.elem (.resistor (b * (a - b)))).series (.elem (.inductor (a - b))))

theorem quadPolyCircuit_def (a b : ℝ) :
    quadPolyCircuit a b =
      ((LCRCircuit.elem (.resistor (a * (b - a)))).series (.elem (.inductor (b - a)))).parallel
        ((LCRCircuit.elem (.resistor (b * (a - b)))).series (.elem (.inductor (a - b)))) := by rfl

/-- `quadPolyCircuit a b` has `4` components and is series-parallel. -/
theorem quadPolyCircuit_count (a b : ℝ) :
    (quadPolyCircuit a b).count = 4 ∧ (quadPolyCircuit a b).IsSeriesParallel := by
  simp [quadPolyCircuit_def]

/-- `quadPolyCircuit a b` is parallel-admissible if and only if `a ≠ b`. -/
theorem quadPolyCircuit_parallelNonzero_iff (a b : ℝ) :
    (quadPolyCircuit a b).ParallelNonzero ↔ a ≠ b := by
  rw [quadPolyCircuit_def, LCRCircuit.parallelNonzero_parallel, LCRCircuit.parallelNonzero_series,
    LCRCircuit.parallelNonzero_series]
  simp only [LCRCircuit.parallelNonzero_elem, true_and]
  have hsum : (LCRCircuit.series (.elem (.resistor (a * (b - a))))
      (.elem (.inductor (b - a)))).impedance +
      (LCRCircuit.series (.elem (.resistor (b * (a - b))))
      (.elem (.inductor (a - b)))).impedance = RatFunc.C (-((a - b) ^ 2)) := by
    simp only [LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
      LCRElement.impedance_resistor, LCRElement.impedance_inductor, map_neg, map_pow, map_sub,
      map_mul]; ring
  rw [hsum]
  constructor
  · intro h hab; apply h; rw [hab, sub_self, zero_pow two_ne_zero, neg_zero, map_zero]
  · intro hab; exact ratFuncC_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hab)))

/-- For `a ≠ b`, `quadPolyCircuit a b` realizes `(s + a)(s + b)` and admits a concrete finite
`LCRNetwork (Fin nV) (Fin 4) ℝ` realizing `(s + a)(s + b)`. -/
theorem quadPolyCircuit_realizes {a b : ℝ} (hab : a ≠ b) :
    (quadPolyCircuit a b).impedance = (RatFunc.X + RatFunc.C a) * (RatFunc.X + RatFunc.C b) ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 4) ℝ),
        N.HasImpedance ((RatFunc.X + RatFunc.C a) * (RatFunc.X + RatFunc.C b)) := by
  have hpn : (quadPolyCircuit a b).ParallelNonzero :=
    (quadPolyCircuit_parallelNonzero_iff a b).mpr hab
  have hsp : (quadPolyCircuit a b).IsSeriesParallel := (quadPolyCircuit_count a b).2
  have himp : (quadPolyCircuit a b).impedance =
      (RatFunc.X + RatFunc.C a) * (RatFunc.X + RatFunc.C b) := by
    have hden : RatFunc.C (-((a - b) ^ 2)) ≠ 0 :=
      ratFuncC_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
    simp only [quadPolyCircuit_def, LCRCircuit.impedance_parallel, LCRCircuit.impedance_series,
      LCRCircuit.impedance_elem, LCRElement.impedance_resistor, LCRElement.impedance_inductor]
    have hsum : (RatFunc.C (a * (b - a)) + RatFunc.X * RatFunc.C (b - a)) +
        (RatFunc.C (b * (a - b)) + RatFunc.X * RatFunc.C (a - b)) = RatFunc.C (-((a - b) ^ 2)) := by
      simp only [map_neg, map_pow, map_sub, map_mul]; ring
    rw [hsum, div_eq_iff hden]; simp only [map_neg, map_pow, map_sub, map_mul]; ring
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork_of_isSeriesParallel hpn hsp
  have hcnt : (quadPolyCircuit a b).count = 4 := (quadPolyCircuit_count a b).1
  refine ⟨himp, nV, N.reindex (Equiv.refl _) (finCongr hcnt), ?_⟩
  rw [LCRNetwork.reindex_hasImpedance_iff, ← himp]; exact hN

/-- As `a → b`, the first inductance `L₁(a) = b - a` tends to `0`. -/
theorem quadPolyCircuit_L1_tendsto_zero (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ b - a) (nhds b) (nhds 0) :=
  (continuous_const.sub continuous_id).tendsto' b 0 (sub_self b)

/-- As `a → b`, the second inductance `L₂(a) = a - b` tends to `0`. -/
theorem quadPolyCircuit_L2_tendsto_zero (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ a - b) (nhds b) (nhds 0) :=
  (continuous_id.sub continuous_const).tendsto' b 0 (sub_self b)

/-- As `a → b`, the first resistance `R₁(a) = a(b - a)` tends to `0`. -/
theorem quadPolyCircuit_R1_tendsto_zero (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ a * (b - a)) (nhds b) (nhds 0) :=
  (continuous_id.mul (continuous_const.sub continuous_id)).tendsto' b 0 (by simp)

/-- As `a → b`, the second resistance `R₂(a) = b(a - b)` tends to `0`. -/
theorem quadPolyCircuit_R2_tendsto_zero (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ b * (a - b)) (nhds b) (nhds 0) :=
  (continuous_const.mul (continuous_id.sub continuous_const)).tendsto' b 0 (by simp)

/-- As `a → b`, all four component values `(L₁, L₂, R₁, R₂)` of `quadPolyCircuit a b` tend to `0`,
and at the repeated-root limit `a = b` the circuit fails parallel admissibility. -/
theorem quadPolyCircuit_tendsto_zero (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ (b - a, a - b, a * (b - a), b * (a - b)))
      (nhds b) (nhds (0, 0, 0, 0)) ∧
      ((quadPolyCircuit b b).ParallelNonzero ↔ False) := by
  have hcont : Continuous (fun a : ℝ ↦ (b - a, a - b, a * (b - a), b * (a - b))) :=
    (continuous_const.sub continuous_id).prodMk
      ((continuous_id.sub continuous_const).prodMk
        ((continuous_id.mul (continuous_const.sub continuous_id)).prodMk
          (continuous_const.mul (continuous_id.sub continuous_const))))
  refine ⟨hcont.tendsto' b (0, 0, 0, 0) (by simp), ?_⟩
  rw [quadPolyCircuit_parallelNonzero_iff]; simp

end QuadraticExample

end Papers.arxiv_2609_06047
