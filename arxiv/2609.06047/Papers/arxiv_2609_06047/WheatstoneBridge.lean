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
public import Papers.arxiv_2609_06047.NonDegenerate

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unbalanced Wheatstone Bridge Synthesis and Section 6 Degenerate Examples

Formalization of Sections 2 (`Assertion`), 5 (`Polynomials and rational functions with repeated
roots`), and 6 (`Some simple degenerate examples`) of Andrew Mackay's *Representation of arbitrary
rational functions and polynomials by non-Foster resistor-capacitor-inductor networks*
(`arXiv:2609.06047v1`), covering:

1. The general five-edge Wheatstone bridge impedance formula (`\label{Wheat}`, left) and the
   special unbalanced Wheatstone multiplier `(Z_b / R_0)^2 Z_L` (`\label{Wheat}`, right).
2. Parity-split iterated Wheatstone synthesis (`paritySplitCircuit`) realizing every rational
   function `f : RatFunc ℝ` and every polynomial `P : ℝ[X]` by a finite `LCRNetwork`, with a
   quadratic component-count bound `≤ 30 * (deg num + deg denom)^2 + 7` (improving upon and
   contrasting with the `max(N, M) log max(N, M)` conjecture refuted in `ErrataWitnesses`).
3. Section 6 degenerate examples: superinductance `K s^2`, supercapacitance `K / s^2`, arbitrary
   monomial powers `K s^p`, shifted powers `K (s + a)^p` (both Wheatstone bridge and binomial
   series constructions), inverse shifted powers `K (s + a)^{-p}`, and degenerate negative-
   discriminant quadratic terms `(A s + B) / (s^2 + a s + b)^p` (odd split, repaired even split,
   and two-bridge split-numerator series sum).

## Main declarations

- `Papers.arxiv_2609_06047.paperWheatstoneFormula`,
  `Papers.arxiv_2609_06047.specialWheatstone_eq`,
  `Papers.arxiv_2609_06047.wheatstoneBridgeCircuit_realizes`: Wheatstone bridge impedance and
  special multiplier form.
- `Papers.arxiv_2609_06047.ratFunc_natDegree_num_denom_div_le`,
  `Papers.arxiv_2609_06047.squarefreeDenomCircuit`,
  `Papers.arxiv_2609_06047.paritySplit_exists`,
  `Papers.arxiv_2609_06047.paritySplitCircuit`,
  `Papers.arxiv_2609_06047.paritySplitCircuit_count_le`,
  `Papers.arxiv_2609_06047.arbitrary_ratFunc_realizable_wheatstone`,
  `Papers.arxiv_2609_06047.arbitrary_poly_realizable_wheatstone`: parity-split synthesis and
  general realization theorems.
- `Papers.arxiv_2609_06047.superinductorCircuit`,
  `Papers.arxiv_2609_06047.supercapacitorCircuit`,
  `Papers.arxiv_2609_06047.powerSCircuit`,
  `Papers.arxiv_2609_06047.shiftedPowerCircuit`,
  `Papers.arxiv_2609_06047.shiftedPowerBinomialCircuit`,
  `Papers.arxiv_2609_06047.invShiftedPowerCircuit`,
  `Papers.arxiv_2609_06047.degQuadTermCircuit`,
  `Papers.arxiv_2609_06047.degQuadTerm_split_sum`: Section 6 degenerate Wheatstone examples.

## Source correspondence

`rational_non_foster.tex` (`arXiv:2609.06047v1`):
- Section 2 (`\label{ratform}`, lines 117-136) and Section 5 (`\label{Wheat}`,
  lines 260-323): `paperWheatstoneFormula` through `arbitrary_poly_realizable_wheatstone`.
- Section 6 (lines 326-363): `superinductorCircuit` through `degQuadTerm_split_sum`.

## Formalization Notes

Uses the repaired even-power quadratic split `g(s) = A s + B`, `Z_L(s) = g(s)`,
`(Z_b(s) / R_0)^2 = 1 / (s^2 + a s + b)^p` (cf. `ErrataWitnesses.sec6_even_power_g_counterexample`,
`ErrataWitnesses.sec6_swapped_bridge_counterexample`) and proves the valid quadratic upper bound
`30 * (deg num + deg denom)^2 + 7` for `paritySplitCircuit`.
-/

public section

namespace Papers.arxiv_2609_06047

open ElectricalNetwork
open scoped Polynomial

/-! ### Auxiliary `RatFunc`, `Polynomial`, and `List` helpers -/

private lemma ratFuncC_ne_zero {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (RatFunc.C a : RatFunc F) ≠ 0 := by
  rw [← map_zero RatFunc.C]
  exact RatFunc.C_injective.ne ha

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

private lemma quadratic_monic (a b : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).Monic := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).degree <
      (Polynomial.X ^ 2 : ℝ[X]).degree := by
    have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).degree ≤ 1 := by
      compute_degree!
    have h2 : (Polynomial.X ^ 2 : ℝ[X]).degree = 2 := by compute_degree!
    rw [h2]
    exact h1.trans_lt (by decide)
  simpa only [add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hlt

private lemma quadratic_natDegree (a b : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).natDegree = 2 := by
  compute_degree!

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    omega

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
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]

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
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    have hp' := hitems p hp
    cases hp1 : p.1 <;> simp only [Function.comp_apply, g, hp1] at hp' ⊢ <;> exact hp'
  rw [hmap, sum_fintype_ite_of_nodup g _ hnodup, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : .inl i ∈ items.map Prod.fst <;> simp [g, h]
  · exact Finset.sum_congr rfl fun l _ ↦ by
      by_cases h : .inr l ∈ items.map Prod.fst <;> simp [g, h]

/-! ### Section 5 (Part 1): General and Special Wheatstone Bridges (`Fig. Wheat`, Eq. `wform`) -/

section WheatstoneFormulas

/-- Exact two-terminal linear impedance formula of the five-edge Wheatstone bridge (`Fig. Wheat`,
left) over an arbitrary field `K` whenever the denominator
`(z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄)` is nonzero. -/
theorem paperWheatstoneFormula {K : Type*} [Field K] (z₁ z₂ z₃ z₄ zL : K)
    (hdenom : (z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄) ≠ 0) :
    (ImpedanceNetwork.wheatstoneBridge z₁ z₂ z₃ z₄ zL).LinearImpedance
      ((z₁ * z₃ * (z₂ + z₄) + z₂ * z₄ * (z₁ + z₃) + zL * (z₁ + z₃) * (z₂ + z₄)) /
        ((z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄))) := by
  have hnum_eq : ImpedanceNetwork.wheatstoneNum z₁ z₂ z₃ z₄ zL =
      z₁ * z₃ * (z₂ + z₄) + z₂ * z₄ * (z₁ + z₃) + zL * (z₁ + z₃) * (z₂ + z₄) := by
    rw [ImpedanceNetwork.wheatstoneNum_def]; ring
  have hden_eq : ImpedanceNetwork.wheatstoneDenom z₁ z₂ z₃ z₄ zL =
      (z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄) := by
    rw [ImpedanceNetwork.wheatstoneDenom_def]
  rw [← hnum_eq, ← hden_eq]
  exact ImpedanceNetwork.linearImpedance_wheatstoneBridge (hden_eq ▸ hdenom)

/-- Special unbalanced Wheatstone bridge identity (`Fig. Wheat`, right, Eq. `wform`): with arm
impedances `r₀ + zb`, `r₀ - zb`, `zb - r₀`, and `-(zb + r₀)` (`r₀ ≠ 0`), the sum of the first two
numerator terms vanishes, the second denominator term vanishes, the bridge ratio simplifies to
`(zb / RatFunc.C r₀) ^ 2 * zL`, and `wheatstoneBridge` realizes `(zb / RatFunc.C r₀) ^ 2 * zL`. -/
theorem specialWheatstone_eq (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (zb zL : RatFunc ℝ) :
    let z₁ : RatFunc ℝ := RatFunc.C r₀ + zb
    let z₂ : RatFunc ℝ := RatFunc.C r₀ - zb
    let z₃ : RatFunc ℝ := zb - RatFunc.C r₀
    let z₄ : RatFunc ℝ := -(zb + RatFunc.C r₀)
    z₁ * z₃ * (z₂ + z₄) + z₂ * z₄ * (z₁ + z₃) = 0 ∧
      zL * (z₁ + z₂ + z₃ + z₄) = 0 ∧
      (z₁ * z₃ * (z₂ + z₄) + z₂ * z₄ * (z₁ + z₃) + zL * (z₁ + z₃) * (z₂ + z₄)) /
          ((z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄)) =
        (zb / RatFunc.C r₀) ^ 2 * zL ∧
      (ImpedanceNetwork.wheatstoneBridge z₁ z₂ z₃ z₄ zL).LinearImpedance
        ((zb / RatFunc.C r₀) ^ 2 * zL) := by
  intro z₁ z₂ z₃ z₄
  have hr₀C : (RatFunc.C r₀ : RatFunc ℝ) ≠ 0 := ratFuncC_ne_zero hr₀
  have h2C : (2 : RatFunc ℝ) ≠ 0 := by
    rw [← map_ofNat (RatFunc.C : ℝ →+* RatFunc ℝ) 2]
    exact ratFuncC_ne_zero (by norm_num)
  have h4C : (4 : RatFunc ℝ) ≠ 0 := by
    rw [show (4 : RatFunc ℝ) = 2 * 2 by ring]
    exact mul_ne_zero h2C h2C
  have hz₄ : z₄ = -zb - RatFunc.C r₀ := by dsimp only [z₄]; ring
  have hden_eq : (z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄) = -(4 * RatFunc.C r₀ ^ 2) := by
    dsimp only [z₁, z₂, z₃, z₄]; ring
  have hnum_eq : z₁ * z₃ * (z₂ + z₄) + z₂ * z₄ * (z₁ + z₃) + zL * (z₁ + z₃) * (z₂ + z₄) =
      -(4 * zb ^ 2 * zL) := by dsimp only [z₁, z₂, z₃, z₄]; ring
  refine ⟨by dsimp only [z₁, z₂, z₃, z₄]; ring, by dsimp only [z₁, z₂, z₃, z₄]; ring, ?_, ?_⟩
  · rw [hden_eq, hnum_eq]
    field_simp [hr₀C, h4C]
  · rw [hz₄]
    exact ImpedanceNetwork.linearImpedance_specialWheatstoneBridge hr₀C h2C

/-- An unbalanced `LCRCircuit.wheatstone r₀ hr₀ cb cL` node preserves `ParallelNonzero`,
preserves `IsInvertible`, realizes `(cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance`, and is
realized by a concrete finite `LCRNetwork (Fin nV) (Fin c.count) ℝ`. -/
theorem wheatstoneBridgeCircuit_realizes {r₀ : ℝ} (hr₀ : r₀ ≠ 0) {cb cL : LCRCircuit ℝ}
    (hb : cb.ParallelNonzero) (hL : cL.ParallelNonzero) :
    let c : LCRCircuit ℝ := .wheatstone r₀ hr₀ cb cL
    c.ParallelNonzero ∧
      ((cb.IsInvertible ∧ cL.IsInvertible) → c.IsInvertible) ∧
      c.impedance = (cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance ((cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance) := by
  intro c
  have hpn : c.ParallelNonzero :=
    (LCRCircuit.parallelNonzero_wheatstone r₀ hr₀ cb cL).mpr ⟨hb, hL⟩
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have himp : c.impedance = (cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance :=
    LCRCircuit.impedance_wheatstone r₀ hr₀ cb cL
  rw [himp] at hN
  exact ⟨hpn, fun hinv ↦ (LCRCircuit.isInvertible_wheatstone r₀ hr₀ cb cL).mpr hinv,
    himp, nV, N, hN⟩

end WheatstoneFormulas

/-! ### Section 5 (Part 2): Degree Bounds, Squarefree-Denom Synthesis, and Parity Split -/

section ParitySplit

/-- For `p, q : ℝ[X]` with `q ≠ 0`, the reduced numerator and denominator of
`algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q` satisfy
`r.num.natDegree ≤ p.natDegree` and `r.denom.natDegree ≤ q.natDegree`. -/
theorem ratFunc_natDegree_num_denom_div_le (p : ℝ[X]) {q : ℝ[X]} (hq : q ≠ 0) :
    let r := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
    r.num.natDegree ≤ p.natDegree ∧ r.denom.natDegree ≤ q.natDegree := by
  intro r
  refine ⟨?_, Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq⟩
  by_cases hp : p = 0
  · subst hp
    simp [r]
  · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hq) hp

private lemma ratFunc_natDegree_num_denom_div_eq_of_isCoprime {p q : ℝ[X]}
    (hcop : IsCoprime p q) (hq : q ≠ 0) :
    let r := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
    r.num.natDegree = p.natDegree ∧ r.denom.natDegree = q.natDegree := by
  intro r
  have hle := ratFunc_natDegree_num_denom_div_le p hq
  have hcross : r.num * q = p * r.denom := by
    apply RatFunc.algebraMap_injective ℝ
    rw [map_mul, map_mul]
    have hq' := RatFunc.algebraMap_ne_zero hq
    have hd' := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
    exact (div_eq_div_iff hd' hq').mp (RatFunc.num_div_denom r)
  have hp_dvd : p ∣ r.num := hcop.dvd_of_dvd_mul_right ⟨r.denom, by rw [hcross, mul_comm]⟩
  have hq_dvd : q ∣ r.denom :=
    hcop.symm.dvd_of_dvd_mul_right ⟨r.num, by rw [mul_comm, ← hcross, mul_comm]⟩
  have hden_ge : q.natDegree ≤ r.denom.natDegree :=
    Polynomial.natDegree_le_of_dvd hq_dvd (RatFunc.denom_ne_zero r)
  refine ⟨?_, le_antisymm hle.2 hden_ge⟩
  by_cases hp : p = 0
  · subst hp; simp [r]
  · have hr_ne : r ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
    have hnum_ge : p.natDegree ≤ r.num.natDegree :=
      Polynomial.natDegree_le_of_dvd hp_dvd (RatFunc.num_ne_zero hr_ne)
    exact le_antisymm hle.1 hnum_ge

private lemma exists_squarefreeDenomCircuit (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.ParallelNonzero ∧
      (g ≠ 0 → c.IsInvertible) ∧ c.impedance = g ∧
      c.count ≤ 6 * g.num.natDegree + 5 * g.denom.natDegree + 1 := by
  classical
  obtain ⟨P, m, n, d, a, b, D, A, B, hd, hab, hdisc, hmn, hPlt, hPle, hg_eq⟩ :=
    RatFunc.exists_realPartialFraction_of_squarefree hg
  have hP_deg : P.natDegree ≤ g.num.natDegree := by
    rcases lt_or_ge g.num.natDegree g.denom.natDegree with hlt | hle
    · simp [hPlt hlt]
    · exact (hPle hle).trans (Nat.sub_le _ _)
  let lLin : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ) :=
    ((List.finRange m).filter (fun i ↦ D i ≠ 0)).map fun i ↦ (.inl i, rcTermCircuit (D i) (d i))
  let lQuad : List ((Fin m ⊕ Fin n) × LCRCircuit ℝ) :=
    ((List.finRange n).filter (fun l ↦ A l ≠ 0 ∨ B l ≠ 0)).map
      fun l ↦ (.inr l, rrcType2TermCircuit (a l) (b l) (A l) (B l) (hdisc l))
  let items := lLin ++ lQuad
  have hnodup : (items.map Prod.fst).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.map_map]; exact ((List.nodup_finRange m).filter _).map fun _ _ h ↦ Sum.inl.inj h
    · rw [List.map_map]; exact ((List.nodup_finRange n).filter _).map fun _ _ h ↦ Sum.inr.inj h
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [List.mem_map] at hp₁ hp₂
      obtain ⟨i, _, rfl⟩ := hp₁; obtain ⟨l, _, rfl⟩ := hp₂
      cases hxy
  have hitems : ∀ p ∈ items, p.2.IsSeriesParallel ∧ p.2.IsInvertible ∧
      match p.1 with
      | .inl i => D i ≠ 0 ∧ p.2.impedance = RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))
      | .inr l => (A l ≠ 0 ∨ B l ≠ 0) ∧ p.2.impedance =
          (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;> rw [List.mem_map] at hp
    · obtain ⟨i, hi, rfl⟩ := hp
      have hDi : D i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
      exact ⟨rcTermCircuit_isSeriesParallel _ _, rcTermCircuit_isInvertible hDi _,
        hDi, rcTermCircuit_impedance _ _⟩
    · obtain ⟨l, hl, rfl⟩ := hp
      have hABl : A l ≠ 0 ∨ B l ≠ 0 := by simpa using (List.mem_filter.mp hl).2
      exact ⟨rrcType2TermCircuit_isSeriesParallel _ _ _ _ _,
        rrcType2TermCircuit_isInvertible _ _ _ _ _ hABl, hABl,
        rrcType2TermCircuit_impedance _ _ _ _ _⟩
  have hfrac_imp : ((items.map Prod.snd).map LCRCircuit.impedance).sum =
      (∑ i : Fin m, RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))) +
        (∑ l : Fin n, (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
          (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) := by
    rw [sum_distinct_terms_eq D A B items hnodup fun r hr ↦ by
      have hr' := (hitems r hr).2.2
      cases hr1 : r.1 <;> simp only [hr1] at hr' ⊢ <;> exact hr'.2]
    congr 1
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
  by_cases hne : items = []
  · have hsum_zero : ((items.map Prod.snd).map LCRCircuit.impedance).sum = 0 := by simp [hne]
    have hgP : g = algebraMap ℝ[X] (RatFunc ℝ) P := by
      rw [hg_eq, add_assoc, ← hfrac_imp, hsum_zero, add_zero]
    refine ⟨polySeriesParallelCircuit P, polySeriesParallelCircuit_isSeriesParallel P,
      polySeriesParallelCircuit_parallelNonzero P, fun hg0 ↦ ?_, ?_, ?_⟩
    · have hP0 : P ≠ 0 := fun h ↦ hg0 (by rw [hgP, h, map_zero])
      exact polySeriesParallelCircuit_isInvertible hP0
    · rw [polySeriesParallelCircuit_impedance P, hgP]
    · have hcnt := polySeriesParallelCircuit_count_le P; omega
  · let frac := seriesChain (items.map Prod.snd)
    obtain ⟨hsp_f, hinv_f⟩ :=
      seriesInvertible_of_distinct_terms hd hab hdisc D A B items hne hnodup hitems
    have himp_f : frac.impedance =
        (∑ i : Fin m, RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))) +
          (∑ l : Fin n, (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) := by
      rw [impedance_seriesChain, hfrac_imp]
    have hcnt_f : frac.count ≤ 5 * g.denom.natDegree := by
      rw [count_seriesChain_of_ne_nil (by simp [hne]), List.map_map, List.map_append,
        List.sum_append]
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
      omega
    by_cases hP0 : P = 0
    · refine ⟨frac, hsp_f, hinv_f.parallelNonzero, fun _ ↦ hinv_f, ?_, by omega⟩
      rw [hg_eq, hP0, map_zero, zero_add, himp_f]
    · let c := (polySeriesParallelCircuit P).series frac
      have himp_c : c.impedance = g := by
        rw [LCRCircuit.impedance_series, polySeriesParallelCircuit_impedance P, himp_f,
          hg_eq, add_assoc]
      refine ⟨c,
        (LCRCircuit.isSeriesParallel_series _ _).mpr
          ⟨polySeriesParallelCircuit_isSeriesParallel P, hsp_f⟩,
        (LCRCircuit.parallelNonzero_series _ _).mpr
          ⟨polySeriesParallelCircuit_parallelNonzero P, hinv_f.parallelNonzero⟩,
        fun hg0 ↦ ?_, himp_c, ?_⟩
      · rw [LCRCircuit.isInvertible_series, ← LCRCircuit.impedance_series, himp_c]
        exact ⟨polySeriesParallelCircuit_isInvertible hP0, hinv_f, hg0⟩
      · have hcntP := polySeriesParallelCircuit_count_le P
        rw [LCRCircuit.count_series]; omega

/-- Series-parallel LCR circuit realizing any `g : RatFunc ℝ` with squarefree denominator, being
invertible whenever `g ≠ 0` and using at most `6 * g.num.natDegree + 5 * g.denom.natDegree + 1`
components. -/
noncomputable def squarefreeDenomCircuit (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    LCRCircuit ℝ :=
  Classical.choose (exists_squarefreeDenomCircuit g hg)

/-- `squarefreeDenomCircuit g hg` is series-parallel. -/
theorem squarefreeDenomCircuit_isSeriesParallel (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    (squarefreeDenomCircuit g hg).IsSeriesParallel :=
  (Classical.choose_spec (exists_squarefreeDenomCircuit g hg)).1

/-- `squarefreeDenomCircuit g hg` satisfies `ParallelNonzero`. -/
theorem squarefreeDenomCircuit_parallelNonzero (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    (squarefreeDenomCircuit g hg).ParallelNonzero :=
  (Classical.choose_spec (exists_squarefreeDenomCircuit g hg)).2.1

/-- `squarefreeDenomCircuit g hg` is invertible whenever `g ≠ 0`. -/
theorem squarefreeDenomCircuit_isInvertible {g : RatFunc ℝ} (hg : Squarefree g.denom)
    (hg0 : g ≠ 0) : (squarefreeDenomCircuit g hg).IsInvertible :=
  (Classical.choose_spec (exists_squarefreeDenomCircuit g hg)).2.2.1 hg0

/-- `squarefreeDenomCircuit g hg` realizes `g`. -/
theorem squarefreeDenomCircuit_impedance (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    (squarefreeDenomCircuit g hg).impedance = g :=
  (Classical.choose_spec (exists_squarefreeDenomCircuit g hg)).2.2.2.1

/-- `squarefreeDenomCircuit g hg` uses at most `6 * g.num.natDegree + 5 * g.denom.natDegree + 1`
components. -/
theorem squarefreeDenomCircuit_count_le (g : RatFunc ℝ) (hg : Squarefree g.denom) :
    (squarefreeDenomCircuit g hg).count ≤ 6 * g.num.natDegree + 5 * g.denom.natDegree + 1 :=
  (Classical.choose_spec (exists_squarefreeDenomCircuit g hg)).2.2.2.2

private lemma squarefree_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (F : ι → ℝ[X]) (hirr : ∀ i ∈ s, Irreducible (F i))
    (hcop : Set.Pairwise ↑s fun i j ↦ IsCoprime (F i) (F j)) :
    Squarefree (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, squarefree_mul_iff]
    refine ⟨(IsCoprime.prod_right fun i hi ↦ ?_).isRelPrime,
      (hirr a (Finset.mem_insert_self a s)).squarefree,
      ih (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
        (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))⟩
    exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun heq ↦ ha (heq ▸ hi))

private lemma squarefree_real_denom_template {v x : ℕ} {β : Fin v → ℝ} {ξ η : Fin x → ℝ}
    (hβ : Function.Injective β) (hξη : Function.Injective (fun r ↦ (ξ r, η r)))
    (hdisc : ∀ r, ξ r ^ 2 - 4 * η r < 0) :
    Squarefree ((∏ j : Fin v, (Polynomial.X - Polynomial.C (β j))) *
      (∏ r : Fin x,
        (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)))) := by
  let F : Fin v ⊕ Fin x → ℝ[X]
    | .inl j => Polynomial.X - Polynomial.C (β j)
    | .inr r => Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)
  have hF_irr : ∀ z ∈ (Finset.univ : Finset (Fin v ⊕ Fin x)), Irreducible (F z) := by
    intro z _
    cases z with
    | inl j => exact Polynomial.irreducible_X_sub_C (β j)
    | inr r =>
      exact (Polynomial.monic_irreducible_quadratic_iff.mpr ⟨ξ r, η r, hdisc r, rfl⟩).2.1
  have hF_cop : Set.Pairwise ↑(Finset.univ : Finset (Fin v ⊕ Fin x))
      fun z₁ z₂ ↦ IsCoprime (F z₁) (F z₂) := by
    intro z₁ _ z₂ _ hne
    cases z₁ with
    | inl j₁ =>
      cases z₂ with
      | inl j₂ => exact Polynomial.isCoprime_X_sub_C_of_ne fun h ↦ hne (congrArg Sum.inl (hβ h))
      | inr r₂ => exact Polynomial.isCoprime_X_sub_C_quadratic (β j₁) (hdisc r₂)
    | inr r₁ =>
      cases z₂ with
      | inl j₂ => exact (Polynomial.isCoprime_X_sub_C_quadratic (β j₂) (hdisc r₁)).symm
      | inr r₂ =>
        exact Polynomial.isCoprime_quadratic_of_ne (hdisc r₁) (hdisc r₂)
          fun h ↦ hne (congrArg Sum.inr (hξη h))
  simpa [F, Fintype.prod_sum_type] using
    squarefree_finset_prod_of_pairwise_coprime Finset.univ F hF_irr hF_cop

private lemma isCoprime_real_lin_quad_prod {u v w x : ℕ} {α : Fin u → ℝ} {β : Fin v → ℝ}
    {γ ε : Fin w → ℝ} {ξ η : Fin x → ℝ} (hαβ : ∀ i j, α i ≠ β j)
    (hdisj : ∀ l r, (γ l, ε l) ≠ (ξ r, η r)) (hp' : ∀ l, γ l ^ 2 - 4 * ε l < 0)
    (hq' : ∀ r, ξ r ^ 2 - 4 * η r < 0) (a : Fin u → ℕ) (b : Fin v → ℕ)
    (c : Fin w → ℕ) (d : Fin x → ℕ) :
    IsCoprime
      ((∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ a i) *
        (∏ l : Fin w,
          (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X + Polynomial.C (ε l)) ^ c l))
      ((∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ b j) *
        (∏ r : Fin x,
          (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) ^ d r)) := by
  refine IsCoprime.mul_left ?_ ?_ <;> refine IsCoprime.mul_right ?_ ?_
  · exact IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦
      ((Polynomial.isCoprime_X_sub_C_of_ne (hαβ i j)).pow_left).pow_right
  · exact IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun r _ ↦
      ((Polynomial.isCoprime_X_sub_C_quadratic (α i) (hq' r)).pow_left).pow_right
  · exact IsCoprime.prod_left fun l _ ↦ IsCoprime.prod_right fun j _ ↦
      (((Polynomial.isCoprime_X_sub_C_quadratic (β j) (hp' l)).symm).pow_left).pow_right
  · exact IsCoprime.prod_left fun l _ ↦ IsCoprime.prod_right fun r _ ↦
      ((Polynomial.isCoprime_quadratic_of_ne (hp' l) (hq' r) (hdisj l r)).pow_left).pow_right

private lemma realFactorization_monic_prod_spec {m n : ℕ} (r : Fin m → ℝ) (e : Fin m → ℕ)
    (a b : Fin n → ℝ) (k : Fin n → ℕ) :
    let P : ℝ[X] := (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i)) ^ e i) *
      (∏ l : Fin n,
        (Polynomial.X ^ 2 + Polynomial.C (a l) * Polynomial.X + Polynomial.C (b l)) ^ k l)
    P.Monic ∧ P ≠ 0 ∧ P.natDegree = (∑ i, e i) + 2 * (∑ l, k l) := by
  intro P
  have hm₁ : (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i)) ^ e i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (r i)).pow (e i)
  have hm₂ : (∏ l : Fin n,
      (Polynomial.X ^ 2 + Polynomial.C (a l) * Polynomial.X + Polynomial.C (b l)) ^ k l).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun l _ ↦ (quadratic_monic (a l) (b l)).pow (k l)
  have hm : P.Monic := hm₁.mul hm₂
  refine ⟨hm, hm.ne_zero, ?_⟩
  rw [Polynomial.natDegree_mul hm₁.ne_zero hm₂.ne_zero,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (r i)).pow (e i),
    Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ (quadratic_monic (a l) (b l)).pow (k l),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.natDegree_pow, quadratic_natDegree, mul_comm]

private lemma dvd_prod_of_le_one {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (e : ι → ℕ)
    (he : ∀ i ∈ s, e i ≤ 1) : (∏ i ∈ s, F i ^ e i) ∣ ∏ i ∈ s, F i := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (he i hi) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma prod_parity_split_fin {n : ℕ} (F : Fin n → ℝ[X]) (e : Fin n → ℕ) :
    (∏ i : Fin n, F i ^ (e i / 2)) ^ 2 * (∏ i : Fin n, F i ^ (e i % 2)) =
      ∏ i : Fin n, F i ^ e i := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm (e i / 2) 2, ← pow_add, Nat.div_add_mod]

private lemma paritySplit_option_exists {f : RatFunc ℝ} (hf : f ≠ 0) :
    ∃ o : Option (RatFunc ℝ × RatFunc ℝ),
      match o with
      | none => Squarefree f.denom
      | some p =>
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Squarefree p.2.denom ∧
        (p.1 / RatFunc.C 1) ^ 2 * p.2 = f ∧
        1 ≤ p.1.num.natDegree + p.1.denom.natDegree ∧
        p.1.num.natDegree + p.1.denom.natDegree ≤ (f.num.natDegree + f.denom.natDegree) / 2 ∧
        p.1.num.natDegree + p.1.denom.natDegree < f.num.natDegree + f.denom.natDegree ∧
        p.2.num.natDegree ≤ f.num.natDegree ∧
        p.2.denom.natDegree ≤ f.denom.natDegree := by
  classical
  obtain ⟨c, u, v, w, x, α, p, β, q, γ, ε, p', ξ, η, q',
    hc, _, hβ, hαβ, _, hξη, hdisj, _, _, hp', hq', hdeg_num, hdeg_den, hf_eq⟩ :=
    RatFunc.exists_realFactorization hf
  let fNum : ℝ[X] := Polynomial.C c *
    ((∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ p i) *
      (∏ l : Fin w,
        (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X + Polynomial.C (ε l)) ^ p' l))
  let fDen : ℝ[X] := (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ q j) *
    (∏ r : Fin x,
      (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) ^ q' r)
  let tmpl : ℝ[X] := (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j))) *
    (∏ r : Fin x, (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)))
  have htmpl_sq : Squarefree tmpl :=
    squarefree_real_denom_template hβ hξη fun r ↦ (hq' r).2
  have hf_div : f = algebraMap ℝ[X] (RatFunc ℝ) fNum / algebraMap ℝ[X] (RatFunc ℝ) fDen := by
    rw [hf_eq]
    simp only [fNum, fDen, map_mul, map_prod, map_pow, map_add, map_sub,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    ring
  by_cases hle : (∀ i, p i ≤ 1) ∧ (∀ j, q j ≤ 1) ∧ (∀ l, p' l ≤ 1) ∧ (∀ r, q' r ≤ 1)
  · refine ⟨none, ?_⟩
    have hlin_dvd : (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ q j) ∣
        ∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) :=
      dvd_prod_of_le_one Finset.univ _ q fun j _ ↦ hle.2.1 j
    have hquad_dvd : (∏ r : Fin x,
          (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) ^ q' r) ∣
        ∏ r : Fin x,
          (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) :=
      dvd_prod_of_le_one Finset.univ _ q' fun r _ ↦ hle.2.2.2 r
    have hd := RatFunc.denom_div_dvd fNum fDen
    rw [← hf_div] at hd
    exact htmpl_sq.squarefree_of_dvd (hd.trans (mul_dvd_mul hlin_dvd hquad_dvd))
  · let zbNum : ℝ[X] := (∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ (p i / 2)) *
      (∏ l : Fin w,
        (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X + Polynomial.C (ε l)) ^ (p' l / 2))
    let zbDen : ℝ[X] := (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ (q j / 2)) *
      (∏ r : Fin x,
        (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) ^ (q' r / 2))
    let gNum : ℝ[X] := Polynomial.C c *
      ((∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ (p i % 2)) *
        (∏ l : Fin w,
          (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X +
            Polynomial.C (ε l)) ^ (p' l % 2)))
    let gDen : ℝ[X] := (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ (q j % 2)) *
      (∏ r : Fin x,
        (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) ^ (q' r % 2))
    let z_b := algebraMap ℝ[X] (RatFunc ℝ) zbNum / algebraMap ℝ[X] (RatFunc ℝ) zbDen
    let g := algebraMap ℝ[X] (RatFunc ℝ) gNum / algebraMap ℝ[X] (RatFunc ℝ) gDen
    have hzbN := realFactorization_monic_prod_spec α (fun i ↦ p i / 2) γ ε (fun l ↦ p' l / 2)
    have hzbD := realFactorization_monic_prod_spec β (fun j ↦ q j / 2) ξ η (fun r ↦ q' r / 2)
    have hgN0 := realFactorization_monic_prod_spec α (fun i ↦ p i % 2) γ ε (fun l ↦ p' l % 2)
    have hgD := realFactorization_monic_prod_spec β (fun j ↦ q j % 2) ξ η (fun r ↦ q' r % 2)
    have hgN_ne : gNum ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hgN0.2.1
    have hzb_ne : z_b ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hzbN.2.1) (RatFunc.algebraMap_ne_zero hzbD.2.1)
    have hg_ne : g ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hgN_ne) (RatFunc.algebraMap_ne_zero hgD.2.1)
    have hg_sq : Squarefree g.denom := by
      have hlin_dvd : (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ (q j % 2)) ∣
          ∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) :=
        dvd_prod_of_le_one Finset.univ _ (fun j ↦ q j % 2)
          fun j _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hquad_dvd : (∏ r : Fin x,
            (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X +
              Polynomial.C (η r)) ^ (q' r % 2)) ∣
          ∏ r : Fin x,
            (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X + Polynomial.C (η r)) :=
        dvd_prod_of_le_one Finset.univ _ (fun r ↦ q' r % 2)
          fun r _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      exact htmpl_sq.squarefree_of_dvd ((RatFunc.denom_div_dvd gNum gDen).trans
        (mul_dvd_mul hlin_dvd hquad_dvd))
    have hsplit_num : zbNum ^ 2 * gNum = fNum := by
      calc zbNum ^ 2 * gNum
          = Polynomial.C c *
              (((∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ (p i / 2)) ^ 2 *
                  (∏ i : Fin u, (Polynomial.X - Polynomial.C (α i)) ^ (p i % 2))) *
                ((∏ l : Fin w,
                    (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X +
                      Polynomial.C (ε l)) ^ (p' l / 2)) ^ 2 *
                  (∏ l : Fin w,
                    (Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X +
                      Polynomial.C (ε l)) ^ (p' l % 2)))) := by
            dsimp only [zbNum, gNum]; ring
        _ = fNum := by rw [prod_parity_split_fin _ p, prod_parity_split_fin _ p']
    have hsplit_den : zbDen ^ 2 * gDen = fDen := by
      calc zbDen ^ 2 * gDen
          = ((∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ (q j / 2)) ^ 2 *
                (∏ j : Fin v, (Polynomial.X - Polynomial.C (β j)) ^ (q j % 2))) *
              ((∏ r : Fin x,
                  (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X +
                    Polynomial.C (η r)) ^ (q' r / 2)) ^ 2 *
                (∏ r : Fin x,
                  (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X +
                    Polynomial.C (η r)) ^ (q' r % 2))) := by
            dsimp only [zbDen, gDen]; ring
        _ = fDen := by rw [prod_parity_split_fin _ q, prod_parity_split_fin _ q']
    have hbridge_eq : (z_b / RatFunc.C 1) ^ 2 * g = f := by
      rw [map_one, div_one]
      dsimp only [z_b, g]
      rw [div_pow, div_mul_div_comm, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
        hsplit_num, hsplit_den, hf_div]
    have hcop_zb : IsCoprime zbNum zbDen :=
      isCoprime_real_lin_quad_prod hαβ hdisj (fun l ↦ (hp' l).2) (fun r ↦ (hq' r).2) _ _ _ _
    obtain ⟨hzb_nd, hzb_dd⟩ := ratFunc_natDegree_num_denom_div_eq_of_isCoprime hcop_zb hzbD.2.1
    have hzb_pos : 1 ≤ z_b.num.natDegree + z_b.denom.natDegree := by
      rw [hzb_nd, hzb_dd, hzbN.2.2, hzbD.2.2]
      have hex : (∃ i, 2 ≤ p i) ∨ (∃ j, 2 ≤ q j) ∨ (∃ l, 2 ≤ p' l) ∨ (∃ r, 2 ≤ q' r) := by
        by_contra hnone
        push Not at hnone
        exact hle ⟨fun i ↦ Nat.lt_succ_iff.mp (hnone.1 i),
          fun j ↦ Nat.lt_succ_iff.mp (hnone.2.1 j),
          fun l ↦ Nat.lt_succ_iff.mp (hnone.2.2.1 l),
          fun r ↦ Nat.lt_succ_iff.mp (hnone.2.2.2 r)⟩
      rcases hex with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨l, hl⟩ | ⟨r, hr⟩
      · have h1 : 1 ≤ p i / 2 := by omega
        have h2 := Finset.single_le_sum (f := fun i' ↦ p i' / 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · have h1 : 1 ≤ q j / 2 := by omega
        have h2 := Finset.single_le_sum (f := fun j' ↦ q j' / 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      · have h1 : 1 ≤ p' l / 2 := by omega
        have h2 := Finset.single_le_sum (f := fun l' ↦ p' l' / 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        omega
      · have h1 : 1 ≤ q' r / 2 := by omega
        have h2 := Finset.single_le_sum (f := fun r' ↦ q' r' / 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        omega
    have hzb_half : z_b.num.natDegree + z_b.denom.natDegree ≤
        (f.num.natDegree + f.denom.natDegree) / 2 := by
      rw [hzb_nd, hzb_dd, hzbN.2.2, hzbD.2.2, ← hdeg_num, ← hdeg_den]
      have h1 : 2 * ∑ i : Fin u, p i / 2 ≤ ∑ i : Fin u, p i := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by omega
      have h2 : 2 * ∑ l : Fin w, p' l / 2 ≤ ∑ l : Fin w, p' l := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ by omega
      have h3 : 2 * ∑ j : Fin v, q j / 2 ≤ ∑ j : Fin v, q j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by omega
      have h4 : 2 * ∑ r : Fin x, q' r / 2 ≤ ∑ r : Fin x, q' r := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ by omega
      omega
    have hzb_lt :
        z_b.num.natDegree + z_b.denom.natDegree < f.num.natDegree + f.denom.natDegree := by
      omega
    obtain ⟨hg_num_le, hg_den_le⟩ := ratFunc_natDegree_num_denom_div_le gNum hgD.2.1
    have hg_num_deg : g.num.natDegree ≤ f.num.natDegree := by
      refine hg_num_le.trans ?_
      rw [show gNum = Polynomial.C c * _ from rfl, Polynomial.natDegree_C_mul hc,
        hgN0.2.2, ← hdeg_num]
      have h1 : ∑ i : Fin u, p i % 2 ≤ ∑ i : Fin u, p i :=
        Finset.sum_le_sum fun i _ ↦ Nat.mod_le _ _
      have h2 : ∑ l : Fin w, p' l % 2 ≤ ∑ l : Fin w, p' l :=
        Finset.sum_le_sum fun l _ ↦ Nat.mod_le _ _
      omega
    have hg_den_deg : g.denom.natDegree ≤ f.denom.natDegree := by
      refine hg_den_le.trans ?_
      rw [hgD.2.2, ← hdeg_den]
      have h1 : ∑ j : Fin v, q j % 2 ≤ ∑ j : Fin v, q j :=
        Finset.sum_le_sum fun j _ ↦ Nat.mod_le _ _
      have h2 : ∑ r : Fin x, q' r % 2 ≤ ∑ r : Fin x, q' r :=
        Finset.sum_le_sum fun r _ ↦ Nat.mod_le _ _
      omega
    exact ⟨some (z_b, g), hzb_ne, hg_ne, hg_sq, hbridge_eq, hzb_pos, hzb_half, hzb_lt,
      hg_num_deg, hg_den_deg⟩

/-- **Parity Split Existence (Section 5).** For every nonzero `f : RatFunc ℝ`, either `f.denom` is
squarefree, or `f` splits as `(z_b / 1) ^ 2 * g` with `z_b ≠ 0`, `g ≠ 0`, `Squarefree g.denom`,
`1 ≤ z_b.num.natDegree + z_b.denom.natDegree ≤ (f.num.natDegree + f.denom.natDegree) / 2`,
strictly smaller total degree on `z_b`, and non-increasing numerator/denominator degrees on `g`. -/
theorem paritySplit_exists {f : RatFunc ℝ} (hf : f ≠ 0) :
    Squarefree f.denom ∨
      ∃ z_b g : RatFunc ℝ,
        z_b ≠ 0 ∧ g ≠ 0 ∧ Squarefree g.denom ∧
        (z_b / RatFunc.C 1) ^ 2 * g = f ∧
        1 ≤ z_b.num.natDegree + z_b.denom.natDegree ∧
        z_b.num.natDegree + z_b.denom.natDegree ≤ (f.num.natDegree + f.denom.natDegree) / 2 ∧
        z_b.num.natDegree + z_b.denom.natDegree < f.num.natDegree + f.denom.natDegree ∧
        g.num.natDegree ≤ f.num.natDegree ∧
        g.denom.natDegree ≤ f.denom.natDegree := by
  obtain ⟨o, ho⟩ := paritySplit_option_exists hf
  cases o with
  | none => exact .inl ho
  | some p => exact .inr ⟨p.1, p.2, ho⟩

private lemma paritySplit_sq_of_eq_none {f : RatFunc ℝ} (hf : f ≠ 0)
    (h : Classical.choose (paritySplit_option_exists hf) = none) : Squarefree f.denom := by
  have hs := Classical.choose_spec (paritySplit_option_exists hf)
  rwa [h] at hs

private lemma paritySplit_spec_of_eq_some {f : RatFunc ℝ} (hf : f ≠ 0) {p : RatFunc ℝ × RatFunc ℝ}
    (h : Classical.choose (paritySplit_option_exists hf) = some p) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Squarefree p.2.denom ∧
      (p.1 / RatFunc.C 1) ^ 2 * p.2 = f ∧
      1 ≤ p.1.num.natDegree + p.1.denom.natDegree ∧
      p.1.num.natDegree + p.1.denom.natDegree ≤ (f.num.natDegree + f.denom.natDegree) / 2 ∧
      p.1.num.natDegree + p.1.denom.natDegree < f.num.natDegree + f.denom.natDegree ∧
      p.2.num.natDegree ≤ f.num.natDegree ∧
      p.2.denom.natDegree ≤ f.denom.natDegree := by
  have hs := Classical.choose_spec (paritySplit_option_exists hf)
  rwa [h] at hs

private noncomputable def paritySplitF (f : RatFunc ℝ)
    (rec : ∀ g : RatFunc ℝ,
      g.num.natDegree + g.denom.natDegree < f.num.natDegree + f.denom.natDegree →
      LCRCircuit ℝ) : LCRCircuit ℝ := by
  classical
  exact if hf : f = 0 then .elem (.resistor 0)
  else if hnone : Classical.choose (paritySplit_option_exists hf) = none then
    squarefreeDenomCircuit f (paritySplit_sq_of_eq_none hf hnone)
  else
    let o := Classical.choose (paritySplit_option_exists hf)
    let p := o.get (Option.isSome_iff_ne_none.mpr hnone)
    have hp := paritySplit_spec_of_eq_some hf
      (Option.some_get (Option.isSome_iff_ne_none.mpr hnone)).symm
    .wheatstone 1 one_ne_zero (rec p.1 hp.2.2.2.2.2.2.1)
      (squarefreeDenomCircuit p.2 hp.2.2.1)

/-- Recursive parity-split Wheatstone bridge LCR circuit realizing any `f : RatFunc ℝ`, defined
by well-founded recursion on `f.num.natDegree + f.denom.natDegree`. Returns `.elem (.resistor 0)`
when `f = 0`, `squarefreeDenomCircuit f` when all factorization exponents are `≤ 1` (forcing
`Squarefree f.denom`), and `.wheatstone 1 one_ne_zero (paritySplitCircuit z_b)
(squarefreeDenomCircuit g)` on the parity-split factors `(z_b, g)` otherwise. -/
noncomputable def paritySplitCircuit (f : RatFunc ℝ) : LCRCircuit ℝ :=
  (InvImage.wf (fun g : RatFunc ℝ ↦ g.num.natDegree + g.denom.natDegree) Nat.lt_wfRel.wf).fix
    paritySplitF f

private lemma paritySplitCircuit_eq (f : RatFunc ℝ) :
    paritySplitCircuit f = paritySplitF f (fun g _ ↦ paritySplitCircuit g) :=
  WellFounded.fix_eq _ _ f

private lemma count_base_quad_bound {D : ℕ} (hD : 1 ≤ D) :
    6 * D + 1 ≤ 30 * D ^ 2 - 12 * D - 10 := by
  have hsq : 18 * D + 11 ≤ 30 * D ^ 2 := by nlinarith
  omega

private lemma count_step_quad_bound {D Dz : ℕ} (hD : 2 ≤ D) (hDz1 : 1 ≤ Dz) (hDz2 : Dz ≤ D / 2) :
    4 + 4 * (30 * Dz ^ 2 - 12 * Dz - 10) + (6 * D + 1) ≤ 30 * D ^ 2 - 12 * D - 10 := by
  have h1 : 12 * Dz + 10 ≤ 30 * Dz ^ 2 := by nlinarith
  have h2 : 12 * D + 10 ≤ 30 * D ^ 2 := by nlinarith
  have h2Dz : 2 * Dz ≤ D := by omega
  have hmain : 4 * (30 * Dz ^ 2) + 18 * D + 15 ≤ 30 * D ^ 2 + 48 * Dz + 40 := by
    zify [h2Dz]
    have hk : (0 : ℤ) ≤ (D : ℤ) - 2 * Dz := by omega
    have hDz0 : (0 : ℤ) ≤ Dz := by omega
    have hnonneg : (0 : ℤ) ≤ 30 * ((D : ℤ) - 2 * Dz) ^ 2 +
        120 * Dz * ((D : ℤ) - 2 * Dz) + 12 * Dz - 18 * ((D : ℤ) - 2 * Dz) + 25 := by
      have hq : (0 : ℤ) ≤ 30 * ((D : ℤ) - 2 * Dz) ^ 2 - 18 * ((D : ℤ) - 2 * Dz) + 25 := by
        nlinarith [sq_nonneg (5 * ((D : ℤ) - 2 * Dz) - 2)]
      nlinarith [mul_nonneg hDz0 hk]
    linarith
  omega

private lemma paritySplitCircuit_spec_aux :
    ∀ n (f : RatFunc ℝ), f.num.natDegree + f.denom.natDegree ≤ n →
      (paritySplitCircuit f).ParallelNonzero ∧
      (f ≠ 0 → (paritySplitCircuit f).IsInvertible) ∧
      (paritySplitCircuit f).impedance = f ∧
      (paritySplitCircuit f).count ≤
        (if f.num.natDegree + f.denom.natDegree = 0 then 1
         else 30 * (f.num.natDegree + f.denom.natDegree) ^ 2 -
           12 * (f.num.natDegree + f.denom.natDegree) - 10) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfn
    rw [paritySplitCircuit_eq, paritySplitF]
    by_cases hf : f = 0
    · subst hf
      simp only [↓reduceDIte, LCRCircuit.parallelNonzero_elem, LCRCircuit.isInvertible_elem,
        ne_eq, not_true_eq_false, IsEmpty.forall_iff, LCRCircuit.impedance_elem,
        LCRElement.impedance_resistor, map_zero, LCRCircuit.count_elem, RatFunc.num_zero,
        Polynomial.natDegree_zero, RatFunc.denom_zero, Polynomial.natDegree_one, add_zero,
        ↓reduceIte, le_refl, and_self]
    · simp only [hf, ↓reduceDIte]
      by_cases hnone : Classical.choose (paritySplit_option_exists hf) = none
      · simp only [hnone, ↓reduceDIte]
        have hsq := paritySplit_sq_of_eq_none hf hnone
        refine ⟨squarefreeDenomCircuit_parallelNonzero f hsq,
          fun _ ↦ squarefreeDenomCircuit_isInvertible hsq hf,
          squarefreeDenomCircuit_impedance f hsq, ?_⟩
        have hcnt := squarefreeDenomCircuit_count_le f hsq
        by_cases hD0 : f.num.natDegree + f.denom.natDegree = 0
        · simp only [hD0, ↓reduceIte]; omega
        · simp only [hD0, ↓reduceIte]
          have hD1 : 1 ≤ f.num.natDegree + f.denom.natDegree := Nat.pos_of_ne_zero hD0
          exact hcnt.trans (le_trans (by omega) (count_base_quad_bound hD1))
      · simp only [hnone, ↓reduceDIte]
        set p := (Classical.choose (paritySplit_option_exists hf)).get
          (Option.isSome_iff_ne_none.mpr hnone)
        obtain ⟨hzb, hg, hg_sq, heq, hDz1, hDz2, hDz_lt, hgN, hgD⟩ :=
          paritySplit_spec_of_eq_some hf
            (Option.some_get (Option.isSome_iff_ne_none.mpr hnone)).symm
        have hzb_n : p.1.num.natDegree + p.1.denom.natDegree < n := lt_of_lt_of_le hDz_lt hfn
        have ihb := ih (p.1.num.natDegree + p.1.denom.natDegree) hzb_n p.1 le_rfl
        have hD2 : 2 ≤ f.num.natDegree + f.denom.natDegree := by omega
        have hD0 : f.num.natDegree + f.denom.natDegree ≠ 0 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (LCRCircuit.parallelNonzero_wheatstone 1 one_ne_zero _ _).mpr
            ⟨ihb.1, squarefreeDenomCircuit_parallelNonzero p.2 hg_sq⟩
        · intro _
          exact (LCRCircuit.isInvertible_wheatstone 1 one_ne_zero _ _).mpr
            ⟨ihb.2.1 hzb, squarefreeDenomCircuit_isInvertible hg_sq hg⟩
        · rw [LCRCircuit.impedance_wheatstone, ihb.2.2.1,
            squarefreeDenomCircuit_impedance p.2 hg_sq]
          exact heq
        · simp only [hD0, ↓reduceIte, LCRCircuit.count_wheatstone]
          have hzb_cnt : (paritySplitCircuit p.1).count ≤
              30 * (p.1.num.natDegree + p.1.denom.natDegree) ^ 2 -
                12 * (p.1.num.natDegree + p.1.denom.natDegree) - 10 := by
            have h := ihb.2.2.2
            have hDz0 : p.1.num.natDegree + p.1.denom.natDegree ≠ 0 := Nat.ne_of_gt hDz1
            simp only [hDz0, ↓reduceIte] at h
            exact h
          have hg_cnt : (squarefreeDenomCircuit p.2 hg_sq).count ≤
              6 * (f.num.natDegree + f.denom.natDegree) + 1 := by
            have h := squarefreeDenomCircuit_count_le p.2 hg_sq
            have hgN' : p.2.num.natDegree ≤ f.num.natDegree := hgN
            have hgD' : p.2.denom.natDegree ≤ f.denom.natDegree := hgD
            omega
          exact (add_le_add (add_le_add (le_refl 4) (Nat.mul_le_mul_left 4 hzb_cnt)) hg_cnt).trans
            (count_step_quad_bound hD2 hDz1 hDz2)

/-- `paritySplitCircuit f` satisfies `ParallelNonzero` for every `f : RatFunc ℝ`. -/
theorem paritySplitCircuit_parallelNonzero (f : RatFunc ℝ) :
    (paritySplitCircuit f).ParallelNonzero :=
  (paritySplitCircuit_spec_aux _ f le_rfl).1

/-- `paritySplitCircuit f` is invertible whenever `f ≠ 0`. -/
theorem paritySplitCircuit_isInvertible {f : RatFunc ℝ} (hf : f ≠ 0) :
    (paritySplitCircuit f).IsInvertible :=
  (paritySplitCircuit_spec_aux _ f le_rfl).2.1 hf

/-- `paritySplitCircuit f` realizes `f` for every `f : RatFunc ℝ`. -/
theorem paritySplitCircuit_impedance (f : RatFunc ℝ) :
    (paritySplitCircuit f).impedance = f :=
  (paritySplitCircuit_spec_aux _ f le_rfl).2.2.1

/-- `paritySplitCircuit f` satisfies the quadratic component-count bound
`count ≤ 30 * (f.num.natDegree + f.denom.natDegree) ^ 2 + 7`. -/
theorem paritySplitCircuit_count_le (f : RatFunc ℝ) :
    (paritySplitCircuit f).count ≤ 30 * (f.num.natDegree + f.denom.natDegree) ^ 2 + 7 := by
  have h := (paritySplitCircuit_spec_aux _ f le_rfl).2.2.2
  by_cases h0 : f.num.natDegree + f.denom.natDegree = 0
  · simp only [h0, ↓reduceIte] at h; omega
  · simp only [h0, ↓reduceIte] at h
    exact h.trans ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ 7)))

/-- **General Rational Function Realization Theorem (Section 2 Assertion, Section 5).**
Every rational function `f : RatFunc ℝ` (with arbitrary numerator/denominator degrees and arbitrary
root multiplicities) is realized by `paritySplitCircuit f` and by a concrete finite
`LCRNetwork (Fin nV) (Fin (paritySplitCircuit f).count) ℝ` with at most
`30 * (f.num.natDegree + f.denom.natDegree) ^ 2 + 7` components. -/
theorem arbitrary_ratFunc_realizable_wheatstone (f : RatFunc ℝ) :
    let c := paritySplitCircuit f
    c.ParallelNonzero ∧ (f ≠ 0 → c.IsInvertible) ∧ c.impedance = f ∧
      c.count ≤ 30 * (f.num.natDegree + f.denom.natDegree) ^ 2 + 7 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f := by
  intro c
  have hpn := paritySplitCircuit_parallelNonzero f
  have himp := paritySplitCircuit_impedance f
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance f := by rwa [himp] at hN
  exact ⟨hpn, fun hf ↦ paritySplitCircuit_isInvertible hf, himp,
    paritySplitCircuit_count_le f, nV, N, hN'⟩

/-- **General Polynomial Realization Theorem (Section 2 Assertion, Section 5).**
Every polynomial `P : ℝ[X]` is realized by a finite `LCRCircuit ℝ` (`paritySplitCircuit`) and a
concrete finite `LCRNetwork (Fin nV) (Fin c.count) ℝ` with at most `30 * P.natDegree ^ 2 + 7`
components. -/
theorem arbitrary_poly_realizable_wheatstone (P : ℝ[X]) :
    let f : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) P
    let c := paritySplitCircuit f
    c.ParallelNonzero ∧ (P ≠ 0 → c.IsInvertible) ∧ c.impedance = f ∧
      c.count ≤ 30 * P.natDegree ^ 2 + 7 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f := by
  intro f c
  have hrat := arbitrary_ratFunc_realizable_wheatstone f
  have hnum : f.num.natDegree = P.natDegree := by simp [f]
  have hden : f.denom.natDegree = 0 := by simp [f]
  refine ⟨hrat.1, fun hP ↦ hrat.2.1 (RatFunc.algebraMap_ne_zero hP), hrat.2.2.1, ?_, hrat.2.2.2.2⟩
  simpa [hnum, hden] using hrat.2.2.2.1

end ParitySplit

/-! ### Section 6: Simple Degenerate Examples -/

section DegenerateExamples

/-- Nine-component unbalanced Wheatstone bridge superinductance realizing
`((L / r₀) ^ 2 * R_L) * s ^ 2` (`Z_b = s L`, `Z_L = R_L`). -/
noncomputable def superinductorCircuit (r₀ L R_L : ℝ) (hr₀ : r₀ ≠ 0) : LCRCircuit ℝ :=
  .wheatstone r₀ hr₀ (.elem (.inductor L)) (.elem (.resistor R_L))

/-- `superinductorCircuit` has `9` components. -/
@[simp] theorem superinductorCircuit_count (r₀ L R_L : ℝ) (hr₀ : r₀ ≠ 0) :
    (superinductorCircuit r₀ L R_L hr₀).count = 9 := by simp [superinductorCircuit]

/-- `superinductorCircuit` satisfies `ParallelNonzero`. -/
theorem superinductorCircuit_parallelNonzero (r₀ L R_L : ℝ) (hr₀ : r₀ ≠ 0) :
    (superinductorCircuit r₀ L R_L hr₀).ParallelNonzero := by simp [superinductorCircuit]

/-- `superinductorCircuit` is invertible when `L ≠ 0` and `R_L ≠ 0`. -/
theorem superinductorCircuit_isInvertible {r₀ L R_L : ℝ} (hr₀ : r₀ ≠ 0)
    (hL : L ≠ 0) (hRL : R_L ≠ 0) :
    (superinductorCircuit r₀ L R_L hr₀).IsInvertible := by
  simp [superinductorCircuit, hL, hRL]

/-- `superinductorCircuit` realizes `RatFunc.C ((L / r₀) ^ 2 * R_L) * RatFunc.X ^ 2`. -/
theorem superinductorCircuit_impedance (r₀ L R_L : ℝ) (hr₀ : r₀ ≠ 0) :
    (superinductorCircuit r₀ L R_L hr₀).impedance =
      RatFunc.C ((L / r₀) ^ 2 * R_L) * RatFunc.X ^ 2 := by
  have hr₀C := ratFuncC_ne_zero hr₀
  simp only [superinductorCircuit, LCRCircuit.impedance_wheatstone, LCRCircuit.impedance_elem,
    LCRElement.impedance_inductor, LCRElement.impedance_resistor, map_mul, map_pow, map_div₀]
  field_simp [hr₀C]

/-- Concrete `K > 0` superinductance instantiation (`r₀ = 1`, `L = 1`, `R_L = K`) realizing
`K s^2` via a `9`-component Wheatstone bridge and finite `LCRNetwork`. -/
theorem superinductor_realizes {K : ℝ} (hK : 0 < K) :
    let c := superinductorCircuit 1 1 K one_ne_zero
    c.count = 9 ∧ c.ParallelNonzero ∧ c.IsInvertible ∧
      c.impedance = RatFunc.C K * RatFunc.X ^ 2 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 9) ℝ),
        N.HasImpedance (RatFunc.C K * RatFunc.X ^ 2) := by
  intro c
  have hcnt := superinductorCircuit_count 1 1 K one_ne_zero
  have hpn := superinductorCircuit_parallelNonzero 1 1 K one_ne_zero
  have himp : c.impedance = RatFunc.C K * RatFunc.X ^ 2 := by
    simpa using superinductorCircuit_impedance 1 1 K one_ne_zero
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance (RatFunc.C K * RatFunc.X ^ 2) := by rwa [himp] at hN
  exact ⟨hcnt, hpn, superinductorCircuit_isInvertible one_ne_zero one_ne_zero hK.ne', himp,
    nV, N.reindex (Equiv.refl _) (finCongr hcnt),
    (LCRNetwork.reindex_hasImpedance_iff _ _ _ _).mpr hN'⟩

/-- Nine-component unbalanced Wheatstone bridge supercapacitance realizing
`RatFunc.C (R_L / (r₀ * C) ^ 2) / RatFunc.X ^ 2` (`Z_b = 1 / (s C)`, `Z_L = R_L`). -/
noncomputable def supercapacitorCircuit (r₀ C R_L : ℝ) (hr₀ : r₀ ≠ 0) (hC : C ≠ 0) :
    LCRCircuit ℝ :=
  .wheatstone r₀ hr₀ (.elem (.capacitor C hC)) (.elem (.resistor R_L))

/-- `supercapacitorCircuit` has `9` components. -/
@[simp] theorem supercapacitorCircuit_count (r₀ C R_L : ℝ) (hr₀ : r₀ ≠ 0) (hC : C ≠ 0) :
    (supercapacitorCircuit r₀ C R_L hr₀ hC).count = 9 := by simp [supercapacitorCircuit]

/-- `supercapacitorCircuit` satisfies `ParallelNonzero`. -/
theorem supercapacitorCircuit_parallelNonzero (r₀ C R_L : ℝ) (hr₀ : r₀ ≠ 0) (hC : C ≠ 0) :
    (supercapacitorCircuit r₀ C R_L hr₀ hC).ParallelNonzero := by
  simp [supercapacitorCircuit]

/-- `supercapacitorCircuit` is invertible when `R_L ≠ 0`. -/
theorem supercapacitorCircuit_isInvertible {r₀ C R_L : ℝ} (hr₀ : r₀ ≠ 0) (hC : C ≠ 0)
    (hRL : R_L ≠ 0) : (supercapacitorCircuit r₀ C R_L hr₀ hC).IsInvertible := by
  simp [supercapacitorCircuit, hRL]

/-- `supercapacitorCircuit` realizes `RatFunc.C (R_L / (r₀ * C) ^ 2) / RatFunc.X ^ 2`. -/
theorem supercapacitorCircuit_impedance (r₀ C R_L : ℝ) (hr₀ : r₀ ≠ 0) (hC : C ≠ 0) :
    (supercapacitorCircuit r₀ C R_L hr₀ hC).impedance =
      RatFunc.C (R_L / (r₀ * C) ^ 2) / RatFunc.X ^ 2 := by
  have hr₀C := ratFuncC_ne_zero hr₀
  have hCC := ratFuncC_ne_zero hC
  simp only [supercapacitorCircuit, LCRCircuit.impedance_wheatstone, LCRCircuit.impedance_elem,
    LCRElement.impedance_capacitor, LCRElement.impedance_resistor, map_div₀, map_pow, map_mul]
  field_simp [hr₀C, hCC, RatFunc.X_ne_zero]

/-- Concrete `K > 0` supercapacitance instantiation (`r₀ = 1`, `C = 1`, `R_L = K`) realizing
`K / s^2` via a `9`-component Wheatstone bridge and finite `LCRNetwork`. -/
theorem supercapacitor_realizes {K : ℝ} (hK : 0 < K) :
    let c := supercapacitorCircuit 1 1 K one_ne_zero one_ne_zero
    c.count = 9 ∧ c.ParallelNonzero ∧ c.IsInvertible ∧
      c.impedance = RatFunc.C K / RatFunc.X ^ 2 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 9) ℝ),
        N.HasImpedance (RatFunc.C K / RatFunc.X ^ 2) := by
  intro c
  have hcnt := supercapacitorCircuit_count 1 1 K one_ne_zero one_ne_zero
  have hpn := supercapacitorCircuit_parallelNonzero 1 1 K one_ne_zero one_ne_zero
  have himp : c.impedance = RatFunc.C K / RatFunc.X ^ 2 := by
    simpa using supercapacitorCircuit_impedance 1 1 K one_ne_zero one_ne_zero
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance (RatFunc.C K / RatFunc.X ^ 2) := by rwa [himp] at hN
  exact ⟨hcnt, hpn, supercapacitorCircuit_isInvertible one_ne_zero one_ne_zero hK.ne', himp,
    nV, N.reindex (Equiv.refl _) (finCongr hcnt),
    (LCRNetwork.reindex_hasImpedance_iff _ _ _ _).mpr hN'⟩

private noncomputable def powBridge (u₁ : LCRCircuit ℝ) : ℕ → LCRCircuit ℝ
  | 0 => .elem (.resistor 1)
  | 1 => u₁
  | p + 2 =>
    let k := (p + 2) / 2
    have _hk : k < p + 2 := by omega
    if (p + 2) % 2 = 0 then
      .wheatstone 1 one_ne_zero (powBridge u₁ k) (.elem (.resistor 1))
    else
      .wheatstone 1 one_ne_zero (powBridge u₁ k) u₁

private lemma powBridge_spec {u₁ : LCRCircuit ℝ} (hu₁ : u₁.IsInvertible) :
    ∀ p : ℕ, (powBridge u₁ p).IsInvertible ∧ (powBridge u₁ p).impedance = u₁.impedance ^ p
  | 0 => by simp [powBridge]
  | 1 => by simp [powBridge, hu₁]
  | p + 2 => by
    have hk : (p + 2) / 2 < p + 2 := by omega
    have ih := powBridge_spec hu₁ ((p + 2) / 2)
    by_cases hev : (p + 2) % 2 = 0
    · refine ⟨?_, ?_⟩
      · simp only [powBridge, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone,
          LCRCircuit.isInvertible_elem, LCRElement.isInvertible_resistor_iff]
        exact ⟨ih.1, one_ne_zero⟩
      · simp only [powBridge, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, ih.2,
          map_one, div_one, LCRCircuit.impedance_elem, LCRElement.impedance_resistor, mul_one,
          ← pow_mul]
        congr 1; omega
    · refine ⟨?_, ?_⟩
      · simp only [powBridge, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone]
        exact ⟨ih.1, hu₁⟩
      · simp only [powBridge, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, ih.2,
          map_one, div_one, ← pow_mul, ← pow_succ]
        congr 1; omega

private noncomputable def scaledPowBridge (u₁ uK1 : LCRCircuit ℝ) (K : ℝ) : ℕ → LCRCircuit ℝ
  | 0 => .elem (.resistor K)
  | 1 => uK1
  | p + 2 =>
    if (p + 2) % 2 = 0 then
      .wheatstone 1 one_ne_zero (powBridge u₁ ((p + 2) / 2)) (.elem (.resistor K))
    else
      .wheatstone 1 one_ne_zero (powBridge u₁ ((p + 2) / 2)) uK1

private lemma scaledPowBridge_spec {u₁ uK1 : LCRCircuit ℝ} {K : ℝ} (hu₁ : u₁.IsInvertible)
    (hpn1 : uK1.ParallelNonzero) (hinv1 : K ≠ 0 → uK1.IsInvertible)
    (heq1 : uK1.impedance = RatFunc.C K * u₁.impedance) (p : ℕ) :
    (scaledPowBridge u₁ uK1 K p).ParallelNonzero ∧
      (K ≠ 0 → (scaledPowBridge u₁ uK1 K p).IsInvertible) ∧
      (scaledPowBridge u₁ uK1 K p).impedance = RatFunc.C K * u₁.impedance ^ p := by
  match p with
  | 0 => simp [scaledPowBridge]
  | 1 => simpa [scaledPowBridge] using ⟨hpn1, hinv1, heq1⟩
  | p + 2 =>
    have hb := powBridge_spec hu₁ ((p + 2) / 2)
    by_cases hev : (p + 2) % 2 = 0
    · refine ⟨?_, fun hK ↦ ?_, ?_⟩
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.parallelNonzero_wheatstone,
          LCRCircuit.parallelNonzero_elem, and_true, hb.1.parallelNonzero]
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone,
          LCRCircuit.isInvertible_elem, LCRElement.isInvertible_resistor_iff]
        exact ⟨hb.1, hK⟩
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, hb.2,
          map_one, div_one, LCRCircuit.impedance_elem, LCRElement.impedance_resistor, ← pow_mul]
        rw [mul_comm _ (RatFunc.C K)]; congr 2; omega
    · refine ⟨?_, fun hK ↦ ?_, ?_⟩
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.parallelNonzero_wheatstone,
          hb.1.parallelNonzero, hpn1, and_self]
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone]
        exact ⟨hb.1, hinv1 hK⟩
      · simp only [scaledPowBridge, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, hb.2,
          map_one, div_one, heq1, ← pow_mul]
        have hmod : ((p + 2) / 2) * 2 + 1 = p + 2 := by omega
        rw [mul_comm (RatFunc.C K), ← mul_assoc, ← pow_succ, hmod, mul_comm]

private lemma powerSCircuit_spec (K : ℝ) (p : ℕ) :
    (scaledPowBridge (.elem (.inductor 1)) (.elem (.inductor K)) K p).ParallelNonzero ∧
      (K ≠ 0 → (scaledPowBridge (.elem (.inductor 1)) (.elem (.inductor K)) K p).IsInvertible) ∧
      (scaledPowBridge (.elem (.inductor 1)) (.elem (.inductor K)) K p).impedance =
        RatFunc.C K * RatFunc.X ^ p := by
  simpa [mul_comm] using scaledPowBridge_spec (u₁ := .elem (.inductor 1))
    (uK1 := .elem (.inductor K)) (by simp) (by simp) (fun hK ↦ by simp [hK])
    (by simp [mul_comm]) p

/-- Binary Wheatstone exponentiation circuit realizing `K * s ^ p` for arbitrary `K : ℝ` and
`p : ℕ` (including higher-order terms `p > 2`). -/
noncomputable def powerSCircuit (K : ℝ) : ℕ → LCRCircuit ℝ :=
  scaledPowBridge (.elem (.inductor 1)) (.elem (.inductor K)) K

/-- `powerSCircuit K p` satisfies `ParallelNonzero`. -/
theorem powerSCircuit_parallelNonzero (K : ℝ) (p : ℕ) : (powerSCircuit K p).ParallelNonzero :=
  (powerSCircuit_spec K p).1

/-- `powerSCircuit K p` is invertible whenever `K ≠ 0`. -/
theorem powerSCircuit_isInvertible {K : ℝ} (hK : K ≠ 0) (p : ℕ) :
    (powerSCircuit K p).IsInvertible :=
  (powerSCircuit_spec K p).2.1 hK

/-- `powerSCircuit K p` realizes `RatFunc.C K * RatFunc.X ^ p`. -/
theorem powerSCircuit_impedance (K : ℝ) (p : ℕ) :
    (powerSCircuit K p).impedance = RatFunc.C K * RatFunc.X ^ p :=
  (powerSCircuit_spec K p).2.2

private noncomputable def linearPolyCircuit (A B : ℝ) : LCRCircuit ℝ := by
  classical
  exact if A = 0 then LCRCircuit.elem (.resistor B)
  else if B = 0 then LCRCircuit.elem (.inductor A)
  else (LCRCircuit.elem (.inductor A)).series (LCRCircuit.elem (.resistor B))

private lemma linearPolyCircuit_spec (A B : ℝ) :
    (linearPolyCircuit A B).IsSeriesParallel ∧
      (linearPolyCircuit A B).ParallelNonzero ∧
      (A ≠ 0 ∨ B ≠ 0 → (linearPolyCircuit A B).IsInvertible) ∧
      (linearPolyCircuit A B).impedance = RatFunc.C A * RatFunc.X + RatFunc.C B := by
  classical
  by_cases hA : A = 0 <;> by_cases hB : B = 0
  · subst hA; subst hB; simp [linearPolyCircuit]
  · subst hA; simp [linearPolyCircuit, hB]
  · subst hB; simp [linearPolyCircuit, hA, mul_comm]
  · have hlin : RatFunc.X * RatFunc.C A + RatFunc.C B ≠ 0 := by
      rw [mul_comm]; exact ratFunc_linear_ne_zero (.inl hA)
    refine ⟨by simp [linearPolyCircuit, hA, hB], by simp [linearPolyCircuit, hA, hB],
      fun _ ↦ ?_, by simp [linearPolyCircuit, hA, hB, mul_comm]⟩
    simp only [linearPolyCircuit, hA, hB, ↓reduceIte, LCRCircuit.isInvertible_series]
    refine ⟨by simp [hA], by simp [hB], ?_⟩
    simpa using hlin

private lemma shiftedPowerCircuit_spec (K a : ℝ) (p : ℕ) :
    (scaledPowBridge (linearPolyCircuit 1 a) (linearPolyCircuit K (K * a)) K p).ParallelNonzero ∧
      (K ≠ 0 →
        (scaledPowBridge (linearPolyCircuit 1 a) (linearPolyCircuit K (K * a)) K p).IsInvertible) ∧
      (scaledPowBridge (linearPolyCircuit 1 a) (linearPolyCircuit K (K * a)) K p).impedance =
        RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ p := by
  have h1 := linearPolyCircuit_spec 1 a
  have hK := linearPolyCircuit_spec K (K * a)
  have heq : (linearPolyCircuit K (K * a)).impedance =
      RatFunc.C K * (linearPolyCircuit 1 a).impedance := by
    rw [hK.2.2.2, h1.2.2.2, map_one, one_mul, map_mul]; ring
  have h := scaledPowBridge_spec (h1.2.2.1 (.inl one_ne_zero)) hK.2.1
    (fun hk ↦ hK.2.2.1 (.inl hk)) heq p
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, h1.2.2.2, map_one, one_mul]

/-- Wheatstone bridge exponentiation circuit realizing `K * (s + a) ^ p` using `Z_b = s + a`. -/
noncomputable def shiftedPowerCircuit (K a : ℝ) : ℕ → LCRCircuit ℝ :=
  scaledPowBridge (linearPolyCircuit 1 a) (linearPolyCircuit K (K * a)) K

/-- `shiftedPowerCircuit K a p` satisfies `ParallelNonzero`. -/
theorem shiftedPowerCircuit_parallelNonzero (K a : ℝ) (p : ℕ) :
    (shiftedPowerCircuit K a p).ParallelNonzero :=
  (shiftedPowerCircuit_spec K a p).1

/-- `shiftedPowerCircuit K a p` is invertible whenever `K ≠ 0`. -/
theorem shiftedPowerCircuit_isInvertible {K : ℝ} (hK : K ≠ 0) (a : ℝ) (p : ℕ) :
    (shiftedPowerCircuit K a p).IsInvertible :=
  (shiftedPowerCircuit_spec K a p).2.1 hK

/-- `shiftedPowerCircuit K a p` realizes `RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ p`. -/
theorem shiftedPowerCircuit_impedance (K a : ℝ) (p : ℕ) :
    (shiftedPowerCircuit K a p).impedance = RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ p :=
  (shiftedPowerCircuit_spec K a p).2.2

/-- Binomial series expansion circuit realizing `K * (s + a) ^ p = ∑ i, K * C(p, i) * a^(p-i) * s^i`
via `powerSCircuit` terms (Section 6 first construction). -/
noncomputable def shiftedPowerBinomialCircuit (K a : ℝ) (p : ℕ) : LCRCircuit ℝ :=
  seriesChain (List.ofFn fun i : Fin (p + 1) ↦
    powerSCircuit (K * (p.choose i.1 : ℝ) * a ^ (p - i.1)) i.1)

/-- `shiftedPowerBinomialCircuit K a p` satisfies `ParallelNonzero`. -/
theorem shiftedPowerBinomialCircuit_parallelNonzero (K a : ℝ) (p : ℕ) :
    (shiftedPowerBinomialCircuit K a p).ParallelNonzero := by
  refine parallelNonzero_seriesChain fun c hc ↦ ?_
  rw [List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  exact powerSCircuit_parallelNonzero _ _

/-- `shiftedPowerBinomialCircuit K a p` realizes `RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ p`. -/
theorem shiftedPowerBinomialCircuit_impedance (K a : ℝ) (p : ℕ) :
    (shiftedPowerBinomialCircuit K a p).impedance =
      RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ p := by
  rw [shiftedPowerBinomialCircuit, impedance_seriesChain, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  have hsum : (∑ i : Fin (p + 1),
      (powerSCircuit (K * (p.choose i.1 : ℝ) * a ^ (p - i.1)) i.1).impedance) =
      RatFunc.C K * ∑ i ∈ Finset.range (p + 1),
        RatFunc.X ^ i * RatFunc.C a ^ (p - i) * (p.choose i : RatFunc ℝ) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [powerSCircuit_impedance]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hsum, ← add_pow]

/-- Explicit `13`-component `p = 2` Wheatstone bridge witness for `K (s + a)^2` with
`Z_b = a + s` (resistor `a` in series with unit inductor `1`) and `Z_L = K` (Section 6). -/
theorem shiftedPower_p2_witness (K a : ℝ) :
    let c : LCRCircuit ℝ :=
      .wheatstone 1 one_ne_zero
        ((LCRCircuit.elem (.resistor a)).series (LCRCircuit.elem (.inductor 1)))
        (.elem (.resistor K))
    c.count = 13 ∧ c.ParallelNonzero ∧ (K ≠ 0 → a ≠ 0 → c.IsInvertible) ∧
      c.impedance = RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ 2 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 13) ℝ),
        N.HasImpedance (RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ 2) := by
  intro c
  have hcnt : c.count = 13 := by simp [c]
  have hpn : c.ParallelNonzero := by simp [c]
  have himp : c.impedance = RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ 2 := by
    simp only [c, LCRCircuit.impedance_wheatstone, LCRCircuit.impedance_series,
      LCRCircuit.impedance_elem, LCRElement.impedance_resistor, LCRElement.impedance_inductor,
      map_one, div_one, mul_one]
    ring
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance (RatFunc.C K * (RatFunc.X + RatFunc.C a) ^ 2) := by
    rwa [himp] at hN
  refine ⟨hcnt, hpn, fun hK ha ↦ ?_, himp, nV, N.reindex (Equiv.refl _) (finCongr hcnt), ?_⟩
  · rw [LCRCircuit.isInvertible_wheatstone, LCRCircuit.isInvertible_series]
    refine ⟨⟨by simp [ha], by simp, ?_⟩, by simp [hK]⟩
    simpa [add_comm] using ratFunc_linear_ne_zero (.inl one_ne_zero)
  · rwa [LCRNetwork.reindex_hasImpedance_iff]

private lemma invShiftedPowerCircuit_spec (K a : ℝ) (p : ℕ) :
    (scaledPowBridge (rcTermCircuit 1 (-a)) (rcTermCircuit K (-a)) K p).ParallelNonzero ∧
      (K ≠ 0 →
        (scaledPowBridge (rcTermCircuit 1 (-a)) (rcTermCircuit K (-a)) K p).IsInvertible) ∧
      (scaledPowBridge (rcTermCircuit 1 (-a)) (rcTermCircuit K (-a)) K p).impedance =
        RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p := by
  have heq : (rcTermCircuit K (-a)).impedance =
      RatFunc.C K * (rcTermCircuit 1 (-a)).impedance := by
    simp [rcTermCircuit_impedance, div_eq_mul_inv]
  have h := scaledPowBridge_spec (rcTermCircuit_isInvertible one_ne_zero (-a))
    (rcTermCircuit_parallelNonzero K (-a)) (fun hK ↦ rcTermCircuit_isInvertible hK (-a)) heq p
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, rcTermCircuit_impedance, map_one, map_neg, sub_neg_eq_add, one_div_pow, mul_one_div]

/-- Wheatstone bridge exponentiation circuit realizing `K / (s + a) ^ p` using
`Z_b = 1 / (s + a)` (`rcTermCircuit 1 (-a)`: parallel `C || R_b` for `a ≠ 0`, capacitor `1` for
`a = 0`). -/
noncomputable def invShiftedPowerCircuit (K a : ℝ) : ℕ → LCRCircuit ℝ :=
  scaledPowBridge (rcTermCircuit 1 (-a)) (rcTermCircuit K (-a)) K

/-- `invShiftedPowerCircuit K a p` satisfies `ParallelNonzero`. -/
theorem invShiftedPowerCircuit_parallelNonzero (K a : ℝ) (p : ℕ) :
    (invShiftedPowerCircuit K a p).ParallelNonzero :=
  (invShiftedPowerCircuit_spec K a p).1

/-- `invShiftedPowerCircuit K a p` is invertible whenever `K ≠ 0`. -/
theorem invShiftedPowerCircuit_isInvertible {K : ℝ} (hK : K ≠ 0) (a : ℝ) (p : ℕ) :
    (invShiftedPowerCircuit K a p).IsInvertible :=
  (invShiftedPowerCircuit_spec K a p).2.1 hK

/-- `invShiftedPowerCircuit K a p` realizes `RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p`. -/
theorem invShiftedPowerCircuit_impedance (K a : ℝ) (p : ℕ) :
    (invShiftedPowerCircuit K a p).impedance = RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p :=
  (invShiftedPowerCircuit_spec K a p).2.2

/-- Concrete finite `LCRNetwork` realization of `K / (s + a) ^ p` via `invShiftedPowerCircuit`. -/
theorem invShiftedPowerCircuit_realizes (K a : ℝ) (p : ℕ) :
    let c := invShiftedPowerCircuit K a p
    c.ParallelNonzero ∧ (K ≠ 0 → c.IsInvertible) ∧
      c.impedance = RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance (RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p) := by
  intro c
  have hpn := invShiftedPowerCircuit_parallelNonzero K a p
  have himp := invShiftedPowerCircuit_impedance K a p
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance (RatFunc.C K / (RatFunc.X + RatFunc.C a) ^ p) := by rwa [himp] at hN
  exact ⟨hpn, fun hK ↦ invShiftedPowerCircuit_isInvertible hK a p, himp, nV, N, hN'⟩

/-- Wheatstone bridge circuit realizing `(A s + B) / (s^2 + a s + b) ^ p` (`a^2 - 4b < 0`, `1 ≤ p`):
for odd `p = 2 * k + 1`, uses `Z_b = 1 / (s^2 + a s + b)^k` and `Z_L = (A s + B) / (s^2 + a s + b)`;
for even `p = 2 * k`, uses `Z_b = 1 / (s^2 + a s + b)^k` and the repaired `Z_L = A s + B`. -/
noncomputable def degQuadTermCircuit (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (p : ℕ) (_hp : 1 ≤ p) : LCRCircuit ℝ :=
  if p % 2 = 0 then
    .wheatstone 1 one_ne_zero (powBridge (rrcType2TermCircuit a b 0 1 hdisc) (p / 2))
      (linearPolyCircuit A B)
  else
    .wheatstone 1 one_ne_zero (powBridge (rrcType2TermCircuit a b 0 1 hdisc) (p / 2))
      (rrcType2TermCircuit a b A B hdisc)

private lemma invQuadBridge_spec (a b : ℝ) (hdisc : a ^ 2 - 4 * b < 0) (k : ℕ) :
    (powBridge (rrcType2TermCircuit a b 0 1 hdisc) k).IsInvertible ∧
      (powBridge (rrcType2TermCircuit a b 0 1 hdisc) k).impedance =
        1 / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ k := by
  have hq := powBridge_spec (rrcType2TermCircuit_isInvertible a b 0 1 hdisc (.inr one_ne_zero)) k
  refine ⟨hq.1, ?_⟩
  rw [hq.2, rrcType2TermCircuit_impedance, map_zero, zero_mul, zero_add, map_one, one_div_pow]

private lemma degQuadTermCircuit_spec (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (p : ℕ) (hp : 1 ≤ p) :
    (degQuadTermCircuit a b A B hdisc p hp).ParallelNonzero ∧
      (A ≠ 0 ∨ B ≠ 0 → (degQuadTermCircuit a b A B hdisc p hp).IsInvertible) ∧
      (degQuadTermCircuit a b A B hdisc p hp).impedance =
        (RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p := by
  have hb := invQuadBridge_spec a b hdisc (p / 2)
  have hlin := linearPolyCircuit_spec A B
  by_cases hev : p % 2 = 0
  · refine ⟨?_, fun hAB ↦ ?_, ?_⟩
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.parallelNonzero_wheatstone,
        hb.1.parallelNonzero, hlin.2.1, and_self]
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone]
      exact ⟨hb.1, hlin.2.2.1 hAB⟩
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, hb.2,
        map_one, div_one, hlin.2.2.2, one_div, inv_pow, ← pow_mul]
      rw [mul_comm, ← div_eq_mul_inv]; congr 2; omega
  · refine ⟨?_, fun hAB ↦ ?_, ?_⟩
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.parallelNonzero_wheatstone,
        hb.1.parallelNonzero, rrcType2TermCircuit_parallelNonzero a b A B hdisc, and_self]
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.isInvertible_wheatstone]
      exact ⟨hb.1, rrcType2TermCircuit_isInvertible a b A B hdisc hAB⟩
    · simp only [degQuadTermCircuit, hev, ↓reduceIte, LCRCircuit.impedance_wheatstone, hb.2,
        map_one, div_one, rrcType2TermCircuit_impedance, one_div, ← inv_pow, ← pow_mul]
      have hmod : (p / 2) * 2 + 1 = p := by omega
      rw [div_eq_mul_inv (RatFunc.C A * RatFunc.X + RatFunc.C B),
        mul_comm (RatFunc.C A * RatFunc.X + RatFunc.C B), ← mul_assoc, ← pow_succ, hmod,
        inv_pow, mul_comm, ← div_eq_mul_inv]

/-- `degQuadTermCircuit` satisfies `ParallelNonzero`. -/
theorem degQuadTermCircuit_parallelNonzero (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (p : ℕ) (hp : 1 ≤ p) : (degQuadTermCircuit a b A B hdisc p hp).ParallelNonzero :=
  (degQuadTermCircuit_spec a b A B hdisc p hp).1

/-- `degQuadTermCircuit` is invertible whenever `A ≠ 0 ∨ B ≠ 0`. -/
theorem degQuadTermCircuit_isInvertible {a b A B : ℝ} (hdisc : a ^ 2 - 4 * b < 0)
    (hAB : A ≠ 0 ∨ B ≠ 0) (p : ℕ) (hp : 1 ≤ p) :
    (degQuadTermCircuit a b A B hdisc p hp).IsInvertible :=
  (degQuadTermCircuit_spec a b A B hdisc p hp).2.1 hAB

/-- `degQuadTermCircuit` realizes `(A s + B) / (s^2 + a s + b) ^ p`. -/
theorem degQuadTermCircuit_impedance (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (p : ℕ) (hp : 1 ≤ p) :
    (degQuadTermCircuit a b A B hdisc p hp).impedance =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p :=
  (degQuadTermCircuit_spec a b A B hdisc p hp).2.2

/-- For odd `p = 2 * k + 1`, `degQuadTermCircuit` realizes the Section 6 odd split
`Z_b = 1 / (s^2 + a s + b)^k`, `Z_L = (A s + B) / (s^2 + a s + b)`. -/
theorem degQuadTermCircuit_odd_eq (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0) (k : ℕ) :
    ∃ cb cL : LCRCircuit ℝ, cb.IsInvertible ∧
      cb.impedance = 1 / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ k ∧
      cL.ParallelNonzero ∧ (A ≠ 0 ∨ B ≠ 0 → cL.IsInvertible) ∧
      cL.impedance = (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ∧
      degQuadTermCircuit a b A B hdisc (2 * k + 1) (by omega) =
        .wheatstone 1 one_ne_zero cb cL := by
  have hq := invQuadBridge_spec a b hdisc k
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  exact ⟨powBridge (rrcType2TermCircuit a b 0 1 hdisc) k, rrcType2TermCircuit a b A B hdisc,
    hq.1, hq.2, rrcType2TermCircuit_parallelNonzero _ _ _ _ _,
    fun hAB ↦ rrcType2TermCircuit_isInvertible _ _ _ _ _ hAB,
    rrcType2TermCircuit_impedance _ _ _ _ _,
    by simp [degQuadTermCircuit, hmod, show (2 * k + 1) / 2 = k by omega]⟩

/-- For even `p = 2 * k` (`1 ≤ k`), `degQuadTermCircuit` realizes the repaired Section 6 even split
`Z_b = 1 / (s^2 + a s + b)^k`, `Z_L = A s + B`. -/
theorem degQuadTermCircuit_even_eq (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ cb cL : LCRCircuit ℝ, cb.IsInvertible ∧
      cb.impedance = 1 / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ k ∧
      cL.ParallelNonzero ∧ (A ≠ 0 ∨ B ≠ 0 → cL.IsInvertible) ∧
      cL.impedance = RatFunc.C A * RatFunc.X + RatFunc.C B ∧
      degQuadTermCircuit a b A B hdisc (2 * k) (by omega) =
        .wheatstone 1 one_ne_zero cb cL := by
  have hq := invQuadBridge_spec a b hdisc k
  have hlin := linearPolyCircuit_spec A B
  exact ⟨powBridge (rrcType2TermCircuit a b 0 1 hdisc) k, linearPolyCircuit A B,
    hq.1, hq.2, hlin.2.1, hlin.2.2.1, hlin.2.2.2,
    by simp [degQuadTermCircuit, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]⟩

/-- Series decomposition of `(A s + B) / (s^2 + a s + b)^p` as the sum of two Wheatstone
bridges realizing `A s / (s^2 + a s + b)^p` and `B / (s^2 + a s + b)^p` (Section 6, lines
360-362), together with a concrete finite `LCRNetwork` witness. -/
theorem degQuadTerm_split_sum (a b A B : ℝ) (hdisc : a ^ 2 - 4 * b < 0)
    (p : ℕ) (hp : 1 ≤ p) :
    let c := (degQuadTermCircuit a b A 0 hdisc p hp).series
      (degQuadTermCircuit a b 0 B hdisc p hp)
    c.ParallelNonzero ∧ (A ≠ 0 → B ≠ 0 → c.IsInvertible) ∧
      c.impedance =
        (RatFunc.C A * RatFunc.X) /
            (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p +
          RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p ∧
      c.impedance =
        (RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance ((RatFunc.C A * RatFunc.X + RatFunc.C B) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p) := by
  intro c
  have hpn : c.ParallelNonzero := (LCRCircuit.parallelNonzero_series _ _).mpr
    ⟨degQuadTermCircuit_parallelNonzero _ _ _ _ _ _ _,
      degQuadTermCircuit_parallelNonzero _ _ _ _ _ _ _⟩
  have himp_split : c.impedance =
      (RatFunc.C A * RatFunc.X) /
          (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p +
        RatFunc.C B / (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p := by
    simp [c, degQuadTermCircuit_impedance]
  have himp : c.impedance =
      (RatFunc.C A * RatFunc.X + RatFunc.C B) /
        (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p := by
    rw [himp_split, ← add_div]
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  have hN' : N.HasImpedance ((RatFunc.C A * RatFunc.X + RatFunc.C B) /
      (RatFunc.X ^ 2 + RatFunc.C a * RatFunc.X + RatFunc.C b) ^ p) := by rwa [himp] at hN
  refine ⟨hpn, fun hA hB ↦ ?_, himp_split, himp, nV, N, hN'⟩
  rw [LCRCircuit.isInvertible_series, ← LCRCircuit.impedance_series, himp]
  exact ⟨degQuadTermCircuit_isInvertible hdisc (.inl hA) p hp,
    degQuadTermCircuit_isInvertible hdisc (.inr hB) p hp,
    div_ne_zero (ratFunc_linear_ne_zero (.inl hA)) (pow_ne_zero p (ratFunc_quad_ne_zero a b))⟩

end DegenerateExamples

end Papers.arxiv_2609_06047
