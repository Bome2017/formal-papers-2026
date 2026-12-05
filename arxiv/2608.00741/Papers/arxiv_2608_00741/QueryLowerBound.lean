module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Hellinger
public import Papers.arxiv_2608_00741.QuantumOracle

import CslibFrontier.Probability.PMF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Lower Bound in the Quantum Query Access Model

This module proves the lower bounds of Section 3.2 of Gao–Xu–Zheng–Li,
*"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`), unconditionally under standard
Lean axioms:

- **Lemma 3.3** (`belovs_distinguishing_lower_bound`, `lem: distinguishing distributions`,
  Theorem 4 of Belovs 2019): distinguishing two distributions `p, q` with purified quantum query
  access requires `Ω(1 / d_H(p, q))` queries (specifically `1 / (3 √2) ≤ T * d_H(p, q)`).
- **Theorem 3.4** (`query_access_lower_bound`, `thm: lower bound of Oracle A`): testing
  `γ`-similar means in the quantum query access model requires `Ω(1 / ε)` queries (explicitly
  `√(1 - γ) / (6 √2 * ε) ≤ T` for all `m ≥ 2`, `n ≥ 1`, `γ ∈ (0, 1)`, `ε ∈ (0, (1 - γ) / 8]`,
  and `1 / (12 * ε) ≤ T` uniformly for `γ ∈ (0, 1/2]`).
- Compiling witness `source_query_lower_bound_pair_not_far` documenting that the literal source
  proof pair `(D_2, D_3)` (`main.tex:493–498`) has average `ℓ_1` distance `≤ ε` (not `> ε` or
  `≥ 2ε`) to `γ`-similar means.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Lemma 3.3: Belovs' Hellinger Lower Bound -/

/-- Canonical purified state `∑ j, √(p j) |j, g₀⟩` on `ι × G`. -/
private noncomputable def canonPurif {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq G] (p : PMF ι) (g₀ : G) : EuclideanSpace ℂ (ι × G) :=
  ∑ j : ι, ((Real.sqrt (p j).toReal : ℝ) : ℂ) • prodState (ket j) (ket g₀)

private theorem canonPurif_ofLp {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq G] (p : PMF ι) (g₀ : G) (j : ι) (g : G) :
    (canonPurif p g₀).ofLp (j, g) =
      if g = g₀ then ((Real.sqrt (p j).toReal : ℝ) : ℂ) else 0 := by
  simp only [canonPurif, ofLp_sum]
  rw [Finset.sum_eq_single j]
  · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
    by_cases hg : g = g₀ <;> simp [hg]
  · intro k _ hkj; simp [prodState_apply, ket_apply, hkj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem norm_canonPurif {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (p : PMF ι) (g₀ : G) :
    ‖canonPurif p g₀‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ x : ι × G, ‖(canonPurif p g₀).ofLp x‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : ι, ∑ g : G, ‖(canonPurif p g₀).ofLp (j, g)‖ ^ 2
        = ∑ j : ι, (p j).toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single g₀]
          · rw [canonPurif_ofLp]
            simp [Real.sq_sqrt ENNReal.toReal_nonneg]
          · intro g _ hg; rw [canonPurif_ofLp]; simp [hg]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := Cslib.Probability.PMF.sum_toReal p
  rw [hsum, Real.sqrt_one]

private theorem inner_canonPurif_im {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (p q : PMF ι) (g₀ : G) :
    (inner ℂ (canonPurif p g₀) (canonPurif q g₀)).im = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ x : ι × G, (canonPurif q g₀).ofLp x * star ((canonPurif p g₀).ofLp x)).im = 0
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro ⟨j, g⟩ _
  rw [canonPurif_ofLp, canonPurif_ofLp]
  by_cases hg : g = g₀
  · simp [hg]
  · simp [hg]

private theorem inner_canonPurif_re_nonneg {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (p q : PMF ι) (g₀ : G) :
    0 ≤ (inner ℂ (canonPurif p g₀) (canonPurif q g₀)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change 0 ≤ (∑ x : ι × G, (canonPurif q g₀).ofLp x * star ((canonPurif p g₀).ofLp x)).re
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro ⟨j, g⟩ _
  rw [canonPurif_ofLp, canonPurif_ofLp]
  by_cases hg : g = g₀
  · simp only [hg, ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simp [hg]

private theorem norm_canonPurif_sub {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (p q : PMF ι) (g₀ : G) :
    ‖canonPurif p g₀ - canonPurif q g₀‖ =
      Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist p q := by
  have hsq : ‖canonPurif p g₀ - canonPurif q g₀‖ ^ 2 =
      (Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist p q) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Cslib.Probability.PMF.hellingerDist_sq,
      Cslib.Probability.PMF.hellingerSq_eq_sum]
    have hlhs : ∑ j : ι, ∑ g : G, ‖(canonPurif p g₀ - canonPurif q g₀).ofLp (j, g)‖ ^ 2 =
        ∑ j : ι, (Real.sqrt (p j).toReal - Real.sqrt (q j).toReal) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single g₀]
      · change ‖(canonPurif p g₀).ofLp (j, g₀) - (canonPurif q g₀).ofLp (j, g₀)‖ ^ 2 = _
        rw [canonPurif_ofLp, canonPurif_ofLp]
        simp only [ite_true, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro g _ hg
        change ‖(canonPurif p g₀).ofLp (j, g) - (canonPurif q g₀).ofLp (j, g)‖ ^ 2 = 0
        rw [canonPurif_ofLp, canonPurif_ofLp]
        simp [hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    ring
  nlinarith [norm_nonneg (canonPurif p g₀ - canonPurif q g₀),
    mul_nonneg (Real.sqrt_nonneg 2) (Cslib.Probability.PMF.hellingerDist_nonneg p q)]

/-- **Lemma 3.3 (Distinguishing distributions, Theorem 4 of Belovs 2019)** of `arXiv:2608.00741`:
any quantum oracle circuit that distinguishes purified quantum query access oracles for `p` and `q`
with acceptance probabilities `≥ 2/3` and `≤ 1/3` respectively satisfies
`1 / (3 * √2) ≤ C.queries * d_H(p, q)` (hence `Ω(1 / d_H(p, q))` queries). -/
theorem belovs_distinguishing_lower_bound {ι G W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] [Fintype W]
    (p q : PMF ι) (init : ι × G)
    (C : QuantumOracleCircuit (ι × G) W)
    (acc : Finset ((ι × G) × OracleMode × W))
    (hp : ∀ U, IsPurifiedOracle p init U → (2 / 3 : ℝ) ≤ C.acceptProb acc U)
    (hq : ∀ U, IsPurifiedOracle q init U → C.acceptProb acc U ≤ 1 / 3) :
    1 / (3 * Real.sqrt 2) ≤ (C.queries : ℝ) * Cslib.Probability.PMF.hellingerDist p q := by
  set ψp := canonPurif p init.2
  set ψq := canonPurif q init.2
  have hψp : ‖ψp‖ = 1 := norm_canonPurif p init.2
  have hψq : ‖ψq‖ = 1 := norm_canonPurif q init.2
  have him : (inner ℂ ψp ψq).im = 0 := inner_canonPurif_im p q init.2
  have hre : 0 ≤ (inner ℂ ψp ψq).re := inner_canonPurif_re_nonneg p q init.2
  obtain ⟨Up, hUp⟩ := exists_unitary_map_unit (ket init) ψp (norm_ket init) hψp
  let R := planarRotation ψp ψq hψp hψq him hre
  let Uq := Up.trans R
  have hUp_purif : IsPurifiedOracle p init Up :=
    isPurifiedOracle_iff.mpr ⟨fun _ ↦ ket init.2, fun _ ↦ norm_ket init.2, hUp⟩
  have hUq_purif : IsPurifiedOracle q init Uq := by
    rw [isPurifiedOracle_iff]
    refine ⟨fun _ ↦ ket init.2, fun _ ↦ norm_ket init.2, ?_⟩
    simp only [Uq, R, LinearIsometryEquiv.trans_apply, hUp, planarRotation_apply_left]
    rfl
  have hdiff : ∀ φ : EuclideanSpace ℂ (ι × G),
      ‖Uq φ - Up φ‖ ≤ (Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist p q) * ‖φ‖ := by
    intro φ
    calc ‖Uq φ - Up φ‖
        = ‖R (Up φ) - Up φ‖ := rfl
      _ ≤ ‖ψp - ψq‖ * ‖Up φ‖ := norm_planarRotation_sub_le ψp ψq hψp hψq him hre (Up φ)
      _ = (Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist p q) * ‖φ‖ := by
          rw [norm_canonPurif_sub p q init.2, Up.norm_map]
  have habs := C.abs_acceptProb_sub_le acc
    (mul_nonneg (Real.sqrt_nonneg 2) (Cslib.Probability.PMF.hellingerDist_nonneg p q)) hdiff
  have hgap : (1 / 3 : ℝ) ≤ |C.acceptProb acc Uq - C.acceptProb acc Up| := by
    have h1 := hp Up hUp_purif
    have h2 := hq Uq hUq_purif
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hcomb : (1 / 3 : ℝ) ≤
      (C.queries : ℝ) * (Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist p q) :=
    hgap.trans habs
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Two-Point Distributions and Mean-to-$\ell_1$ Lower Bound -/

/-- Universal mean-to-`ℓ_1` lower bound on `{0, ..., n}` (`n ≥ 1`):
`2 * |μ(D) - μ(D')| ≤ n * ‖D - D'‖_1`. -/
theorem two_mul_abs_distMean_sub_le {n : ℕ} (D D' : PMF (Fin (n + 1))) :
    2 * |distMean D - distMean D'| ≤ (n : ℝ) * l1Dist D D' := by
  have hsum : distMean D - distMean D' =
      ∑ j : Fin (n + 1), ((j : ℝ) - (n : ℝ) / 2) * ((D j).toReal - (D' j).toReal) := by
    have h1 : ∑ j : Fin (n + 1), ((D j).toReal - (D' j).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal D,
        Cslib.Probability.PMF.sum_toReal D', sub_self]
    have h2 : ∑ j : Fin (n + 1), ((j : ℝ) - (n : ℝ) / 2) * ((D j).toReal - (D' j).toReal) =
        (∑ j : Fin (n + 1), (j : ℝ) * (D j).toReal - ∑ j : Fin (n + 1), (j : ℝ) * (D' j).toReal) -
          ((n : ℝ) / 2) * ∑ j : Fin (n + 1), ((D j).toReal - (D' j).toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1, mul_zero, sub_zero, distMean_eq, distMean_eq]
  have hle : |distMean D - distMean D'| ≤ ((n : ℝ) / 2) * l1Dist D D' := by
    rw [hsum, l1Dist_eq, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have hbound : |(j : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 2 := by
      rw [abs_le]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  linarith

/-- Two-point distribution on `Fin (n + 1)` (`1 ≤ n`) supported on `0` (mass `p0`) and `n`
(mass `1 - p0`). -/
noncomputable def twoPointDist {n : ℕ} (hn : 1 ≤ n) (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    PMF (Fin (n + 1)) :=
  pmfOfWeights (fun j : Fin (n + 1) ↦
    if j.1 = 0 then p0 else if j.1 = n then 1 - p0 else 0)
    (fun j ↦ by split_ifs <;> linarith)
    (by
      have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsum : ∑ j : Fin (n + 1), (if j.1 = 0 then p0 else if j.1 = n then 1 - p0 else 0) =
          ∑ j ∈ ({⟨0, by omega⟩, ⟨n, by omega⟩} : Finset (Fin (n + 1))),
            (if j.1 = 0 then p0 else if j.1 = n then 1 - p0 else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have h0' : j.1 ≠ 0 := fun h ↦ hj (by
          have : j = ⟨0, by omega⟩ := Fin.ext h
          simp [this])
        have hn' : j.1 ≠ n := fun h ↦ hj (by
          have : j = ⟨n, by omega⟩ := Fin.ext h
          simp [this])
        simp [h0', hn']
      rw [hsum, Finset.sum_pair hne]
      have hn0 : n ≠ 0 := by omega
      simp [hn0])

/-- Pointwise mass of `twoPointDist`. -/
theorem twoPointDist_apply_toReal {n : ℕ} (hn : 1 ≤ n) (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1)
    (j : Fin (n + 1)) :
    (twoPointDist hn p0 h0 h1 j).toReal =
      if j.1 = 0 then p0 else if j.1 = n then 1 - p0 else 0 := by
  exact pmfOfWeights_toReal _ _ j

/-- Mean of `twoPointDist hn p0` is `(1 - p0) * n`. -/
theorem distMean_twoPointDist {n : ℕ} (hn : 1 ≤ n) (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    distMean (twoPointDist hn p0 h0 h1) = (1 - p0) * (n : ℝ) := by
  rw [distMean_eq]
  simp_rw [twoPointDist_apply_toReal]
  rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (n + 1))]
  · have hn0 : n ≠ 0 := by omega
    simp [hn0]; ring
  · intro j _ hj
    have hjn : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · simp [hj0, hjn]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `ℓ_1` distance between two `twoPointDist`s is `2 * |a - b|`. -/
theorem l1Dist_twoPointDist {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    l1Dist (twoPointDist hn a ha0 ha1) (twoPointDist hn b hb0 hb1) = 2 * |a - b| := by
  rw [l1Dist_eq]
  simp_rw [twoPointDist_apply_toReal]
  have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsum : ∑ j : Fin (n + 1),
        |(if j.1 = 0 then a else if j.1 = n then 1 - a else 0) -
          (if j.1 = 0 then b else if j.1 = n then 1 - b else 0)| =
      ∑ j ∈ ({⟨0, by omega⟩, ⟨n, by omega⟩} : Finset (Fin (n + 1))),
        |(if j.1 = 0 then a else if j.1 = n then 1 - a else 0) -
          (if j.1 = 0 then b else if j.1 = n then 1 - b else 0)| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0' : j.1 ≠ 0 := fun h ↦ hj (by
      have : j = ⟨0, by omega⟩ := Fin.ext h
      simp [this])
    have hn' : j.1 ≠ n := fun h ↦ hj (by
      have : j = ⟨n, by omega⟩ := Fin.ext h
      simp [this])
    simp [h0', hn']
  rw [hsum, Finset.sum_pair hne]
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ite_true, ite_false]
  rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
  ring

/-- Hellinger distance bound between two `twoPointDist`s bounded away from `0` and `1`:
if `c ≤ a, b ≤ 1 - c` with `0 < c`, then
`d_H(twoPointDist a, twoPointDist b) ≤ |a - b| / (2 √c)`. -/
theorem hellingerDist_twoPointDist_le {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (hc : 0 < c) (ha0 : c ≤ a) (ha1 : a ≤ 1 - c) (hb0 : c ≤ b) (hb1 : b ≤ 1 - c) :
    Cslib.Probability.PMF.hellingerDist
        (twoPointDist hn a (by linarith) (by linarith))
        (twoPointDist hn b (by linarith) (by linarith)) ≤
      |a - b| / (2 * Real.sqrt c) := by
  have hsqrt_diff : ∀ x y : ℝ, c ≤ x → c ≤ y →
      (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) ^ 2 / (4 * c) := by
    intro x y hx hy
    have hsum_pos : 2 * Real.sqrt c ≤ Real.sqrt x + Real.sqrt y := by
      have h1 : Real.sqrt c ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      have h2 : Real.sqrt c ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
      linarith
    have hsum_gt : 0 < Real.sqrt x + Real.sqrt y := lt_of_lt_of_le (by positivity) hsum_pos
    have hprod : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    have hsq_eq : (Real.sqrt x - Real.sqrt y) ^ 2 * (Real.sqrt x + Real.sqrt y) ^ 2 =
        (x - y) ^ 2 := by
      rw [← mul_pow, hprod]
    have hden_ge : 4 * c ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
      have hsq_c : (2 * Real.sqrt c) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_pos 2
      rw [mul_pow, Real.sq_sqrt hc.le] at hsq_c
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)]
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hsq : Cslib.Probability.PMF.hellingerDist
        (twoPointDist hn a (by linarith) (by linarith))
        (twoPointDist hn b (by linarith) (by linarith)) ^ 2 ≤
      (|a - b| / (2 * Real.sqrt c)) ^ 2 := by
    rw [Cslib.Probability.PMF.hellingerDist_sq, Cslib.Probability.PMF.hellingerSq_eq_sum]
    simp_rw [twoPointDist_apply_toReal]
    have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : ∑ j : Fin (n + 1),
          (Real.sqrt (if j.1 = 0 then a else if j.1 = n then 1 - a else 0) -
            Real.sqrt (if j.1 = 0 then b else if j.1 = n then 1 - b else 0)) ^ 2 =
        ∑ j ∈ ({⟨0, by omega⟩, ⟨n, by omega⟩} : Finset (Fin (n + 1))),
          (Real.sqrt (if j.1 = 0 then a else if j.1 = n then 1 - a else 0) -
            Real.sqrt (if j.1 = 0 then b else if j.1 = n then 1 - b else 0)) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have h0' : j.1 ≠ 0 := fun h ↦ hj (by
        have : j = ⟨0, by omega⟩ := Fin.ext h
        simp [this])
      have hn' : j.1 ≠ n := fun h ↦ hj (by
        have : j = ⟨n, by omega⟩ := Fin.ext h
        simp [this])
      simp [h0', hn']
    rw [hsum, Finset.sum_pair hne]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ite_true, ite_false]
    have h1 := hsqrt_diff a b ha0 hb0
    have h2 := hsqrt_diff (1 - a) (1 - b) (by linarith) (by linarith)
    rw [show (1 - a) - (1 - b) = -(a - b) by ring, neg_sq] at h2
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hc.le]
    linarith
  nlinarith [Cslib.Probability.PMF.hellingerDist_nonneg
      (twoPointDist hn a (by linarith) (by linarith))
      (twoPointDist hn b (by linarith) (by linarith)),
    div_nonneg (abs_nonneg (a - b)) (show (0 : ℝ) ≤ 2 * Real.sqrt c by positivity)]

/-! ### Theorem 3.4: Query Lower Bound in the Quantum Query Access Model -/

/-- Canonical slice state `∑ j, √(D j) |j, j⟩` on `Fin (n + 1) × Fin (n + 1)`. -/
private noncomputable def sliceState {n : ℕ} (D : PMF (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) :=
  ∑ j : Fin (n + 1), ((Real.sqrt (D j).toReal : ℝ) : ℂ) • prodState (ket j) (ket j)

private theorem sliceState_ofLp {n : ℕ} (D : PMF (Fin (n + 1))) (j g : Fin (n + 1)) :
    (sliceState D).ofLp (j, g) = if g = j then ((Real.sqrt (D j).toReal : ℝ) : ℂ) else 0 := by
  simp only [sliceState, ofLp_sum]
  rw [Finset.sum_eq_single j]
  · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
    by_cases hg : g = j <;> simp [hg]
  · intro k _ hkj; simp [prodState_apply, ket_apply, hkj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem norm_sliceState {n : ℕ} (D : PMF (Fin (n + 1))) : ‖sliceState D‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : Fin (n + 1) × Fin (n + 1), ‖(sliceState D).ofLp p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : Fin (n + 1), ∑ g : Fin (n + 1), ‖(sliceState D).ofLp (j, g)‖ ^ 2
        = ∑ j : Fin (n + 1), (D j).toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · rw [sliceState_ofLp]; simp [Real.sq_sqrt ENNReal.toReal_nonneg]
          · intro g _ hg; rw [sliceState_ofLp]; simp [hg]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := Cslib.Probability.PMF.sum_toReal D
  rw [hsum, Real.sqrt_one]

private theorem inner_sliceState_im {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    (inner ℂ (sliceState D₁) (sliceState D₂)).im = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ p : Fin (n + 1) × Fin (n + 1),
    (sliceState D₂).ofLp p * star ((sliceState D₁).ofLp p)).im = 0
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro ⟨j, g⟩ _
  rw [sliceState_ofLp, sliceState_ofLp]
  by_cases hg : g = j <;> simp [hg]

private theorem inner_sliceState_re_nonneg {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    0 ≤ (inner ℂ (sliceState D₁) (sliceState D₂)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change 0 ≤ (∑ p : Fin (n + 1) × Fin (n + 1),
    (sliceState D₂).ofLp p * star ((sliceState D₁).ofLp p)).re
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro ⟨j, g⟩ _
  rw [sliceState_ofLp, sliceState_ofLp]
  by_cases hg : g = j
  · simp only [hg, ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simp [hg]

private theorem norm_sliceState_sub {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    ‖sliceState D₁ - sliceState D₂‖ =
      Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist D₁ D₂ := by
  have hsq : ‖sliceState D₁ - sliceState D₂‖ ^ 2 =
      (Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist D₁ D₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Cslib.Probability.PMF.hellingerDist_sq,
      Cslib.Probability.PMF.hellingerSq_eq_sum]
    have hlhs : ∑ j : Fin (n + 1), ∑ g : Fin (n + 1),
          ‖(sliceState D₁ - sliceState D₂).ofLp (j, g)‖ ^ 2 =
        ∑ j : Fin (n + 1), (Real.sqrt (D₁ j).toReal - Real.sqrt (D₂ j).toReal) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · change ‖(sliceState D₁).ofLp (j, j) - (sliceState D₂).ofLp (j, j)‖ ^ 2 = _
        rw [sliceState_ofLp, sliceState_ofLp]
        simp only [ite_true, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro g _ hg
        change ‖(sliceState D₁).ofLp (j, g) - (sliceState D₂).ofLp (j, g)‖ ^ 2 = 0
        rw [sliceState_ofLp, sliceState_ofLp]; simp [hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]; ring
  nlinarith [norm_nonneg (sliceState D₁ - sliceState D₂),
    mul_nonneg (Real.sqrt_nonneg 2) (Cslib.Probability.PMF.hellingerDist_nonneg D₁ D₂)]

/-- **Theorem 3.4 (Lower bound of Oracle A)** of `arXiv:2608.00741`:
for any `m ≥ 2`, `n ≥ 1`, `γ ∈ (0, 1)`, and `ε ∈ (0, (1 - γ) / 8]`, any quantum query-access
tester for `γ`-similar means with proximity parameter `ε` requires at least
`√(1 - γ) / (6 √2 * ε)` queries to `O_A`. -/
theorem query_access_lower_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ (1 - γ) / 8)
    {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × Fin (n + 1)) W)
    (acc : Finset ((Fin m × Fin (n + 1) × Fin (n + 1)) × OracleMode × W))
    (htest : IsQuantumQueryTester γ ε (0 : Fin (n + 1)) C acc) :
    Real.sqrt (1 - γ) / (6 * Real.sqrt 2 * ε) ≤ (C.queries : ℝ) := by
  classical
  let D₁ : PMF (Fin (n + 1)) := twoPointDist hn ((1 + γ) / 2) (by linarith) (by linarith)
  let D₂ : PMF (Fin (n + 1)) := twoPointDist hn ((1 + γ) / 2 + 2 * ε) (by linarith) (by linarith)
  let D₃ : PMF (Fin (n + 1)) := twoPointDist hn ((1 - γ) / 2) (by linarith) (by linarith)
  let 𝒟_yes : Fin m → PMF (Fin (n + 1)) := fun i ↦ if i.1 < m / 2 then D₁ else D₃
  let 𝒟_no : Fin m → PMF (Fin (n + 1)) := fun i ↦ if i.1 < m / 2 then D₂ else D₃
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hyes_sim : HasSimilarMeans γ 𝒟_yes := by
    rw [hasSimilarMeans_iff_diff_le]
    intro i j
    have hD1 : distMean D₁ = ((1 - γ) / 2) * (n : ℝ) := by
      simp only [D₁, distMean_twoPointDist]; ring
    have hD3 : distMean D₃ = ((1 + γ) / 2) * (n : ℝ) := by
      simp only [D₃, distMean_twoPointDist]; ring
    simp only [𝒟_yes]
    split_ifs <;> simp only [hD1, hD3] <;> nlinarith
  have hno_far : IsFarFromSimilarMeans γ ε 𝒟_no := by
    rw [isFarFromSimilarMeans_iff]
    intro 𝒟' h𝒟'
    have hdiff_sim := hasSimilarMeans_iff_diff_le.mp h𝒟'
    have hD2 : distMean D₂ = ((1 - γ) / 2 - 2 * ε) * (n : ℝ) := by
      simp only [D₂, distMean_twoPointDist]; ring
    have hD3 : distMean D₃ = ((1 + γ) / 2) * (n : ℝ) := by
      simp only [D₃, distMean_twoPointDist]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let k : ℕ := m / 2
    have hpair : ∀ j : Fin k,
        4 * ε ≤ l1Dist (𝒟_no ⟨j.1, by omega⟩) (𝒟' ⟨j.1, by omega⟩) +
          l1Dist (𝒟_no ⟨k + j.1, by omega⟩) (𝒟' ⟨k + j.1, by omega⟩) := by
      intro j
      have h1 : 𝒟_no ⟨j.1, by omega⟩ = D₂ := by simp [𝒟_no, k, j.2]
      have h2 : 𝒟_no ⟨k + j.1, by omega⟩ = D₃ := by
        have : ¬ (k + j.1 < m / 2) := by omega
        simp [𝒟_no, this]
      rw [h1, h2]
      have hsim := hdiff_sim ⟨k + j.1, by omega⟩ ⟨j.1, by omega⟩
      have htri : 2 * ε * (n : ℝ) ≤
          |distMean D₂ - distMean (𝒟' ⟨j.1, by omega⟩)| +
            |distMean D₃ - distMean (𝒟' ⟨k + j.1, by omega⟩)| := by
        have hgap : (distMean D₃ - distMean (𝒟' ⟨k + j.1, by omega⟩)) +
            (distMean (𝒟' ⟨j.1, by omega⟩) - distMean D₂) ≥ 2 * ε * (n : ℝ) := by
          rw [hD2, hD3]; linarith
        have ha := le_abs_self (distMean D₃ - distMean (𝒟' ⟨k + j.1, by omega⟩))
        have hb := neg_le_abs (distMean D₂ - distMean (𝒟' ⟨j.1, by omega⟩))
        linarith
      have hb1 := two_mul_abs_distMean_sub_le D₂ (𝒟' ⟨j.1, by omega⟩)
      have hb2 := two_mul_abs_distMean_sub_le D₃ (𝒟' ⟨k + j.1, by omega⟩)
      nlinarith
    let S₁ : Finset (Fin m) := Finset.univ.image fun j : Fin k ↦ (⟨j.1, by omega⟩ : Fin m)
    let S₂ : Finset (Fin m) := Finset.univ.image fun j : Fin k ↦ (⟨k + j.1, by omega⟩ : Fin m)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, hEq⟩
      have hv : k + j₂.1 = j₁.1 := congrArg Fin.val hEq
      omega
    have hsum_le : ∑ j : Fin k,
          (l1Dist (𝒟_no ⟨j.1, by omega⟩) (𝒟' ⟨j.1, by omega⟩) +
            l1Dist (𝒟_no ⟨k + j.1, by omega⟩) (𝒟' ⟨k + j.1, by omega⟩)) ≤
        ∑ i : Fin m, l1Dist (𝒟_no i) (𝒟' i) := by
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ j : Fin k, l1Dist (𝒟_no ⟨j.1, by omega⟩) (𝒟' ⟨j.1, by omega⟩) =
          ∑ i ∈ S₁, l1Dist (𝒟_no i) (𝒟' i) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        have hv : a.1 = b.1 := congrArg (Fin.val : Fin m → ℕ) hab
        exact Fin.ext hv
      have hs2 : ∑ j : Fin k, l1Dist (𝒟_no ⟨k + j.1, by omega⟩) (𝒟' ⟨k + j.1, by omega⟩) =
          ∑ i ∈ S₂, l1Dist (𝒟_no i) (𝒟' i) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        have hv : k + a.1 = k + b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
      rw [hs1, hs2, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ l1Dist_nonneg _ _
    have hsum_ge : (k : ℝ) * (4 * ε) ≤ ∑ i : Fin m, l1Dist (𝒟_no i) (𝒟' i) := by
      have h1 : (k : ℝ) * (4 * ε) = ∑ _j : Fin k, (4 * ε) := by simp
      rw [h1]
      exact (Finset.sum_le_sum fun j _ ↦ hpair j).trans hsum_le
    have h3k : (m : ℝ) ≤ 3 * (k : ℝ) := by
      have : m ≤ 3 * k := by omega
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [gt_iff_lt, one_div, inv_mul_eq_div, lt_div_iff₀ hm_pos]
    nlinarith
  -- Construct coupled quantum query access oracles `O_yes` and `O_no`
  obtain ⟨U₁, hU₁⟩ := exists_unitary_map_unit (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1))))
    (sliceState D₁) (norm_ket _) (norm_sliceState D₁)
  obtain ⟨U₃, hU₃⟩ := exists_unitary_map_unit (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1))))
    (sliceState D₃) (norm_ket _) (norm_sliceState D₃)
  let R := planarRotation (sliceState D₁) (sliceState D₂)
    (norm_sliceState D₁) (norm_sliceState D₂)
    (inner_sliceState_im D₁ D₂) (inner_sliceState_re_nonneg D₁ D₂)
  let U₂ := U₁.trans R
  have hU₂ : U₂ (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1)))) = sliceState D₂ := by
    simp only [U₂, R, LinearIsometryEquiv.trans_apply, hU₁, planarRotation_apply_left]
  let f_yes : Fin m → (EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1))) :=
    fun i ↦ if i.1 < m / 2 then U₁ else U₃
  let f_no : Fin m → (EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1))) :=
    fun i ↦ if i.1 < m / 2 then U₂ else U₃
  let O_yes := ctrlUnitary f_yes
  let O_no := ctrlUnitary f_no
  have hket_orth : ∀ (i : Fin m) (j l : Fin (n + 1)), j ≠ l →
      inner ℂ (ket j : EuclideanSpace ℂ (Fin (n + 1))) (ket l) = 0 := fun _ j l hjl ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ k : Fin (n + 1), (ket l).ofLp k * star ((ket j).ofLp k) = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = l
    · subst hk; simp [ket_apply, hjl.symm]
    · simp [ket_apply, hk]
  have hO_yes : IsQuantumQueryAccess 𝒟_yes (0 : Fin (n + 1)) O_yes := by
    rw [isQuantumQueryAccess_iff]
    refine ⟨fun _ j ↦ ket j, fun _ j ↦ norm_ket j, hket_orth, fun i ↦ ?_⟩
    rw [← prodState_ket, ctrlUnitary_prodState_ket]
    have hslice_eq :
        f_yes i (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1)))) = sliceState (𝒟_yes i) := by
      simp only [f_yes, 𝒟_yes]; split_ifs <;> [exact hU₁; exact hU₃]
    rw [hslice_eq]
    ext ⟨i', j', g⟩
    simp only [sliceState, prodState_apply, ofLp_sum, ofLp_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hO_no : IsQuantumQueryAccess 𝒟_no (0 : Fin (n + 1)) O_no := by
    rw [isQuantumQueryAccess_iff]
    refine ⟨fun _ j ↦ ket j, fun _ j ↦ norm_ket j, hket_orth, fun i ↦ ?_⟩
    rw [← prodState_ket, ctrlUnitary_prodState_ket]
    have hslice_eq :
        f_no i (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1)))) = sliceState (𝒟_no i) := by
      simp only [f_no, 𝒟_no]; split_ifs <;> [exact hU₂; exact hU₃]
    rw [hslice_eq]
    ext ⟨i', j', g⟩
    simp only [sliceState, prodState_apply, ofLp_sum, ofLp_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  set η : ℝ := Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist D₁ D₂
  have hη : 0 ≤ η :=
    mul_nonneg (Real.sqrt_nonneg 2) (Cslib.Probability.PMF.hellingerDist_nonneg _ _)
  have hO_diff : ∀ Φ : EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)),
      ‖O_no Φ - O_yes Φ‖ ≤ η * ‖Φ‖ := by
    intro Φ
    have hsq : ‖O_no Φ - O_yes Φ‖ ^ 2 ≤ (η * ‖Φ‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hLHS : ∑ p : Fin (n + 1) × Fin (n + 1), ‖(O_no Φ - O_yes Φ).ofLp (i, p)‖ ^ 2 =
          ‖f_no i (condState i Φ) - f_yes i (condState i Φ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcoord : (O_no Φ - O_yes Φ).ofLp (i, p) =
            (f_no i (condState i Φ) - f_yes i (condState i Φ)).ofLp p := by
          rw [← condState_apply, map_sub, condState_ctrlUnitary, condState_ctrlUnitary]
        rw [hcoord]
      have hRHS : ∑ p : Fin (n + 1) × Fin (n + 1), ‖Φ.ofLp (i, p)‖ ^ 2 = ‖condState i Φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [condState_apply]
      rw [hLHS, hRHS]
      by_cases hi : i.1 < m / 2
      · simp only [f_no, f_yes, hi, ite_true]
        have hstep : ‖U₂ (condState i Φ) - U₁ (condState i Φ)‖ ≤ η * ‖condState i Φ‖ := by
          calc ‖U₂ (condState i Φ) - U₁ (condState i Φ)‖
              = ‖R (U₁ (condState i Φ)) - U₁ (condState i Φ)‖ := rfl
            _ ≤ ‖sliceState D₁ - sliceState D₂‖ * ‖U₁ (condState i Φ)‖ :=
                norm_planarRotation_sub_le _ _ _ _ _ _ _
            _ = η * ‖condState i Φ‖ := by rw [norm_sliceState_sub, U₁.norm_map]
        have hsq' := mul_self_le_mul_self (norm_nonneg _) hstep
        simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hsq'
      · simp only [f_no, f_yes, hi, ite_false, sub_self, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg η) (sq_nonneg _)
    nlinarith [norm_nonneg (O_no Φ - O_yes Φ), mul_nonneg hη (norm_nonneg Φ)]
  have habs := C.abs_acceptProb_sub_le acc hη hO_diff
  have hgap : (1 / 3 : ℝ) ≤ (C.queries : ℝ) * η := by
    have h1 := (isQuantumQueryTester_iff.mp htest).1 𝒟_yes O_yes hO_yes hyes_sim
    have h2 := (isQuantumQueryTester_iff.mp htest).2 𝒟_no O_no hO_no hno_far
    have : (1 / 3 : ℝ) ≤ |C.acceptProb acc O_no - C.acceptProb acc O_yes| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    exact this.trans habs
  have hdH : Cslib.Probability.PMF.hellingerDist D₁ D₂ ≤ 2 * ε / Real.sqrt (1 - γ) := by
    have hbound := hellingerDist_twoPointDist_le hn
      (c := (1 - γ) / 4) (by linarith)
      (a := (1 + γ) / 2) (b := (1 + γ) / 2 + 2 * ε)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hdiff : |(1 + γ) / 2 - ((1 + γ) / 2 + 2 * ε)| = 2 * ε := by
      rw [show (1 + γ) / 2 - ((1 + γ) / 2 + 2 * ε) = -(2 * ε) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hsqrt4 : 2 * Real.sqrt ((1 - γ) / 4) = Real.sqrt (1 - γ) := by
      rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rwa [hdiff, hsqrt4] at hbound
  have hη_le : η ≤ 2 * Real.sqrt 2 * ε / Real.sqrt (1 - γ) := by
    calc η = Real.sqrt 2 * Cslib.Probability.PMF.hellingerDist D₁ D₂ := rfl
      _ ≤ Real.sqrt 2 * (2 * ε / Real.sqrt (1 - γ)) := by gcongr
      _ = 2 * Real.sqrt 2 * ε / Real.sqrt (1 - γ) := by ring
  have hcomb : (1 / 3 : ℝ) ≤ (C.queries : ℝ) * (2 * Real.sqrt 2 * ε / Real.sqrt (1 - γ)) :=
    hgap.trans (mul_le_mul_of_nonneg_left hη_le (Nat.cast_nonneg _))
  have hsqrt1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hcomb hsqrt1γ.le
  have hsimp : (C.queries : ℝ) * (2 * Real.sqrt 2 * ε / Real.sqrt (1 - γ)) * Real.sqrt (1 - γ) =
      (C.queries : ℝ) * (2 * Real.sqrt 2 * ε) := by field_simp
  rw [hsimp] at hmul
  linarith

/-- Uniform `γ`-independent corollary of **Theorem 3.4** for `γ ∈ (0, 1/2]`:
`1 / (12 * ε) ≤ C.queries` for all `m ≥ 2`, `n ≥ 1`, `ε ∈ (0, 1 / 16]`. -/
theorem query_access_lower_bound_uniform {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × Fin (n + 1)) W)
    (acc : Finset ((Fin m × Fin (n + 1) × Fin (n + 1)) × OracleMode × W))
    (htest : IsQuantumQueryTester γ ε (0 : Fin (n + 1)) C acc) :
    1 / (12 * ε) ≤ (C.queries : ℝ) := by
  have hlb := query_access_lower_bound hm hn hγ0 (by linarith) hε0 (by linarith) C acc htest
  have h12 : 1 / (12 * ε) ≤ Real.sqrt (1 - γ) / (6 * Real.sqrt 2 * ε) := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hge : 1 / Real.sqrt 2 ≤ Real.sqrt (1 - γ) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
      have h2 : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - γ) := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ 12 * ε * Real.sqrt 2 by positivity)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hL : 12 * ε * Real.sqrt 2 * (1 / Real.sqrt 2) = 12 * ε := by field_simp
    have hR : 12 * ε * Real.sqrt 2 * Real.sqrt (1 - γ) =
        2 * (6 * Real.sqrt 2 * ε * Real.sqrt (1 - γ)) := by ring
    nlinarith
  exact h12.trans hlb

/-! ### Formalization Note Witness for Source Proof of Theorem 3.4 -/

/-- Witness for `## Formalization Notes`: the literal pair `(D_2, D_3)` in the source proof of
Theorem 3.4 (`main.tex:493–498`), where `D_2(0) = 1/2 + ε`, `D_2(n) = 1/2 - ε` and
`D_3(0) = 1/2 - γ`, `D_3(n) = 1/2 + γ`, lies at average `ℓ_1` distance `ε` (not `> ε` and not
`≥ 2ε`) from the `γ`-similar-means pair `(D_1, D_3)`, hence is NOT strictly `ε`-far from
`γ`-similar means. -/
theorem source_query_lower_bound_pair_not_far {n : ℕ} (hn : 1 ≤ n)
    {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let D₂ : PMF (Fin (n + 1)) := twoPointDist hn (1 / 2 + ε) (by linarith) (by linarith)
    let D₃ : PMF (Fin (n + 1)) := twoPointDist hn (1 / 2 - γ) (by linarith) (by linarith)
    ¬ IsFarFromSimilarMeans γ ε ![D₂, D₃] := by
  intro D₂ D₃ hfar
  let D₁ : PMF (Fin (n + 1)) := twoPointDist hn (1 / 2) (by norm_num) (by norm_num)
  have hsim : HasSimilarMeans γ ![D₁, D₃] := by
    rw [hasSimilarMeans_iff_diff_le]
    intro i j
    have h1 : distMean D₁ = (1 / 2) * (n : ℝ) := by simp only [D₁, distMean_twoPointDist]; ring
    have h3 : distMean D₃ = (1 / 2 + γ) * (n : ℝ) := by simp only [D₃, distMean_twoPointDist]; ring
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h3] <;>
      nlinarith
  have hgt := (isFarFromSimilarMeans_iff.mp hfar) ![D₁, D₃] hsim
  have hsum : (1 / (2 : ℝ)) * ∑ i : Fin 2, l1Dist (![D₂, D₃] i) (![D₁, D₃] i) = ε := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, l1Dist_self, add_zero, D₂, D₁,
      l1Dist_twoPointDist hn]
    rw [show (1 / 2 + ε) - 1 / 2 = ε by ring, abs_of_pos hε0]
    ring
  have h2 : (((Nat.succ 0).succ : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2, hsum] at hgt
  linarith

end Papers.arxiv_2608_00741
