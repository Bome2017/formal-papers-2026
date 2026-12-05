module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.AbacusCoordinates
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Core Coordinates, Rotation Invariance, and the Ten-Core Numerator

Formalization of Sections 2.2, 2.3, and 2.4 of `arXiv:2610.28186`:

- Bijection between the affine lattice $\mathcal{A}$ and five-cores of size $\equiv 4 \pmod 5$,
  the size identity $|\kappa(c(a))| = 5 Q(a) - 1$, and the integer crank formula
  $\mathrm{cc}(\mu) = L(a)$.
- Local finiteness of $Q$ on $\mathcal{A}$, the coordinate bound
  $|a_i - 1/5| \le 2 \sqrt{Q(a) / 5}$, and explicit finite coordinate boxes `latticeABox`.
- Cyclic rotation invariance of $Q$, edge signs, and BG weights $\Phi_a$, $\Theta_a$, together
  with the lattice-sum identities $\Psi = \widetilde\Psi$ and $\Omega = D^{10} \Psi$.
- Ten-core characterization via two-core five-quotients, ten-runner charge formulas for
  five-runner charges and BG-rank, invariance of BG-rank and integer five-core crank under
  passage to the ten-core, and the ten-core generating series identity for $\Omega$.

## Main declarations

- `sum_chargeOfA`, `chargeOfA_aOfCharge`, `sum_aOfCharge`, `aOfCharge_chargeOfA`,
  `fiveCore_size_polynomial_identity`: affine charge bijection on $\mathcal{A}$.
- `FiveCoreMod4`, `fiveCoreMod4EquivLatticeA`, `card_fiveCore_of_latticeA`,
  `fiveCoreCrank_eq_linL`: bijection with five-cores of size $4 \pmod 5$ and integer crank.
- `two_mul_quadQ_eq_sum_sq`, `one_le_quadQ`, `coordinate_bound_sq`, `coordinate_bound`,
  `latticeABox`, `latticeASlice`: local finiteness and quadratic bounds.
- `quadQ_rotRho`, `linL_rotRho`, `sigmaCharge_chargeOfA_eq_edgeSign`, `negSignCount_mem`,
  `negSignCount_rotRho`, `thetaOfA_rotRho`, `betaCharge_chargeOfA`, `phiOfA`, `phiOfA_rotRho`,
  `phiOfA_eq_three_weights`, `phiOfA_eq_thetaOfA_mul_eulerDInvUQ`: rotation invariance.
- `latticeSeries`, `latticePsi`, `latticeOmega`, `latticePsi_eq_jointSeries`,
  `latticeOmega_eq_tenCoreSeries`, `isNonnegUZQ_tenCoreSeries`: lattice sums and positivity.
- `isCore_ten_iff_fiveQuotient_isCore_two`, `paperCharge_five_eq_sum_ten`,
  `two_mul_bgRank_eq_sum_ten_charges`, `bgRank_eq_sum_ten_charges`,
  `bgRank_eq_bgRank_tenCore`, `fiveCoreCrank_eq_fiveCoreCrank_tenCore`,
  `tenCoreSeries_eq_tenCore_sum`: ten-core numerator characterization.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`),
  Sections 2.2–2.4: Equations `eq:charge-map`, `eq:inverse`, `eq:size-Q`, `eq:integer-crank`,
  `eq:Phi-Psi`, `eq:Psi-enumerates`, `eq:Q-finite`, `eq:coordinate-bound`, `eq:rotation-QL`,
  `eq:edge-signs`, `eq:rotation-Phi`, `eq:three-weights`, `eq:Phi-numerator`, `eq:Theta-Omega`,
  and Proposition `prop:ten-core` (`eq:ten-core-numerator`, `eq:ten-five-charges`, `eq:ten-bg`).
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Affine charge bijection and five-cores of size $4 \pmod 5$ -/

/-- The affine charge vector `chargeOfA a` always has zero sum. -/
theorem sum_chargeOfA (a : Fin 5 → ℤ) : ∑ r : Fin 5, chargeOfA a r = 0 := by
  simp [Fin.sum_univ_five]; ring

/-- For zero-sum five-runner charges, divisibility of $4c_0 + 3c_1 + 2c_2 + c_3 - 1$ by $5$ is
equivalent to $5 \mid \sum_{r=0}^4 r c_r + 1$. -/
theorem charge_mod_five_iff {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0) :
    (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) % 5 = 0 ↔
      (5 : ℤ) ∣ (∑ r : Fin 5, (r.1 : ℤ) * c r) + 1 := by
  rw [Fin.sum_univ_five] at hc ⊢
  have hrel : 4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1 =
      -((0 : ℤ) * c 0 + 1 * c 1 + 2 * c 2 + 3 * c 3 + 4 * c 4 + 1) := by linarith
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two, Nat.cast_ofNat]
  rw [show ((3 : Fin 5).1 : ℤ) = 3 by rfl, show ((4 : Fin 5).1 : ℤ) = 4 by rfl, hrel]; omega

/-- The inverse map `aOfCharge` is a right inverse to `chargeOfA` on zero-sum charges of size
class $4 \pmod 5$. -/
theorem chargeOfA_aOfCharge {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0)
    (hmod : (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) % 5 = 0) :
    chargeOfA (aOfCharge c) = c := by
  rw [Fin.sum_univ_five] at hc
  set a4 : ℤ := (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) / 5
  have ha4 : 5 * a4 = 4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1 := by omega
  ext r; fin_cases r <;> simp only [chargeOfA_def, aOfCharge_def, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith

/-- On zero-sum charges of size class $4 \pmod 5$, the entries of `aOfCharge c` sum to $1$. -/
theorem sum_aOfCharge {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0)
    (hmod : (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) % 5 = 0) :
    ∑ i : Fin 5, aOfCharge c i = 1 := by
  rw [Fin.sum_univ_five] at hc ⊢
  set a4 : ℤ := (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) / 5
  have ha4 : 5 * a4 = 4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1 := by omega
  simp only [aOfCharge_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

/-- The inverse map `aOfCharge` recovers any point $a \in \mathcal{A}$ from `chargeOfA a`. -/
theorem aOfCharge_chargeOfA (a : LatticeA) : aOfCharge (chargeOfA a.1) = a.1 := by
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum
  have hnum : 4 * chargeOfA a.1 0 + 3 * chargeOfA a.1 1 + 2 * chargeOfA a.1 2 +
      chargeOfA a.1 3 - 1 = 5 * a.1 4 := by
    simp only [chargeOfA_zero, chargeOfA_one, chargeOfA_two, chargeOfA_three]; linarith
  have hdiv : (4 * chargeOfA a.1 0 + 3 * chargeOfA a.1 1 + 2 * chargeOfA a.1 2 +
      chargeOfA a.1 3 - 1) / 5 = a.1 4 := by omega
  rw [aOfCharge_def]; dsimp only; rw [hdiv]
  ext i; fin_cases i <;> simp only [chargeOfA_zero, chargeOfA_one, chargeOfA_two, chargeOfA_four,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

/-- Polynomial identity relating the five-core size formula and $5 Q(a) - 1$ for arbitrary
$a \in \mathbb{Z}^5$. -/
theorem fiveCore_size_polynomial_identity (a : Fin 5 → ℤ) :
    5 * ∑ r : Fin 5, chargeOfA a r ^ 2 + 2 * ∑ r : Fin 5, (r.1 : ℤ) * chargeOfA a r -
        2 * (5 * quadQ a - 1) =
      2 * (5 * a 4 - 1) * (∑ i : Fin 5, a i - 1) := by
  rw [quadQ_eq_sum]
  simp only [Fin.sum_univ_five, chargeOfA_zero, chargeOfA_one, chargeOfA_two,
    chargeOfA_three, chargeOfA_four, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one,
    Fin.val_two, Nat.cast_ofNat]
  rw [show ((3 : Fin 5).1 : ℤ) = 3 by rfl, show ((4 : Fin 5).1 : ℤ) = 4 by rfl]; ring

/-- Five-core Young diagrams whose size is congruent to $4 \pmod 5$. -/
abbrev FiveCoreMod4 : Type :=
  {κ : YoungDiagram // κ.IsCore 5 ∧ κ.card % 5 = 4}

private lemma card_core_five_mod_five_iff {κ : YoungDiagram} (hκ : κ.IsCore 5) :
    κ.card % 5 = 4 ↔
      (4 * paperCharge 5 (by decide) κ 0 + 3 * paperCharge 5 (by decide) κ 1 +
        2 * paperCharge 5 (by decide) κ 2 + paperCharge 5 (by decide) κ 3 - 1) % 5 = 0 := by
  rw [charge_mod_five_iff (sum_paperCharge_eq_zero 5 (by decide) κ)]
  have h2 := two_mul_card_core_eq 5 (by decide) hκ; simp only [Nat.cast_ofNat] at h2
  set S : ℤ := ∑ r : Fin 5, paperCharge 5 (by decide) κ r ^ 2
  set T : ℤ := ∑ r : Fin 5, (r.1 : ℤ) * paperCharge 5 (by decide) κ r
  constructor <;> intro h
  · exact ⟨(2 * (κ.card : ℤ) + 2 - 5 * S) / 10, by omega⟩
  · rcases h with ⟨k, hk⟩; omega

private lemma card_coreChargeEquiv_symm_chargeOfA (a : LatticeA) :
    (((coreChargeEquiv 5 (by decide)).symm ⟨chargeOfA a.1, sum_chargeOfA a.1⟩).1.card : ℤ) =
      5 * quadQ a.1 - 1 := by
  have h2 := two_mul_card_coreChargeEquiv_symm 5 (by decide) ⟨chargeOfA a.1, sum_chargeOfA a.1⟩
  have hid := fiveCore_size_polynomial_identity a.1
  rw [a.2, sub_self, mul_zero] at hid; simp only [Nat.cast_ofNat] at h2; linarith

/-- Bijection between five-cores of size $\equiv 4 \pmod 5$ and the affine lattice
$\mathcal{A}$. -/
noncomputable def fiveCoreMod4EquivLatticeA : FiveCoreMod4 ≃ LatticeA where
  toFun κ :=
    ⟨aOfCharge (paperCharge 5 (by decide) κ.1),
      sum_aOfCharge (sum_paperCharge_eq_zero 5 (by decide) κ.1)
        ((card_core_five_mod_five_iff κ.2.1).mp κ.2.2)⟩
  invFun a :=
    let κ := (coreChargeEquiv 5 (by decide)).symm ⟨chargeOfA a.1, sum_chargeOfA a.1⟩
    ⟨κ.1, κ.2, by
      have hcard : (κ.1.card : ℤ) = 5 * quadQ a.1 - 1 := card_coreChargeEquiv_symm_chargeOfA a
      omega⟩
  left_inv κ := by
    apply Subtype.ext
    have hch := chargeOfA_aOfCharge (sum_paperCharge_eq_zero 5 (by decide) κ.1)
      ((card_core_five_mod_five_iff κ.2.1).mp κ.2.2)
    have hsub :
        (⟨chargeOfA (aOfCharge (paperCharge 5 (by decide) κ.1)),
            sum_chargeOfA (aOfCharge (paperCharge 5 (by decide) κ.1))⟩ : ZeroSumCharge 5) =
          coreChargeEquiv 5 (by decide) ⟨κ.1, κ.2.1⟩ := by
      rw [coreChargeEquiv_apply]; exact Subtype.ext hch
    change ((coreChargeEquiv 5 (by decide)).symm _).1 = κ.1
    rw [hsub, Equiv.symm_apply_apply]
  right_inv a := by
    apply Subtype.ext
    change aOfCharge (paperCharge 5 (by decide)
      ((coreChargeEquiv 5 (by decide)).symm ⟨chargeOfA a.1, sum_chargeOfA a.1⟩).1) = a.1
    rw [paperCharge_coreChargeEquiv_symm]; exact aOfCharge_chargeOfA a

@[simp]
lemma fiveCoreMod4EquivLatticeA_apply_val (κ : FiveCoreMod4) :
    (fiveCoreMod4EquivLatticeA κ).1 = aOfCharge (paperCharge 5 (by decide) κ.1) := by rfl

lemma fiveCoreMod4EquivLatticeA_symm_apply_val (a : LatticeA) :
    (fiveCoreMod4EquivLatticeA.symm a).1 =
      ((coreChargeEquiv 5 (by decide)).symm ⟨chargeOfA a.1, sum_chargeOfA a.1⟩).1 := by rfl

@[simp]
lemma paperCharge_fiveCoreMod4EquivLatticeA_symm (a : LatticeA) :
    paperCharge 5 (by decide) (fiveCoreMod4EquivLatticeA.symm a).1 = chargeOfA a.1 :=
  paperCharge_coreChargeEquiv_symm 5 (by decide) ⟨chargeOfA a.1, sum_chargeOfA a.1⟩

lemma chargeOfA_fiveCoreMod4EquivLatticeA (κ : FiveCoreMod4) :
    chargeOfA (fiveCoreMod4EquivLatticeA κ).1 = paperCharge 5 (by decide) κ.1 := by
  rw [fiveCoreMod4EquivLatticeA_apply_val]
  exact chargeOfA_aOfCharge (sum_paperCharge_eq_zero 5 (by decide) κ.1)
    ((card_core_five_mod_five_iff κ.2.1).mp κ.2.2)

/-- Size of a five-core in terms of its affine lattice coordinate: $|\kappa(c(a))| = 5 Q(a) - 1$.
-/
theorem card_fiveCore_of_latticeA (a : LatticeA) :
    ((fiveCoreMod4EquivLatticeA.symm a).1.card : ℤ) = 5 * quadQ a.1 - 1 :=
  card_coreChargeEquiv_symm_chargeOfA a

/-- A Young diagram and its five-core have the same size modulo $5$. -/
lemma card_paperCore_five_mod_five (μ : YoungDiagram) :
    (paperCore 5 (by decide) μ).1.card % 5 = μ.card % 5 := by
  have h := card_eq_core_add_mul_sum_paperQuotient 5 (by decide) μ; omega

/-- Integer five-core crank formula in affine coordinates: $\mathrm{cc}(\mu) = L(a)$ when
$|\mu| \equiv 4 \pmod 5$. -/
theorem fiveCoreCrank_eq_linL {μ : YoungDiagram} (hμ : μ.card % 5 = 4) :
    fiveCoreCrank μ =
      linL (fiveCoreMod4EquivLatticeA
        ⟨(paperCore 5 (by decide) μ).1, (paperCore 5 (by decide) μ).2,
          by rw [card_paperCore_five_mod_five]; exact hμ⟩).1 := by
  let κ : FiveCoreMod4 :=
    ⟨(paperCore 5 (by decide) μ).1, (paperCore 5 (by decide) μ).2,
      by rw [card_paperCore_five_mod_five]; exact hμ⟩
  let a : LatticeA := fiveCoreMod4EquivLatticeA κ
  have hc : paperCharge 5 (by decide) μ = chargeOfA a.1 := by
    ext r; rw [← paperCharge_core 5 (by decide) μ r]
    exact (congrFun (chargeOfA_fiveCoreMod4EquivLatticeA κ) r).symm
  rw [fiveCoreCrank_eq_charges, hc, linL_eq_sum]
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum
  simp only [chargeOfA_one, chargeOfA_two, chargeOfA_four]; linarith

lemma fiveCoreCrank_of_chargeOfA (a : LatticeA) (ν : Fin 5 → YoungDiagram) :
    fiveCoreCrank ((paperCoreQuotientEquiv 5 (by decide)).symm
        (⟨chargeOfA a.1, sum_chargeOfA a.1⟩, ν)) = linL a.1 := by
  rw [fiveCoreCrank_paperCoreQuotientEquiv_symm, linL_eq_sum]
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum
  simp only [chargeOfA_one, chargeOfA_two, chargeOfA_four]; linarith

/-! ### Local finiteness, quadratic bounds, and finite coordinate boxes -/

/-- Sum-of-squares expansion $2 Q(a) = \sum_{i=0}^4 (a_i - a_{i+1})^2$. -/
theorem two_mul_quadQ_eq_sum_sq (a : Fin 5 → ℤ) :
    2 * quadQ a =
      (a 0 - a 1) ^ 2 + (a 1 - a 2) ^ 2 + (a 2 - a 3) ^ 2 +
        (a 3 - a 4) ^ 2 + (a 4 - a 0) ^ 2 := by
  rw [quadQ_eq_sum]; ring

lemma quadQ_nonneg (a : Fin 5 → ℤ) : 0 ≤ quadQ a := by
  have h := two_mul_quadQ_eq_sum_sq a
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 2 - a 3),
    sq_nonneg (a 3 - a 4), sq_nonneg (a 4 - a 0)]

/-- Every point $a \in \mathcal{A}$ satisfies $Q(a) \ge 1$. -/
theorem one_le_quadQ (a : LatticeA) : 1 ≤ quadQ a.1 := by
  by_contra hlt
  have h0 : quadQ a.1 = 0 := by have := quadQ_nonneg a.1; omega
  have hsq := two_mul_quadQ_eq_sum_sq a.1; rw [h0, mul_zero] at hsq
  have heq : a.1 0 = a.1 1 ∧ a.1 1 = a.1 2 ∧ a.1 2 = a.1 3 ∧ a.1 3 = a.1 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (a.1 0 - a.1 1), sq_nonneg (a.1 1 - a.1 2),
        sq_nonneg (a.1 2 - a.1 3), sq_nonneg (a.1 3 - a.1 4), sq_nonneg (a.1 4 - a.1 0)]
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum; omega

/-- Rescaled size formula $(|\kappa(c(a))| + 1) / 5 = Q(a)$ in $\mathbb{N}$. -/
theorem card_fiveCore_of_latticeA_div (a : LatticeA) :
    ((fiveCoreMod4EquivLatticeA.symm a).1.card + 1) / 5 = (quadQ a.1).toNat := by
  have hcard := card_fiveCore_of_latticeA a; have hQ := one_le_quadQ a; omega

/-- Cyclic difference identity $5 a_i - 1 = 2 d_i + d_{i+1} - d_{i+3} - 2 d_{i+4}$ on
$\mathcal{A}$, where $d_j = a_j - a_{j+1}$. -/
theorem five_mul_coord_sub_one (a : LatticeA) (i : Fin 5) :
    5 * a.1 i - 1 =
      2 * (a.1 i - a.1 (i + 1)) + (a.1 (i + 1) - a.1 (i + 2)) -
        (a.1 (i + 3) - a.1 (i + 4)) - 2 * (a.1 (i + 4) - a.1 i) := by
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum
  fin_cases i <;> simp <;> linarith

/-- Quadratic coordinate bound $(5 a_i - 1)^2 \le 20 Q(a)$ for all $a \in \mathcal{A}$. -/
theorem coordinate_bound_sq (a : LatticeA) (i : Fin 5) :
    (5 * a.1 i - 1) ^ 2 ≤ 20 * quadQ a.1 := by
  set d0 : ℤ := a.1 i - a.1 (i + 1)
  set d1 : ℤ := a.1 (i + 1) - a.1 (i + 2)
  set d2 : ℤ := a.1 (i + 2) - a.1 (i + 3)
  set d3 : ℤ := a.1 (i + 3) - a.1 (i + 4)
  set d4 : ℤ := a.1 (i + 4) - a.1 i
  have hcyc : 2 * quadQ a.1 = d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 := by
    rw [two_mul_quadQ_eq_sum_sq]; fin_cases i <;> simp [d0, d1, d2, d3, d4] <;> ring
  have hlin : 5 * a.1 i - 1 = 2 * d0 + d1 - d3 - 2 * d4 := five_mul_coord_sub_one a i
  have hlag :
      10 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - (2 * d0 + d1 - d3 - 2 * d4) ^ 2 =
        10 * d2 ^ 2 + (2 * d1 - d0) ^ 2 + (2 * d3 + d0) ^ 2 + (2 * d4 + 2 * d0) ^ 2 +
          (d3 + d1) ^ 2 + (d4 + 2 * d1) ^ 2 + (d4 - 2 * d3) ^ 2 := by ring
  rw [hlin]
  nlinarith [sq_nonneg d2, sq_nonneg (2 * d1 - d0), sq_nonneg (2 * d3 + d0),
    sq_nonneg (2 * d4 + 2 * d0), sq_nonneg (d3 + d1), sq_nonneg (d4 + 2 * d1),
    sq_nonneg (d4 - 2 * d3)]

/-- Real coordinate bound $|a_i - 1/5| \le 2 \sqrt{Q(a)/5}$ for all $a \in \mathcal{A}$. -/
theorem coordinate_bound (a : LatticeA) (i : Fin 5) :
    |(a.1 i : ℝ) - 1 / 5| ≤ 2 * Real.sqrt ((quadQ a.1 : ℝ) / 5) := by
  have hsq_int : ((5 * a.1 i - 1 : ℤ) : ℝ) ^ 2 ≤ ((20 * quadQ a.1 : ℤ) : ℝ) := by
    exact_mod_cast coordinate_bound_sq a i
  push_cast at hsq_int
  have hQnn : (0 : ℝ) ≤ (quadQ a.1 : ℝ) / 5 := by
    have h0 : (0 : ℝ) ≤ (quadQ a.1 : ℝ) := by exact_mod_cast quadQ_nonneg a.1
    linarith
  have hsq : ((a.1 i : ℝ) - 1 / 5) ^ 2 ≤ (2 * Real.sqrt ((quadQ a.1 : ℝ) / 5)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQnn]; linarith
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Explicit finite set of all $a \in \mathcal{A}$ with $Q(a) \le N$. -/
def latticeABox (N : ℕ) : Finset LatticeA :=
  let B : ℤ := (Nat.sqrt N + 1 : ℕ)
  ((Fintype.piFinset fun _ : Fin 5 ↦ Finset.Icc (-B) B).filter
    (fun a ↦ quadQ a ≤ (N : ℤ))).subtype (fun a ↦ ∑ i : Fin 5, a i = 1)

/-- Definitional formula for `latticeABox`. -/
lemma latticeABox_def (N : ℕ) :
    latticeABox N =
      let B : ℤ := (Nat.sqrt N + 1 : ℕ)
      ((Fintype.piFinset fun _ : Fin 5 ↦ Finset.Icc (-B) B).filter
        (fun a ↦ quadQ a ≤ (N : ℤ))).subtype (fun a ↦ ∑ i : Fin 5, a i = 1) := by rfl

@[simp]
lemma mem_latticeABox_iff {N : ℕ} {a : LatticeA} :
    a ∈ latticeABox N ↔ quadQ a.1 ≤ (N : ℤ) := by
  rw [latticeABox_def, Finset.mem_subtype, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hQ ↦ ⟨fun i ↦ ?_, hQ⟩⟩
  rw [Finset.mem_Icc]
  have hB : (N : ℤ) < (((Nat.sqrt N + 1 : ℕ) : ℤ)) ^ 2 := by
    have hcast : (N : ℤ) < ((Nat.sqrt N + 1 : ℕ) : ℤ) * ((Nat.sqrt N + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.lt_succ_sqrt N
    nlinarith
  have hsq := coordinate_bound_sq a i
  set B : ℤ := ((Nat.sqrt N + 1 : ℕ) : ℤ)
  have hB1 : 1 ≤ B := by omega
  constructor <;> nlinarith

@[simp]
lemma latticeABox_zero : latticeABox 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha; rw [mem_latticeABox_iff] at ha; have := one_le_quadQ a; omega

lemma latticeABox_mono {M N : ℕ} (hMN : M ≤ N) : latticeABox M ⊆ latticeABox N := fun a ha ↦ by
  rw [mem_latticeABox_iff] at ha ⊢; omega

/-- Explicit finite set of all $a \in \mathcal{A}$ with $Q(a) = m$. -/
def latticeASlice (m : ℕ) : Finset LatticeA :=
  (latticeABox m).filter (fun a ↦ quadQ a.1 = (m : ℤ))

/-- Definitional formula for `latticeASlice`. -/
lemma latticeASlice_def (m : ℕ) :
    latticeASlice m = (latticeABox m).filter (fun a ↦ quadQ a.1 = (m : ℤ)) := by rfl

@[simp]
lemma mem_latticeASlice_iff {m : ℕ} {a : LatticeA} :
    a ∈ latticeASlice m ↔ quadQ a.1 = (m : ℤ) := by
  rw [latticeASlice_def, Finset.mem_filter, mem_latticeABox_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

@[simp]
lemma latticeASlice_zero : latticeASlice 0 = ∅ := by
  rw [latticeASlice_def, latticeABox_zero]; simp

lemma finite_latticeA_quadQ_le (N : ℕ) : Set.Finite {a : LatticeA | quadQ a.1 ≤ (N : ℤ)} :=
  (latticeABox N).finite_toSet.subset fun _ ha ↦ by rwa [Finset.mem_coe, mem_latticeABox_iff]

/-! ### Rotation invariance, edge signs, and BG weights $\Phi_a$, $\Theta_a$ -/

/-- Cyclic rotation preserves $Q$: $Q(\rho a) = Q(a)$. -/
theorem quadQ_rotRho (a : Fin 5 → ℤ) : quadQ (rotRho a) = quadQ a := by
  rw [quadQ_eq_sum, quadQ_eq_sum]
  simp only [rotRho_zero, rotRho_one, rotRho_two, rotRho_three, rotRho_four]; ring

/-- Action of cyclic rotation on $L$: $L(\rho a) = L(a) + 1 - 5 a_4$ for $\sum_i a_i = 1$. -/
theorem linL_rotRho {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    linL (rotRho a) = linL a + 1 - 5 * a 4 := by
  rw [linL_eq_sum, linL_eq_sum]; rw [Fin.sum_univ_five] at ha
  simp only [rotRho_one, rotRho_two, rotRho_three, rotRho_four]; linarith

/-- Edge signs agree with `negOnePow`: $e_i(a) = (-1)^{a_i + a_{i+1}}$. -/
lemma edgeSign_eq_negOnePow (a : Fin 5 → ℤ) (i : Fin 5) :
    edgeSign a i = negOnePow (a i + a (i + 1)) := by
  rw [edgeSign_def, negOnePow_def]; simp only [Int.even_iff]

lemma edgeSign_eq_one_or_neg_one (a : Fin 5 → ℤ) (i : Fin 5) :
    edgeSign a i = 1 ∨ edgeSign a i = -1 := by
  rw [edgeSign_eq_negOnePow]; exact negOnePow_eq_one_or_neg_one _

/-- Product of all five edge signs is $1$ for every $a \in \mathbb{Z}^5$. -/
theorem prod_edgeSign_eq_one (a : Fin 5 → ℤ) : ∏ i : Fin 5, edgeSign a i = 1 := by
  simp_rw [edgeSign_eq_negOnePow]; rw [prod_negOnePow]
  have hsum : ∑ i : Fin 5, (a i + a (i + 1)) = 2 * ∑ i : Fin 5, a i := by
    simp [Fin.sum_univ_five]; ring
  rw [hsum, negOnePow_two_mul]

/-- The runner signs $\sigma_r(c(a))$ equal a cyclic permutation of the edge signs $e_i(a)$
on $\mathcal{A}$. -/
theorem sigmaCharge_chargeOfA_eq_edgeSign {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    sigmaCharge (chargeOfA a) 0 = edgeSign a 4 ∧
      sigmaCharge (chargeOfA a) 1 = edgeSign a 2 ∧
      sigmaCharge (chargeOfA a) 2 = edgeSign a 1 ∧
      sigmaCharge (chargeOfA a) 3 = edgeSign a 0 ∧
      sigmaCharge (chargeOfA a) 4 = edgeSign a 3 := by
  rw [Fin.sum_univ_five] at ha
  have hpar : ∀ x y : ℤ, Even (x - y) → negOnePow x = negOnePow y := fun x y h ↦ by
    rw [show x = (x - y) + y by ring, negOnePow_add, negOnePow_even h, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sigmaCharge_def, edgeSign_eq_negOnePow, chargeOfA_zero]
    exact hpar _ _ ⟨0, by change (0 : ℤ) + (a 0 + a 4) - (a 4 + a 0) = 0 + 0; ring⟩
  · rw [sigmaCharge_def, edgeSign_eq_negOnePow, chargeOfA_one]
    exact hpar _ _ ⟨a 1 + a 4, by
      change (1 : ℤ) + (-a 0 + a 1 + a 4) - (a 2 + a 3) = _; linarith⟩
  · rw [sigmaCharge_def, edgeSign_eq_negOnePow, chargeOfA_two]
    exact hpar _ _ ⟨1 - a 1, by change (2 : ℤ) + (-a 1 + a 2) - (a 1 + a 2) = _; ring⟩
  · rw [sigmaCharge_def, edgeSign_eq_negOnePow, chargeOfA_three]
    exact hpar _ _ ⟨1 + a 3, by
      change (3 : ℤ) + (-a 2 + a 3 - a 4) - (a 0 + a 1) = _; linarith⟩
  · rw [sigmaCharge_def, edgeSign_eq_negOnePow, chargeOfA_four]
    exact hpar _ _ ⟨2 - a 3 - a 4, by
      change (4 : ℤ) + (-a 3 - a 4) - (a 3 + a 4) = _; ring⟩

/-- The number of negative edge signs $k(a)$ lies in $\{0, 2, 4\}$. -/
theorem negSignCount_mem (a : Fin 5 → ℤ) : negSignCount a ∈ ({0, 2, 4} : Set ℕ) := by
  have hprod := prod_edgeSign_eq_one a; rw [Fin.prod_univ_five] at hprod
  rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five]
  rcases edgeSign_eq_one_or_neg_one a 0 with h0 | h0 <;>
  rcases edgeSign_eq_one_or_neg_one a 1 with h1 | h1 <;>
  rcases edgeSign_eq_one_or_neg_one a 2 with h2 | h2 <;>
  rcases edgeSign_eq_one_or_neg_one a 3 with h3 | h3 <;>
  rcases edgeSign_eq_one_or_neg_one a 4 with h4 | h4 <;>
  simp [h0, h1, h2, h3, h4] at hprod ⊢

/-- Cyclic rotation shifts edge signs: $e_{i+1}(\rho a) = e_i(a)$. -/
lemma edgeSign_rotRho (a : Fin 5 → ℤ) (i : Fin 5) :
    edgeSign (rotRho a) (i + 1) = edgeSign a i := by
  fin_cases i <;> simp [edgeSign_def, rotRho_def]

/-- Cyclic rotation preserves the negative edge-sign count: $k(\rho a) = k(a)$. -/
theorem negSignCount_rotRho (a : Fin 5 → ℤ) : negSignCount (rotRho a) = negSignCount a := by
  rw [negSignCount_def, negSignCount_def]
  refine Finset.card_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ ?_) (fun a _ b _ h ↦ by rw [← sub_add_cancel a 1, ← sub_add_cancel b 1, h])
    (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := edgeSign_rotRho a (i - 1); rw [sub_add_cancel] at this; rw [← this]; exact hi.2
  · rw [Finset.mem_filter] at hj
    exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [edgeSign_rotRho]; exact hj.2⟩,
      by simp⟩

/-- Cyclic rotation preserves the theta weight $\Theta_a$: $\Theta_{\rho a} = \Theta_a$. -/
theorem thetaOfA_rotRho (a : Fin 5 → ℤ) : thetaOfA (rotRho a) = thetaOfA a := by
  rw [thetaOfA_def, thetaOfA_def, negSignCount_rotRho]

private def edgePerm : Fin 5 ≃ Fin 5 where
  toFun := ![4, 2, 1, 0, 3]
  invFun := ![3, 2, 1, 4, 0]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma sigmaCharge_chargeOfA_eq_edgeSign_perm {a : Fin 5 → ℤ}
    (ha : ∑ i : Fin 5, a i = 1) (r : Fin 5) :
    sigmaCharge (chargeOfA a) r = edgeSign a (edgePerm r) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sigmaCharge_chargeOfA_eq_edgeSign ha
  fin_cases r <;> simpa [edgePerm]

/-- Five-core BG-rank in terms of the negative edge-sign count:
$\beta(c(a)) = k(a) / 2 - 1$ for $a \in \mathcal{A}$. -/
theorem betaCharge_chargeOfA {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    betaCharge (chargeOfA a) = (negSignCount a : ℤ) / 2 - 1 := by
  have hsum_sig : ∑ r : Fin 5, sigmaCharge (chargeOfA a) r = ∑ i : Fin 5, edgeSign a i := by
    simp_rw [sigmaCharge_chargeOfA_eq_edgeSign_perm ha]
    exact Equiv.sum_comp edgePerm (edgeSign a)
  have hsum_edge : ∑ i : Fin 5, edgeSign a i = 5 - 2 * (negSignCount a : ℤ) := by
    rw [negSignCount_def, Finset.card_filter, Nat.cast_sum]
    have hcongr : ∑ i : Fin 5, edgeSign a i =
        ∑ i : Fin 5, (1 - 2 * (if edgeSign a i = -1 then (1 : ℤ) else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rcases edgeSign_eq_one_or_neg_one a i with h | h <;> simp [h]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    simp
  rw [betaCharge_def, hsum_sig, hsum_edge]
  have hmem := negSignCount_mem a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hk | hk | hk <;> rw [hk] <;> decide

/-- The five-quotient BG weight $\Phi_a(u, q) = u^{\beta(c(a))} \prod_{r=0}^4
\mathcal{P}_{\sigma_r(c(a))}(u, q)$ associated to $a \in \mathbb{Z}^5$. -/
noncomputable def phiOfA (a : Fin 5 → ℤ) : SeriesUQ :=
  PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a))) *
    ∏ r : Fin 5, if sigmaCharge (chargeOfA a) r = 1 then bgSeriesPlus else bgSeriesMinus

/-- Definitional formula for `phiOfA`. -/
lemma phiOfA_def (a : Fin 5 → ℤ) :
    phiOfA a =
      PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a))) *
        ∏ r : Fin 5, if sigmaCharge (chargeOfA a) r = 1 then bgSeriesPlus else bgSeriesMinus :=
  by rfl

private lemma prod_ite_edgeSign {R : Type*} [CommMonoid R] (a : Fin 5 → ℤ) (x y : R) :
    (∏ i : Fin 5, if edgeSign a i = 1 then x else y) =
      x ^ (5 - negSignCount a) * y ^ negSignCount a := by
  let S : Finset (Fin 5) := Finset.univ.filter (fun i ↦ edgeSign a i = -1)
  have hcompl : Finset.univ \ S = Finset.univ.filter (fun i ↦ edgeSign a i = 1) := by
    ext i; simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    rcases edgeSign_eq_one_or_neg_one a i with h | h <;> simp [h]
  rw [← Finset.sdiff_union_of_subset (Finset.subset_univ S),
    Finset.prod_union Finset.sdiff_disjoint]
  have h1 : (∏ i ∈ Finset.univ \ S, if edgeSign a i = 1 then x else y) =
      x ^ (Finset.univ \ S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hcompl, Finset.mem_filter] at hi; simp [hi.2]
  have h2 : (∏ i ∈ S, if edgeSign a i = 1 then x else y) = y ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_filter] at hi; simp [hi.2]
  rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    negSignCount_def]

/-- Three-weight formula $\Phi_a = u^{k(a)/2 - 1} \mathcal{P}_+^{5 - k(a)} \mathcal{P}_-^{k(a)}$
for $a \in \mathcal{A}$. -/
theorem phiOfA_eq_three_weights {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    phiOfA a =
      PowerSeries.C (LaurentPolynomial.T ((negSignCount a : ℤ) / 2 - 1)) *
        bgSeriesPlus ^ (5 - negSignCount a) * bgSeriesMinus ^ negSignCount a := by
  rw [phiOfA_def, betaCharge_chargeOfA ha]
  have hprod :
      (∏ r : Fin 5, if sigmaCharge (chargeOfA a) r = 1 then bgSeriesPlus else bgSeriesMinus) =
        ∏ i : Fin 5, if edgeSign a i = 1 then bgSeriesPlus else bgSeriesMinus := by
    simp_rw [sigmaCharge_chargeOfA_eq_edgeSign_perm ha]
    exact Equiv.prod_comp edgePerm
      (fun i ↦ if edgeSign a i = 1 then bgSeriesPlus else bgSeriesMinus)
  rw [hprod, prod_ite_edgeSign, mul_assoc]

/-- Cyclic rotation preserves $\Phi_a$: $\Phi_{\rho a} = \Phi_a$ on $\mathcal{A}$. -/
theorem phiOfA_rotRho {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    phiOfA (rotRho a) = phiOfA a := by
  have ha' : ∑ i : Fin 5, rotRho a i = 1 := by rw [sum_rotRho, ha]
  rw [phiOfA_eq_three_weights ha', phiOfA_eq_three_weights ha, negSignCount_rotRho]

/-- Euler-product relation $\Phi_a = \Theta_a D(q)^{-10}$ for $a \in \mathcal{A}$. -/
theorem phiOfA_eq_thetaOfA_mul_eulerDInvUQ {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    phiOfA a = thetaOfA a * eulerDInvUQ ^ 10 := by
  have hk_le : negSignCount a ≤ 5 := by
    have hmem := negSignCount_mem a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hk | hk | hk <;> omega
  rw [phiOfA_eq_three_weights ha, thetaOfA_def, thetaK_def, thetaU_def,
    bgSeriesPlus_eq, bgSeriesMinus_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hexp : 2 * (5 - negSignCount a) + 2 * negSignCount a = 10 := by omega
  calc PowerSeries.C (LaurentPolynomial.T ((negSignCount a : ℤ) / 2 - 1)) *
          (thetaS ^ (5 - negSignCount a) * eulerDInvUQ ^ (2 * (5 - negSignCount a))) *
          (thetaSInv ^ negSignCount a * eulerDInvUQ ^ (2 * negSignCount a))
      = (PowerSeries.C (LaurentPolynomial.T ((negSignCount a : ℤ) / 2 - 1)) *
          thetaS ^ (5 - negSignCount a) * thetaSInv ^ negSignCount a) *
          (eulerDInvUQ ^ (2 * (5 - negSignCount a)) * eulerDInvUQ ^ (2 * negSignCount a)) := by
            ring
    _ = (PowerSeries.C (LaurentPolynomial.T ((negSignCount a : ℤ) / 2 - 1)) *
          thetaS ^ (5 - negSignCount a) * thetaSInv ^ negSignCount a) *
          eulerDInvUQ ^ 10 := by rw [← pow_add, hexp]

/-- Clearing the Euler denominator: $D(q)^{10} \Phi_a = \Theta_a$ for $a \in \mathcal{A}$. -/
theorem eulerDUQ_pow_ten_mul_phiOfA {a : Fin 5 → ℤ} (ha : ∑ i : Fin 5, a i = 1) :
    eulerDUQ ^ 10 * phiOfA a = thetaOfA a := by
  rw [phiOfA_eq_thetaOfA_mul_eulerDInvUQ ha]
  calc eulerDUQ ^ 10 * (thetaOfA a * eulerDInvUQ ^ 10)
      = thetaOfA a * (eulerDUQ * eulerDInvUQ) ^ 10 := by rw [mul_pow]; ring
    _ = thetaOfA a := by rw [eulerDUQ_mul_eulerDInvUQ, one_pow, mul_one]

/-! ### General lattice sums `latticeSeries`, $\widetilde\Psi$, and $\Omega$ -/

/-- Formal lattice sum $\sum_{a \in \mathcal{A}} q^{Q(a)} F(a)$ in
$\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$, evaluated degree-by-degree over `latticeABox`. -/
noncomputable def latticeSeries (F : LatticeA → SeriesUZQ) : SeriesUZQ :=
  PowerSeries.mk fun n ↦
    ∑ a ∈ latticeABox n, (PowerSeries.X ^ (quadQ a.1).toNat * F a).coeff n

/-- Definitional formula for `latticeSeries`. -/
lemma latticeSeries_def (F : LatticeA → SeriesUZQ) :
    latticeSeries F =
      PowerSeries.mk fun n ↦
        ∑ a ∈ latticeABox n, (PowerSeries.X ^ (quadQ a.1).toNat * F a).coeff n := by rfl

lemma coeff_latticeSeries (F : LatticeA → SeriesUZQ) (n : ℕ) :
    (latticeSeries F).coeff n =
      ∑ a ∈ latticeABox n, (PowerSeries.X ^ (quadQ a.1).toNat * F a).coeff n := by
  rw [latticeSeries_def, PowerSeries.coeff_mk]

@[simp]
lemma coeff_latticeSeries_zero (F : LatticeA → SeriesUZQ) :
    (latticeSeries F).coeff 0 = 0 := by
  rw [coeff_latticeSeries, latticeABox_zero, Finset.sum_empty]

lemma coeff_latticeSeries_eq_sum_of_le (F : LatticeA → SeriesUZQ) {n N : ℕ} (hN : n ≤ N) :
    (latticeSeries F).coeff n =
      ∑ a ∈ latticeABox N, (PowerSeries.X ^ (quadQ a.1).toNat * F a).coeff n := by
  rw [coeff_latticeSeries]
  refine Finset.sum_subset (latticeABox_mono hN) fun a _ hna ↦ ?_
  rw [mem_latticeABox_iff] at hna
  rw [PowerSeries.coeff_X_pow_mul']
  have hgt : ¬ (quadQ a.1).toNat ≤ n := by omega
  simp [hgt]

lemma latticeSeries_zero : latticeSeries (fun _ ↦ 0) = 0 :=
  PowerSeries.ext fun _ ↦ by simp [coeff_latticeSeries]

lemma latticeSeries_add (F G : LatticeA → SeriesUZQ) :
    latticeSeries (fun a ↦ F a + G a) = latticeSeries F + latticeSeries G :=
  PowerSeries.ext fun _ ↦ by
    simp only [coeff_latticeSeries, map_add, mul_add, Finset.sum_add_distrib]

lemma latticeSeries_sub (F G : LatticeA → SeriesUZQ) :
    latticeSeries (fun a ↦ F a - G a) = latticeSeries F - latticeSeries G :=
  PowerSeries.ext fun _ ↦ by
    simp only [coeff_latticeSeries, map_sub, mul_sub, Finset.sum_sub_distrib]

lemma latticeSeries_neg (F : LatticeA → SeriesUZQ) :
    latticeSeries (fun a ↦ -F a) = -latticeSeries F :=
  PowerSeries.ext fun _ ↦ by
    simp only [coeff_latticeSeries, map_neg, mul_neg, Finset.sum_neg_distrib]

lemma latticeSeries_congr {F G : LatticeA → SeriesUZQ} (h : ∀ a : LatticeA, F a = G a) :
    latticeSeries F = latticeSeries G :=
  PowerSeries.ext fun _ ↦ by simp only [coeff_latticeSeries, h]

lemma mul_latticeSeries (G : SeriesUZQ) (F : LatticeA → SeriesUZQ) :
    G * latticeSeries F = latticeSeries (fun a ↦ G * F a) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mul, coeff_latticeSeries]
  have h1 :
      ∑ x ∈ Finset.antidiagonal n, G.coeff x.1 * (latticeSeries F).coeff x.2 =
        ∑ x ∈ Finset.antidiagonal n, ∑ a ∈ latticeABox n,
          G.coeff x.1 * (PowerSeries.X ^ (quadQ a.1).toNat * F a).coeff x.2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      rw [coeff_latticeSeries_eq_sum_of_le F (by omega : x.2 ≤ n), Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show PowerSeries.X ^ (quadQ a.1).toNat * (G * F a) =
      G * (PowerSeries.X ^ (quadQ a.1).toNat * F a) by ring, PowerSeries.coeff_mul]

lemma latticeSeries_reindex (e : LatticeA ≃ LatticeA)
    (hQ : ∀ a : LatticeA, quadQ (e a).1 = quadQ a.1) (F : LatticeA → SeriesUZQ) :
    latticeSeries (fun a ↦ F (e a)) = latticeSeries F := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_latticeSeries]
  refine Finset.sum_bij (fun a _ ↦ e a)
    (fun a ha ↦ by rw [mem_latticeABox_iff] at ha ⊢; rw [hQ]; exact ha)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by
      rw [mem_latticeABox_iff] at hb ⊢
      have := hQ (e.symm b); rw [Equiv.apply_symm_apply] at this; omega, e.apply_symm_apply b⟩)
    (fun a _ ↦ by rw [hQ])

lemma isNonnegUZQ_latticeSeries {F : LatticeA → SeriesUZQ}
    (hF : ∀ a : LatticeA, IsNonnegUZQ (F a)) : IsNonnegUZQ (latticeSeries F) :=
  isNonnegUZQ_iff.mpr fun n j k ↦ by
    rw [coeffQUZ_def, coeff_latticeSeries, laurent_coeff_sum_eq, laurent_coeff_sum_eq]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [← coeffQUZ_def]
    exact isNonnegUZQ_iff.mp (isNonnegUZQ_mul (isNonnegUZQ_X_pow _) (hF a)) n j k

/-- The lattice-sum series
$\widetilde\Psi(u, z, q) = \sum_{a \in \mathcal{A}} q^{Q(a)} z^{L(a)} \Phi_a(u, q)$. -/
noncomputable def latticePsi : SeriesUZQ :=
  latticeSeries fun a ↦
    liftUQToUZQ (phiOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))

/-- Definitional formula for `latticePsi`. -/
lemma latticePsi_def :
    latticePsi =
      latticeSeries fun a ↦
        liftUQToUZQ (phiOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1)) := by rfl

lemma coeff_latticePsi (n : ℕ) :
    latticePsi.coeff n =
      ∑ a ∈ latticeABox n,
        (liftUQToUZQ (PowerSeries.X ^ (quadQ a.1).toNat * phiOfA a.1) *
          liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))).coeff n := by
  rw [latticePsi_def, coeff_latticeSeries]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (PowerSeries.coeff n) ?_
  rw [map_mul, map_pow, liftUQToUZQ_X, mul_assoc]

/-- The ten-core numerator lattice series
$\Omega(u, z, q) = \sum_{a \in \mathcal{A}} q^{Q(a)} z^{L(a)} \Theta_a(u, q)$. -/
noncomputable def latticeOmega : SeriesUZQ :=
  latticeSeries fun a ↦
    liftUQToUZQ (thetaOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))

/-- Definitional formula for `latticeOmega`. -/
lemma latticeOmega_def :
    latticeOmega =
      latticeSeries fun a ↦
        liftUQToUZQ (thetaOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1)) := by rfl

lemma coeff_latticeOmega (n : ℕ) :
    latticeOmega.coeff n =
      ∑ a ∈ latticeABox n,
        (liftUQToUZQ (PowerSeries.X ^ (quadQ a.1).toNat * thetaOfA a.1) *
          liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))).coeff n := by
  rw [latticeOmega_def, coeff_latticeSeries]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (PowerSeries.coeff n) ?_
  rw [map_mul, map_pow, liftUQToUZQ_X, mul_assoc]

/-! ### Core–quotient lattice enumeration bridge -/

private lemma coeff_prod_fin {R : Type*} [CommRing R] {k B : ℕ}
    (F : Fin k → PowerSeries R) {M : ℕ} (hMB : M ≤ B) :
    (∏ r : Fin k, F r).coeff M =
      ∑ s ∈ (Finset.univ : Finset (Fin k → Fin (B + 1))).filter
          (fun s ↦ ∑ r : Fin k, (s r).1 = M),
        ∏ r : Fin k, (F r).coeff (s r).1 := by
  induction k generalizing M with
  | zero =>
    rw [Fin.prod_univ_zero, PowerSeries.coeff_one]
    by_cases hM : M = 0
    · subst hM; simp [Finset.filter_true_of_mem]
    · simp only [hM, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      simp only [Fin.sum_univ_zero] at hs
      exact False.elim (hM hs.2.symm)
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (F (Fin.last k)).coeff a * (∏ i : Fin k, F i.castSucc).coeff b)]
    have hrange :
        ∑ j ∈ Finset.range (M + 1),
            (F (Fin.last k)).coeff j * (∏ r : Fin k, F r.castSucc).coeff (M - j) =
          ∑ j ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun j ↦ j.1 ≤ M),
            (∏ r : Fin k, F r.castSucc).coeff (M - j.1) * (F (Fin.last k)).coeff j.1 := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, by rw [Finset.mem_range] at hj; omega⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_range] at hj; dsimp; omega⟩)
        (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
        (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (by rw [Finset.mem_filter] at hj; omega),
          Fin.ext rfl⟩)
        (fun _ _ ↦ mul_comm _ _)
    rw [hrange]
    have hstep :
        ∑ j ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun j ↦ j.1 ≤ M),
            (∏ r : Fin k, F r.castSucc).coeff (M - j.1) * (F (Fin.last k)).coeff j.1 =
          ∑ x ∈ ((Finset.univ : Finset (Fin (B + 1))).filter (fun j ↦ j.1 ≤ M)).sigma
              (fun j ↦ (Finset.univ : Finset (Fin k → Fin (B + 1))).filter
                (fun t ↦ ∑ r : Fin k, (t r).1 = M - j.1)),
            (∏ r : Fin k, (F r.castSucc).coeff (x.2 r).1) * (F (Fin.last k)).coeff x.1.1 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ih (fun r ↦ F r.castSucc) (by omega), Finset.sum_mul]
    rw [hstep]
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 x.1)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun s hs ↦ ?_) (fun x _ ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
    · refine Sigma.ext (by simpa only [Fin.snoc_last] using congrFun h (Fin.last k))
        (heq_of_eq (funext fun r ↦ by simpa only [Fin.snoc_castSucc] using congrFun h r.castSucc))
    · rw [Finset.mem_filter] at hs
      refine ⟨⟨s (Fin.last k), fun r ↦ s r.castSucc⟩, ?_,
        funext fun r ↦ Fin.lastCases (by simp) (by simp) r⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
      have hsum := hs.2; rw [Fin.sum_univ_castSucc] at hsum
      exact ⟨⟨Finset.mem_univ _, by dsimp; omega⟩, ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    · rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma coeff_mul_liftLaurentZToUZQ (F : SeriesUQ) (p : LaurentPolynomial ℤ) (m : ℕ) :
    (liftUQToUZQ F * liftLaurentZToUZQ p).coeff m =
      LaurentPolynomial.C p * laurentUToUZ (F.coeff m) := by
  rw [mul_comm, liftLaurentZToUZQ_def, RingHom.comp_apply, PowerSeries.coeff_C_mul,
    coeff_liftUQToUZQ]

private lemma prod_laurent_T {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (LaurentPolynomial.T (f i) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LaurentPolynomial.T_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LaurentPolynomial.T_add]

private lemma latticeSum_coreQuotient_eq (P : YoungDiagram → Prop) [DecidablePred P]
    (Splus : SeriesUQ)
    (hS : ∀ k : ℕ,
      Splus.coeff k =
        ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter
            (fun p ↦ P (YoungDiagram.ofPartition p)),
          LaurentPolynomial.T (partBgRank p))
    (n : ℕ) :
    (latticeSeries fun a ↦
      liftUQToUZQ
          (PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a.1))) *
            ∏ r : Fin 5,
              if sigmaCharge (chargeOfA a.1) r = 1 then Splus else invertU Splus) *
        liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))).coeff (n + 1) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter
          (fun p ↦ ∀ r : Fin 5, P (paperQuotient 5 (by decide) (YoungDiagram.ofPartition p) r)),
        LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) *
          LaurentPolynomial.T (partBgRank p) := by
  have hS_sign : ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ (k : ℕ),
      (if σ = 1 then Splus else invertU Splus).coeff k =
        ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter
            (fun p ↦ P (YoungDiagram.ofPartition p)),
          LaurentPolynomial.T (σ * partBgRank p) := by
    intro σ hσ k; rcases hσ with rfl | rfl
    · simp only [↓reduceIte, one_mul, hS k]
    · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, coeff_invertU, hS k, map_sum,
        LaurentPolynomial.invert_T]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  let Sset : Finset
      (Σ a : LatticeA, Σ s : Fin 5 → Fin (n + 2), (r : Fin 5) → Nat.Partition (s r).1) :=
    (latticeABox (n + 1)).sigma fun a ↦
      ((Finset.univ : Finset (Fin 5 → Fin (n + 2))).filter
          (fun s ↦ (quadQ a.1).toNat + ∑ r : Fin 5, (s r).1 = n + 1)).sigma fun s ↦
        Fintype.piFinset fun r : Fin 5 ↦
          (Finset.univ : Finset (Nat.Partition (s r).1)).filter
            (fun p ↦ P (YoungDiagram.ofPartition p))
  have hstep1 :
      (latticeSeries fun a ↦
        liftUQToUZQ
            (PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a.1))) *
              ∏ r : Fin 5,
                if sigmaCharge (chargeOfA a.1) r = 1 then Splus else invertU Splus) *
          liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))).coeff (n + 1) =
      ∑ x ∈ Sset,
        LaurentPolynomial.C (LaurentPolynomial.T (linL x.1.1)) *
          LaurentPolynomial.T
            (betaCharge (chargeOfA x.1.1) +
              ∑ r : Fin 5, sigmaCharge (chargeOfA x.1.1) r * partBgRank (x.2.2 r)) := by
    rw [coeff_latticeSeries]
    simp only [Sset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mem_latticeABox_iff] at ha
    have hq_le : (quadQ a.1).toNat ≤ n + 1 := by omega
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [hq_le, ↓reduceIte]
    rw [coeff_mul_liftLaurentZToUZQ, PowerSeries.coeff_C_mul,
      coeff_prod_fin (B := n + 1) _ (by omega : n + 1 - (quadQ a.1).toNat ≤ n + 1)]
    have hfilt :
        (Finset.univ : Finset (Fin 5 → Fin (n + 2))).filter
            (fun s ↦ ∑ r : Fin 5, (s r).1 = n + 1 - (quadQ a.1).toNat) =
          (Finset.univ : Finset (Fin 5 → Fin (n + 2))).filter
            (fun s ↦ (quadQ a.1).toNat + ∑ r : Fin 5, (s r).1 = n + 1) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod_sum :
        (∏ r : Fin 5,
            (if sigmaCharge (chargeOfA a.1) r = 1 then Splus else invertU Splus).coeff (s r).1) =
          ∑ ν ∈ Fintype.piFinset (fun r : Fin 5 ↦
              (Finset.univ : Finset (Nat.Partition (s r).1)).filter
                (fun p ↦ P (YoungDiagram.ofPartition p))),
            LaurentPolynomial.T
              (∑ r : Fin 5, sigmaCharge (chargeOfA a.1) r * partBgRank (ν r)) := by
      calc _ = ∏ r : Fin 5,
              ∑ p ∈ (Finset.univ : Finset (Nat.Partition (s r).1)).filter
                  (fun p ↦ P (YoungDiagram.ofPartition p)),
                LaurentPolynomial.T (sigmaCharge (chargeOfA a.1) r * partBgRank p) :=
              Finset.prod_congr rfl fun r _ ↦
                hS_sign _ (sigmaCharge_eq_one_or_neg_one _ r) (s r).1
        _ = ∑ ν ∈ Fintype.piFinset (fun r : Fin 5 ↦
                (Finset.univ : Finset (Nat.Partition (s r).1)).filter
                  (fun p ↦ P (YoungDiagram.ofPartition p))),
              ∏ r : Fin 5,
                LaurentPolynomial.T (sigmaCharge (chargeOfA a.1) r * partBgRank (ν r)) :=
              Finset.prod_univ_sum _ _
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ prod_laurent_T Finset.univ _
    rw [hprod_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← LaurentPolynomial.T_add, laurentUToUZ_T]
  rw [hstep1]; symm
  let toYD :
      (Σ a : LatticeA, Σ s : Fin 5 → Fin (n + 2), (r : Fin 5) → Nat.Partition (s r).1) →
        YoungDiagram := fun x ↦
    (paperCoreQuotientEquiv 5 (by decide)).symm
      (⟨chargeOfA x.1.1, sum_chargeOfA x.1.1⟩, fun r ↦ YoungDiagram.ofPartition (x.2.2 r))
  let toTriple (p : Nat.Partition (5 * n + 4)) :
      Σ a : LatticeA, Σ s : Fin 5 → Fin (n + 2), (r : Fin 5) → Nat.Partition (s r).1 :=
    let μ := YoungDiagram.ofPartition p
    have hcardμ : μ.card = 5 * n + 4 := YoungDiagram.card_ofPartition p
    let κ : FiveCoreMod4 :=
      ⟨(paperCore 5 (by decide) μ).1, (paperCore 5 (by decide) μ).2,
        by rw [card_paperCore_five_mod_five, hcardμ]; omega⟩
    let s : Fin 5 → Fin (n + 2) := fun r ↦
      ⟨(paperQuotient 5 (by decide) μ r).card, by
        have htot := card_eq_core_add_mul_sum_paperQuotient 5 (by decide) μ
        have hle := Finset.single_le_sum
          (f := fun r' : Fin 5 ↦ (paperQuotient 5 (by decide) μ r').card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        omega⟩
    ⟨fiveCoreMod4EquivLatticeA κ, s, fun r ↦ (paperQuotient 5 (by decide) μ r).toPartition rfl⟩
  have htoYD_toTriple : ∀ p : Nat.Partition (5 * n + 4),
      toYD (toTriple p) = YoungDiagram.ofPartition p := fun p ↦ by
    apply (paperCoreQuotientEquiv 5 (by decide)).injective
    rw [Equiv.apply_symm_apply, paperCoreQuotientEquiv_apply]
    refine Prod.ext (Subtype.ext ?_) (funext fun _ ↦ YoungDiagram.ofPartition_toPartition rfl)
    change chargeOfA (fiveCoreMod4EquivLatticeA _).1 =
      paperCharge 5 (by decide) (YoungDiagram.ofPartition p)
    rw [chargeOfA_fiveCoreMod4EquivLatticeA]
    exact funext fun r ↦ paperCharge_core 5 (by decide) (YoungDiagram.ofPartition p) r
  refine Finset.sum_bij (fun p _ ↦ toTriple p)
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun x hx ↦ ?_) (fun p _ ↦ ?_)
  · rw [Finset.mem_filter] at hp
    simp only [Sset, Finset.mem_sigma, mem_latticeABox_iff, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_univ, true_and]
    let μ := YoungDiagram.ofPartition p
    have hcardμ : μ.card = 5 * n + 4 := YoungDiagram.card_ofPartition p
    have htot := card_eq_core_add_mul_sum_paperQuotient 5 (by decide) μ
    have hcore_eq : ((fiveCoreMod4EquivLatticeA.symm (toTriple p).1).1.card : ℤ) =
        ((paperCore 5 (by decide) μ).1.card : ℤ) := by
      congr 2; exact congrArg Subtype.val (Equiv.symm_apply_apply fiveCoreMod4EquivLatticeA _)
    have hQ := card_fiveCore_of_latticeA (toTriple p).1
    have hQ1 := one_le_quadQ (toTriple p).1
    refine ⟨by omega, by
      change (quadQ (toTriple p).1.1).toNat +
        ∑ r : Fin 5, (paperQuotient 5 (by decide) μ r).card = n + 1; omega, fun r ↦ ?_⟩
    change P (YoungDiagram.ofPartition ((paperQuotient 5 (by decide) μ r).toPartition rfl))
    rw [YoungDiagram.ofPartition_toPartition]; exact hp.2 r
  · have hYD := congrArg toYD h; rw [htoYD_toTriple, htoYD_toTriple] at hYD
    exact YoungDiagram.ofPartition_injective hYD
  · rcases x with ⟨a, s, ν⟩
    simp only [Sset, Finset.mem_sigma, mem_latticeABox_iff, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hQa, hsum, hνP⟩
    let μ := toYD ⟨a, s, ν⟩
    have hcardμ : μ.card = 5 * n + 4 := by
      have h1 : μ.card =
          ((coreChargeEquiv 5 (by decide)).symm ⟨chargeOfA a.1, sum_chargeOfA a.1⟩).1.card +
            5 * ∑ r : Fin 5, (YoungDiagram.ofPartition (ν r)).card :=
        card_paperCoreQuotientEquiv_symm 5 (by decide)
          ⟨chargeOfA a.1, sum_chargeOfA a.1⟩ (fun r ↦ YoungDiagram.ofPartition (ν r))
      simp_rw [YoungDiagram.card_ofPartition] at h1
      have hcore := card_coreChargeEquiv_symm_chargeOfA a; have hQ1 := one_le_quadQ a
      omega
    refine ⟨μ.toPartition hcardμ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ by
      rw [YoungDiagram.ofPartition_toPartition, paperQuotient_paperCoreQuotientEquiv_symm]
      exact hνP r⟩, ?_⟩
    have ha_eq : (toTriple (μ.toPartition hcardμ)).1 = a := Subtype.ext (by
      change aOfCharge (paperCharge 5 (by decide)
        (paperCore 5 (by decide) (YoungDiagram.ofPartition (μ.toPartition hcardμ))).1) = a.1
      rw [YoungDiagram.ofPartition_toPartition,
        show paperCharge 5 (by decide) (paperCore 5 (by decide) μ).1 =
          paperCharge 5 (by decide) μ from funext fun r ↦ paperCharge_core 5 (by decide) μ r,
        paperCharge_paperCoreQuotientEquiv_symm]
      exact aOfCharge_chargeOfA a)
    have hquot_eq : ∀ r : Fin 5,
        paperQuotient 5 (by decide) (YoungDiagram.ofPartition (μ.toPartition hcardμ)) r =
          YoungDiagram.ofPartition (ν r) := fun r ↦ by
      rw [YoungDiagram.ofPartition_toPartition, paperQuotient_paperCoreQuotientEquiv_symm]
    have hs_eq : (toTriple (μ.toPartition hcardμ)).2.1 = s := funext fun r ↦ Fin.ext (by
      change (paperQuotient 5 (by decide)
        (YoungDiagram.ofPartition (μ.toPartition hcardμ)) r).card = (s r).1
      rw [hquot_eq r, YoungDiagram.card_ofPartition])
    have hinner : ∀ {s₁ s₂ : Fin 5 → Fin (n + 2)}
        {f₁ : ∀ r : Fin 5, Nat.Partition (s₁ r).1} {f₂ : ∀ r : Fin 5, Nat.Partition (s₂ r).1},
        s₁ = s₂ →
        (∀ r : Fin 5, YoungDiagram.ofPartition (f₁ r) = YoungDiagram.ofPartition (f₂ r)) →
        (⟨s₁, f₁⟩ : Σ s : Fin 5 → Fin (n + 2), (r : Fin 5) → Nat.Partition (s r).1) =
          ⟨s₂, f₂⟩ := by
      rintro s₁ _ f₁ f₂ rfl hf
      exact Sigma.ext rfl (heq_of_eq (funext fun r ↦ YoungDiagram.ofPartition_injective (hf r)))
    exact Sigma.ext ha_eq (heq_of_eq (hinner hs_eq fun r ↦ by
      dsimp only [toTriple]; rw [YoungDiagram.ofPartition_toPartition, hquot_eq r]))
  · let μ := YoungDiagram.ofPartition p
    have hcardμ : μ.card = 5 * n + 4 := YoungDiagram.card_ofPartition p
    have hcrank : partFiveCoreCrank p = linL (toTriple p).1.1 := by
      rw [partFiveCoreCrank_def]; exact fiveCoreCrank_eq_linL (by omega : μ.card % 5 = 4)
    have hbg : partBgRank p =
        betaCharge (chargeOfA (toTriple p).1.1) +
          ∑ r : Fin 5, sigmaCharge (chargeOfA (toTriple p).1.1) r *
            partBgRank ((toTriple p).2.2 r) := by
      rw [partBgRank_def, bgRank_five_decomposition μ]
      have hc : paperCharge 5 (by decide) μ = chargeOfA (toTriple p).1.1 := by
        change paperCharge 5 (by decide) (YoungDiagram.ofPartition p) = _
        rw [← htoYD_toTriple p]; exact paperCharge_paperCoreQuotientEquiv_symm 5 (by decide) _ _
      rw [hc]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
      rw [partBgRank_def]; dsimp only [toTriple]; rw [YoungDiagram.ofPartition_toPartition]
    rw [hcrank, hbg]

/-- Lattice-sum enumeration identity $\widetilde\Psi(u, z, q) = \Psi(u, z, q)$. -/
theorem latticePsi_eq_jointSeries : latticePsi = jointSeries := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero => rw [latticePsi_def, coeff_latticeSeries_zero, coeff_jointSeries_zero]
  | succ n =>
    have hmain := latticeSum_coreQuotient_eq (fun _ ↦ True) bgSeriesPlus
      (fun k ↦ by
        rw [bgSeriesPlus_def, PowerSeries.coeff_mk,
          Finset.filter_true_of_mem (fun _ _ ↦ trivial)]) n
    simp only [Finset.filter_true_of_mem (fun _ _ ↦ fun _ ↦ trivial)] at hmain
    rw [latticePsi_def, jointSeries_def, PowerSeries.coeff_mk]
    simpa only [phiOfA_def, bgSeriesMinus_def] using hmain

/-- Ten-core numerator lattice identity $\Omega = D(q)^{10} \Psi$. -/
theorem latticeOmega_eq_tenCoreSeries : latticeOmega = tenCoreSeries := by
  rw [tenCoreSeries_def, ← latticePsi_eq_jointSeries, latticePsi_def, mul_latticeSeries,
    latticeOmega_def]
  refine latticeSeries_congr fun a ↦ ?_
  have hD : eulerDUZQ ^ 10 = liftUQToUZQ (eulerDUQ ^ 10) := by
    rw [eulerDUZQ_def, eulerDUQ_def, liftZToUZQ_def, RingHom.comp_apply, map_pow]
  rw [hD, ← mul_assoc, ← map_mul, eulerDUQ_pow_ten_mul_phiOfA a.2]

/-- The ten-core numerator series $\Omega = D(q)^{10} \Psi$ has nonnegative coefficients. -/
theorem isNonnegUZQ_tenCoreSeries : IsNonnegUZQ tenCoreSeries := by
  rw [← latticeOmega_eq_tenCoreSeries, latticeOmega_def]
  exact isNonnegUZQ_latticeSeries fun a ↦
    isNonnegUZQ_mul (isNonnegUZQ_liftUQToUZQ (isNonnegUQ_thetaOfA a.1))
      (isNonnegUZQ_liftLaurentZToUZQ (isNonnegLaurent_T _))

/-! ### Proposition `prop:ten-core`: ten-core criterion, ten-runner charges, and numerator -/

private lemma isCore_iff_shiftedBetaSet_sub_mem {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) (d : ℤ) :
    μ.IsCore p ↔ ∀ x ∈ μ.shiftedBetaSet d, x - (p : ℤ) ∈ μ.shiftedBetaSet d := by
  rw [YoungDiagram.isCore_iff_intBetaNumber_sub_mem hp]
  refine ⟨fun h x hx ↦ ?_, fun h i ↦ ?_⟩
  · rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hx with ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i; exact YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨j, by linarith⟩
  · have hx := h (μ.intBetaNumber i + d) (YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨i, rfl⟩)
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hx with ⟨j, hj⟩; exact ⟨j, by linarith⟩

/-- A partition is a $10$-core if and only if each of its five $5$-quotient partitions is a
$2$-core. -/
theorem isCore_ten_iff_fiveQuotient_isCore_two (μ : YoungDiagram) :
    μ.IsCore 10 ↔ ∀ r : Fin 5, (paperQuotient 5 (by decide) μ r).IsCore 2 := by
  rw [isCore_iff_shiftedBetaSet_sub_mem (by decide) μ (-1), ← paperBetaSet_def]
  constructor
  · intro h r
    rw [isCore_iff_shiftedBetaSet_sub_mem (by decide) _ (paperCharge 5 (by decide) μ r - 1),
      ← paperRunner_eq_shiftedBetaSet 5 (by decide) μ r]
    intro k hk; rw [mem_paperRunner_iff] at hk ⊢
    have hsub := h ((r.1 : ℤ) + 5 * k) (by simpa using hk)
    simpa [show (r.1 : ℤ) + 5 * (k - 2) = (r.1 : ℤ) + 5 * k - 10 by ring] using hsub
  · intro h x hx
    have hr0 : 0 ≤ x % 5 := Int.emod_nonneg x (by omega)
    have hrlt : (x % 5).toNat < 5 := by
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < 5); omega
    let r : Fin 5 := ⟨(x % 5).toNat, hrlt⟩
    let k : ℤ := x / 5
    have hxk : (r.1 : ℤ) + 5 * k = x := by
      change ((x % 5).toNat : ℤ) + 5 * (x / 5) = x
      rw [Int.toNat_of_nonneg hr0, add_comm]; exact Int.mul_ediv_add_emod x 5
    have hcore := (isCore_iff_shiftedBetaSet_sub_mem (by decide) _
      (paperCharge 5 (by decide) μ r - 1)).mp (h r)
    rw [← paperRunner_eq_shiftedBetaSet 5 (by decide) μ r] at hcore
    have hk2 := hcore k (by rw [mem_paperRunner_iff]; simpa [hxk] using hx)
    rw [mem_paperRunner_iff] at hk2
    simpa [show (r.1 : ℤ) + 5 * (k - 2) = x - 10 by linarith] using hk2

private lemma card_mayaCutoffFinset_shiftedBetaSet_local (d : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ d - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + d ≤ B) :
    ((Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B).card : ℤ) = d - M + 1 := by
  have heq : Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B =
      (Finset.range (d - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + d) := by
    ext q
    simp only [Abacus.mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hqM, _⟩, ⟨i, hi⟩⟩
      refine ⟨i, ?_, hi⟩
      by_contra hge; rw [← hi, μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
    · rintro ⟨i, hi, rfl⟩
      have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
      simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _
    (fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)), Finset.card_range]; omega

/-- Splitting a single $a$-runner into $b$ runners of the $(a b)$-abacus sums their charges. -/
theorem paperCharge_mul_eq_sum (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (μ : YoungDiagram)
    (r : Fin a) :
    paperCharge a ha μ r =
      ∑ j : Fin b,
        paperCharge (a * b) (by nlinarith) μ ⟨r.1 + a * j.1, by nlinarith [r.2, j.2]⟩ := by
  have hab : 1 ≤ a * b := by nlinarith
  let idx : Fin b → Fin (a * b) := fun j ↦ ⟨r.1 + a * j.1, by nlinarith [r.2, j.2]⟩
  let lo : Fin b → ℤ := fun j ↦
    (paperCharge (a * b) hab μ (idx j) - 1) - ((paperQuotient (a * b) hab μ (idx j)).colLen 0 : ℤ)
  let hi : Fin b → ℤ := fun j ↦
    ((paperQuotient (a * b) hab μ (idx j)).rowLen 0 : ℤ) + (paperCharge (a * b) hab μ (idx j) - 1)
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  let M : ℤ := min (Finset.univ.inf' hne lo)
    (min ((paperCharge a ha μ r - 1) - ((paperQuotient a ha μ r).colLen 0 : ℤ)) (-1))
  let B : ℤ := max (Finset.univ.sup' hne hi)
    (max (((paperQuotient a ha μ r).rowLen 0 : ℤ) + (paperCharge a ha μ r - 1)) 0)
  have hMneg : M ≤ -1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBnn : 0 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMa : (b : ℤ) * M ≤ (paperCharge a ha μ r - 1) - ((paperQuotient a ha μ r).colLen 0 : ℤ) :=
    le_trans (by nlinarith) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hBa : ((paperQuotient a ha μ r).rowLen 0 : ℤ) + (paperCharge a ha μ r - 1) ≤
      (b : ℤ) * B + (b : ℤ) - 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by nlinarith)
  have hcard_bij :
      (Abacus.mayaCutoffFinset (paperRunner a μ r) ((b : ℤ) * M)
          ((b : ℤ) * B + (b : ℤ) - 1)).card =
        ∑ j : Fin b, (Abacus.mayaCutoffFinset (paperRunner (a * b) μ (idx j)) M B).card := by
    rw [← Finset.card_sigma]; symm
    refine Finset.card_bij (fun x _ ↦ (b : ℤ) * x.2 + (x.1.1 : ℤ))
      (fun x hx ↦ ?_) (fun x _ y _ heq ↦ ?_) (fun k hk ↦ ?_)
    · rcases x with ⟨j, m⟩
      rw [Finset.mem_sigma, Abacus.mem_mayaCutoffFinset] at hx
      rw [Abacus.mem_mayaCutoffFinset, mem_paperRunner_iff]
      have hjlt : (j.1 : ℤ) < (b : ℤ) := by exact_mod_cast j.2
      have hm := mem_paperRunner_iff.mp hx.2.2
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      convert hm using 1; dsimp only [idx]; push_cast; ring
    · rcases x with ⟨j₁, m₁⟩; rcases y with ⟨j₂, m₂⟩; dsimp only at heq
      have hj₁ : (j₁.1 : ℤ) < (b : ℤ) := by exact_mod_cast j₁.2
      have hj₂ : (j₂.1 : ℤ) < (b : ℤ) := by exact_mod_cast j₂.2
      have hmod := congrArg (· % (b : ℤ)) heq
      rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by omega) hj₁, Int.emod_eq_of_lt (by omega) hj₂] at hmod
      obtain rfl : j₁ = j₂ := Fin.ext (by omega)
      exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0) (by linarith)))
    · rw [Abacus.mem_mayaCutoffFinset, mem_paperRunner_iff] at hk
      have hr0 : 0 ≤ k % (b : ℤ) := Int.emod_nonneg k (by omega)
      have hrlt : (k % (b : ℤ)).toNat < b := by
        have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < b); omega
      let j : Fin b := ⟨(k % (b : ℤ)).toNat, hrlt⟩
      let m : ℤ := k / (b : ℤ)
      have hkm : (b : ℤ) * m + (j.1 : ℤ) = k := by
        change (b : ℤ) * (k / (b : ℤ)) + ((k % (b : ℤ)).toNat : ℤ) = k
        rw [Int.toNat_of_nonneg hr0]; exact Int.mul_ediv_add_emod k (b : ℤ)
      have hjlt : (j.1 : ℤ) < (b : ℤ) := by exact_mod_cast j.2
      have hmM : M ≤ m := by
        by_contra hlt; have := mul_le_mul_of_nonneg_left (by omega : m ≤ M - 1)
          (by omega : (0 : ℤ) ≤ b); linarith
      have hmB : m ≤ B := by
        by_contra hgt; have := mul_le_mul_of_nonneg_left (by omega : B + 1 ≤ m)
          (by omega : (0 : ℤ) ≤ b); linarith
      refine ⟨⟨j, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Abacus.mem_mayaCutoffFinset.mpr ⟨⟨hmM, hmB⟩, mem_paperRunner_iff.mpr ?_⟩⟩, hkm⟩
      have hk' := hk.2; rw [← hkm] at hk'
      convert hk' using 1; dsimp only [idx]; push_cast; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hcard_bij
  rw [Nat.cast_sum, paperRunner_eq_shiftedBetaSet a ha μ r,
    card_mayaCutoffFinset_shiftedBetaSet_local _ _ hMa hBa] at hcast
  have hrhs : ∀ j : Fin b,
      ((Abacus.mayaCutoffFinset (paperRunner (a * b) μ (idx j)) M B).card : ℤ) =
        paperCharge (a * b) hab μ (idx j) - M := fun j ↦ by
    rw [paperRunner_eq_shiftedBetaSet (a * b) hab μ (idx j),
      card_mayaCutoffFinset_shiftedBetaSet_local _ _
        (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ j)))
        (le_trans (Finset.le_sup' (f := hi) (Finset.mem_univ j)) (le_max_left _ _))]
    ring
  simp_rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcast
  linarith

/-- Five-runner charges as sums of paired ten-runner charges: $c_r = d_r + d_{r+5}$. -/
theorem paperCharge_five_eq_sum_ten (μ : YoungDiagram) (r : Fin 5) :
    paperCharge 5 (by decide) μ r =
      paperCharge 10 (by decide) μ ⟨r.1, by omega⟩ +
        paperCharge 10 (by decide) μ ⟨r.1 + 5, by omega⟩ := by
  have h := paperCharge_mul_eq_sum 5 2 (by decide) (by decide) μ r
  rw [Fin.sum_univ_two] at h; simpa using h

/-- Even-indexed ten-runner charge formula for BG-rank:
$\mathrm{BG}(\mu) = \sum_{r=0}^4 d_{2r}(\mu)$. -/
theorem bgRank_eq_sum_ten_charges (μ : YoungDiagram) :
    bgRank μ = ∑ r : Fin 5, paperCharge 10 (by decide) μ ⟨2 * r.1, by omega⟩ := by
  have h := paperCharge_mul_eq_sum 2 5 (by decide) (by decide) μ 0
  rw [paperCharge_two_zero] at h; simpa using h

/-- Alternating ten-runner charge formula for BG-rank:
$2 \, \mathrm{BG}(\mu) = \sum_{r=0}^9 (-1)^r d_r(\mu)$. -/
theorem two_mul_bgRank_eq_sum_ten_charges (μ : YoungDiagram) :
    2 * bgRank μ =
      ∑ r : Fin 10, negOnePow (r.1 : ℤ) * paperCharge 10 (by decide) μ r := by
  have heven := paperCharge_mul_eq_sum 2 5 (by decide) (by decide) μ 0
  have hodd := paperCharge_mul_eq_sum 2 5 (by decide) (by decide) μ 1
  rw [paperCharge_two_zero] at heven; rw [paperCharge_two_one] at hodd
  let e : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
    { toFun := Sum.elim (fun r ↦ ⟨2 * r.1, by omega⟩) (fun r ↦ ⟨1 + 2 * r.1, by omega⟩)
      invFun := fun r ↦
        if r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩ else Sum.inr ⟨r.1 / 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with r | r
        · simp only [Sum.elim_inl, show (2 * r.1) % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]
          exact Fin.ext (by dsimp; omega)
        · simp only [Sum.elim_inr, show ¬ (1 + 2 * r.1) % 2 = 0 by omega, ↓reduceIte,
            Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun r ↦ by
        dsimp only
        by_cases h0 : r.1 % 2 = 0
        · simp only [h0, ↓reduceIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
        · simp only [h0, ↓reduceIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hL : ∑ r : Fin 5, negOnePow ((e (Sum.inl r)).1 : ℤ) *
      paperCharge 10 (by decide) μ (e (Sum.inl r)) = bgRank μ := by
    rw [heven]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpar : negOnePow ((e (Sum.inl r)).1 : ℤ) = 1 := by
      change negOnePow ((2 * r.1 : ℕ) : ℤ) = 1
      rw [Nat.cast_mul, Nat.cast_ofNat, negOnePow_two_mul]
    rw [hpar, one_mul]; congr 1; exact Fin.ext (by dsimp [e]; omega)
  have hR : ∑ r : Fin 5, negOnePow ((e (Sum.inr r)).1 : ℤ) *
      paperCharge 10 (by decide) μ (e (Sum.inr r)) = bgRank μ := by
    have hneg : ∑ r : Fin 5, -paperCharge 10 (by decide) μ (e (Sum.inr r)) = bgRank μ := by
      rw [Finset.sum_neg_distrib]
      have : ∑ r : Fin 5, paperCharge 10 (by decide) μ (e (Sum.inr r)) = -bgRank μ := hodd.symm
      linarith
    rw [← hneg]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpar : negOnePow ((e (Sum.inr r)).1 : ℤ) = -1 := by
      change negOnePow ((1 + 2 * r.1 : ℕ) : ℤ) = -1
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, negOnePow_add,
        negOnePow_one, negOnePow_two_mul, mul_one]
    rw [hpar, neg_one_mul]
  rw [hL, hR]; ring

/-- Passage to the ten-core preserves BG-rank. -/
theorem bgRank_eq_bgRank_tenCore (μ : YoungDiagram) :
    bgRank μ = bgRank (paperCore 10 (by decide) μ).1 := by
  rw [bgRank_eq_sum_ten_charges μ, bgRank_eq_sum_ten_charges (paperCore 10 (by decide) μ).1]
  exact Finset.sum_congr rfl fun _ _ ↦ (paperCharge_core 10 (by decide) μ _).symm

/-- Passage to the ten-core preserves the integer five-core crank. -/
theorem fiveCoreCrank_eq_fiveCoreCrank_tenCore (μ : YoungDiagram) :
    fiveCoreCrank μ = fiveCoreCrank (paperCore 10 (by decide) μ).1 := by
  rw [fiveCoreCrank_eq_charges μ, fiveCoreCrank_eq_charges (paperCore 10 (by decide) μ).1]
  have h5 : ∀ r : Fin 5,
      paperCharge 5 (by decide) μ r =
        paperCharge 5 (by decide) (paperCore 10 (by decide) μ).1 r := fun r ↦ by
    rw [paperCharge_five_eq_sum_ten μ r,
      paperCharge_five_eq_sum_ten (paperCore 10 (by decide) μ).1 r,
      paperCharge_core 10 (by decide) μ, paperCharge_core 10 (by decide) μ]
  rw [h5 1, h5 2, h5 4]

private lemma coeff_thetaS_eq_sum_twoCore (k : ℕ) :
    thetaS.coeff k =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter (fun p ↦ p.IsCore 2),
        LaurentPolynomial.T (partBgRank p) := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, laurent_coeff_sum_eq]
  simp_rw [LaurentPolynomial.T_apply]
  have hcard :
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter (fun p ↦ p.IsCore 2),
          if partBgRank p = j then (1 : ℤ) else 0) =
        (((Finset.univ : Finset (Nat.Partition k)).filter
            (fun p ↦ p.IsCore 2 ∧ partBgRank p = j)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  let c₀ : ZeroSumCharge 2 := ⟨![j, -j], by simp [Fin.sum_univ_two]⟩
  have hcore_card : (((coreChargeEquiv 2 (by decide)).symm c₀).1.card : ℤ) =
      j * (2 * j - 1) := by
    have h2 := two_mul_card_coreChargeEquiv_symm 2 (by decide) c₀
    simp only [c₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
      Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add, Nat.cast_ofNat] at h2
    nlinarith
  have hcore_bg : bgRank ((coreChargeEquiv 2 (by decide)).symm c₀).1 = j := by
    rw [← paperCharge_two_zero, paperCharge_coreChargeEquiv_symm]; simp [c₀]
  by_cases hj : j * (2 * j - 1) = (k : ℤ)
  · simp only [hj, ↓reduceIte]
    have hcard_eq : ((coreChargeEquiv 2 (by decide)).symm c₀).1.card = k := by omega
    let p₀ : Nat.Partition k := ((coreChargeEquiv 2 (by decide)).symm c₀).1.toPartition hcard_eq
    have huniq :
        (Finset.univ : Finset (Nat.Partition k)).filter
            (fun p ↦ p.IsCore 2 ∧ partBgRank p = j) = {p₀} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Nat.Partition.isCore_iff, YoungDiagram.ofPartition_toPartition]
           exact ((coreChargeEquiv 2 (by decide)).symm c₀).2,
        by rw [partBgRank_def, YoungDiagram.ofPartition_toPartition]; exact hcore_bg⟩,
        fun p hp ↦ ?_⟩
      rw [Finset.mem_filter] at hp
      apply YoungDiagram.ofPartition_injective; rw [YoungDiagram.ofPartition_toPartition]
      have hch : coreChargeEquiv 2 (by decide)
          ⟨YoungDiagram.ofPartition p, Nat.Partition.isCore_iff.mp hp.2.1⟩ = c₀ := by
        rw [coreChargeEquiv_apply]; refine Subtype.ext (funext fun r ↦ ?_); fin_cases r
        · simp only [c₀, Fin.zero_eta, Matrix.cons_val_zero]
          rw [paperCharge_two_zero, ← partBgRank_def, hp.2.2]
        · simp only [c₀, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [paperCharge_two_one, ← partBgRank_def, hp.2.2]
      exact congrArg Subtype.val ((Equiv.eq_symm_apply (coreChargeEquiv 2 (by decide))).mpr hch)
    rw [huniq, Finset.card_singleton, Nat.cast_one]
  · simp only [hj, ↓reduceIte]
    have hempty :
        (Finset.univ : Finset (Nat.Partition k)).filter
            (fun p ↦ p.IsCore 2 ∧ partBgRank p = j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; rw [Finset.mem_filter] at hp
      have hcore := card_twoCore_eq (Nat.Partition.isCore_iff.mp hp.2.1)
      rw [YoungDiagram.card_ofPartition, ← partBgRank_def, hp.2.2] at hcore; exact hj hcore.symm
    rw [hempty, Finset.card_empty, Nat.cast_zero]

@[simp]
lemma coeff_tenCoreSeries_zero : tenCoreSeries.coeff 0 = 0 := by
  rw [← latticeOmega_eq_tenCoreSeries, latticeOmega_def, coeff_latticeSeries_zero]

/-- Generating series identity for the ten-core numerator $\Omega(u, z, q)$. -/
theorem tenCoreSeries_eq_tenCore_sum (n : ℕ) :
    tenCoreSeries.coeff (n + 1) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter (fun p ↦ p.IsCore 10),
        LaurentPolynomial.T (partBgRank p) *
          LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) := by
  have hmain := latticeSum_coreQuotient_eq (fun μ ↦ μ.IsCore 2) thetaS
    (fun k ↦ by simpa only [Nat.Partition.isCore_iff] using coeff_thetaS_eq_sum_twoCore k) n
  have htheta : ∀ a : LatticeA,
      PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a.1))) *
          (∏ r : Fin 5,
            if sigmaCharge (chargeOfA a.1) r = 1 then thetaS else invertU thetaS) =
        thetaOfA a.1 := fun a ↦ by
    rw [betaCharge_chargeOfA a.2, thetaOfA_def, thetaK_def, thetaU_def, ← thetaSInv_def]
    have hprod :
        (∏ r : Fin 5, if sigmaCharge (chargeOfA a.1) r = 1 then thetaS else thetaSInv) =
          ∏ i : Fin 5, if edgeSign a.1 i = 1 then thetaS else thetaSInv := by
      simp_rw [sigmaCharge_chargeOfA_eq_edgeSign_perm a.2]
      exact Equiv.prod_comp edgePerm (fun i ↦ if edgeSign a.1 i = 1 then thetaS else thetaSInv)
    rw [hprod, prod_ite_edgeSign, mul_assoc]
  rw [← latticeOmega_eq_tenCoreSeries, latticeOmega_def]
  have heq :
      (latticeSeries fun a ↦
        liftUQToUZQ (thetaOfA a.1) * liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1))) =
      latticeSeries fun a ↦
        liftUQToUZQ
            (PowerSeries.C (LaurentPolynomial.T (betaCharge (chargeOfA a.1))) *
              ∏ r : Fin 5,
                if sigmaCharge (chargeOfA a.1) r = 1 then thetaS else invertU thetaS) *
          liftLaurentZToUZQ (LaurentPolynomial.T (linL a.1)) :=
    latticeSeries_congr fun a ↦ by rw [htheta a]
  rw [heq, hmain]
  have hfilt :
      (Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter
          (fun p ↦ ∀ r : Fin 5,
            (paperQuotient 5 (by decide) (YoungDiagram.ofPartition p) r).IsCore 2) =
        (Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter (fun p ↦ p.IsCore 10) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.isCore_iff,
      isCore_ten_iff_fiveQuotient_isCore_two]
  rw [hfilt]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Papers.arxiv_2610_28186
