module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.Foundations

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Further `+1/4` `q`-Analogues via `EKHAD`-Normalization (Section 4.3 and Examples 23--34)

This module formalizes under standard Lean axioms the second multiparameter `+1/4`
convergence-rate `q`-WZ transformation from Section 4.3 and Section 3.2 of John M. Campbell's
paper *"The construction of
$q$-analogues via $_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`):

1. **Section 4.3 `q`-WZ theorem (`theoremsecondquarter_alg`, `theoremsecondquarter`,
   `theoremsecondquarter_complex`)**: applying `EKHAD`-normalization to
   `F(n, k) = q^k (α q^n, β q^n; q)_k / (γ q^n, δ q^(2n); q)_k` produces a complete `q`-WZ pair
   `(secondQuarterFbar, secondQuarterGbar)` on `1 < ‖q‖` whenever `‖α * β * q‖ < ‖γ * δ‖`,
   transforming `(1 - δ)(α β q - γ δ) ₃ϕ₂(α, β, q; γ, δ | q; q)` into an accelerated `+1/4`
   `q`-series with 6-term `q`-polynomial `secondQuarterPolyAlg`.
2. **Section 3.2(b) / Example 23 (`qAnalogue_fabry_guillera_second`)**: the second new
   `q`-analogue of the Fabry--Guillera `π^2 / 4` formula over any complete normed field `𝕜` with
   `1 < ‖q‖`, obtained by specializing `theoremsecondquarter_alg` at `(q^2, q^2, q^3, q^4)` in
   base `q^2`.
3. **Examples 24--34 `q`-specializations (`qAnalogue_ex24`, `qAnalogue_ex25_repaired`,
   `qAnalogue_ex26` .. `qAnalogue_ex34`)**: all eleven exterior-disk (`1 < q : ℝ`) `q`-analogues
   associated with the Ramanujan-type series of Section 4.3.

## Main declarations

* `Papers.arxiv_2602_14314.secondQuarterPolyAlg`,
  `Papers.arxiv_2602_14314.theoremsecondquarter_alg`,
  `Papers.arxiv_2602_14314.theoremsecondquarter`,
  `Papers.arxiv_2602_14314.theoremsecondquarter_complex`.
* `Papers.arxiv_2602_14314.qAnalogue_fabry_guillera_second`.
* `Papers.arxiv_2602_14314.qAnalogue_ex24`,
  `Papers.arxiv_2602_14314.qAnalogue_ex25_repaired`,
  `Papers.arxiv_2602_14314.qAnalogue_ex26` .. `Papers.arxiv_2602_14314.qAnalogue_ex34`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{subFabryGuillera}` (lines 535--548) and Section 4.3 Example 23 (lines 1305--1309):
    `qAnalogue_fabry_guillera_second`.
  - `\label{suqqqqbqqquqqaqrqtqer}`, `\label{Fsecondquarter}` (lines 1276--1303):
    `secondQuarterPolyAlg`, `secondQuarterFbar`, `secondQuarterRbar`, `secondQuarterGbar`,
    `theoremsecondquarter_alg`, `theoremsecondquarter`, `theoremsecondquarter_complex`.
  - Section 4.3 Examples 24--34 (lines 1311--1418):
    `qAnalogue_ex24`, `qAnalogue_ex25_repaired`, `qAnalogue_ex26` .. `qAnalogue_ex34`.

## Formalization Notes

* Section 4.3 Example 25 (`arXiv:2602.14314v1`, lines 1321--1328): the prose states
  `Setting (a, b, c, d) = (-1/2, 1/3, 1, 1/6)` (duplicating Example 34's parameter tuple, whose
  `q → 1` specialization gives Example 34's negative sum `-√3 Γ(1/3)^6 / (2^(14/3) π^3)`), whereas
  the displayed Ramanujan-type formula `8 √3 / 3 = ∑_{n ≥ 0} (1/4)^n [-1/2, 1/6, 5/6; 2/3, 1,
  5/3]_n (18n + 5)` arises from swapping `b` and `d` to `(a, b, c, d) = (-1/2, 1/6, 1, 1/3)`.
  Formalized at `(-1/2, 1/6, 1, 1/3)` as `qAnalogue_ex25_repaired`; see
  `README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Section 4.3 Multiparameter `q`-WZ Theorem -/

section TheoremSecondQuarterQ

/-- The 6-term `q`-polynomial factor `p(n)` produced by `EKHAD`-normalization of the Section 4.3
seed `F(n, k) = q^k (α q^n, β q^n; q)_k / (γ q^n, δ q^(2n); q)_k`, expressed in algebraic
parameters `α = q^a, β = q^b, γ = q^c, δ = q^d`. -/
def secondQuarterPolyAlg {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) : R :=
  δ * q - γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) +
    α * β * q + γ * δ ^ 2 * q ^ (3 * n)

theorem secondQuarterPolyAlg_def {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) :
    secondQuarterPolyAlg α β γ δ q n =
      δ * q - γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) +
        α * β * q + γ * δ ^ 2 * q ^ (3 * n) := by
  rfl

/-- Normalized bivariate sequence `\overline{F}(n, k; q)` obtained by `EKHAD`-normalization of
`\eqref{Fsecondquarter}`. -/
noncomputable def secondQuarterFbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  q ^ n *
    (q ^ k *
      (TauCeti.qPochhammer (α * q ^ n) q k * TauCeti.qPochhammer (β * q ^ n) q k /
        (TauCeti.qPochhammer (γ * q ^ n) q k * TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
    (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
      TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
      (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q (2 * n) *
        TauCeti.qPochhammer (γ * δ / (α * β * q)) q n))

theorem secondQuarterFbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    secondQuarterFbar α β γ δ q n k =
      q ^ n *
        (q ^ k *
          (TauCeti.qPochhammer (α * q ^ n) q k * TauCeti.qPochhammer (β * q ^ n) q k /
            (TauCeti.qPochhammer (γ * q ^ n) q k * TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
        (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
          TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
          (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q (2 * n) *
            TauCeti.qPochhammer (γ * δ / (α * β * q)) q n)) := by
  rfl

/-- `q`-WZ rational certificate `\overline{R}(n, k; q)` for `secondQuarterFbar`. -/
noncomputable def secondQuarterRbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  (δ * q * (q⁻¹) ^ k +
    (-γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) + α * β * q) +
    γ * δ ^ 2 * q ^ (3 * n) * q ^ k) /
    ((α * β * q - γ * δ * q ^ n) * (1 - δ * q ^ (2 * n + k)))

theorem secondQuarterRbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    secondQuarterRbar α β γ δ q n k =
      (δ * q * (q⁻¹) ^ k +
        (-γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) + α * β * q) +
        γ * δ ^ 2 * q ^ (3 * n) * q ^ k) /
        ((α * β * q - γ * δ * q ^ n) * (1 - δ * q ^ (2 * n + k))) := by
  rfl

/-- Companion bivariate sequence `\overline{G}(n, k; q)` for `secondQuarterFbar`. -/
noncomputable def secondQuarterGbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  secondQuarterRbar α β γ δ q n k * secondQuarterFbar α β γ δ q n k

theorem secondQuarterGbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    secondQuarterGbar α β γ δ q n k =
      secondQuarterRbar α β γ δ q n k * secondQuarterFbar α β γ δ q n k := by
  rfl

private lemma qPochhammer_mul_shift_succ {R : Type*} [CommRing R] (x q : R) (n k : ℕ) :
    TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (x * q ^ (n + 1)) q k =
      TauCeti.qPochhammer x q n * TauCeti.qPochhammer (x * q ^ n) q k *
        (1 - x * q ^ (n + k)) := by
  rw [← TauCeti.qPochhammer_add x q (n + 1) k, ← TauCeti.qPochhammer_add x q n k,
    show n + 1 + k = (n + k) + 1 by omega, TauCeti.qPochhammer_succ]

private lemma qPochhammer_two_mul_shift_succ {R : Type*} [CommRing R] (x q : R) (n k : ℕ) :
    TauCeti.qPochhammer x q (2 * (n + 1)) * TauCeti.qPochhammer (x * q ^ (2 * (n + 1))) q k =
      TauCeti.qPochhammer x q (2 * n) * TauCeti.qPochhammer (x * q ^ (2 * n)) q k *
        (1 - x * q ^ (2 * n + k)) * (1 - x * q ^ (2 * n + k + 1)) := by
  rw [← TauCeti.qPochhammer_add x q (2 * (n + 1)) k, ← TauCeti.qPochhammer_add x q (2 * n) k,
    show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
    TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]

private lemma secondQuarter_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer (γ * q ^ n) q k ≠ 0 ∧
      TauCeti.qPochhammer (δ * q ^ (2 * n)) q k ≠ 0 ∧
      TauCeti.qPochhammer γ q n ≠ 0 ∧
      TauCeti.qPochhammer δ q (2 * n) ≠ 0 ∧
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q n ≠ 0 ∧
      α * β * q - γ * δ * q ^ n ≠ 0 := by
  have hgn : TauCeti.qPochhammer (γ * q ^ n) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    apply hγ (n + j)
    rw [pow_add, ← mul_assoc, hj, sub_self]
  have hdn : TauCeti.qPochhammer (δ * q ^ (2 * n)) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    apply hδ (2 * n + j)
    rw [pow_add, ← mul_assoc, hj, sub_self]
  have hg : TauCeti.qPochhammer γ q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    exact fun j _ ↦ (sub_ne_zero.mp (hγ j)).symm
  have hd : TauCeti.qPochhammer δ q (2 * n) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    exact fun j _ ↦ (sub_ne_zero.mp (hδ j)).symm
  have hgd : TauCeti.qPochhammer (γ * δ / (α * β * q)) q n ≠ 0 := by
    simpa only [pow_zero, mul_one, pow_one] using qPochhammer_div_mul_pow_ne_zero hq habcd 0 1 n
  have hsub : α * β * q - γ * δ * q ^ n ≠ 0 := by
    intro h0
    have heq : ‖α * β * q‖ = ‖γ * δ * q ^ n‖ := by rw [sub_eq_zero.mp h0]
    have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ n‖ := by
      rw [norm_mul (γ * δ), norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
    linarith
  exact ⟨hgn, hdn, hg, hd, hgd, hsub⟩

private lemma secondQuarterFbar_k_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    secondQuarterFbar α β γ δ q n (k + 1) =
      ((1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) * q /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)))) *
        secondQuarterFbar α β γ δ q n k := by
  dsimp only [secondQuarterFbar]
  rw [TauCeti.qPochhammer_succ (α * q ^ n) q k, TauCeti.qPochhammer_succ (β * q ^ n) q k,
    TauCeti.qPochhammer_succ (γ * q ^ n) q k, TauCeti.qPochhammer_succ (δ * q ^ (2 * n)) q k,
    mul_assoc α, ← pow_add, mul_assoc β, ← pow_add, mul_assoc γ, ← pow_add,
    mul_assoc δ, ← pow_add, pow_succ q k]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma secondQuarterFbar_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    secondQuarterFbar α β γ δ q (n + 1) k =
      (q * (1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) *
        (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)) *
          (1 - δ * q ^ (2 * n + k + 1)) * (1 - (γ * δ / (α * β * q)) * q ^ n))) *
        secondQuarterFbar α β γ δ q n k := by
  have hrew : ∀ m : ℕ, secondQuarterFbar α β γ δ q m k =
      q ^ m * q ^ k *
        ((TauCeti.qPochhammer α q m * TauCeti.qPochhammer (α * q ^ m) q k) *
          (TauCeti.qPochhammer β q m * TauCeti.qPochhammer (β * q ^ m) q k) *
          TauCeti.qPochhammer (δ / α) q m * TauCeti.qPochhammer (δ / β) q m) /
        ((TauCeti.qPochhammer γ q m * TauCeti.qPochhammer (γ * q ^ m) q k) *
          (TauCeti.qPochhammer δ q (2 * m) * TauCeti.qPochhammer (δ * q ^ (2 * m)) q k) *
          TauCeti.qPochhammer (γ * δ / (α * β * q)) q m) := fun m ↦ by
    dsimp only [secondQuarterFbar]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew (n + 1), hrew n,
    qPochhammer_mul_shift_succ α q n k, qPochhammer_mul_shift_succ β q n k,
    qPochhammer_mul_shift_succ γ q n k, qPochhammer_two_mul_shift_succ δ q n k,
    TauCeti.qPochhammer_succ (δ / α) q n, TauCeti.qPochhammer_succ (δ / β) q n,
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q n, pow_succ q n]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma secondQuarter_wz_alg {𝕜 : Type*} [Field 𝕜]
    {α' β' γ' δ' q Y : 𝕜} (hα' : α' ≠ 0) (hβ' : β' ≠ 0) (hq0 : q ≠ 0) (hY : Y ≠ 0)
    (hγY : 1 - γ' * Y ≠ 0) (hδY : 1 - δ' * Y ≠ 0) (hδYq : 1 - δ' * Y * q ≠ 0)
    (hsub : α' * β' * q - γ' * δ' ≠ 0) :
    (q * (1 - α' * Y) * (1 - β' * Y) * (1 - δ' / α') * (1 - δ' / β') /
        ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (1 - γ' * δ' / (α' * β' * q)))) - 1 =
      (((δ' * q * (Y * q)⁻¹ + (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
            γ' * δ' ^ 2 * (Y * q)) /
          ((α' * β' * q - γ' * δ') * (1 - δ' * Y * q))) *
        ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
        (δ' * q * Y⁻¹ + (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
            γ' * δ' ^ 2 * Y) /
          ((α' * β' * q - γ' * δ') * (1 - δ' * Y))) := by
  set D : 𝕜 := (1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (α' * β' * q - γ' * δ')
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hγY hδY) hδYq) hsub
  have hab : α' * β' ≠ 0 := mul_ne_zero hα' hβ'
  have habq : α' * β' * q ≠ 0 := mul_ne_zero hab hq0
  have hL : (q * (1 - α' * Y) * (1 - β' * Y) * (1 - δ' / α') * (1 - δ' / β') /
      ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (1 - γ' * δ' / (α' * β' * q)))) - 1 =
      (q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * (α' - δ') * (β' - δ') - D) / D := by
    have hq_eq : q * (1 - α' * Y) * (1 - β' * Y) * (1 - δ' / α') * (1 - δ' / β') /
        ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (1 - γ' * δ' / (α' * β' * q))) =
        q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * (α' - δ') * (β' - δ') / D := by
      have hs1 : (1 - δ' / α') * α' = α' - δ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hα']
      have hs2 : (1 - δ' / β') * β' = β' - δ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ']
      have hs3 : (1 - γ' * δ' / (α' * β' * q)) * (α' * β' * q) = α' * β' * q - γ' * δ' := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ habq]
      have hden_ne : (1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) *
          (1 - γ' * δ' / (α' * β' * q)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero hγY hδY) hδYq) fun h0 ↦ hsub ?_
        rw [← hs3, h0, zero_mul]
      rw [div_eq_div_iff hden_ne hD]
      dsimp only [D]
      calc
        q * (1 - α' * Y) * (1 - β' * Y) * (1 - δ' / α') * (1 - δ' / β') *
            ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (α' * β' * q - γ' * δ'))
            = q * (1 - α' * Y) * (1 - β' * Y) * (1 - δ' / α') * (1 - δ' / β') *
                ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) *
                  ((1 - γ' * δ' / (α' * β' * q)) * (α' * β' * q))) := by rw [hs3]
        _ = q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * ((1 - δ' / α') * α') * ((1 - δ' / β') * β') *
              ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) *
                (1 - γ' * δ' / (α' * β' * q))) := by ring
        _ = _ := by rw [hs1, hs2]
    rw [hq_eq, div_sub_one hD]
  have hR : (((δ' * q * (Y * q)⁻¹ + (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
          γ' * δ' ^ 2 * (Y * q)) / ((α' * β' * q - γ' * δ') * (1 - δ' * Y * q))) *
        ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
      (δ' * q * Y⁻¹ + (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
          γ' * δ' ^ 2 * Y) / ((α' * β' * q - γ' * δ') * (1 - δ' * Y))) =
      ((δ' * q + Y * q * (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
          γ' * δ' ^ 2 * Y ^ 2 * q ^ 2) * ((1 - α' * Y) * (1 - β' * Y)) -
        (δ' * q + Y * (-γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q) +
          γ' * δ' ^ 2 * Y ^ 2) * ((1 - γ' * Y) * (1 - δ' * Y * q))) / (Y * D) := by
    set C0 : 𝕜 := -γ' * δ' - β' * δ' * q - α' * δ' * q + α' * β' * q
    have ht1 : ((δ' * q * (Y * q)⁻¹ + C0 + γ' * δ' ^ 2 * (Y * q)) /
        ((α' * β' * q - γ' * δ') * (1 - δ' * Y * q))) *
        ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) =
        (δ' * q + Y * q * C0 + γ' * δ' ^ 2 * Y ^ 2 * q ^ 2) * ((1 - α' * Y) * (1 - β' * Y)) /
          (Y * D) := by
      rw [div_mul_div_comm, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hsub hδYq) (mul_ne_zero hγY hδY)) (mul_ne_zero hY hD)]
      dsimp only [D]
      rw [mul_inv]
      calc
        (δ' * q * (Y⁻¹ * q⁻¹) + C0 + γ' * δ' ^ 2 * (Y * q)) * ((1 - α' * Y) * (1 - β' * Y) * q) *
            (Y * ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (α' * β' * q - γ' * δ')))
            = (δ' * q * (Y * Y⁻¹) * (q * q⁻¹) + Y * q * C0 + γ' * δ' ^ 2 * Y ^ 2 * q ^ 2) *
                ((1 - α' * Y) * (1 - β' * Y)) *
                ((α' * β' * q - γ' * δ') * (1 - δ' * Y * q) * ((1 - γ' * Y) * (1 - δ' * Y))) := by
              ring
        _ = _ := by rw [mul_inv_cancel₀ hY, mul_inv_cancel₀ hq0]; ring
    have ht2 : (δ' * q * Y⁻¹ + C0 + γ' * δ' ^ 2 * Y) /
        ((α' * β' * q - γ' * δ') * (1 - δ' * Y)) =
        (δ' * q + Y * C0 + γ' * δ' ^ 2 * Y ^ 2) * ((1 - γ' * Y) * (1 - δ' * Y * q)) /
          (Y * D) := by
      rw [div_eq_div_iff (mul_ne_zero hsub hδY) (mul_ne_zero hY hD)]
      dsimp only [D]
      calc
        (δ' * q * Y⁻¹ + C0 + γ' * δ' ^ 2 * Y) *
            (Y * ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * Y * q) * (α' * β' * q - γ' * δ')))
            = (δ' * q * (Y * Y⁻¹) + Y * C0 + γ' * δ' ^ 2 * Y ^ 2) *
                ((1 - γ' * Y) * (1 - δ' * Y * q)) * ((α' * β' * q - γ' * δ') * (1 - δ' * Y)) := by
              ring
        _ = _ := by rw [mul_inv_cancel₀ hY]; ring
    rw [ht1, ht2, ← div_sub_div_same]
  rw [hL, hR, div_eq_div_iff hD (mul_ne_zero hY hD)]
  dsimp only [D]
  ring

private lemma isWZPair_secondQuarterFbar {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    IsWZPair (secondQuarterFbar α β γ δ q) (secondQuarterGbar α β γ δ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [isWZPair_iff]
  intro n k
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hq2n : q ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hq0
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hα' : α * q ^ n ≠ 0 := mul_ne_zero hα hqn
  have hβ' : β * q ^ n ≠ 0 := mul_ne_zero hβ hqn
  obtain ⟨_, _, _, _, _, hsub_n⟩ := secondQuarter_denom_ne_zero hq habcd hγ hδ n k
  have hsub' : (α * q ^ n) * (β * q ^ n) * q - (γ * q ^ n) * (δ * q ^ (2 * n)) ≠ 0 := by
    have hfac : (α * q ^ n) * (β * q ^ n) * q - (γ * q ^ n) * (δ * q ^ (2 * n)) =
        q ^ (2 * n) * (α * β * q - γ * δ * q ^ n) := by
      rw [show 2 * n = n + n by omega, pow_add]; ring
    rw [hfac]
    exact mul_ne_zero hq2n hsub_n
  have hγY : 1 - (γ * q ^ n) * q ^ k ≠ 0 := by
    rw [mul_assoc, ← pow_add]; exact hγ (n + k)
  have hδY : 1 - (δ * q ^ (2 * n)) * q ^ k ≠ 0 := by
    rw [mul_assoc, ← pow_add]; exact hδ (2 * n + k)
  have hδYq : 1 - (δ * q ^ (2 * n)) * q ^ k * q ≠ 0 := by
    rw [mul_assoc (δ * _), ← pow_succ, mul_assoc, ← pow_add]; exact hδ (2 * n + (k + 1))
  have halg := secondQuarter_wz_alg hα' hβ' hq0 hqk hγY hδY hδYq hsub'
  have hda : (δ * q ^ (2 * n)) / (α * q ^ n) = (δ / α) * q ^ n := by
    rw [show 2 * n = n + n by omega, pow_add]; field_simp [hα, hqn]
  have hdb : (δ * q ^ (2 * n)) / (β * q ^ n) = (δ / β) * q ^ n := by
    rw [show 2 * n = n + n by omega, pow_add]; field_simp [hβ, hqn]
  have hgd : (γ * q ^ n) * (δ * q ^ (2 * n)) / ((α * q ^ n) * (β * q ^ n) * q) =
      (γ * δ / (α * β * q)) * q ^ n := by
    rw [show 2 * n = n + n by omega, pow_add]; field_simp [hα, hβ, hq0, hqn]
  have hR_eq : ∀ m : ℕ,
      ((δ * q ^ (2 * n)) * q * (q ^ m)⁻¹ +
          (-(γ * q ^ n) * (δ * q ^ (2 * n)) - (β * q ^ n) * (δ * q ^ (2 * n)) * q -
            (α * q ^ n) * (δ * q ^ (2 * n)) * q + (α * q ^ n) * (β * q ^ n) * q) +
          (γ * q ^ n) * (δ * q ^ (2 * n)) ^ 2 * q ^ m) /
        (((α * q ^ n) * (β * q ^ n) * q - (γ * q ^ n) * (δ * q ^ (2 * n))) *
          (1 - (δ * q ^ (2 * n)) * q ^ m)) =
      secondQuarterRbar α β γ δ q n m := fun m ↦ by
    dsimp only [secondQuarterRbar]
    rw [inv_pow q m, mul_assoc δ (q ^ (2 * n)) (q ^ m), ← pow_add q (2 * n) m]
    have hnum : (δ * q ^ (2 * n)) * q * (q ^ m)⁻¹ +
        (-(γ * q ^ n) * (δ * q ^ (2 * n)) - (β * q ^ n) * (δ * q ^ (2 * n)) * q -
          (α * q ^ n) * (δ * q ^ (2 * n)) * q + (α * q ^ n) * (β * q ^ n) * q) +
        (γ * q ^ n) * (δ * q ^ (2 * n)) ^ 2 * q ^ m =
        q ^ (2 * n) * (δ * q * (q ^ m)⁻¹ +
          (-γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) + α * β * q) +
          γ * δ ^ 2 * q ^ (3 * n) * q ^ m) := by
      rw [pow_succ q n, show 3 * n = n + 2 * n by omega, pow_add q n (2 * n),
        show 2 * n = n + n by omega, pow_add q n n]
      ring
    have hden : ((α * q ^ n) * (β * q ^ n) * q - (γ * q ^ n) * (δ * q ^ (2 * n))) *
        (1 - δ * q ^ (2 * n + m)) =
        q ^ (2 * n) * ((α * β * q - γ * δ * q ^ n) * (1 - δ * q ^ (2 * n + m))) := by
      rw [show 2 * n = n + n by omega, pow_add q n n]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hq2n]
  have hR_k := hR_eq k
  have hR_k1 := hR_eq (k + 1)
  rw [pow_succ q k, ← mul_assoc (δ * q ^ (2 * n)) (q ^ k) q] at hR_k1
  rw [hda, hdb, hgd, hR_k, hR_k1] at halg
  simp only [mul_assoc α, mul_assoc β, mul_assoc γ, mul_assoc δ, ← pow_add] at halg
  have hstep_n := secondQuarterFbar_succ α β γ δ q n k
  rw [show 2 * n + k + 1 = 2 * n + (k + 1) by omega] at hstep_n
  dsimp only [secondQuarterGbar]
  rw [hstep_n, secondQuarterFbar_k_succ]
  linear_combination halg * secondQuarterFbar α β γ δ q n k

private lemma exists_pos_lower_bound_of_eventually {f : ℕ → ℝ} (hf : ∀ m : ℕ, 0 < f m)
    {M₀ : ℕ} {c : ℝ} (hc : 0 < c) (hev : ∀ m ≥ M₀, c ≤ f m) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ, c₀ ≤ f m := by
  have hfin : ∀ N : ℕ, ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ m < N, c₁ ≤ f m := fun N ↦ by
    induction N with
    | zero => exact ⟨1, zero_lt_one, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
    | succ N ih =>
      obtain ⟨c₁, hc₁, hle⟩ := ih
      refine ⟨min c₁ (f N), lt_min hc₁ (hf N), fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hle m hlt)
      · exact min_le_right _ _
  obtain ⟨c₁, hc₁, hle₁⟩ := hfin M₀
  refine ⟨min c₁ c, lt_min hc₁ hc, fun m ↦ ?_⟩
  rcases lt_or_ge m M₀ with hm | hm
  · exact (min_le_left _ _).trans (hle₁ m hm)
  · exact (min_le_right _ _).trans (hev m hm)

private lemma norm_secondQuarterRbar_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, ‖secondQuarterRbar α β γ δ q n k‖ ≤ M := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi_lt : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  have hqi : ‖q⁻¹‖ ≤ 1 := hqi_lt.le
  obtain ⟨_, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  have hgd_pos : 0 < ‖γ * δ‖ - ‖α * β * q‖ := sub_pos.mpr habcd
  have hev_δ : ∀ᶠ m : ℕ in atTop, ‖q⁻¹‖ ^ m < ‖δ‖ / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q⁻¹) hqi_lt).eventually
      (gt_mem_nhds (half_pos hδ_pos))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_δ
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_lower_bound_of_eventually
    (f := fun m : ℕ ↦ ‖(q⁻¹) ^ m - δ‖)
    (fun m ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hδ m (by
      rw [← heq, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, sub_self])))
    (half_pos hδ_pos)
    (fun m hm ↦ by
      have htri := norm_sub_norm_le δ ((q⁻¹) ^ m)
      rw [norm_sub_rev, norm_pow] at htri
      linarith [hM₀ m hm])
  set Cnum : ℝ := ‖δ * q‖ + ‖γ * δ‖ + ‖β * δ * q‖ + ‖α * δ * q‖ + ‖α * β * q‖ + ‖γ * δ ^ 2‖
  set Cden : ℝ := (‖γ * δ‖ - ‖α * β * q‖) * c₀
  have hCden_pos : 0 < Cden := mul_pos hgd_pos hc₀_pos
  have hCnum_nn : 0 ≤ Cnum := by dsimp only [Cnum]; positivity
  refine ⟨Cnum / Cden, div_nonneg hCnum_nn hCden_pos.le, fun n k ↦ ?_⟩
  have hqi_mul : ∀ m : ℕ, q ^ m * (q⁻¹) ^ m = 1 := fun m ↦ by
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have hrew : secondQuarterRbar α β γ δ q n k =
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
        β * δ * q * (q⁻¹) ^ (2 * n + k) - α * δ * q * (q⁻¹) ^ (2 * n + k) +
        α * β * q * (q⁻¹) ^ (3 * n + k) + γ * δ ^ 2) /
      ((α * β * q * (q⁻¹) ^ n - γ * δ) * ((q⁻¹) ^ (2 * n + k) - δ)) := by
    dsimp only [secondQuarterRbar]
    have h1 : α * β * q - γ * δ * q ^ n = q ^ n * (α * β * q * (q⁻¹) ^ n - γ * δ) := by
      rw [mul_sub, mul_left_comm, hqi_mul n, mul_one, mul_comm (γ * δ)]
    have h2 : 1 - δ * q ^ (2 * n + k) = q ^ (2 * n + k) * ((q⁻¹) ^ (2 * n + k) - δ) := by
      rw [mul_sub, hqi_mul (2 * n + k), mul_comm δ]
    have hden_eq : (α * β * q - γ * δ * q ^ n) * (1 - δ * q ^ (2 * n + k)) =
        q ^ (3 * n + k) * ((α * β * q * (q⁻¹) ^ n - γ * δ) * ((q⁻¹) ^ (2 * n + k) - δ)) := by
      rw [h1, h2, show 3 * n + k = n + (2 * n + k) by omega, pow_add]; ring
    have hnum_eq : δ * q * (q⁻¹) ^ k +
        (-γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) + α * β * q) +
        γ * δ ^ 2 * q ^ (3 * n) * q ^ k =
        q ^ (3 * n + k) *
          (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
            β * δ * q * (q⁻¹) ^ (2 * n + k) - α * δ * q * (q⁻¹) ^ (2 * n + k) +
            α * β * q * (q⁻¹) ^ (3 * n + k) + γ * δ ^ 2) := by
      have ht1 : q ^ (3 * n + k) * (q⁻¹) ^ (3 * n + 2 * k) = (q⁻¹) ^ k := by
        rw [show 3 * n + 2 * k = (3 * n + k) + k by omega, pow_add (q⁻¹), ← mul_assoc,
          hqi_mul (3 * n + k), one_mul]
      have ht2 : q ^ (3 * n + k) * (q⁻¹) ^ (2 * n + k) = q ^ n := by
        rw [show 3 * n + k = n + (2 * n + k) by omega, pow_add q n, mul_assoc,
          hqi_mul (2 * n + k), mul_one]
      have ht3 : q ^ (3 * n + k) * (q⁻¹) ^ (3 * n + k) = 1 := hqi_mul (3 * n + k)
      rw [pow_succ q n, pow_add q (3 * n) k]
      calc
        δ * q * (q⁻¹) ^ k +
            (-γ * δ * q ^ n - β * δ * (q ^ n * q) - α * δ * (q ^ n * q) + α * β * q) +
            γ * δ ^ 2 * q ^ (3 * n) * q ^ k
            = δ * q * (q ^ (3 * n + k) * (q⁻¹) ^ (3 * n + 2 * k)) -
                γ * δ * (q ^ (3 * n + k) * (q⁻¹) ^ (2 * n + k)) -
                β * δ * q * (q ^ (3 * n + k) * (q⁻¹) ^ (2 * n + k)) -
                α * δ * q * (q ^ (3 * n + k) * (q⁻¹) ^ (2 * n + k)) +
                α * β * q * (q ^ (3 * n + k) * (q⁻¹) ^ (3 * n + k)) +
                γ * δ ^ 2 * (q ^ (3 * n) * q ^ k) := by
              rw [ht1, ht2, ht3]; ring
        _ = _ := by rw [← pow_add q (3 * n) k]; ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero _ hq0)]
  rw [hrew, norm_div]
  have hpow_le : ∀ m : ℕ, ‖(q⁻¹) ^ m‖ ≤ 1 := fun m ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqi
  have hnum_le : ‖δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
      β * δ * q * (q⁻¹) ^ (2 * n + k) - α * δ * q * (q⁻¹) ^ (2 * n + k) +
      α * β * q * (q⁻¹) ^ (3 * n + k) + γ * δ ^ 2‖ ≤ Cnum := by
    have s1 := norm_add_le
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
        β * δ * q * (q⁻¹) ^ (2 * n + k) - α * δ * q * (q⁻¹) ^ (2 * n + k) +
        α * β * q * (q⁻¹) ^ (3 * n + k)) (γ * δ ^ 2)
    have s2 := norm_add_le
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
        β * δ * q * (q⁻¹) ^ (2 * n + k) - α * δ * q * (q⁻¹) ^ (2 * n + k))
      (α * β * q * (q⁻¹) ^ (3 * n + k))
    have s3 := norm_sub_le
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k) -
        β * δ * q * (q⁻¹) ^ (2 * n + k)) (α * δ * q * (q⁻¹) ^ (2 * n + k))
    have s4 := norm_sub_le
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k) - γ * δ * (q⁻¹) ^ (2 * n + k))
      (β * δ * q * (q⁻¹) ^ (2 * n + k))
    have s5 := norm_sub_le
      (δ * q * (q⁻¹) ^ (3 * n + 2 * k)) (γ * δ * (q⁻¹) ^ (2 * n + k))
    have b1 : ‖δ * q * (q⁻¹) ^ (3 * n + 2 * k)‖ ≤ ‖δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have b2 : ‖γ * δ * (q⁻¹) ^ (2 * n + k)‖ ≤ ‖γ * δ‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have b3 : ‖β * δ * q * (q⁻¹) ^ (2 * n + k)‖ ≤ ‖β * δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have b4 : ‖α * δ * q * (q⁻¹) ^ (2 * n + k)‖ ≤ ‖α * δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have b5 : ‖α * β * q * (q⁻¹) ^ (3 * n + k)‖ ≤ ‖α * β * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    dsimp only [Cnum]
    linarith
  have hden_ge : Cden ≤ ‖(α * β * q * (q⁻¹) ^ n - γ * δ) * ((q⁻¹) ^ (2 * n + k) - δ)‖ := by
    have hd1 : ‖γ * δ‖ - ‖α * β * q‖ ≤ ‖α * β * q * (q⁻¹) ^ n - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * q * (q⁻¹) ^ n)
      rw [norm_sub_rev, norm_mul (α * β * q)] at ht
      have hmul : ‖α * β * q‖ * ‖(q⁻¹) ^ n‖ ≤ ‖α * β * q‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
      linarith
    rw [norm_mul]
    exact mul_le_mul hd1 (hc₀_le (2 * n + k)) hc₀_pos.le (norm_nonneg _)
  exact div_le_div₀ hCnum_nn hnum_le hCden_pos hden_ge

private lemma secondQuarterFbar_col_summable_and_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖secondQuarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ secondQuarterFbar α β γ δ q N k) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  let C : ℕ → 𝕜 := fun n ↦
    q * (1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) *
      (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
      ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)) *
        (1 - δ * q ^ (2 * n + k + 1)) * (1 - (γ * δ / (α * β * q)) * q ^ n))
  have hC_zero : Tendsto C atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqi
    have hp2 : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (2 * n)) atTop (𝓝 0) :=
      hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n _ ↦ by omega⟩)
    have hrew : ∀ᶠ n : ℕ in atTop,
        C n = (q⁻¹) ^ (2 * n) *
          ((q * ((q⁻¹) ^ n - α * q ^ k) * ((q⁻¹) ^ n - β * q ^ k) *
              ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β)) /
            (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ k) *
              ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) * ((q⁻¹) ^ n - γ * δ / (α * β * q)))) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hfac : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x]
      have hfac_add : ∀ (x : 𝕜) (m l : ℕ),
          1 - x * q ^ (m + l) = q ^ m * ((q⁻¹) ^ m - x * q ^ l) := fun x m l ↦
        calc
          1 - x * q ^ (m + l) = 1 - (x * q ^ l) * q ^ m := by rw [pow_add]; ring
          _ = q ^ m * ((q⁻¹) ^ m - x * q ^ l) := hfac (x * q ^ l) m
      dsimp only [C]
      rw [show 2 * n + k + 1 = 2 * n + (k + 1) by omega,
        hfac_add α n k, hfac_add β n k, hfac (δ / α) n, hfac (δ / β) n,
        hfac_add γ n k, hfac_add δ (2 * n) k, hfac_add δ (2 * n) (k + 1),
        hfac (γ * δ / (α * β * q)) n]
      have hq4n_ne : (q ^ n) ^ 2 * q ^ (2 * n) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (pow_ne_zero n hq0)) (pow_ne_zero (2 * n) hq0)
      have hq2n_eq : q ^ n * q ^ n = q ^ (2 * n) := by
        rw [← pow_add, show n + n = 2 * n by omega]
      have hinv2n : (q⁻¹) ^ (2 * n) = (q ^ (2 * n))⁻¹ := inv_pow q (2 * n)
      generalize (q⁻¹) ^ n - α * q ^ k = A1
      generalize (q⁻¹) ^ n - β * q ^ k = A2
      generalize (q⁻¹) ^ n - δ / α = A3
      generalize (q⁻¹) ^ n - δ / β = A4
      generalize (q⁻¹) ^ n - γ * q ^ k = D1
      generalize (q⁻¹) ^ (2 * n) - δ * q ^ k = D2
      generalize (q⁻¹) ^ (2 * n) - δ * q ^ (k + 1) = D3
      generalize (q⁻¹) ^ n - γ * δ / (α * β * q) = D4
      calc
        q * (q ^ n * A1) * (q ^ n * A2) * (q ^ n * A3) * (q ^ n * A4) /
            (q ^ n * D1 * (q ^ (2 * n) * D2) * (q ^ (2 * n) * D3) * (q ^ n * D4))
            = (((q ^ n) ^ 2 * (q ^ n * q ^ n)) * (q * A1 * A2 * A3 * A4)) /
                (((q ^ n) ^ 2 * q ^ (2 * n)) * (q ^ (2 * n) * (D1 * D2 * D3 * D4))) := by ring
        _ = (q ^ (2 * n))⁻¹ * ((q * A1 * A2 * A3 * A4) / (D1 * D2 * D3 * D4)) := by
              rw [hq2n_eq, mul_div_mul_left _ _ hq4n_ne, div_eq_mul_inv, mul_inv,
                div_eq_mul_inv (q * A1 * A2 * A3 * A4)]
              ring
        _ = _ := by rw [hinv2n]
    have hnum : Tendsto (fun n : ℕ ↦
        q * ((q⁻¹) ^ n - α * q ^ k) * ((q⁻¹) ^ n - β * q ^ k) *
          ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β)) atTop
        (𝓝 (q * (0 - α * q ^ k) * (0 - β * q ^ k) * (0 - δ / α) * (0 - δ / β))) :=
      ((((tendsto_const_nhds.mul (hp.sub tendsto_const_nhds)).mul
        (hp.sub tendsto_const_nhds)).mul (hp.sub tendsto_const_nhds)).mul
        (hp.sub tendsto_const_nhds))
    have hden_ne : ((0 - γ * q ^ k) * (0 - δ * q ^ k) *
        (0 - δ * q ^ (k + 1)) * (0 - γ * δ / (α * β * q))) ≠ 0 := by
      simp only [zero_sub]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero hγ0 (pow_ne_zero k hq0)))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero k hq0))))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero (k + 1) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0) (mul_ne_zero (mul_ne_zero hα hβ) hq0)))
    have hden : Tendsto (fun n : ℕ ↦
        ((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ k) *
          ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) * ((q⁻¹) ^ n - γ * δ / (α * β * q))) atTop
        (𝓝 ((0 - γ * q ^ k) * (0 - δ * q ^ k) *
          (0 - δ * q ^ (k + 1)) * (0 - γ * δ / (α * β * q)))) :=
      (((hp.sub tendsto_const_nhds).mul (hp2.sub tendsto_const_nhds)).mul
        (hp2.sub tendsto_const_nhds)).mul (hp.sub tendsto_const_nhds)
    have hlim := hp2.mul (hnum.div hden hden_ne)
    rw [zero_mul] at hlim
    exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
  have hf : ∀ᶠ n : ℕ in atTop,
      secondQuarterFbar α β γ δ q (n + 1) k = C n * secondQuarterFbar α β γ δ q n k :=
    Eventually.of_forall fun n ↦ secondQuarterFbar_succ α β γ δ q n k
  exact ⟨summable_norm_of_tendsto_factor_lt_one (by norm_num) hC_zero hf,
    tendsto_zero_of_tendsto_factor_lt_one (by norm_num) hC_zero hf⟩

private lemma qPochhammer_gd_shift_secondQuarter {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q n * (α * β * q - γ * δ * q ^ n) =
      (α * β * q - γ * δ) * TauCeti.qPochhammer (γ * δ / (α * β)) q n := by
  have h1 : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (n + 1) =
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q n * (1 - (γ * δ / (α * β * q)) * q ^ n) :=
    TauCeti.qPochhammer_succ _ q n
  have h2 : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (n + 1) =
      (1 - γ * δ / (α * β * q)) * TauCeti.qPochhammer (γ * δ / (α * β)) q n := by
    rw [TauCeti.qPochhammer_succ_left]
    congr 2
    field_simp [hα, hβ, hq0]
  have heq := h1.symm.trans h2
  have hs1 : 1 - (γ * δ / (α * β * q)) * q ^ n = (α * β * q - γ * δ * q ^ n) / (α * β * q) := by
    field_simp [hα, hβ, hq0]
  have hs2 : 1 - γ * δ / (α * β * q) = (α * β * q - γ * δ) / (α * β * q) := by
    field_simp [hα, hβ, hq0]
  rw [hs1, hs2] at heq
  have habq : α * β * q ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hq0
  calc
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q n * (α * β * q - γ * δ * q ^ n)
        = (α * β * q) * (TauCeti.qPochhammer (γ * δ / (α * β * q)) q n *
            ((α * β * q - γ * δ * q ^ n) / (α * β * q))) := by field_simp [habq]
    _ = (α * β * q) * (((α * β * q - γ * δ) / (α * β * q)) *
          TauCeti.qPochhammer (γ * δ / (α * β)) q n) := by rw [heq]
    _ = (α * β * q - γ * δ) * TauCeti.qPochhammer (γ * δ / (α * β)) q n := by field_simp [habq]

/-- **Section 4.3 `q`-WZ Theorem (Campbell, `arXiv:2602.14314v1`) — general normed-field form**:
for any complete normed field `𝕜` and `q, α, β, γ, δ : 𝕜` with `1 < ‖q‖`, `‖α * β * q‖ < ‖γ * δ‖`,
`α ≠ 0`, `β ≠ 0`, and non-pole denominators `1 - γ q^m ≠ 0`, `1 - δ q^m ≠ 0`, `EKHAD`-normalization
of `\eqref{Fsecondquarter}` equates `(1 - δ)(α β q - γ δ) ₃ϕ₂(α, β, q; γ, δ | q; q)` with the
accelerated `+1/4` `q`-series involving `secondQuarterPolyAlg`. -/
theorem theoremsecondquarter_alg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
          TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
          (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ / (α * β)) q n)) *
        secondQuarterPolyAlg α β γ δ q n)
      ((1 - δ) * (α * β * q - γ * δ) * QCalculus.phi32 α β q γ δ q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨k₀, ρ, hρ0, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 1) (r₂ := 1) (s₁ := 1) (s₂ := 2)
      (by omega)
  obtain ⟨M, hM0, hR_le⟩ := norm_secondQuarterRbar_le (α := α) (β := β) (γ := γ) hq habcd hδ
  have hF_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖secondQuarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ secondQuarterFbar α β γ δ q N k) atTop (𝓝 0) := fun k ↦
    secondQuarterFbar_col_summable_and_tendsto hq habcd hα hβ k
  have hwz := hasSum_wz_of_uniform_cert_and_ratio
    (isWZPair_secondQuarterFbar hq habcd hα hβ hγ hδ)
    (fun k ↦ (hF_col k).2) hM0
    (fun n k ↦ by
      dsimp only [secondQuarterGbar]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR_le n k) (norm_nonneg _))
    (fun k _ ↦ (hF_col k).1) hρ0 hρ1
    (fun n k hk ↦ by
      obtain ⟨_, _, hstep⟩ := hbound n k hk
      simp only [one_mul] at hstep
      rw [secondQuarterFbar_k_succ α β γ δ q n k, norm_mul]
      exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  obtain ⟨_, hG0_norm, hsum_wz⟩ := hwz
  have hF0_eq : ∀ k : ℕ, secondQuarterFbar α β γ δ q 0 k =
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
        (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k := fun k ↦ by
    simp only [secondQuarterFbar, pow_zero, mul_zero, mul_one, one_mul,
      TauCeti.qPochhammer_zero, div_one]
    ring
  have hphi : (∑' k : ℕ, secondQuarterFbar α β γ δ q 0 k) = QCalculus.phi32 α β q γ δ q q := by
    rw [phi32_self_eq_tsum α β γ δ hq]
    exact tsum_congr hF0_eq
  have hG0_eq : ∀ n : ℕ,
      q ^ n *
          (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
            TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
            (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
              TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ / (α * β)) q n)) *
          secondQuarterPolyAlg α β γ δ q n =
      ((1 - δ) * (α * β * q - γ * δ)) * secondQuarterGbar α β γ δ q n 0 := fun n ↦ by
    obtain ⟨_, _, hg_n, hd_2n, hgd_n, hsub_n⟩ := secondQuarter_denom_ne_zero hq habcd hγ hδ n 0
    have hd_2n0 : 1 - δ * q ^ (2 * n) ≠ 0 := hδ (2 * n)
    have h1d : 1 - δ ≠ 0 := by simpa only [pow_zero, mul_one] using hδ 0
    obtain ⟨_, _, _, _, _, hsub_0⟩ := secondQuarter_denom_ne_zero hq habcd hγ hδ 0 0
    simp only [pow_zero, mul_one] at hsub_0
    have hδ_shift : TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n)) =
        (1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n := by
      rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
    have hgd_shift := qPochhammer_gd_shift_secondQuarter (γ := γ) (δ := δ) hα hβ hq0 n
    have hd_q1 : TauCeti.qPochhammer (δ * q) (q ^ 2) n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      apply hδ (1 + 2 * j)
      have hpow : δ * q ^ (1 + 2 * j) = δ * q * (q ^ 2) ^ j := by
        rw [pow_add, pow_one, pow_mul, mul_assoc]
      rw [hpow, hj, sub_self]
    have hd_q2 : TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      apply hδ (2 + 2 * j)
      have hpow : δ * q ^ (2 + 2 * j) = δ * q ^ 2 * (q ^ 2) ^ j := by
        rw [pow_add, pow_mul, mul_assoc]
      rw [hpow, hj, sub_self]
    have hgd_ab : TauCeti.qPochhammer (γ * δ / (α * β)) q n ≠ 0 := by
      simpa only [pow_zero, mul_one, pow_one] using
        qPochhammer_div_ab_mul_pow_ne_zero hq habcd 0 1 n
    have hpoly : δ * q + (-γ * δ * q ^ n - β * δ * q ^ (n + 1) - α * δ * q ^ (n + 1) + α * β * q) +
        γ * δ ^ 2 * q ^ (3 * n) = secondQuarterPolyAlg α β γ δ q n := by
      dsimp only [secondQuarterPolyAlg]; ring
    dsimp only [secondQuarterGbar, secondQuarterRbar, secondQuarterFbar]
    simp only [pow_zero, add_zero, mul_one, TauCeti.qPochhammer_zero, div_one, hpoly]
    generalize TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
      TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n = Pnum
    generalize secondQuarterPolyAlg α β γ δ q n = Ppoly
    symm
    calc
      (1 - δ) * (α * β * q - γ * δ) *
          ((Ppoly / ((α * β * q - γ * δ * q ^ n) * (1 - δ * q ^ (2 * n)))) *
            (q ^ n * (Pnum / (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q (2 * n) *
              TauCeti.qPochhammer (γ * δ / (α * β * q)) q n))))
          = (1 - δ) * (α * β * q - γ * δ) * q ^ n * Pnum * Ppoly /
              (TauCeti.qPochhammer γ q n *
                (TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n))) *
                (TauCeti.qPochhammer (γ * δ / (α * β * q)) q n *
                  (α * β * q - γ * δ * q ^ n))) := by
            field_simp [hg_n, hd_2n, hgd_n, hsub_n, hd_2n0]
      _ = (1 - δ) * (α * β * q - γ * δ) * q ^ n * Pnum * Ppoly /
            (TauCeti.qPochhammer γ q n *
              ((1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
                TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n) *
              ((α * β * q - γ * δ) * TauCeti.qPochhammer (γ * δ / (α * β)) q n)) := by
            rw [hδ_shift, hgd_shift]
      _ = q ^ n *
            (Pnum / (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
              TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ / (α * β)) q n)) * Ppoly := by
            have hden1 : TauCeti.qPochhammer γ q n *
                ((1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
                  TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n) *
                ((α * β * q - γ * δ) * TauCeti.qPochhammer (γ * δ / (α * β)) q n) =
                ((1 - δ) * (α * β * q - γ * δ)) *
                  (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
                    TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
                    TauCeti.qPochhammer (γ * δ / (α * β)) q n) := by ring
            rw [hden1, show (1 - δ) * (α * β * q - γ * δ) * q ^ n * Pnum * Ppoly =
              ((1 - δ) * (α * β * q - γ * δ)) * (q ^ n * Pnum * Ppoly) by ring,
              mul_div_mul_left _ _ (mul_ne_zero h1d hsub_0)]
            simp only [div_eq_mul_inv]; ring
  have hsum_G0 : HasSum (fun n : ℕ ↦ secondQuarterGbar α β γ δ q n 0)
      (QCalculus.phi32 α β q γ δ q q) := by
    rw [← hphi, hsum_wz.tsum_eq]
    exact hG0_norm.of_norm.hasSum
  exact (hsum_G0.mul_left ((1 - δ) * (α * β * q - γ * δ))).congr_fun hG0_eq

/-- **Section 4.3 `q`-WZ Theorem (real-parameter real-base specialization)**:
for `1 < q : ℝ` and real parameters `a, b, c, d : ℝ` satisfying `|q^(a + b + 1) / q^(c + d)| < 1`
and `∀ m : ℕ, c + m ≠ 0 ∧ d + m ≠ 0`, `theoremsecondquarter_alg` specializes directly to
`q^a, q^b, q^c, q^d`. -/
theorem theoremsecondquarter {a b c d q : ℝ} (hq : 1 < q)
    (hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ a) q n * TauCeti.qPochhammer (q ^ b) q n *
          TauCeti.qPochhammer (q ^ (-a + d)) q n * TauCeti.qPochhammer (q ^ (-b + d)) q n /
          (TauCeti.qPochhammer (q ^ c) q n * TauCeti.qPochhammer (q ^ (d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d)) q n)) *
        secondQuarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ d) * (q ^ (a + b + 1) - q ^ (c + d)) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_norm : 1 < ‖q‖ := by rwa [Real.norm_eq_abs, abs_of_pos hq_pos]
  obtain ⟨_, habcd⟩ := abs_rpow_mul_lt_of_div_lt_one hq hconv
  have hqa : q ^ a ≠ 0 := (Real.rpow_pos_of_pos hq_pos a).ne'
  have hqb : q ^ b ≠ 0 := (Real.rpow_pos_of_pos hq_pos b).ne'
  have rpow_ne_one_of_ne_zero : ∀ {x : ℝ}, x ≠ 0 → q ^ x ≠ 1 := fun {x} hx hp ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hp
    · exact (Real.one_lt_rpow hq hgt).ne' hp
  have hqc : ∀ m : ℕ, 1 - q ^ c * q ^ m ≠ 0 := fun m hm ↦ by
    have hpow : q ^ (c + (m : ℝ)) = 1 := by
      rw [Real.rpow_add hq_pos, Real.rpow_natCast]
      linear_combination -hm
    exact rpow_ne_one_of_ne_zero (hc m) hpow
  have hqd : ∀ m : ℕ, 1 - q ^ d * q ^ m ≠ 0 := fun m hm ↦ by
    have hpow : q ^ (d + (m : ℝ)) = 1 := by
      rw [Real.rpow_add hq_pos, Real.rpow_natCast]
      linear_combination -hm
    exact rpow_ne_one_of_ne_zero (hd m) hpow
  have h := theoremsecondquarter_alg hq_norm habcd hqa hqb hqc hqd
  have e1 : q ^ a * q ^ b = q ^ (a + b) := (Real.rpow_add hq_pos a b).symm
  have e2 : q ^ c * q ^ d = q ^ (c + d) := (Real.rpow_add hq_pos c d).symm
  have e3 : q ^ a * q ^ b * q = q ^ (a + b + 1) := by
    rw [e1, ← Real.rpow_add_one hq_pos.ne']
  have e4 : q ^ d / q ^ a = q ^ (-a + d) := by rw [← Real.rpow_sub hq_pos]; ring_nf
  have e5 : q ^ d / q ^ b = q ^ (-b + d) := by rw [← Real.rpow_sub hq_pos]; ring_nf
  have e6 : q ^ d * q = q ^ (d + 1) := (Real.rpow_add_one hq_pos.ne' d).symm
  have e7 : q ^ d * q ^ 2 = q ^ (d + 2) := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos]; norm_num
  have e8 : q ^ c * q ^ d / (q ^ a * q ^ b) = q ^ (-a - b + c + d) := by
    rw [e1, e2, ← Real.rpow_sub hq_pos]; ring_nf
  rw [e4, e5, e6, e7, e8, e3, e2] at h
  exact h

/-- **Section 4.3 `q`-WZ Theorem (complex-base specialization)**:
for `q : ℂ` with `1 < ‖q‖` and real parameters `a, b, c, d : ℝ` satisfying
`‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1` and non-pole denominators
`1 - q ^ (c : ℂ) * q ^ m ≠ 0`, `1 - q ^ (d : ℂ) * q ^ m ≠ 0`. -/
theorem theoremsecondquarter_complex {a b c d : ℝ} {q : ℂ} (hq : 1 < ‖q‖)
    (hconv : ‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1)
    (hc : ∀ m : ℕ, 1 - q ^ (c : ℂ) * q ^ m ≠ 0)
    (hd : ∀ m : ℕ, 1 - q ^ (d : ℂ) * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (a : ℂ)) q n * TauCeti.qPochhammer (q ^ (b : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-a + d : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + d : ℝ) : ℂ)) q n /
          (TauCeti.qPochhammer (q ^ (c : ℂ)) q n *
            TauCeti.qPochhammer (q ^ ((d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d : ℝ) : ℂ)) q n)) *
        secondQuarterPolyAlg (q ^ (a : ℂ)) (q ^ (b : ℂ)) (q ^ (c : ℂ)) (q ^ (d : ℂ)) q n)
      ((1 - q ^ (d : ℂ)) * (q ^ ((a + b + 1 : ℝ) : ℂ) - q ^ ((c + d : ℝ) : ℂ)) *
        QCalculus.phi32 (q ^ (a : ℂ)) (q ^ (b : ℂ)) q (q ^ (c : ℂ)) (q ^ (d : ℂ)) q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hconv' : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hconv
  obtain ⟨_, habcd⟩ := norm_cpow_mul_lt_of_div_lt_one hq hconv'
  have h := theoremsecondquarter_alg hq habcd (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) hc hd
  have hadd : ∀ x y : ℝ, q ^ (x : ℂ) * q ^ (y : ℂ) = q ^ ((x + y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hq0]
  have hsub : ∀ x y : ℝ, q ^ (x : ℂ) / q ^ (y : ℂ) = q ^ ((-y + x : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_comm, ← Complex.cpow_sub _ _ hq0]; rfl
  have e3 : q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b + 1 : ℝ) : ℂ) := by
    calc
      q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b : ℝ) : ℂ) * q ^ ((1 : ℝ) : ℂ) := by
        rw [hadd a b, Complex.ofReal_one, Complex.cpow_one]
      _ = q ^ ((a + b + 1 : ℝ) : ℂ) := hadd (a + b) 1
  have e6 : q ^ (d : ℂ) * q = q ^ ((d + 1 : ℝ) : ℂ) := by
    calc
      q ^ (d : ℂ) * q = q ^ (d : ℂ) * q ^ ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_one, Complex.cpow_one]
      _ = q ^ ((d + 1 : ℝ) : ℂ) := hadd d 1
  have e7 : q ^ (d : ℂ) * q ^ 2 = q ^ ((d + 2 : ℝ) : ℂ) := by
    calc
      q ^ (d : ℂ) * q ^ 2 = q ^ (d : ℂ) * q ^ ((2 : ℝ) : ℂ) := by
        rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, Complex.cpow_two]
      _ = q ^ ((d + 2 : ℝ) : ℂ) := hadd d 2
  have e8 : q ^ (c : ℂ) * q ^ (d : ℂ) / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d : ℝ) : ℂ) := by
    rw [hadd c d, hadd a b, hsub]; congr 2; ring
  rw [hsub d a, hsub d b, e6, e7, e8, e3, hadd c d] at h
  exact h

end TheoremSecondQuarterQ

/-! ### Part 2: Section 3.2(b) / Example 23 and Examples 24--34 `q`-Specializations -/

section SecondQuarterSpecializations

private lemma one_sub_pow_ne_zero_of_one_lt_norm' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 - q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = 1 := by linear_combination -h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma one_add_pow_ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 + q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = -1 := by linear_combination h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma qPochhammer_pow_ne_zero' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  apply one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left ha (s * j))
  rw [pow_add, pow_mul, hj, sub_self]

private lemma qPochhammer_pow_shift_mul' {R : Type*} [CommRing R] (q : R) (a s n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n * (1 - q ^ (s * n + a)) =
      (1 - q ^ a) * TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n := by
  have hk := TauCeti.qPochhammer_succ (q ^ a) (q ^ s) n
  have hl := TauCeti.qPochhammer_succ_left (q ^ a) (q ^ s) n
  rw [← pow_mul, ← pow_add, add_comm a (s * n)] at hk
  rw [← pow_add] at hl
  exact hk.symm.trans hl

/-- **Section 3.2(b) / Section 4.3 Example 23** (second `q`-analogue of the Fabry--Guillera
`π^2 / 4` formula): valid for every `q` in a complete normed field `𝕜` with `1 < ‖q‖`, proved by
specializing `theoremsecondquarter_alg` at `(q^2, q^2, q^3, q^4)` in base `q^2`. -/
theorem qAnalogue_fabry_guillera_second {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    (1 - q) * (1 - q ^ 2) * ∑' k : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
          (q ^ (2 * k) / (1 - q ^ (2 * k + 2))) =
      ∑' n : ℕ, q ^ (2 * n) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 4 /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ 4) (q ^ 4) n *
            TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
        ((2 - q ^ (2 * n + 1) - q ^ (4 * n + 3)) / (1 + q ^ (2 * n + 2))) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq2_norm : 1 < ‖q ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hq two_ne_zero
  have habcd : ‖q ^ 2 * q ^ 2 * q ^ 2‖ < ‖q ^ 3 * q ^ 4‖ := by
    simp only [norm_mul, norm_pow]
    have h6 : ‖q‖ ^ 2 * ‖q‖ ^ 2 * ‖q‖ ^ 2 = ‖q‖ ^ 6 := by ring
    have h7 : ‖q‖ ^ 3 * ‖q‖ ^ 4 = ‖q‖ ^ 7 := by ring
    rw [h6, h7]
    exact pow_lt_pow_right₀ hq (by omega)
  have hq3_ne : ∀ m : ℕ, 1 - q ^ 3 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]
    exact one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left (by omega) _)
  have hq4_ne : ∀ m : ℕ, 1 - q ^ 4 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]
    exact one_sub_pow_ne_zero_of_one_lt_norm' hq (Nat.add_pos_left (by omega) _)
  have hthm := theoremsecondquarter_alg (α := q ^ 2) (β := q ^ 2) (γ := q ^ 3) (δ := q ^ 4)
    (q := q ^ 2) hq2_norm habcd (pow_ne_zero 2 hq0) (pow_ne_zero 2 hq0) hq3_ne hq4_ne
  have hphi : QCalculus.phi32 (q ^ 2) (q ^ 2) (q ^ 2) (q ^ 3) (q ^ 4) (q ^ 2) (q ^ 2) =
      (1 - q ^ 2) * ∑' k : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
          (q ^ (2 * k) / (1 - q ^ (2 * k + 2))) := by
    rw [phi32_self_eq_tsum (q ^ 2) (q ^ 2) (q ^ 3) (q ^ 4) hq2_norm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hd1 : TauCeti.qPochhammer (q ^ 4) (q ^ 2) k ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) k
    have hd2 : 1 - q ^ (2 * k + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have hrat : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 4) (q ^ 2) k =
        (1 - q ^ 2) / (1 - q ^ (2 * k + 2)) := by
      rw [div_eq_div_iff hd1 hd2]
      simpa only [show 2 + 2 = 4 by omega] using qPochhammer_pow_shift_mul' q 2 2 k
    rw [← pow_mul]
    calc
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k /
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) k * TauCeti.qPochhammer (q ^ 4) (q ^ 2) k)) *
          q ^ (2 * k)
          = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 4) (q ^ 2) k) *
              q ^ (2 * k) := by ring
      _ = _ := by rw [hrat]; ring
  rw [hphi] at hthm
  have h1q4 : 1 - q ^ 4 ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
  have hcoeff_ne : q ^ 6 * (1 - q ^ 4) ≠ 0 := mul_ne_zero (pow_ne_zero 6 hq0) h1q4
  have hscale := hthm.mul_left (q ^ 6 * (1 - q ^ 4))⁻¹
  have hterm : ∀ n : ℕ,
      q ^ (2 * n) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 4 /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 2 *
              TauCeti.qPochhammer (q ^ 4) (q ^ 4) n *
              TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
          ((2 - q ^ (2 * n + 1) - q ^ (4 * n + 3)) / (1 + q ^ (2 * n + 2))) =
      (q ^ 6 * (1 - q ^ 4))⁻¹ *
          ((q ^ 2) ^ n *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 4 / q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ 4 / q ^ 2) (q ^ 2) n /
              (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
                TauCeti.qPochhammer (q ^ 4 * q ^ 2) ((q ^ 2) ^ 2) n *
                TauCeti.qPochhammer (q ^ 4 * (q ^ 2) ^ 2) ((q ^ 2) ^ 2) n *
                TauCeti.qPochhammer (q ^ 3 * q ^ 4 / (q ^ 2 * q ^ 2)) (q ^ 2) n)) *
            secondQuarterPolyAlg (q ^ 2) (q ^ 2) (q ^ 3) (q ^ 4) (q ^ 2) n) := fun n ↦ by
    have hr1 : q ^ 4 / q ^ 2 = q ^ 2 := by field_simp [hq0]
    have hr2 : q ^ 4 * q ^ 2 = q ^ 6 := by ring
    have hr3 : q ^ 4 * (q ^ 2) ^ 2 = q ^ 8 := by ring
    have hr4 : q ^ 3 * q ^ 4 / (q ^ 2 * q ^ 2) = q ^ 3 := by field_simp [hq0]
    have hq2_sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
    have hq2_n : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
    have hpoly : secondQuarterPolyAlg (q ^ 2) (q ^ 2) (q ^ 3) (q ^ 4) (q ^ 2) n =
        q ^ 6 * (1 - q ^ (2 * n + 2)) * (2 - q ^ (2 * n + 1) - q ^ (4 * n + 3)) := by
      dsimp only [secondQuarterPolyAlg]
      rw [hq2_n, show (q ^ 2) ^ (n + 1) = q ^ (2 * n) * q ^ 2 by rw [pow_succ, hq2_n],
        show (q ^ 2) ^ (3 * n) = (q ^ (2 * n)) ^ 3 by
          rw [← pow_mul, show 2 * (3 * n) = (2 * n) * 3 by omega, pow_mul],
        show q ^ (2 * n + 2) = q ^ (2 * n) * q ^ 2 from pow_add _ _ _,
        show q ^ (2 * n + 1) = q ^ (2 * n) * q by rw [pow_add, pow_one],
        show q ^ (4 * n + 3) = (q ^ (2 * n)) ^ 2 * q ^ 3 by
          rw [← pow_mul, ← pow_add, show 4 * n + 3 = 2 * n * 2 + 3 by omega]]
      ring
    have hs3 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hs4 : TauCeti.qPochhammer (q ^ 4) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have hs6 : TauCeti.qPochhammer (q ^ 6) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero' hq (by omega) n
    have h1_sub : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero_of_one_lt_norm' hq (by omega)
    have h1_add : 1 + q ^ (2 * n + 2) ≠ 0 := one_add_pow_ne_zero_of_one_lt_norm hq (by omega)
    have hq8_eq : TauCeti.qPochhammer (q ^ 8) (q ^ 4) n =
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n *
          ((1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2))) / (1 - q ^ 4) := by
      have hm := qPochhammer_pow_shift_mul' q 4 4 n
      rw [show (4 : ℕ) + 4 = 8 by omega,
        show 1 - q ^ (4 * n + 4) = (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2)) by
          rw [show 4 * n + 4 = (2 * n + 2) * 2 by omega, pow_mul]; ring] at hm
      exact (eq_div_iff h1q4).mpr ((mul_comm _ (1 - q ^ 4)).trans hm.symm)
    rw [hr1, hr2, hr3, hr4, hq2_sq, hq2_n, hpoly, hq8_eq]
    field_simp [hcoeff_ne, hs3, hs4, hs6, h1q4, h1_sub, h1_add]
  have hsum := hscale.congr_fun hterm
  have hval : (q ^ 6 * (1 - q ^ 4))⁻¹ *
      ((1 - q ^ 4) * (q ^ 2 * q ^ 2 * q ^ 2 - q ^ 3 * q ^ 4) *
        ((1 - q ^ 2) * ∑' k : ℕ,
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
            (q ^ (2 * k) / (1 - q ^ (2 * k + 2))))) =
      (1 - q) * (1 - q ^ 2) * ∑' k : ℕ,
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
          (q ^ (2 * k) / (1 - q ^ (2 * k + 2))) := by
    generalize ∑' k : ℕ,
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
        (q ^ (2 * k) / (1 - q ^ (2 * k + 2))) = S
    have hp : (1 - q ^ 4) * (q ^ 2 * q ^ 2 * q ^ 2 - q ^ 3 * q ^ 4) * ((1 - q ^ 2) * S) =
        (q ^ 6 * (1 - q ^ 4)) * ((1 - q) * (1 - q ^ 2) * S) := by ring
    rw [hp]
    field_simp [hcoeff_ne]
  rw [hval] at hsum
  exact hsum.tsum_eq.symm

private lemma theoremsecondquarter_spec (a b c d da db d1 d2 cdab ab1 cd : ℝ) {q : ℝ} (hq : 1 < q)
    (habcd : a + b + 1 < c + d) (hc : 0 < c) (hd : 0 < d)
    (hda : d - a = da) (hdb : d - b = db) (hd1 : d + 1 = d1) (hd2 : d + 2 = d2)
    (hcdab : c + d - a - b = cdab) (hab1 : a + b + 1 = ab1) (hcd : c + d = cd) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ a) q n * TauCeti.qPochhammer (q ^ b) q n *
          TauCeti.qPochhammer (q ^ da) q n * TauCeti.qPochhammer (q ^ db) q n /
          (TauCeti.qPochhammer (q ^ c) q n * TauCeti.qPochhammer (q ^ d1) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ d2) (q ^ 2) n * TauCeti.qPochhammer (q ^ cdab) q n)) *
        secondQuarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ d) * (q ^ ab1 - q ^ cd) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  subst hda hdb hd1 hd2 hcdab hab1 hcd
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1 := by
    rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hq_pos _)),
      div_lt_one (Real.rpow_pos_of_pos hq_pos _)]
    exact (Real.rpow_lt_rpow_left_iff hq).mpr habcd
  have h := theoremsecondquarter hq hconv (fun m ↦ by positivity) (fun m ↦ by positivity)
  rwa [show -a + d = d - a by ring, show -b + d = d - b by ring,
    show -a - b + c + d = c + d - a - b by ring] at h

private lemma rpow_three (q : ℝ) : q ^ (3 : ℝ) = q ^ 3 := by
  exact_mod_cast Real.rpow_natCast q 3

/-- **Section 4.3 Example 24 `q`-specialization** (`(a, b, c, d) = (1/4, 1/4, 1, 3/4)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `3 √2 / 4`. -/
theorem qAnalogue_ex24 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 4 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 2 /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (7 / 4 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (11 / 4 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 4 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) q (q ^ (3 / 4 : ℝ)) q n)
      ((1 - q ^ (3 / 4 : ℝ)) * (q ^ (3 / 2 : ℝ) - q ^ (7 / 4 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 4 : ℝ)) (q ^ (1 / 4 : ℝ)) q q (q ^ (3 / 4 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (1 / 4) (1 / 4) 1 (3 / 4) (1 / 2) (1 / 2) (7 / 4) (11 / 4)
    (5 / 4) (3 / 2) (7 / 4) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Repaired Section 4.3 Example 25 `q`-specialization** (`(a, b, c, d) = (-1/2, 1/6, 1, 1/3)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `8 √3 / 3`
(repairing the prose typo `(-1/2, 1/3, 1, 1/6)` which duplicated Example 34). -/
theorem qAnalogue_ex25_repaired {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q (q ^ (1 / 3 : ℝ)) q n)
      ((1 - q ^ (1 / 3 : ℝ)) * (q ^ (2 / 3 : ℝ) - q ^ (4 / 3 : ℝ)) *
        QCalculus.phi32 (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q (q ^ (1 / 3 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (-1 / 2) (1 / 6) 1 (1 / 3) (5 / 6) (1 / 6) (4 / 3) (7 / 3)
    (5 / 3) (2 / 3) (4 / 3) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Section 4.3 Example 26 `q`-specialization** (`(a, b, c, d) = (1/6, 1/2, 1, 5/6)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `5 √3 / 2`. -/
theorem qAnalogue_ex26 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (11 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (17 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 6 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 6 : ℝ)) (q ^ (1 / 2 : ℝ)) q (q ^ (5 / 6 : ℝ)) q n)
      ((1 - q ^ (5 / 6 : ℝ)) * (q ^ (5 / 3 : ℝ) - q ^ (11 / 6 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 6 : ℝ)) (q ^ (1 / 2 : ℝ)) q q (q ^ (5 / 6 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (1 / 6) (1 / 2) 1 (5 / 6) (2 / 3) (1 / 3) (11 / 6) (17 / 6)
    (7 / 6) (5 / 3) (11 / 6) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h

/-- **Section 4.3 Example 27 `q`-specialization** (`(a, b, c, d) = (1/3, 5/6, 1, 3/2)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `27 * 2^(1/3) / 4`. -/
theorem qAnalogue_ex27 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (7 / 6 : ℝ)) q n * TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (5 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 2 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 3 : ℝ)) (q ^ (5 / 6 : ℝ)) q (q ^ (3 / 2 : ℝ)) q n)
      ((1 - q ^ (3 / 2 : ℝ)) * (q ^ (13 / 6 : ℝ) - q ^ (5 / 2 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 3 : ℝ)) (q ^ (5 / 6 : ℝ)) q q (q ^ (3 / 2 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (1 / 3) (5 / 6) 1 (3 / 2) (7 / 6) (2 / 3) (5 / 2) (7 / 2)
    (4 / 3) (13 / 6) (5 / 2) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h

/-- **Section 4.3 Example 28 `q`-specialization** (`(a, b, c, d) = (1/3, 5/6, 3/2, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `9 * 2^(1/3)`. -/
theorem qAnalogue_ex28 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n /
          (TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 3 : ℝ)) (q ^ (5 / 6 : ℝ)) (q ^ (3 / 2 : ℝ)) q q n)
      ((1 - q) * (q ^ (13 / 6 : ℝ) - q ^ (5 / 2 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 3 : ℝ)) (q ^ (5 / 6 : ℝ)) q (q ^ (3 / 2 : ℝ)) q q q) := by
  have h := theoremsecondquarter_spec (1 / 3) (5 / 6) (3 / 2) 1 (2 / 3) (1 / 6) 2 3
    (4 / 3) (13 / 6) (5 / 2) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.rpow_one, Real.rpow_two, rpow_three] at h

/-- **Section 4.3 Example 29 `q`-specialization** (`(a, b, c, d) = (1/6, 1/3, 1, 5/6)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `5 * 2^(1/3) / 6`. -/
theorem qAnalogue_ex29 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (11 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (17 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 6 : ℝ)) (q ^ (1 / 3 : ℝ)) q (q ^ (5 / 6 : ℝ)) q n)
      ((1 - q ^ (5 / 6 : ℝ)) * (q ^ (3 / 2 : ℝ) - q ^ (11 / 6 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 6 : ℝ)) (q ^ (1 / 3 : ℝ)) q q (q ^ (5 / 6 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (1 / 6) (1 / 3) 1 (5 / 6) (2 / 3) (1 / 2) (11 / 6) (17 / 6)
    (4 / 3) (3 / 2) (11 / 6) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h

/-- **Section 4.3 Example 30 `q`-specialization** (`(a, b, c, d) = (1/2, -1/2, 3/4, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for `12 π^2 / Γ(1/4)^4`. -/
theorem qAnalogue_ex30 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n /
          (TauCeti.qPochhammer (q ^ (3 / 4 : ℝ)) q n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (7 / 4 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (-1 / 2 : ℝ)) (q ^ (3 / 4 : ℝ)) q q n)
      ((1 - q) * (q - q ^ (7 / 4 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (-1 / 2 : ℝ)) q (q ^ (3 / 4 : ℝ)) q q q) := by
  have h := theoremsecondquarter_spec (1 / 2) (-1 / 2) (3 / 4) 1 (1 / 2) (3 / 2) 2 3
    (7 / 4) 1 (7 / 4) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Section 4.3 Example 31 `q`-specialization** (`(a, b, c, d) = (1/2, -1/2, 5/6, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for
`5 * 2^(11/3) * π^3 / Γ(1/3)^6`. -/
theorem qAnalogue_ex31 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n /
          (TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (11 / 6 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (-1 / 2 : ℝ)) (q ^ (5 / 6 : ℝ)) q q n)
      ((1 - q) * (q - q ^ (11 / 6 : ℝ)) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (-1 / 2 : ℝ)) q (q ^ (5 / 6 : ℝ)) q q q) := by
  have h := theoremsecondquarter_spec (1 / 2) (-1 / 2) (5 / 6) 1 (1 / 2) (3 / 2) 2 3
    (11 / 6) 1 (11 / 6) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Section 4.3 Example 32 `q`-specialization** (`(a, b, c, d) = (1/2, 5/6, 2, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for
`2^(19/3) * π / Γ(1/3)^3`. -/
theorem qAnalogue_ex32 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n /
          (TauCeti.qPochhammer (q ^ 2) q n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (5 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (5 / 6 : ℝ)) (q ^ 2) q q n)
      ((1 - q) * (q ^ (7 / 3 : ℝ) - q ^ 3) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (5 / 6 : ℝ)) q (q ^ 2) q q q) := by
  have h := theoremsecondquarter_spec (1 / 2) (5 / 6) 2 1 (1 / 2) (1 / 6) 2 3
    (5 / 3) (7 / 3) 3 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Section 4.3 Example 33 `q`-specialization** (`(a, b, c, d) = (-1/2, 1/2, 1/3, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for
`-Γ(1/3)^6 / (2^(5/3) * π^3)`. -/
theorem qAnalogue_ex33 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 2 *
          TauCeti.qPochhammer (q ^ (3 / 2 : ℝ)) q n /
          (TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 2 : ℝ)) (q ^ (1 / 3 : ℝ)) q q n)
      ((1 - q) * (q - q ^ (4 / 3 : ℝ)) *
        QCalculus.phi32 (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 2 : ℝ)) q (q ^ (1 / 3 : ℝ)) q q q) := by
  have h := theoremsecondquarter_spec (-1 / 2) (1 / 2) (1 / 3) 1 (3 / 2) (1 / 2) 2 3
    (4 / 3) 1 (4 / 3) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one, Real.rpow_two, rpow_three] at h
  exact h.congr_fun fun n ↦ by ring

/-- **Section 4.3 Example 34 `q`-specialization** (`(a, b, c, d) = (-1/2, 1/3, 1, 1/6)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the Ramanujan-type series for
`-√3 * Γ(1/3)^6 / (2^(14/3) * π^3)`. -/
theorem qAnalogue_ex34 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-1 / 2 : ℝ)) q n * TauCeti.qPochhammer (q ^ (1 / 3 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (2 / 3 : ℝ)) q n * TauCeti.qPochhammer (q ^ (-1 / 6 : ℝ)) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (7 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (13 / 6 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 / 3 : ℝ)) q n)) *
        secondQuarterPolyAlg (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 3 : ℝ)) q (q ^ (1 / 6 : ℝ)) q n)
      ((1 - q ^ (1 / 6 : ℝ)) * (q ^ (5 / 6 : ℝ) - q ^ (7 / 6 : ℝ)) *
        QCalculus.phi32 (q ^ (-1 / 2 : ℝ)) (q ^ (1 / 3 : ℝ)) q q (q ^ (1 / 6 : ℝ)) q q) := by
  have h := theoremsecondquarter_spec (-1 / 2) (1 / 3) 1 (1 / 6) (2 / 3) (-1 / 6) (7 / 6) (13 / 6)
    (4 / 3) (5 / 6) (7 / 6) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h

end SecondQuarterSpecializations

end Papers.arxiv_2602_14314
