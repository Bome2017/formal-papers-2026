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
# `+1/64` `q`-Analogues via `EKHAD`-Normalization (Sections 3.4, 4.4, and Examples 35--37)

This module formalizes under standard Lean axioms the multiparameter `+1/64` convergence-rate
`q`-WZ transformation from Section 4.4 and Section 3.4 of John M. Campbell's paper *"The
construction of $q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`):

1. **Section 4.4 `q`-WZ theorem (`theoremsixtyfourth_alg`, `theoremsixtyfourth`,
   `theoremsixtyfourth_complex`)**: applying `EKHAD`-normalization to
   `F(n, k) = q^k (α q^n, β q^n; q)_k / (γ q^(2n), δ q^(2n); q)_k` produces a complete `q`-WZ pair
   `(sixtyFourthFbar, sixtyFourthGbar)` on `1 < ‖q‖` whenever `‖α * β * q‖ < ‖γ * δ‖`,
   transforming `(1 - γ)(1 - δ)(α β - γ δ)(α β q - γ δ) ₃ϕ₂(α, β, q; γ, δ | q; q)` into an
   accelerated `+1/64` `q`-series with `q`-polynomial `sixtyFourthPolyAlg`.
2. **Section 3.4 / Section 4.4 Example 35 (`qAnalogue_zeilberger`)**: Campbell's exterior-disk
   `q`-analogue of Zeilberger's `4 π^2 / 3` formula over any complete normed field `𝕜` with
   `1 < ‖q‖`, obtained by specializing `theoremsixtyfourth_alg` at `(q, q, q^2, q^2)` in base `q`.
3. **Section 4.4 Example 36 (`chuEx36Rat`, `qAnalogue_chu_ex36`)**: Campbell's exterior-disk
   `q`-analogue of Chu's `9 π / 4` formula over any complete normed field `𝕜` with `1 < ‖q‖`,
   obtained by specializing `theoremsixtyfourth_alg` at `(q, q, q^2, q^3)` in base `q^2`.
4. **Section 4.4 Example 37 (`qAnalogue_ex37`)**: the exterior-disk (`1 < q : ℝ`) `q`-analogue at
   `(a, b, c, d) = (1/2, 1/6, 1, 1)` of the Ramanujan-type series for
   `2^(14/3) √3 Γ(1/3)^3 / π^2`.

## Main declarations

* `Papers.arxiv_2602_14314.sixtyFourthPolyAlg`,
  `Papers.arxiv_2602_14314.theoremsixtyfourth_alg`,
  `Papers.arxiv_2602_14314.theoremsixtyfourth`,
  `Papers.arxiv_2602_14314.theoremsixtyfourth_complex`.
* `Papers.arxiv_2602_14314.qAnalogue_zeilberger`.
* `Papers.arxiv_2602_14314.chuEx36Rat`, `Papers.arxiv_2602_14314.qAnalogue_chu_ex36`.
* `Papers.arxiv_2602_14314.qAnalogue_ex37`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{sectionZeilberger}` (lines 650--679) and Section 4.4 Example 35 (lines 1432--1437):
    `qAnalogue_zeilberger`.
  - `\label{Ffor64}` (lines 1420--1430):
    `sixtyFourthPolyAlg`, `sixtyFourthFbar`, `sixtyFourthRbar`, `sixtyFourthGbar`,
    `theoremsixtyfourth_alg`, `theoremsixtyfourth`, `theoremsixtyfourth_complex`.
  - Section 4.4 Example 36 (lines 1439--1474): `chuEx36Rat`, `qAnalogue_chu_ex36`.
  - Section 4.4 Example 37 (lines 1476--1490): `qAnalogue_ex37`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Section 4.4 Multiparameter `q`-WZ Theorem -/

section TheoremSixtyFourthQ

/-- The `q`-polynomial factor `p(n)` produced by `EKHAD`-normalization of the Section 4.4 seed
`F(n, k) = q^k (α q^n, β q^n; q)_k / (γ q^(2n), δ q^(2n); q)_k`, expressed in algebraic
parameters `α = q^a, β = q^b, γ = q^c, δ = q^d`. -/
def sixtyFourthPolyAlg {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) : R :=
  q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) +
    (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
      ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
      γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
    γ * δ * (q ^ n) ^ 4 *
      (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
        γ * δ * (γ + δ) * (q ^ n) ^ 2) -
    γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2)

theorem sixtyFourthPolyAlg_def {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) :
    sixtyFourthPolyAlg α β γ δ q n =
      q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) +
        (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
          ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
          γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
        γ * δ * (q ^ n) ^ 4 *
          (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
            γ * δ * (γ + δ) * (q ^ n) ^ 2) -
        γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) := by
  rfl

/-- Normalized bivariate sequence `\overline{F}(n, k; q)` obtained by `EKHAD`-normalization of
`\eqref{Ffor64}`. -/
noncomputable def sixtyFourthFbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  q ^ n *
    (q ^ k * (TauCeti.qPochhammer (α * q ^ n) q k * TauCeti.qPochhammer (β * q ^ n) q k /
      (TauCeti.qPochhammer (γ * q ^ (2 * n)) q k * TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
    (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
      TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (δ / α) q n *
      TauCeti.qPochhammer (γ / β) q n * TauCeti.qPochhammer (δ / β) q n /
      (TauCeti.qPochhammer γ q (2 * n) * TauCeti.qPochhammer δ q (2 * n) *
        TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n)))

theorem sixtyFourthFbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    sixtyFourthFbar α β γ δ q n k =
      q ^ n *
        (q ^ k * (TauCeti.qPochhammer (α * q ^ n) q k * TauCeti.qPochhammer (β * q ^ n) q k /
          (TauCeti.qPochhammer (γ * q ^ (2 * n)) q k *
            TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
        (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
          TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (δ / α) q n *
          TauCeti.qPochhammer (γ / β) q n * TauCeti.qPochhammer (δ / β) q n /
          (TauCeti.qPochhammer γ q (2 * n) * TauCeti.qPochhammer δ q (2 * n) *
            TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n))) := by
  rfl

/-- `q`-WZ rational certificate `\overline{R}(n, k; q)` for `sixtyFourthFbar`. -/
noncomputable def sixtyFourthRbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  (q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q⁻¹) ^ k +
    (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
      ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
      γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
    γ * δ * (q ^ n) ^ 4 *
      (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
        γ * δ * (γ + δ) * (q ^ n) ^ 2) * q ^ k -
    γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) * (q ^ k) ^ 2) /
    ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
      (1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k)))

theorem sixtyFourthRbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    sixtyFourthRbar α β γ δ q n k =
      (q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q⁻¹) ^ k +
        (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
          ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
          γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
        γ * δ * (q ^ n) ^ 4 *
          (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
            γ * δ * (γ + δ) * (q ^ n) ^ 2) * q ^ k -
        γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) * (q ^ k) ^ 2) /
        ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
          (1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k))) := by
  rfl

/-- Companion bivariate sequence `\overline{G}(n, k; q)` for `sixtyFourthFbar`. -/
noncomputable def sixtyFourthGbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  sixtyFourthRbar α β γ δ q n k * sixtyFourthFbar α β γ δ q n k

theorem sixtyFourthGbar_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    sixtyFourthGbar α β γ δ q n k =
      sixtyFourthRbar α β γ δ q n k * sixtyFourthFbar α β γ δ q n k := by
  rfl

private lemma qPochhammer_mul_shift_succ64 {R : Type*} [CommRing R] (x q : R) (n k : ℕ) :
    TauCeti.qPochhammer x q (n + 1) * TauCeti.qPochhammer (x * q ^ (n + 1)) q k =
      TauCeti.qPochhammer x q n * TauCeti.qPochhammer (x * q ^ n) q k *
        (1 - x * q ^ (n + k)) := by
  rw [← TauCeti.qPochhammer_add x q (n + 1) k, ← TauCeti.qPochhammer_add x q n k,
    show n + 1 + k = (n + k) + 1 by omega, TauCeti.qPochhammer_succ]

private lemma qPochhammer_two_mul_shift_succ64 {R : Type*} [CommRing R] (x q : R) (n k : ℕ) :
    TauCeti.qPochhammer x q (2 * (n + 1)) * TauCeti.qPochhammer (x * q ^ (2 * (n + 1))) q k =
      TauCeti.qPochhammer x q (2 * n) * TauCeti.qPochhammer (x * q ^ (2 * n)) q k *
        (1 - x * q ^ (2 * n + k)) * (1 - x * q ^ (2 * n + k + 1)) := by
  rw [← TauCeti.qPochhammer_add x q (2 * (n + 1)) k, ← TauCeti.qPochhammer_add x q (2 * n) k,
    show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
    TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]

private lemma sixtyFourth_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer (γ * q ^ (2 * n)) q k ≠ 0 ∧
      TauCeti.qPochhammer (δ * q ^ (2 * n)) q k ≠ 0 ∧
      TauCeti.qPochhammer γ q (2 * n) ≠ 0 ∧ TauCeti.qPochhammer δ q (2 * n) ≠ 0 ∧
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 ∧
      α * β - γ * δ * q ^ (2 * n) ≠ 0 ∧ α * β * q - γ * δ * q ^ (2 * n) ≠ 0 := by
  have hgn : TauCeti.qPochhammer (γ * q ^ (2 * n)) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj; apply hγ (2 * n + j); rw [pow_add, ← mul_assoc, hj, sub_self]
  have hdn : TauCeti.qPochhammer (δ * q ^ (2 * n)) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj; apply hδ (2 * n + j); rw [pow_add, ← mul_assoc, hj, sub_self]
  have hg : TauCeti.qPochhammer γ q (2 * n) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hγ j)).symm
  have hd : TauCeti.qPochhammer δ q (2 * n) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hδ j)).symm
  have hgd : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 := by
    simpa only [pow_zero, mul_one, pow_one] using
      qPochhammer_div_mul_pow_ne_zero hq habcd 0 1 (2 * n)
  have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
    rw [norm_mul (γ * δ), norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
  have hab_le : ‖α * β‖ ≤ ‖α * β * q‖ := by
    rw [norm_mul (α * β) q]; exact le_mul_of_one_le_right (norm_nonneg _) hq.le
  refine ⟨hgn, hdn, hg, hd, hgd, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have heq : ‖α * β‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    linarith
  · have heq : ‖α * β * q‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    linarith

private lemma sixtyFourthFbar_k_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    sixtyFourthFbar α β γ δ q n (k + 1) =
      ((1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) * q /
        ((1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k)))) *
        sixtyFourthFbar α β γ δ q n k := by
  dsimp only [sixtyFourthFbar]
  rw [TauCeti.qPochhammer_succ (α * q ^ n) q k, TauCeti.qPochhammer_succ (β * q ^ n) q k,
    TauCeti.qPochhammer_succ (γ * q ^ (2 * n)) q k,
    TauCeti.qPochhammer_succ (δ * q ^ (2 * n)) q k,
    mul_assoc α, ← pow_add, mul_assoc β, ← pow_add, mul_assoc γ, ← pow_add,
    mul_assoc δ, ← pow_add, pow_succ q k]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma sixtyFourthFbar_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    sixtyFourthFbar α β γ δ q (n + 1) k =
      (q * (1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) *
        (1 - (γ / α) * q ^ n) * (1 - (δ / α) * q ^ n) *
        (1 - (γ / β) * q ^ n) * (1 - (δ / β) * q ^ n) /
        ((1 - γ * q ^ (2 * n + k)) * (1 - γ * q ^ (2 * n + k + 1)) *
          (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) *
        sixtyFourthFbar α β γ δ q n k := by
  have hrew : ∀ m : ℕ, sixtyFourthFbar α β γ δ q m k =
      q ^ m * q ^ k *
        ((TauCeti.qPochhammer α q m * TauCeti.qPochhammer (α * q ^ m) q k) *
          (TauCeti.qPochhammer β q m * TauCeti.qPochhammer (β * q ^ m) q k) *
          TauCeti.qPochhammer (γ / α) q m * TauCeti.qPochhammer (δ / α) q m *
          TauCeti.qPochhammer (γ / β) q m * TauCeti.qPochhammer (δ / β) q m) /
        ((TauCeti.qPochhammer γ q (2 * m) * TauCeti.qPochhammer (γ * q ^ (2 * m)) q k) *
          (TauCeti.qPochhammer δ q (2 * m) * TauCeti.qPochhammer (δ * q ^ (2 * m)) q k) *
          TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * m)) := fun m ↦ by
    dsimp only [sixtyFourthFbar]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrew (n + 1), hrew n,
    qPochhammer_mul_shift_succ64 α q n k, qPochhammer_mul_shift_succ64 β q n k,
    qPochhammer_two_mul_shift_succ64 γ q n k, qPochhammer_two_mul_shift_succ64 δ q n k,
    TauCeti.qPochhammer_succ (γ / α) q n, TauCeti.qPochhammer_succ (δ / α) q n,
    TauCeti.qPochhammer_succ (γ / β) q n, TauCeti.qPochhammer_succ (δ / β) q n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n + 1),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n), pow_succ q n]
  simp only [div_eq_mul_inv, mul_inv]; ring

private def sixtyFourthNumAux {R : Type*} [CommRing R] (α' β' γ' δ' q Y : R) : R :=
  q * (α' * β' * (γ' + δ') - γ' * δ' * (α' + β')) +
    Y * (α' ^ 2 * β' ^ 2 * q - α' * β' * (α' + β') * (γ' + δ') * q +
      ((α' ^ 2 + β' ^ 2) * q - α' * β') * γ' * δ' + γ' ^ 2 * δ' ^ 2 * (q + 1)) +
    Y ^ 2 * (γ' * δ' * (α' * β' * (γ' + δ') * (q + 1) - γ' * δ' * (α' + β') * q -
      γ' * δ' * (γ' + δ'))) -
    Y ^ 3 * (γ' ^ 2 * δ' ^ 2 * (α' * β' - γ' * δ'))

private lemma sixtyFourth_wz_poly_eq {R : Type*} [CommRing R] (α' β' γ' δ' q Y : R) :
    (q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * (α' - γ') * (α' - δ') * (β' - γ') * (β' - δ') -
        (1 - γ' * Y) * (1 - γ' * Y * q) * (1 - δ' * Y) * (1 - δ' * Y * q) *
          (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ')) * Y =
      sixtyFourthNumAux α' β' γ' δ' q (Y * q) * ((1 - α' * Y) * (1 - β' * Y)) -
        sixtyFourthNumAux α' β' γ' δ' q Y * ((1 - γ' * Y * q) * (1 - δ' * Y * q)) := by
  dsimp only [sixtyFourthNumAux]
  ring

private lemma sixtyFourth_wz_alg {𝕜 : Type*} [Field 𝕜]
    {α' β' γ' δ' q Y : 𝕜} (hα' : α' ≠ 0) (hβ' : β' ≠ 0) (hq0 : q ≠ 0) (hY : Y ≠ 0)
    (hγY : 1 - γ' * Y ≠ 0) (hγYq : 1 - γ' * Y * q ≠ 0)
    (hδY : 1 - δ' * Y ≠ 0) (hδYq : 1 - δ' * Y * q ≠ 0)
    (hsub0 : α' * β' - γ' * δ' ≠ 0) (hsub1 : α' * β' * q - γ' * δ' ≠ 0) :
    (q * (1 - α' * Y) * (1 - β' * Y) * (1 - γ' / α') * (1 - δ' / α') *
        (1 - γ' / β') * (1 - δ' / β') /
        ((1 - γ' * Y) * (1 - γ' * Y * q) * (1 - δ' * Y) * (1 - δ' * Y * q) *
          (1 - γ' * δ' / (α' * β' * q)) * (1 - γ' * δ' / (α' * β')))) - 1 =
      ((sixtyFourthNumAux α' β' γ' δ' q (Y * q) /
          ((Y * q) * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
            (1 - γ' * Y * q) * (1 - δ' * Y * q))) *
        ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
        sixtyFourthNumAux α' β' γ' δ' q Y /
          (Y * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
            (1 - γ' * Y) * (1 - δ' * Y))) := by
  set Pgd : 𝕜 := (1 - γ' * Y) * (1 - γ' * Y * q) * (1 - δ' * Y) * (1 - δ' * Y * q)
  set D : 𝕜 := Pgd * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ')
  have hPgd : Pgd ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hγY hγYq) hδY) hδYq
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hPgd hsub0) hsub1
  have hab : α' * β' ≠ 0 := mul_ne_zero hα' hβ'
  have habq : α' * β' * q ≠ 0 := mul_ne_zero hab hq0
  have hL : (q * (1 - α' * Y) * (1 - β' * Y) * (1 - γ' / α') * (1 - δ' / α') *
      (1 - γ' / β') * (1 - δ' / β') /
      (Pgd * (1 - γ' * δ' / (α' * β' * q)) * (1 - γ' * δ' / (α' * β')))) - 1 =
      (q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * (α' - γ') * (α' - δ') *
        (β' - γ') * (β' - δ') - D) / D := by
    have hs1 : (1 - γ' / α') * α' = α' - γ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hα']
    have hs2 : (1 - δ' / α') * α' = α' - δ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hα']
    have hs3 : (1 - γ' / β') * β' = β' - γ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ']
    have hs4 : (1 - δ' / β') * β' = β' - δ' := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ']
    have hs5 : (1 - γ' * δ' / (α' * β' * q)) * (α' * β' * q) = α' * β' * q - γ' * δ' := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ habq]
    have hs6 : (1 - γ' * δ' / (α' * β')) * (α' * β') = α' * β' - γ' * δ' := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hab]
    have hden_ne : Pgd * (1 - γ' * δ' / (α' * β' * q)) * (1 - γ' * δ' / (α' * β')) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hPgd fun h0 ↦ hsub1 (by rw [← hs5, h0, zero_mul]))
        fun h0 ↦ hsub0 (by rw [← hs6, h0, zero_mul])
    have hq_eq : q * (1 - α' * Y) * (1 - β' * Y) * (1 - γ' / α') * (1 - δ' / α') *
        (1 - γ' / β') * (1 - δ' / β') /
        (Pgd * (1 - γ' * δ' / (α' * β' * q)) * (1 - γ' * δ' / (α' * β'))) =
        q ^ 2 * (1 - α' * Y) * (1 - β' * Y) * (α' - γ') * (α' - δ') *
          (β' - γ') * (β' - δ') / D := by
      rw [div_eq_div_iff hden_ne hD]
      dsimp only [D]
      rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
      generalize (1 - α' * Y) * (1 - β' * Y) = Pab
      generalize 1 - γ' / α' = u1; generalize 1 - δ' / α' = u2
      generalize 1 - γ' / β' = u3; generalize 1 - δ' / β' = u4
      generalize 1 - γ' * δ' / (α' * β' * q) = u5
      generalize 1 - γ' * δ' / (α' * β') = u6
      ring
    rw [hq_eq, div_sub_one hD]
  have hR : ((sixtyFourthNumAux α' β' γ' δ' q (Y * q) /
        ((Y * q) * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
          (1 - γ' * Y * q) * (1 - δ' * Y * q))) *
      ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
      sixtyFourthNumAux α' β' γ' δ' q Y /
        (Y * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
          (1 - γ' * Y) * (1 - δ' * Y))) =
      (sixtyFourthNumAux α' β' γ' δ' q (Y * q) * ((1 - α' * Y) * (1 - β' * Y)) -
        sixtyFourthNumAux α' β' γ' δ' q Y * ((1 - γ' * Y * q) * (1 - δ' * Y * q))) /
        (Y * D) := by
    have hd1 : (Y * q) * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
        (1 - γ' * Y * q) * (1 - δ' * Y * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hY hq0) hsub0) hsub1)
        hγYq) hδYq
    have hd2 : Y * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
        (1 - γ' * Y) * (1 - δ' * Y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hY hsub0) hsub1) hγY) hδY
    have ht1 : (sixtyFourthNumAux α' β' γ' δ' q (Y * q) /
        ((Y * q) * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') *
          (1 - γ' * Y * q) * (1 - δ' * Y * q))) *
        ((1 - α' * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) =
        sixtyFourthNumAux α' β' γ' δ' q (Y * q) * ((1 - α' * Y) * (1 - β' * Y)) / (Y * D) := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hγY hδY))
        (mul_ne_zero hY hD)]
      dsimp only [D, Pgd]; ring
    have ht2 : sixtyFourthNumAux α' β' γ' δ' q Y /
        (Y * (α' * β' - γ' * δ') * (α' * β' * q - γ' * δ') * (1 - γ' * Y) * (1 - δ' * Y)) =
        sixtyFourthNumAux α' β' γ' δ' q Y * ((1 - γ' * Y * q) * (1 - δ' * Y * q)) / (Y * D) := by
      rw [div_eq_div_iff hd2 (mul_ne_zero hY hD)]
      dsimp only [D, Pgd]; ring
    rw [ht1, ht2, ← div_sub_div_same]
  change (q * (1 - α' * Y) * (1 - β' * Y) * (1 - γ' / α') * (1 - δ' / α') *
      (1 - γ' / β') * (1 - δ' / β') /
      (Pgd * (1 - γ' * δ' / (α' * β' * q)) * (1 - γ' * δ' / (α' * β')))) - 1 = _
  rw [hL, hR, div_eq_div_iff hD (mul_ne_zero hY hD)]
  dsimp only [D, Pgd]
  linear_combination D * sixtyFourth_wz_poly_eq α' β' γ' δ' q Y

private lemma isWZPair_sixtyFourthFbar {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    IsWZPair (sixtyFourthFbar α β γ δ q) (sixtyFourthGbar α β γ δ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [isWZPair_iff]
  intro n k
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hq2n : q ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hq0
  have hq4n : q ^ (4 * n) ≠ 0 := pow_ne_zero (4 * n) hq0
  obtain ⟨_, _, _, _, _, hsub0_n, hsub1_n⟩ := sixtyFourth_denom_ne_zero hq habcd hγ hδ n k
  have hsub0' : (α * q ^ n) * (β * q ^ n) - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) ≠ 0 := by
    rw [show (α * q ^ n) * (β * q ^ n) - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) =
      q ^ (2 * n) * (α * β - γ * δ * q ^ (2 * n)) by
        rw [show 2 * n = n + n by omega, pow_add]; ring]
    exact mul_ne_zero hq2n hsub0_n
  have hsub1' : (α * q ^ n) * (β * q ^ n) * q - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) ≠ 0 := by
    rw [show (α * q ^ n) * (β * q ^ n) * q - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) =
      q ^ (2 * n) * (α * β * q - γ * δ * q ^ (2 * n)) by
        rw [show 2 * n = n + n by omega, pow_add]; ring]
    exact mul_ne_zero hq2n hsub1_n
  have halg := sixtyFourth_wz_alg (mul_ne_zero hα hqn) (mul_ne_zero hβ hqn) hq0
    (pow_ne_zero k hq0)
    (by rw [mul_assoc, ← pow_add]; exact hγ (2 * n + k))
    (by rw [mul_assoc (γ * _), ← pow_succ, mul_assoc, ← pow_add]; exact hγ (2 * n + (k + 1)))
    (by rw [mul_assoc, ← pow_add]; exact hδ (2 * n + k))
    (by rw [mul_assoc (δ * _), ← pow_succ, mul_assoc, ← pow_add]; exact hδ (2 * n + (k + 1)))
    hsub0' hsub1'
  have hdiv_n : ∀ x y : 𝕜, y ≠ 0 → (x * q ^ (2 * n)) / (y * q ^ n) = (x / y) * q ^ n :=
    fun x y hy ↦ by rw [show 2 * n = n + n by omega, pow_add]; field_simp [hy, hqn]
  have hgd1 : (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) / ((α * q ^ n) * (β * q ^ n) * q) =
      (γ * δ / (α * β * q)) * q ^ (2 * n) := by
    rw [show 2 * n = n + n by omega, pow_add]; field_simp [hα, hβ, hq0, hqn]
  have hgd2 : (γ * q ^ (2 * n)) * (δ * q ^ (2 * n)) / ((α * q ^ n) * (β * q ^ n)) =
      (γ * δ / (α * β * q)) * q ^ (2 * n + 1) := by
    rw [pow_succ, show 2 * n = n + n by omega, pow_add]; field_simp [hα, hβ, hq0, hqn]
  have hR_eq : ∀ m : ℕ,
      sixtyFourthNumAux (α * q ^ n) (β * q ^ n) (γ * q ^ (2 * n)) (δ * q ^ (2 * n)) q (q ^ m) /
        (q ^ m * ((α * q ^ n) * (β * q ^ n) - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n))) *
          ((α * q ^ n) * (β * q ^ n) * q - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n))) *
          (1 - (γ * q ^ (2 * n)) * q ^ m) * (1 - (δ * q ^ (2 * n)) * q ^ m)) =
      sixtyFourthRbar α β γ δ q n m := fun m ↦ by
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
    have hden_ne : (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
        (1 - γ * q ^ (2 * n + m)) * (1 - δ * q ^ (2 * n + m)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hsub0_n hsub1_n) (hγ (2 * n + m))) (hδ (2 * n + m))
    have hden_eq :
        q ^ m * ((α * q ^ n) * (β * q ^ n) - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n))) *
          ((α * q ^ n) * (β * q ^ n) * q - (γ * q ^ (2 * n)) * (δ * q ^ (2 * n))) *
          (1 - (γ * q ^ (2 * n)) * q ^ m) * (1 - (δ * q ^ (2 * n)) * q ^ m) =
        (q ^ m * q ^ (4 * n)) *
          ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
            (1 - γ * q ^ (2 * n + m)) * (1 - δ * q ^ (2 * n + m))) := by
      rw [mul_assoc γ (q ^ (2 * n)) (q ^ m), ← pow_add q (2 * n) m,
        mul_assoc δ (q ^ (2 * n)) (q ^ m), ← pow_add q (2 * n) m,
        show q ^ (2 * n) = (q ^ n) ^ 2 by rw [← pow_mul, mul_comm],
        show q ^ (4 * n) = (q ^ n) ^ 4 by rw [← pow_mul, mul_comm]]
      ring
    dsimp only [sixtyFourthRbar]
    rw [hden_eq, div_eq_div_iff (mul_ne_zero (mul_ne_zero hqm hq4n) hden_ne) hden_ne]
    dsimp only [sixtyFourthNumAux]
    rw [inv_pow q m,
      show q ^ (2 * n) = (q ^ n) ^ 2 by rw [← pow_mul, mul_comm],
      show q ^ (4 * n) = (q ^ n) ^ 4 by rw [← pow_mul, mul_comm],
      show q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q ^ m)⁻¹ +
          (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
            ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
            γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
          γ * δ * (q ^ n) ^ 4 * (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
            γ * δ * (γ + δ) * (q ^ n) ^ 2) * q ^ m -
          γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) * (q ^ m) ^ 2 =
        (q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n)) * (q ^ m)⁻¹ +
          ((α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
            ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
            γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
          γ * δ * (q ^ n) ^ 4 * (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
            γ * δ * (γ + δ) * (q ^ n) ^ 2) * q ^ m -
          γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) * (q ^ m) ^ 2) by ring]
    generalize (α * β - γ * δ * (q ^ n) ^ 2) * (α * β * q - γ * δ * (q ^ n) ^ 2) *
      (1 - γ * q ^ (2 * n + m)) * (1 - δ * q ^ (2 * n + m)) = Dcommon
    have hcancel : (q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q ^ m)⁻¹) *
        (q ^ m * (q ^ n) ^ 4) =
        q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q ^ n) ^ 4 := by
      rw [mul_assoc _ (q ^ m)⁻¹, ← mul_assoc (q ^ m)⁻¹, inv_mul_cancel₀ hqm, one_mul]
    linear_combination -Dcommon * hcancel
  have hR_k := hR_eq k
  have hR_k1 := hR_eq (k + 1)
  rw [pow_succ q k, ← mul_assoc (γ * q ^ (2 * n)) (q ^ k) q,
    ← mul_assoc (δ * q ^ (2 * n)) (q ^ k) q] at hR_k1
  rw [hdiv_n γ α hα, hdiv_n δ α hα, hdiv_n γ β hβ, hdiv_n δ β hβ, hgd1, hgd2, hR_k, hR_k1] at halg
  simp only [mul_assoc α, mul_assoc β, mul_assoc γ, mul_assoc δ, ← pow_add] at halg
  have hstep_n := sixtyFourthFbar_succ α β γ δ q n k
  rw [show 2 * n + k + 1 = 2 * n + (k + 1) by omega] at hstep_n
  dsimp only [sixtyFourthGbar]
  rw [hstep_n, sixtyFourthFbar_k_succ]
  linear_combination halg * sixtyFourthFbar α β γ δ q n k

private lemma exists_pos_le_finite64 {f : ℕ → ℝ} (M₀ : ℕ) (hf : ∀ m < M₀, 0 < f m) :
    ∃ c : ℝ, 0 < c ∧ ∀ m < M₀, c ≤ f m := by
  induction M₀ with
  | zero => exact ⟨1, zero_lt_one, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
  | succ M₀ ih =>
    obtain ⟨c, hc, hle⟩ := ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)
    refine ⟨min c (f M₀), lt_min hc (hf M₀ (Nat.lt_succ_self M₀)), fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact (min_le_left _ _).trans (hle m hlt)
    · exact min_le_right _ _

private lemma exists_pos_le_norm_qinv_pow_sub64 {𝕜 : Type*} [NormedField 𝕜] {δ q : 𝕜}
    (hq : 1 < ‖q‖) (hδ0 : δ ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖(q⁻¹) ^ m - δ‖ := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  have hpos_all : ∀ m : ℕ, 0 < ‖(q⁻¹) ^ m - δ‖ := fun m ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hδ m
      (by rw [← heq, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, sub_self]))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q⁻¹) hqi).eventually
      (gt_mem_nhds (half_pos hδ_pos))
  obtain ⟨c₀, hc₀, hfin⟩ := exists_pos_le_finite64 M₀ fun m _ ↦ hpos_all m
  refine ⟨min c₀ (‖δ‖ / 2), lt_min hc₀ (half_pos hδ_pos), fun m ↦ ?_⟩
  rcases lt_or_ge m M₀ with hlt | hge
  · exact (min_le_left _ _).trans (hfin m hlt)
  · have htri := norm_sub_norm_le δ ((q⁻¹) ^ m)
    rw [norm_sub_rev, norm_pow] at htri
    exact (min_le_right _ _).trans (by linarith [hM₀ m hge])

private lemma pow_mul_inv_pow_eq64 {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    {a b M e : ℕ} (ha : a ≤ M) (he : M - a + b = e) :
    q ^ a * (q⁻¹) ^ b = q ^ M * (q⁻¹) ^ e := by
  subst he
  have h1 : q ^ M * (q⁻¹) ^ (M - a) = q ^ a := by
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le ha]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
  rw [pow_add, ← mul_assoc, h1]

private lemma norm_mul_qinv_pow_le64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hqi : ‖q⁻¹‖ ≤ 1) (x : 𝕜) (m : ℕ) : ‖x * (q⁻¹) ^ m‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg _) hqi)

private lemma norm_add_qinv_le64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hqi : ‖q⁻¹‖ ≤ 1)
    {y : 𝕜} {B : ℝ} (hy : ‖y‖ ≤ B) (x : 𝕜) (m : ℕ) :
    ‖y + x * (q⁻¹) ^ m‖ ≤ B + ‖x‖ :=
  (norm_add_le _ _).trans (add_le_add hy (norm_mul_qinv_pow_le64 hqi x m))

private lemma norm_sub_qinv_le64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hqi : ‖q⁻¹‖ ≤ 1)
    {y : 𝕜} {B : ℝ} (hy : ‖y‖ ≤ B) (x : 𝕜) (m : ℕ) :
    ‖y - x * (q⁻¹) ^ m‖ ≤ B + ‖x‖ :=
  (norm_sub_le _ _).trans (add_le_add hy (norm_mul_qinv_pow_le64 hqi x m))

private lemma norm_sixtyFourthRbar_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, ‖sixtyFourthRbar α β γ δ q n k‖ ≤ M := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hq).le
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  obtain ⟨cγ, hcγ_pos, hcγ_le⟩ := exists_pos_le_norm_qinv_pow_sub64 hq hγ0 hγ
  obtain ⟨cδ, hcδ_pos, hcδ_le⟩ := exists_pos_le_norm_qinv_pow_sub64 hq hδ0 hδ
  have hgd_pos : 0 < ‖γ * δ‖ - ‖α * β * q‖ := sub_pos.mpr habcd
  have hgd_pos0 : 0 < ‖γ * δ‖ - ‖α * β‖ := by
    have hle : ‖α * β‖ ≤ ‖α * β * q‖ := by
      rw [norm_mul (α * β) q]; exact le_mul_of_one_le_right (norm_nonneg _) hq.le
    linarith
  set A1 : 𝕜 := q * α * β * (γ + δ)
  set A2 : 𝕜 := q * γ * δ * (α + β)
  set A3 : 𝕜 := α ^ 2 * β ^ 2 * q
  set A4 : 𝕜 := α * β * (α + β) * (γ + δ) * q
  set A5 : 𝕜 := ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ
  set A6 : 𝕜 := γ ^ 2 * δ ^ 2 * (q + 1)
  set A7 : 𝕜 := γ * δ * α * β * (γ + δ) * (q + 1)
  set A8 : 𝕜 := γ ^ 2 * δ ^ 2 * (α + β) * q
  set A9 : 𝕜 := γ ^ 2 * δ ^ 2 * (γ + δ)
  set A10 : 𝕜 := γ ^ 2 * δ ^ 2 * α * β
  set A11 : 𝕜 := γ ^ 3 * δ ^ 3
  set Cnum : ℝ :=
    ‖A1‖ + ‖A2‖ + ‖A3‖ + ‖A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ + ‖A10‖ + ‖A11‖
  set Cden : ℝ := (‖γ * δ‖ - ‖α * β‖) * (‖γ * δ‖ - ‖α * β * q‖) * cγ * cδ
  have hCden_pos : 0 < Cden := mul_pos (mul_pos (mul_pos hgd_pos0 hgd_pos) hcγ_pos) hcδ_pos
  have hCnum_nn : 0 ≤ Cnum := by dsimp only [Cnum]; positivity
  refine ⟨Cnum / Cden, div_nonneg hCnum_nn hCden_pos.le, fun n k ↦ ?_⟩
  set Nscaled : 𝕜 :=
    A1 * (q⁻¹) ^ (8 * n + 3 * k) - A2 * (q⁻¹) ^ (7 * n + 3 * k) +
      A3 * (q⁻¹) ^ (8 * n + 2 * k) - A4 * (q⁻¹) ^ (7 * n + 2 * k) +
      A5 * (q⁻¹) ^ (6 * n + 2 * k) + A6 * (q⁻¹) ^ (4 * n + 2 * k) +
      A7 * (q⁻¹) ^ (4 * n + k) - A8 * (q⁻¹) ^ (3 * n + k) -
      A9 * (q⁻¹) ^ (2 * n + k) - A10 * (q⁻¹) ^ (2 * n) + A11 * (q⁻¹) ^ 0
  have hrew : sixtyFourthRbar α β γ δ q n k =
      Nscaled / ((α * β * (q⁻¹) ^ (2 * n) - γ * δ) *
        (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) *
        ((q⁻¹) ^ (2 * n + k) - γ) * ((q⁻¹) ^ (2 * n + k) - δ)) := by
    dsimp only [sixtyFourthRbar]
    have hsub_q : ∀ (x y : 𝕜) (m : ℕ), x - y * q ^ m = q ^ m * (x * (q⁻¹) ^ m - y) :=
      fun x y m ↦ by
        rw [mul_sub, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one, mul_comm y]
    have hden_eq : (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
        (1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k)) =
        q ^ (8 * n + 2 * k) * ((α * β * (q⁻¹) ^ (2 * n) - γ * δ) *
          (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) *
          ((q⁻¹) ^ (2 * n + k) - γ) * ((q⁻¹) ^ (2 * n + k) - δ)) := by
      rw [hsub_q (α * β), hsub_q (α * β * q), hsub_q 1 γ (2 * n + k),
        hsub_q 1 δ (2 * n + k), one_mul]
      have hq8 : q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n + k) * q ^ (2 * n + k) =
          q ^ (8 * n + 2 * k) := by simp only [← pow_add]; congr 1; omega
      rw [← hq8]; ring
    have ht1 := pow_mul_inv_pow_eq64 hq0 (a := 0) (b := k) (M := 8 * n + 2 * k)
      (e := 8 * n + 3 * k) (by omega) (by omega)
    have ht2 := pow_mul_inv_pow_eq64 hq0 (a := n) (b := k) (M := 8 * n + 2 * k)
      (e := 7 * n + 3 * k) (by omega) (by omega)
    have ht3 := pow_mul_inv_pow_eq64 hq0 (a := 0) (b := 0) (M := 8 * n + 2 * k)
      (e := 8 * n + 2 * k) (by omega) (by omega)
    have ht4 := pow_mul_inv_pow_eq64 hq0 (a := n) (b := 0) (M := 8 * n + 2 * k)
      (e := 7 * n + 2 * k) (by omega) (by omega)
    have ht5 := pow_mul_inv_pow_eq64 hq0 (a := 2 * n) (b := 0) (M := 8 * n + 2 * k)
      (e := 6 * n + 2 * k) (by omega) (by omega)
    have ht6 := pow_mul_inv_pow_eq64 hq0 (a := 4 * n) (b := 0) (M := 8 * n + 2 * k)
      (e := 4 * n + 2 * k) (by omega) (by omega)
    have ht7 := pow_mul_inv_pow_eq64 hq0 (a := 4 * n + k) (b := 0) (M := 8 * n + 2 * k)
      (e := 4 * n + k) (by omega) (by omega)
    have ht8 := pow_mul_inv_pow_eq64 hq0 (a := 5 * n + k) (b := 0) (M := 8 * n + 2 * k)
      (e := 3 * n + k) (by omega) (by omega)
    have ht9 := pow_mul_inv_pow_eq64 hq0 (a := 6 * n + k) (b := 0) (M := 8 * n + 2 * k)
      (e := 2 * n + k) (by omega) (by omega)
    have ht10 := pow_mul_inv_pow_eq64 hq0 (a := 6 * n + 2 * k) (b := 0) (M := 8 * n + 2 * k)
      (e := 2 * n) (by omega) (by omega)
    have hnum_eq : q ^ (8 * n + 2 * k) * Nscaled =
        q * (α * β * (γ + δ) - γ * δ * (α + β) * q ^ n) * (q⁻¹) ^ k +
          (α ^ 2 * β ^ 2 * q - α * β * (α + β) * (γ + δ) * q * q ^ n +
            ((α ^ 2 + β ^ 2) * q - α * β) * γ * δ * (q ^ n) ^ 2 +
            γ ^ 2 * δ ^ 2 * (q + 1) * (q ^ n) ^ 4) +
          γ * δ * (q ^ n) ^ 4 *
            (α * β * (γ + δ) * (q + 1) - γ * δ * (α + β) * q * q ^ n -
              γ * δ * (γ + δ) * (q ^ n) ^ 2) * q ^ k -
          γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 * (α * β - γ * δ * (q ^ n) ^ 2) * (q ^ k) ^ 2 := by
      dsimp only [Nscaled, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11]
      have hdist : ∀ x y : 𝕜, q ^ (8 * n + 2 * k) * (x + y) =
          q ^ (8 * n + 2 * k) * x + q ^ (8 * n + 2 * k) * y := mul_add _
      have hdist_s : ∀ x y : 𝕜, q ^ (8 * n + 2 * k) * (x - y) =
          q ^ (8 * n + 2 * k) * x - q ^ (8 * n + 2 * k) * y := mul_sub _
      have hcomm : ∀ (x : 𝕜) (e : ℕ),
          q ^ (8 * n + 2 * k) * (x * (q⁻¹) ^ e) = x * (q ^ (8 * n + 2 * k) * (q⁻¹) ^ e) :=
        fun x e ↦ by ring
      simp only [hdist, hdist_s, hcomm, ← ht1, ← ht2, ← ht3, ← ht4, ← ht5, ← ht6, ← ht7,
        ← ht8, ← ht9, ← ht10, pow_zero, mul_one, one_mul]
      simp only [pow_add, mul_comm _ n, mul_comm _ k, pow_mul]
      ring
    rw [← hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero (8 * n + 2 * k) hq0)]
  rw [hrew, norm_div]
  have b1 : ‖A1 * (q⁻¹) ^ (8 * n + 3 * k)‖ ≤ ‖A1‖ := norm_mul_qinv_pow_le64 hqi A1 _
  have hnum_le : ‖Nscaled‖ ≤ Cnum :=
    norm_add_qinv_le64 hqi (norm_sub_qinv_le64 hqi (norm_sub_qinv_le64 hqi
      (norm_sub_qinv_le64 hqi (norm_add_qinv_le64 hqi (norm_add_qinv_le64 hqi
        (norm_add_qinv_le64 hqi (norm_sub_qinv_le64 hqi (norm_add_qinv_le64 hqi
          (norm_sub_qinv_le64 hqi b1 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  have hden_ge : Cden ≤
      ‖(α * β * (q⁻¹) ^ (2 * n) - γ * δ) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) *
        ((q⁻¹) ^ (2 * n + k) - γ) * ((q⁻¹) ^ (2 * n + k) - δ)‖ := by
    have hd1 : ‖γ * δ‖ - ‖α * β‖ ≤ ‖α * β * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev] at ht; linarith [norm_mul_qinv_pow_le64 hqi (α * β) (2 * n)]
    have hd2 : ‖γ * δ‖ - ‖α * β * q‖ ≤ ‖α * β * q * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * q * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev] at ht; linarith [norm_mul_qinv_pow_le64 hqi (α * β * q) (2 * n)]
    rw [norm_mul, norm_mul, norm_mul]
    have hm12 := mul_le_mul hd1 hd2 hgd_pos.le (norm_nonneg _)
    have hm123 := mul_le_mul hm12 (hcγ_le (2 * n + k)) hcγ_pos.le (by positivity)
    exact mul_le_mul hm123 (hcδ_le (2 * n + k)) hcδ_pos.le (by positivity)
  exact div_le_div₀ hCnum_nn hnum_le hCden_pos hden_ge

private lemma sixtyFourthFbar_col_summable_and_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖sixtyFourthFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ sixtyFourthFbar α β γ δ q N k) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  let C : ℕ → 𝕜 := fun n ↦
    q * (1 - α * q ^ (n + k)) * (1 - β * q ^ (n + k)) *
      (1 - (γ / α) * q ^ n) * (1 - (δ / α) * q ^ n) *
      (1 - (γ / β) * q ^ n) * (1 - (δ / β) * q ^ n) /
      ((1 - γ * q ^ (2 * n + k)) * (1 - γ * q ^ (2 * n + k + 1)) *
        (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))
  have hC_zero : Tendsto C atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqi
    have hp1_sub : ∀ c : 𝕜, Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n - c) atTop (𝓝 (-c)) := fun c ↦ by
      simpa using hp.sub tendsto_const_nhds
    have hp2_sub : ∀ c : 𝕜, Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (2 * n) - c) atTop (𝓝 (-c)) := fun c ↦ by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).sub
        tendsto_const_nhds
    have hp6 : Tendsto (fun n : ℕ ↦ q * (q⁻¹) ^ (6 * n)) atTop (𝓝 0) := by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).const_mul q
    have hnum := (((((hp1_sub (α * q ^ k)).mul (hp1_sub (β * q ^ k))).mul
      (hp1_sub (γ / α))).mul (hp1_sub (δ / α))).mul (hp1_sub (γ / β))).mul (hp1_sub (δ / β))
    have hden := (((((hp2_sub (γ * q ^ k)).mul (hp2_sub (γ * q ^ (k + 1)))).mul
      (hp2_sub (δ * q ^ k))).mul (hp2_sub (δ * q ^ (k + 1)))).mul
      (hp2_sub (γ * δ / (α * β * q)))).mul (hp2_sub (γ * δ / (α * β)))
    have hden_ne : (-(γ * q ^ k)) * (-(γ * q ^ (k + 1))) * (-(δ * q ^ k)) *
        (-(δ * q ^ (k + 1))) * (-(γ * δ / (α * β * q))) * (-(γ * δ / (α * β))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero hγ0 (pow_ne_zero k hq0)))
        (neg_ne_zero.mpr (mul_ne_zero hγ0 (pow_ne_zero (k + 1) hq0))))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero k hq0))))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero (k + 1) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0)
          (mul_ne_zero (mul_ne_zero hα hβ) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0) (mul_ne_zero hα hβ)))
    have hlim := hp6.mul (hnum.div hden hden_ne)
    rw [zero_mul] at hlim
    refine hlim.congr fun n ↦ ?_
    have hfac : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x]
    have hfac_add : ∀ (x : 𝕜) (m r : ℕ),
        1 - x * q ^ (m + r) = q ^ m * ((q⁻¹) ^ m - x * q ^ r) := fun x m r ↦ by
      rw [add_comm m r, pow_add, ← mul_assoc, hfac]
    have hd6 : 1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1) =
        q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)) := by
      rw [show (γ * δ / (α * β * q)) * q ^ (2 * n + 1) = (γ * δ / (α * β)) * q ^ (2 * n) by
        rw [pow_succ']; field_simp [hα, hβ, hq0], hfac]
    dsimp only [C, Pi.div_apply]
    rw [add_assoc (2 * n) k 1, hfac_add α n k, hfac_add β n k, hfac (γ / α) n, hfac (δ / α) n,
      hfac (γ / β) n, hfac (δ / β) n, hfac_add γ (2 * n) k, hfac_add γ (2 * n) (k + 1),
      hfac_add δ (2 * n) k, hfac_add δ (2 * n) (k + 1),
      hfac (γ * δ / (α * β * q)) (2 * n), hd6]
    generalize (q⁻¹) ^ n - α * q ^ k = A1; generalize (q⁻¹) ^ n - β * q ^ k = A2
    generalize (q⁻¹) ^ n - γ / α = A3; generalize (q⁻¹) ^ n - δ / α = A4
    generalize (q⁻¹) ^ n - γ / β = A5; generalize (q⁻¹) ^ n - δ / β = A6
    generalize (q⁻¹) ^ (2 * n) - γ * q ^ k = D1
    generalize (q⁻¹) ^ (2 * n) - γ * q ^ (k + 1) = D2
    generalize (q⁻¹) ^ (2 * n) - δ * q ^ k = D3
    generalize (q⁻¹) ^ (2 * n) - δ * q ^ (k + 1) = D4
    generalize (q⁻¹) ^ (2 * n) - γ * δ / (α * β * q) = D5
    generalize (q⁻¹) ^ (2 * n) - γ * δ / (α * β) = D6
    have hnum_q : q * (q ^ n * A1) * (q ^ n * A2) * (q ^ n * A3) *
        (q ^ n * A4) * (q ^ n * A5) * (q ^ n * A6) =
        q ^ (6 * n) * (q * (A1 * A2 * A3 * A4 * A5 * A6)) := by
      have hq6 : q ^ n * q ^ n * q ^ n * q ^ n * q ^ n * q ^ n = q ^ (6 * n) := by
        simp only [← pow_add]; congr 1; omega
      rw [← hq6]; ring
    have hden_q : (q ^ (2 * n) * D1) * (q ^ (2 * n) * D2) * (q ^ (2 * n) * D3) *
        (q ^ (2 * n) * D4) * (q ^ (2 * n) * D5) * (q ^ (2 * n) * D6) =
        q ^ (6 * n) * (q ^ (6 * n) * (D1 * D2 * D3 * D4 * D5 * D6)) := by
      have hq12 : q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) *
          q ^ (2 * n) * q ^ (2 * n) = q ^ (6 * n) * q ^ (6 * n) := by
        simp only [← pow_add]; congr 1; omega
      rw [← mul_assoc (q ^ (6 * n)), ← hq12]; ring
    rw [hnum_q, hden_q, mul_div_mul_left _ _ (pow_ne_zero (6 * n) hq0),
      inv_pow q (6 * n), div_eq_mul_inv (q * _) (q ^ (6 * n) * _), mul_inv,
      div_eq_mul_inv (A1 * A2 * A3 * A4 * A5 * A6)]
    ring
  have hf : ∀ᶠ n : ℕ in atTop,
      sixtyFourthFbar α β γ δ q (n + 1) k = C n * sixtyFourthFbar α β γ δ q n k :=
    Eventually.of_forall fun n ↦ sixtyFourthFbar_succ α β γ δ q n k
  exact ⟨summable_norm_of_tendsto_factor_lt_one (by norm_num) hC_zero hf,
    tendsto_zero_of_tendsto_factor_lt_one (by norm_num) hC_zero hf⟩

private lemma qPochhammer_gd_shift_sixtyFourth {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) =
      (α * β - γ * δ) * (α * β * q - γ * δ) *
        TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
        TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n := by
  set x : 𝕜 := γ * δ / (α * β * q)
  have h1 : TauCeti.qPochhammer x q ((2 * n + 1) + 1) =
      TauCeti.qPochhammer x q (2 * n) * (1 - x * q ^ (2 * n)) * (1 - x * q ^ (2 * n + 1)) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, mul_assoc]
  have hx1 : x * q * q = γ * δ * q / (α * β) := by dsimp only [x]; field_simp [hα, hβ, hq0]
  have hx2 : (γ * δ * q / (α * β)) * q = γ * δ * q ^ 2 / (α * β) := by ring
  have h2 : TauCeti.qPochhammer x q ((2 * n + 1) + 1) =
      (1 - x) * (1 - x * q) *
        TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
        TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n := by
    rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left, ← mul_assoc,
      QCalculus.qPochhammer_two_mul, hx1, hx2]
    ring
  have heq := h1.symm.trans h2
  have hs1 : (1 - x * q ^ (2 * n)) * (α * β * q) = α * β * q - γ * δ * q ^ (2 * n) := by
    dsimp only [x]; field_simp [hα, hβ, hq0]
  have hs2 : (1 - x * q ^ (2 * n + 1)) * (α * β) = α * β - γ * δ * q ^ (2 * n) := by
    dsimp only [x]; rw [pow_succ]; field_simp [hα, hβ, hq0]
  have hs3 : (1 - x) * (α * β * q) = α * β * q - γ * δ := by
    dsimp only [x]; field_simp [hα, hβ, hq0]
  have hs4 : (1 - x * q) * (α * β) = α * β - γ * δ := by
    dsimp only [x]; field_simp [hα, hβ, hq0]
  calc
    TauCeti.qPochhammer x q (2 * n) *
        (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))
        = (TauCeti.qPochhammer x q (2 * n) * (1 - x * q ^ (2 * n)) *
            (1 - x * q ^ (2 * n + 1))) * ((α * β * q) * (α * β)) := by rw [← hs1, ← hs2]; ring
    _ = ((1 - x) * (1 - x * q) *
          TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) *
          ((α * β * q) * (α * β)) := by rw [heq]
    _ = ((1 - x * q) * (α * β)) * ((1 - x) * (α * β * q)) *
          TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n := by ring
    _ = _ := by rw [hs3, hs4]

/-- **Section 4.4 `q`-WZ Theorem (Campbell, `arXiv:2602.14314v1`) — general normed-field form**:
for any complete normed field `𝕜` and `q, α, β, γ, δ : 𝕜` with `1 < ‖q‖`,
`‖α * β * q‖ < ‖γ * δ‖`, `α ≠ 0`, `β ≠ 0`, and non-pole denominators `1 - γ q^m ≠ 0`,
`1 - δ q^m ≠ 0`, `EKHAD`-normalization of `\eqref{Ffor64}` equates
`(1 - γ)(1 - δ)(α β - γ δ)(α β q - γ δ) ₃ϕ₂(α, β, q; γ, δ | q; q)` with the accelerated
`+1/64` `q`-series involving `sixtyFourthPolyAlg`. -/
theorem theoremsixtyfourth_alg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
          TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (δ / α) q n *
          TauCeti.qPochhammer (γ / β) q n * TauCeti.qPochhammer (δ / β) q n /
          (TauCeti.qPochhammer (γ * q) (q ^ 2) n *
            TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n)) *
        sixtyFourthPolyAlg α β γ δ q n)
      ((1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ) *
        QCalculus.phi32 α β q γ δ q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨k₀, ρ, hρ0, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 1) (r₂ := 1) (s₁ := 2) (s₂ := 2)
      (by omega)
  obtain ⟨M, hM0, hR_le⟩ := norm_sixtyFourthRbar_le hq habcd hγ hδ
  have hF_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖sixtyFourthFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ sixtyFourthFbar α β γ δ q N k) atTop (𝓝 0) := fun k ↦
    sixtyFourthFbar_col_summable_and_tendsto hq habcd hα hβ k
  obtain ⟨_, hG0_norm, hsum_wz⟩ := hasSum_wz_of_uniform_cert_and_ratio
    (isWZPair_sixtyFourthFbar hq habcd hα hβ hγ hδ)
    (fun k ↦ (hF_col k).2) hM0
    (fun n k ↦ by
      dsimp only [sixtyFourthGbar]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR_le n k) (norm_nonneg _))
    (fun k _ ↦ (hF_col k).1) hρ0 hρ1
    (fun n k hk ↦ by
      obtain ⟨_, _, hstep⟩ := hbound n k hk
      simp only [one_mul] at hstep
      rw [sixtyFourthFbar_k_succ α β γ δ q n k, norm_mul]
      exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  have hphi : (∑' k : ℕ, sixtyFourthFbar α β γ δ q 0 k) = QCalculus.phi32 α β q γ δ q q := by
    rw [phi32_self_eq_tsum α β γ δ hq]
    refine tsum_congr fun k ↦ ?_
    simp only [sixtyFourthFbar, mul_zero, pow_zero, mul_one, one_mul,
      TauCeti.qPochhammer_zero, div_one]
    ring
  have hsum_G0 : HasSum (fun n : ℕ ↦ sixtyFourthGbar α β γ δ q n 0)
      (QCalculus.phi32 α β q γ δ q q) := by
    rw [← hphi, hsum_wz.tsum_eq]; exact hG0_norm.of_norm.hasSum
  refine (hsum_G0.mul_left ((1 - γ) * (1 - δ) * (α * β - γ * δ) *
    (α * β * q - γ * δ))).congr_fun fun n ↦ Eq.symm ?_
  obtain ⟨_, _, hg_2n, hd_2n, hgd_2n, hsub0_n, hsub1_n⟩ :=
    sixtyFourth_denom_ne_zero hq habcd hγ hδ n 0
  obtain ⟨_, _, _, _, _, hsub0_0, hsub1_0⟩ := sixtyFourth_denom_ne_zero hq habcd hγ hδ 0 0
  simp only [mul_zero, pow_zero, mul_one] at hsub0_0 hsub1_0
  have hg_2n0 : 1 - γ * q ^ (2 * n) ≠ 0 := hγ (2 * n)
  have hd_2n0 : 1 - δ * q ^ (2 * n) ≠ 0 := hδ (2 * n)
  have h1g : 1 - γ ≠ 0 := by simpa only [pow_zero, mul_one] using hγ 0
  have h1d : 1 - δ ≠ 0 := by simpa only [pow_zero, mul_one] using hδ 0
  have hpref_ne : (1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1g h1d) hsub0_0) hsub1_0
  have hγ_shift : TauCeti.qPochhammer γ q (2 * n) * (1 - γ * q ^ (2 * n)) =
      (1 - γ) * TauCeti.qPochhammer (γ * q) (q ^ 2) n *
        TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n := by
    rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
  have hδ_shift : TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n)) =
      (1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
        TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n := by
    rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
  have hgd_shift := qPochhammer_gd_shift_sixtyFourth (γ := γ) (δ := δ) hα hβ hq0 n
  dsimp only [sixtyFourthGbar, sixtyFourthRbar, sixtyFourthFbar]
  simp only [pow_zero, one_pow, add_zero, mul_one,
    TauCeti.qPochhammer_zero, div_one]
  change (1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ) *
      ((sixtyFourthPolyAlg α β γ δ q n /
          ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
            (1 - γ * q ^ (2 * n)) * (1 - δ * q ^ (2 * n)))) *
        (q ^ n * (_ / _))) = _
  generalize TauCeti.qPochhammer α q n * TauCeti.qPochhammer β q n *
    TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (δ / α) q n *
    TauCeti.qPochhammer (γ / β) q n * TauCeti.qPochhammer (δ / β) q n = Pnum
  generalize sixtyFourthPolyAlg α β γ δ q n = Ppoly
  set Pg : 𝕜 := TauCeti.qPochhammer (γ * q) (q ^ 2) n * TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n
  set Pd : 𝕜 := TauCeti.qPochhammer (δ * q) (q ^ 2) n * TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n
  set Pgd : 𝕜 := TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
    TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n
  rw [mul_assoc (1 - γ)] at hγ_shift
  rw [mul_assoc (1 - δ)] at hδ_shift
  rw [mul_assoc ((α * β - γ * δ) * (α * β * q - γ * δ))] at hgd_shift
  calc
    (1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ) *
        ((Ppoly / ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
            (1 - γ * q ^ (2 * n)) * (1 - δ * q ^ (2 * n)))) *
          (q ^ n * (Pnum / (TauCeti.qPochhammer γ q (2 * n) *
            TauCeti.qPochhammer δ q (2 * n) *
            TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n)))))
        = ((1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ)) *
            (q ^ n * Pnum * Ppoly) /
            ((TauCeti.qPochhammer γ q (2 * n) * (1 - γ * q ^ (2 * n))) *
              (TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n))) *
              (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
                (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)))) := by
          field_simp [hg_2n, hd_2n, hgd_2n, hsub0_n, hsub1_n, hg_2n0, hd_2n0]
    _ = ((1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ)) *
          (q ^ n * Pnum * Ppoly) /
          (((1 - γ) * Pg) * ((1 - δ) * Pd) *
            (((α * β - γ * δ) * (α * β * q - γ * δ)) * Pgd)) := by
          rw [hγ_shift, hδ_shift, hgd_shift]
    _ = q ^ n * (Pnum / (Pg * Pd * Pgd)) * Ppoly := by
          rw [show ((1 - γ) * Pg) * ((1 - δ) * Pd) *
              (((α * β - γ * δ) * (α * β * q - γ * δ)) * Pgd) =
            ((1 - γ) * (1 - δ) * (α * β - γ * δ) * (α * β * q - γ * δ)) *
              (Pg * Pd * Pgd) by ring,
            mul_div_mul_left _ _ hpref_ne]
          simp only [div_eq_mul_inv]; ring
    _ = _ := by dsimp only [Pg, Pd, Pgd]; simp only [mul_assoc]

/-- **Section 4.4 `q`-WZ Theorem (real-parameter real-base specialization)**:
for `1 < q : ℝ` and real parameters `a, b, c, d : ℝ` satisfying `|q^(a + b + 1) / q^(c + d)| < 1`
and `∀ m : ℕ, c + m ≠ 0` and `∀ m : ℕ, d + m ≠ 0`, `theoremsixtyfourth_alg` specializes directly
to `q^a, q^b, q^c, q^d`. -/
theorem theoremsixtyfourth {a b c d q : ℝ} (hq : 1 < q)
    (hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ a) q n * TauCeti.qPochhammer (q ^ b) q n *
          TauCeti.qPochhammer (q ^ (-a + c)) q n * TauCeti.qPochhammer (q ^ (-a + d)) q n *
          TauCeti.qPochhammer (q ^ (-b + c)) q n * TauCeti.qPochhammer (q ^ (-b + d)) q n /
          (TauCeti.qPochhammer (q ^ (c + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (c + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 2)) (q ^ 2) n)) *
        sixtyFourthPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ c) * (1 - q ^ d) * (q ^ (a + b) - q ^ (c + d)) *
        (q ^ (a + b + 1) - q ^ (c + d)) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_norm : 1 < ‖q‖ := by rwa [Real.norm_eq_abs, abs_of_pos hq_pos]
  obtain ⟨_, habcd⟩ := abs_rpow_mul_lt_of_div_lt_one hq hconv
  have rpow_ne_one : ∀ {x : ℝ}, x ≠ 0 → q ^ x ≠ 1 := fun {x} hx hp ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hp
    · exact (Real.one_lt_rpow hq hgt).ne' hp
  have hqc : ∀ m : ℕ, 1 - q ^ c * q ^ m ≠ 0 := fun m hm ↦
    rpow_ne_one (hc m) (by rw [Real.rpow_add hq_pos, Real.rpow_natCast]; linear_combination -hm)
  have hqd : ∀ m : ℕ, 1 - q ^ d * q ^ m ≠ 0 := fun m hm ↦
    rpow_ne_one (hd m) (by rw [Real.rpow_add hq_pos, Real.rpow_natCast]; linear_combination -hm)
  have h := theoremsixtyfourth_alg hq_norm habcd (Real.rpow_pos_of_pos hq_pos a).ne'
    (Real.rpow_pos_of_pos hq_pos b).ne' hqc hqd
  have hadd : ∀ x y : ℝ, q ^ x * q ^ y = q ^ (x + y) := fun x y ↦ (Real.rpow_add hq_pos x y).symm
  have hsub : ∀ x y : ℝ, q ^ x / q ^ y = q ^ (-y + x) := fun x y ↦ by
    rw [← Real.rpow_sub hq_pos]; congr 1; ring
  have hmul1 : ∀ x : ℝ, q ^ x * q = q ^ (x + 1) := fun x ↦ (Real.rpow_add_one hq_pos.ne' x).symm
  have hmul2 : ∀ x : ℝ, q ^ x * q ^ 2 = q ^ (x + 2) := fun x ↦ by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos]; norm_num
  have egd1 : q ^ c * q ^ d * q / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 1) := by
    rw [hadd c d, hmul1 (c + d), hadd a b, hsub]; congr 1; ring
  have egd2 : q ^ c * q ^ d * q ^ 2 / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 2) := by
    rw [hadd c d, hmul2 (c + d), hadd a b, hsub]; congr 1; ring
  have e3 : q ^ a * q ^ b * q = q ^ (a + b + 1) := by rw [hadd a b, hmul1 (a + b)]
  rw [hsub c a, hsub d a, hsub c b, hsub d b, hmul1 c, hmul2 c, hmul1 d, hmul2 d,
    egd1, egd2, e3, hadd a b, hadd c d] at h
  exact h

/-- **Section 4.4 `q`-WZ Theorem (complex-base specialization)**:
for `q : ℂ` with `1 < ‖q‖` and real parameters `a, b, c, d : ℝ` satisfying
`‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1` and non-pole denominators
`1 - q ^ (c : ℂ) * q ^ m ≠ 0`, `1 - q ^ (d : ℂ) * q ^ m ≠ 0`. -/
theorem theoremsixtyfourth_complex {a b c d : ℝ} {q : ℂ} (hq : 1 < ‖q‖)
    (hconv : ‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1)
    (hc : ∀ m : ℕ, 1 - q ^ (c : ℂ) * q ^ m ≠ 0)
    (hd : ∀ m : ℕ, 1 - q ^ (d : ℂ) * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (a : ℂ)) q n * TauCeti.qPochhammer (q ^ (b : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-a + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-a + d : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + d : ℝ) : ℂ)) q n /
          (TauCeti.qPochhammer (q ^ ((c + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((c + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 2 : ℝ) : ℂ)) (q ^ 2) n)) *
        sixtyFourthPolyAlg (q ^ (a : ℂ)) (q ^ (b : ℂ)) (q ^ (c : ℂ)) (q ^ (d : ℂ)) q n)
      ((1 - q ^ (c : ℂ)) * (1 - q ^ (d : ℂ)) *
        (q ^ ((a + b : ℝ) : ℂ) - q ^ ((c + d : ℝ) : ℂ)) *
        (q ^ ((a + b + 1 : ℝ) : ℂ) - q ^ ((c + d : ℝ) : ℂ)) *
        QCalculus.phi32 (q ^ (a : ℂ)) (q ^ (b : ℂ)) q (q ^ (c : ℂ)) (q ^ (d : ℂ)) q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hconv' : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hconv
  obtain ⟨_, habcd⟩ := norm_cpow_mul_lt_of_div_lt_one hq hconv'
  have h := theoremsixtyfourth_alg hq habcd (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) hc hd
  have hadd : ∀ x y : ℝ, q ^ (x : ℂ) * q ^ (y : ℂ) = q ^ ((x + y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hq0]
  have hsub : ∀ x y : ℝ, q ^ (x : ℂ) / q ^ (y : ℂ) = q ^ ((-y + x : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_comm, ← Complex.cpow_sub _ _ hq0]; rfl
  have hmul1 : ∀ x : ℝ, q ^ (x : ℂ) * q = q ^ ((x + 1 : ℝ) : ℂ) := fun x ↦ by
    calc q ^ (x : ℂ) * q = q ^ (x : ℂ) * q ^ ((1 : ℝ) : ℂ) := by
            rw [Complex.ofReal_one, Complex.cpow_one]
      _ = q ^ ((x + 1 : ℝ) : ℂ) := hadd x 1
  have hmul2 : ∀ x : ℝ, q ^ (x : ℂ) * q ^ 2 = q ^ ((x + 2 : ℝ) : ℂ) := fun x ↦ by
    calc q ^ (x : ℂ) * q ^ 2 = q ^ (x : ℂ) * q ^ ((2 : ℝ) : ℂ) := by
            rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, Complex.cpow_two]
      _ = q ^ ((x + 2 : ℝ) : ℂ) := hadd x 2
  have e3 : q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b + 1 : ℝ) : ℂ) := by
    rw [hadd a b, hmul1 (a + b)]
  have egd1 : q ^ (c : ℂ) * q ^ (d : ℂ) * q / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 1 : ℝ) : ℂ) := by
    rw [hadd c d, hmul1 (c + d), hadd a b, hsub]; congr 2; ring
  have egd2 : q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ 2 / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 2 : ℝ) : ℂ) := by
    rw [hadd c d, hmul2 (c + d), hadd a b, hsub]; congr 2; ring
  rw [hsub c a, hsub d a, hsub c b, hsub d b, hmul1 c, hmul2 c, hmul1 d, hmul2 d,
    egd1, egd2, e3, hadd a b, hadd c d] at h
  exact h

end TheoremSixtyFourthQ

/-! ### Part 2: Section 3.4 and Section 4.4 Examples 35--37 `q`-Specializations -/

section SixtyFourthSpecializations

private lemma one_sub_pow_ne_zero64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : 1 - q ^ m ≠ 0 := by
  intro h0
  have heq : q ^ m = 1 := by linear_combination -h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma pow_add_one_ne_zero64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {m : ℕ} (hm : 0 < m) : q ^ m + 1 ≠ 0 := by
  intro h0
  have heq : q ^ m = -1 := by linear_combination h0
  have hnorm : ‖q ^ m‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hq hm.ne']

private lemma qPochhammer_pow_ne_zero64 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) {a s : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  apply one_sub_pow_ne_zero64 hq (Nat.add_pos_left ha (s * j))
  rw [pow_add, pow_mul, hj, sub_self]

private lemma qPochhammer_pow_shift_mul64 {R : Type*} [CommRing R] (q : R) (a s n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ s) n * (1 - q ^ (s * n + a)) =
      (1 - q ^ a) * TauCeti.qPochhammer (q ^ (a + s)) (q ^ s) n := by
  have hk := TauCeti.qPochhammer_succ (q ^ a) (q ^ s) n
  have hl := TauCeti.qPochhammer_succ_left (q ^ a) (q ^ s) n
  rw [← pow_mul, ← pow_add, add_comm a (s * n)] at hk
  rw [← pow_add] at hl
  exact hk.symm.trans hl

/-- **Section 3.4 / Section 4.4 Example 35** (`q`-analogue of Zeilberger's `4 π^2 / 3` formula):
valid for every `q` in a complete normed field `𝕜` with `1 < ‖q‖`, proved by specializing
`theoremsixtyfourth_alg` at `(α, β, γ, δ) = (q, q, q^2, q^2)` in base `q`. -/
theorem qAnalogue_zeilberger {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    -(1 - q) ^ 3 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 =
      ∑' n : ℕ, q ^ n *
        (TauCeti.qPochhammer q q n ^ 6 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 3)) *
        ((-3 * q ^ (n + 1) + q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) +
            3 * q ^ (3 * n + 2) + 3 * q ^ (4 * n + 3) + q ^ (5 * n + 4) - 3) /
          (q ^ (n + 1) + 1) ^ 3) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have habcd : ‖q * q * q‖ < ‖q ^ 2 * q ^ 2‖ := by
    simp only [norm_mul, norm_pow]
    rw [show ‖q‖ * ‖q‖ * ‖q‖ = ‖q‖ ^ 3 by ring, show ‖q‖ ^ 2 * ‖q‖ ^ 2 = ‖q‖ ^ 4 by ring]
    exact pow_lt_pow_right₀ hq (by omega)
  have hq2_ne : ∀ m : ℕ, 1 - q ^ 2 * q ^ m ≠ 0 := fun m ↦ by
    rw [← pow_add]; exact one_sub_pow_ne_zero64 hq (Nat.add_pos_left (by omega) _)
  have hthm := theoremsixtyfourth_alg (α := q) (β := q) (γ := q ^ 2) (δ := q ^ 2) (q := q)
    hq habcd hq0 hq0 hq2_ne hq2_ne
  have hphi : QCalculus.phi32 q q q (q ^ 2) (q ^ 2) q q =
      (1 - q) ^ 2 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 := by
    rw [phi32_self_eq_tsum q q (q ^ 2) (q ^ 2) hq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hd1 : TauCeti.qPochhammer (q ^ 2) q k ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_ne_zero64 hq (s := 1) (by omega) k
    have hd2 : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
    have hrat : TauCeti.qPochhammer q q k / TauCeti.qPochhammer (q ^ 2) q k =
        (1 - q) / (1 - q ^ (k + 1)) := by
      rw [div_eq_div_iff hd1 hd2]
      simpa only [pow_one, one_mul, show 1 + 1 = 2 by omega] using
        qPochhammer_pow_shift_mul64 q 1 1 k
    calc
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k /
          (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (q ^ 2) q k)) * q ^ k
          = (TauCeti.qPochhammer q q k / TauCeti.qPochhammer (q ^ 2) q k) ^ 2 * q ^ k := by ring
      _ = _ := by rw [hrat]; field_simp [hd2]
  rw [hphi] at hthm
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
  have hcoeff_ne : -(q ^ 5 * (1 - q ^ 2) ^ 3) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 5 hq0) (pow_ne_zero 3 h1q2))
  have hsum : HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer q q n ^ 6 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 3)) *
        ((-3 * q ^ (n + 1) + q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) +
            3 * q ^ (3 * n + 2) + 3 * q ^ (4 * n + 3) + q ^ (5 * n + 4) - 3) /
          (q ^ (n + 1) + 1) ^ 3))
      (-(1 - q) ^ 3 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2) := by
    have hscale := hthm.mul_left (-(q ^ 5 * (1 - q ^ 2) ^ 3))⁻¹
    have hval : (-(q ^ 5 * (1 - q ^ 2) ^ 3))⁻¹ *
        ((1 - q ^ 2) * (1 - q ^ 2) * (q * q - q ^ 2 * q ^ 2) * (q * q * q - q ^ 2 * q ^ 2) *
          ((1 - q) ^ 2 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2)) =
        -(1 - q) ^ 3 * ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 := by
      generalize ∑' k : ℕ, q ^ k / (1 - q ^ (k + 1)) ^ 2 = S
      rw [show (1 - q ^ 2) * (1 - q ^ 2) * (q * q - q ^ 2 * q ^ 2) *
          (q * q * q - q ^ 2 * q ^ 2) * ((1 - q) ^ 2 * S) =
          (-(q ^ 5 * (1 - q ^ 2) ^ 3)) * (-(1 - q) ^ 3 * S) by ring]
      field_simp [hcoeff_ne]
    rw [hval] at hscale
    refine hscale.congr_fun fun n ↦ Eq.symm ?_
    have hr1 : q ^ 2 / q = q := by field_simp [hq0]
    have hr4 : q ^ 2 * q ^ 2 * q / (q * q) = q ^ 3 := by field_simp [hq0]
    have hr5 : q ^ 2 * q ^ 2 * q ^ 2 / (q * q) = q ^ 4 := by field_simp [hq0]
    have hr2 : q ^ 2 * q = q ^ 3 := by ring
    have hr3 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
    have hpow_split : ∀ r s : ℕ, q ^ (r * n + s) = (q ^ n) ^ r * q ^ s := fun r s ↦ by
      rw [pow_add, mul_comm r n, pow_mul]
    have hpoly : sixtyFourthPolyAlg q q (q ^ 2) (q ^ 2) q n =
        -(q ^ 5 * (1 - q ^ (n + 1)) ^ 3 *
          (-3 * q ^ (n + 1) + q ^ (2 * n + 1) - 2 * q ^ (2 * n + 2) +
            3 * q ^ (3 * n + 2) + 3 * q ^ (4 * n + 3) + q ^ (5 * n + 4) - 3)) := by
      dsimp only [sixtyFourthPolyAlg]
      rw [show q ^ (n + 1) = (q ^ n) ^ 1 * q ^ 1 by rw [pow_one, pow_one, pow_add, pow_one],
        hpow_split 2 1, hpow_split 2 2, hpow_split 3 2, hpow_split 4 3, hpow_split 5 4]
      ring
    have hs2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have hs3 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have h1_sub : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
    have h1_add : q ^ (n + 1) + 1 ≠ 0 := pow_add_one_ne_zero64 hq (by omega)
    have hq4_eq : TauCeti.qPochhammer (q ^ 4) (q ^ 2) n =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          ((1 - q ^ (n + 1)) * (q ^ (n + 1) + 1)) / (1 - q ^ 2) := by
      have hm := qPochhammer_pow_shift_mul64 q 2 2 n
      rw [show (2 : ℕ) + 2 = 4 by omega,
        show 1 - q ^ (2 * n + 2) = (1 - q ^ (n + 1)) * (q ^ (n + 1) + 1) by
          rw [show 2 * n + 2 = (n + 1) * 2 by omega, pow_mul]; ring] at hm
      exact (eq_div_iff h1q2).mpr ((mul_comm _ (1 - q ^ 2)).trans hm.symm)
    rw [hr1, hr4, hr5, hr2, hr3, hpoly, hq4_eq]
    field_simp [hcoeff_ne, hs2, hs3, h1q2, h1_sub, h1_add, hq0]
  exact hsum.tsum_eq.symm

/-- Rational factor `r(n)` in Campbell's Section 4.4 Example 36 `q`-analogue of Chu's `9 π / 4`
formula (`qaccelerateV238.tex`, lines 1447--1448). -/
noncomputable def chuEx36Rat {𝕜 : Type*} [Field 𝕜] (q : 𝕜) (n : ℕ) : 𝕜 :=
  (3 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 3) + q ^ (6 * n + 2) +
    q ^ (6 * n + 4) - 2 * q ^ (8 * n + 4) - 2 * q ^ (8 * n + 6) - 2 * q ^ (10 * n + 5) +
    q ^ (12 * n + 7) + q ^ (14 * n + 8) - q - 2) / (q ^ (2 * n + 1) + 1)

theorem chuEx36Rat_def {𝕜 : Type*} [Field 𝕜] (q : 𝕜) (n : ℕ) :
    chuEx36Rat q n =
      (3 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 3) + q ^ (6 * n + 2) +
        q ^ (6 * n + 4) - 2 * q ^ (8 * n + 4) - 2 * q ^ (8 * n + 6) -
        2 * q ^ (10 * n + 5) + q ^ (12 * n + 7) + q ^ (14 * n + 8) - q - 2) /
      (q ^ (2 * n + 1) + 1) := by
  rfl

/-- **Section 4.4 Example 36** (`q`-analogue of Chu's `9 π / 4` `+1/64` formula):
valid for every `q` in a complete normed field `𝕜` with `1 < ‖q‖`, proved by specializing
`theoremsixtyfourth_alg` at `(α, β, γ, δ) = (q, q, q^2, q^3)` in base `q^2`. -/
theorem qAnalogue_chu_ex36 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : 1 < ‖q‖) :
    -(1 - q) ^ 2 * (1 - q ^ 3) ^ 2 * ∑' k : ℕ,
        (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) =
      ∑' n : ℕ, q ^ (2 * n) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 4 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n *
            TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ^ 2 *
            TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ^ 2)) *
        chuEx36Rat q n := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hq2_norm : 1 < ‖q ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hq two_ne_zero
  have habcd : ‖q * q * q ^ 2‖ < ‖q ^ 2 * q ^ 3‖ := by
    simp only [norm_mul, norm_pow]
    rw [show ‖q‖ * ‖q‖ * ‖q‖ ^ 2 = ‖q‖ ^ 4 by ring, show ‖q‖ ^ 2 * ‖q‖ ^ 3 = ‖q‖ ^ 5 by ring]
    exact pow_lt_pow_right₀ hq (by omega)
  have hq2_ne : ∀ m : ℕ, 1 - q ^ 2 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero64 hq (Nat.add_pos_left (by omega) _)
  have hq3_ne : ∀ m : ℕ, 1 - q ^ 3 * (q ^ 2) ^ m ≠ 0 := fun m ↦ by
    rw [← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero64 hq (Nat.add_pos_left (by omega) _)
  have hthm := theoremsixtyfourth_alg (α := q) (β := q) (γ := q ^ 2) (δ := q ^ 3) (q := q ^ 2)
    hq2_norm habcd hq0 hq0 hq2_ne hq3_ne
  have hphi : QCalculus.phi32 q q (q ^ 2) (q ^ 2) (q ^ 3) (q ^ 2) (q ^ 2) =
      (1 - q) * ∑' k : ℕ,
        (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
    rw [phi32_self_eq_tsum q q (q ^ 2) (q ^ 3) hq2_norm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hd1 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) k ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) k
    have hd2 : 1 - q ^ (2 * k + 1) ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
    have hrat : TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k =
        (1 - q) / (1 - q ^ (2 * k + 1)) := by
      rw [div_eq_div_iff hd1 hd2]
      simpa only [pow_one, show 1 + 2 = 3 by omega] using qPochhammer_pow_shift_mul64 q 1 2 k
    rw [← pow_mul]
    calc
      (TauCeti.qPochhammer q (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 3) (q ^ 2) k)) *
          q ^ (2 * k)
          = (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 3) (q ^ 2) k) *
              (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) *
              q ^ (2 * k) := by ring
      _ = _ := by rw [hrat]; ring
  rw [hphi] at hthm
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
  have hcoeff_ne : -(q ^ 6 * (1 - q ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 6 hq0) h1q2)
  have hsum : HasSum (fun n : ℕ ↦
      q ^ (2 * n) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 4 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 4) (q ^ 4) n *
            TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ^ 2 *
            TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ^ 2)) *
        chuEx36Rat q n)
      (-(1 - q) ^ 2 * (1 - q ^ 3) ^ 2 * ∑' k : ℕ,
        (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
          (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)) := by
    have hscale := hthm.mul_left (-(q ^ 6 * (1 - q ^ 2)))⁻¹
    have hval : (-(q ^ 6 * (1 - q ^ 2)))⁻¹ *
        ((1 - q ^ 2) * (1 - q ^ 3) * (q * q - q ^ 2 * q ^ 3) * (q * q * q ^ 2 - q ^ 2 * q ^ 3) *
          ((1 - q) * ∑' k : ℕ,
            (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
              (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k))) =
        -(1 - q) ^ 2 * (1 - q ^ 3) ^ 2 * ∑' k : ℕ,
          (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
            (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
      generalize ∑' k : ℕ, (q ^ (2 * k) / (1 - q ^ (2 * k + 1))) *
        (TauCeti.qPochhammer q (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) = S
      rw [show (1 - q ^ 2) * (1 - q ^ 3) * (q * q - q ^ 2 * q ^ 3) *
          (q * q * q ^ 2 - q ^ 2 * q ^ 3) * ((1 - q) * S) =
          (-(q ^ 6 * (1 - q ^ 2))) * (-(1 - q) ^ 2 * (1 - q ^ 3) ^ 2 * S) by ring]
      field_simp [hcoeff_ne]
    rw [hval] at hscale
    refine hscale.congr_fun fun n ↦ Eq.symm ?_
    have hr1 : q ^ 2 / q = q := by field_simp [hq0]
    have hr2 : q ^ 3 / q = q ^ 2 := by field_simp [hq0]
    have hr7 : q ^ 2 * q ^ 3 * q ^ 2 / (q * q) = q ^ 5 := by field_simp [hq0]
    have hr8 : q ^ 2 * q ^ 3 * (q ^ 2) ^ 2 / (q * q) = q ^ 7 := by field_simp [hq0]
    have hr3 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
    have hr4 : q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 := by ring
    have hr5 : q ^ 3 * q ^ 2 = q ^ 5 := by ring
    have hr6 : q ^ 3 * (q ^ 2) ^ 2 = q ^ 7 := by ring
    have hq2_sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
    have hq2_n : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
    have hpow_split2 : ∀ r s : ℕ, q ^ (2 * r * n + s) = (q ^ (2 * n)) ^ r * q ^ s := fun r s ↦ by
      rw [pow_add, ← pow_mul, show 2 * n * r = 2 * r * n by ring]
    have hpoly : sixtyFourthPolyAlg q q (q ^ 2) (q ^ 3) (q ^ 2) n =
        -(q ^ 6 * (1 - q ^ (2 * n + 1)) *
          (3 * q ^ (2 * n + 2) + q ^ (4 * n + 1) + q ^ (4 * n + 3) + q ^ (6 * n + 2) +
            q ^ (6 * n + 4) - 2 * q ^ (8 * n + 4) - 2 * q ^ (8 * n + 6) -
            2 * q ^ (10 * n + 5) + q ^ (12 * n + 7) + q ^ (14 * n + 8) - q - 2)) := by
      dsimp only [sixtyFourthPolyAlg]
      rw [hq2_n,
        show q ^ (2 * n + 1) = (q ^ (2 * n)) ^ 1 * q ^ 1 by
          rw [pow_one, pow_one, pow_add, pow_one],
        show q ^ (2 * n + 2) = (q ^ (2 * n)) ^ 1 * q ^ 2 by rw [pow_one, pow_add],
        show 4 * n = 2 * 2 * n by omega, hpow_split2 2 1, hpow_split2 2 3,
        show 6 * n = 2 * 3 * n by omega, hpow_split2 3 2, hpow_split2 3 4,
        show 8 * n = 2 * 4 * n by omega, hpow_split2 4 4, hpow_split2 4 6,
        show 10 * n = 2 * 5 * n by omega, hpow_split2 5 5,
        show 12 * n = 2 * 6 * n by omega, hpow_split2 6 7,
        show 14 * n = 2 * 7 * n by omega, hpow_split2 7 8]
      ring
    have hs2 : TauCeti.qPochhammer (q ^ 2) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have hs4 : TauCeti.qPochhammer (q ^ 4) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have hs5 : TauCeti.qPochhammer (q ^ 5) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have hs7 : TauCeti.qPochhammer (q ^ 7) (q ^ 4) n ≠ 0 :=
      qPochhammer_pow_ne_zero64 hq (by omega) n
    have h1_sub : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero64 hq (by omega)
    have h1_add : q ^ (2 * n + 1) + 1 ≠ 0 := pow_add_one_ne_zero64 hq (by omega)
    have hq6_eq : TauCeti.qPochhammer (q ^ 6) (q ^ 4) n =
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) n *
          ((1 - q ^ (2 * n + 1)) * (q ^ (2 * n + 1) + 1)) / (1 - q ^ 2) := by
      have hm := qPochhammer_pow_shift_mul64 q 2 4 n
      rw [show (2 : ℕ) + 4 = 6 by omega,
        show 1 - q ^ (4 * n + 2) = (1 - q ^ (2 * n + 1)) * (q ^ (2 * n + 1) + 1) by
          rw [show 4 * n + 2 = (2 * n + 1) * 2 by omega, pow_mul]; ring] at hm
      exact (eq_div_iff h1q2).mpr ((mul_comm _ (1 - q ^ 2)).trans hm.symm)
    dsimp only [chuEx36Rat]
    rw [hr1, hr2, hr7, hr8, hr3, hr4, hr5, hr6, hq2_sq, hq2_n, hpoly, hq6_eq]
    field_simp [hcoeff_ne, hs2, hs4, hs5, hs7, h1q2, h1_sub, h1_add, hq0]
  exact hsum.tsum_eq.symm

/-- **Section 4.4 Example 37 `q`-specialization** (`(a, b, c, d) = (1/2, 1/6, 1, 1)`):
exterior-disk `q`-analogue (`1 < q : ℝ`) of the `+1/64` Ramanujan-type series for
`2^(14/3) √3 Γ(1/3)^3 / π^2`. -/
theorem qAnalogue_ex37 {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℝ)) q n ^ 3 *
          TauCeti.qPochhammer (q ^ (1 / 6 : ℝ)) q n *
          TauCeti.qPochhammer (q ^ (5 / 6 : ℝ)) q n ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ (7 / 3 : ℝ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (10 / 3 : ℝ)) (q ^ 2) n)) *
        sixtyFourthPolyAlg (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q n)
      ((1 - q) ^ 2 * (q ^ (2 / 3 : ℝ) - q ^ 2) * (q ^ (5 / 3 : ℝ) - q ^ 2) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q q q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hconv : |q ^ ((1 / 2 : ℝ) + 1 / 6 + 1) / q ^ ((1 : ℝ) + 1)| < 1 := by
    rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hq_pos _)),
      div_lt_one (Real.rpow_pos_of_pos hq_pos _)]
    exact (Real.rpow_lt_rpow_left_iff hq).mpr (by norm_num)
  have h := theoremsixtyfourth (a := 1 / 2) (b := 1 / 6) (c := 1) (d := 1) hq hconv
    (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hq2 : q ^ (2 : ℝ) = q ^ 2 := by exact_mod_cast Real.rpow_natCast q 2
  have hq3 : q ^ (3 : ℝ) = q ^ 3 := by exact_mod_cast Real.rpow_natCast q 3
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num,
    show (1 + 1 : ℝ) = 2 by norm_num,
    show (1 + 2 : ℝ) = 3 by norm_num,
    show -(1 / 2 : ℝ) - 1 / 6 + 1 + 1 + 1 = 7 / 3 by norm_num,
    show -(1 / 2 : ℝ) - 1 / 6 + 1 + 1 + 2 = 10 / 3 by norm_num,
    show (1 / 2 + 1 / 6 : ℝ) = 2 / 3 by norm_num,
    show (2 / 3 + 1 : ℝ) = 5 / 3 by norm_num,
    Real.rpow_one, hq2, hq3] at h
  rw [show (1 - q) * (1 - q) * (q ^ (2 / 3 : ℝ) - q ^ 2) * (q ^ (5 / 3 : ℝ) - q ^ 2) *
      QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q q q =
      (1 - q) ^ 2 * (q ^ (2 / 3 : ℝ) - q ^ 2) * (q ^ (5 / 3 : ℝ) - q ^ 2) *
        QCalculus.phi32 (q ^ (1 / 2 : ℝ)) (q ^ (1 / 6 : ℝ)) q q q q q by ring] at h
  exact h.congr_fun fun n ↦ by ring

end SixtyFourthSpecializations

end Papers.arxiv_2602_14314
