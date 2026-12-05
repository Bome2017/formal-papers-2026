module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.Nullcone
public import PaperLib.RepresentationTheory.Quiver.StackVolume
public import PaperLib.RingTheory.PowerSeries.MvPlethystic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Nilpotent Quiver Counting Polynomials, Gauge Group Orders, and Plethystic Expansion

This module formalizes Section 2 of Lydia Gösmann, *"A nilpotent version of the first Kac
conjecture"* (`arXiv:2610.37207v1`):

1. **Finite-field point count and explicit counting polynomial** (Corollary 2.1):
   Identifies the number of nilpotent representations of a finite quiver `Q` of dimension vector
   `d` over any finite field `k` with the evaluation of `Quiver.nullconeCountingPoly Q d` at
   `|k|`, and gives explicit polynomial, formal Laurent series, and finite-field formulas matching
   the ordered-decomposition expansion.
2. **Gauge group cardinality and sign-factor correction**:
   Proves that the cardinality of the vertex gauge group `TauCeti.GaugeGroup k (fun i ↦ Fin (d i)
   → k)` equals $(-1)^{\sum_i d_i} q^{\sum_i \binom{d_i}{2}} \prod_i (q)_{d_i}$, and constructs
   an explicit counterexample on `TauCeti.Quiver.OneLoop` in dimension `2` over `ZMod 2` showing
   that replacing $(-1)^{\sum_i d_i}$ by $(-1)^{|Q_0|}$ yields $-6 \ne 6$.
3. **Stack volume ratio, plethystic exponential, and explicit plethystic-logarithm expansion**:
   Proves `Quiver.nullconeLaurentSeries Q d = Quiver.nilpotentRepStackVol Q d *
   Quiver.gaugeGroupLaurentSeries Q d`, derives the plethystic exponential relation for the
   nilpotent Kac Laurent series, and proves the explicit Möbius--Adams--logarithm expansion.

## Main declarations

- `Papers.arxiv_2610_37207.corollary_2_1_nullcone_counting_poly`: finite-field point count of
  the quiver nullcone via `Quiver.nullconeCountingPoly`.
- `Papers.arxiv_2610_37207.nullconeCountingPoly_explicit_formula`,
  `Papers.arxiv_2610_37207.nullconeLaurentSeries_explicit_formula`: explicit ordered-decomposition
  formulas in `Polynomial ℤ` and `LaurentSeries ℚ`.
- `Papers.arxiv_2610_37207.finite_gaugeGroup`,
  `Papers.arxiv_2610_37207.natCard_gaugeGroup_eq_eval`,
  `Papers.arxiv_2610_37207.card_gaugeGroup_eq_eval`: cardinality of the vertex gauge group over
  a finite field.
- `Papers.arxiv_2610_37207.erratum_gaugeGroup_sign_counterexample`: counterexample over `ZMod 2`
  on `TauCeti.Quiver.OneLoop` in dimension `2` witnessing the sign exponent $\sum_i d_i$ versus
  $|Q_0|$.
- `Papers.arxiv_2610_37207.nilpotentRepStackVol_mul_gaugeGroup`,
  `Papers.arxiv_2610_37207.nilpotentRepStackVol_eq_div_gaugeGroup`,
  `Papers.arxiv_2610_37207.nilpotentModuliStackVol_eq_sum_div_gaugeGroup`: identification of the
  nilpotent representation and moduli stack volumes with ratios by the gauge group series.
- `Papers.arxiv_2610_37207.plethysticExp_nilpotentKac_eq_moduliStackVol`,
  `Papers.arxiv_2610_37207.moduliStackVol_eq_exp_divisorTransform_and_plethysticExp`,
  `Papers.arxiv_2610_37207.nilpotentKacLaurent_explicit_expansion`,
  `Papers.arxiv_2610_37207.nilpotentKacLaurent_substituted_formula`: plethystic exponential
  characterization, three-way exponential/divisor-transform identity, and explicit
  Möbius--Adams--logarithm formulas (including the substituted nullcone/gauge-group expansion)
  for `Quiver.nilpotentKacLaurent`.

## Source correspondence

- `main.tex` (`arXiv:2610.37207v1`), Section 2 (lines 119--182):
  - Corollary 2.1 (lines 143--152): `corollary_2_1_nullcone_counting_poly`,
    `nullconeCountingPoly_explicit_formula`, `nullconeLaurentSeries_explicit_formula`.
  - Equation `\label{volume nilp repres stack}` (lines 165--168): `natCard_gaugeGroup_eq_eval`,
    `card_gaugeGroup_eq_eval`, `erratum_gaugeGroup_sign_counterexample`,
    `nilpotentRepStackVol_mul_gaugeGroup`, `nilpotentModuliStackVol_eq_sum_div_gaugeGroup`.
  - Plethystic exponential and explicit plethystic-logarithm formulas (lines 155--180):
    `plethysticExp_nilpotentKac_eq_moduliStackVol`,
    `moduliStackVol_eq_exp_divisorTransform_and_plethysticExp`,
    `nilpotentKacLaurent_explicit_expansion`, `nilpotentKacLaurent_substituted_formula`.

## Formalization Notes

- In `arXiv:2610.37207v1` Section 2 (lines 167, 171--174, 179), the gauge-group denominator is
  printed with $(-1)^n$ (where $n = |Q_0|$) instead of $(-1)^{\sum_{i \in Q_0} d_i}$. For the
  one-loop quiver (`n = 1`) and dimension vector `(2)` over `ZMod 2`, the gauge group
  $\mathrm{GL}_2(\mathbb{F}_2)$ has order `6`, whereas the printed factor $(-1)^1$ yields `-6`
  (`erratum_gaugeGroup_sign_counterexample`). The repaired exponent $\sum_i d_i$ is proved in
  `card_gaugeGroup_eq_eval` and used throughout the stack-volume and plethystic-logarithm formulas.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37207

/-! ### Finite-field point count and nullcone counting polynomial -/

section NullconePolynomial

/-- Over any finite field `k`, the number of nilpotent representations of a finite quiver `Q` of
dimension vector `d` equals the evaluation of `Quiver.nullconeCountingPoly Q d` at `Fintype.card k`.
-/
theorem corollary_2_1_nullcone_counting_poly
    (k : Type*) [Field k] [Fintype k]
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    ((Nat.card { x : TauCeti.dimensionRepSpace k Q d // x.IsNilpotent } : ℕ) : ℤ) =
      Polynomial.eval (Fintype.card k : ℤ) (Quiver.nullconeCountingPoly Q d) :=
  Quiver.card_nilpotentRepSpace_eq_eval_nullconeCountingPoly k Q d

/-- Explicit ordered-decomposition formula for `Quiver.nullconeCountingPoly Q d` in `Polynomial ℤ`,
factoring out $(-1)^{\sum_i d_i}$. -/
theorem nullconeCountingPoly_explicit_formula
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) :
    Quiver.nullconeCountingPoly Q d =
      (-1 : Polynomial ℤ) ^ (∑ i : Q, d i) *
        ∑ ds ∈ Quiver.orderedDimDecomps Q d,
          (-1 : Polynomial ℤ) ^ ds.length *
            Polynomial.X ^ Quiver.nullconeExponent Q ds *
            ∏ i : Q, ∏ k : Fin ds.length,
              qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i) := by
  rw [Quiver.nullconeCountingPoly_eq_sum_orderedDimDecomps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ds _ ↦ ?_
  have hsummand : Quiver.nullconeSummand Q d ds =
      (-1 : Polynomial ℤ) ^ (∑ i : Q, d i + ds.length) *
        Polynomial.X ^ Quiver.nullconeExponent Q ds *
        ∏ i : Q, ∏ k : Fin ds.length,
          qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i) := rfl
  rw [hsummand, pow_add]
  ring

end NullconePolynomial

/-! ### Gauge group cardinality and sign-factor counterexample -/

section GaugeGroupOrder

private def glFinEquivLinearEquiv (k : Type*) [CommRing k] (m : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) k ≃ ((Fin m → k) ≃ₗ[k] (Fin m → k)) where
  toFun u := LinearEquiv.ofLinearMap (Matrix.toLin' u.val) (Matrix.toLin' u.inv)
    (by rw [← Matrix.toLin'_mul, u.val_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, u.inv_val, Matrix.toLin'_one])
  invFun e :=
    { val := LinearMap.toMatrix' e.toLinearMap
      inv := LinearMap.toMatrix' e.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  left_inv u := Units.ext (LinearMap.toMatrix'_toLin' u.val)
  right_inv e := LinearEquiv.ext fun v ↦ by
    change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) v = e v
    rw [Matrix.toLin'_toMatrix']
    rfl

/-- Over a finite commutative ring `k` and finite vertex set `Q`, the vertex gauge group
`TauCeti.GaugeGroup k (fun i ↦ Fin (d i) → k)` is finite. -/
theorem finite_gaugeGroup (k : Type*) [CommRing k] [Finite k]
    (Q : Type*) [Finite Q] (d : Q → ℕ) :
    Finite (TauCeti.GaugeGroup k (fun i : Q ↦ Fin (d i) → k)) := by
  have hgl : ∀ i : Q, Finite (Matrix.GeneralLinearGroup (Fin (d i)) k) :=
    fun i ↦ Finite.of_injective (fun u : Matrix.GeneralLinearGroup (Fin (d i)) k ↦ u.val)
      Units.val_injective
  have hcomp : ∀ i : Q, Finite ((Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k)) :=
    fun i ↦ Finite.of_equiv (Matrix.GeneralLinearGroup (Fin (d i)) k)
      (glFinEquivLinearEquiv k (d i))
  exact Pi.finite

private lemma sum_fin_val_eq_choose_two (m : ℕ) :
    (∑ j : Fin m, (j : ℕ)) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]
    rw [ih, Fin.val_last, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

private lemma natCard_linearEquiv_fin_eq (k : Type*) [Field k] [Fintype k] (m : ℕ) :
    ((Nat.card ((Fin m → k) ≃ₗ[k] (Fin m → k)) : ℕ) : ℤ) =
      (-1 : ℤ) ^ m * (Fintype.card k : ℤ) ^ m.choose 2 *
        ∏ r ∈ Finset.Icc 1 m, (1 - (Fintype.card k : ℤ) ^ r) := by
  rw [← Nat.card_congr (glFinEquivLinearEquiv k m), Matrix.card_GL_field]
  set q : ℕ := Fintype.card k
  have hq1 : 1 ≤ q := Fintype.card_pos
  rw [Nat.cast_prod]
  have hterm : ∀ j : Fin m,
      ((q ^ m - q ^ (j : ℕ) : ℕ) : ℤ) =
        (-1 : ℤ) * (q : ℤ) ^ (j : ℕ) * (1 - (q : ℤ) ^ (m - (j : ℕ))) := fun j ↦ by
    have hle : q ^ (j : ℕ) ≤ q ^ m := Nat.pow_le_pow_right hq1 (Nat.le_of_lt j.isLt)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    have hpow : (q : ℤ) ^ (j : ℕ) * (q : ℤ) ^ (m - (j : ℕ)) = (q : ℤ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
    linarith
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_fin_val_eq_choose_two]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    refine Finset.prod_nbij' (fun j : Fin (m + 1) ↦ m + 1 - (j : ℕ))
      (fun r ↦ if h : m + 1 - r < m + 1 then ⟨m + 1 - r, h⟩ else ⟨0, Nat.succ_pos m⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_Icc]
      omega
    · intro r _
      exact Finset.mem_univ _
    · intro j _
      have hsub : m + 1 - (m + 1 - (j : ℕ)) < m + 1 := by omega
      rw [dite_eq_left hsub]
      ext
      dsimp only
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hsub : m + 1 - r < m + 1 := by omega
      rw [dite_eq_left hsub]
      dsimp only
      omega
    · intro j _
      rfl

/-- Cardinality of the vertex gauge group `TauCeti.GaugeGroup k (fun i ↦ Fin (d i) → k)` over a
finite field `k` of order $q$, expressed via `Nat.card`:
$|G_{\mathbf{d}}(\mathbb{F}_q)| = (-1)^{\sum_i d_i} q^{\sum_i \binom{d_i}{2}} \prod_i (q)_{d_i}$.
-/
theorem natCard_gaugeGroup_eq_eval (k : Type*) [Field k] [Fintype k]
    (Q : Type*) [Fintype Q] (d : Q → ℕ) :
    ((Nat.card (TauCeti.GaugeGroup k (fun i : Q ↦ Fin (d i) → k)) : ℕ) : ℤ) =
      (-1 : ℤ) ^ (∑ i : Q, d i) *
        (Fintype.card k : ℤ) ^ (∑ i : Q, (d i).choose 2) *
        ∏ i : Q, ∏ r ∈ Finset.Icc 1 (d i), (1 - (Fintype.card k : ℤ) ^ r) := by
  have hcomp : ∀ i : Q, Finite ((Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k)) :=
    fun i ↦ Finite.of_equiv (Matrix.GeneralLinearGroup (Fin (d i)) k)
      (glFinEquivLinearEquiv k (d i))
  change ((Nat.card (∀ i : Q, (Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k)) : ℕ) : ℤ) = _
  rw [Nat.card_pi, Nat.cast_prod]
  simp_rw [natCard_linearEquiv_fin_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Cardinality of the vertex gauge group `TauCeti.GaugeGroup k (fun i ↦ Fin (d i) → k)` over a
finite field `k` of order $q$, expressed via `Fintype.card`:
$|G_{\mathbf{d}}(\mathbb{F}_q)| = (-1)^{\sum_i d_i} q^{\sum_i \binom{d_i}{2}} \prod_i (q)_{d_i}$.
-/
theorem card_gaugeGroup_eq_eval (k : Type*) [Field k] [Fintype k]
    (Q : Type*) [Fintype Q] (d : Q → ℕ)
    [Fintype (TauCeti.GaugeGroup k (fun i : Q ↦ Fin (d i) → k))] :
    ((Fintype.card (TauCeti.GaugeGroup k (fun i : Q ↦ Fin (d i) → k)) : ℕ) : ℤ) =
      (-1 : ℤ) ^ (∑ i : Q, d i) *
        (Fintype.card k : ℤ) ^ (∑ i : Q, (d i).choose 2) *
        ∏ i : Q, ∏ r ∈ Finset.Icc 1 (d i), (1 - (Fintype.card k : ℤ) ^ r) := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_gaugeGroup_eq_eval k Q d

/-- Counterexample to the sign exponent $(-1)^{|Q_0|}$ printed in the gauge-group denominator of
`arXiv:2610.37207v1` Section 2: on the one-vertex quiver `TauCeti.Quiver.OneLoop` ($|Q_0| = 1$)
with dimension vector $d = (2)$ over $\mathbb{F}_2 = \mathrm{ZMod}\; 2$, the gauge group
$\mathrm{GL}_2(\mathbb{F}_2)$ has genuine cardinality `6`, matching the formula with sign
$(-1)^{\sum_i d_i} = (-1)^2 = 1$, whereas replacing the sign by $(-1)^{|Q_0|} = (-1)^1 = -1$
yields `-6 ≠ 6`. -/
theorem erratum_gaugeGroup_sign_counterexample :
    ((Nat.card (TauCeti.GaugeGroup (ZMod 2)
        (fun _ : TauCeti.Quiver.OneLoop ↦ Fin 2 → ZMod 2)) : ℕ) : ℤ) = 6 ∧
    ((-1 : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, (2 : ℕ)) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r)) = 6 ∧
    ((-1 : ℤ) ^ (Fintype.card TauCeti.Quiver.OneLoop) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r)) = -6 ∧
    ((Nat.card (TauCeti.GaugeGroup (ZMod 2)
        (fun _ : TauCeti.Quiver.OneLoop ↦ Fin 2 → ZMod 2)) : ℕ) : ℤ) ≠
      (-1 : ℤ) ^ (Fintype.card TauCeti.Quiver.OneLoop) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r) := by
  have hcard : ((Nat.card (TauCeti.GaugeGroup (ZMod 2)
      (fun _ : TauCeti.Quiver.OneLoop ↦ Fin 2 → ZMod 2)) : ℕ) : ℤ) =
      (-1 : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, (2 : ℕ)) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r) :=
    natCard_gaugeGroup_eq_eval (ZMod 2) TauCeti.Quiver.OneLoop (fun _ ↦ 2)
  have hIcc : (∏ r ∈ Finset.Icc 1 2, (1 - (Fintype.card (ZMod 2) : ℤ) ^ r)) = 3 := by
    rw [ZMod.card 2, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.prod_pair (by decide)]
    norm_num
  have hgood :
      ((-1 : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, (2 : ℕ)) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r)) = 6 := by
    rw [Finset.prod_const, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, hIcc, ZMod.card 2]
    norm_num
  have hbad :
      ((-1 : ℤ) ^ (Fintype.card TauCeti.Quiver.OneLoop) *
        (Fintype.card (ZMod 2) : ℤ) ^ (∑ _ : TauCeti.Quiver.OneLoop, Nat.choose 2 2) *
        ∏ _ : TauCeti.Quiver.OneLoop, ∏ r ∈ Finset.Icc 1 2,
          (1 - (Fintype.card (ZMod 2) : ℤ) ^ r)) = -6 := by
    rw [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_unique, hIcc,
      ZMod.card 2]
    norm_num
  rw [hcard, hgood, hbad]
  exact ⟨rfl, rfl, rfl, by decide⟩

end GaugeGroupOrder

/-! ### Stack volumes and explicit plethystic-logarithm expansion -/

section StackVolumeAndPlethystic

private lemma invQPochhammer_mul_qPochhammer (n : ℕ) :
    Quiver.invQPochhammer n * Quiver.qPochhammer n = 1 := by
  induction n with
  | zero =>
    have h0 : Quiver.qPochhammer 0 = 1 := Finset.prod_empty
    rw [Quiver.invQPochhammer_zero, h0, mul_one]
  | succ n ih =>
    have hsucc : Quiver.qPochhammer (n + 1) =
        Quiver.qPochhammer n * (1 - HahnSeries.single ((n : ℤ) + 1) (1 : ℚ)) :=
      Finset.prod_range_succ _ n
    rw [hsucc, mul_comm (Quiver.qPochhammer n), ← mul_assoc,
      Quiver.invQPochhammer_mul_one_sub n, ih]

private lemma qPochhammer_inv_eq_invQPochhammer (n : ℕ) :
    (Quiver.qPochhammer n)⁻¹ = Quiver.invQPochhammer n := by
  have hmul := invQPochhammer_mul_qPochhammer n
  have hne : Quiver.qPochhammer n ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact inv_eq_of_mul_eq_one_left hmul

private lemma prod_qPochhammer_inv_eq_vecInvQPochhammer {Q : Type*} [Fintype Q] (e : Q → ℕ) :
    (∏ i : Q, Quiver.qPochhammer (e i))⁻¹ = Quiver.vecInvQPochhammer e := by
  rw [← Finset.prod_inv_distrib, Quiver.vecInvQPochhammer_def]
  exact Finset.prod_congr rfl fun i _ ↦ qPochhammer_inv_eq_invQPochhammer (e i)

private lemma gaugeGroupLaurentSeries_ne_zero (Q : Type*) [Fintype Q] (d : Q → ℕ) :
    Quiver.gaugeGroupLaurentSeries Q d ≠ 0 := by
  have hdef : Quiver.gaugeGroupLaurentSeries Q d =
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, d i) *
        HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) (1 : ℚ) *
        ∏ i : Q, Quiver.qPochhammer (d i) := rfl
  rw [hdef]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (HahnSeries.single_ne_zero one_ne_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  have hmul := invQPochhammer_mul_qPochhammer (d i)
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

private lemma single_zero_one_laurent : HahnSeries.single (0 : ℤ) (1 : ℚ) = 1 := by
  ext k
  simp [HahnSeries.coeff_one]

private lemma nilpotentRepStackVol_eq_div_gaugeGroup_aux
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (N : ℕ) (d : Q → ℕ) (hd_sum : (∑ i : Q, d i) = N) :
    Quiver.nilpotentRepStackVol Q d =
      Quiver.nullconeLaurentSeries Q d / Quiver.gaugeGroupLaurentSeries Q d := by
  classical
  induction N using Nat.strong_induction_on generalizing d with
  | ind N ih =>
    set box : Finset (Q → ℕ) := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
    have h0_mem : (0 : Q → ℕ) ∈ box := by simp [box]
    have hsub0 : d - 0 = d := funext fun i ↦ Nat.sub_zero (d i)
    have hcast0 : (Nat.cast ∘ (0 : Q → ℕ) : Q → ℤ) = 0 := funext fun _ ↦ rfl
    have hS1 :
        (∑ e ∈ box,
          Quiver.nilpotentRepStackVol Q (d - e) *
            HahnSeries.single
              (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) (1 : ℚ) *
            Quiver.vecInvQPochhammer e) =
        if d = 0 then 1 else 0 :=
      Quiver.sum_nilpotentRepStackVol_mul_vecInvQPochhammer Q d
    have hS2 :
        (∑ e ∈ box,
          (Quiver.nullconeLaurentSeries Q (d - e) / Quiver.gaugeGroupLaurentSeries Q (d - e)) *
            HahnSeries.single
              (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) (1 : ℚ) *
            Quiver.vecInvQPochhammer e) =
        if d = 0 then 1 else 0 := by
      have htw := Quiver.nullconeCountingPoly_twisted_inverse Q d
      rw [← htw]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [prod_qPochhammer_inv_eq_vecInvQPochhammer]
      have hcomp1 : (fun i : Q ↦ ((d - e) i : ℤ)) = Nat.cast ∘ (d - e) := rfl
      have hcomp2 : (fun i : Q ↦ (e i : ℤ)) = Nat.cast ∘ e := rfl
      rw [hcomp1, hcomp2]
      ring
    rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase _ _)] at hS1 hS2
    have hzero1 :
        Quiver.nilpotentRepStackVol Q (d - 0) *
          HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - 0)) (Nat.cast ∘ (0 : Q → ℕ)))
            (1 : ℚ) *
          Quiver.vecInvQPochhammer (0 : Q → ℕ) = Quiver.nilpotentRepStackVol Q d := by
      rw [hsub0, hcast0, map_zero, neg_zero, single_zero_one_laurent,
        Quiver.vecInvQPochhammer_zero, mul_one, mul_one]
    have hzero2 :
        (Quiver.nullconeLaurentSeries Q (d - 0) / Quiver.gaugeGroupLaurentSeries Q (d - 0)) *
          HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - 0)) (Nat.cast ∘ (0 : Q → ℕ)))
            (1 : ℚ) *
          Quiver.vecInvQPochhammer (0 : Q → ℕ) =
        Quiver.nullconeLaurentSeries Q d / Quiver.gaugeGroupLaurentSeries Q d := by
      rw [hsub0, hcast0, map_zero, neg_zero, single_zero_one_laurent,
        Quiver.vecInvQPochhammer_zero, mul_one, mul_one]
    rw [hzero1] at hS1
    rw [hzero2] at hS2
    have hrest :
        (∑ e ∈ box.erase 0,
          Quiver.nilpotentRepStackVol Q (d - e) *
            HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) (1 : ℚ) *
            Quiver.vecInvQPochhammer e) =
        ∑ e ∈ box.erase 0,
          (Quiver.nullconeLaurentSeries Q (d - e) / Quiver.gaugeGroupLaurentSeries Q (d - e)) *
            HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) (1 : ℚ) *
            Quiver.vecInvQPochhammer e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_ne : e ≠ 0 := (Finset.mem_erase.mp he).1
      have he_le : ∀ i : Q, e i ≤ d i := fun i ↦
        Finset.mem_Iic.mp (Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase he) i)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he_ne
      have hlt : (∑ i : Q, (d - e) i) < N := by
        rw [← hd_sum]
        refine Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (d i) (e i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have hle0 := he_le i₀
        have hpos0 : 0 < e i₀ := Nat.pos_of_ne_zero hi₀
        simp only [Pi.sub_apply]
        omega
      rw [ih (∑ i : Q, (d - e) i) hlt (d - e) rfl]
    have heq := hS1.trans hS2.symm
    rw [hrest] at heq
    exact add_right_cancel heq

/-- The nilpotent representation stack volume equals the ratio of the nullcone counting series by
the gauge group series:
$\mathrm{vol}(\underline{C}_{\mathbf{d}}) = n_{\mathbf{d}}(q) / [G_{\mathbf{d}}](q)$. -/
theorem nilpotentRepStackVol_eq_div_gaugeGroup
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    Quiver.nilpotentRepStackVol Q d =
      Quiver.nullconeLaurentSeries Q d / Quiver.gaugeGroupLaurentSeries Q d :=
  nilpotentRepStackVol_eq_div_gaugeGroup_aux Q (∑ i : Q, d i) d rfl

/-- Product form relating the nullcone counting series, nilpotent representation stack volume, and
gauge group series in `LaurentSeries ℚ`:
$n_{\mathbf{d}}(q) = \mathrm{vol}(\underline{C}_{\mathbf{d}}) \cdot [G_{\mathbf{d}}](q)$. -/
theorem nilpotentRepStackVol_mul_gaugeGroup
    (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    Quiver.nullconeLaurentSeries Q d =
      Quiver.nilpotentRepStackVol Q d * Quiver.gaugeGroupLaurentSeries Q d := by
  rw [nilpotentRepStackVol_eq_div_gaugeGroup,
    div_mul_cancel₀ _ (gaugeGroupLaurentSeries_ne_zero Q d)]

private lemma list_map_vecInvQPochhammer_prod {Q : Type*} [Fintype Q] (ds : List (Q → ℕ)) :
    (ds.map Quiver.vecInvQPochhammer).prod =
      ∏ i : Q, (∏ k : Fin ds.length, Quiver.qPochhammer (ds[k] i))⁻¹ := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.map_cons, List.prod_cons, ih, ← prod_qPochhammer_inv_eq_vecInvQPochhammer,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv, mul_comm (Quiver.qPochhammer (a i))]
    congr 1
    let τ : Fin (ds.length + 1) ≃ Fin (a :: ds).length := finCongr (List.length_cons).symm
    rw [← Equiv.prod_comp τ, Fin.prod_univ_succ, mul_comm]
    rfl

/-- Explicit ordered-decomposition formula for `Quiver.nullconeLaurentSeries Q d` in
`LaurentSeries ℚ`, matching the Euler-form and $q$-multinomial expression of Corollary 2.1. -/
theorem nullconeLaurentSeries_explicit_formula
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) :
    Quiver.nullconeLaurentSeries Q d =
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, d i) *
        HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) 1 *
        ∑ ds ∈ Quiver.orderedDimDecomps Q d,
          (-1 : LaurentSeries ℚ) ^ ds.length *
            HahnSeries.single (-Quiver.pairEulerSum Q ds) 1 *
            ∏ i : Q, Quiver.qPochhammer (d i) *
              (∏ k : Fin ds.length, Quiver.qPochhammer (ds[k] i))⁻¹ := by
  rw [nilpotentRepStackVol_mul_gaugeGroup, Quiver.nilpotentRepStackVol_eq_sum]
  have hG : Quiver.gaugeGroupLaurentSeries Q d =
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, d i) *
        HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) 1 *
        ∏ i : Q, Quiver.qPochhammer (d i) := rfl
  rw [hG, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ds _ ↦ ?_
  rw [list_map_vecInvQPochhammer_prod, Finset.prod_mul_distrib]
  ring

/-- Expression of the nilpotent moduli stack volume in terms of ratios of nullcone counting series
by gauge-group series over dimension partitions. -/
theorem nilpotentModuliStackVol_eq_sum_div_gaugeGroup
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) :
    Quiver.nilpotentModuliStackVol Q d =
      ∑ ps ∈ Quiver.dimPartitions Q d,
        HahnSeries.single (Quiver.partitionShift Q ps) 1 *
          (ps.map fun p ↦
            Quiver.nullconeLaurentSeries Q p.2 / Quiver.gaugeGroupLaurentSeries Q p.2).prod := by
  rw [Quiver.nilpotentModuliStackVol_eq_sum]
  refine Finset.sum_congr rfl fun ps _ ↦ ?_
  congr 1
  simp_rw [nilpotentRepStackVol_eq_div_gaugeGroup]

private lemma single_one_sub_one_ne_zero :
    (HahnSeries.single (1 : ℤ) (1 : ℚ) - 1 : LaurentSeries ℚ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, ite_eq_right (by omega : (0 : ℤ) ≠ 1),
    HahnSeries.coeff_one, ite_eq_left rfl, HahnSeries.coeff_zero] at h0
  norm_num at h0

/-- **Plethystic exponential characterization of the nilpotent Kac Laurent series**:
$$\mathrm{PExp}_{\psi}\!\left(\sum_{\mathbf{d} \ne 0} \frac{A_{\mathbf{d}}^{\mathrm{nil}}(q)}
{q - 1} z^{\mathbf{d}}\right) = 1 + \sum_{\mathbf{d} \ne 0}
\mathrm{vol}(\underline{C}_{\mathbf{d}}^{\mathrm{nil}}) z^{\mathbf{d}}.$$ -/
theorem plethysticExp_nilpotentKac_eq_moduliStackVol
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    MvPowerSeries.mvPlethysticExpWith LaurentSeries.laurentAdamsOp
        (fun n : Q →₀ ℕ ↦
          if n = 0 then (0 : LaurentSeries ℚ)
          else (HahnSeries.single 1 1 - 1)⁻¹ * Quiver.nilpotentKacLaurent Q n) =
      (fun n : Q →₀ ℕ ↦
        if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n) := by
  let G : MvPowerSeries Q (LaurentSeries ℚ) := fun n ↦
    if n = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q n
  have hG0 : MvPowerSeries.constantCoeff G = 1 := by
    change G 0 = 1
    simp [G]
  have hlog :
      (fun n : Q →₀ ℕ ↦
        if n = 0 then (0 : LaurentSeries ℚ)
        else (HahnSeries.single 1 1 - 1)⁻¹ * Quiver.nilpotentKacLaurent Q n :
        MvPowerSeries Q (LaurentSeries ℚ)) =
      MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp G := by
    refine MvPowerSeries.ext fun n ↦ ?_
    change (if n = 0 then (0 : LaurentSeries ℚ)
      else (HahnSeries.single 1 1 - 1)⁻¹ * Quiver.nilpotentKacLaurent Q n) = _
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ite_eq_left rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.constantCoeff_mvPlethysticLogWith]
    · have hsymm : (Finsupp.equivFunOnFinite.symm (⇑n) : Q →₀ ℕ) = n :=
        Finsupp.equivFunOnFinite.symm_apply_apply n
      rw [ite_eq_right hn, Quiver.nilpotentKacLaurent_eq, hsymm, ← mul_assoc,
        inv_mul_cancel₀ single_one_sub_one_ne_zero, one_mul]
  rw [hlog]
  exact MvPowerSeries.mvPlethysticExpWith_mvPlethysticLogWith LaurentSeries.laurentAdamsOp
    LaurentSeries.laurentAdamsOp_one
    (fun {j k} hj hk ↦ LaurentSeries.laurentAdamsOp_comp (Nat.pos_iff_ne_zero.mp hj)
      (Nat.pos_iff_ne_zero.mp hk))
    hG0

/-- **Three-way exponential / plethystic-exponential identity** (`main.tex` line 155):
$$\sum_{\mathbf{d}} \mathrm{vol}(\underline{C}_{\mathbf{d}}^{\mathrm{nil}}) z^{\mathbf{d}}
= \exp\!\left(\sum_{\mathbf{d} \ne 0} \sum_{l \ge 1}
\frac{A_{\mathbf{d}}^{\mathrm{nil}}(q^l)}{l (q^l - 1)} z^{l\mathbf{d}}\right)
= \mathrm{Exp}_{\psi}\!\left(\sum_{\mathbf{d} \ne 0}
\frac{A_{\mathbf{d}}^{\mathrm{nil}}(q)}{q - 1} z^{\mathbf{d}}\right).$$ -/
theorem moduliStackVol_eq_exp_divisorTransform_and_plethysticExp
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    let F : MvPowerSeries Q (LaurentSeries ℚ) := fun n ↦
      if n = 0 then 0 else (HahnSeries.single 1 1 - 1)⁻¹ * Quiver.nilpotentKacLaurent Q n
    let G : MvPowerSeries Q (LaurentSeries ℚ) := fun n ↦
      if n = 0 then 1 else Quiver.nilpotentModuliStackVol Q n
    G = (PowerSeries.exp (LaurentSeries ℚ)).subst
        (MvPowerSeries.mvPlethysticDivisorTransform LaurentSeries.laurentAdamsOp F) ∧
      (PowerSeries.exp (LaurentSeries ℚ)).subst
        (MvPowerSeries.mvPlethysticDivisorTransform LaurentSeries.laurentAdamsOp F) =
      MvPowerSeries.mvPlethysticExpWith LaurentSeries.laurentAdamsOp F := by
  intro F G
  have h1 := (plethysticExp_nilpotentKac_eq_moduliStackVol Q).symm
  have h2 := MvPowerSeries.mvPlethysticExpWith_def LaurentSeries.laurentAdamsOp F
  exact ⟨h1.trans h2, h2.symm⟩

private lemma coeff_pow_eq_zero_of_degree_lt {σ A : Type*} [CommRing A]
    {h : MvPowerSeries σ A} (hh : MvPowerSeries.constantCoeff h = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → (h ^ n).coeff d = 0
  | 0, _, hd => by omega
  | n + 1, d, hd => by
    classical
    rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro p hp
    rcases p with ⟨u, v⟩
    dsimp only
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 : h.coeff 0 = 0 := by
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hh
      rw [h0, mul_zero]
    · have hv_pos : 0 < v.degree := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      have hdeg : u.degree + v.degree = d.degree := by rw [← hp, map_add]
      rw [coeff_pow_eq_zero_of_degree_lt hh (by omega), zero_mul]

/-- **Explicit Möbius--Adams--logarithm formula for the nilpotent Kac Laurent series**:
for every nonzero dimension vector $\mathbf{d} \ne 0$,
$$\frac{A_{\mathbf{d}}^{\mathrm{nil}}(q)}{q - 1} = \sum_{j \mid \gcd(\mathbf{d})}
\frac{\mu(j)}{j} \psi_j\!\left(\sum_{i = 1}^{|\mathbf{d}| / j} \frac{(-1)^{i - 1}}{i}
[z^{\mathbf{d} / j}] \left(\sum_{\mathbf{m} > 0} \sum_{\underline{\mathbf{m}}}
q^{o(\underline{\mathbf{m}})} \prod_k \frac{n_{\mathbf{m}_k}(q)}{[G_{\mathbf{m}_k}](q)}
z^{\mathbf{m}}\right)^i\right).$$ -/
theorem nilpotentKacLaurent_explicit_expansion
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {d : Q → ℕ} (hd : d ≠ 0) :
    let M : MvPowerSeries Q (LaurentSeries ℚ) := fun m ↦
      if m = 0 then (0 : LaurentSeries ℚ)
      else ∑ ps ∈ Quiver.dimPartitions Q m,
        HahnSeries.single (Quiver.partitionShift Q ps) 1 *
          (ps.map fun p ↦
            Quiver.nullconeLaurentSeries Q p.2 / Quiver.gaugeGroupLaurentSeries Q p.2).prod
    (HahnSeries.single (1 : ℤ) (1 : ℚ) - 1)⁻¹ * Quiver.nilpotentKacLaurent Q d =
      ∑ j ∈ (Finset.univ.gcd d).divisors,
        algebraMap ℚ (LaurentSeries ℚ) ((ArithmeticFunction.moebius j : ℚ) / j) *
          LaurentSeries.laurentAdamsOp j
            (∑ i ∈ Finset.Icc 1 (∑ v : Q, d v / j),
              algebraMap ℚ (LaurentSeries ℚ) ((-1 : ℚ) ^ (i - 1) / i) *
                (M ^ i).coeff
                  (MvPowerSeries.divNat (Finsupp.equivFunOnFinite.symm d) j)) := by
  intro M
  let n : Q →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have hn0 : n ≠ 0 := fun h ↦ hd (funext fun v ↦ by simpa [n] using DFunLike.congr_fun h v)
  let G : MvPowerSeries Q (LaurentSeries ℚ) := fun m ↦
    if m = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q m
  have hGsub : G - 1 = M := by
    refine MvPowerSeries.ext fun m ↦ ?_
    rw [map_sub, MvPowerSeries.coeff_one]
    change (if m = 0 then (1 : LaurentSeries ℚ) else Quiver.nilpotentModuliStackVol Q m) -
        (if m = 0 then 1 else 0) =
      if m = 0 then (0 : LaurentSeries ℚ)
      else ∑ ps ∈ Quiver.dimPartitions Q m,
        HahnSeries.single (Quiver.partitionShift Q ps) 1 *
          (ps.map fun p ↦
            Quiver.nullconeLaurentSeries Q p.2 / Quiver.gaugeGroupLaurentSeries Q p.2).prod
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm, sub_zero,
        nilpotentModuliStackVol_eq_sum_div_gaugeGroup]
  have hM0 : MvPowerSeries.constantCoeff M = 0 := by
    change M 0 = 0
    simp [M]
  have hgcd : n.support.gcd n = Finset.univ.gcd d := by
    refine dvd_antisymm
      (Finset.dvd_gcd fun v _ ↦ ?_)
      (Finset.dvd_gcd fun v _ ↦ by simpa [n] using Finset.gcd_dvd (Finset.mem_univ v))
    by_cases hv : v ∈ n.support
    · simpa [n] using Finset.gcd_dvd hv
    · have hnv : n v = 0 := Finsupp.notMem_support_iff.mp hv
      have hdv : d v = 0 := by simpa [n] using hnv
      simp [hdv]
  rw [Quiver.nilpotentKacLaurent_eq, ← mul_assoc, inv_mul_cancel₀ single_one_sub_one_ne_zero,
    one_mul]
  change (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp G).coeff n = _
  rw [MvPowerSeries.mvPlethysticLogWith_def,
    MvPowerSeries.coeff_mvPlethysticMoebiusTransform_of_ne_zero _ _ hn0, hgcd, hGsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  set m : Q →₀ ℕ := MvPowerSeries.divNat n j
  have hm_val : ∀ v : Q, m v = d v / j := fun v ↦ by
    rw [MvPowerSeries.divNat_apply]
    simp [n]
  have hdeg_m : m.degree = ∑ v : Q, d v / j := by
    change (m.sum fun _ x ↦ x) = ∑ v : Q, d v / j
    rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    simp_rw [hm_val]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hM0),
    finsum_eq_sum_of_support_subset (s := Finset.Icc 1 (∑ v : Q, d v / j))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi0 : i ≠ 0 := by omega
    rw [PowerSeries.coeff_log, ite_eq_right hi0, Algebra.smul_def, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hsign : (-1 : ℚ) ^ (i + 1) = (-1 : ℚ) ^ (i - 1) := by
      have hexp : i + 1 = (i - 1) + 2 := by omega
      rw [hexp, pow_add]
      norm_num
    rw [hsign]
  · intro i hi
    simp only [Function.mem_support, ne_eq, Finset.coe_Icc, Set.mem_Icc] at hi ⊢
    by_contra! hnot
    rcases eq_or_ne i 0 with rfl | hi0
    · simp at hi
    · have hgt : m.degree < i := by rw [hdeg_m]; omega
      rw [coeff_pow_eq_zero_of_degree_lt hM0 hgt, smul_zero] at hi
      exact hi rfl

private lemma pairEulerSum_eq_tails (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (ds : List (Q → ℕ)) :
    Quiver.pairEulerSum Q ds =
      (ds.tails.map fun t ↦ match t with
        | [] => 0
        | e :: rest =>
          (rest.map fun f ↦
            TauCeti.eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (f i : ℤ))).sum).sum := by
  induction ds with
  | nil => simp [Quiver.pairEulerSum_def]
  | cons a ds ih =>
    rw [Quiver.pairEulerSum_def, List.tails_cons, List.map_cons, List.sum_cons]
    dsimp only
    let τ : Fin (ds.length + 1) ≃ Fin (a :: ds).length := finCongr (List.length_cons).symm
    rw [← Equiv.sum_comp τ, Fin.sum_univ_succ]
    have h0 : (∑ l : Fin (a :: ds).length,
        if τ 0 < l then
          TauCeti.eulerForm Q (Nat.cast ∘ (a :: ds)[τ 0]) (Nat.cast ∘ (a :: ds)[l])
        else 0) =
        (ds.map fun f ↦
          TauCeti.eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (f i : ℤ))).sum := by
      rw [← Equiv.sum_comp τ, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
      have hmap : ∀ l : List (Q → ℕ),
          (∑ j : Fin l.length,
            TauCeti.eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (l[j] i : ℤ))) =
          (l.map fun f ↦
            TauCeti.eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (f i : ℤ))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons b bs ihb =>
          let τl : Fin (bs.length + 1) ≃ Fin (b :: bs).length := finCongr (List.length_cons).symm
          rw [← Equiv.sum_comp τl, Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ihb]
          rfl
      rw [← hmap ds]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : τ 0 < τ j.succ := by simp [τ, Fin.lt_def]
      rw [ite_eq_left hlt]
      rfl
    have htail : (∑ k : Fin ds.length, ∑ l : Fin (a :: ds).length,
        if τ k.succ < l then
          TauCeti.eulerForm Q (Nat.cast ∘ (a :: ds)[τ k.succ]) (Nat.cast ∘ (a :: ds)[l])
        else 0) = Quiver.pairEulerSum Q ds := by
      rw [Quiver.pairEulerSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Equiv.sum_comp τ, Fin.sum_univ_succ,
        ite_eq_right (show ¬ τ k.succ < τ 0 by simp [τ]), zero_add]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlt : (τ k.succ < τ l.succ) ↔ k < l := by simp [τ]
      simp only [hlt]
      rfl
    rw [h0, htail, ih]

/-- **Fully substituted Möbius--Adams--logarithm formula** (`main.tex` lines 178--179, with the
corrected gauge-group sign exponent $\sum_i d_{k,i}$): expands both `Quiver.nullconeLaurentSeries`
and `Quiver.gaugeGroupLaurentSeries` inside `nilpotentKacLaurent_explicit_expansion`. -/
theorem nilpotentKacLaurent_substituted_formula
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {d : Q → ℕ} (hd : d ≠ 0) :
    let num (e : Q → ℕ) : LaurentSeries ℚ :=
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) *
        HahnSeries.single (∑ i : Q, ((e i).choose 2 : ℤ)) 1 *
        ∑ ds ∈ Quiver.orderedDimDecomps Q e,
          (-1 : LaurentSeries ℚ) ^ ds.length *
            HahnSeries.single (-Quiver.pairEulerSum Q ds) 1 *
            ∏ i : Q, ∏ k : Fin ds.length,
              Polynomial.eval (HahnSeries.single (1 : ℤ) (1 : ℚ))
                ((qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i)).map
                  (algebraMap ℤ (LaurentSeries ℚ)))
    let den (e : Q → ℕ) : LaurentSeries ℚ :=
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) *
        HahnSeries.single (∑ i : Q, ((e i).choose 2 : ℤ)) 1 *
        ∏ i : Q, Quiver.qPochhammer (e i)
    let M : MvPowerSeries Q (LaurentSeries ℚ) := fun m ↦
      if m = 0 then (0 : LaurentSeries ℚ)
      else ∑ ps ∈ Quiver.dimPartitions Q m,
        HahnSeries.single (Quiver.partitionShift Q ps) 1 *
          (ps.map fun p ↦ num p.2 / den p.2).prod
    (HahnSeries.single (1 : ℤ) (1 : ℚ) - 1)⁻¹ * Quiver.nilpotentKacLaurent Q d =
      ∑ j ∈ (Finset.univ.gcd d).divisors,
        algebraMap ℚ (LaurentSeries ℚ) ((ArithmeticFunction.moebius j : ℚ) / j) *
          LaurentSeries.laurentAdamsOp j
            (∑ i ∈ Finset.Icc 1 (∑ v : Q, d v / j),
              algebraMap ℚ (LaurentSeries ℚ) ((-1 : ℚ) ^ (i - 1) / i) *
                (M ^ i).coeff
                  (MvPowerSeries.divNat (Finsupp.equivFunOnFinite.symm d) j)) := by
  intro num den M
  have hnum : ∀ e : Q → ℕ, Quiver.nullconeLaurentSeries Q e = num e := by
    intro e
    let qX : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
    let φ : Polynomial ℤ →+* LaurentSeries ℚ :=
      Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) qX
    change φ (Quiver.nullconeCountingPoly Q e) = num e
    rw [nullconeCountingPoly_explicit_formula, map_mul, map_pow, map_neg, map_one, map_sum,
      Finset.mul_sum]
    dsimp only [num]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ds hds ↦ ?_
    have hsum : ds.sum = e := ((Quiver.mem_orderedDimDecomps Q e ds).mp hds).2
    have hexp : (Quiver.nullconeExponent Q ds : ℤ) =
        (∑ i : Q, ((e i).choose 2 : ℤ)) - Quiver.pairEulerSum Q ds := by
      rw [Quiver.nullconeExponent_eq_intCast Q hsum, pairEulerSum_eq_tails Q ds]
      congr 2
    have hqpow : φ Polynomial.X ^ Quiver.nullconeExponent Q ds =
        HahnSeries.single (∑ i : Q, ((e i).choose 2 : ℤ)) 1 *
          HahnSeries.single (-Quiver.pairEulerSum Q ds) 1 := by
      have hX : φ Polynomial.X = qX := by simp [φ]
      rw [hX, show qX ^ Quiver.nullconeExponent Q ds =
          HahnSeries.single ((Quiver.nullconeExponent Q ds : ℕ) : ℤ) (1 : ℚ) by
        simp [qX, HahnSeries.single_pow],
        hexp, HahnSeries.single_mul_single, one_mul, sub_eq_add_neg]
    have hprod : (∏ i : Q, ∏ k : Fin ds.length,
          φ (qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i))) =
        ∏ i : Q, ∏ k : Fin ds.length,
          Polynomial.eval qX ((qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i)).map
            (algebraMap ℤ (LaurentSeries ℚ))) := by
      have hf : Int.castRingHom (LaurentSeries ℚ) = algebraMap ℤ (LaurentSeries ℚ) :=
        RingHom.ext fun n ↦ by simp
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      change Polynomial.eval₂ (Int.castRingHom (LaurentSeries ℚ)) qX _ = _
      rw [hf, ← Polynomial.eval_map]
    simp only [map_mul, map_pow, map_neg, map_one, map_prod]
    rw [hqpow, hprod]
    ring
  have hden : ∀ e : Q → ℕ, Quiver.gaugeGroupLaurentSeries Q e = den e := fun _ ↦ rfl
  have hM : M = (fun m : Q →₀ ℕ ↦
      if m = 0 then (0 : LaurentSeries ℚ)
      else ∑ ps ∈ Quiver.dimPartitions Q m,
        HahnSeries.single (Quiver.partitionShift Q ps) 1 *
          (ps.map fun p ↦
            Quiver.nullconeLaurentSeries Q p.2 / Quiver.gaugeGroupLaurentSeries Q p.2).prod) := by
    funext m
    simp only [M, hnum, hden]
  rw [hM]
  exact nilpotentKacLaurent_explicit_expansion Q hd

end StackVolumeAndPlethystic

end Papers.arxiv_2610_37207
