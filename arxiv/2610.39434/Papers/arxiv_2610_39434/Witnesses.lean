module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haojie Chen, Chuangqiang Hu, and Guorui Ma, "Length Bounds for MDS Algebraic Geometry Codes of
Arbitrary Positive Genus", arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2610_39434.LengthBounds
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Two

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Joint Intended-Domain Non-Vacuity Witnesses (`arXiv:2610.39434v1`)

This module constructs explicit positive-genus algebraic curves and codes over finite fields
verifying that all hypotheses of the paper's main theorems and character-sum bounds are jointly
inhabited on genuine positive-genus curves:

1. **Genus-one MDS functional Goppa code**: over `𝔽_{2039}`, the point `Q = (1, 1800)` on the
   nonsingular Weierstrass elliptic curve `Y² = X³ + 8 X + 20` has exact order `2¹¹ = 2048`.
   Evaluating `L(32 · O)` at the `n = 64` distinct rational places `P_i = [(i + 1) Q]`
   (`0 ≤ i < 64`) yields a `[64, 32, 33]_{2039}` MDS code (`κ = 32 ≥ g + 1 = 2` and
   `κ = 32 > K_{1, 12/25}(2039) > Λ₁(2039)`), simultaneously satisfying the hypotheses of
   `intrinsic_mds_length_ineq`, `uniform_mds_length_ineq`, `mds_length_le_of_lt_codeCutoff`,
   `mds_length_le_of_epsilonThreshold`, `mds_length_le_of_rate_cutoff`, and
   `mds_length_le_of_fixed_genus`.
2. **Genus-two nontrivial Jacobian character**: over `𝔽_{11}`, the hyperelliptic function field
   `y² = x⁵ - 1` has genus `2` and nontrivial `Pic⁰`, inhabiting the `g ≥ 2` hypotheses of
   `norm_sum_char_abelJacobi_le`.

## Main declarations

* `Papers.arxiv_2610_39434.instFactPrimeWitness`: scoped primality instance for `2039`.
* `Papers.arxiv_2610_39434.witnessCurve`: the elliptic Weierstrass curve
  `Y² = X³ + 8 X + 20` over `ZMod 2039`.
* `Papers.arxiv_2610_39434.witnessPlaces`: `64` distinct rational places of
  `witnessCurve.FunctionField`.
* `Papers.arxiv_2610_39434.witnessDivisor`: the divisor `32 · O` disjoint from
  `witnessPlaces`.
* `Papers.arxiv_2610_39434.exists_positiveGenus_mdsCode_satisfying_main_bounds`: joint
  non-vacuity theorem showing that a positive-genus MDS Goppa code satisfies all hypotheses of the
  main length bounds simultaneously.
* `Papers.arxiv_2610_39434.exists_genusTwo_nontrivial_char_sum_bound`: non-vacuity witness for
  the genus-two Jacobian character Weil bound `norm_sum_char_abelJacobi_le`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Divisor WeierstrassCurve

namespace Papers.arxiv_2610_39434

/-- Scoped primality instance for `2039`, equipping `ZMod 2039` with a `Field` structure. -/
scoped instance instFactPrimeWitness : Fact (Nat.Prime 2039) :=
  ⟨by norm_num⟩

/-- Concrete elliptic Weierstrass curve `Y² = X³ + 8 X + 20` over `ZMod 2039`. -/
def witnessCurve : WeierstrassCurve.Affine (ZMod 2039) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 8, a₆ := 20 }

/-- Scoped ellipticity instance for `witnessCurve` (`Δ ≠ 0` in `ZMod 2039`). -/
scoped instance instIsEllipticWitnessCurve : witnessCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

/-- Explicit point `Q = (1, 1800)` of exact order `2048` on `witnessCurve` over `ZMod 2039`. -/
def witnessGen : witnessCurve.Point :=
  WeierstrassCurve.Affine.Point.mk (x := 1) (y := 1800) (by
    rw [witnessCurve, WeierstrassCurve.Affine.equation_iff]
    decide)

private lemma double_witnessCurve_some {x₁ y₁ x₂ y₂ ℓ : ZMod 2039}
    (h₁ : witnessCurve.Nonsingular x₁ y₁)
    (h2y : 2 * y₁ ≠ 0)
    (hℓ : 3 * x₁ ^ 2 + 8 = ℓ * (2 * y₁))
    (hx : ℓ ^ 2 - 2 * x₁ = x₂)
    (hy : -(ℓ * (x₂ - x₁) + y₁) = y₂) :
    ∃ h₂ : witnessCurve.Nonsingular x₂ y₂,
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  have hne : y₁ ≠ witnessCurve.negY x₁ y₁ := by
    rw [witnessCurve, WeierstrassCurve.Affine.negY]
    intro heq
    apply h2y
    linear_combination heq
  have hslope : witnessCurve.slope x₁ x₁ y₁ y₁ = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne)]
    dsimp only [witnessCurve, WeierstrassCurve.Affine.negY]
    linear_combination hℓ
  have hx_eq : witnessCurve.addX x₁ x₁ (witnessCurve.slope x₁ x₁ y₁ y₁) = x₂ := by
    rw [hslope, witnessCurve, WeierstrassCurve.Affine.addX]
    linear_combination hx
  have hy_eq : witnessCurve.addY x₁ x₁ y₁ (witnessCurve.slope x₁ x₁ y₁ y₁) = y₂ := by
    rw [hslope, witnessCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
    linear_combination hy - ℓ * hx
  have hns : witnessCurve.Nonsingular x₂ y₂ := by
    simpa only [hx_eq, hy_eq] using
      WeierstrassCurve.Affine.nonsingular_add h₁ h₁ fun hxy ↦ hne hxy.right
  refine ⟨hns, (WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne).trans ?_⟩
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma two_pow_ten_nsmul_witnessGen :
    ∃ h10 : witnessCurve.Nonsingular 1582 0,
      (2 ^ 10) • witnessGen = WeierstrassCurve.Affine.Point.some 1582 0 h10 := by
  have h0 : witnessCurve.Nonsingular 1 1800 :=
    (witnessCurve.equation_iff_nonsingular).mp (by
      rw [witnessCurve, WeierstrassCurve.Affine.equation_iff]
      decide)
  have hQ : witnessGen = WeierstrassCurve.Affine.Point.some 1 1800 h0 := rfl
  obtain ⟨h1, hp1⟩ := double_witnessCurve_some (x₂ := 1915) (y₂ := 1358) (ℓ := 482)
    h0 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h2, hp2⟩ := double_witnessCurve_some (x₂ := 1688) (y₂ := 468) (ℓ := 1050)
    h1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h3, hp3⟩ := double_witnessCurve_some (x₂ := 20) (y₂ := 202) (ℓ := 262)
    h2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h4, hp4⟩ := double_witnessCurve_some (x₂ := 208) (y₂ := 1719) (ℓ := 326)
    h3 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h5, hp5⟩ := double_witnessCurve_some (x₂ := 1729) (y₂ := 1546) (ℓ := 1199)
    h4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h6, hp6⟩ := double_witnessCurve_some (x₂ := 1592) (y₂ := 606) (ℓ := 998)
    h5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h7, hp7⟩ := double_witnessCurve_some (x₂ := 501) (y₂ := 1538) (ℓ := 1684)
    h6 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h8, hp8⟩ := double_witnessCurve_some (x₂ := 1668) (y₂ := 1101) (ℓ := 618)
    h7 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h9, hp9⟩ := double_witnessCurve_some (x₂ := 571) (y₂ := 882) (ℓ := 1420)
    h8 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h10, hp10⟩ := double_witnessCurve_some (x₂ := 1582) (y₂ := 0) (ℓ := 1663)
    h9 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h10, ?_⟩
  have hstep : ∀ (m : ℕ) (P : witnessCurve.Point), (2 ^ (m + 1)) • P = (2 ^ m) • (P + P) :=
    fun m P ↦ by rw [pow_succ, mul_smul, two_nsmul]
  rw [hQ, hstep 9, hp1, hstep 8, hp2, hstep 7, hp3, hstep 6, hp4, hstep 5, hp5,
    hstep 4, hp6, hstep 3, hp7, hstep 2, hp8, hstep 1, hp9, hstep 0, pow_zero, one_smul, hp10]

private lemma addOrderOf_witnessGen : addOrderOf witnessGen = 2 ^ 11 := by
  obtain ⟨h10, hp10⟩ := two_pow_ten_nsmul_witnessGen
  refine addOrderOf_eq_prime_pow (x := witnessGen) (p := 2) (n := 10) ?_ ?_
  · rw [hp10]
    exact WeierstrassCurve.Affine.Point.some_ne_zero h10
  · rw [pow_succ', mul_smul, hp10, two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
      rw [witnessCurve, WeierstrassCurve.Affine.negY]
      decide)

private lemma nsmul_witnessGen_eq_zero_iff (m : ℕ) :
    m • witnessGen = 0 ↔ 2 ^ 11 ∣ m := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_witnessGen]

/-- Sixty-four distinct rational places `[(i + 1) Q]` on `witnessCurve` over `ZMod 2039`. -/
noncomputable def witnessPlaces : Fin 64 → Place (ZMod 2039) witnessCurve.FunctionField :=
  fun i ↦ (witnessCurve.pointEquivDegreeOnePlace (((i : ℕ) + 1) • witnessGen)).1

/-- Each evaluation place `witnessPlaces i` is `ZMod 2039`-rational (`degree = 1`). -/
theorem witnessPlaces_degree (i : Fin 64) : (witnessPlaces i).degree = 1 := by
  dsimp only [witnessPlaces]
  exact (witnessCurve.pointEquivDegreeOnePlace (((i : ℕ) + 1) • witnessGen)).2

/-- The `64` evaluation places `witnessPlaces` are pairwise distinct. -/
theorem witnessPlaces_injective : Function.Injective witnessPlaces := by
  intro i j hij
  have hpt : (((i : ℕ) + 1) • witnessGen) = (((j : ℕ) + 1) • witnessGen) :=
    witnessCurve.pointEquivDegreeOnePlace.injective
      (Subtype.ext (by simpa [witnessPlaces] using hij))
  wlog hij_le : (i : ℕ) ≤ (j : ℕ)
  · exact (this hij.symm hpt.symm (by omega)).symm
  have hsub : (((j : ℕ) - (i : ℕ)) • witnessGen) = 0 := by
    have hadd : ((j : ℕ) - (i : ℕ)) + ((i : ℕ) + 1) = (j : ℕ) + 1 := by omega
    rw [← add_right_cancel_iff (a := (((i : ℕ) + 1) • witnessGen)), zero_add, ← add_nsmul,
      hadd, hpt]
  have hdvd : 2 ^ 11 ∣ (j : ℕ) - (i : ℕ) := (nsmul_witnessGen_eq_zero_iff _).mp hsub
  have hlt : (j : ℕ) - (i : ℕ) < 2 ^ 11 := by omega
  have hzero : (j : ℕ) - (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact Fin.ext (by omega)

/-- Effective divisor `32 · O` supported at infinity on `witnessCurve`. -/
noncomputable def witnessDivisor : Divisor (ZMod 2039) witnessCurve.FunctionField :=
  (32 : ℤ) • WeilDivisor.ofPoint (Place.infinity witnessCurve)

/-- The divisor `witnessDivisor` has support disjoint from all `64` places `witnessPlaces i`. -/
theorem witnessDivisor_disj (i : Fin 64) :
    witnessDivisor.coeff (witnessPlaces i) = 0 := by
  have hne0 : (((i : ℕ) + 1) • witnessGen) ≠ 0 := by
    intro h0
    have hdvd := (nsmul_witnessGen_eq_zero_iff _).mp h0
    have hlt : (i : ℕ) + 1 < 2 ^ 11 := by omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  have hne_inf : witnessPlaces i ≠ Place.infinity witnessCurve := by
    dsimp only [witnessPlaces]
    cases hpt : (((i : ℕ) + 1) • witnessGen) with
    | zero => exact absurd hpt hne0
    | some x y hxy =>
      rw [WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some]
      exact (Place.infinity_ne_ofPrime (W := witnessCurve)
        (WeierstrassCurve.Affine.CoordinateRing.pointPlace hxy.left)).symm
  dsimp only [witnessDivisor]
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne_inf]
  simp

private lemma orderEmb_ge_self {m n : ℕ} (f : Fin m ↪o Fin n) (j : Fin m) :
    (j : ℕ) ≤ (f j : ℕ) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have hle : j ≤ (f ⟨j, by omega⟩ : ℕ) := ih (by omega)
    have hlt_nat : (f ⟨j, by omega⟩ : ℕ) < (f ⟨j + 1, hj⟩ : ℕ) := Fin.lt_def.mp hlt
    change j + 1 ≤ (f ⟨j + 1, hj⟩ : ℕ)
    omega

private lemma sum_finset_card32_bounds {T : Finset (Fin 64)} (hT : T.card = 32) :
    528 ≤ ∑ i ∈ T, ((i : ℕ) + 1) ∧ ∑ i ∈ T, ((i : ℕ) + 1) ≤ 1552 := by
  have hsum_ge : ∀ S : Finset (Fin 64), S.card = 32 → 496 ≤ ∑ i ∈ S, (i : ℕ) := by
    intro S hS
    let f : Fin 32 ↪o Fin 64 := S.orderEmbOfFin hS
    have hbij : ∑ i ∈ S, (i : ℕ) = ∑ j : Fin 32, (f j : ℕ) := by
      rw [← Finset.sum_coe_sort S (fun i ↦ (i : ℕ))]
      refine Fintype.sum_equiv (S.orderIsoOfFin hS).symm _ _ fun i ↦ ?_
      exact congrArg (fun x : S ↦ ((x : Fin 64) : ℕ))
        ((S.orderIsoOfFin hS).apply_symm_apply i).symm
    have hle : ∑ j : Fin 32, (j : ℕ) ≤ ∑ j : Fin 32, (f j : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ orderEmb_ge_self f j
    have hval : ∑ j : Fin 32, (j : ℕ) = 496 := by decide
    omega
  have hT_ge := hsum_ge T hT
  have hcomp_card : (Finset.univ \ T).card = 32 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
  have hcomp_ge := hsum_ge (Finset.univ \ T) hcomp_card
  have hpart : (∑ i ∈ T, (i : ℕ)) + ∑ i ∈ Finset.univ \ T, (i : ℕ) = ∑ i : Fin 64, (i : ℕ) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have huniv : ∑ i : Fin 64, (i : ℕ) = 2016 := by decide
  have hT_le : ∑ i ∈ T, (i : ℕ) ≤ 1520 := by omega
  have hadd : ∑ i ∈ T, ((i : ℕ) + 1) = (∑ i ∈ T, (i : ℕ)) + 32 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hT, smul_eq_mul, mul_one]
  omega

private lemma mdsLogBound_witness_lt :
    ((1 + 2 * ((12 : ℝ) / 25)) / (2 * ((12 : ℝ) / 25))) * mdsLogBound 1 2039 < 32 := by
  have hsqrt : Real.sqrt ((2039 : ℕ) : ℝ) < 46 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : Real.sqrt ((2039 : ℕ) : ℝ) + 1 < 47 := by linarith
  have h2 : ((2039 : ℕ) : ℝ) + 2 + 2 * Real.sqrt ((2039 : ℕ) : ℝ) < 2133 := by
    norm_num at *
    linarith
  have hlog1 : Real.log (Real.sqrt ((2039 : ℕ) : ℝ) + 1) < Real.log 47 :=
    Real.log_lt_log (by positivity) h1
  have hlog2 :
      Real.log (((2039 : ℕ) : ℝ) + 2 + 2 * Real.sqrt ((2039 : ℕ) : ℝ)) < Real.log 2133 :=
    Real.log_lt_log (by positivity) h2
  have hΛ_lt : mdsLogBound 1 2039 < Real.log 4711797 := by
    rw [mdsLogBound_def, Nat.cast_one, mul_one]
    have hmul_log : 2 * Real.log 47 + Real.log 2133 = Real.log 4711797 := by
      have h47 : (4711797 : ℝ) = 47 ^ 2 * 2133 := by norm_num
      rw [h47, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    linarith
  have hexp1 : (2.7182818 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow3 : (4711797 : ℝ) ^ 3 < (Real.exp 1) ^ 47 := by
    have hnum : (4711797 : ℝ) ^ 3 < (2.7182818 : ℝ) ^ 47 := by norm_num
    have hexp_pow : (2.7182818 : ℝ) ^ 47 < (Real.exp 1) ^ 47 :=
      pow_lt_pow_left₀ hexp1 (by positivity) (by decide)
    exact hnum.trans hexp_pow
  have hlog_exp : Real.log ((4711797 : ℝ) ^ 3) < 47 := by
    have hexp47 : (Real.exp 1) ^ 47 = Real.exp 47 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp47] at hpow3
    have hlog := Real.log_lt_log (by positivity) hpow3
    rwa [Real.log_exp] at hlog
  have hlog_3 : 3 * Real.log 4711797 < 47 := by
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog_exp
  nlinarith

/-- Joint intended-domain non-vacuity witness: there exist a finite field `k`, a geometric
function field `F / k` of positive genus `g = 1`, `n = 64` distinct rational places `P`, and a
disjoint divisor `G` such that `C_L(D, G)` is MDS of dimension `k_c = 32` and simultaneously
satisfies the hypotheses of `intrinsic_mds_length_ineq`, `uniform_mds_length_ineq`,
`mds_length_le_of_lt_codeCutoff`, `mds_length_le_of_epsilonThreshold`,
`mds_length_le_of_rate_cutoff`, and `mds_length_le_of_fixed_genus`. -/
theorem exists_positiveGenus_mdsCode_satisfying_main_bounds :
    ∃ (k : Type) (F : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k)
      (_ : Field F) (_ : Algebra k F) (_ : IsFunctionField k F) (_ : IsIntegrallyClosedIn k F)
      (n k_c : ℕ) (P : Fin n → Place k F) (_ : Function.Injective P)
      (hPdeg : ∀ i, (P i).degree = 1) (G : Divisor k F) (hGdisj : ∀ i, G.coeff (P i) = 0),
      1 ≤ genus k F ∧
      Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c ∧
      TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj) ∧
      genus k F + 1 ≤ codeCutoff n k_c ∧
      mdsLogBound (genus k F) (Fintype.card k) < (codeCutoff n k_c : ℝ) ∧
      ∃ (ε : ℝ), 0 < ε ∧ ε < 1 / 2 ∧
        epsilonThreshold (genus k F) (Fintype.card k) ε ≤ k_c ∧
        k_c ≤ n - epsilonThreshold (genus k F) (Fintype.card k) ε ∧
      ∃ (η : ℝ), 0 < η ∧ η ≤ 1 / 2 ∧
        η * (n : ℝ) ≤ (codeCutoff n k_c : ℝ) := by
  refine ⟨ZMod 2039, witnessCurve.FunctionField, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, witnessCurve.isFunctionField,
    witnessCurve.isIntegrallyClosedIn_functionField, 64, 32, witnessPlaces,
    witnessPlaces_injective, witnessPlaces_degree, witnessDivisor, witnessDivisor_disj,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessCurve.genus_functionField]
  · have hdeg_lt : Divisor.degree witnessDivisor < (Fintype.card (Fin 64) : ℤ) := by
      rw [witnessDivisor, map_zsmul, Divisor.degree_ofPoint, Place.degree_infinity,
        Fintype.card_fin]
      norm_num
    rw [Divisor.finrank_goppaEvalCode_of_degree_lt witnessCurve.isFunctionField
        witnessPlaces_injective witnessPlaces_degree witnessDivisor_disj hdeg_lt,
      witnessDivisor]
    exact WeierstrassCurve.Affine.dim_natCast_zsmul_ofPoint_infinity witnessCurve (by decide)
  · have hdim : Module.finrank (ZMod 2039)
        (goppaEvalCode witnessPlaces_degree witnessDivisor_disj) = 32 := by
      have hdeg_lt : Divisor.degree witnessDivisor < (Fintype.card (Fin 64) : ℤ) := by
        rw [witnessDivisor, map_zsmul, Divisor.degree_ofPoint, Place.degree_infinity,
          Fintype.card_fin]
        norm_num
      rw [Divisor.finrank_goppaEvalCode_of_degree_lt witnessCurve.isFunctionField
          witnessPlaces_injective witnessPlaces_degree witnessDivisor_disj hdeg_lt,
        witnessDivisor]
      exact WeierstrassCurve.Affine.dim_natCast_zsmul_ofPoint_infinity witnessCurve (by decide)
    have hg1 : 1 ≤ genus (ZMod 2039) witnessCurve.FunctionField := by
      rw [witnessCurve.genus_functionField]
    have hk_ge : genus (ZMod 2039) witnessCurve.FunctionField + 1 ≤ 32 := by
      rw [witnessCurve.genus_functionField]
      decide
    have hnk_ge : genus (ZMod 2039) witnessCurve.FunctionField + 1 ≤ 64 - 32 := by
      rw [witnessCurve.genus_functionField]
      decide
    rw [isMDS_goppaEvalCode_iff_forall_finset witnessCurve.isFunctionField
      witnessCurve.isIntegrallyClosedIn_functionField hg1 witnessPlaces_injective
      witnessPlaces_degree witnessDivisor_disj hdim hk_ge hnk_ge]
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hTcard : T.card = 32 := hT.2
    by_contra hne0
    have hdim_pos :
        1 ≤ (witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i)).dim :=
      Nat.pos_of_ne_zero hne0
    have hBdeg :
        Divisor.degree (witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i)) = 0 := by
      rw [map_sub, witnessDivisor, map_zsmul, Divisor.degree_ofPoint, Place.degree_infinity,
        map_sum]
      simp [witnessPlaces_degree, hTcard]
    have hclass0 :
        (Place.orderSystem witnessCurve.isFunctionField).divisorClass
          (witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i)) = 0 :=
      (riemannRochSpace_ne_bot_iff_divisorClass_eq_zero_of_degree_eq_zero
        witnessCurve.isFunctionField hBdeg).mp
        ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot witnessCurve.isFunctionField _).mp
          hdim_pos)
    have hdiv_eq : witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i) =
        ∑ i ∈ T, (WeilDivisor.ofPoint (witnessCurve.pointEquivDegreeOnePlace 0).1 -
          WeilDivisor.ofPoint
            (witnessCurve.pointEquivDegreeOnePlace (((i : ℕ) + 1) • witnessGen)).1) := by
      rw [Finset.sum_sub_distrib, WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero,
        Finset.sum_const, hTcard, ← natCast_zsmul]
      rfl
    have hdeg0 :
        witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i) ∈
          (Divisor.degree (k := ZMod 2039) (F := witnessCurve.FunctionField)).ker :=
      AddMonoidHom.mem_ker.mpr hBdeg
    have hsum_zero : witnessCurve.divisorSum ⟨_, hdeg0⟩ = 0 := by
      rw [witnessCurve.divisorSum_eq_zero_iff,
        ← Divisor.divisorClass_eq_zero_iff witnessCurve.isFunctionField]
      exact hclass0
    have hsum_val :
        witnessCurve.divisorSum ⟨_, hdeg0⟩ = -((∑ i ∈ T, ((i : ℕ) + 1)) • witnessGen) := by
      have hsub_eq :
          (⟨witnessDivisor - ∑ i ∈ T, WeilDivisor.ofPoint (witnessPlaces i), hdeg0⟩ :
            (Divisor.degree (k := ZMod 2039) (F := witnessCurve.FunctionField)).ker) =
          ∑ i ∈ T, ⟨WeilDivisor.ofPoint (witnessCurve.pointEquivDegreeOnePlace 0).1 -
            WeilDivisor.ofPoint
              (witnessCurve.pointEquivDegreeOnePlace (((i : ℕ) + 1) • witnessGen)).1,
            witnessCurve.ofPoint_sub_ofPoint_mem_ker_degree 0 (((i : ℕ) + 1) • witnessGen)⟩ := by
        ext1
        rw [← AddSubgroup.coe_subtype, map_sum]
        exact hdiv_eq
      rw [hsub_eq, map_sum]
      have hterm :
          ∀ i ∈ T,
            witnessCurve.divisorSum
              ⟨WeilDivisor.ofPoint (witnessCurve.pointEquivDegreeOnePlace 0).1 -
                WeilDivisor.ofPoint
                  (witnessCurve.pointEquivDegreeOnePlace (((i : ℕ) + 1) • witnessGen)).1,
                witnessCurve.ofPoint_sub_ofPoint_mem_ker_degree 0
                  (((i : ℕ) + 1) • witnessGen)⟩ =
            -(((i : ℕ) + 1) • witnessGen) := fun i _ ↦ by
        rw [witnessCurve.divisorSum_ofPoint_sub_ofPoint, zero_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_smul]
    rw [hsum_val, neg_eq_zero, nsmul_witnessGen_eq_zero_iff] at hsum_zero
    obtain ⟨hlo, hhi⟩ := sum_finset_card32_bounds hTcard
    have hlt : ∑ i ∈ T, ((i : ℕ) + 1) < 2 ^ 11 := by omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hsum_zero hlt
    omega
  · rw [witnessCurve.genus_functionField]
    decide
  · rw [witnessCurve.genus_functionField, ZMod.card]
    have hcut : codeCutoff 64 32 = 32 := by decide
    rw [hcut]
    have hlt : ((1 + 2 * ((12 : ℝ) / 25)) / (2 * ((12 : ℝ) / 25))) * mdsLogBound 1 2039 < 32 :=
      mdsLogBound_witness_lt
    have hpos : 0 < mdsLogBound 1 2039 := mdsLogBound_pos le_rfl (by decide)
    have hcoeff : 1 < (1 + 2 * ((12 : ℝ) / 25)) / (2 * ((12 : ℝ) / 25)) := by norm_num
    push_cast
    nlinarith
  · refine ⟨12 / 25, by norm_num, by norm_num, ?_, ?_, ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩
    · rw [witnessCurve.genus_functionField, ZMod.card, epsilonThreshold_def]
      have hceil : Nat.ceil
          (((1 + 2 * ((12 : ℝ) / 25)) / (2 * ((12 : ℝ) / 25))) * mdsLogBound 1 2039) ≤ 32 :=
        Nat.ceil_le.mpr (by exact_mod_cast mdsLogBound_witness_lt.le)
      omega
    · rw [witnessCurve.genus_functionField, ZMod.card, epsilonThreshold_def]
      have hceil : Nat.ceil
          (((1 + 2 * ((12 : ℝ) / 25)) / (2 * ((12 : ℝ) / 25))) * mdsLogBound 1 2039) ≤ 32 :=
        Nat.ceil_le.mpr (by exact_mod_cast mdsLogBound_witness_lt.le)
      omega
    · have hcut : codeCutoff 64 32 = 32 := by decide
      rw [hcut]
      norm_num

/-- Scoped primality instance for `11`, equipping `ZMod 11` with a `Field` structure for the
genus-two hyperelliptic witness. -/
scoped instance instFactPrimeWitnessGenusTwo : Fact (Nat.Prime 11) :=
  ⟨by norm_num⟩

/-- Genus-two non-vacuity witness: over `𝔽_{11}`, the hyperelliptic function field
`y² = x⁵ - 1` has genus `2`, exact constant field `𝔽_{11}`, a rational base point `P₀`, and a
nontrivial character `χ` of `Pic⁰(F/k)` satisfying the genus-two Jacobian character Weil bound
`‖∑_{P ∈ X(k)} χ([P - P₀])‖ ≤ 2 * √11`. -/
theorem exists_genusTwo_nontrivial_char_sum_bound :
    ∃ (P₀ : Place (ZMod 11) (GenusTwo.FunctionField (ZMod 11)))
      (hP₀ : P₀.degree = 1)
      (χ : Multiplicative (PicZero (GenusTwo.isFunctionField (ZMod 11))) →* ℂˣ),
      χ ≠ 1 ∧
      ‖∑ P ∈ rationalPlaceFinset (GenusTwo.isFunctionField (ZMod 11)),
          ((χ (Multiplicative.ofAdd
            (abelJacobiMap (GenusTwo.isFunctionField (ZMod 11)) hP₀ P)) : ℂˣ) : ℂ)‖ ≤
        2 * Real.sqrt 11 := by
  classical
  let hF := GenusTwo.isFunctionField (ZMod 11)
  have hex := GenusTwo.isIntegrallyClosedIn (ZMod 11)
  have hg : genus (ZMod 11) (GenusTwo.FunctionField (ZMod 11)) = 2 :=
    GenusTwo.genus_eq_two (ZMod 11) (by decide) (by decide)
  let _ : NeZero (2 : ZMod 11) := ⟨by decide⟩
  obtain ⟨P₀, hP₀, hP₀_inf, _, _⟩ := GenusTwo.exists_different_eq_ofFinset (ZMod 11) (by decide)
  have hgaps0 : P₀.weierstrassGaps = {1, 3} :=
    GenusTwo.weierstrassGaps_eq_of_restrict_eq_infty (by decide) (by decide) hP₀_inf
  obtain ⟨P₁, hP₁, _, _, hgaps1⟩ :=
    GenusTwo.exists_weierstrassGaps_eq_of_sq_eq (k := ZMod 11)
      (by decide) (by decide) (a := 2) (b := 3) (by decide) (by decide)
  have hP_ne : P₁ ≠ P₀ := by
    intro heq
    rw [heq, hgaps0] at hgaps1
    revert hgaps1
    decide
  have hJ_nt : Nontrivial (PicZero hF) :=
    ⟨⟨abelJacobiMap hF hP₀ P₁, abelJacobiMap hF hP₀ P₀, fun heq ↦
      hP_ne (abelJacobiMap_injOn hF (by omega) hP₀ hP₁ hP₀ heq)⟩⟩
  have hJ_card : 2 ≤ Fintype.card (PicZero hF) :=
    Fintype.one_lt_card_iff_nontrivial.mpr hJ_nt
  have _ : Finite (Multiplicative (PicZero hF) →* ℂˣ) := by
    have _ : NeZero (Monoid.exponent (Multiplicative (PicZero hF))) := inferInstance
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative (PicZero hF))) :=
      IsSepClosed.hasEnoughRootsOfUnity ℂ _
    exact Nat.finite_of_card_ne_zero (by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (PicZero hF)) ℂ,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative]
      omega)
  let _ : Fintype (Multiplicative (PicZero hF) →* ℂˣ) := Fintype.ofFinite _
  have hchar_card : 2 ≤ Fintype.card (Multiplicative (PicZero hF) →* ℂˣ) := by
    have _ : NeZero (Monoid.exponent (Multiplicative (PicZero hF))) := inferInstance
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative (PicZero hF))) :=
      IsSepClosed.hasEnoughRootsOfUnity ℂ _
    rw [← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (PicZero hF)) ℂ,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    exact hJ_card
  have hchar_nt : Nontrivial (Multiplicative (PicZero hF) →* ℂˣ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : Multiplicative (PicZero hF) →* ℂˣ)
  refine ⟨P₀, hP₀, χ, hχ, ?_⟩
  have hbound := norm_sum_char_abelJacobi_le hF hex (by omega) hP₀ hχ
  rw [hg, ZMod.card] at hbound
  norm_num at hbound
  exact hbound

end Papers.arxiv_2610_39434
