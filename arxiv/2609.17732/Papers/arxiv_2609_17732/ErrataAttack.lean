module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2609_17732.AttackNoHints
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.RecoveryOfG
public import Papers.arxiv_2609_17732.RiemannRochBases
public import Papers.arxiv_2609_17732.RiemannRochSingle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Source Discrepancy Counterexamples: `G`-Recovery, `C^(2)` Test, and `lem:R-R_single`
(`arXiv:2609.17732v1`)

Formal disproofs on genuine canonical Weierstrass elliptic curves (`ZMod 2`, `ZMod 13`, and
arbitrary elliptic curves) refuting literal discrepancies in `th:my_attack_G`, `alg:attack_G`,
`prop:supp_G_fast`, and `lem:R-R_single` (`Attack.tex:895–952, 1010, 1227, 1230`):

1. `errata_attackG_empty_affine_support`, `errata_attackG_singleton_support_pair_fails`,
   `errata_attackG_deg_eq_sub_two_false_positive`, `errata_algAttackG_or_condition_false_positive`,
   `errata_algAttackG_twoTorsion_and_charTwo` (`th:my_attack_G`, `alg:attack_G`,
   `Attack.tex:895–952`):
   Counterexamples for omitted rational affine support (`G = 5 • P_∞`), `|supp G| ≥ 2`
   (`G = 5 • Q₀`), the `deg G = n - 2` false positive (`y² = x³ + 2 / ZMod 13`, `n = 7`), the
   `ev_D(g) ∈ C OR ev_D(1/(x - α_i)) ∈ C` false-positive loop, and division by `2 β_i = 0` /
   characteristic `2`.
2. `errata_propSuppGFast_false_at_equality` (`prop:supp_G_fast`, `Attack.tex:1010`):
   On `y² = x³ + 2 / ZMod 13` with `n = 12`, `G = 5 • P_∞` (`2 deg G + 2 = n`), and
   `Q = (1, 4) ∉ supp G`, `ev_D(f₂^(Q)) ∈ C^(2)`.
3. `errata_lemRRSingle_infinity_pole` (`lem:R-R_single`, `Attack.tex:1227, 1230`):
   For every elliptic curve `W / F` and polynomial `A : F[X]`, `v_{P_∞}(y + A(x)) ≤ -3 < 0`.
4. `errata_attackNoHints_arbitrary_automorphism_unidentifiable` (`th:my_attack_no_hints`,
   `Attack.tex:1032`): two distinct secret keys `(D₁, G₁)` and `(t_R(D₁), t_R(G₁))` on
   `y² = x³ + 2 / ZMod 13` (`n = 13`, `char > 3`, `5 ≤ deg G ≤ n/2 - 1`) yield the identical
   public key `(W, infoSet, G_pub, t)`, yet `(σ(D₁), σ(G₁)) ≠ (σ(D₂), σ(G₂))` for every `σ`.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

section AttackHelpers

private lemma mk_affine_point_family_atk {F : Type*} [Field F] {n : ℕ}
    (W : WeierstrassCurve F) (coords : Fin n → F × F)
    (hns : ∀ i : Fin n, W.toAffine.Nonsingular (coords i).1 (coords i).2)
    (hinj : ∀ i j : Fin n, coords i = coords j → i = j) :
    ∃ P : Fin n → W.toAffine.Point,
      Function.Injective P ∧
      ∀ i : Fin n, P i = Point.some (coords i).1 (coords i).2 (hns i) := by
  refine ⟨fun i ↦ Point.some (coords i).1 (coords i).2 (hns i), fun i j hij ↦ ?_, fun _ ↦ rfl⟩
  injection hij with hx hy
  exact hinj i j (Prod.ext hx hy)

private lemma algebraMap_F_eq_C_atk {F : Type*} [Field F] (W : WeierstrassCurve F) (c : F) :
    algebraMap F W.toAffine.FunctionField c =
      algebraMap F[X] W.toAffine.FunctionField (C c) := by
  rw [Polynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]

private lemma evalAtRational_eq_of_point_eq_atk {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] {Q₁ Q₂ : W.toAffine.Point} (hQ : Q₁ = Q₂)
    {f : W.toAffine.FunctionField}
    (h1 : f ∈ (ellipticPlace W Q₁).integers) (h2 : f ∈ (ellipticPlace W Q₂).integers) :
    (ellipticPlace W Q₁).evalAtRational (ellipticPlace_degree W Q₁) ⟨f, h1⟩ =
      (ellipticPlace W Q₂).evalAtRational (ellipticPlace_degree W Q₂) ⟨f, h2⟩ := by
  subst hQ
  rfl

private lemma zsmul_ofPoint_coeff_zero_atk {F : Type*} [Field F] (W : WeierstrassCurve F)
    {Q₀ Q : TauCeti.Place F W.toAffine.FunctionField} (hne : Q ≠ Q₀) (m : ℤ) :
    (m • WeilDivisor.ofPoint Q₀).coeff Q = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

private lemma f13_nonsingular_of_spec {x y : ZMod 13}
    (h : y ^ 2 = x ^ 3 + 2 ∧ (-(3 * x ^ 2) ≠ 0 ∨ 2 * y ≠ 0)) :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  refine ⟨by simpa using h.1, ?_⟩
  rcases h.2 with hdx | hdy
  · exact Or.inl (by simpa using hdx)
  · exact Or.inr (by simpa using hdy)

end AttackHelpers

/-! ### 4. Discrepancies in `th:my_attack_G` and `alg:attack_G` (`Attack.tex:895–952`) -/

section AttackGErrata

private def f13CurveCoords : Fin 18 → ZMod 13 × ZMod 13 :=
  ![(1, 4), (1, 9), (2, 6), (2, 7), (3, 4), (3, 9), (4, 1), (4, 12), (5, 6),
    (5, 7), (6, 6), (6, 7), (9, 4), (9, 9), (10, 1), (10, 12), (12, 1), (12, 12)]

private lemma f13CurveCoords_spec :
    (∀ i : Fin 18, (f13CurveCoords i).2 ^ 2 = (f13CurveCoords i).1 ^ 3 + 2 ∧
      (-(3 * (f13CurveCoords i).1 ^ 2) ≠ 0 ∨ 2 * (f13CurveCoords i).2 ≠ 0)) ∧
    (∀ i j : Fin 18, f13CurveCoords i = f13CurveCoords j → i = j) :=
  ⟨by decide, by decide⟩

private lemma f13Curve_Δ :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).Δ = 1 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma zmod13_4_ne_9 : (4 : ZMod 13) ≠ 9 := by decide

private lemma zmod13_6_ne_7 : (6 : ZMod 13) ≠ 7 := by decide

private lemma zmod13_9_ne_4 : (9 : ZMod 13) ≠ 4 := by decide

private lemma zmod13_26_ne_14 : ((2 : ZMod 13), (6 : ZMod 13)) ≠ (1, 4) := by decide

private lemma zmod13_26_ne_19 : ((2 : ZMod 13), (6 : ZMod 13)) ≠ (1, 9) := by decide

private lemma zmod13_27_ne_14 : ((2 : ZMod 13), (7 : ZMod 13)) ≠ (1, 4) := by decide

private lemma zmod13_27_ne_19 : ((2 : ZMod 13), (7 : ZMod 13)) ≠ (1, 9) := by decide

private lemma f13Curve_isElliptic :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, f13Curve_Δ]
  exact isUnit_one

private lemma f13Curve_nonsingular (i : Fin 18) :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular
      (f13CurveCoords i).1 (f13CurveCoords i).2 :=
  f13_nonsingular_of_spec (f13CurveCoords_spec.1 i)

/-- **`th:my_attack_G` missing rational-affine-support hypothesis (`Attack.tex:896`)**:
On `y² = x³ + 2 / ZMod 13` with `n = 13 > 12` affine points, `G = 5 • P_∞` satisfies `0 ≤ G`,
`5 ≤ deg G ≤ n/2 - 1`, and avoids `D`, yet `G ≠ 0` has empty affine support so `alg:attack_G`'s
affine scan cannot recover `G`. -/
theorem errata_attackG_empty_affine_support :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (P : Fin 13 → W.toAffine.Point) (_ : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (_ : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0),
      let _ := hE
      0 ≤ G ∧ 5 ≤ TauCeti.Divisor.degree G ∧
      2 * TauCeti.Divisor.degree G + 2 ≤ (Fintype.card (Fin 13) : ℤ) ∧
      12 < Fintype.card (Fin 13) ∧
      G ≠ 0 ∧
      ∀ (α β : ZMod 13) (hns : W.toAffine.Nonsingular α β),
        G.coeff (ellipticPlace W (.some α β hns)) = 0 := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Curve_isElliptic
  let f13 (i : Fin 13) := f13CurveCoords ⟨i.1, by omega⟩
  have hns : ∀ i : Fin 13, W.toAffine.Nonsingular (f13 i).1 (f13 i).2 :=
    fun i ↦ f13Curve_nonsingular ⟨i.1, by omega⟩
  have hinj : ∀ i j : Fin 13, f13 i = f13 j → i = j := fun i j h ↦ by
    have := f13CurveCoords_spec.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ h
    exact Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) this)
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_atk W f13 hns hinj
  let G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (5 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0 := fun i ↦
    zsmul_ofPoint_coeff_zero_atk W
      ((ellipticPlace_injective W).ne (hP_eq i ▸ Point.some_ne_zero _)) 5
  have hdeg : TauCeti.Divisor.degree G = 5 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hGne0 : G ≠ 0 := fun h0 ↦ by
    have := congrArg (fun D : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField ↦
      D.coeff (ellipticPlace W 0)) h0
    dsimp only [G] at this
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self] at this
    simp at this
  refine ⟨hE, P, hPinj, G, hG,
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num),
    by omega, by rw [Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega, hGne0,
    fun α β hns' ↦ zsmul_ofPoint_coeff_zero_atk W
      ((ellipticPlace_injective W).ne (Point.some_ne_zero hns')) 5⟩

/-- **`th:my_attack_G` missing `|supp G| ≥ 2` hypothesis (`Attack.tex:896`)**:
On `y² = x³ + 2 / ZMod 13` with `n = 13 > 12`, `G = 5 • (1, 4)` has rational affine support and
satisfies `5 ≤ deg G ≤ n/2 - 1`, yet `|supp G| = 1` and Step 1 of `alg:attack_G` finds no pair
`(Q₁, Q₂)` of distinct rational affine points with `ev_D(g_{1,2}) ∈ C_L(D, G)`. -/
theorem errata_attackG_singleton_support_pair_fails :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (P : Fin 13 → W.toAffine.Point) (_ : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0),
      let _ := hE
      0 ≤ G ∧ 5 ≤ TauCeti.Divisor.degree G ∧
      2 * TauCeti.Divisor.degree G + 2 ≤ (Fintype.card (Fin 13) : ℤ) ∧
      G.support.card = 1 ∧
      ∀ (α₁ β₁ α₂ β₂ : ZMod 13)
        (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂),
        Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂ →
        (∀ i, P i ≠ Point.some α₁ β₁ hns₁) →
        (∀ i, P i ≠ Point.some α₂ β₂ hns₂) →
        ∀ hf : (∀ i, doublePointBasisFn W α₁ β₁ α₂ β₂ ∈ (ellipticPlace W (P i)).integers),
          ellipticEvalVec W P (doublePointBasisFn W α₁ β₁ α₂ β₂) hf ∉
            ellipticGoppaCode W P G hG := by
  classical
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Curve_isElliptic
  let f13 (i : Fin 13) := f13CurveCoords ⟨i.1 + 1, by omega⟩
  have hns : ∀ i : Fin 13, W.toAffine.Nonsingular (f13 i).1 (f13 i).2 :=
    fun i ↦ f13Curve_nonsingular ⟨i.1 + 1, by omega⟩
  have hinj : ∀ i j : Fin 13, f13 i = f13 j → i = j := fun i j h ↦ by
    have := f13CurveCoords_spec.2 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ h
    have hval := congrArg Fin.val this
    dsimp only at hval
    exact Fin.ext (by omega)
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_atk W f13 hns hinj
  have hns0 : W.toAffine.Nonsingular 1 4 := f13Curve_nonsingular 0
  let Q₀ := ellipticPlace W (.some 1 4 hns0)
  let G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (5 : ℤ) • WeilDivisor.ofPoint Q₀
  have hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    have hne : ellipticPlace W (P i) ≠ Q₀ := by
      apply (ellipticPlace_injective W).ne
      rw [hP_eq i]
      intro heq
      injection heq with hx hy
      have hd : f13CurveCoords ⟨i.1 + 1, by omega⟩ = f13CurveCoords 0 := Prod.ext hx hy
      have hval := congrArg Fin.val (f13CurveCoords_spec.2 ⟨i.1 + 1, by omega⟩ 0 hd)
      dsimp only at hval
      omega
    exact zsmul_ofPoint_coeff_zero_atk W hne 5
  have hdeg : TauCeti.Divisor.degree G = 5 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hsupp : G.support = {Q₀} := by
    ext Q
    rw [Finsupp.mem_support_iff, Finset.mem_singleton]
    change G.coeff Q ≠ 0 ↔ Q = Q₀
    dsimp only [G]
    rcases eq_or_ne Q Q₀ with rfl | hne
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
      exact iff_of_true (by norm_num) rfl
    · rw [zsmul_ofPoint_coeff_zero_atk W hne 5]
      exact iff_of_false (by norm_num) hne
  refine ⟨hE, P, hPinj, G, hG,
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num),
    by omega, by rw [Fintype.card_fin]; omega, by rw [hsupp, Finset.card_singleton], ?_⟩
  intro α₁ β₁ α₂ β₂ hns₁ hns₂ hne hP₁ hP₂ hf hmem
  have hiff := (eval_doublePointBasisFn_mem_ellipticGoppaCode_iff W hPinj hG
    (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
    (by rw [hdeg, Fintype.card_fin]; omega) hns₁ hns₂ hne hP₁ hP₂).mp
  have hmem' : 1 ≤ G.coeff (ellipticPlace W (.some α₁ β₁ hns₁)) ∧
      1 ≤ G.coeff (ellipticPlace W (.some α₂ β₂ hns₂)) := hiff (by
    convert hmem using 1)
  have h1 : ellipticPlace W (.some α₁ β₁ hns₁) = Q₀ := by
    by_contra hc
    have hc0 := zsmul_ofPoint_coeff_zero_atk W hc 5
    change G.coeff (ellipticPlace W (.some α₁ β₁ hns₁)) = 0 at hc0
    omega
  have h2 : ellipticPlace W (.some α₂ β₂ hns₂) = Q₀ := by
    by_contra hc
    have hc0 := zsmul_ofPoint_coeff_zero_atk W hc 5
    change G.coeff (ellipticPlace W (.some α₂ β₂ hns₂)) = 0 at hc0
    omega
  exact hne (ellipticPlace_injective W (h1.trans h2.symm))

private def degSubTwoD7 : Fin 7 → ZMod 13 × ZMod 13
  | 0 => (3, 4)
  | 1 => (3, 9)
  | 2 => (4, 1)
  | 3 => (5, 6)
  | 4 => (6, 7)
  | 5 => (10, 12)
  | 6 => (12, 12)

private lemma degSubTwoD7_spec :
    (∀ i : Fin 7, (degSubTwoD7 i).2 ^ 2 = (degSubTwoD7 i).1 ^ 3 + 2 ∧
      (-(3 * (degSubTwoD7 i).1 ^ 2) ≠ 0 ∨ 2 * (degSubTwoD7 i).2 ≠ 0)) ∧
    (∀ i j : Fin 7, degSubTwoD7 i = degSubTwoD7 j → i = j) ∧
    (∀ i : Fin 7, degSubTwoD7 i ≠ (1, 4) ∧ degSubTwoD7 i ≠ (1, 9) ∧
      degSubTwoD7 i ≠ (2, 6) ∧ degSubTwoD7 i ≠ (2, 7)) :=
  ⟨by decide, by decide, by decide⟩

private lemma degSubTwo_nonsingular (i : Fin 7) :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular
      (degSubTwoD7 i).1 (degSubTwoD7 i).2 :=
  f13_nonsingular_of_spec (degSubTwoD7_spec.1 i)

private lemma zmod13_negY_1_4 : -(4 : ZMod 13) - 0 * 1 - 0 = 9 := by decide

private lemma zmod13_slope_1_9_num : 3 * (1 : ZMod 13) ^ 2 + 2 * 0 * 1 + 0 - 0 * 9 = 3 := by decide

private lemma zmod13_slope_1_9_den : 2 * (9 : ZMod 13) + 0 * 1 + 0 = 5 := by decide

private lemma zmod13_five_ne_zero : (5 : ZMod 13) ≠ 0 := by decide

private lemma zmod13_three_eq_11_mul_5 : (3 : ZMod 13) = 11 * 5 := by decide

private lemma f13_negY_one_four :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.negY 1 4 = 9 := by
  rw [WeierstrassCurve.Affine.negY]
  exact zmod13_negY_1_4

private lemma f13_tangentSlope_one_nine :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    tangentSlope (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)) 1 9 = 11 := by
  intro _
  rw [tangentSlope_def]
  dsimp only
  rw [zmod13_slope_1_9_num, zmod13_slope_1_9_den]
  exact div_eq_of_eq_mul zmod13_five_ne_zero zmod13_three_eq_11_mul_5

private lemma degSubTwo_den_ne (i : Fin 7) : ((degSubTwoD7 i).1 - 1) ^ 3 ≠ 0 := by
  fin_cases i <;> decide

private lemma degSubTwo_xsub2_ne (i : Fin 7) : (degSubTwoD7 i).1 - 2 ≠ 0 := by
  fin_cases i <;> decide

private lemma degSubTwo_cross_eq (i : Fin 7) :
    ((6 * ((degSubTwoD7 i).1 - 1) ^ 3 + 7 * ((degSubTwoD7 i).1 - 1) ^ 2 +
        5 * ((degSubTwoD7 i).1 - 1)) +
      (6 * ((degSubTwoD7 i).1 - 1) + 1) *
        ((degSubTwoD7 i).2 - 9 - 11 * ((degSubTwoD7 i).1 - 1))) * ((degSubTwoD7 i).1 - 2) =
    1 * ((degSubTwoD7 i).1 - 1) ^ 3 := by
  fin_cases i <;> decide

private lemma errata_degSubTwo_rat_clear {K : Type*} [Field K] (c6 c7 c5 dx dy : K)
    (hdx : dx ≠ 0) :
    (c6 * 1 + c7 * (1 / dx) + c5 * (1 / dx) ^ 2 + c6 * (dy / dx ^ 2) +
        (dy / dx ^ 2) * (1 / dx)) * dx ^ 3 =
      (c6 * dx ^ 3 + c7 * dx ^ 2 + c5 * dx) + (c6 * dx + 1) * dy := by
  field_simp [hdx]
  ring

/-- **Sharpness / `deg G = n - 2` false positive for `doublePointBasisFn` (`th:my_attack_G`,
`Attack.tex:896`)**:
On `y² = x³ + 2 / ZMod 13` with `n = 7` points, `G = 3 • (1, 4) + 2 • (1, 9)` (`deg G = 5 = n - 2`,
rational affine support with `|supp G| = 2`), and `Q₁ = (2, 6), Q₂ = (2, 7) ∉ supp G`,
`ev_D(g_{1,2}) ∈ C_L(D, G)` even though neither `Q₁` nor `Q₂` belongs to `supp G`. -/
theorem errata_attackG_deg_eq_sub_two_false_positive :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (P : Fin 7 → W.toAffine.Point) (_ : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
      (hns₁ : W.toAffine.Nonsingular 2 6) (hns₂ : W.toAffine.Nonsingular 2 7),
      let _ := hE
      0 ≤ G ∧ TauCeti.Divisor.degree G = (Fintype.card (Fin 7) : ℤ) - 2 ∧
      G.support.card = 2 ∧
      G.coeff (ellipticPlace W (.some 2 6 hns₁)) = 0 ∧
      G.coeff (ellipticPlace W (.some 2 7 hns₂)) = 0 ∧
      (∀ i, P i ≠ .some 2 6 hns₁) ∧ (∀ i, P i ≠ .some 2 7 hns₂) ∧
      ∃ hf : (∀ i, doublePointBasisFn W 2 6 2 7 ∈ (ellipticPlace W (P i)).integers),
        ellipticEvalVec W P (doublePointBasisFn W 2 6 2 7) hf ∈
          ellipticGoppaCode W P G hG := by
  classical
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Curve_isElliptic
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_atk W degSubTwoD7 degSubTwo_nonsingular
    degSubTwoD7_spec.2.1
  have hnsA : W.toAffine.Nonsingular 1 4 := f13Curve_nonsingular 0
  have hnsB : W.toAffine.Nonsingular 1 9 := f13Curve_nonsingular 1
  have hns₁ : W.toAffine.Nonsingular 2 6 := f13Curve_nonsingular 2
  have hns₂ : W.toAffine.Nonsingular 2 7 := f13Curve_nonsingular 3
  let Q_A := ellipticPlace W (.some 1 4 hnsA)
  let Q_B := ellipticPlace W (.some 1 9 hnsB)
  have hAB : Q_A ≠ Q_B := (ellipticPlace_injective W).ne fun heq ↦ by
    injection heq with _ hy
    exact zmod13_4_ne_9 hy
  let G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (3 : ℤ) • WeilDivisor.ofPoint Q_A + (2 : ℤ) • WeilDivisor.ofPoint Q_B
  have hG_coeff_other : ∀ {α β : ZMod 13} (hns : W.toAffine.Nonsingular α β),
      (α, β) ≠ (1, 4) → (α, β) ≠ (1, 9) →
      G.coeff (ellipticPlace W (.some α β hns)) = 0 := by
    intro α β hns h1 h2
    have hneA : ellipticPlace W (.some α β hns) ≠ Q_A := (ellipticPlace_injective W).ne fun h ↦ by
      injection h with hx hy; exact h1 (Prod.ext hx hy)
    have hneB : ellipticPlace W (.some α β hns) ≠ Q_B := (ellipticPlace_injective W).ne fun h ↦ by
      injection h with hx hy; exact h2 (Prod.ext hx hy)
    dsimp only [G]
    rw [WeilDivisor.coeff_add, zsmul_ofPoint_coeff_zero_atk W hneA 3,
      zsmul_ofPoint_coeff_zero_atk W hneB 2, add_zero]
  have hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [hP_eq i]
    exact hG_coeff_other (degSubTwo_nonsingular i) (degSubTwoD7_spec.2.2 i).1
      (degSubTwoD7_spec.2.2 i).2.1
  have hG0 : 0 ≤ G := add_nonneg (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
    (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
  have hdeg : TauCeti.Divisor.degree G = 5 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree,
      ellipticPlace_degree]
    norm_num
  have hsupp : G.support = {Q_A, Q_B} := by
    ext Q
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    change G.coeff Q ≠ 0 ↔ Q = Q_A ∨ Q = Q_B
    dsimp only [G]
    rcases eq_or_ne Q Q_A with rfl | hqa
    · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
        zsmul_ofPoint_coeff_zero_atk W hAB 2]
      exact iff_of_true (by norm_num) (Or.inl rfl)
    · rcases eq_or_ne Q Q_B with rfl | hqb
      · rw [WeilDivisor.coeff_add, zsmul_ofPoint_coeff_zero_atk W hAB.symm 3,
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
        exact iff_of_true (by norm_num) (Or.inr rfl)
      · rw [WeilDivisor.coeff_add, zsmul_ofPoint_coeff_zero_atk W hqa 3,
          zsmul_ofPoint_coeff_zero_atk W hqb 2, add_zero]
        exact iff_of_false (by norm_num) (by simp [hqa, hqb])
  have hP1 : ∀ i, P i ≠ .some 2 6 hns₁ := fun i heq ↦ by
    rw [hP_eq i] at heq
    injection heq with hx hy
    exact (degSubTwoD7_spec.2.2 i).2.2.1 (Prod.ext hx hy)
  have hP2 : ∀ i, P i ≠ .some 2 7 hns₂ := fun i heq ↦ by
    rw [hP_eq i] at heq
    injection heq with hx hy
    exact (degSubTwoD7_spec.2.2 i).2.2.2 (Prod.ext hx hy)
  have hne12 : Point.some 2 6 hns₁ ≠ Point.some 2 7 hns₂ := fun h ↦ by
    injection h with _ hy
    exact zmod13_6_ne_7 hy
  have hg_int : ∀ i, doublePointBasisFn W 2 6 2 7 ∈ (ellipticPlace W (P i)).integers := by
    have hH : ∀ i, (WeilDivisor.ofPoint (ellipticPlace W (.some 2 6 hns₁)) +
        WeilDivisor.ofPoint (ellipticPlace W (.some 2 7 hns₂))).coeff
          (ellipticPlace W (P i)) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hP1 i)),
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hP2 i)), add_zero]
    exact fun i ↦ TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hH i)
      (doublePointBasisFn_mem_riemannRochSpace W hns₁ hns₂ hne12)
  refine ⟨hE, P, hPinj, G, hG, hns₁, hns₂, hG0, by rw [hdeg, Fintype.card_fin]; norm_num,
    by rw [hsupp, Finset.card_pair hAB],
    hG_coeff_other hns₁ zmod13_26_ne_14 zmod13_26_ne_19,
    hG_coeff_other hns₂ zmod13_27_ne_14 zmod13_27_ne_19, hP1, hP2, hg_int, ?_⟩
  let u₁ : W.toAffine.FunctionField :=
    1 / (W.toAffine.genericX - algebraMap (ZMod 13) W.toAffine.FunctionField 1)
  have hx1_ne : W.toAffine.genericX - algebraMap (ZMod 13) W.toAffine.FunctionField 1 ≠ 0 :=
    genericX_sub_ne_zero W 1
  have hu₁_ne : u₁ ≠ 0 := div_ne_zero one_ne_zero hx1_ne
  have hnegA : -Point.some 1 4 hnsA = Point.some 1 9 hnsB := by
    simp only [Point.neg_some, Point.some.injEq, true_and]
    exact f13_negY_one_four
  have hdiv₁ : ∀ Q : TauCeti.Place (ZMod 13) W.toAffine.FunctionField,
      Q.ord u₁ = ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0) -
        WeilDivisor.ofPoint Q_A - WeilDivisor.ofPoint Q_B).coeff Q := fun Q ↦ by
    have hp := congrArg (fun D ↦ D.coeff Q) (principal_genericX_sub W hnsA)
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0, hnegA] at hp
    dsimp only [u₁]
    rw [one_div, TauCeti.Place.ord_inv, hp]
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, Q_A, Q_B]
    ring
  have hu₁_mem :
      u₁ ∈ TauCeti.riemannRochSpace (WeilDivisor.ofPoint Q_A + WeilDivisor.ofPoint Q_B) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hu₁_ne]
    intro Q
    rw [hdiv₁ Q]
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q :=
      WeilDivisor.ofPoint_nonneg _ _
    omega
  have hu₁_memG : u₁ ∈ TauCeti.riemannRochSpace G :=
    TauCeti.riemannRochSpace_mono (fun Q ↦ by
      change (WeilDivisor.ofPoint Q_A + WeilDivisor.ofPoint Q_B).coeff Q ≤ G.coeff Q
      dsimp only [G]
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
      have ha : 0 ≤ (WeilDivisor.ofPoint Q_A).coeff Q := WeilDivisor.ofPoint_nonneg _ _
      have hb : 0 ≤ (WeilDivisor.ofPoint Q_B).coeff Q := WeilDivisor.ofPoint_nonneg _ _
      omega) hu₁_mem
  have hu₁_sq_memG : u₁ ^ 2 ∈ TauCeti.riemannRochSpace G := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero 2 hu₁_ne)]
    intro Q
    rw [TauCeti.Place.ord_pow, hdiv₁ Q]
    dsimp only [G]
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q :=
      WeilDivisor.ofPoint_nonneg _ _
    have ha : 0 ≤ (WeilDivisor.ofPoint Q_A).coeff Q := WeilDivisor.ofPoint_nonneg _ _
    have hb : 0 ≤ (WeilDivisor.ofPoint Q_B).coeff Q := WeilDivisor.ofPoint_nonneg _ _
    omega
  let f₂A : W.toAffine.FunctionField := singlePointBasisFn W 1 4 2
  have hf₂A_mem : f₂A ∈ TauCeti.riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint Q_A) :=
    singlePointBasisFn_mem_riemannRochSpace W hnsA le_rfl le_rfl
  have hf₂A_memG : f₂A ∈ TauCeti.riemannRochSpace G :=
    TauCeti.riemannRochSpace_mono (fun Q ↦ by
      change ((2 : ℤ) • WeilDivisor.ofPoint Q_A).coeff Q ≤ G.coeff Q
      dsimp only [G]
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
      have ha : 0 ≤ (WeilDivisor.ofPoint Q_A).coeff Q := WeilDivisor.ofPoint_nonneg _ _
      have hb : 0 ≤ (WeilDivisor.ofPoint Q_B).coeff Q := WeilDivisor.ofPoint_nonneg _ _
      omega) hf₂A_mem
  have hf₂A_mul_memG : f₂A * u₁ ∈ TauCeti.riemannRochSpace G := by
    have hf2_ne : f₂A ≠ 0 := singlePointBasisFn_ne_zero W
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf2_ne hu₁_ne)]
    intro Q
    rw [Q.ord_mul hf2_ne hu₁_ne, hdiv₁ Q]
    have hord2 := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf2_ne).mp hf₂A_mem Q
    dsimp only [G]
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul] at hord2 ⊢
    have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q :=
      WeilDivisor.ofPoint_nonneg _ _
    have ha : 0 ≤ (WeilDivisor.ofPoint Q_A).coeff Q := WeilDivisor.ofPoint_nonneg _ _
    have hb : 0 ≤ (WeilDivisor.ofPoint Q_B).coeff Q := WeilDivisor.ofPoint_nonneg _ _
    omega
  let hfn : W.toAffine.FunctionField :=
    (6 : ZMod 13) • (1 : W.toAffine.FunctionField) +
      (7 : ZMod 13) • u₁ + (5 : ZMod 13) • (u₁ ^ 2) +
      (6 : ZMod 13) • f₂A + f₂A * u₁
  have hhfn_mem : hfn ∈ TauCeti.riemannRochSpace G := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (TauCeti.one_mem_riemannRochSpace_iff.mpr hG0))
      (Submodule.smul_mem _ _ hu₁_memG))
      (Submodule.smul_mem _ _ hu₁_sq_memG))
      (Submodule.smul_mem _ _ hf₂A_memG)) hf₂A_mul_memG
  rw [mem_ellipticGoppaCode_iff]
  refine ⟨⟨hfn, hhfn_mem⟩, funext fun i ↦ ?_⟩
  rw [TauCeti.Divisor.goppaEvalLinearMap_apply, ellipticEvalVec_apply]
  have hnegA_ne : W.toAffine.negY 1 4 ≠ 4 := by
    rw [f13_negY_one_four]
    exact zmod13_9_ne_4
  have hf₂A_eq : f₂A =
      (W.toAffine.genericY - algebraMap (ZMod 13) _ 9 -
        algebraMap (ZMod 13) _ 11 * (W.toAffine.genericX - algebraMap (ZMod 13) _ 1)) /
        (W.toAffine.genericX - algebraMap (ZMod 13) _ 1) ^ 2 := by
    dsimp only [f₂A]
    rw [singlePointBasisFn_two, rrDoublePoleFn_of_not_twoTorsion W hnegA_ne,
      f13_negY_one_four, f13_tangentSlope_one_nine]
  let numP : (ZMod 13)[X][Y] :=
    C (C 6 * (X - C 1) ^ 3 + C 7 * (X - C 1) ^ 2 + C 5 * (X - C 1)) +
      C (C 6 * (X - C 1) + 1) * (Y - C (C 9) - C (C 11 * (X - C 1)))
  let denP : (ZMod 13)[X][Y] := C ((X - C 1) ^ 3)
  have hhfn_quot : hfn =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine numP) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine denP) := by
    have hnum : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine numP) =
        algebraMap (ZMod 13)[X] _ (C 6 * (X - C 1) ^ 3 + C 7 * (X - C 1) ^ 2 + C 5 * (X - C 1)) +
          algebraMap (ZMod 13)[X] _ (C 6 * (X - C 1) + 1) *
            (W.toAffine.genericY - algebraMap (ZMod 13) _ 9 -
              algebraMap (ZMod 13) _ 11 * (W.toAffine.genericX - algebraMap (ZMod 13) _ 1)) := by
      dsimp only [numP]
      simp only [map_add, map_sub, map_mul, map_one, ← algebraMap_polynomial_eq_mk_C,
        ← W.toAffine.genericY_def, W.toAffine.algebraMap_mk_C_C]
      simp only [← W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C_atk]
    have hden : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine denP) =
        (W.toAffine.genericX - algebraMap (ZMod 13) _ 1) ^ 3 := by
      dsimp only [denP]
      rw [← algebraMap_polynomial_eq_mk_C]
      simp only [map_pow, map_sub, map_one, ← W.toAffine.genericX_eq_algebraMap]
    have hden_ne : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine denP) ≠ 0 := by
      rw [hden]
      exact pow_ne_zero 3 hx1_ne
    rw [eq_div_iff hden_ne, hnum, hden]
    dsimp only [hfn, u₁]
    rw [hf₂A_eq]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_one,
      ← W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C_atk]
    have hx1_ne' : W.toAffine.genericX - 1 ≠ 0 := by simpa only [map_one] using hx1_ne
    exact errata_degSubTwo_rat_clear _ _ _ _ _ hx1_ne'
  have hg_eq : doublePointBasisFn W 2 6 2 7 =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (1 : (ZMod 13)[X][Y])) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C (X - C 2))) := by
    rw [doublePointBasisFn_of_eq W rfl, map_one, map_one, ← algebraMap_polynomial_eq_mk_C,
      map_sub, ← W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C_atk]
  have hq1 : denP.evalEval (degSubTwoD7 i).1 (degSubTwoD7 i).2 ≠ 0 := by
    simpa [denP, Polynomial.evalEval] using degSubTwo_den_ne i
  have hq2 : (C (X - C 2) : (ZMod 13)[X][Y]).evalEval
      (degSubTwoD7 i).1 (degSubTwoD7 i).2 ≠ 0 := by
    simpa [Polynomial.evalEval] using degSubTwo_xsub2_ne i
  obtain ⟨hf1, he1⟩ := ellipticPlace_evalAtRational_div W (degSubTwo_nonsingular i) hq1
  obtain ⟨hf2, he2⟩ := ellipticPlace_evalAtRational_div W (degSubTwo_nonsingular i) hq2
  have hf1' : hfn ∈ (ellipticPlace W (.some (degSubTwoD7 i).1 (degSubTwoD7 i).2
      (degSubTwo_nonsingular i))).integers := hhfn_quot ▸ hf1
  have hf2' : doublePointBasisFn W 2 6 2 7 ∈ (ellipticPlace W (.some (degSubTwoD7 i).1
      (degSubTwoD7 i).2 (degSubTwo_nonsingular i))).integers := hg_eq ▸ hf2
  have he1' : (ellipticPlace W (.some (degSubTwoD7 i).1 (degSubTwoD7 i).2
      (degSubTwo_nonsingular i))).evalAtRational (ellipticPlace_degree W _) ⟨hfn, hf1'⟩ =
      numP.evalEval (degSubTwoD7 i).1 (degSubTwoD7 i).2 /
        denP.evalEval (degSubTwoD7 i).1 (degSubTwoD7 i).2 := by
    convert he1 using 1
    exact congrArg _ (Subtype.ext hhfn_quot)
  have he2' : (ellipticPlace W (.some (degSubTwoD7 i).1 (degSubTwoD7 i).2
      (degSubTwo_nonsingular i))).evalAtRational (ellipticPlace_degree W _)
      ⟨doublePointBasisFn W 2 6 2 7, hf2'⟩ =
      (1 : (ZMod 13)[X][Y]).evalEval (degSubTwoD7 i).1 (degSubTwoD7 i).2 /
        (C (X - C 2) : (ZMod 13)[X][Y]).evalEval (degSubTwoD7 i).1 (degSubTwoD7 i).2 := by
    convert he2 using 1
    exact congrArg _ (Subtype.ext hg_eq)
  rw [evalAtRational_eq_of_point_eq_atk W (hP_eq i) _ hf1',
    evalAtRational_eq_of_point_eq_atk W (hP_eq i) _ hf2', he1', he2',
    div_eq_div_iff hq1 hq2]
  simpa [numP, denP, Polynomial.evalEval] using degSubTwo_cross_eq i

/-- **`alg:attack_G` `OR`-branch false positive (`Attack.tex:931`)**:
When `{Q_i, -Q_i} ⊆ supp G` (`Q_i = (.some α_i β_i hns_i)` and `-Q_i ≠ Q_i` disjoint from `P`), the
function `g' = 1 / (x - α_i)` lies in `L(G)` unconditionally, so `ev_D(g') ∈ C_L(D, G)` holds
for every `Q_j`, regardless of whether `Q_j ∈ supp G`. -/
theorem errata_algAttackG_or_condition_false_positive {F ι : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG0 : 0 ≤ G)
    {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hnot2 : -Point.some α β hns ≠ Point.some α β hns)
    (hQ : 1 ≤ G.coeff (ellipticPlace W (.some α β hns)))
    (hnQ : 1 ≤ G.coeff (ellipticPlace W (-Point.some α β hns))) :
    let g' : W.toAffine.FunctionField :=
      1 / (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α)
    have hg'_int : ∀ i, g' ∈ (ellipticPlace W (P i)).integers := fun i ↦ by
      have hg'mem : g' ∈ TauCeti.riemannRochSpace
          (WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)) +
            WeilDivisor.ofPoint (ellipticPlace W (-Point.some α β hns))) := by
        have hxne := genericX_sub_ne_zero W α
        have hgne : g' ≠ 0 := div_ne_zero one_ne_zero hxne
        rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hgne]
        intro R
        have hp := congrArg (fun D ↦ D.coeff R) (principal_genericX_sub W hns)
        rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at hp
        have hord : R.ord g' = -(R.ord (W.toAffine.genericX - algebraMap F _ α)) := by
          dsimp only [g']; rw [one_div, TauCeti.Place.ord_inv]
        rw [hord, hp]
        simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
        have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff R :=
          WeilDivisor.ofPoint_nonneg _ _
        omega
      refine TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hG i)
        (TauCeti.riemannRochSpace_mono (fun R ↦ ?_) hg'mem)
      change (WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)) +
        WeilDivisor.ofPoint (ellipticPlace W (-Point.some α β hns))).coeff R ≤ G.coeff R
      simp only [WeilDivisor.coeff_add]
      have hGR : 0 ≤ G.coeff R := hG0 R
      rcases eq_or_ne R (ellipticPlace W (.some α β hns)) with rfl | h1
      · rcases eq_or_ne (ellipticPlace W (.some α β hns))
            (ellipticPlace W (-Point.some α β hns)) with h2 | h2
        · exact absurd (ellipticPlace_injective W h2) hnot2.symm
        · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne h2]; omega
      · rcases eq_or_ne R (ellipticPlace W (-Point.some α β hns)) with rfl | h2
        · rw [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_self]; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2]; omega
    g' ∈ TauCeti.riemannRochSpace G ∧
      ellipticEvalVec W P g' hg'_int ∈ ellipticGoppaCode W P G hG := by
  intro g' hg'_int
  have hxne := genericX_sub_ne_zero W α
  have hgne : g' ≠ 0 := div_ne_zero one_ne_zero hxne
  have hg_mem : g' ∈ TauCeti.riemannRochSpace G := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hgne]
    intro R
    have hp := congrArg (fun D ↦ D.coeff R) (principal_genericX_sub W hns)
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at hp
    have hord : R.ord g' = -(R.ord (W.toAffine.genericX - algebraMap F _ α)) := by
      dsimp only [g']; rw [one_div, TauCeti.Place.ord_inv]
    rw [hord, hp]
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff R :=
      WeilDivisor.ofPoint_nonneg _ _
    have hG_R : 0 ≤ G.coeff R := hG0 R
    rcases eq_or_ne R (ellipticPlace W (.some α β hns)) with rfl | h1
    · rcases eq_or_ne (ellipticPlace W (.some α β hns))
          (ellipticPlace W (-Point.some α β hns)) with h2 | h2
      · exact absurd (ellipticPlace_injective W h2) hnot2.symm
      · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne h2]; omega
    · rcases eq_or_ne R (ellipticPlace W (-Point.some α β hns)) with rfl | h2
      · rw [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2]; omega
  refine ⟨hg_mem, (mem_ellipticGoppaCode_iff W P G hG _).mpr ⟨⟨g', hg_mem⟩, funext fun i ↦ ?_⟩⟩
  rw [TauCeti.Divisor.goppaEvalLinearMap_apply, ellipticEvalVec_apply]

private lemma zmod2_curve_Δ :
    (⟨0, 0, 1, 1, 0⟩ : WeierstrassCurve (ZMod 2)).Δ = 1 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod2_00_eq :
    (0 : ZMod 2) ^ 2 + 0 * 0 * 0 + 1 * 0 = 0 ^ 3 + 0 * 0 ^ 2 + 1 * 0 + 0 := by decide

private lemma zmod2_00_dy : (2 * (0 : ZMod 2) + 0 * 0 + 1) ≠ 0 := by decide

private lemma zmod2_two_mul_zero : (2 : ZMod 2) * 0 = 0 := by decide

private lemma zmod2_deriv00_ne_zero : 2 * (0 : ZMod 2) + 0 * 0 + 1 ≠ 0 := by decide

/-- **`alg:attack_G` 2-torsion zero denominator and characteristic-2 short-form failure
(`Attack.tex:923, 940`)**:
1. On a short Weierstrass curve (`a₁ = a₃ = 0`), any `2`-torsion point `Q = (α, β)` has `2 * β = 0`,
   so `(3 α² + a₄) / (2 β)` divides by zero.
2. Over `ZMod 2`, `W : y² + y = x³ + x` (`a₃ = 1`) is elliptic with nonsingular point `(0, 0)`, yet
   `W.a₃ ≠ 0` and `(2 : ZMod 2) * 0 = 0` whereas `2 * 0 + W.a₁ * 0 + W.a₃ = 1 ≠ 0`. -/
theorem errata_algAttackG_twoTorsion_and_charTwo :
    (∀ {F : Type*} [Field F] (W : WeierstrassCurve F) {α β : F},
      W.a₁ = 0 → W.a₃ = 0 → W.toAffine.negY α β = β → 2 * β = 0) ∧
    (let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩
    W.IsElliptic ∧ W.toAffine.Nonsingular 0 0 ∧ W.a₃ ≠ 0 ∧
      (2 : ZMod 2) * 0 = 0 ∧ 2 * (0 : ZMod 2) + W.a₁ * 0 + W.a₃ ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro F _ W α β ha₁ ha₃ hneg
    rw [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hneg
    linear_combination -hneg
  · have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩
    refine ⟨?_, ?_, zmod2_one_ne_zero, zmod2_two_mul_zero, by
      dsimp only [W]; exact zmod2_deriv00_ne_zero⟩
    · rw [WeierstrassCurve.isElliptic_iff, zmod2_curve_Δ]
      exact isUnit_iff_ne_zero.mpr zmod2_one_ne_zero
    · rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
      exact ⟨by dsimp only [W]; exact zmod2_00_eq,
        Or.inr (by dsimp only [W]; exact zmod2_00_dy)⟩

end AttackGErrata

/-! ### 5. Discrepancy in `prop:supp_G_fast` (`Attack.tex:1010`) -/

section PropSuppGFastErratum

private def propSuppD12 : Fin 12 → ZMod 13 × ZMod 13
  | 0 => (6, 6)
  | 1 => (9, 4)
  | 2 => (10, 12)
  | 3 => (3, 9)
  | 4 => (12, 1)
  | 5 => (5, 7)
  | 6 => (5, 6)
  | 7 => (4, 12)
  | 8 => (4, 1)
  | 9 => (3, 4)
  | 10 => (12, 12)
  | 11 => (2, 7)

private lemma propSuppD12_spec :
    (∀ i : Fin 12, (propSuppD12 i).2 ^ 2 = (propSuppD12 i).1 ^ 3 + 2 ∧
      (-(3 * (propSuppD12 i).1 ^ 2) ≠ 0 ∨ 2 * (propSuppD12 i).2 ≠ 0)) ∧
    (∀ i j : Fin 12, propSuppD12 i = propSuppD12 j → i = j) ∧
    (∀ i : Fin 12, propSuppD12 i ≠ (1, 4)) :=
  ⟨by decide, by decide, by decide⟩

private lemma propSuppD12_nonsingular (i : Fin 12) :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular
      (propSuppD12 i).1 (propSuppD12 i).2 :=
  f13_nonsingular_of_spec (propSuppD12_spec.1 i)

private lemma propSupp_den_ne (i : Fin 12) : ((propSuppD12 i).1 - 1) ^ 2 ≠ 0 := by
  fin_cases i <;> decide

private lemma propSupp_cross_eq (i : Fin 12) :
    (12 + 7 * (propSuppD12 i).1 + 5 * (propSuppD12 i).1 ^ 3 +
        10 * (propSuppD12 i).1 ^ 4 + 10 * (propSuppD12 i).1 ^ 5 +
      (4 + 7 * (propSuppD12 i).1 + 5 * (propSuppD12 i).1 ^ 2 +
        5 * (propSuppD12 i).1 ^ 3) * (propSuppD12 i).2) *
      ((propSuppD12 i).1 - 1) ^ 2 =
    ((propSuppD12 i).2 - 9 - 11 * ((propSuppD12 i).1 - 1)) * 1 := by
  fin_cases i <;> decide

/-- **`prop:supp_G_fast` boundary false positive at `2 deg G + 2 = n` (`Attack.tex:1010`)**:
`Attack.tex:1010` asserts `ev_D(f₂^(Q)) ∈ C^(2) ↔ Q ∈ supp G` under `5 ≤ deg G ≤ n/2 - 1` (i.e.,
`2 deg G + 2 ≤ n`). On `y² = x³ + 2 / ZMod 13` with `n = 12`, `G = 5 • P_∞` (`2 deg G + 2 = 12`),
and `Q = (1, 4) ∉ supp G`, `ev_D(f₂^(Q)) ∈ C^(2)`. -/
theorem errata_propSuppGFast_false_at_equality :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (P : Fin 12 → W.toAffine.Point) (_ : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
      (hnsQ : W.toAffine.Nonsingular 1 4),
      let _ := hE
      0 ≤ G ∧ 5 ≤ TauCeti.Divisor.degree G ∧
      2 * TauCeti.Divisor.degree G + 2 = (Fintype.card (Fin 12) : ℤ) ∧
      (∀ i, P i ≠ .some 1 4 hnsQ) ∧
      G.coeff (ellipticPlace W (.some 1 4 hnsQ)) = 0 ∧
      ∃ hf₂ : (∀ i, rrDoublePoleFn W 1 4 ∈ (ellipticPlace W (P i)).integers),
        ellipticEvalVec W P (rrDoublePoleFn W 1 4) hf₂ ∈
          (ellipticGoppaCode W P G hG).schurSquare := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Curve_isElliptic
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_atk W propSuppD12 propSuppD12_nonsingular
    propSuppD12_spec.2.1
  have hnsQ : W.toAffine.Nonsingular 1 4 := f13Curve_nonsingular 0
  let G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (5 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0 := fun i ↦
    zsmul_ofPoint_coeff_zero_atk W
      ((ellipticPlace_injective W).ne (hP_eq i ▸ Point.some_ne_zero _)) 5
  have hdeg : TauCeti.Divisor.degree G = 5 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hPQ : ∀ i, P i ≠ .some 1 4 hnsQ := fun i heq ↦ by
    rw [hP_eq i] at heq
    injection heq with hx hy
    exact propSuppD12_spec.2.2 i (Prod.ext hx hy)
  have hGQ : G.coeff (ellipticPlace W (.some 1 4 hnsQ)) = 0 :=
    zsmul_ofPoint_coeff_zero_atk W ((ellipticPlace_injective W).ne (Point.some_ne_zero _)) 5
  have hf₂_int : ∀ i, rrDoublePoleFn W 1 4 ∈ (ellipticPlace W (P i)).integers := fun i ↦
    rrDoublePoleFn_mem_integers_of_ne W hnsQ ((ellipticPlace_injective W).ne (hPQ i))
  refine ⟨hE, P, hPinj, G, hG, hnsQ,
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num),
    by omega, by rw [hdeg, Fintype.card_fin]; norm_num, hPQ, hGQ, hf₂_int, ?_⟩
  have h2G_coeff : ∀ i, ((2 : ℤ) • G).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, hG i, mul_zero]
  have hsq : (ellipticGoppaCode W P G hG).schurSquare =
      ellipticGoppaCode W P ((2 : ℤ) • G) h2G_coeff := by
    have h := TauCeti.Divisor.schurSquare_goppaEvalCode_eq W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField
      (fun i ↦ ellipticPlace_degree W (P i)) hG
      (by rw [W.toAffine.genus_functionField, hdeg]; norm_num)
    rw [ellipticGoppaCode_def, ellipticGoppaCode_def, h]
    exact TauCeti.Divisor.goppaEvalCode_congr _ (two_zsmul G).symm _ _
  rw [hsq, mem_ellipticGoppaCode_iff]
  let pX : (ZMod 13)[X] := 12 + 7 * X + 5 * X ^ 3 + 10 * X ^ 4 + 10 * X ^ 5
  let qX : (ZMod 13)[X] := 4 + 7 * X + 5 * X ^ 2 + 5 * X ^ 3
  let hfn : W.toAffine.FunctionField :=
    algebraMap (ZMod 13)[X] W.toAffine.FunctionField pX +
      algebraMap (ZMod 13)[X] W.toAffine.FunctionField qX * W.toAffine.genericY
  have hhfn_mem : hfn ∈ TauCeti.riemannRochSpace ((2 : ℤ) • G) := by
    have hdiv_eq : (2 : ℤ) • G = ((10 : ℕ) : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0) := by
      dsimp only [G]
      rw [← mul_smul]
      norm_num
    rw [hdiv_eq, ← span_infinityMonomial W 10]
    have hp_mem : algebraMap (ZMod 13)[X] W.toAffine.FunctionField pX ∈
        Submodule.span (ZMod 13)
          (Set.range fun r : infinityBasisFinset 10 ↦ infinityMonomial W r.1) := by
      rw [W.toAffine.algebraMap_eq_aeval_genericX, aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hk_le : k ≤ pX.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdeg_p : pX.natDegree ≤ 5 := by dsimp only [pX]; compute_degree!
      have hfin : (k, (0 : Fin 2)) ∈ infinityBasisFinset 10 :=
        (mem_infinityBasisFinset_iff 10 (k, 0)).mpr (by simp; omega)
      have hx : infinityMonomial W (k, (0 : Fin 2)) ∈ Submodule.span (ZMod 13)
          (Set.range fun r : infinityBasisFinset 10 ↦ infinityMonomial W r.1) :=
        Submodule.subset_span ⟨⟨(k, 0), hfin⟩, rfl⟩
      simpa [infinityMonomial_def, Algebra.smul_def] using
        Submodule.smul_mem _ (pX.coeff k) hx
    have hq_mem : algebraMap (ZMod 13)[X] W.toAffine.FunctionField qX * W.toAffine.genericY ∈
        Submodule.span (ZMod 13)
          (Set.range fun r : infinityBasisFinset 10 ↦ infinityMonomial W r.1) := by
      rw [W.toAffine.algebraMap_eq_aeval_genericX, aeval_eq_sum_range, Finset.sum_mul]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hk_le : k ≤ qX.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdeg_q : qX.natDegree ≤ 3 := by dsimp only [qX]; compute_degree!
      have hfin : (k, (1 : Fin 2)) ∈ infinityBasisFinset 10 :=
        (mem_infinityBasisFinset_iff 10 (k, 1)).mpr (by simp; omega)
      have hmon : (qX.coeff k • W.toAffine.genericX ^ k) * W.toAffine.genericY =
          qX.coeff k • infinityMonomial W (k, (1 : Fin 2)) := by
        simp [infinityMonomial_def, Algebra.smul_def, mul_assoc]
      rw [hmon]
      exact Submodule.smul_mem _ (qX.coeff k) (Submodule.subset_span ⟨⟨(k, 1), hfin⟩, rfl⟩)
    exact Submodule.add_mem _ hp_mem hq_mem
  refine ⟨⟨hfn, hhfn_mem⟩, funext fun i ↦ ?_⟩
  rw [TauCeti.Divisor.goppaEvalLinearMap_apply, ellipticEvalVec_apply]
  have hnegQ_ne : W.toAffine.negY 1 4 ≠ 4 := by
    rw [f13_negY_one_four]
    exact zmod13_9_ne_4
  let numF2 : (ZMod 13)[X][Y] := Y - C (C 9) - C (C 11 * (X - C 1))
  let denF2 : (ZMod 13)[X][Y] := C ((X - C 1) ^ 2)
  have hf2_eq : rrDoublePoleFn W 1 4 =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine numF2) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine denF2) := by
    rw [rrDoublePoleFn_of_not_twoTorsion W hnegQ_ne, f13_negY_one_four, f13_tangentSlope_one_nine]
    dsimp only [numF2, denF2]
    simp only [map_sub, map_mul, ← algebraMap_polynomial_eq_mk_C, ← W.toAffine.genericY_def,
      W.toAffine.algebraMap_mk_C_C]
    simp only [map_pow, map_sub, map_one, ← W.toAffine.genericX_eq_algebraMap]
  have hhfn_eq : hfn =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C pX + C qX * Y)) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (1 : (ZMod 13)[X][Y])) := by
    rw [map_one, map_one, div_one]
    dsimp only [hfn]
    simp only [map_add, map_mul, ← algebraMap_polynomial_eq_mk_C, ← W.toAffine.genericY_def]
  have hq1 : (1 : (ZMod 13)[X][Y]).evalEval (propSuppD12 i).1 (propSuppD12 i).2 ≠ 0 := by
    simp
  have hq2 : denF2.evalEval (propSuppD12 i).1 (propSuppD12 i).2 ≠ 0 := by
    simpa [denF2, Polynomial.evalEval] using propSupp_den_ne i
  obtain ⟨hf1, he1⟩ := ellipticPlace_evalAtRational_div W (propSuppD12_nonsingular i) hq1
  obtain ⟨hf2, he2⟩ := ellipticPlace_evalAtRational_div W (propSuppD12_nonsingular i) hq2
  have hf1' : hfn ∈ (ellipticPlace W (.some (propSuppD12 i).1 (propSuppD12 i).2
      (propSuppD12_nonsingular i))).integers := hhfn_eq ▸ hf1
  have hf2' : rrDoublePoleFn W 1 4 ∈ (ellipticPlace W (.some (propSuppD12 i).1
      (propSuppD12 i).2 (propSuppD12_nonsingular i))).integers := hf2_eq ▸ hf2
  have he1' : (ellipticPlace W (.some (propSuppD12 i).1 (propSuppD12 i).2
      (propSuppD12_nonsingular i))).evalAtRational (ellipticPlace_degree W _) ⟨hfn, hf1'⟩ =
      (C pX + C qX * Y).evalEval (propSuppD12 i).1 (propSuppD12 i).2 /
        (1 : (ZMod 13)[X][Y]).evalEval (propSuppD12 i).1 (propSuppD12 i).2 := by
    convert he1 using 1
    exact congrArg _ (Subtype.ext hhfn_eq)
  have he2' : (ellipticPlace W (.some (propSuppD12 i).1 (propSuppD12 i).2
      (propSuppD12_nonsingular i))).evalAtRational (ellipticPlace_degree W _)
      ⟨rrDoublePoleFn W 1 4, hf2'⟩ =
      numF2.evalEval (propSuppD12 i).1 (propSuppD12 i).2 /
        denF2.evalEval (propSuppD12 i).1 (propSuppD12 i).2 := by
    convert he2 using 1
    exact congrArg _ (Subtype.ext hf2_eq)
  rw [evalAtRational_eq_of_point_eq_atk W (hP_eq i) _ hf1',
    evalAtRational_eq_of_point_eq_atk W (hP_eq i) _ hf2', he1', he2',
    div_eq_div_iff hq1 hq2]
  simpa [pX, qX, numF2, denF2, Polynomial.evalEval] using propSupp_cross_eq i

end PropSuppGFastErratum

/-! ### 6. Discrepancy in `lem:R-R_single` (`Attack.tex:1227, 1230`) -/

section LemRRSingleErratum

/-- **`lem:R-R_single` pole at `P_∞` (`Attack.tex:1227, 1230`)**:
`Attack.tex:1227` writes `A_s(x) ∈ F_q(E)` instead of `A_s(x) ∈ F_q[x]`, and `Attack.tex:1230`
claims `v_Q(y + A_s(x)) ≥ 0` for all `Q ≠ -P`, failing at `Q = P_∞`: since `v_{P_∞}(y) = -3` is
odd while `v_{P_∞}(A(x)) = -2 deg A` is even, `v_{P_∞}(y + A(x)) ≤ -3 < 0` for every univariate
polynomial `A : F[X]`, and in particular for `A = singlePointNumeratorPoly W α β' s`. -/
theorem errata_lemRRSingle_infinity_pole {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (A : F[X]) :
    (ellipticPlace W 0).ord
        (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A) ≤ -3 ∧
      (ellipticPlace W 0).ord
        (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A) < 0 := by
  have hle : (ellipticPlace W 0).ord
      (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A) ≤ -3 := by
    rcases eq_or_ne A 0 with rfl | hA0
    · rw [map_zero, add_zero, infinity_ord_genericY]
    · have hAfn : algebraMap F[X] W.toAffine.FunctionField A ≠ 0 := by
        intro h0
        have hv : (ellipticPlace W 0).valuation (algebraMap F[X] W.toAffine.FunctionField A) =
            WithZero.exp (2 * (A.natDegree : ℤ)) := by
          rw [ellipticPlace_zero, TauCeti.Place.valuation_infinity,
            infinityPlace_algebraMap_polynomial W.toAffine hA0]
        rw [h0, map_zero] at hv
        exact WithZero.exp_ne_zero hv.symm
      have hne : (ellipticPlace W 0).ord W.toAffine.genericY ≠
          (ellipticPlace W 0).ord (algebraMap F[X] W.toAffine.FunctionField A) := by
        rw [infinity_ord_genericY, infinity_ord_algebraMap_polynomial W hA0]
        omega
      rw [(ellipticPlace W 0).ord_add_eq_min_of_ord_ne W.toAffine.genericY_ne_zero hAfn hne,
        infinity_ord_genericY]
      exact min_le_left _ _
  exact ⟨hle, by omega⟩

/-- Specialization of `errata_lemRRSingle_infinity_pole` to `singlePointNumeratorPoly`. -/
theorem errata_lemRRSingle_singlePointNumeratorPoly_infinity_pole {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (α β' : F) (s : ℕ) :
    (ellipticPlace W 0).ord
        (W.toAffine.genericY +
          algebraMap F[X] W.toAffine.FunctionField (singlePointNumeratorPoly W α β' s)) < 0 :=
  (errata_lemRRSingle_infinity_pole W (singlePointNumeratorPoly W α β' s)).2

end LemRRSingleErratum

/-! ### 7. Discrepancy in `th:my_attack_no_hints` (`Attack.tex:1032`) -/

section NoHintsArbitraryAutErratum

private lemma isInformationSet_generatorMatrix_congr {F ι : Type*} [Field F]
    {C₁ C₂ : TauCeti.LinearCode F ι} {s : Set ι} (hC : C₁ = C₂)
    (h : TauCeti.IsInformationSet C₁ s) :
    (hC ▸ h).generatorMatrix = h.generatorMatrix := by
  subst hC
  rfl

/-- **`th:my_attack_no_hints` universal-automorphism wording (`Attack.tex:1032`)**:
`Attack.tex:1032` literally states that given `(E, σ, G_pub)` for an input automorphism `σ`, one
can recover `D̂ = σ(D)` and `Ĝ = σ(G)` (whereas the proof and `alg:attack_no_hints` construct
`(D̂, Ĝ) = (σ(D), σ(G))` *for some* translation `σ = t_R`). On `W : y² = x³ + 2 / ZMod 13`
(`char = 13 > 3`, `n = 13`, `5 ≤ deg G ≤ n/2 - 1`), two distinct keys `(P₁, G₁)` and
`(P₂, G₂) = (t_R(P₁), t_R(G₁))` share the identical public key `(W, infoSet, G_pub, t)` and code
`C_L(D₁, G₁) = C_L(D₂, G₂)`, yet for every `σ : W.FunctionField ≃ₐ[ZMod 13] W.FunctionField`,
`σ(G₁) ≠ σ(G₂)` and `σ(D₁) ≠ σ(D₂)`. -/
theorem errata_attackNoHints_arbitrary_automorphism_unidentifiable :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (infoSet : Finset (Fin 13))
      (G_pub : Matrix ↥(infoSet : Set (Fin 13)) ↥((infoSet : Set (Fin 13))ᶜ) (ZMod 13))
      (t : ℕ)
      (P₁ P₂ : Fin 13 → W.toAffine.Point) (hP₁inj : Function.Injective P₁)
      (hP₂inj : Function.Injective P₂)
      (G₁ G₂ : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG₁0 : 0 ≤ G₁) (hG₂0 : 0 ≤ G₂)
      (hG₁ : let _ := hE; ∀ i, G₁.coeff (ellipticPlace W (P₁ i)) = 0)
      (hG₂ : let _ := hE; ∀ i, G₂.coeff (ellipticPlace W (P₂ i)) = 0)
      (hInfo₁ : let _ := hE
        TauCeti.IsInformationSet (ellipticGoppaCode W P₁ G₁ hG₁) (infoSet : Set (Fin 13)))
      (hInfo₂ : let _ := hE
        TauCeti.IsInformationSet (ellipticGoppaCode W P₂ G₂ hG₂) (infoSet : Set (Fin 13)))
      (hPub₁ : G_pub = hInfo₁.generatorMatrix.submatrix id Subtype.val)
      (hPub₂ : G_pub = hInfo₂.generatorMatrix.submatrix id Subtype.val),
      let _ := hE
      let pub : McElieceEllipticPublicKey (ZMod 13) (Fin 13) := ⟨W, infoSet, G_pub, t⟩
      let key₁ : McElieceEllipticKey (ZMod 13) (Fin 13) :=
        ⟨pub, P₁, hP₁inj, G₁, hG₁0, hG₁, hInfo₁, hPub₁⟩
      let key₂ : McElieceEllipticKey (ZMod 13) (Fin 13) :=
        ⟨pub, P₂, hP₂inj, G₂, hG₂0, hG₂, hInfo₂, hPub₂⟩
      key₁.pub = key₂.pub ∧
      ellipticGoppaCode W key₁.P key₁.G key₁.hG =
        ellipticGoppaCode W key₂.P key₂.G key₂.hG ∧
      5 ≤ TauCeti.Divisor.degree key₁.G ∧
      2 * TauCeti.Divisor.degree key₁.G + 2 ≤ (Fintype.card (Fin 13) : ℤ) ∧
      5 ≤ TauCeti.Divisor.degree key₂.G ∧
      2 * TauCeti.Divisor.degree key₂.G + 2 ≤ (Fintype.card (Fin 13) : ℤ) ∧
      ∀ (σ : W.toAffine.FunctionField ≃ₐ[ZMod 13] W.toAffine.FunctionField),
        autDivisorAct W σ key₁.G ≠ autDivisorAct W σ key₂.G ∧
        ellipticPointDivisor W (autPointAct W σ ∘ key₁.P) ≠
          ellipticPointDivisor W (autPointAct W σ ∘ key₂.P) := by
  classical
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Curve_isElliptic
  let f13 (i : Fin 13) := f13CurveCoords ⟨i.1, by omega⟩
  have hns : ∀ i : Fin 13, W.toAffine.Nonsingular (f13 i).1 (f13 i).2 :=
    fun i ↦ f13Curve_nonsingular ⟨i.1, by omega⟩
  have hinj : ∀ i j : Fin 13, f13 i = f13 j → i = j := fun i j h ↦ by
    have := f13CurveCoords_spec.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ h
    exact Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) this)
  obtain ⟨P₁, hP₁inj, hP₁_eq⟩ := mk_affine_point_family_atk W f13 hns hinj
  let G₁ : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (5 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hG₁0 : 0 ≤ G₁ := zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num)
  have hG₁ : ∀ i, G₁.coeff (ellipticPlace W (P₁ i)) = 0 := fun i ↦
    zsmul_ofPoint_coeff_zero_atk W
      ((ellipticPlace_injective W).ne (hP₁_eq i ▸ Point.some_ne_zero _)) 5
  have hdeg₁ : TauCeti.Divisor.degree G₁ = 5 := by
    dsimp only [G₁]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  let R : W.toAffine.Point := -P₁ 0
  let σ_tr := translation W (Point.equivBaseChangeSelf W (-R))
  let P₂ : Fin 13 → W.toAffine.Point := autPointAct W σ_tr ∘ P₁
  have hP₂inj : Function.Injective P₂ := (autPointAct W σ_tr).injective.comp hP₁inj
  let G₂ : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField := autDivisorAct W σ_tr G₁
  have hG₂0 : 0 ≤ G₂ := (autDivisorAct_nonneg_iff W σ_tr G₁).mpr hG₁0
  have hG₂ : ∀ i, G₂.coeff (ellipticPlace W (P₂ i)) = 0 :=
    autDivisorAct_coeff_autPointAct W σ_tr P₁ G₁ hG₁
  have hdeg₂ : TauCeti.Divisor.degree G₂ = 5 :=
    (degree_autDivisorAct W σ_tr G₁).trans hdeg₁
  have hcode : ellipticGoppaCode W P₂ G₂ hG₂ = ellipticGoppaCode W P₁ G₁ hG₁ :=
    ellipticGoppaCode_aut_eq W σ_tr P₁ G₁ hG₁
  obtain ⟨s, hsfin, hs_info⟩ :=
    TauCeti.exists_isInformationSet (ellipticGoppaCode W P₁ G₁ hG₁)
  let infoSet : Finset (Fin 13) := hsfin.toFinset
  have hinfo_coe : (infoSet : Set (Fin 13)) = s := hsfin.coe_toFinset
  have hInfo₁ : TauCeti.IsInformationSet (ellipticGoppaCode W P₁ G₁ hG₁)
      (infoSet : Set (Fin 13)) := hinfo_coe ▸ hs_info
  have hInfo₂ : TauCeti.IsInformationSet (ellipticGoppaCode W P₂ G₂ hG₂)
      (infoSet : Set (Fin 13)) := hcode.symm ▸ hInfo₁
  have hP₂_0 : P₂ 0 = 0 := by
    dsimp only [P₂, Function.comp_apply, σ_tr, R]
    rw [autPointAct_translation_neg, add_neg_cancel]
  refine ⟨hE, infoSet, hInfo₁.generatorMatrix.submatrix id Subtype.val, 1,
    P₁, P₂, hP₁inj, hP₂inj, G₁, G₂, hG₁0, hG₂0, hG₁, hG₂, hInfo₁, hInfo₂, rfl,
    (isInformationSet_generatorMatrix_congr hcode.symm hInfo₁).symm ▸ rfl,
    rfl, hcode.symm,
    by change 5 ≤ TauCeti.Divisor.degree G₁; omega,
    by change 2 * TauCeti.Divisor.degree G₁ + 2 ≤ _; rw [hdeg₁, Fintype.card_fin]; norm_num,
    by change 5 ≤ TauCeti.Divisor.degree G₂; omega,
    by change 2 * TauCeti.Divisor.degree G₂ + 2 ≤ _; rw [hdeg₂, Fintype.card_fin]; norm_num,
    fun σ ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hcoeff := congrArg (fun D : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField ↦
      D.coeff (σ • ellipticPlace W 0)) heq
    change (autDivisorAct W σ G₁).coeff (σ • ellipticPlace W 0) =
      (autDivisorAct W σ G₂).coeff (σ • ellipticPlace W 0) at hcoeff
    rw [autDivisorAct_coeff_smul, autDivisorAct_coeff_smul] at hcoeff
    have h1 : G₁.coeff (ellipticPlace W 0) = 5 := by
      dsimp only [G₁]
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
      norm_num
    have h2 : G₂.coeff (ellipticPlace W 0) = 0 := by
      rw [← hP₂_0]
      exact hG₂ 0
    omega
  · intro heq
    have hcoeff := congrArg (fun D : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField ↦
      D.coeff (ellipticPlace W (autPointAct W σ 0))) heq
    change (ellipticPointDivisor W (autPointAct W σ ∘ P₁)).coeff
        (ellipticPlace W (autPointAct W σ 0)) =
      (ellipticPointDivisor W (autPointAct W σ ∘ P₂)).coeff
        (ellipticPlace W (autPointAct W σ 0)) at hcoeff
    have hP₁_coeff : (ellipticPointDivisor W (autPointAct W σ ∘ P₁)).coeff
        (ellipticPlace W (autPointAct W σ 0)) = 0 := by
      rw [ellipticPointDivisor_def]
      apply TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne
      intro i hi
      have h0 : P₁ i = 0 := (autPointAct W σ).injective (ellipticPlace_injective W hi.symm)
      exact Point.some_ne_zero (hns i) (hP₁_eq i ▸ h0)
    have hP₂_coeff : (ellipticPointDivisor W (autPointAct W σ ∘ P₂)).coeff
        (ellipticPlace W (autPointAct W σ 0)) = 1 := by
      have hinj' : Function.Injective (ellipticPlace W ∘ (autPointAct W σ ∘ P₂)) :=
        (ellipticPlace_injective W).comp ((autPointAct W σ).injective.comp hP₂inj)
      have h0 := TauCeti.Divisor.coeff_goppaEvalDivisor_apply hinj' 0
      simpa only [Function.comp_apply, hP₂_0, ellipticPointDivisor_def] using h0
    rw [hP₁_coeff, hP₂_coeff] at hcoeff
    omega

end NoHintsArbitraryAutErratum

end Papers.arxiv_2609_17732

end
