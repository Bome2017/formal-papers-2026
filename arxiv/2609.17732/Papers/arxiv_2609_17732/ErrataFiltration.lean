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

public import PaperLib.FieldTheory.FunctionField.GoppaFiltration
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2609_17732.AttackWithHints
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.FiltrationAndShkuratov
public import Papers.arxiv_2609_17732.RiemannRochSingle

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Source Discrepancy Counterexamples: `P`-Filtration, ECP, and `D`-Recovery (`arXiv:2609.17732v1`)

Formal disproofs on genuine canonical Weierstrass elliptic curves (`ZMod 3`, `ZMod 7`, `ZMod 11`,
and arbitrary elliptic curves) refuting literal discrepancies in `prop:V_i`, `[CMP17]` ECP, and
`th:my_attack_D` (`Attack.tex:364, 402, 572, 820`):

1. `errata_propVi_false_at_upper_bound` (`prop:V_i`, `Attack.tex:364`):
   On `y² = x³ + 1 / ZMod 7` (`n = 11`, `G = 4 • P_∞`, `P₀ = (3, 0)`), at
   `i = 3 = deg G - 2g + 1`, `1 ≤ i`, `0 ≤ G`, `0 < deg G < n`, `2(deg G - i) ≤ n - 4`, and
   `i ≤ deg G - 2g + 1` hold, yet `V_{-2} : V_{-3}^(2) ≠ V_{-4}` and
   `V_{-3} ∩ (V_{-2} : V_{-3}^(2)) ≠ V_{-4}`.
2. `errata_ecp_punctureAt_ne_shortenAt`, `errata_ecp_punctureAt_not_isErrorCorrectingPair`,
   `errata_ecp_punctureAt_witness` (`[CMP17]` ECP, `Attack.tex:402`):
   Mixing `V_{-t-g}` (length `n - 1`) with `C_L(D, G)^⊥` (length `n`) or using
   `punctureAt C_L(D, G)^⊥ i₀` instead of `shortenAt C_L(D, G)^⊥ i₀` yields `finrank A = t` and
   violates `IsErrorCorrectingPair`.
3. `errata_attackD_spurious_one_sub` and `errata_charThree_tangentSlope_ne` (`th:my_attack_D`,
   `Attack.tex:820` and `Attack.tex:572`):
   On `y² = x³ - x / ZMod 11` (`N = 12`, satisfying `12 ≤ N` required by `5 ≤ deg G ≤ n/2 - 1`,
   with `N₂ = 4`, `N₃ = 3`), the displayed bound at `Attack.tex:820` fails since
   `44 / 110 = 1 - 66 / ((N - 1)(N - 2)) < 48 / 110` (and `< 66 / 110`); on
   `y² = x³ + x² + 1 / ZMod 3`, omitting `2 * a₂ * α` yields the wrong slope at `(2, 1)` and
   breaks second-order Taylor vanishing.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

section FiltrationHelpers

private lemma natCard_eq_succ_of_fin_errata {G : Type*} [AddCommGroup G] {k : ℕ}
    (f : Fin k → G) (hne : ∀ i, f i ≠ 0) (hinj : Function.Injective f)
    (hsurj : ∀ Q : G, Q ≠ 0 → ∃ i, f i = Q) : Nat.card G = k + 1 := by
  let g : Option (Fin k) → G
    | none => 0
    | some i => f i
  have hbij : Function.Bijective g := ⟨fun a b hab ↦ by
    rcases a with _ | i <;> rcases b with _ | j
    · rfl
    · exact absurd hab.symm (hne j)
    · exact absurd hab (hne i)
    · exact congrArg some (hinj hab), fun Q ↦ by
    by_cases h0 : Q = 0
    · exact ⟨none, h0.symm⟩
    · obtain ⟨i, hi⟩ := hsurj Q h0
      exact ⟨some i, hi⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

private lemma mk_affine_point_family_filt {F : Type*} [Field F] {n : ℕ}
    (W : WeierstrassCurve F) (coords : Fin n → F × F)
    (hns : ∀ i : Fin n, W.toAffine.Nonsingular (coords i).1 (coords i).2)
    (hinj : ∀ i j : Fin n, coords i = coords j → i = j) :
    ∃ P : Fin n → W.toAffine.Point,
      Function.Injective P ∧
      ∀ i : Fin n, P i = Point.some (coords i).1 (coords i).2 (hns i) := by
  refine ⟨fun i ↦ Point.some (coords i).1 (coords i).2 (hns i), fun i j hij ↦ ?_, fun _ ↦ rfl⟩
  injection hij with hx hy
  exact hinj i j (Prod.ext hx hy)

private lemma algebraMap_F_eq_C_filt {F : Type*} [Field F] (W : WeierstrassCurve F) (c : F) :
    algebraMap F W.toAffine.FunctionField c =
      algebraMap F[X] W.toAffine.FunctionField (C c) := by
  rw [Polynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]

private lemma evalAtRational_eq_of_point_eq_filt {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] {Q₁ Q₂ : W.toAffine.Point} (hQ : Q₁ = Q₂)
    {f : W.toAffine.FunctionField}
    (h1 : f ∈ (ellipticPlace W Q₁).integers) (h2 : f ∈ (ellipticPlace W Q₂).integers) :
    (ellipticPlace W Q₁).evalAtRational (ellipticPlace_degree W Q₁) ⟨f, h1⟩ =
      (ellipticPlace W Q₂).evalAtRational (ellipticPlace_degree W Q₂) ⟨f, h2⟩ := by
  subst hQ
  rfl

private lemma zsmul_ofPoint_coeff_zero_filt {F : Type*} [Field F] (W : WeierstrassCurve F)
    {Q₀ Q : TauCeti.Place F W.toAffine.FunctionField} (hne : Q ≠ Q₀) (m : ℤ) :
    (m • WeilDivisor.ofPoint Q₀).coeff Q = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

end FiltrationHelpers

/-! ### 1. Discrepancy in `prop:V_i` (`Attack.tex:364`) -/

section PropViErratum

private def propViCoords : Fin 11 → ZMod 7 × ZMod 7
  | 0 => (3, 0)
  | 1 => (0, 1)
  | 2 => (1, 3)
  | 3 => (0, 6)
  | 4 => (1, 4)
  | 5 => (2, 3)
  | 6 => (2, 4)
  | 7 => (4, 3)
  | 8 => (4, 4)
  | 9 => (5, 0)
  | 10 => (6, 0)

private lemma propViCoords_spec :
    (∀ i : Fin 11, (propViCoords i).2 ^ 2 = (propViCoords i).1 ^ 3 + 1 ∧
      (-(3 * (propViCoords i).1 ^ 2) ≠ 0 ∨ 2 * (propViCoords i).2 ≠ 0)) ∧
    (∀ i j : Fin 11, propViCoords i = propViCoords j → i = j) :=
  ⟨by decide, by decide⟩

private lemma propViCurve_Δ :
    (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).Δ = 2 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

private lemma propVi_mul_match_false (d : ZMod 7)
    (h1 : d * ((0 - 3) ^ 2 * (0 - 3) ^ 2) = (0 - 3) ^ 2 * (0 - 3))
    (h2 : d * ((1 - 3) ^ 2 * (1 - 3) ^ 2) = (1 - 3) ^ 2 * (1 - 3)) : False := by
  revert d h1 h2
  decide

private lemma propViCurve_isElliptic :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).IsElliptic := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [WeierstrassCurve.isElliptic_iff, propViCurve_Δ]
  exact isUnit_iff_ne_zero.mpr zmod7_two_ne_zero

private lemma propViCurve_nonsingular (i : Fin 11) :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).toAffine.Nonsingular
      (propViCoords i).1 (propViCoords i).2 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  obtain ⟨heq, hderiv⟩ := propViCoords_spec.1 i
  refine ⟨by simpa using heq, ?_⟩
  rcases hderiv with hdx | hdy
  · exact Or.inl (by simpa using hdx)
  · exact Or.inr (by simpa using hdy)

/-- **`prop:V_i` counterexample (`Attack.tex:364`)**:
`Attack.tex:364` states the negative `P`-filtration recurrence under
`i ≥ 1` and `deg(G) - (n - 4)/2 ≤ i ≤ deg(G) - 2g + 1` (a typographical `+ 1` instead of `- 1`,
i.e. `deg(G) - 2g - 1`). On `y² = x³ + 1 / ZMod 7` (`n = 11`, `G = 4 • P_∞`, `P₀ = (3, 0)`), at
`i = 3 = deg G - 2g + 1`, `1 ≤ i`, `0 ≤ G`, `0 < deg G < n`, `2(deg G - i) ≤ n - 4`, and
`i ≤ deg G - 2g + 1` all hold, yet `V_{-2} : V_{-3}^(2) ≠ V_{-4}` and
`V_{-3} ∩ (V_{-2} : V_{-3}^(2)) ≠ V_{-4}`. -/
theorem errata_propVi_false_at_upper_bound :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 1⟩
    ∃ (hE : W.IsElliptic) (P : Fin 11 → W.toAffine.Point) (hPinj : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 7) W.toAffine.FunctionField)
      (hG : let _ := hE; ∀ j, G.coeff (ellipticPlace W (P j)) = 0)
      (i₀ : Fin 11) (i : ℤ),
      let _ := hE
      1 ≤ i ∧
      0 ≤ G ∧
      0 < TauCeti.Divisor.degree G ∧
      TauCeti.Divisor.degree G < (Fintype.card (Fin 11) : ℤ) ∧
      2 * (TauCeti.Divisor.degree G - i) ≤ (Fintype.card (Fin 11) : ℤ) - 4 ∧
      i ≤ TauCeti.Divisor.degree G -
        2 * (TauCeti.genus (ZMod 7) W.toAffine.FunctionField : ℤ) + 1 ∧
      Submodule.schurConductor
          (pFiltrationV W P hPinj G hG i₀ (-i + 1))
          (Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ (-i))) ≠
        pFiltrationV W P hPinj G hG i₀ (-i - 1) ∧
      pFiltrationV W P hPinj G hG i₀ (-i) ⊓
          Submodule.schurConductor
            (pFiltrationV W P hPinj G hG i₀ (-i + 1))
            (Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ (-i))) ≠
        pFiltrationV W P hPinj G hG i₀ (-i - 1) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 1⟩
  have hE : W.IsElliptic := propViCurve_isElliptic
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_filt W propViCoords propViCurve_nonsingular
    propViCoords_spec.2
  let G : TauCeti.Divisor (ZMod 7) W.toAffine.FunctionField :=
    (4 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hG : ∀ j, G.coeff (ellipticPlace W (P j)) = 0 := fun j ↦
    zsmul_ofPoint_coeff_zero_filt W
      ((ellipticPlace_injective W).ne (hP_eq j ▸ Point.some_ne_zero _)) 4
  have hdegG : TauCeti.Divisor.degree G = 4 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hGeff : 0 ≤ G := smul_nonneg (by norm_num) (WeilDivisor.ofPoint_nonneg _)
  refine ⟨hE, P, hPinj, G, hG, 0, 3, by norm_num, hGeff, by rw [hdegG]; norm_num,
    by rw [hdegG, Fintype.card_fin]; norm_num, by rw [hdegG, Fintype.card_fin]; norm_num,
    by rw [hdegG, W.toAffine.genus_functionField]; norm_num, ?_⟩
  have hns0 : W.toAffine.Nonsingular 3 0 := propViCurve_nonsingular 0
  have hP0_eq : P 0 = Point.some 3 0 hns0 := hP_eq 0
  have h2tor : (-Point.some 3 0 hns0) = Point.some 3 0 hns0 := by
    simp [Point.neg_some, W]
  let f₁ : W.toAffine.FunctionField :=
    W.toAffine.genericX - algebraMap (ZMod 7) W.toAffine.FunctionField 3
  let f₂ : W.toAffine.FunctionField := f₁ ^ 2
  have hf₁_ne : f₁ ≠ 0 := genericX_sub_ne_zero W 3
  have hf₂_ne : f₂ ≠ 0 := pow_ne_zero 2 hf₁_ne
  have hdiv₁ : TauCeti.Divisor.principal W.toAffine.isFunctionField (Units.mk0 f₁ hf₁_ne) =
      (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0)) -
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0) := by
    have hp := principal_genericX_sub W hns0
    rw [h2tor, ← hP0_eq, ← two_zsmul] at hp
    exact hp
  have hord₁ : ∀ Q : TauCeti.Place (ZMod 7) W.toAffine.FunctionField,
      Q.ord f₁ = ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0)) -
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q := fun Q ↦ by
    rw [← hdiv₁, TauCeti.Divisor.coeff_principal, Units.val_mk0]
  have hord₂ : ∀ Q : TauCeti.Place (ZMod 7) W.toAffine.FunctionField,
      Q.ord f₂ = ((4 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0)) -
        (4 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q := fun Q ↦ by
    dsimp only [f₂]
    rw [TauCeti.Place.ord_pow, hord₁ Q]
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    ring
  have hf₁_mem : f₁ ∈ TauCeti.riemannRochSpace
      (G + (-2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0))) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf₁_ne]
    intro Q
    rw [hord₁ Q]
    dsimp only [G]
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    have h0 : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W (P 0))).coeff Q :=
      WeilDivisor.ofPoint_nonneg _ _
    have hinf : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W 0)).coeff Q :=
      WeilDivisor.ofPoint_nonneg _ _
    omega
  have hf₂_mem4 : f₂ ∈ TauCeti.riemannRochSpace
      (G + (-4 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0))) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf₂_ne]
    intro Q
    rw [hord₂ Q]
    dsimp only [G]
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    omega
  have hf₂_mem3 : f₂ ∈ TauCeti.riemannRochSpace
      (G + (-3 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0))) := by
    refine TauCeti.riemannRochSpace_mono ?_ hf₂_mem4
    exact add_le_add le_rfl (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by omega))
  let D3 : TauCeti.Divisor (ZMod 7) W.toAffine.FunctionField :=
    G + (-3 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P 0))
  have hD3_deg : TauCeti.Divisor.degree D3 = 1 := by
    dsimp only [D3, G]
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, ellipticPlace_degree]
    norm_num
  have hfinD3 : Module.finrank (ZMod 7) (TauCeti.riemannRochSpace D3) = 1 := by
    have h := TauCeti.Divisor.dim_eq_degree_of_genus_eq_one W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
      (by rw [hD3_deg]; norm_num)
    rw [TauCeti.Divisor.dim_def, hD3_deg] at h
    omega
  have : FiniteDimensional (ZMod 7) (TauCeti.riemannRochSpace D3) :=
    TauCeti.finiteDimensional_riemannRochSpace W.toAffine.isFunctionField D3
  have hspan_D3 : TauCeti.riemannRochSpace D3 = Submodule.span (ZMod 7) {f₂} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₂_mem3)) ?_).symm
    rw [finrank_span_singleton hf₂_ne, hfinD3]
  let φ := TauCeti.Divisor.goppaEvalLinearMap
    (fun j : ({(0 : Fin 11)}ᶜ : Set (Fin 11)) ↦ ellipticPlace_degree W (P j.1))
    (avoidingTailSupport W P hPinj hG 0 (-3))
  let z : ({(0 : Fin 11)}ᶜ : Set (Fin 11)) → ZMod 7 := φ ⟨f₂, hf₂_mem3⟩
  have hVm3_span : pFiltrationV W P hPinj G hG 0 (-3) = Submodule.span (ZMod 7) {z} := by
    apply SetLike.ext
    intro w
    rw [mem_pFiltrationV_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      have hg' : g ∈ Submodule.span (ZMod 7) {f₂} := hspan_D3 ▸ hg
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg'
      refine ⟨c, ?_⟩
      ext j
      change c • z j = φ ⟨c • f₂, hg⟩ j
      have heq : (⟨c • f₂, hg⟩ : TauCeti.riemannRochSpace D3) = c • ⟨f₂, hf₂_mem3⟩ := rfl
      rw [heq, map_smul]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨c • ⟨f₂, hf₂_mem3⟩, ?_⟩
      rw [map_smul]
  have hVm3_sq : Submodule.schurSquare (pFiltrationV W P hPinj G hG 0 (-3)) =
      Submodule.span (ZMod 7) {z * z} := by
    rw [hVm3_span, Submodule.schurSquare_span]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨z, rfl, z, rfl, rfl⟩
  let φ₂ := TauCeti.Divisor.goppaEvalLinearMap
    (fun j : ({(0 : Fin 11)}ᶜ : Set (Fin 11)) ↦ ellipticPlace_degree W (P j.1))
    (avoidingTailSupport W P hPinj hG 0 (-2))
  let v : ({(0 : Fin 11)}ᶜ : Set (Fin 11)) → ZMod 7 := φ₂ ⟨f₁, hf₁_mem⟩
  have hv_mem : v ∈ pFiltrationV W P hPinj G hG 0 (-2) :=
    (mem_pFiltrationV_iff W P hPinj G hG 0 (-2) v).mpr ⟨⟨f₁, hf₁_mem⟩, rfl⟩
  have hz_mem4 : z ∈ pFiltrationV W P hPinj G hG 0 (-4) := by
    rw [mem_pFiltrationV_iff]
    refine ⟨⟨f₂, hf₂_mem4⟩, funext fun j ↦ ?_⟩
    dsimp only [z]
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply, TauCeti.Divisor.goppaEvalLinearMap_apply]
  have hz_eval : ∀ j : ({(0 : Fin 11)}ᶜ : Set (Fin 11)),
      z j = ((propViCoords j.1).1 - 3) ^ 2 := fun j ↦ by
    have hp₂ : f₂ = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C ((X - C 3) ^ 2))) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine 1) := by
      dsimp only [f₂, f₁]
      rw [map_one, map_one, div_one, ← algebraMap_polynomial_eq_mk_C, map_pow, map_sub,
        ← W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C_filt]
    obtain ⟨hfj, heqj⟩ := ellipticPlace_evalAtRational_div W (propViCurve_nonsingular j.1)
      (p := C ((X - C 3) ^ 2)) (q := 1) (by simp)
    have hfj' : f₂ ∈ (ellipticPlace W (.some (propViCoords j.1).1 (propViCoords j.1).2
        (propViCurve_nonsingular j.1))).integers := hp₂ ▸ hfj
    have heqj' : (ellipticPlace W (.some (propViCoords j.1).1 (propViCoords j.1).2
        (propViCurve_nonsingular j.1))).evalAtRational (ellipticPlace_degree W _)
        ⟨f₂, hfj'⟩ = ((C ((X - C 3) ^ 2) : (ZMod 7)[X][Y]).evalEval
        (propViCoords j.1).1 (propViCoords j.1).2) / 1 := by
      convert heqj using 1
      · exact congrArg _ (Subtype.ext hp₂)
      · simp
    dsimp only [z]
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply,
      evalAtRational_eq_of_point_eq_filt W (hP_eq j.1) _ hfj', heqj']
    simp [Polynomial.evalEval]
  have hv_eval : ∀ j : ({(0 : Fin 11)}ᶜ : Set (Fin 11)),
      v j = (propViCoords j.1).1 - 3 := fun j ↦ by
    have hp₁ : f₁ = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C (X - C 3))) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine 1) := by
      dsimp only [f₁]
      rw [map_one, map_one, div_one, ← algebraMap_polynomial_eq_mk_C, map_sub,
        ← W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C_filt]
    obtain ⟨hfj, heqj⟩ := ellipticPlace_evalAtRational_div W (propViCurve_nonsingular j.1)
      (p := C (X - C 3)) (q := 1) (by simp)
    have hfj' : f₁ ∈ (ellipticPlace W (.some (propViCoords j.1).1 (propViCoords j.1).2
        (propViCurve_nonsingular j.1))).integers := hp₁ ▸ hfj
    have heqj' : (ellipticPlace W (.some (propViCoords j.1).1 (propViCoords j.1).2
        (propViCurve_nonsingular j.1))).evalAtRational (ellipticPlace_degree W _)
        ⟨f₁, hfj'⟩ = ((C (X - C 3) : (ZMod 7)[X][Y]).evalEval
        (propViCoords j.1).1 (propViCoords j.1).2) / 1 := by
      convert heqj using 1
      · exact congrArg _ (Subtype.ext hp₁)
      · simp
    dsimp only [v]
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply,
      evalAtRational_eq_of_point_eq_filt W (hP_eq j.1) _ hfj', heqj']
    simp [Polynomial.evalEval]
  have hz_not_cond : z ∉ Submodule.schurConductor
      (pFiltrationV W P hPinj G hG 0 (-3 + 1))
      (Submodule.schurSquare (pFiltrationV W P hPinj G hG 0 (-3))) := by
    intro hmem
    have hmul : z * v ∈ Submodule.schurSquare (pFiltrationV W P hPinj G hG 0 (-3)) := by
      rw [show (-3 + 1 : ℤ) = -2 by norm_num] at hmem
      exact (Submodule.mem_schurConductor.mp hmem) v hv_mem
    rw [hVm3_sq, Submodule.mem_span_singleton] at hmul
    obtain ⟨d, hd⟩ := hmul
    have h1 := congrFun hd ⟨1, by decide⟩
    have h2 := congrFun hd ⟨2, by decide⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hz_eval, hv_eval, propViCoords] at h1 h2
    have h1' : d * (((0 : ZMod 7) - 3) ^ 2 * (0 - 3) ^ 2) = (0 - 3) ^ 2 * (0 - 3) := h1
    have h2' : d * (((1 : ZMod 7) - 3) ^ 2 * (1 - 3) ^ 2) = (1 - 3) ^ 2 * (1 - 3) := h2
    exact propVi_mul_match_false d h1' h2'
  rw [show (-(3 : ℤ) - 1) = -4 by norm_num]
  refine ⟨fun heq ↦ hz_not_cond (heq.symm ▸ hz_mem4), fun heq ↦ ?_⟩
  have hmem_inf : z ∈ pFiltrationV W P hPinj G hG 0 (-3) ⊓
      Submodule.schurConductor (pFiltrationV W P hPinj G hG 0 (-3 + 1))
        (Submodule.schurSquare (pFiltrationV W P hPinj G hG 0 (-3))) := by
    rw [heq]
    exact hz_mem4
  exact hz_not_cond (Submodule.mem_inf.mp hmem_inf).2

end PropViErratum

/-! ### 2. Discrepancy in `[CMP17]` ECP (`Attack.tex:402`) -/

section ECPErratum

/-- **`[CMP17]` ECP dual mismatch (`Attack.tex:402`)**:
`Attack.tex:402` writes `B = V_{-t-g}` (length `n - 1`) and `A = (B ★ C_L(D, G)^⊥)^⊥`, mixing
lengths `n - 1` and `n`; replacing shortening at `i₀` by puncturing `C_L(D, G)^⊥` at `i₀` gives a
strictly larger code whenever `2 ≤ deg G` and `deg G + 2 ≤ n`. -/
theorem errata_ecp_punctureAt_ne_shortenAt {F ι : Type*} [Field F] [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι)
    (hlow : 2 ≤ TauCeti.Divisor.degree G)
    (hhigh : TauCeti.Divisor.degree G + 2 ≤ (Fintype.card ι : ℤ)) :
    TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀ ≠
      TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀ := by
  classical
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₀} x),
      Fintype.card_subtype_compl]
    simp
  have hpos_ι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_int : (Fintype.card ({i₀}ᶜ : Set ι) : ℤ) = (Fintype.card ι : ℤ) - 1 := by
    rw [hcard]
    omega
  have hGsub_coeff : ∀ j : ({i₀}ᶜ : Set ι),
      (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))).coeff (ellipticPlace W (P j.1)) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_sub, hG j.1,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hPinj.ne j.2)), sub_zero]
  have hpunct : TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀ =
      (ellipticGoppaCode W (P ∘ Subtype.val) (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
        hGsub_coeff).euclideanDual := by
    rw [ellipticGoppaCode_def, ellipticGoppaCode_def]
    exact TauCeti.Divisor.punctureAt_euclideanDual_goppaEvalCode
      ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i)) hG i₀
      hGsub_coeff
  have hG' : ∀ j : ({i₀}ᶜ : Set ι), G.coeff (ellipticPlace W (P j.1)) = 0 := fun j ↦ hG j.1
  have hshort : TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀ =
      (ellipticGoppaCode W (P ∘ Subtype.val) G hG').euclideanDual := by
    rw [ellipticGoppaCode_def, ellipticGoppaCode_def]
    exact TauCeti.Divisor.shortenAt_euclideanDual_goppaEvalCode
      (fun i ↦ ellipticPlace_degree W (P i)) hG i₀
  have hdim_sub : (Module.finrank F (ellipticGoppaCode W (P ∘ Subtype.val)
      (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))) hGsub_coeff) : ℤ) =
      TauCeti.Divisor.degree G - 1 := by
    have hd : TauCeti.Divisor.degree (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))) =
        TauCeti.Divisor.degree G - 1 := by
      rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
      norm_num
    have hr := intCast_finrank_ellipticGoppaCode_of_degree_lt W (hPinj.comp Subtype.val_injective)
      hGsub_coeff (by omega) (by rw [hcard_int]; omega)
    omega
  have hdim_G : (Module.finrank F (ellipticGoppaCode W (P ∘ Subtype.val) G hG') : ℤ) =
      TauCeti.Divisor.degree G :=
    intCast_finrank_ellipticGoppaCode_of_degree_lt W (hPinj.comp Subtype.val_injective)
      hG' (by omega) (by rw [hcard_int]; omega)
  have hduals : Module.finrank F (ellipticGoppaCode W (P ∘ Subtype.val)
      (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))) hGsub_coeff) +
      Module.finrank F (TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀) =
      Fintype.card ι - 1 := by
    rw [hpunct, ← hcard]
    convert Submodule.finrank_add_finrank_euclideanDual _
  have hdualg : Module.finrank F (ellipticGoppaCode W (P ∘ Subtype.val) G hG') +
      Module.finrank F (TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀) =
      Fintype.card ι - 1 := by
    rw [hshort, ← hcard]
    convert Submodule.finrank_add_finrank_euclideanDual _
  intro heq
  have hfr : Module.finrank F
      (TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀) =
      Module.finrank F
        (TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀) := by
    rw [heq]
  omega

/-- **`[CMP17]` ECP failure when puncturing instead of shortening `C_L(D, G)^⊥`
(`Attack.tex:402`)**: for any `t ≥ 1` with `t + 3 ≤ deg G` and `deg G + 3 ≤ n`, using
`punctureAt C_L(D, G)^⊥ i₀` in `A = (B ★ C_dual)^⊥` produces `A = C_L(D', t • P_{i₀})` of
dimension `t`, violating `t < dim A` in `Submodule.IsErrorCorrectingPair`. -/
theorem errata_ecp_punctureAt_not_isErrorCorrectingPair {F ι : Type*} [Field F] [PerfectField F]
    [Fintype ι] [DecidableEq ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (t : ℕ) (ht1 : 1 ≤ t)
    (hsub : (t : ℤ) + 3 ≤ TauCeti.Divisor.degree G)
    (hhigh : TauCeti.Divisor.degree G + 3 ≤ (Fintype.card ι : ℤ)) :
    let C' := TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀
    let B := pFiltrationV W P hPinj G hG i₀ (-((t : ℤ) + 1))
    let A_punct := (Submodule.schurProduct B
      (TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀)).euclideanDual
    Module.finrank F A_punct = t ∧ ¬ Submodule.IsErrorCorrectingPair C' A_punct B t := by
  classical
  intro C' B A_punct
  have hPinj' : Function.Injective (ellipticPlace W ∘ P ∘ Subtype.val : ({i₀}ᶜ : Set ι) → _) :=
    (ellipticPlace_injective W).comp (hPinj.comp Subtype.val_injective)
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₀} x),
      Fintype.card_subtype_compl]
    simp
  have hpos_ι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_int : (Fintype.card ({i₀}ᶜ : Set ι) : ℤ) = (Fintype.card ι : ℤ) - 1 := by
    rw [hcard]
    omega
  have hGsub_coeff : ∀ j : ({i₀}ᶜ : Set ι),
      (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))).coeff (ellipticPlace W (P j.1)) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_sub, hG j.1,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hPinj.ne j.2)), sub_zero]
  have hpunct : TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual i₀ =
      (ellipticGoppaCode W (P ∘ Subtype.val) (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
        hGsub_coeff).euclideanDual := by
    rw [ellipticGoppaCode_def, ellipticGoppaCode_def]
    exact TauCeti.Divisor.punctureAt_euclideanDual_goppaEvalCode
      ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i)) hG i₀
      hGsub_coeff
  have hA_eq : A_punct = pFiltrationU W P hPinj i₀ t := by
    dsimp only [A_punct]
    rw [hpunct, ← Submodule.schurConductor_eq_dual_schurProduct_dual]
    dsimp only [B]
    rw [pFiltrationV_def, ellipticGoppaCode_def, ellipticGoppaCode_def,
      pFiltrationU_def, ellipticGoppaCode_def]
    have hAdeg : 2 * (TauCeti.genus F W.toAffine.FunctionField : ℤ) ≤
        TauCeti.Divisor.degree (G + (-((t : ℤ) + 1)) •
          WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
      rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
        TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, W.toAffine.genus_functionField]
      omega
    have hBdeg : TauCeti.Divisor.degree (G - WeilDivisor.ofPoint (ellipticPlace W (P i₀))) + 3 ≤
        Fintype.card ({i₀}ᶜ : Set ι) := by
      rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree,
        hcard_int]
      omega
    have hcond := TauCeti.Divisor.schurConductor_goppaEvalCode_eq W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField hPinj'
      (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
      (avoidingTailSupport W P hPinj hG i₀ (-((t : ℤ) + 1))) hGsub_coeff hAdeg hBdeg
    refine hcond.trans (TauCeti.Divisor.goppaEvalCode_congr _ ?_ _ _)
    rw [neg_smul, add_smul, one_smul]
    abel
  have hdim_U : (Module.finrank F (pFiltrationU W P hPinj i₀ t) : ℤ) = t := by
    rw [pFiltrationU_def]
    have hd : TauCeti.Divisor.degree ((t : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) =
        t := by
      rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
      ring
    exact (intCast_finrank_ellipticGoppaCode_of_degree_lt W (hPinj.comp Subtype.val_injective)
      (avoidingTailSupport_zero W P hPinj i₀ t) (by rw [hd]; omega)
      (by rw [hd, hcard_int]; omega)).trans hd
  have hfin_eq : Module.finrank F A_punct = t := by
    rw [hA_eq]
    omega
  refine ⟨hfin_eq, fun hecp ↦ ?_⟩
  have hlt := hecp.lt_finrank_left
  omega

/-- Concrete witness on `y² = x³ + 1 / ZMod 7` (`n = 11`, `G = 4 • P_∞`, `t = 1`) satisfying
`errata_ecp_punctureAt_ne_shortenAt`, `errata_ecp_punctureAt_not_isErrorCorrectingPair`, and
`isErrorCorrectingPair_shortenAt_euclideanDual`. -/
theorem errata_ecp_punctureAt_witness :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 1⟩
    ∃ (hE : W.IsElliptic) (P : Fin 11 → W.toAffine.Point) (hPinj : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 7) W.toAffine.FunctionField)
      (hG : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0),
      let _ := hE
      0 ≤ G ∧
      4 ≤ TauCeti.Divisor.degree G ∧
      TauCeti.Divisor.degree G + 3 ≤ 11 ∧
      TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual 0 ≠
        TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual 0 ∧
      ¬ Submodule.IsErrorCorrectingPair
          (TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual 0)
          ((Submodule.schurProduct (pFiltrationV W P hPinj G hG 0 (-2))
            (TauCeti.punctureAt (ellipticGoppaCode W P G hG).euclideanDual 0)).euclideanDual)
          (pFiltrationV W P hPinj G hG 0 (-2)) 1 ∧
      Submodule.IsErrorCorrectingPair
          (TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual 0)
          ((Submodule.schurProduct (pFiltrationV W P hPinj G hG 0 (-2))
            (TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual 0)).euclideanDual)
          (pFiltrationV W P hPinj G hG 0 (-2)) 1 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 1⟩
  have hE : W.IsElliptic := propViCurve_isElliptic
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_filt W propViCoords propViCurve_nonsingular
    propViCoords_spec.2
  let G : TauCeti.Divisor (ZMod 7) W.toAffine.FunctionField :=
    (4 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hG : ∀ j, G.coeff (ellipticPlace W (P j)) = 0 := fun j ↦
    zsmul_ofPoint_coeff_zero_filt W
      ((ellipticPlace_injective W).ne (hP_eq j ▸ Point.some_ne_zero _)) 4
  have hdeg : TauCeti.Divisor.degree G = 4 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hGeff : 0 ≤ G := smul_nonneg (by norm_num) (WeilDivisor.ofPoint_nonneg _)
  refine ⟨hE, P, hPinj, G, hG, hGeff, by omega, by omega, ?_, ?_, ?_⟩
  · exact errata_ecp_punctureAt_ne_shortenAt W P hPinj hG 0 (by omega)
      (by rw [Fintype.card_fin]; omega)
  · exact (errata_ecp_punctureAt_not_isErrorCorrectingPair W P hPinj hG 0 1 le_rfl
      (by omega) (by rw [Fintype.card_fin]; omega)).2
  · exact isErrorCorrectingPair_shortenAt_euclideanDual W P hPinj hG 0 1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; omega)

end ECPErratum

/-! ### 3. Discrepancies in `th:my_attack_D` (`Attack.tex:820` & `Attack.tex:572`) -/

section AttackDErrata

private def attackDF11Coords : Fin 11 → ZMod 11 × ZMod 11
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (10, 0)
  | 3 => (4, 4)
  | 4 => (4, 7)
  | 5 => (6, 1)
  | 6 => (6, 10)
  | 7 => (8, 3)
  | 8 => (8, 8)
  | 9 => (9, 4)
  | 10 => (9, 7)

private lemma attackDF11Coords_spec :
    (∀ i : Fin 11, (attackDF11Coords i).2 ^ 2 = (attackDF11Coords i).1 ^ 3 + (-1 : ZMod 11) *
      (attackDF11Coords i).1 ∧
      (-(3 * (attackDF11Coords i).1 ^ 2 + (-1 : ZMod 11)) ≠ 0 ∨
        2 * (attackDF11Coords i).2 ≠ 0)) ∧
    (∀ x y : ZMod 11, y ^ 2 = x ^ 3 + (-1 : ZMod 11) * x →
      ∃ i : Fin 11, attackDF11Coords i = (x, y)) ∧
    (∀ i j : Fin 11, attackDF11Coords i = attackDF11Coords j → i = j) ∧
    (∀ x y : ZMod 11, y ^ 2 = x ^ 3 + (-1 : ZMod 11) * x → y = -y →
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 10 ∧ y = 0)) :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma attackDF11Curve_Δ :
    (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve (ZMod 11)).Δ = 9 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma zmod11_nine_ne_zero : (9 : ZMod 11) ≠ 0 := by decide

private lemma zmod11_three_ne_zero : ((3 : ℕ) : ZMod 11) ≠ 0 := by decide

private lemma attackDF11Curve_isElliptic :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve (ZMod 11)).IsElliptic := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [WeierstrassCurve.isElliptic_iff, attackDF11Curve_Δ]
  exact isUnit_iff_ne_zero.mpr zmod11_nine_ne_zero

/-- **`th:my_attack_D` probability bound counterexample (`Attack.tex:820`)**:
`Attack.tex:820` prints `≤ 1 - 66 / ((N - 1)(N - 2))` instead of `≤ 66 / ((N - 1)(N - 2))` in the
regime `5 ≤ deg(G) ≤ n/2 - 1` (which forces `12 ≤ n ≤ N`). On `W : y² = x³ - x / ZMod 11`,
`N = 12` (`12 ≤ N`), `N₂ = 4`, and `N₃ = 3`, so both the actual displayed middle term
`((N₂ - 1)(N₂ - 2) + 3 N₂(N₂ - 1) + 3(N₃ - 1)) / ((N - 1)(N - 2)) = 48 / 110` and the bound
`66 / ((N - 1)(N - 2)) = 66 / 110` strictly exceed `1 - 66 / ((N - 1)(N - 2)) = 44 / 110`. -/
theorem errata_attackD_spurious_one_sub :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 11) := ⟨0, 0, 0, -1, 0⟩
    ∃ hE : W.IsElliptic,
      let _ := hE
      let N : ℚ := Nat.card W.toAffine.Point
      let N₂ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
      let N₃ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 3)
      12 ≤ Nat.card W.toAffine.Point ∧
        N = 12 ∧ N₂ = 4 ∧ N₃ = 3 ∧
        1 - (66 : ℚ) / ((N - 1) * (N - 2)) <
          ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) / ((N - 1) * (N - 2)) ∧
        1 - (66 : ℚ) / ((N - 1) * (N - 2)) < (66 : ℚ) / ((N - 1) * (N - 2)) := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 11) := ⟨0, 0, 0, -1, 0⟩
  have hE : W.IsElliptic := attackDF11Curve_isElliptic
  have hns : ∀ i : Fin 11,
      W.toAffine.Nonsingular (attackDF11Coords i).1 (attackDF11Coords i).2 := by
    intro i
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    obtain ⟨heq, hderiv⟩ := attackDF11Coords_spec.1 i
    refine ⟨by simpa [W] using heq, ?_⟩
    rcases hderiv with hdx | hdy
    · exact Or.inl (by simpa [W] using hdx)
    · exact Or.inr (by simpa [W] using hdy)
  obtain ⟨P, hPinj, hP_eq⟩ := mk_affine_point_family_filt W attackDF11Coords hns
    attackDF11Coords_spec.2.2.1
  have hN : Nat.card W.toAffine.Point = 12 := by
    refine natCard_eq_succ_of_fin_errata P
      (fun i ↦ by rw [hP_eq i]; exact Point.some_ne_zero _) hPinj ?_
    rintro (_ | ⟨x, y, hnsxy⟩) hne
    · exact absurd rfl hne
    · have heq := (W.toAffine.equation_iff x y).mp hnsxy.1
      have heq' : y ^ 2 = x ^ 3 + (-1 : ZMod 11) * x := by simpa [W] using heq
      obtain ⟨i, hi⟩ := attackDF11Coords_spec.2.1 x y heq'
      refine ⟨i, ?_⟩
      rw [hP_eq i]
      exact (Point.some.injEq ..).mpr ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  have hneg_zero : ∀ {x : ZMod 11} (hnsx : W.toAffine.Nonsingular x 0),
      -(Point.some x 0 hnsx) = Point.some x 0 hnsx := fun {x} hnsx ↦ by
    rw [Point.neg_some]
    refine (Point.some.injEq ..).mpr ⟨rfl, ?_⟩
    rw [WeierstrassCurve.Affine.negY]
    simp [W]
  have htor2_of_y0 : ∀ {x : ZMod 11} (hnsx : W.toAffine.Nonsingular x 0),
      Point.some x 0 hnsx ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := fun {x} hnsx ↦ by
    refine (Submodule.mem_torsionBy_iff (2 : ℤ) _).mpr ?_
    rw [two_zsmul]
    nth_rw 2 [← hneg_zero hnsx]
    exact add_neg_cancel _
  have hP0_tor : P 0 ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := by
    rw [hP_eq 0]; exact htor2_of_y0 (hns 0)
  have hP1_tor : P 1 ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := by
    rw [hP_eq 1]; exact htor2_of_y0 (hns 1)
  have hP2_tor : P 2 ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := by
    rw [hP_eq 2]; exact htor2_of_y0 (hns 2)
  let g2 : Fin 4 → AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
    | 0 => 0
    | 1 => ⟨P 0, hP0_tor⟩
    | 2 => ⟨P 1, hP1_tor⟩
    | 3 => ⟨P 2, hP2_tor⟩
  have hg2_bij : Function.Bijective g2 := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
    · have hval : (g2 a : W.toAffine.Point) = (g2 b : W.toAffine.Point) :=
        congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> dsimp only [g2] at hval <;>
        first
        | rfl
        | exact absurd hval (by rw [hP_eq]; exact (Point.some_ne_zero _).symm)
        | exact absurd hval (by rw [hP_eq]; exact Point.some_ne_zero _)
        | exact absurd (hPinj hval) (by decide)
    · have h2 : (2 : ℤ) • Q = 0 := (Submodule.mem_torsionBy_iff _ _).mp hQ
      rw [two_zsmul, add_eq_zero_iff_eq_neg] at h2
      rcases Q with _ | ⟨x, y, hnsxy⟩
      · exact ⟨0, rfl⟩
      · rw [Point.neg_some] at h2
        injection h2 with _ hy
        rw [WeierstrassCurve.Affine.negY] at hy
        simp only [W, zero_mul, sub_zero] at hy
        have heq := (W.toAffine.equation_iff x y).mp hnsxy.1
        have heq' : y ^ 2 = x ^ 3 + (-1 : ZMod 11) * x := by simpa [W] using heq
        rcases attackDF11Coords_spec.2.2.2 x y heq' hy with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨1, Subtype.ext ?_⟩
          dsimp only [g2]; rw [hP_eq 0]; rfl
        · refine ⟨2, Subtype.ext ?_⟩
          dsimp only [g2]; rw [hP_eq 1]; rfl
        · refine ⟨3, Subtype.ext ?_⟩
          dsimp only [g2]; rw [hP_eq 2]; rfl
  have hN2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective g2 hg2_bij), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hdvd12 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ∣ 12 :=
    hN ▸ Dvd.intro_left _ (AddSubgroup.index_mul_card _)
  have hdvd9 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ∣ 3 ^ 2 :=
    WeierstrassCurve.natCard_torsionBy_dvd_sq W 3 zmod11_three_ne_zero
  have hdvd3 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ∣ 3 :=
    Nat.dvd_gcd hdvd12 hdvd9
  have hfinW : Finite W.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [hN]; norm_num)
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Q₃, hQ₃⟩ := exists_prime_addOrderOf_dvd_card (G := W.toAffine.Point) 3
    (by rw [← Nat.card_eq_fintype_card, hN]; decide)
  have hQ₃_tor : Q₃ ∈ AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ) := by
    refine (Submodule.mem_torsionBy_iff (3 : ℤ) Q₃).mpr ?_
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, ← hQ₃, addOrderOf_nsmul_eq_zero]
  have hQ₃_ne : (⟨Q₃, hQ₃_tor⟩ : AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ≠ 0 :=
    fun h ↦ by
      have h0 : Q₃ = 0 := congrArg Subtype.val h
      rw [h0, addOrderOf_zero] at hQ₃
      norm_num at hQ₃
  have hgt1 : 1 < Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) := by
    by_contra hle
    have hsub : Subsingleton (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hQ₃_ne (Subsingleton.elim _ 0)
  have hN3 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3
    · omega
    · exact h3
  have hNq : (Nat.card W.toAffine.Point : ℚ) = 12 := by exact_mod_cast hN
  have hN2q : (Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) : ℚ) = 4 := by
    exact_mod_cast hN2
  have hN3q : (Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) : ℚ) = 3 := by
    exact_mod_cast hN3
  refine ⟨hE, by rw [hN], hNq, hN2q, hN3q, ?_, ?_⟩
  · rw [hNq, hN2q, hN3q]
    norm_num
  · rw [hNq]
    norm_num

private lemma charThreeCurve_Δ :
    (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).Δ = 2 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_22_eq :
    (2 : ZMod 3) ^ 2 + 0 * 2 * 2 + 0 * 2 = 2 ^ 3 + 1 * 2 ^ 2 + 0 * 2 + 1 := by decide

private lemma zmod3_22_dy : (2 * (2 : ZMod 3) + 0 * 2 + 0) ≠ 0 := by decide

private lemma zmod3_negY_2_2 : -(0 * (2 : ZMod 3)) - 0 - 2 = 1 := by decide

private lemma zmod3_slope_num : 3 * (2 : ZMod 3) ^ 2 + 2 * 1 * 2 + 0 - 0 * 1 = 1 := by decide

private lemma zmod3_slope_den : 2 * (1 : ZMod 3) + 0 * 2 + 0 = 2 := by decide

private lemma zmod3_slope0_num : 3 * (2 : ZMod 3) ^ 2 + (0 : ZMod 3) = 0 := by decide

private lemma zmod3_slope0_den : 2 * (1 : ZMod 3) = 2 := by decide

private lemma zmod3_deriv_2_ne_zero : -(2 * (2 : ZMod 3)) + -(3 * 2 ^ 2) ≠ 0 := by decide

private lemma charThreeCurve_isElliptic :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).IsElliptic := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [WeierstrassCurve.isElliptic_iff, charThreeCurve_Δ]
  exact isUnit_iff_ne_zero.mpr zmod3_two_ne_zero

/-- **`Attack.tex:572` characteristic-3 tangent slope omission**:
`Attack.tex:572` writes `γ = (3 α² + a₄) / (2 β')` for `char ≥ 3`, omitting the `+ 2 a₂ α` term
needed when `char(F) = 3` and `a₂ ≠ 0`. On `y² = x³ + x² + 1 / ZMod 3` at `P = (2, 2)`
(`-P = (2, 1)`), the omitted formula returns `0 ≠ 2 = tangentSlope W 2 1` and fails second-order
Taylor vanishing `(X - 2)² ∣ A₂(X)² - (X³ + X² + 1)`. -/
theorem errata_charThree_tangentSlope_ne :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 0, 1⟩
    ∃ (hE : W.IsElliptic) (hns : W.toAffine.Nonsingular 2 2),
      W.toAffine.negY 2 2 = 1 ∧
      tangentSlope W 2 1 ≠ (3 * (2 : ZMod 3) ^ 2 + W.a₄) / (2 * 1) ∧
      ¬ (Polynomial.X - Polynomial.C (2 : ZMod 3)) ^ 2 ∣
        ((Polynomial.C (-(1 : ZMod 3)) -
            Polynomial.C ((3 * (2 : ZMod 3) ^ 2 + W.a₄) / (2 * 1)) *
              (Polynomial.X - Polynomial.C 2)) ^ 2 -
          (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
            Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 0, 1⟩
  have hE : W.IsElliptic := charThreeCurve_isElliptic
  have hns : W.toAffine.Nonsingular 2 2 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    exact ⟨by simpa [W] using zmod3_22_eq, Or.inr (by simpa [W] using zmod3_22_dy)⟩
  have hneg : W.toAffine.negY 2 2 = 1 := by
    rw [WeierstrassCurve.Affine.negY]
    simpa [W] using zmod3_negY_2_2
  have hne : tangentSlope W 2 1 ≠ (3 * (2 : ZMod 3) ^ 2 + W.a₄) / (2 * 1) := by
    rw [tangentSlope_def]
    dsimp only [W]
    rw [zmod3_slope_num, zmod3_slope_den, zmod3_slope0_num, zmod3_slope0_den, zero_div]
    intro h
    rw [div_eq_iff zmod3_two_ne_zero, zero_mul] at h
    exact zmod3_one_ne_zero h
  refine ⟨hE, hns, hneg, hne, fun hdvd ↦ ?_⟩
  have h0 : (3 * (2 : ZMod 3) ^ 2 + W.a₄) / (2 * 1) = 0 := by
    dsimp only [W]
    rw [zmod3_slope0_num, zero_div]
  rw [h0] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hderiv := congrArg (fun p : (ZMod 3)[X] ↦ (Polynomial.derivative p).eval 2) hq
  simp only [map_one, map_zero, zero_mul, sub_zero, map_neg, Polynomial.derivative_sub,
    Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X] at hderiv
  exact zmod3_deriv_2_ne_zero (by simpa [W] using hderiv)

end AttackDErrata

end Papers.arxiv_2609_17732

end
