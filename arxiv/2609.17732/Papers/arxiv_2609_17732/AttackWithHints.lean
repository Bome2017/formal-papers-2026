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

public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.FiltrationAndShkuratov
public import Papers.arxiv_2609_17732.RiemannRochBases
public import Papers.arxiv_2609_17732.RiemannRochSingle

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Structural Attack with Known Points (`arXiv:2609.17732v1`, §3.3 `D` recovery)

Formalization of the first half of §3.3 (`sec:our_attack`):
* Short-Weierstrass fibre quadratic (`eq:eq_probability`, `eq:quadratic_fibre`,
  `eq:eq_probability_2`), roots `d = 0` (`-P₁`) and `λ = 0` (`d = γ² - 3α`, `[2]P₁`).
* `U₂` basis normalization (`eq:f_2_system`, `eq:f2_basis`), three-hint candidate intersection, and
  unique recovery of `D` (`th:my_attack_D`, `alg:attack`).
* Three-case failure counting bound and repaired probability upper bound
  `≤ ((N₂ - 1)(N₂ - 2) + 3 N₂(N₂ - 1) + 3(N₃ - 1)) / ((N - 1)(N - 2)) ≤ 66 / ((N - 1)(N - 2))`
  (`th:my_attack_D`), plus the ramification expectation `expected_ramified_positions_eq`
  (`rem:ramification`).

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine

/-! ### 1. Short-Weierstrass quadratic fibre equation (`eq:quadratic_fibre`) -/

section FibreQuadratic

variable {F : Type*} [Field F]

/-- On a short Weierstrass curve (`a₁ = a₂ = a₃ = 0`, `char ≠ 2`) with `P₁ = (α, β)` (`β ≠ 0`),
every affine solution `(x, y)` to `f₂^(P₁)(x, y) = λ` with `d = x - α ≠ 0` satisfies
`y = λ d² + γ d - β` and is a root of `fibreQuadraticPoly α (-β) γ λ`. -/
theorem shortWeierstrass_fibre_identity [DecidableEq F] (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {α β : F} (hP₁ : W.toAffine.Equation α β) (hβ : β ≠ 0)
    {x y : F} (hxy : W.toAffine.Equation x y) (hx : x ≠ α) :
    let γ := tangentSlope W α (-β)
    let d := x - α
    let lam := rrDoublePoleEval W α β x y
    y = lam * d ^ 2 + γ * d - β ∧ (fibreQuadraticPoly α (-β) γ lam).eval d = 0 := by
  intro γ d lam
  have hneg : W.toAffine.negY α β = -β := negY_of_shortWeierstrass W ha₁ ha₃ α β
  have hnot2 : W.toAffine.negY α β ≠ β := by
    rw [hneg]
    intro h
    have hsum : 2 * β = 0 := by linear_combination -h
    exact hβ ((mul_eq_zero.mp hsum).resolve_left h2)
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hx
  have hy_eq : y = lam * d ^ 2 + γ * d - β := by
    dsimp only [lam, d, γ]
    rw [rrDoublePoleEval_of_not_twoTorsion W x y hnot2, hneg]
    field_simp [hd0]
    ring
  have hγ : 2 * (-β) * γ = 3 * α ^ 2 + W.a₄ := by
    dsimp only [γ]
    rw [tangentSlope_of_shortWeierstrass W ha₁ ha₂ ha₃]
    have hden : 2 * (-β) ≠ 0 := mul_ne_zero h2 (neg_ne_zero.mpr hβ)
    field_simp [hden]
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃] at hP₁ hxy
  have hP1' : β ^ 2 = α ^ 3 + W.a₄ * α + W.a₆ := by linear_combination hP₁
  have hxy' : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by linear_combination hxy
  have hx_eq : x = α + d := by dsimp only [d]; ring
  rw [hy_eq, hx_eq] at hxy'
  have hmul : d ^ 2 * (fibreQuadraticPoly α (-β) γ lam).eval d = 0 := by
    rw [fibreQuadraticPoly_eval]
    linear_combination hxy' - hP1' - d * hγ
  exact ⟨hy_eq, (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hd0)⟩

/-- Conversely, every root `d` of `fibreQuadraticPoly α (-β) γ λ` yields a curve point
`(α + d, λ d² + γ d - β)` on `W`, with `rrDoublePoleEval = λ` whenever `d ≠ 0`. -/
theorem equation_of_fibreQuadraticPoly_eval_eq_zero [DecidableEq F] (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {α β : F} (hP₁ : W.toAffine.Equation α β) (hβ : β ≠ 0) (lam d : F)
    (hroot : (fibreQuadraticPoly α (-β) (tangentSlope W α (-β)) lam).eval d = 0) :
    let γ := tangentSlope W α (-β)
    let x := α + d
    let y := lam * d ^ 2 + γ * d - β
    W.toAffine.Equation x y ∧ (d ≠ 0 → rrDoublePoleEval W α β x y = lam) := by
  intro γ x y
  have hneg : W.toAffine.negY α β = -β := negY_of_shortWeierstrass W ha₁ ha₃ α β
  have hnot2 : W.toAffine.negY α β ≠ β := by
    rw [hneg]
    intro h
    have hsum : 2 * β = 0 := by linear_combination -h
    exact hβ ((mul_eq_zero.mp hsum).resolve_left h2)
  have hγ : 2 * (-β) * γ = 3 * α ^ 2 + W.a₄ := by
    dsimp only [γ]
    rw [tangentSlope_of_shortWeierstrass W ha₁ ha₂ ha₃]
    have hden : 2 * (-β) ≠ 0 := mul_ne_zero h2 (neg_ne_zero.mpr hβ)
    field_simp [hden]
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃] at hP₁
  have hP1' : β ^ 2 = α ^ 3 + W.a₄ * α + W.a₆ := by linear_combination hP₁
  rw [fibreQuadraticPoly_eval] at hroot
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃]
    dsimp only [x, y]
    linear_combination d ^ 2 * hroot + d * hγ + hP1'
  · intro hd0
    rw [rrDoublePoleEval_of_not_twoTorsion W x y hnot2, hneg]
    have hxa : x - α = d := by dsimp only [x]; ring
    rw [hxa]
    dsimp only [y]
    field_simp [hd0]
    ring

/-- The fibre quadratic has root `d = 0` iff `λ = c₂ = f₂^(P₁)(-P₁)`. -/
theorem fibreQuadraticPoly_eval_zero_iff (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {α β : F} (hβ : β ≠ 0) (lam : F) :
    (fibreQuadraticPoly α (-β) (tangentSlope W α (-β)) lam).eval 0 = 0 ↔
      lam = taylorExpandSeq W α (-β) 2 := by
  have hden : 2 * (-β) ≠ 0 := mul_ne_zero h2 (neg_ne_zero.mpr hβ)
  have hc2 : taylorExpandSeq W α (-β) 2 = (3 * α - tangentSlope W α (-β) ^ 2) / (2 * (-β)) := by
    rw [taylorExpandSeq_of_shortWeierstrass W ha₁ ha₂ ha₃ _ _ le_rfl]
    have hico : Finset.Ico 1 2 = {1} := by decide
    simp [hico, taylorExpandSeq_one, sq]
  have hc2' : 2 * (-β) * taylorExpandSeq W α (-β) 2 = 3 * α - tangentSlope W α (-β) ^ 2 := by
    rw [hc2, mul_div_cancel₀ _ hden]
  rw [fibreQuadraticPoly_eval]
  have hev : lam ^ 2 * 0 ^ 2 + (2 * lam * tangentSlope W α (-β) - 1) * 0 +
      (2 * lam * (-β) + tangentSlope W α (-β) ^ 2 - 3 * α) =
      2 * (-β) * lam + tangentSlope W α (-β) ^ 2 - 3 * α := by ring
  rw [hev]
  constructor
  · intro h
    rw [hc2, eq_div_iff hden]
    linear_combination h
  · intro h
    rw [h, hc2']
    ring

/-- When `λ = 0`, `fibreQuadraticPoly` reduces to `-d + (γ² - 3α)` with unique root `d = γ² - 3α`,
giving `x([2]P₁) = α + (γ² - 3α) = γ² - 2α`. -/
theorem fibreQuadraticPoly_eval_zero_lam (α β' γ d : F) :
    (fibreQuadraticPoly α β' γ 0).eval d = 0 ↔ d = γ ^ 2 - 3 * α := by
  rw [fibreQuadraticPoly_eval]
  have hev : (0 : F) ^ 2 * d ^ 2 + (2 * 0 * γ - 1) * d + (2 * 0 * β' + γ ^ 2 - 3 * α) =
      (γ ^ 2 - 3 * α) - d := by ring
  rw [hev, sub_eq_zero, eq_comm]

/-- On a short Weierstrass curve (`a₁ = a₂ = a₃ = 0`, `char ≠ 2`), for `P₁ = (α, β)` with `β ≠ 0`,
`x([2]P₁) = α + (γ² - 3α)` where `γ = tangentSlope W α (-β)`. -/
theorem two_zsmul_xCoord_eq_add_fibreRoot [DecidableEq F] (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {α β : F} (hns : W.toAffine.Nonsingular α β) (hβ : β ≠ 0) :
    let P₁ : W.toAffine.Point := .some α β hns
    ((2 : ℤ) • P₁).xCoord = α + (tangentSlope W α (-β) ^ 2 - 3 * α) := by
  intro P₁
  have hneg : W.toAffine.negY α β = -β := negY_of_shortWeierstrass W ha₁ ha₃ α β
  have hy : β ≠ W.toAffine.negY α β := by
    rw [hneg]
    intro h
    have hsum : 2 * β = 0 := by linear_combination h
    exact hβ ((mul_eq_zero.mp hsum).resolve_left h2)
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hy
  have h2P : (2 : ℤ) • P₁ = P₁ + P₁ := two_zsmul P₁
  rw [h2P]
  dsimp only [P₁]
  rw [hadd, WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hneg,
    tangentSlope_of_shortWeierstrass W ha₁ ha₂ ha₃, ha₁, ha₂]
  have hden1 : β - -β = 2 * β := by ring
  have hden2 : 2 * (-β) = -(2 * β) := by ring
  rw [hden1, hden2]
  have h2β : 2 * β ≠ 0 := mul_ne_zero h2 hβ
  field_simp [h2β]
  ring

/-- `2`-torsion case (`eq:eq_probability_2`, L678–683): when `-P₁ = P₁`,
`f₂^(P₁)(x, y) = f₂^(P₁)(x₂, y₂)` holds iff `x = x₂` (hence `(x, y) = ±(x₂, y₂)`). -/
theorem twoTorsion_fibre_eq_iff [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h2 : W.toAffine.negY α β = β) (x₁ y₁ x₂ y₂ : F) :
    rrDoublePoleEval W α β x₁ y₁ = rrDoublePoleEval W α β x₂ y₂ ↔ x₁ = x₂ := by
  rw [rrDoublePoleEval_of_twoTorsion W x₁ y₁ h2, rrDoublePoleEval_of_twoTorsion W x₂ y₂ h2,
    one_div, one_div, inv_inj, sub_left_inj]

end FibreQuadratic

/-! ### 2. `U₂` basis normalization and three-hint recovery (`eq:f_2_system`, `th:my_attack_D`) -/

section HintsRecovery

variable {F ι : Type*} [Field F]

/-- Evaluation at `P|_{{i₀}ᶜ}` on `L(2 P_{i₀})` is injective whenever `4 ≤ |ι|`. -/
theorem goppaEvalLinearMap_U2_injective [Fintype ι] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι) (hn : 4 ≤ Fintype.card ι) :
    Function.Injective
      (TauCeti.Divisor.goppaEvalLinearMap
        (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
        (avoidingTailSupport_zero W P hPinj i₀ 2)) := by
  classical
  have hcard : Nat.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₀} x),
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  refine TauCeti.Divisor.goppaEvalLinearMap_injective_of_degree_lt W.toAffine.isFunctionField
    ((ellipticPlace_injective W).comp (hPinj.comp Subtype.val_injective))
    (fun j ↦ ellipticPlace_degree W (P j.1)) _ ?_
  rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree,
    ← Nat.card_eq_fintype_card, hcard]
  omega

/-- Every vector `g ∈ U₂^(P_{i₀})` for affine `P_{i₀} = (α, β)` has the form
`j ↦ u * f₂^(P_{i₀})(P_j) + v`; moreover `g ∉ span {1}` iff `u ≠ 0`, and `(u, v)` is unique when
`4 ≤ |ι|`. -/
theorem mem_pFiltrationU_two_iff [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι) {α β : F}
    (hns : W.toAffine.Nonsingular α β) (hPi₀ : P i₀ = .some α β hns)
    (g : ({i₀}ᶜ : Set ι) → F) :
    g ∈ pFiltrationU W P hPinj i₀ 2 ↔
      ∃ u v : F, ∀ j : ({i₀}ᶜ : Set ι), g j = u * rrDoublePolePointEval W α β (P j.1) + v := by
  rw [mem_pFiltrationU_iff]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    have hf_span : f ∈ Submodule.span F (Set.range (singlePointBasisFamily W α β 2)) := by
      rw [span_singlePointBasisFamily W hns (by decide : 1 ≤ 2), Nat.cast_ofNat, ← hPi₀]
      exact hf
    rw [range_singlePointBasisFamily_eq W α β (by decide : 1 ≤ 2),
      show (Set.Icc 2 2 : Set ℕ) = {2} from by ext; simp] at hf_span
    have hset : (insert (1 : W.toAffine.FunctionField)
        (singlePointBasisFn W α β '' {2})) = {1, rrDoublePoleFn W α β} := by
      ext z
      simp [singlePointBasisFn_two]
    rw [hset, Submodule.mem_span_pair] at hf_span
    obtain ⟨v, u, huv⟩ := hf_span
    refine ⟨u, v, fun j ↦ ?_⟩
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply]
    have hQP : P j.1 ≠ .some α β hns := hPi₀ ▸ hPinj.ne j.2
    have hco : (⟨f, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
        (avoidingTailSupport_zero W P hPinj i₀ 2 j) hf⟩ :
          (ellipticPlace W (P j.1)).integers) =
        ⟨u • rrDoublePoleFn W α β + algebraMap F _ v,
          rrDoublePoleFn_linear_mem_integers W hns u v hQP⟩ := by
      apply Subtype.ext
      change f = u • rrDoublePoleFn W α β + algebraMap F _ v
      rw [← huv, Algebra.smul_def, mul_one, add_comm]
    rw [hco, evalAtRational_rrDoublePoleFn_linear_apply W hns u v hQP,
      evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval W hns hQP]
  · rintro ⟨u, v, hg⟩
    let f : W.toAffine.FunctionField := u • rrDoublePoleFn W α β + algebraMap F _ v
    have hf1 : (1 : W.toAffine.FunctionField) ∈
        TauCeti.riemannRochSpace
          ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) :=
      TauCeti.one_mem_riemannRochSpace_iff.mpr
        (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
    have hf2 : rrDoublePoleFn W α β ∈
        TauCeti.riemannRochSpace
          ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
      rw [hPi₀, ← singlePointBasisFn_two]
      exact singlePointBasisFn_mem_riemannRochSpace W hns (by decide) (by decide)
    have hf : f ∈ TauCeti.riemannRochSpace
        ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
      dsimp only [f]
      refine Submodule.add_mem _ (Submodule.smul_mem _ u hf2) ?_
      rw [← mul_one (algebraMap F _ v), ← Algebra.smul_def]
      exact Submodule.smul_mem _ v hf1
    refine ⟨⟨f, hf⟩, funext fun j ↦ ?_⟩
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply, hg j]
    have hQP : P j.1 ≠ .some α β hns := hPi₀ ▸ hPinj.ne j.2
    have hco : (⟨f, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
        (avoidingTailSupport_zero W P hPinj i₀ 2 j) hf⟩ :
          (ellipticPlace W (P j.1)).integers) =
        ⟨u • rrDoublePoleFn W α β + algebraMap F _ v,
          rrDoublePoleFn_linear_mem_integers W hns u v hQP⟩ := rfl
    rw [hco, evalAtRational_rrDoublePoleFn_linear_apply W hns u v hQP,
      evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval W hns hQP]

/-- A vector `g ∈ U₂^(P_{i₀})` outside `span {1}` admits a nonzero scaling `u ≠ 0` to
`f₂^(P_{i₀})`; inverting `a = u⁻¹`, `b = -u⁻¹ * v` gives `a * g + b = f₂^(P_{i₀})` on `{i₀}ᶜ`. -/
theorem exists_linear_normalization_of_notMem_span_one [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι)
    {α β : F} (hns : W.toAffine.Nonsingular α β) (hPi₀ : P i₀ = .some α β hns)
    {g : ({i₀}ᶜ : Set ι) → F} (hg : g ∈ pFiltrationU W P hPinj i₀ 2)
    (hconst : g ∉ Submodule.span F ({(1 : ({i₀}ᶜ : Set ι) → F)})) :
    ∃ a b : F, a ≠ 0 ∧
      ∀ j : ({i₀}ᶜ : Set ι), a * g j + b = rrDoublePolePointEval W α β (P j.1) := by
  obtain ⟨u, v, hguv⟩ := (mem_pFiltrationU_two_iff W P hPinj i₀ hns hPi₀ g).mp hg
  have hu : u ≠ 0 := by
    intro hu0
    apply hconst
    rw [Submodule.mem_span_singleton]
    refine ⟨v, funext fun j ↦ ?_⟩
    simp [hguv j, hu0]
  refine ⟨u⁻¹, -(u⁻¹ * v), inv_ne_zero hu, fun j ↦ ?_⟩
  rw [hguv j]
  field_simp [hu]
  ring

/-- Existence of a non-constant vector in `U₂^(P_{i₀})` whenever `4 ≤ |ι|`. -/
theorem exists_mem_pFiltrationU_two_notMem_span_one [Fintype ι] (W : WeierstrassCurve F)
    [W.IsElliptic] (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι)
    (hn : 4 ≤ Fintype.card ι) {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hPi₀ : P i₀ = .some α β hns) :
    ∃ g ∈ pFiltrationU W P hPinj i₀ 2,
      g ∉ Submodule.span F ({(1 : ({i₀}ᶜ : Set ι) → F)}) := by
  classical
  let g : ({i₀}ᶜ : Set ι) → F := fun j ↦ rrDoublePolePointEval W α β (P j.1)
  have hg : g ∈ pFiltrationU W P hPinj i₀ 2 :=
    (mem_pFiltrationU_two_iff W P hPinj i₀ hns hPi₀ g).mpr ⟨1, 0, fun j ↦ by simp [g]⟩
  refine ⟨g, hg, ?_⟩
  intro hspan
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨c, hc⟩ := hspan
  have hcf : algebraMap F W.toAffine.FunctionField c ∈
      TauCeti.riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
    rw [← mul_one (algebraMap F _ c), ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (TauCeti.one_mem_riemannRochSpace_iff.mpr
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num)))
  have h1 : c • (1 : ({i₀}ᶜ : Set ι) → F) =
      TauCeti.Divisor.goppaEvalLinearMap
        (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
        (avoidingTailSupport_zero W P hPinj i₀ 2) ⟨algebraMap F _ c, hcf⟩ := by
    ext j
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, TauCeti.Divisor.goppaEvalLinearMap_apply]
    have halg : (⟨algebraMap F W.toAffine.FunctionField c,
        TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
          (avoidingTailSupport_zero W P hPinj i₀ 2 j) hcf⟩ :
          (ellipticPlace W (P j.1)).integers) =
        algebraMap F (ellipticPlace W (P j.1)).integers c := rfl
    rw [halg, TauCeti.Place.evalAtRational_algebraMap]
  have hf2_mem : rrDoublePoleFn W α β ∈
      TauCeti.riemannRochSpace
        ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
    rw [hPi₀, ← singlePointBasisFn_two]
    exact singlePointBasisFn_mem_riemannRochSpace W hns (by decide) (by decide)
  have hg_eq : g =
      TauCeti.Divisor.goppaEvalLinearMap
        (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
        (avoidingTailSupport_zero W P hPinj i₀ 2) ⟨rrDoublePoleFn W α β, hf2_mem⟩ := by
    ext j
    have hQP : P j.1 ≠ .some α β hns := hPi₀ ▸ hPinj.ne j.2
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply]
    exact (evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval W hns hQP).symm
  have hinj := goppaEvalLinearMap_U2_injective W P hPinj i₀ hn
  have heq : algebraMap F W.toAffine.FunctionField c = rrDoublePoleFn W α β :=
    congrArg Subtype.val (hinj (h1.symm.trans (hc.trans hg_eq)))
  rw [← singlePointBasisFn_two] at heq
  have hord := congrArg (ellipticPlace W (.some α β hns)).ord heq
  rw [ellipticPlace_ord_singlePointBasisFn_self W hns le_rfl] at hord
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [map_zero] at heq
    exact singlePointBasisFn_ne_zero W heq.symm
  · rw [TauCeti.Place.ord_algebraMap] at hord
    norm_num at hord

/-- Uniqueness of the `2×2` linear normalization (`eq:f_2_system`, L597–617):
the system `a * g j₁ + b = f₂(P j₁)`, `a * g j₂ + b = f₂(P j₂)` for `g j = u * f₂(P j) + v`
(`u ≠ 0`) has a unique solution iff `f₂(P j₁) ≠ f₂(P j₂)`, iff `P j₁ + P j₂ ≠ [2] P_{i₀}`. -/
theorem unique_linear_normalization_iff [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι) {α β : F}
    (hns : W.toAffine.Nonsingular α β) (hPi₀ : P i₀ = .some α β hns)
    {u : F} (hu : u ≠ 0) (v : F) {j₁ j₂ : ({i₀}ᶜ : Set ι)} (hj : j₁ ≠ j₂) :
    let g1 := u * rrDoublePolePointEval W α β (P j₁.1) + v
    let g2 := u * rrDoublePolePointEval W α β (P j₂.1) + v
    (∃! p : F × F, p.1 * g1 + p.2 = rrDoublePolePointEval W α β (P j₁.1) ∧
        p.1 * g2 + p.2 = rrDoublePolePointEval W α β (P j₂.1)) ↔
      P j₁.1 + P j₂.1 ≠ (2 : ℤ) • P i₀ := by
  intro g1 g2
  have h1 : rrDoublePolePointEval W α β (P j₁.1) ≠ rrDoublePolePointEval W α β (P j₂.1) ↔
      P j₁.1 + P j₂.1 ≠ (2 : ℤ) • P i₀ := by
    have hP1 : P j₁.1 ≠ .some α β hns := hPi₀ ▸ hPinj.ne j₁.2
    have hP2 : P j₂.1 ≠ .some α β hns := hPi₀ ▸ hPinj.ne j₂.2
    have heq := rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0 hP1 hP2
    simp only [one_mul, add_zero] at heq
    have hne12 : P j₁.1 ≠ P j₂.1 := hPinj.ne (fun h ↦ hj (Subtype.ext h))
    rw [ne_eq, heq, not_or, rrInvolution_apply, hPi₀]
    constructor
    · rintro ⟨_, hτ⟩ hadd
      apply hτ
      exact eq_sub_iff_add_eq.mpr hadd
    · intro hadd
      refine ⟨hne12, fun hτ ↦ hadd (eq_sub_iff_add_eq.mp hτ)⟩
  have hdet : g1 ≠ g2 ↔
      rrDoublePolePointEval W α β (P j₁.1) ≠ rrDoublePolePointEval W α β (P j₂.1) := by
    dsimp only [g1, g2]
    constructor <;> intro h heq
    · apply h; rw [heq]
    · apply h
      have hmul : u * (rrDoublePolePointEval W α β (P j₁.1) -
          rrDoublePolePointEval W α β (P j₂.1)) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu)
  rw [← h1, ← hdet]
  constructor
  · rintro ⟨p, hp, huniq⟩ hg
    have hp' : (p.1 + 1, p.2 - g1) = p := by
      apply huniq (p.1 + 1, p.2 - g1)
      have hp2 : p.1 * g1 + p.2 = rrDoublePolePointEval W α β (P j₂.1) := by
        rw [hg]; exact hp.2
      refine ⟨by dsimp only; linear_combination hp.1, ?_⟩
      dsimp only
      rw [← hg]
      linear_combination hp2
    have h01 : (1 : F) = 0 := by
      have := congrArg Prod.fst hp'
      linear_combination this
    exact one_ne_zero h01
  · intro hg
    refine ⟨(u⁻¹, -(u⁻¹ * v)), ⟨?_, ?_⟩, fun q hq ↦ ?_⟩
    · dsimp only [g1]; field_simp [hu]; ring
    · dsimp only [g2]; field_simp [hu]; ring
    · have hq1 : q.1 * g1 + q.2 = rrDoublePolePointEval W α β (P j₁.1) := hq.1
      have hq2 : q.1 * g2 + q.2 = rrDoublePolePointEval W α β (P j₂.1) := hq.2
      have hg_sub : g1 - g2 = u * (rrDoublePolePointEval W α β (P j₁.1) -
          rrDoublePolePointEval W α β (P j₂.1)) := by
        dsimp only [g1, g2]; ring
      have hqu_mul : (q.1 * u - 1) * (rrDoublePolePointEval W α β (P j₁.1) -
          rrDoublePolePointEval W α β (P j₂.1)) = 0 := by
        linear_combination (hq1 - hq2) - q.1 * hg_sub
      have hqu1 : q.1 * u = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hqu_mul).resolve_right (sub_ne_zero.mpr (hdet.mp hg)))
      have hq1_val : q.1 = u⁻¹ := eq_inv_of_mul_eq_one_left hqu1
      have hq2_val : q.2 = -(u⁻¹ * v) := by
        have h1' : q.1 * g1 + q.2 = rrDoublePolePointEval W α β (P j₁.1) := hq.1
        rw [hq1_val] at h1'
        have h1_rhs : u⁻¹ * g1 + -(u⁻¹ * v) = rrDoublePolePointEval W α β (P j₁.1) := by
          dsimp only [g1]; field_simp [hu]; ring
        linear_combination h1' - h1_rhs
      exact Prod.ext hq1_val hq2_val

/-- Involution candidate set intersection (`th:my_attack_D`, L727–731): if `[2]P_j ≠ [2]P_l`,
then `{R, τ_{P_j}(R)} ∩ {R, τ_{P_l}(R)} = {R}` for every `R : W.toAffine.Point`. -/
theorem candidateFibreSet_inter_eq_singleton [DecidableEq F] (W : WeierstrassCurve F)
    {P₁ P₂ : W.toAffine.Point} (h2 : (2 : ℤ) • P₁ ≠ (2 : ℤ) • P₂) (R : W.toAffine.Point) :
    ({R, rrInvolution W P₁ R} : Set W.toAffine.Point) ∩ {R, rrInvolution W P₂ R} = {R} := by
  classical
  ext Q
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hQ1 | hQ1, hQ2 | hQ2⟩
    · exact hQ1
    · exact hQ1
    · exact hQ2
    · exfalso
      apply h2
      have hτ : rrInvolution W P₁ R = rrInvolution W P₂ R := hQ1.symm.trans hQ2
      rw [rrInvolution_apply, rrInvolution_apply] at hτ
      exact sub_left_inj.mp hτ
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- End-to-end deterministic recovery of the divisor `D` from `C_L(D, G)` (`5 ≤ deg G ≤ n/2 - 1`),
three distinct hint indices `(i₁, i₂, i₃)` satisfying the separation criterion, and any
non-constant vectors computed from `U₂^(P_{i_r})` via `pFiltration_recover_U2_V2`
(`th:my_attack_D`, `alg:attack`). -/
theorem recoverD_from_three_hints [PerfectField F] [Fintype ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hlow : 5 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 ≤ (Fintype.card ι : ℤ))
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {α₁ β₁ α₂ β₂ : F} (hns₁ : W.toAffine.Nonsingular α₁ β₁)
    (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hP₁ : P i₁ = .some α₁ β₁ hns₁) (hP₂ : P i₂ = .some α₂ β₂ hns₂)
    (hA₁ : P i₂ + P i₃ ≠ (2 : ℤ) • P i₁) (hA₂ : P i₁ + P i₃ ≠ (2 : ℤ) • P i₂)
    (hB : (2 : ℤ) • P i₁ ≠ (2 : ℤ) • P i₂) :
    let U₂ (i₀ : ι) := Submodule.schurConductor
      (Submodule.schurConductor (TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀)
        (Submodule.schurSquare (TauCeti.shortenAt (ellipticGoppaCode W P G hG) i₀)))
      (TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀)
    ∃ g₁ ∈ U₂ i₁, g₁ ∉ Submodule.span F ({(1 : ({i₁}ᶜ : Set ι) → F)}) ∧
      ∃ g₂ ∈ U₂ i₂, g₂ ∉ Submodule.span F ({(1 : ({i₂}ᶜ : Set ι) → F)}) ∧
        ∃! ab₁ : F × F, ab₁.1 * g₁ ⟨i₂, h12.symm⟩ + ab₁.2 =
            rrDoublePolePointEval W α₁ β₁ (P i₂) ∧
          ab₁.1 * g₁ ⟨i₃, h13.symm⟩ + ab₁.2 = rrDoublePolePointEval W α₁ β₁ (P i₃) ∧
          ∃! ab₂ : F × F, ab₂.1 * g₂ ⟨i₁, h12⟩ + ab₂.2 =
              rrDoublePolePointEval W α₂ β₂ (P i₁) ∧
            ab₂.1 * g₂ ⟨i₃, h23.symm⟩ + ab₂.2 = rrDoublePolePointEval W α₂ β₂ (P i₃) ∧
            ∀ (m : ι) (hm₁ : m ≠ i₁) (hm₂ : m ≠ i₂),
              {Q : W.toAffine.Point | Q ≠ P i₁ ∧
                rrDoublePolePointEval W α₁ β₁ Q = ab₁.1 * g₁ ⟨m, hm₁⟩ + ab₁.2} ∩
              {Q : W.toAffine.Point | Q ≠ P i₂ ∧
                rrDoublePolePointEval W α₂ β₂ Q = ab₂.1 * g₂ ⟨m, hm₂⟩ + ab₂.2} = {P m} := by
  intro U₂
  have hn : 4 ≤ Fintype.card ι := by
    have : (12 : ℤ) ≤ (Fintype.card ι : ℤ) := by omega
    omega
  have hU₁ : U₂ i₁ = pFiltrationU W P hPinj i₁ 2 :=
    (pFiltration_recover_U2_V2 W P hPinj hG i₁ hlow hhigh).2.1
  have hU₂ : U₂ i₂ = pFiltrationU W P hPinj i₂ 2 :=
    (pFiltration_recover_U2_V2 W P hPinj hG i₂ hlow hhigh).2.1
  obtain ⟨g₁, hg₁, hg₁c⟩ := exists_mem_pFiltrationU_two_notMem_span_one W P hPinj i₁ hn hns₁ hP₁
  obtain ⟨g₂, hg₂, hg₂c⟩ := exists_mem_pFiltrationU_two_notMem_span_one W P hPinj i₂ hn hns₂ hP₂
  obtain ⟨u₁, v₁, hg₁_eq⟩ := (mem_pFiltrationU_two_iff W P hPinj i₁ hns₁ hP₁ g₁).mp hg₁
  obtain ⟨u₂, v₂, hg₂_eq⟩ := (mem_pFiltrationU_two_iff W P hPinj i₂ hns₂ hP₂ g₂).mp hg₂
  have hu₁ : u₁ ≠ 0 := fun hu0 ↦ hg₁c (Submodule.mem_span_singleton.mpr
    ⟨v₁, funext fun j ↦ by simp [hg₁_eq j, hu0]⟩)
  have hu₂ : u₂ ≠ 0 := fun hu0 ↦ hg₂c (Submodule.mem_span_singleton.mpr
    ⟨v₂, funext fun j ↦ by simp [hg₂_eq j, hu0]⟩)
  have huniq₁ := (unique_linear_normalization_iff W P hPinj i₁ hns₁ hP₁ hu₁ v₁
    (j₁ := ⟨i₂, h12.symm⟩) (j₂ := ⟨i₃, h13.symm⟩)
    (by intro h; exact h23 (congrArg Subtype.val h))).mpr hA₁
  have huniq₂ := (unique_linear_normalization_iff W P hPinj i₂ hns₂ hP₂ hu₂ v₂
    (j₁ := ⟨i₁, h12⟩) (j₂ := ⟨i₃, h23.symm⟩)
    (by intro h; exact h13 (congrArg Subtype.val h))).mpr hA₂
  refine ⟨g₁, hU₁ ▸ hg₁, hg₁c, g₂, hU₂ ▸ hg₂, hg₂c, ?_⟩
  refine ⟨(u₁⁻¹, -(u₁⁻¹ * v₁)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hg₁_eq ⟨i₂, h12.symm⟩]; field_simp [hu₁]; ring
    · rw [hg₁_eq ⟨i₃, h13.symm⟩]; field_simp [hu₁]; ring
    · refine ⟨(u₂⁻¹, -(u₂⁻¹ * v₂)), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hg₂_eq ⟨i₁, h12⟩]; field_simp [hu₂]; ring
        · rw [hg₂_eq ⟨i₃, h23.symm⟩]; field_simp [hu₂]; ring
        · intro m hm₁ hm₂
          have hPm₁ : P m ≠ .some α₁ β₁ hns₁ := hP₁ ▸ hPinj.ne hm₁
          have hPm₂ : P m ≠ .some α₂ β₂ hns₂ := hP₂ ▸ hPinj.ne hm₂
          have heq₁ : u₁⁻¹ * g₁ ⟨m, hm₁⟩ + -(u₁⁻¹ * v₁) = rrDoublePolePointEval W α₁ β₁ (P m) := by
            rw [hg₁_eq ⟨m, hm₁⟩]; field_simp [hu₁]; ring
          have heq₂ : u₂⁻¹ * g₂ ⟨m, hm₂⟩ + -(u₂⁻¹ * v₂) = rrDoublePolePointEval W α₂ β₂ (P m) := by
            rw [hg₂_eq ⟨m, hm₂⟩]; field_simp [hu₂]; ring
          have hS₁ : {Q : W.toAffine.Point | Q ≠ P i₁ ∧
              rrDoublePolePointEval W α₁ β₁ Q = u₁⁻¹ * g₁ ⟨m, hm₁⟩ + -(u₁⁻¹ * v₁)} =
              {P m, rrInvolution W (P i₁) (P m)} := by
            rw [heq₁, hP₁]
            simpa only [one_mul, add_zero] using
              fibre_rrDoublePolePointEval_eq W hns₁ one_ne_zero 0 hPm₁
          have hS₂ : {Q : W.toAffine.Point | Q ≠ P i₂ ∧
              rrDoublePolePointEval W α₂ β₂ Q = u₂⁻¹ * g₂ ⟨m, hm₂⟩ + -(u₂⁻¹ * v₂)} =
              {P m, rrInvolution W (P i₂) (P m)} := by
            rw [heq₂, hP₂]
            simpa only [one_mul, add_zero] using
              fibre_rrDoublePolePointEval_eq W hns₂ one_ne_zero 0 hPm₂
          rw [hS₁, hS₂]
          exact candidateFibreSet_inter_eq_singleton W hB (P m)
      · rintro ⟨a₂, b₂⟩ ⟨ha21, ha22, _⟩
        rw [hg₂_eq ⟨i₁, h12⟩] at ha21
        rw [hg₂_eq ⟨i₃, h23.symm⟩] at ha22
        exact huniq₂.unique ⟨ha21, ha22⟩ ⟨by field_simp [hu₂]; ring, by field_simp [hu₂]; ring⟩
  · rintro ⟨a₁, b₁⟩ ⟨ha11, ha12, _⟩
    rw [hg₁_eq ⟨i₂, h12.symm⟩] at ha11
    rw [hg₁_eq ⟨i₃, h13.symm⟩] at ha12
    exact huniq₁.unique ⟨ha11, ha12⟩ ⟨by field_simp [hu₁]; ring, by field_simp [hu₁]; ring⟩

end HintsRecovery

/-! ### 3. Three-case failure counting & ramification (`th:my_attack_D`, `rem:ramification`) -/

section ProbabilityAndRamification

variable {F : Type*} [Field F] [DecidableEq F]

/-- Event `A_j` from `th:my_attack_D`: `[3] P_j ≠ P_0 + P_1 + P_2`. -/
def hintsEventA (W : WeierstrassCurve F) (t : Fin 3 ↪ W.toAffine.Point) (j : Fin 3) : Prop :=
  (3 : ℤ) • t j ≠ t 0 + t 1 + t 2

/-- Event `B_{j,l}` from `th:my_attack_D`: `[2] P_j ≠ [2] P_l`. -/
def hintsEventB (W : WeierstrassCurve F) (t : Fin 3 ↪ W.toAffine.Point) (j l : Fin 3) : Prop :=
  (2 : ℤ) • t j ≠ (2 : ℤ) • t l

/-- Combined three-hint recovery condition (`eq:probability_condition`):
`∃ j ≠ l, A_j ∧ A_l ∧ B_{j,l}`. -/
def hintsRecoverCondition (W : WeierstrassCurve F) (t : Fin 3 ↪ W.toAffine.Point) : Prop :=
  ∃ j l : Fin 3, j ≠ l ∧ hintsEventA W t j ∧ hintsEventA W t l ∧ hintsEventB W t j l

/-- Equivalence between `hintsEventA` (`[3] t_j ≠ t_0 + t_1 + t_2`) and `t_l + t_m ≠ [2] t_j` for
distinct `{j, l, m} = Fin 3`. -/
theorem hintsEventA_iff_add_ne_two_zsmul (W : WeierstrassCurve F)
    (t : Fin 3 ↪ W.toAffine.Point) {j l m : Fin 3} (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    hintsEventA W t j ↔ t l + t m ≠ (2 : ℤ) • t j := by
  have hsum : t 0 + t 1 + t 2 = t j + t l + t m := by
    fin_cases j <;> fin_cases l <;> fin_cases m <;>
      first | exact absurd rfl hjl | exact absurd rfl hjm | exact absurd rfl hlm |
        (dsimp only; ac_rfl)
  rw [hintsEventA, hsum, ne_eq, ne_eq]
  refine not_congr ?_
  have h3 : (3 : ℤ) • t j = t j + (2 : ℤ) • t j := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, add_zsmul, one_zsmul]
  rw [h3, add_assoc, add_left_cancel_iff, eq_comm]

/-- For an affine hint point `t j ≠ 0`, `hintsEventA W t j` is equivalent to `f₂^(t j)(t l) ≠
f₂^(t j)(t m)`. -/
theorem hintsEventA_iff_rrDoublePolePointEval_ne (W : WeierstrassCurve F)
    [W.IsElliptic] (t : Fin 3 ↪ W.toAffine.Point) {j l m : Fin 3} (hjl : j ≠ l) (hjm : j ≠ m)
    (hlm : l ≠ m) {α β : F} (hns : W.toAffine.Nonsingular α β) (htj : t j = .some α β hns) :
    hintsEventA W t j ↔
      rrDoublePolePointEval W α β (t l) ≠ rrDoublePolePointEval W α β (t m) := by
  rw [hintsEventA_iff_add_ne_two_zsmul W t hjl hjm hlm]
  have htl : t l ≠ .some α β hns := htj ▸ t.injective.ne hjl.symm
  have htm : t m ≠ .some α β hns := htj ▸ t.injective.ne hjm.symm
  have hne : t l ≠ t m := t.injective.ne hlm
  have heq := rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0 htl htm
  simp only [one_mul, add_zero, ← htj, rrInvolution_apply] at heq
  rw [ne_eq, ne_eq, heq]
  constructor
  · rintro h (h1 | h2)
    · exact hne h1
    · exact h (eq_sub_iff_add_eq.mp h2)
  · rintro h heq'
    exact h (Or.inr (eq_sub_iff_add_eq.mpr heq'))

/-- Ramification characterization (`rem:ramification`, L837–843):
`τ_{P₁}(Q) = Q ↔ [2] Q = [2] P₁`. -/
theorem rrInvolution_eq_self_iff (W : WeierstrassCurve F) (P₁ Q : W.toAffine.Point) :
    rrInvolution W P₁ Q = Q ↔ (2 : ℤ) • Q = (2 : ℤ) • P₁ := by
  rw [rrInvolution_apply, sub_eq_iff_eq_add, two_zsmul, two_zsmul, eq_comm]

omit [DecidableEq F] in
private lemma finite_point [Finite F] (W : WeierstrassCurve F) : Finite W.toAffine.Point :=
  let toOpt : W.toAffine.Point → Option (F × F)
    | 0 => none
    | .some x y _ => some (x, y)
  Finite.of_injective toOpt fun a b h ↦ by
    rcases a with _ | ⟨x₁, y₁, h₁⟩ <;> rcases b with _ | ⟨x₂, y₂, h₂⟩ <;> simp_all [toOpt]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun x : α ↦ x = a), Fintype.card_subtype_eq]

private def otherPairs (m : Fin 3) : Fin 3 × Fin 3 :=
  match m with | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 1)

private lemma otherPairs_spec (m : Fin 3) :
    m ≠ (otherPairs m).1 ∧ m ≠ (otherPairs m).2 ∧ (otherPairs m).1 ≠ (otherPairs m).2 := by
  fin_cases m <;> decide

private lemma mem_three_otherPairs (m k : Fin 3) :
    k = m ∨ k = (otherPairs m).1 ∨ k = (otherPairs m).2 := by
  fin_cases m <;> fin_cases k <;> decide

private def pairOfIdx : Fin 3 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 1)
  | 2 => (1, 2, 0)

private lemma pairOfIdx_spec (k : Fin 3) :
    (pairOfIdx k).1 ≠ (pairOfIdx k).2.1 ∧
      (pairOfIdx k).1 ≠ (pairOfIdx k).2.2 ∧ (pairOfIdx k).2.1 ≠ (pairOfIdx k).2.2 := by
  fin_cases k <;> decide

private lemma mem_three_pairOfIdx (k i : Fin 3) :
    i = (pairOfIdx k).1 ∨ i = (pairOfIdx k).2.1 ∨ i = (pairOfIdx k).2.2 := by
  fin_cases k <;> fin_cases i <;> decide

private lemma card_bad_zero_fail [Finite F] (W : WeierstrassCurve F) :
    Nat.card {t : Fin 3 ↪ W.toAffine.Point //
        (∀ j : Fin 3, hintsEventA W t j) ∧ ¬ hintsRecoverCondition W t} ≤
      Nat.card W.toAffine.Point *
        ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) - 1) *
          (Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) - 2)) := by
  classical
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  let : Fintype E2 := Fintype.ofFinite E2
  let T1 := {d : E2 // d ≠ 0}
  let T2 := Σ a : T1, {b : T1 // b ≠ a}
  let S := W.toAffine.Point × T2
  let f : {t : Fin 3 ↪ W.toAffine.Point //
      (∀ j : Fin 3, hintsEventA W t j) ∧ ¬ hintsRecoverCondition W t} → S := fun ⟨t, h⟩ ↦
    let d1 : E2 := ⟨t 1 - t 0, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub, sub_eq_zero]
      by_contra hne
      exact h.2 ⟨0, 1, by decide, h.1 0, h.1 1, fun h01 ↦ hne h01.symm⟩)⟩
    let d2 : E2 := ⟨t 2 - t 0, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub, sub_eq_zero]
      by_contra hne
      exact h.2 ⟨0, 2, by decide, h.1 0, h.1 2, fun h02 ↦ hne h02.symm⟩)⟩
    let a : T1 := ⟨d1, fun hd ↦ t.injective.ne (by decide : (1 : Fin 3) ≠ 0)
      (sub_eq_zero.mp (congrArg Subtype.val hd))⟩
    let b : T1 := ⟨d2, fun hd ↦ t.injective.ne (by decide : (2 : Fin 3) ≠ 0)
      (sub_eq_zero.mp (congrArg Subtype.val hd))⟩
    (t 0, ⟨a, ⟨b, fun hd ↦ by
      have := congrArg (fun x : T1 ↦ (x.1 : W.toAffine.Point)) hd
      exact t.injective.ne (by decide : (2 : Fin 3) ≠ 1) (sub_left_inj.mp this)⟩⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have h0 : t₁ 0 = t₂ 0 := congrArg Prod.fst heq
    have ha : (f ⟨t₁, ht₁⟩).2.1 = (f ⟨t₂, ht₂⟩).2.1 := congrArg (fun x : S ↦ x.2.1) heq
    have hb : ((f ⟨t₁, ht₁⟩).2.2.1 : T1) = (f ⟨t₂, ht₂⟩).2.2.1 :=
      congrArg (fun x : S ↦ (x.2.2.1 : T1)) heq
    have h1 : t₁ 1 - t₁ 0 = t₂ 1 - t₂ 0 := congrArg (fun x : T1 ↦ (x.1 : W.toAffine.Point)) ha
    have h2 : t₁ 2 - t₁ 0 = t₂ 2 - t₂ 0 := congrArg (fun x : T1 ↦ (x.1 : W.toAffine.Point)) hb
    apply Subtype.ext
    ext j
    fin_cases j
    · exact h0
    · exact sub_left_inj.mp (by rw [← h0] at h1; exact h1)
    · exact sub_left_inj.mp (by rw [← h0] at h2; exact h2)
  have hle := Nat.card_le_card_of_injective f hfinj
  have hT1 : Fintype.card T1 = Nat.card E2 - 1 := by
    rw [card_subtype_ne, Nat.card_eq_fintype_card]
  have hT2 : Fintype.card T2 = (Nat.card E2 - 1) * (Nat.card E2 - 2) := by
    rw [Fintype.card_sigma]
    simp only [card_subtype_ne, Finset.sum_const, Finset.card_univ, smul_eq_mul, hT1, Nat.sub_sub]
  have hS : Nat.card S = Nat.card W.toAffine.Point * ((Nat.card E2 - 1) * (Nat.card E2 - 2)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, hT2]
    simp only [Nat.card_eq_fintype_card]
  exact hle.trans_eq hS

private lemma card_bad_one_fail [Finite F] (W : WeierstrassCurve F) :
    Nat.card {t : Fin 3 ↪ W.toAffine.Point //
        (∃! m : Fin 3, ¬ hintsEventA W t m) ∧ ¬ hintsRecoverCondition W t} ≤
      3 * Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) *
        (Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) - 1) *
        Nat.card W.toAffine.Point := by
  classical
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  let : Fintype E2 := Fintype.ofFinite E2
  let basePoint (P : W.toAffine.Point) : W.toAffine.Point :=
    if h : ∃ R : W.toAffine.Point, (2 : ℤ) • R = P then h.choose else 0
  have hbase : ∀ R : W.toAffine.Point, (2 : ℤ) • R - (2 : ℤ) • basePoint ((2 : ℤ) • R) = 0 := by
    intro R
    have h : ∃ Q : W.toAffine.Point, (2 : ℤ) • Q = (2 : ℤ) • R := ⟨R, rfl⟩
    dsimp only [basePoint]
    rw [dite_eq_left_of_eq_true (eq_true h), h.choose_spec, sub_self]
  let S := Fin 3 × W.toAffine.Point × {d : E2 // d ≠ 0} × E2
  let pickM (t : Fin 3 ↪ W.toAffine.Point) (h : ∃! m : Fin 3, ¬ hintsEventA W t m) : Fin 3 :=
    h.choose
  let f : {t : Fin 3 ↪ W.toAffine.Point //
      (∃! m : Fin 3, ¬ hintsEventA W t m) ∧ ¬ hintsRecoverCondition W t} → S := fun ⟨t, h⟩ ↦
    let m := pickM t h.1
    let hm : (¬ hintsEventA W t m) ∧ ∀ y, ¬ hintsEventA W t y → y = m := h.1.choose_spec
    let j := (otherPairs m).1
    let l := (otherPairs m).2
    let hne := otherPairs_spec m
    have hAj : hintsEventA W t j := by
      by_contra hc
      exact hne.1 (hm.2 j hc).symm
    have hAl : hintsEventA W t l := by
      by_contra hc
      exact hne.2.1 (hm.2 l hc).symm
    have hBj : (2 : ℤ) • t j = (2 : ℤ) • t l := by
      by_contra hc
      exact h.2 ⟨j, l, hne.2.2, hAj, hAl, hc⟩
    let d1 : E2 := ⟨t l - t j, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub, hBj, sub_self])⟩
    let d2 : E2 := ⟨t m - basePoint (t j + t l), (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub]
      have hm_add : t j + t l = (2 : ℤ) • t m := by
        have hnA := hm.1
        rwa [hintsEventA_iff_add_ne_two_zsmul W t hne.1 hne.2.1 hne.2.2, not_not] at hnA
      rw [hm_add]
      exact hbase (t m))⟩
    (m, t j, ⟨d1, fun hd ↦ t.injective.ne hne.2.2.symm
      (sub_eq_zero.mp (congrArg Subtype.val hd))⟩, d2)
  have hfinj : Function.Injective f := by
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    have hm_eq : pickM t₁ h₁.1 = pickM t₂ h₂.1 := congrArg Prod.fst heq
    set m := pickM t₁ h₁.1
    set j := (otherPairs m).1
    set l := (otherPairs m).2
    have hj_eq : t₁ j = t₂ j := by
      have h' : t₁ (otherPairs (pickM t₁ h₁.1)).1 = t₂ (otherPairs (pickM t₂ h₂.1)).1 :=
        congrArg (fun x : S ↦ x.2.1) heq
      rwa [← hm_eq] at h'
    have hl_eq : t₁ l = t₂ l := by
      have h' : t₁ (otherPairs (pickM t₁ h₁.1)).2 - t₁ (otherPairs (pickM t₁ h₁.1)).1 =
          t₂ (otherPairs (pickM t₂ h₂.1)).2 - t₂ (otherPairs (pickM t₂ h₂.1)).1 :=
        congrArg (fun x : S ↦ (x.2.2.1.1 : W.toAffine.Point)) heq
      change t₁ l - t₁ j =
        t₂ (otherPairs (pickM t₂ h₂.1)).2 - t₂ (otherPairs (pickM t₂ h₂.1)).1 at h'
      rw [← hm_eq] at h'
      change t₁ l - t₁ j = t₂ l - t₂ j at h'
      rwa [hj_eq, sub_left_inj] at h'
    have hm_pt : t₁ m = t₂ m := by
      have h' : t₁ (pickM t₁ h₁.1) -
            basePoint (t₁ (otherPairs (pickM t₁ h₁.1)).1 + t₁ (otherPairs (pickM t₁ h₁.1)).2) =
          t₂ (pickM t₂ h₂.1) -
            basePoint (t₂ (otherPairs (pickM t₂ h₂.1)).1 + t₂ (otherPairs (pickM t₂ h₂.1)).2) :=
        congrArg (fun x : S ↦ (x.2.2.2 : W.toAffine.Point)) heq
      change t₁ m - basePoint (t₁ j + t₁ l) =
        t₂ (pickM t₂ h₂.1) -
          basePoint (t₂ (otherPairs (pickM t₂ h₂.1)).1 + t₂ (otherPairs (pickM t₂ h₂.1)).2) at h'
      rw [← hm_eq] at h'
      change t₁ m - basePoint (t₁ j + t₁ l) = t₂ m - basePoint (t₂ j + t₂ l) at h'
      rwa [hj_eq, hl_eq, sub_left_inj] at h'
    apply Subtype.ext
    ext k
    rcases mem_three_otherPairs m k with rfl | rfl | rfl
    · exact hm_pt
    · exact hj_eq
    · exact hl_eq
  have hle := Nat.card_le_card_of_injective f hfinj
  have hS : Nat.card S =
      3 * Nat.card E2 * (Nat.card E2 - 1) * Nat.card W.toAffine.Point := by
    rw [Nat.card_eq_fintype_card]
    simp only [S, Fintype.card_prod, Fintype.card_fin, card_subtype_ne, Nat.card_eq_fintype_card]
    ring
  exact hle.trans_eq hS

private lemma card_bad_two_fail [Finite F] (W : WeierstrassCurve F) :
    Nat.card {t : Fin 3 ↪ W.toAffine.Point //
        ∃ j l : Fin 3, j ≠ l ∧ ¬ hintsEventA W t j ∧ ¬ hintsEventA W t l} ≤
      3 * (Nat.card (AddSubgroup.torsionBy W.toAffine.Point 3) - 1) *
        Nat.card W.toAffine.Point := by
  classical
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let E3 := AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)
  let : Fintype E3 := Fintype.ofFinite E3
  have hex : ∀ t : Fin 3 ↪ W.toAffine.Point,
      (∃ j l : Fin 3, j ≠ l ∧ ¬ hintsEventA W t j ∧ ¬ hintsEventA W t l) →
      ∃ k : ℕ, ∃ hk : k < 3, ¬ hintsEventA W t (pairOfIdx ⟨k, hk⟩).1 ∧
        ¬ hintsEventA W t (pairOfIdx ⟨k, hk⟩).2.1 := by
    rintro t ⟨j, l, hjl, hj, hl⟩
    fin_cases j <;> fin_cases l
    · exact absurd rfl hjl
    · exact ⟨0, by decide, hj, hl⟩
    · exact ⟨1, by decide, hj, hl⟩
    · exact ⟨0, by decide, hl, hj⟩
    · exact absurd rfl hjl
    · exact ⟨2, by decide, hj, hl⟩
    · exact ⟨1, by decide, hl, hj⟩
    · exact ⟨2, by decide, hl, hj⟩
    · exact absurd rfl hjl
  let pickK (t : Fin 3 ↪ W.toAffine.Point)
      (ht : ∃ j l : Fin 3, j ≠ l ∧ ¬ hintsEventA W t j ∧ ¬ hintsEventA W t l) : Fin 3 :=
    ⟨Nat.find (hex t ht), (Nat.find_spec (hex t ht)).1⟩
  let S := Fin 3 × W.toAffine.Point × {d : E3 // d ≠ 0}
  let f : {t : Fin 3 ↪ W.toAffine.Point //
      ∃ j l : Fin 3, j ≠ l ∧ ¬ hintsEventA W t j ∧ ¬ hintsEventA W t l} → S := fun ⟨t, ht⟩ ↦
    let k' := pickK t ht
    let hk := Nat.find_spec (hex t ht)
    let j := (pairOfIdx k').1
    let l := (pairOfIdx k').2.1
    have h3 : (3 : ℤ) • (t l - t j) = 0 := by
      have h1 : (3 : ℤ) • t j = t 0 + t 1 + t 2 := not_ne_iff.mp hk.2.1
      have h2 : (3 : ℤ) • t l = t 0 + t 1 + t 2 := not_ne_iff.mp hk.2.2
      rw [smul_sub, h1, h2, sub_self]
    let d : E3 := ⟨t l - t j, (Submodule.mem_torsionBy_iff _ _).mpr h3⟩
    (k', t j, ⟨d, fun hd ↦ t.injective.ne (pairOfIdx_spec k').1.symm
      (sub_eq_zero.mp (congrArg Subtype.val hd))⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have hk_eq : (pickK t₁ ht₁).1 = (pickK t₂ ht₂).1 := congrArg (fun x : S ↦ x.1.1) heq
    have hkfin : pickK t₁ ht₁ = pickK t₂ ht₂ := Fin.ext hk_eq
    set k₁ := pickK t₁ ht₁
    have hj_eq : t₁ (pairOfIdx k₁).1 = t₂ (pairOfIdx k₁).1 := by
      have h' : t₁ (pairOfIdx (pickK t₁ ht₁)).1 = t₂ (pairOfIdx (pickK t₂ ht₂)).1 :=
        congrArg (fun x : S ↦ x.2.1) heq
      rwa [← hkfin] at h'
    have hl_eq : t₁ (pairOfIdx k₁).2.1 = t₂ (pairOfIdx k₁).2.1 := by
      have h' : t₁ (pairOfIdx (pickK t₁ ht₁)).2.1 - t₁ (pairOfIdx (pickK t₁ ht₁)).1 =
          t₂ (pairOfIdx (pickK t₂ ht₂)).2.1 - t₂ (pairOfIdx (pickK t₂ ht₂)).1 :=
        congrArg (fun x : S ↦ (x.2.2.1.1 : W.toAffine.Point)) heq
      change t₁ (pairOfIdx k₁).2.1 - t₁ (pairOfIdx k₁).1 =
        t₂ (pairOfIdx (pickK t₂ ht₂)).2.1 - t₂ (pairOfIdx (pickK t₂ ht₂)).1 at h'
      rw [← hkfin] at h'
      change t₁ (pairOfIdx k₁).2.1 - t₁ (pairOfIdx k₁).1 =
        t₂ (pairOfIdx k₁).2.1 - t₂ (pairOfIdx k₁).1 at h'
      rwa [hj_eq, sub_left_inj] at h'
    have hm1_eq : t₁ (pairOfIdx k₁).2.2 =
        (2 : ℤ) • t₁ (pairOfIdx k₁).1 - t₁ (pairOfIdx k₁).2.1 := by
      have hA : ¬ hintsEventA W t₁ (pairOfIdx k₁).1 := (Nat.find_spec (hex t₁ ht₁)).2.1
      rw [hintsEventA_iff_add_ne_two_zsmul W t₁ (pairOfIdx_spec k₁).1 (pairOfIdx_spec k₁).2.1
        (pairOfIdx_spec k₁).2.2, not_not] at hA
      exact eq_sub_iff_add_eq'.mpr hA
    have hm2_eq : t₂ (pairOfIdx k₁).2.2 =
        (2 : ℤ) • t₂ (pairOfIdx k₁).1 - t₂ (pairOfIdx k₁).2.1 := by
      have hA : ¬ hintsEventA W t₂ (pairOfIdx (pickK t₂ ht₂)).1 :=
        (Nat.find_spec (hex t₂ ht₂)).2.1
      rw [← hkfin] at hA
      rw [hintsEventA_iff_add_ne_two_zsmul W t₂ (pairOfIdx_spec k₁).1 (pairOfIdx_spec k₁).2.1
        (pairOfIdx_spec k₁).2.2, not_not] at hA
      exact eq_sub_iff_add_eq'.mpr hA
    have hm_eq : t₁ (pairOfIdx k₁).2.2 = t₂ (pairOfIdx k₁).2.2 := by
      rw [hm1_eq, hm2_eq, hj_eq, hl_eq]
    apply Subtype.ext
    ext i
    rcases mem_three_pairOfIdx k₁ i with rfl | rfl | rfl
    · exact hj_eq
    · exact hl_eq
    · exact hm_eq
  have hle := Nat.card_le_card_of_injective f hfinj
  have hS : Nat.card S = 3 * (Nat.card E3 - 1) * Nat.card W.toAffine.Point := by
    rw [Nat.card_eq_fintype_card]
    simp only [S, Fintype.card_prod, Fintype.card_fin, card_subtype_ne, Nat.card_eq_fintype_card]
    ring
  exact hle.trans_eq hS

/-- Exact failure-triple counting bound (`th:my_attack_D`, L814–823):
`#{bad ordered triples} ≤ N * ((N₂ - 1)(N₂ - 2) + 3 N₂(N₂ - 1) + 3(N₃ - 1)) ≤ 66 * N`. -/
theorem card_hintsRecoverCondition_false_le [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    let N := Nat.card W.toAffine.Point
    let N₂ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    let N₃ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 3)
    Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} ≤
        N * ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) ∧
      Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} ≤ 66 * N := by
  classical
  intro N N₂ N₃
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let Fbad := Finset.univ.filter fun t : Fin 3 ↪ W.toAffine.Point ↦ ¬ hintsRecoverCondition W t
  let F0 := Finset.univ.filter fun t : Fin 3 ↪ W.toAffine.Point ↦
    (∀ j : Fin 3, hintsEventA W t j) ∧ ¬ hintsRecoverCondition W t
  let F1 := Finset.univ.filter fun t : Fin 3 ↪ W.toAffine.Point ↦
    (∃! m : Fin 3, ¬ hintsEventA W t m) ∧ ¬ hintsRecoverCondition W t
  let F2 := Finset.univ.filter fun t : Fin 3 ↪ W.toAffine.Point ↦
    ∃ j l : Fin 3, j ≠ l ∧ ¬ hintsEventA W t j ∧ ¬ hintsEventA W t l
  have hsub : Fbad ⊆ F0 ∪ F1 ∪ F2 := by
    intro t ht
    have hnot := (Finset.mem_filter.mp ht).2
    by_cases h0 : ∀ j : Fin 3, hintsEventA W t j
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hnot⟩))))
    · push Not at h0
      obtain ⟨m, hm⟩ := h0
      by_cases h1 : ∀ j : Fin 3, ¬ hintsEventA W t j → j = m
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, hm, h1⟩, hnot⟩))))
      · push Not at h1
        obtain ⟨j, hj, hjm⟩ := h1
        exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, m, hjm, hj, hm⟩))
  have hcard : Fbad.card ≤ F0.card + F1.card + F2.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc0 : F0.card ≤ N * ((N₂ - 1) * (N₂ - 2)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_zero_fail W
  have hc1 : F1.card ≤ 3 * N₂ * (N₂ - 1) * N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_one_fail W
  have hc2 : F2.card ≤ 3 * (N₃ - 1) * N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bad_two_fail W
  have hbad_eq : Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} =
      Fbad.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbound : Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} ≤
      N * ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) := by
    rw [hbad_eq]
    calc Fbad.card ≤ F0.card + F1.card + F2.card := hcard
      _ ≤ N * ((N₂ - 1) * (N₂ - 2)) + 3 * N₂ * (N₂ - 1) * N + 3 * (N₃ - 1) * N :=
          Nat.add_le_add (Nat.add_le_add hc0 hc1) hc2
      _ = N * ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) := by ring
  refine ⟨hbound, hbound.trans ?_⟩
  have h2 : N₂ ≤ 4 := WeierstrassCurve.natCard_torsionBy_two_le W
  have h3 : N₃ ≤ 9 := WeierstrassCurve.natCard_torsionBy_three_le W
  have h66 : (N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1) ≤ 66 := by
    have hmul1 : (N₂ - 1) * (N₂ - 2) ≤ 3 * 2 := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : 3 * N₂ * (N₂ - 1) ≤ 3 * 4 * 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) (by omega)
    omega
  rw [Nat.mul_comm 66 N]
  exact Nat.mul_le_mul_left N h66

/-- Repaired failure probability bound (`th:my_attack_D`, correcting `Attack.tex:820`'s
`1 - 66 / ((N - 1)(N - 2))` typo to `66 / ((N - 1)(N - 2))`). -/
theorem prob_hintsRecoverCondition_false_le [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hN : 3 ≤ Nat.card W.toAffine.Point) :
    let N : ℚ := Nat.card W.toAffine.Point
    let N₂ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    let N₃ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 3)
    (Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} : ℚ) /
        (Nat.card (Fin 3 ↪ W.toAffine.Point) : ℚ) ≤
        ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) / ((N - 1) * (N - 2)) ∧
      (Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} : ℚ) /
          (Nat.card (Fin 3 ↪ W.toAffine.Point) : ℚ) ≤
        66 / ((N - 1) * (N - 2)) := by
  classical
  intro N N₂ N₃
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  have htot : (Nat.card (Fin 3 ↪ W.toAffine.Point) : ℚ) = N * (N - 1) * (N - 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have hN1 : ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℚ) = N - 1 := by
      have : 1 ≤ Fintype.card W.toAffine.Point := by
        rw [← Nat.card_eq_fintype_card]; omega
      rw [Nat.cast_sub this]
      simp [N, Nat.card_eq_fintype_card]
    have hN2 : ((Fintype.card W.toAffine.Point - 2 : ℕ) : ℚ) = N - 2 := by
      have : 2 ≤ Fintype.card W.toAffine.Point := by
        rw [← Nat.card_eq_fintype_card]; omega
      rw [Nat.cast_sub this]
      simp [N, Nat.card_eq_fintype_card]
    push_cast
    rw [hN1, hN2, ← Nat.card_eq_fintype_card]
    change (N - 2) * ((N - 1) * N) = N * (N - 1) * (N - 2)
    ring
  have hNpos : (0 : ℚ) < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < Nat.card _)
  have hN1pos : (0 : ℚ) < N - 1 := by
    have : 1 < Nat.card W.toAffine.Point := by omega
    have : (1 : ℚ) < N := by dsimp only [N]; exact_mod_cast this
    linarith
  have hN2pos : (0 : ℚ) < N - 2 := by
    have : 2 < Nat.card W.toAffine.Point := by omega
    have : (2 : ℚ) < N := by dsimp only [N]; exact_mod_cast this
    linarith
  have hden : (0 : ℚ) < (N - 1) * (N - 2) := mul_pos hN1pos hN2pos
  have htot_pos : (0 : ℚ) < N * (N - 1) * (N - 2) := mul_pos (mul_pos hNpos hN1pos) hN2pos
  obtain ⟨hb₁, hb₂⟩ := card_hintsRecoverCondition_false_le W
  have hN2_pos : 1 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) :=
    Nat.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩, inferInstance⟩
  have hN3_pos : 1 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) :=
    Nat.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩, inferInstance⟩
  have hm1 : ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) - 1 : ℕ) : ℚ) =
      N₂ - 1 := by
    rw [Nat.cast_sub hN2_pos]; dsimp only [N₂]; push_cast; rfl
  have hm3 : ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) - 1 : ℕ) : ℚ) =
      N₃ - 1 := by
    rw [Nat.cast_sub hN3_pos]; dsimp only [N₃]; push_cast; rfl
  have hmul : ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) - 1 : ℕ) : ℚ) *
      ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) - 2 : ℕ) : ℚ) ≤
      (N₂ - 1) * (N₂ - 2) := by
    rcases eq_or_ne (Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ))) 1 with h1 | h1
    · have hN2_val : N₂ = 1 := by dsimp only [N₂]; exact_mod_cast h1
      rw [h1, hN2_val]; norm_num
    · have h2le : 2 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) := by omega
      rw [Nat.cast_sub hN2_pos, Nat.cast_sub h2le]
      dsimp only [N₂]; push_cast; exact le_rfl
  have hb₁q : (Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} : ℚ) ≤
      N * ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) := by
    have hc := Nat.cast_le (α := ℚ).mpr hb₁
    push_cast at hc
    rw [hm1, hm3] at hc
    have hmul_N : N * (((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) - 1 : ℕ) : ℚ) *
          ((Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) - 2 : ℕ) : ℚ) +
        3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) ≤
        N * ((N₂ - 1) * (N₂ - 2) + 3 * N₂ * (N₂ - 1) + 3 * (N₃ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [hmul]) hNpos.le
    rw [hm1] at hmul_N
    have hN_def : (Nat.card W.toAffine.Point : ℚ) = N := rfl
    have hN2_def : (Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) : ℚ) = N₂ := rfl
    rw [hN_def, hN2_def] at hc
    linarith [hc, hmul_N]
  have hb₂q : (Nat.card {t : Fin 3 ↪ W.toAffine.Point // ¬ hintsRecoverCondition W t} : ℚ) ≤
      66 * N := by
    dsimp only [N]
    exact_mod_cast hb₂
  rw [htot]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ htot_pos hden]
    nlinarith [hb₁q]
  · rw [div_le_div_iff₀ htot_pos hden]
    nlinarith [hb₂q]

/-- On a finite field `F`, the number of non-`i₀` positions of an injective family `P` where
`τ_{P_{i₀}}(P_j) = P_j` is at most `N₂ - 1 ≤ 3`, and none occur when `N₂ = 1`
(`rem:ramification`, L844–845). -/
theorem card_ramified_positions_le {ι : Type*} [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (i₀ : ι) :
    let N₂ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    Nat.card {j : ({i₀}ᶜ : Set ι) // rrInvolution W (P i₀) (P j.1) = P j.1} ≤ N₂ - 1 ∧
      Nat.card {j : ({i₀}ᶜ : Set ι) // rrInvolution W (P i₀) (P j.1) = P j.1} ≤ 3 ∧
      (N₂ = 1 → ∀ j : ι, j ≠ i₀ → rrInvolution W (P i₀) (P j) ≠ P j) := by
  intro N₂
  classical
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype E2 := Fintype.ofFinite E2
  let f : {j : ({i₀}ᶜ : Set ι) // rrInvolution W (P i₀) (P j.1) = P j.1} →
      {d : E2 // d ≠ 0} := fun ⟨j, hj⟩ ↦
    ⟨⟨P j.1 - P i₀, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub, (rrInvolution_eq_self_iff W (P i₀) (P j.1)).mp hj, sub_self])⟩,
      fun h0 ↦ j.2 (hPinj (sub_eq_zero.mp (congrArg Subtype.val h0)))⟩
  have hfinj : Function.Injective f := by
    rintro ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ heq
    have hp := congrArg (fun x : {d : E2 // d ≠ 0} ↦ (x.1 : W.toAffine.Point)) heq
    exact Subtype.ext (Subtype.ext (hPinj (sub_left_inj.mp hp)))
  have hle : Nat.card {j : ({i₀}ᶜ : Set ι) // rrInvolution W (P i₀) (P j.1) = P j.1} ≤
      N₂ - 1 := by
    refine (Nat.card_le_card_of_injective f hfinj).trans_eq ?_
    dsimp only [N₂]
    rw [Nat.card_eq_fintype_card, card_subtype_ne, Nat.card_eq_fintype_card]
  have hN2 : N₂ ≤ 4 := WeierstrassCurve.natCard_torsionBy_two_le W
  refine ⟨hle, hle.trans (by omega), fun h1 j hj hτ ↦ ?_⟩
  have hsub : Subsingleton E2 := by
    have : Nat.card E2 = 1 := h1
    exact Nat.card_eq_one_iff_unique.mp this |>.1
  have h0 : (⟨P j - P i₀, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [smul_sub, (rrInvolution_eq_self_iff W (P i₀) (P j)).mp hτ, sub_self])⟩ : E2) = 0 :=
    Subsingleton.elim _ _
  exact hj (hPinj (sub_eq_zero.mp (congrArg Subtype.val h0)))

/-- Expected number of ramified positions (`rem:ramification`, L844):
for `1 ≤ m ≤ N - 1`, among uniformly chosen injective `m`-tuples `(P₂, …, P_n)` in
`E' = E(F) \ {P₁}`, the expected count of coordinates `k` with `τ_{P₁}(t_k) = t_k` equals
`m * (N₂ - 1) / (N - 1)`. -/
theorem expected_ramified_positions_eq [Finite F] (W : WeierstrassCurve F)
    (P₁ : W.toAffine.Point) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ Nat.card W.toAffine.Point - 1) :
    let E' := {Q : W.toAffine.Point // Q ≠ P₁}
    let N : ℚ := Nat.card W.toAffine.Point
    let N₂ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    (Nat.card {p : (Fin m ↪ E') × Fin m //
        rrInvolution W P₁ (p.1 p.2).1 = (p.1 p.2).1} : ℚ) /
        (Nat.card (Fin m ↪ E') : ℚ) =
      (m : ℚ) * (N₂ - 1) / (N - 1) := by
  intro E' N N₂
  classical
  have : Finite W.toAffine.Point := finite_point W
  let : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let : Fintype E' := Fintype.ofFinite E'
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  let : Fintype E2 := Fintype.ofFinite E2
  have hE'_card : Nat.card E' = Nat.card W.toAffine.Point - 1 := by
    rw [Nat.card_eq_fintype_card (α := E'), Nat.card_eq_fintype_card (α := W.toAffine.Point)]
    convert card_subtype_ne P₁
  have h2_le_N : 2 ≤ Nat.card W.toAffine.Point := by omega
  have hE'_pos : 0 < Nat.card E' := by rw [hE'_card]; omega
  obtain ⟨⟨q₀⟩, _⟩ := Nat.card_pos_iff.mp hE'_pos
  have hEmb_pos : 0 < Nat.card (Fin m ↪ E') := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    exact Nat.descFactorial_pos.mpr (by rw [hE'_card]; exact hm)
  let k0 : Fin m := ⟨0, hm1⟩
  let T₀ := {t : Fin m ↪ E' // t k0 = q₀}
  let R' := {q : E' // rrInvolution W P₁ q.1 = q.1}
  let e1 : {t : Fin m ↪ E' // rrInvolution W P₁ (t k0).1 = (t k0).1} × Fin m ≃
      {p : (Fin m ↪ E') × Fin m // rrInvolution W P₁ (p.1 p.2).1 = (p.1 p.2).1} :=
    { toFun := fun ⟨⟨t, ht⟩, k⟩ ↦
        ⟨((Equiv.swap k0 k).toEmbedding.trans t, k), by simpa using ht⟩
      invFun := fun ⟨⟨t, k⟩, ht⟩ ↦
        ⟨⟨(Equiv.swap k0 k).toEmbedding.trans t, by simpa using ht⟩, k⟩
      left_inv := fun ⟨⟨t, _⟩, k⟩ ↦
        Prod.ext (Subtype.ext (Function.Embedding.ext fun x ↦ by simp)) rfl
      right_inv := fun ⟨⟨t, k⟩, _⟩ ↦
        Subtype.ext (Prod.ext (Function.Embedding.ext fun x ↦ by simp) rfl) }
  let e2 : (Fin m ↪ E') ≃ E' × T₀ :=
    { toFun := fun t ↦ (t k0, ⟨t.trans (Equiv.swap q₀ (t k0)).toEmbedding, by simp⟩)
      invFun := fun ⟨q, ⟨t, _⟩⟩ ↦ t.trans (Equiv.swap q₀ q).toEmbedding
      left_inv := fun t ↦ Function.Embedding.ext fun x ↦ by simp
      right_inv := fun ⟨q, ⟨t, ht⟩⟩ ↦ Prod.ext (by simp [ht])
        (Subtype.ext (Function.Embedding.ext fun x ↦ by simp [ht])) }
  let e3 : {t : Fin m ↪ E' // rrInvolution W P₁ (t k0).1 = (t k0).1} ≃ R' × T₀ :=
    { toFun := fun ⟨t, ht⟩ ↦
        (⟨t k0, ht⟩, ⟨t.trans (Equiv.swap q₀ (t k0)).toEmbedding, by simp⟩)
      invFun := fun ⟨⟨q, hq⟩, ⟨t, ht⟩⟩ ↦
        ⟨t.trans (Equiv.swap q₀ q).toEmbedding, by simpa [ht] using hq⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (Function.Embedding.ext fun x ↦ by simp)
      right_inv := fun ⟨⟨q, _⟩, ⟨t, ht⟩⟩ ↦ Prod.ext (Subtype.ext (by simp [ht]))
        (Subtype.ext (Function.Embedding.ext fun x ↦ by simp [ht])) }
  let eR : R' ≃ {d : E2 // d ≠ 0} :=
    { toFun := fun ⟨⟨q, hqne⟩, hqτ⟩ ↦
        ⟨⟨q - P₁, (Submodule.mem_torsionBy_iff _ _).mpr (by
          rw [smul_sub, (rrInvolution_eq_self_iff W P₁ q).mp hqτ, sub_self])⟩,
          fun hd ↦ hqne (sub_eq_zero.mp (congrArg Subtype.val hd))⟩
      invFun := fun ⟨d, hd⟩ ↦
        ⟨⟨d.1 + P₁, fun heq ↦ hd (Subtype.ext (add_eq_right.mp heq))⟩,
          (rrInvolution_eq_self_iff W P₁ _).mpr (by
            rw [smul_add, (Submodule.mem_torsionBy_iff _ _).mp d.2, zero_add])⟩
      left_inv := fun ⟨⟨q, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (sub_add_cancel q P₁))
      right_inv := fun ⟨⟨d, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel_right d P₁)) }
  have h1 : Nat.card {p : (Fin m ↪ E') × Fin m //
      rrInvolution W P₁ (p.1 p.2).1 = (p.1 p.2).1} =
      Nat.card {t : Fin m ↪ E' // rrInvolution W P₁ (t k0).1 = (t k0).1} * m := by
    rw [← Nat.card_congr e1, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin]
  have h2 : Nat.card (Fin m ↪ E') = Nat.card E' * Nat.card T₀ := by
    rw [Nat.card_congr e2, Nat.card_prod]
  have h3 : Nat.card {t : Fin m ↪ E' // rrInvolution W P₁ (t k0).1 = (t k0).1} =
      Nat.card R' * Nat.card T₀ := by
    rw [Nat.card_congr e3, Nat.card_prod]
  have hR_card : Nat.card R' = Nat.card E2 - 1 := by
    rw [Nat.card_congr eR, Nat.card_eq_fintype_card, card_subtype_ne,
      ← Nat.card_eq_fintype_card]
  have hN2_pos : 1 ≤ Nat.card E2 :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, AddSubgroup.zero_mem _⟩⟩, inferInstance⟩
  have hT0_pos : 0 < Nat.card T₀ := by
    by_contra h0
    have hT0_zero : Nat.card T₀ = 0 := by omega
    rw [hT0_zero, mul_zero] at h2
    omega
  have hR_q : (Nat.card R' : ℚ) = N₂ - 1 := by
    rw [hR_card, Nat.cast_sub hN2_pos]
    rfl
  have hE'_q : (Nat.card E' : ℚ) = N - 1 := by
    rw [hE'_card, Nat.cast_sub (by omega : 1 ≤ Nat.card W.toAffine.Point)]
    rfl
  have hT0_q_ne : (Nat.card T₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT0_pos.ne'
  have hN1_q_ne : N - 1 ≠ 0 := by
    rw [← hE'_q]
    exact Nat.cast_ne_zero.mpr hE'_pos.ne'
  rw [h1, h2, h3]
  push_cast
  rw [hR_q, hE'_q]
  field_simp [hT0_q_ne, hN1_q_ne]

end ProbabilityAndRamification

end Papers.arxiv_2609_17732

end

