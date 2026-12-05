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

public import Papers.arxiv_2609_17732.AttackWithHints
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.FiltrationAndShkuratov
public import Papers.arxiv_2609_17732.RecoveryOfG
public import Papers.arxiv_2609_17732.RiemannRochBases
public import Papers.arxiv_2609_17732.RiemannRochSingle
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Equiv

/-!
# Optimized Structural Attack Without Hints (`arXiv:2609.17732v1`, §3.4)

Formalization of §3.4 (`sec:attack_no_hints`):
* `autPointAct`, `autDivisorAct`, `ellipticGoppaCode_aut_eq` (`lem:translation`): curve
  automorphisms preserve `C_L(D, G) = C_L(σ(D), σ(G))`, specialized to translations `t_R` and
  reflections `t̄_S` (Remark, L1004–1006).
* `eval_rrDoublePoleFn_mem_schurSquare_of_mem_supp`, `eval_rrDoublePoleFn_mem_schurSquare_iff`,
  `eval_genericX_mem_schurSquare_iff` (`prop:supp_G_fast`): fast `C^(2)` support recovery (forward
  implication for `3 ≤ deg G`, and sharp `↔` under `2 * deg G + 2 < n`).
* `noHintsValueSet`, `card_noHintsValueSet` (`eq:value_set_size`): exact value-set size
  `2 * |V| + 2 = N + N₂`.
* `noHintsSurvivors`, `card_noHintsSurvivors_one_le`, `card_noHintsSurvivors_ge_two_le`,
  `sum_noHintsTests_le` (`eq:survivors_bound`): enumeration survivor bounds `M₁ ≤ |V| q`,
  `M_m ≤ M₂ ≤ |V|²`, and total test bound `≤ q² + |V| q + (n - 2)|V|²`.
* `recoverEquivalentKey_no_hints`, `recoverEquivalentKey_no_hints_complete`
  (`th:my_attack_no_hints`, `alg:attack_no_hints`): end-to-end equivalent-key recovery
  `(D̂, Ĝ) = (t_R(D), t_R(G))` with `P'₁ = R₀` without hint points or caller-supplied hint tuples.
* `card_ellipticPoint_hasse_floor_bounds` (Hasse floor bounds, `Attack.tex:299–300`),
  `noHintsValueSet_ratio_le_hasse_bound`, `noHintsValueSet_ratio_lt_two_thirds_of_le`
  (`rem:expected_complexity`, `eq:rho_bound`), and
  `unusable_noHints_position_fraction_le` (`rem:number_of_codes`).

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine

/-! ### 1. Automorphism invariance (`lem:translation`) and `t_R`, `t̄_S` -/

section AutomorphismInvariance

variable {F ι : Type*} [Field F]

/-- Induced permutation of rational points `W(F)` corresponding to a function-field automorphism
`σ : W.FunctionField ≃ₐ[F] W.FunctionField` via `σ • ellipticPlace W P = ellipticPlace W (σ(P))`. -/
def autPointAct (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) :
    W.toAffine.Point ≃ W.toAffine.Point where
  toFun P := (W.toAffine.pointEquivDegreeOnePlace).symm
    ⟨σ • ellipticPlace W P, (TauCeti.Place.degree_smul σ _).trans (ellipticPlace_degree W P)⟩
  invFun Q := (W.toAffine.pointEquivDegreeOnePlace).symm
    ⟨σ⁻¹ • ellipticPlace W Q, (TauCeti.Place.degree_smul σ⁻¹ _).trans (ellipticPlace_degree W Q)⟩
  left_inv P := by
    apply ellipticPlace_injective W
    dsimp only
    rw [ellipticPlace_def, Equiv.apply_symm_apply]
    dsimp only
    rw [ellipticPlace_def, Equiv.apply_symm_apply, inv_smul_smul]
  right_inv Q := by
    apply ellipticPlace_injective W
    dsimp only
    rw [ellipticPlace_def, Equiv.apply_symm_apply]
    dsimp only
    rw [ellipticPlace_def, Equiv.apply_symm_apply, smul_inv_smul]

/-- Fundamental compatibility `ellipticPlace W (autPointAct W σ P) = σ • ellipticPlace W P`. -/
@[simp]
theorem ellipticPlace_autPointAct (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : W.toAffine.Point) :
    ellipticPlace W (autPointAct W σ P) = σ • ellipticPlace W P := by
  dsimp only [autPointAct, Equiv.coe_fn_mk]
  rw [ellipticPlace_def, Equiv.apply_symm_apply]

/-- Composition law for `autPointAct`. -/
theorem autPointAct_mul (W : WeierstrassCurve F) [W.IsElliptic]
    (σ₁ σ₂ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : W.toAffine.Point) :
    autPointAct W (σ₁ * σ₂) P = autPointAct W σ₁ (autPointAct W σ₂ P) := by
  apply ellipticPlace_injective W
  rw [ellipticPlace_autPointAct, ellipticPlace_autPointAct, ellipticPlace_autPointAct, mul_smul]

/-- Inverse law for `autPointAct`. -/
@[simp]
theorem autPointAct_symm (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) :
    (autPointAct W σ).symm = autPointAct W σ⁻¹ :=
  Equiv.ext fun _ ↦ rfl

/-- Action of a function-field automorphism `σ` on divisors via `Finsupp.domCongr`. -/
def autDivisorAct (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (G : TauCeti.Divisor F W.toAffine.FunctionField) :
    TauCeti.Divisor F W.toAffine.FunctionField :=
  Finsupp.domCongr (MulAction.toPerm σ) G

/-- Coefficient of `autDivisorAct W σ G` at `σ • Q`. -/
@[simp]
theorem autDivisorAct_coeff_smul (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (Q : TauCeti.Place F W.toAffine.FunctionField) :
    (autDivisorAct W σ G).coeff (σ • Q) = G.coeff Q := by
  change (Finsupp.domCongr (MulAction.toPerm σ) G) (σ • Q) = G Q
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, ← MulAction.toPerm_apply σ Q,
    Equiv.symm_apply_apply]

/-- `autDivisorAct` preserves effectiveness (`0 ≤ G ↔ 0 ≤ σ(G)`). -/
theorem autDivisorAct_nonneg_iff (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (G : TauCeti.Divisor F W.toAffine.FunctionField) :
    0 ≤ autDivisorAct W σ G ↔ 0 ≤ G := by
  constructor <;> intro h Q
  · have h' := h (σ • Q)
    change 0 ≤ (autDivisorAct W σ G).coeff (σ • Q) at h'
    rwa [autDivisorAct_coeff_smul] at h'
  · rw [← smul_inv_smul σ Q]
    change 0 ≤ (autDivisorAct W σ G).coeff (σ • (σ⁻¹ • Q))
    rw [autDivisorAct_coeff_smul]
    exact h _

/-- `autDivisorAct` preserves divisor degree (`deg(σ(G)) = deg G`). -/
theorem degree_autDivisorAct (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (G : TauCeti.Divisor F W.toAffine.FunctionField) :
    TauCeti.Divisor.degree (autDivisorAct W σ G) = TauCeti.Divisor.degree G := by
  have heq : (MulAction.toPerm σ : Equiv.Perm (TauCeti.Place F W.toAffine.FunctionField)) =
      TauCeti.Place.mapEquiv σ := by
    ext Q z
    change (σ • Q).valuation z = (TauCeti.Place.mapEquiv σ Q).valuation z
    rw [TauCeti.Place.valuation_smul, TauCeti.Place.mapEquiv_apply, TauCeti.Place.valuation_map]
  change TauCeti.Divisor.degree (Finsupp.domCongr (MulAction.toPerm σ) G) = _
  rw [heq, TauCeti.Place.mapEquiv_eq_equivOfRingEquiv σ]
  exact TauCeti.Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl F) σ.toRingEquiv
    (fun c ↦ by simp) G

/-- Order equivariance `v_{σ(P)}(σ(f)) = v_P(f)`. -/
private lemma ord_smul_apply (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (Q : TauCeti.Place F W.toAffine.FunctionField) (f : W.toAffine.FunctionField) :
    (σ • Q).ord (σ f) = Q.ord f := by
  rw [TauCeti.Place.ord_smul, AlgEquiv.symm_apply_apply]

/-- `f ∈ L(G) ↔ σ(f) ∈ L(σ(G))` (`lem:translation`, L996). -/
theorem apply_mem_riemannRochSpace_autDivisorAct_iff (W : WeierstrassCurve F)
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField)
    (G : TauCeti.Divisor F W.toAffine.FunctionField) (f : W.toAffine.FunctionField) :
    σ f ∈ TauCeti.riemannRochSpace (autDivisorAct W σ G) ↔
      f ∈ TauCeti.riemannRochSpace G := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [map_zero]
  · have hσf : σ f ≠ 0 := by
      intro h0
      exact hf (σ.injective (h0.trans (map_zero σ).symm))
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hσf,
      TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf]
    constructor <;> intro h Q
    · have hQ := h (σ • Q)
      rwa [autDivisorAct_coeff_smul, ord_smul_apply] at hQ
    · rw [← smul_inv_smul σ Q, autDivisorAct_coeff_smul, ord_smul_apply]
      exact h _

/-- Disjointness `G.coeff (P i) = 0` is preserved by `autPointAct` and `autDivisorAct`. -/
theorem autDivisorAct_coeff_autPointAct (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : ι → W.toAffine.Point)
    (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i : ι) :
    (autDivisorAct W σ G).coeff (ellipticPlace W (autPointAct W σ (P i))) = 0 := by
  rw [ellipticPlace_autPointAct, autDivisorAct_coeff_smul, hG i]

private lemma mem_integers_autPointAct (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : W.toAffine.Point)
    (f : W.toAffine.FunctionField) (hf : f ∈ (ellipticPlace W P).integers) :
    σ f ∈ (ellipticPlace W (autPointAct W σ P)).integers := by
  rw [TauCeti.Place.mem_integers_iff, ellipticPlace_autPointAct, TauCeti.Place.valuation_smul,
    AlgEquiv.symm_apply_apply]
  exact (ellipticPlace W P).mem_integers_iff.mp hf

private lemma evalAtRational_autPointAct (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : W.toAffine.Point)
    (f : W.toAffine.FunctionField) (hf : f ∈ (ellipticPlace W P).integers)
    (hσf : σ f ∈ (ellipticPlace W (autPointAct W σ P)).integers :=
      mem_integers_autPointAct W σ P f hf) :
    (ellipticPlace W (autPointAct W σ P)).evalAtRational (ellipticPlace_degree W _) ⟨σ f, hσf⟩ =
      (ellipticPlace W P).evalAtRational (ellipticPlace_degree W P) ⟨f, hf⟩ := by
  rw [TauCeti.Place.evalAtRational_eq_iff_valuation_sub_lt_one]
  set val := (ellipticPlace W P).evalAtRational (ellipticPlace_degree W P) ⟨f, hf⟩
  have hlt := ((ellipticPlace W P).evalAtRational_eq_iff_valuation_sub_lt_one
    (ellipticPlace_degree W P) ⟨f, hf⟩ val).mp rfl
  change (ellipticPlace W (autPointAct W σ P)).valuation (σ f - algebraMap F _ val) < 1
  rw [ellipticPlace_autPointAct, TauCeti.Place.valuation_smul, map_sub,
    AlgEquiv.symm_apply_apply, AlgEquiv.commutes]
  exact hlt

/-- **Automorphism invariance (`lem:translation`, L988–1001)**: for any `σ ∈ Aut(F(W)/F)`,
`C_L(σ(D), σ(G)) = C_L(D, G)` coordinatewise, and `(σ(D), σ(G))` is an equivalent key of
the same degree and disjoint support on the same curve `W`. -/
theorem ellipticGoppaCode_aut_eq (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : W.toAffine.FunctionField ≃ₐ[F] W.toAffine.FunctionField) (P : ι → W.toAffine.Point)
    (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) :
    ellipticGoppaCode W (autPointAct W σ ∘ P) (autDivisorAct W σ G)
        (autDivisorAct_coeff_autPointAct W σ P G hG) =
      ellipticGoppaCode W P G hG := by
  ext c
  rw [mem_ellipticGoppaCode_iff, mem_ellipticGoppaCode_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    let f := σ.symm g
    have hf : f ∈ TauCeti.riemannRochSpace G := by
      have hg' : σ f ∈ TauCeti.riemannRochSpace (autDivisorAct W σ G) := by
        simpa [f] using hg
      exact (apply_mem_riemannRochSpace_autDivisorAct_iff W σ G f).mp hg'
    refine ⟨⟨f, hf⟩, funext fun i ↦ ?_⟩
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply, TauCeti.Divisor.goppaEvalLinearMap_apply]
    have hf_int := TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hG i) hf
    have hσf : σ f ∈ (ellipticPlace W (autPointAct W σ (P i))).integers := by
      rw [AlgEquiv.apply_symm_apply]
      exact TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
        (autDivisorAct_coeff_autPointAct W σ P G hG i) hg
    have hsub : (⟨g, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
        (autDivisorAct_coeff_autPointAct W σ P G hG i) hg⟩ :
          (ellipticPlace W (autPointAct W σ (P i))).integers) = ⟨σ f, hσf⟩ :=
      Subtype.ext (σ.apply_symm_apply g).symm
    rw [hsub]
    exact (evalAtRational_autPointAct W σ (P i) f hf_int hσf).symm
  · rintro ⟨⟨f, hf⟩, rfl⟩
    let g := σ f
    have hg : g ∈ TauCeti.riemannRochSpace (autDivisorAct W σ G) :=
      (apply_mem_riemannRochSpace_autDivisorAct_iff W σ G f).mpr hf
    refine ⟨⟨g, hg⟩, funext fun i ↦ ?_⟩
    rw [TauCeti.Divisor.goppaEvalLinearMap_apply, TauCeti.Divisor.goppaEvalLinearMap_apply]
    exact evalAtRational_autPointAct W σ (P i) f
      (TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hG i) hf)

/-- Specialization to translation `t_R : Q ↦ Q + R` (Remark, L1004–1006):
`autPointAct` of `translation W (Point.equivBaseChangeSelf W (-R))` is `Q ↦ Q + R`. -/
theorem autPointAct_translation_neg [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (R Q : W.toAffine.Point) :
    autPointAct W (translation W (Point.equivBaseChangeSelf W (-R))) Q = Q + R := by
  apply ellipticPlace_injective W
  rw [ellipticPlace_autPointAct, ellipticPlace_def, ellipticPlace_def,
    translation_smul_pointEquivDegreeOnePlace, sub_neg_eq_add]

/-- The reflection automorphism `σ_neg = autGroupToAlgEquiv W negVariableChange` acts on points as
`Q ↦ -Q` (Remark, L1004–1006). -/
theorem autPointAct_negVariableChange (W : WeierstrassCurve F) [W.IsElliptic]
    (Q : W.toAffine.Point) :
    autPointAct W (autGroupToAlgEquiv W ⟨W.negVariableChange, W.negVariableChange_smul_self⟩) Q =
      -Q := by
  classical
  set C : W.autGroup := ⟨W.negVariableChange, W.negVariableChange_smul_self⟩
  set σ := autGroupToAlgEquiv W C
  set v := W.toAffine.pointEquivDegreeOnePlace Q
  set R := autPointAct W σ Q
  have hdeg : (σ • v.1).degree = 1 :=
    (TauCeti.Place.degree_smul σ _).trans v.2
  have hR_red : Point.equivBaseChangeSelf W R =
      reductionOfDegreeEqOne W hdeg (genericPoint W) := by
    have hpeq : (W.toAffine.pointEquivDegreeOnePlace R).1 = σ • v.1 := by
      rw [← ellipticPlace_def, ellipticPlace_autPointAct, ellipticPlace_def]
    have hcongr : ∀ {p₁ p₂ : TauCeti.Place F W.toAffine.FunctionField} (hp : p₁ = p₂)
        (h₁ : p₁.degree = 1) (h₂ : p₂.degree = 1),
        reductionOfDegreeEqOne W h₁ (genericPoint W) =
          reductionOfDegreeEqOne W h₂ (genericPoint W) := by
      rintro p₁ p₂ rfl _ _
      rfl
    exact (reductionOfDegreeEqOne_genericPoint W R).symm.trans (hcongr hpeq _ hdeg)
  have hσ_map : Point.map (σ : W.toAffine.FunctionField →ₐ[F] W.toAffine.FunctionField)
      (genericPoint W) = -genericPoint W := by
    rw [genericPoint_eq_some, Point.map_some, Point.neg_some]
    simp only [Point.some.injEq, AlgEquiv.coe_toAlgHom]
    dsimp only [σ]
    refine ⟨?_, ?_⟩
    · rw [autGroupToAlgEquiv_apply_genericX]
      simp [C, WeierstrassCurve.negVariableChange_u, WeierstrassCurve.negVariableChange_r,
        Units.val_neg, Units.val_one]
    · rw [autGroupToAlgEquiv_apply_genericY, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        C, WeierstrassCurve.negVariableChange_u, WeierstrassCurve.negVariableChange_s,
        WeierstrassCurve.negVariableChange_t, Units.val_neg, Units.val_one,
        map_neg, map_one]
      ring
  have hred := reductionOfDegreeEqOne_smul_map W σ v.2 (genericPoint W)
  rw [hσ_map, map_neg, ← hR_red, reductionOfDegreeEqOne_genericPoint] at hred
  have hneg : Point.equivBaseChangeSelf W (-R) = Point.equivBaseChangeSelf W Q := by
    rw [map_neg]
    exact hred
  exact neg_eq_iff_eq_neg.mp ((Point.equivBaseChangeSelf W).injective hneg)

/-- Specialization to translation-and-reflection `t̄_S : Q ↦ S - Q` (Remark, L1004–1006). -/
theorem autPointAct_reflection [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (S Q : W.toAffine.Point) :
    autPointAct W
      (translation W (Point.equivBaseChangeSelf W (-S)) *
        autGroupToAlgEquiv W ⟨W.negVariableChange, W.negVariableChange_smul_self⟩) Q = S - Q := by
  rw [autPointAct_mul, autPointAct_negVariableChange, autPointAct_translation_neg,
    sub_eq_add_neg, add_comm]

/-- Translation `t_R(Q) = Q + R` preserves the elliptic Goppa code (Remark, L1004–1006). -/
theorem ellipticGoppaCode_translation_eq [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (R : W.toAffine.Point) :
    let σ := translation W (Point.equivBaseChangeSelf W (-R))
    have hσG : ∀ i, (autDivisorAct W σ G).coeff (ellipticPlace W (P i + R)) = 0 := fun i ↦ by
      dsimp only [σ]
      rw [← autPointAct_translation_neg W R (P i)]
      exact autDivisorAct_coeff_autPointAct W _ P G hG i
    ellipticGoppaCode W (fun i ↦ P i + R) (autDivisorAct W σ G) hσG =
      ellipticGoppaCode W P G hG := by
  intro σ hσG
  have hP : autPointAct W σ ∘ P = fun i ↦ P i + R :=
    funext fun i ↦ autPointAct_translation_neg W R (P i)
  rw [← ellipticGoppaCode_aut_eq W σ P G hG]
  have hcongr : ∀ {P₁ P₂ : ι → W.toAffine.Point} (h : P₁ = P₂)
      (h₁ : ∀ i, (autDivisorAct W σ G).coeff (ellipticPlace W (P₁ i)) = 0)
      (h₂ : ∀ i, (autDivisorAct W σ G).coeff (ellipticPlace W (P₂ i)) = 0),
      ellipticGoppaCode W P₂ (autDivisorAct W σ G) h₂ =
        ellipticGoppaCode W P₁ (autDivisorAct W σ G) h₁ := by
    rintro P₁ P₂ rfl h₁ h₂
    rfl
  exact hcongr hP _ hσG

end AutomorphismInvariance

/-! ### 2. Fast `C^(2)` support recovery (`prop:supp_G_fast`) -/

section FastSupportRecovery

variable {F ι : Type*} [Field F]

private lemma ellipticGoppaCode_schurSquare_eq [PerfectField F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hlow : 3 ≤ TauCeti.Divisor.degree G)
    (h2G : ∀ i, ((2 : ℤ) • G).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_zsmul, hG i, mul_zero]) :
    (ellipticGoppaCode W P G hG).schurSquare = ellipticGoppaCode W P ((2 : ℤ) • G) h2G := by
  have hsq := TauCeti.Divisor.schurSquare_goppaEvalCode_eq W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField
    (fun i ↦ ellipticPlace_degree W (P i)) hG
    (by rw [W.toAffine.genus_functionField]; omega)
  rw [ellipticGoppaCode_def, ellipticGoppaCode_def, hsq]
  exact TauCeti.Divisor.goppaEvalCode_congr _ (two_zsmul G).symm _ _

/-- The coordinate function `x` lies in `L(2 P_∞)`. -/
theorem genericX_mem_riemannRochSpace_two (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.genericX ∈
      TauCeti.riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
  have hmem : infinityMonomial W (1, 0) ∈
      TauCeti.riemannRochSpace (((2 : ℕ) : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
    have hfin : (1, (0 : Fin 2)) ∈ infinityBasisFinset 2 :=
      (mem_infinityBasisFinset_iff 2 (1, 0)).mpr (by decide)
    rw [← span_infinityMonomial W 2]
    exact Submodule.subset_span ⟨⟨(1, 0), hfin⟩, rfl⟩
  simpa [infinityMonomial_def] using hmem

/-- Forward implication of `prop:supp_G_fast` (L1009–1025): for `3 ≤ deg G` (`2g + 1 ≤ deg G`)
and an effective divisor `G` avoiding `D`, every rational affine point `Q = (α, β) ∈ supp G`
disjoint from `D` satisfies `ev_D(f₂^(Q)) ∈ C^(2)`. -/
theorem eval_rrDoublePoleFn_mem_schurSquare_of_mem_supp [PerfectField F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hlow : 3 ≤ TauCeti.Divisor.degree G)
    {α β : F} (hns : W.toAffine.Nonsingular α β) (hQ : ∀ i, P i ≠ .some α β hns)
    (hmem : 1 ≤ G.coeff (ellipticPlace W (.some α β hns))) :
    let f₂ := rrDoublePoleFn W α β
    have hf₂_int : ∀ i, f₂ ∈ (ellipticPlace W (P i)).integers := fun i ↦
      rrDoublePoleFn_mem_integers_of_ne W hns ((ellipticPlace_injective W).ne (hQ i))
    ellipticEvalVec W P f₂ hf₂_int ∈ (ellipticGoppaCode W P G hG).schurSquare := by
  classical
  intro f₂ hf₂_int
  have h2G_coeff : ∀ i, ((2 : ℤ) • G).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, hG i, mul_zero]
  rw [ellipticGoppaCode_schurSquare_eq W hG hlow h2G_coeff, mem_ellipticGoppaCode_iff]
  have hf₂_L2Q : f₂ ∈ TauCeti.riemannRochSpace
      ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))) := by
    dsimp only [f₂]
    rw [← singlePointBasisFn_two]
    exact singlePointBasisFn_mem_riemannRochSpace W hns le_rfl le_rfl
  have hle : (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)) ≤ (2 : ℤ) • G := by
    intro R
    change (2 : ℤ) * (WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))).coeff R ≤
      (2 : ℤ) * G.coeff R
    rcases eq_or_ne R (ellipticPlace W (.some α β hns)) with rfl | hne
    · rw [WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hne]
      have hGQ : 0 ≤ G.coeff R := hG_nonneg R
      omega
  refine ⟨⟨f₂, TauCeti.riemannRochSpace_mono hle hf₂_L2Q⟩, funext fun i ↦ ?_⟩
  rw [TauCeti.Divisor.goppaEvalLinearMap_apply, ellipticEvalVec_apply]

/-- **Sharp `prop:supp_G_fast` (L1009–1027, repaired with `2 * deg G + 2 < n`)**:
under `3 ≤ deg G` and `2 * deg G + 2 < n`, for every rational affine point `Q = (α, β)` disjoint
from `D`, `ev_D(f₂^(Q)) ∈ C^(2) ↔ Q ∈ supp G`. (At `2 * deg G + 2 = n`, false positives can
occur; see `Errata.lean`.) -/
theorem eval_rrDoublePoleFn_mem_schurSquare_iff [PerfectField F] [Fintype ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hlow : 3 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 < (Fintype.card ι : ℤ))
    {α β : F} (hns : W.toAffine.Nonsingular α β) (hQ : ∀ i, P i ≠ .some α β hns) :
    let f₂ := rrDoublePoleFn W α β
    have hf₂_int : ∀ i, f₂ ∈ (ellipticPlace W (P i)).integers := fun i ↦
      rrDoublePoleFn_mem_integers_of_ne W hns ((ellipticPlace_injective W).ne (hQ i))
    ellipticEvalVec W P f₂ hf₂_int ∈ (ellipticGoppaCode W P G hG).schurSquare ↔
      1 ≤ G.coeff (ellipticPlace W (.some α β hns)) := by
  classical
  intro f₂ hf₂_int
  refine ⟨fun hmem ↦ ?_, eval_rrDoublePoleFn_mem_schurSquare_of_mem_supp W hG hG_nonneg hlow hns hQ⟩
  have h2G_coeff : ∀ i, ((2 : ℤ) • G).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, hG i, mul_zero]
  rw [ellipticGoppaCode_schurSquare_eq W hG hlow h2G_coeff] at hmem
  let H : TauCeti.Divisor F W.toAffine.FunctionField :=
    (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))
  have hH_coeff : ∀ i, H.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hQ i)), mul_zero]
  have hH_nonneg : 0 ≤ H := zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num)
  have h2G_nonneg : 0 ≤ (2 : ℤ) • G := zsmul_nonneg hG_nonneg (by norm_num)
  have hdeg_lt : TauCeti.Divisor.degree ((2 : ℤ) • G) + TauCeti.Divisor.degree H <
      (Fintype.card ι : ℤ) := by
    dsimp only [H]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      ellipticPlace_degree]
    omega
  have hf₂_L2Q : f₂ ∈ TauCeti.riemannRochSpace H := by
    dsimp only [f₂, H]
    rw [← singlePointBasisFn_two]
    exact singlePointBasisFn_mem_riemannRochSpace W hns le_rfl le_rfl
  have hf₂_L2G := (ellipticEvalVec_mem_ellipticGoppaCode_iff W hPinj h2G_coeff hH_coeff hH_nonneg
    h2G_nonneg hdeg_lt hf₂_L2Q hf₂_int).mp hmem
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (rrDoublePoleFn_ne_zero W)] at hf₂_L2G
  have hord := hf₂_L2G (ellipticPlace W (.some α β hns))
  rw [← singlePointBasisFn_two, ellipticPlace_ord_singlePointBasisFn_self W hns le_rfl,
    WeilDivisor.coeff_zsmul] at hord
  omega

/-- Companion `prop:supp_G_fast` test at `P_∞ = 0` using `genericX` (basis of `L(2 P_∞)`). -/
theorem eval_genericX_mem_schurSquare_iff [PerfectField F] [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hlow : 3 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 < (Fintype.card ι : ℤ))
    (h0 : ∀ i, P i ≠ 0) :
    let x := W.toAffine.genericX
    have hx_int : ∀ i, x ∈ (ellipticPlace W (P i)).integers := fun i ↦
      TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (by
        rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (h0 i)), mul_zero])
        (genericX_mem_riemannRochSpace_two W)
    ellipticEvalVec W P x hx_int ∈ (ellipticGoppaCode W P G hG).schurSquare ↔
      1 ≤ G.coeff (ellipticPlace W 0) := by
  classical
  intro x hx_int
  have h2G_coeff : ∀ i, ((2 : ℤ) • G).coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, hG i, mul_zero]
  let H : TauCeti.Divisor F W.toAffine.FunctionField :=
    (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
  have hH_coeff : ∀ i, H.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (h0 i)), mul_zero]
  have hH_nonneg : 0 ≤ H := zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num)
  have h2G_nonneg : 0 ≤ (2 : ℤ) • G := zsmul_nonneg hG_nonneg (by norm_num)
  have hdeg_lt : TauCeti.Divisor.degree ((2 : ℤ) • G) + TauCeti.Divisor.degree H <
      (Fintype.card ι : ℤ) := by
    dsimp only [H]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      ellipticPlace_degree]
    omega
  have hx_mem : x ∈ TauCeti.riemannRochSpace H := genericX_mem_riemannRochSpace_two W
  rw [ellipticGoppaCode_schurSquare_eq W hG hlow h2G_coeff,
    ellipticEvalVec_mem_ellipticGoppaCode_iff W hPinj h2G_coeff hH_coeff hH_nonneg
      h2G_nonneg hdeg_lt hx_mem hx_int]
  have hx0 : x ≠ 0 := fun hz ↦
    W.toAffine.transcendental_genericX (by dsimp only [x] at hz; rw [hz]; exact isAlgebraic_zero)
  have hx_ord : (ellipticPlace W 0).ord x = -2 := by
    simpa [x] using infinity_ord_genericX_sub W 0
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx0]
  constructor
  · intro hord
    have h1 := hord (ellipticPlace W 0)
    rw [hx_ord, WeilDivisor.coeff_zsmul] at h1
    omega
  · intro h1 Q
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [hx_ord, WeilDivisor.coeff_zsmul]; omega
    · have h0_le : 0 ≤ Q.ord x := by
        have hmem := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx0).mp hx_mem Q
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ0] at hmem
        omega
      rw [WeilDivisor.coeff_zsmul]
      have hGQ : 0 ≤ G.coeff Q := hG_nonneg Q
      change -(2 * G.coeff Q) ≤ Q.ord x
      omega

end FastSupportRecovery

/-! ### 3. Value set, enumeration survivor bounds, and no-hints attack (`th:my_attack_no_hints`) -/

section AttackWithoutHints

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private lemma finite_point' [Finite F] (W : WeierstrassCurve F) : Finite W.toAffine.Point :=
  let toOpt : W.toAffine.Point → Option (F × F)
    | 0 => none
    | .some x y _ => some (x, y)
  Finite.of_injective toOpt fun a b h ↦ by
    rcases a with _ | ⟨x₁, y₁, h₁⟩ <;> rcases b with _ | ⟨x₂, y₂, h₂⟩ <;> simp_all [toOpt]

/-- Value set `V = f₂^(R₀)(E(F) \ {R₀})` (`th:my_attack_no_hints`, L1056). -/
def noHintsValueSet [Finite F] (W : WeierstrassCurve F) (α β : F)
    (hns : W.toAffine.Nonsingular α β) : Finset F :=
  have : Finite W.toAffine.Point := finite_point' W
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  (Finset.univ.filter (· ≠ Point.some α β hns)).image (rrDoublePolePointEval W α β)

/-- Membership characterization for `noHintsValueSet`. -/
theorem mem_noHintsValueSet_iff [Finite F] (W : WeierstrassCurve F) {α β : F}
    (hns : W.toAffine.Nonsingular α β) (lam : F) :
    lam ∈ noHintsValueSet W α β hns ↔
      ∃ Q : W.toAffine.Point, Q ≠ .some α β hns ∧ rrDoublePolePointEval W α β Q = lam := by
  classical
  have : Finite W.toAffine.Point := finite_point' W
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  simp [noHintsValueSet]

/-- Exact size of `V` (`eq:value_set_size`, L1058–1062): `2 * |V| + 2 = N + N₂`. -/
theorem card_noHintsValueSet [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] {α β : F}
    (hns : W.toAffine.Nonsingular α β) :
    let V := noHintsValueSet W α β hns
    let N := Nat.card W.toAffine.Point
    let N₂ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    2 * V.card + 2 = N + N₂ ∧ N₂ ≤ N := by
  classical
  intro V N N₂
  have : Finite W.toAffine.Point := finite_point' W
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let R₀ : W.toAffine.Point := .some α β hns
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  let _ : Fintype E2 := Fintype.ofFinite E2
  let dom := Finset.univ.filter (· ≠ R₀)
  let fixed := dom.filter fun Q ↦ rrInvolution W R₀ Q = Q
  let nonFixed := dom.filter fun Q ↦ rrInvolution W R₀ Q ≠ Q
  have hdom_card : dom.card = N - 1 := by
    dsimp only [dom, N]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have hfixed_card : fixed.card = N₂ - 1 := by
    let e : {Q : W.toAffine.Point // Q ∈ fixed} ≃ {d : E2 // d ≠ 0} :=
      { toFun := fun ⟨Q, hQ⟩ ↦
          have hmem := Finset.mem_filter.mp hQ
          ⟨⟨Q - R₀, (Submodule.mem_torsionBy_iff _ _).mpr (by
            rw [smul_sub, (rrInvolution_eq_self_iff W R₀ Q).mp hmem.2, sub_self])⟩,
            fun hd ↦ (Finset.mem_filter.mp hmem.1).2
              (sub_eq_zero.mp (congrArg Subtype.val hd))⟩
        invFun := fun ⟨d, hd⟩ ↦
          ⟨d.1 + R₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq ↦ hd (Subtype.ext (by
              have : (d : W.toAffine.Point) = 0 := add_eq_right.mp heq
              exact this))⟩,
            (rrInvolution_eq_self_iff W R₀ _).mpr (by
              rw [smul_add, (Submodule.mem_torsionBy_iff _ _).mp d.2, zero_add])⟩⟩
        left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (sub_add_cancel Q R₀)
        right_inv := fun ⟨⟨d, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel_right d R₀)) }
    have hcard_eq : fixed.card = Fintype.card {d : E2 // d ≠ 0} := by
      rw [← Fintype.card_coe fixed, Fintype.card_congr e]
    rw [hcard_eq, Fintype.card_subtype_compl (fun x : E2 ↦ x = 0), Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
  have hN2_le_N : N₂ ≤ N := by
    let inj : E2 → W.toAffine.Point := Subtype.val
    exact Nat.card_le_card_of_injective inj Subtype.val_injective
  have hsplit : fixed.card + nonFixed.card = dom.card :=
    Finset.card_filter_add_card_filter_not (fun Q ↦ rrInvolution W R₀ Q = Q)
  have hNpos : 1 ≤ N := Nat.card_pos_iff.mpr ⟨⟨0⟩, finite_point' W⟩
  have hN2pos : 1 ≤ N₂ := Nat.card_pos_iff.mpr ⟨⟨⟨0, AddSubgroup.zero_mem _⟩⟩, inferInstance⟩
  have hnonFixed_card : nonFixed.card = N - N₂ := by omega
  let Vfixed := fixed.image (rrDoublePolePointEval W α β)
  let VnonFixed := nonFixed.image (rrDoublePolePointEval W α β)
  have hV_union : V = Vfixed ∪ VnonFixed := by
    dsimp only [V, noHintsValueSet, Vfixed, VnonFixed, dom]
    ext lam
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      fixed, nonFixed, dom]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      by_cases hτ : rrInvolution W R₀ Q = Q
      · exact Or.inl ⟨Q, ⟨hQ, hτ⟩, rfl⟩
      · exact Or.inr ⟨Q, ⟨hQ, hτ⟩, rfl⟩
    · rintro (⟨Q, ⟨hQ, _⟩, rfl⟩ | ⟨Q, ⟨hQ, _⟩, rfl⟩) <;> exact ⟨Q, hQ, rfl⟩
  have hdisj : Disjoint Vfixed VnonFixed := by
    rw [Finset.disjoint_left]
    rintro lam h1 h2
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨Q₂, hQ₂, heq⟩ := Finset.mem_image.mp h2
    have h1m := Finset.mem_filter.mp hQ₁
    have h2m := Finset.mem_filter.mp hQ₂
    have heq' := (rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0
      (Finset.mem_filter.mp h1m.1).2 (Finset.mem_filter.mp h2m.1).2).mp
      (by simpa only [one_mul, add_zero] using heq.symm)
    rcases heq' with rfl | hτ
    · exact h2m.2 h1m.2
    · have hq12 : Q₁ = Q₂ := by
        rw [← h1m.2]
        dsimp only [R₀]
        rw [hτ, rrInvolution_rrInvolution]
      exact h2m.2 (by rw [← hq12]; exact h1m.2)
  have hVfixed_card : Vfixed.card = fixed.card := by
    refine Finset.card_image_of_injOn fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ ?_
    have h1m := Finset.mem_filter.mp hQ₁
    have h2m := Finset.mem_filter.mp hQ₂
    have heq' := (rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0
      (Finset.mem_filter.mp h1m.1).2 (Finset.mem_filter.mp h2m.1).2).mp
      (by simpa only [one_mul, add_zero] using heq)
    rcases heq' with rfl | hτ
    · rfl
    · exact hτ.trans h2m.2
  have hVnonFixed_card : 2 * VnonFixed.card = nonFixed.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := rrDoublePolePointEval W α β)
      (s := nonFixed) (t := VnonFixed) (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ)
    have hfib : ∀ lam ∈ VnonFixed,
        (nonFixed.filter (fun Q ↦ rrDoublePolePointEval W α β Q = lam)).card = 2 := by
      intro lam hlam
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hlam
      have hQm := Finset.mem_filter.mp hQ
      have hQne : Q ≠ R₀ := (Finset.mem_filter.mp hQm.1).2
      have hτne : rrInvolution W R₀ Q ≠ R₀ := rrInvolution_ne_self_of_ne W hQne
      have hτnf : rrInvolution W R₀ Q ∈ nonFixed := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτne⟩, ?_⟩
        rw [rrInvolution_rrInvolution]
        exact Ne.symm hQm.2
      have heq_set : nonFixed.filter (fun P ↦
          rrDoublePolePointEval W α β P = rrDoublePolePointEval W α β Q) =
          {Q, rrInvolution W R₀ Q} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hP, hev⟩
          have hPne : P ≠ R₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
          exact (rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0 hPne hQne).mp
            (by simpa only [one_mul, add_zero] using hev)
        · rintro (rfl | rfl)
          · exact ⟨hQ, rfl⟩
          · refine ⟨hτnf, ?_⟩
            simpa only [one_mul, add_zero] using
              ((rrDoublePolePointEval_linear_eq_iff W hns one_ne_zero 0 hτne hQne).mpr
                (Or.inr rfl))
      rw [heq_set, Finset.card_pair (Ne.symm hQm.2)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hV_card : V.card = Vfixed.card + VnonFixed.card := by
    rw [hV_union, Finset.card_union_of_disjoint hdisj]
  omega

/-- Pairs `(a, b) ∈ Fˣ × F` surviving the first `m` positions of an ordering `pos` against `V`. -/
def noHintsSurvivors [Fintype F] {ι : Type*} (V : Finset F) (g : ι → F) {m : ℕ}
    (pos : Fin m ↪ ι) : Finset (Fˣ × F) :=
  Finset.univ.filter fun ab ↦ ∀ r : Fin m, (ab.1 : F) * g (pos r) + ab.2 ∈ V

/-- Survivor bound for `m = 1` (`eq:survivors_bound`, L1069): `M₁ ≤ |V| q`. -/
theorem card_noHintsSurvivors_one_le [Fintype F] {ι : Type*} (V : Finset F) (g : ι → F)
    (pos : Fin 1 ↪ ι) :
    (noHintsSurvivors V g pos).card ≤ V.card * Fintype.card F := by
  let f : Fˣ × F → F × Fˣ := fun ab ↦ ((ab.1 : F) * g (pos 0) + ab.2, ab.1)
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have ha : a₁ = a₂ := congrArg Prod.snd h
    subst ha
    have hb : (a₁ : F) * g (pos 0) + b₁ = (a₁ : F) * g (pos 0) + b₂ := congrArg Prod.fst h
    exact Prod.ext rfl (add_left_cancel hb)
  have himg : (noHintsSurvivors V g pos).image f ⊆ V ×ˢ (Finset.univ : Finset Fˣ) := by
    intro y hy
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hab).2 0, Finset.mem_univ _⟩
  calc (noHintsSurvivors V g pos).card
      = ((noHintsSurvivors V g pos).image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (V ×ˢ (Finset.univ : Finset Fˣ)).card := Finset.card_le_card himg
    _ = V.card * Fintype.card Fˣ := by rw [Finset.card_product, Finset.card_univ]
    _ ≤ V.card * Fintype.card F := by
        rw [Fintype.card_units]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Survivor bound for `m ≥ 2` (`eq:survivors_bound`, L1069): whenever `g (pos 0) ≠ g (pos 1)`,
`M_m ≤ |V|²`. -/
theorem card_noHintsSurvivors_ge_two_le [Fintype F] {ι : Type*} (V : Finset F) (g : ι → F)
    {m : ℕ} (hm : 2 ≤ m) (pos : Fin m ↪ ι)
    (hne : g (pos ⟨0, by omega⟩) ≠ g (pos ⟨1, by omega⟩)) :
    (noHintsSurvivors V g pos).card ≤ V.card ^ 2 := by
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  let f : Fˣ × F → F × F := fun ab ↦
    ((ab.1 : F) * g (pos p0) + ab.2, (ab.1 : F) * g (pos p1) + ab.2)
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : (a₁ : F) * g (pos p0) + b₁ = (a₂ : F) * g (pos p0) + b₂ := congrArg Prod.fst h
    have h1 : (a₁ : F) * g (pos p1) + b₁ = (a₂ : F) * g (pos p1) + b₂ := congrArg Prod.snd h
    have ha_mul : ((a₁ : F) - (a₂ : F)) * (g (pos p0) - g (pos p1)) = 0 := by
      linear_combination h0 - h1
    have ha_val : (a₁ : F) = (a₂ : F) :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha_mul).resolve_right (sub_ne_zero.mpr hne))
    have ha : a₁ = a₂ := Units.ext ha_val
    subst ha
    exact Prod.ext rfl (add_left_cancel h0)
  have himg : (noHintsSurvivors V g pos).image f ⊆ V ×ˢ V := by
    intro y hy
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hy
    have hmem := (Finset.mem_filter.mp hab).2
    exact Finset.mem_product.mpr ⟨hmem p0, hmem p1⟩
  calc (noHintsSurvivors V g pos).card
      = ((noHintsSurvivors V g pos).image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (V ×ˢ V).card := Finset.card_le_card himg
    _ = V.card ^ 2 := by rw [Finset.card_product, sq]

/-- Number of membership tests performed for `(a, b) ∈ Fˣ × F` before first failure (capped at
`N`). -/
def noHintsTestsPerformed {ι : Type*} (V : Finset F) (g : ι → F) {N : ℕ}
    (pos : Fin N ↪ ι) (ab : Fˣ × F) : ℕ :=
  (Finset.univ.filter fun m : Fin N ↦ ∀ r : Fin (m.1 + 1),
    (ab.1 : F) * g (pos ⟨r.1, Nat.lt_of_lt_of_le r.2 m.2⟩) + ab.2 ∈ V).card

/-- Exact identity and `q² + |V| q + (n - 2)|V|²` bound on total enumeration tests
(`th:my_attack_no_hints`, L1073). -/
theorem sum_noHintsTests_le [Fintype F] {ι : Type*} (V : Finset F) (g : ι → F)
    {N : ℕ} (hN : 2 ≤ N) (pos : Fin N ↪ ι)
    (hne : g (pos ⟨0, by omega⟩) ≠ g (pos ⟨1, by omega⟩)) :
    let prefixPos (m : ℕ) (hm : m ≤ N) : Fin m ↪ ι :=
      ⟨fun r ↦ pos ⟨r.1, Nat.lt_of_lt_of_le r.2 hm⟩, fun _ _ h ↦
        Fin.ext (congrArg (Fin.val : Fin N → ℕ) (pos.injective h))⟩
    ∑ ab : Fˣ × F, (1 + noHintsTestsPerformed V g pos ab) =
        Fintype.card F * (Fintype.card F - 1) +
          ∑ m : Fin N, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card ∧
      ∑ ab : Fˣ × F, (1 + noHintsTestsPerformed V g pos ab) ≤
        Fintype.card F ^ 2 + V.card * Fintype.card F + (N - 1) * V.card ^ 2 := by
  intro prefixPos
  have hsum_tests : ∑ ab : Fˣ × F, noHintsTestsPerformed V g pos ab =
      ∑ m : Fin N, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card := by
    simp only [noHintsTestsPerformed, noHintsSurvivors, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ab _ ↦ ?_
    rfl
  have hconst : ∑ _ab : Fˣ × F, (1 : ℕ) = Fintype.card F * (Fintype.card F - 1) := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_units, mul_comm]
  have hid : ∑ ab : Fˣ × F, (1 + noHintsTestsPerformed V g pos ab) =
      Fintype.card F * (Fintype.card F - 1) +
        ∑ m : Fin N, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card := by
    rw [Finset.sum_add_distrib, hconst, hsum_tests]
  refine ⟨hid, ?_⟩
  rw [hid]
  let m0 : Fin N := ⟨0, by omega⟩
  have hm0_le : (noHintsSurvivors V g (prefixPos 1 (by omega))).card ≤
      V.card * Fintype.card F :=
    card_noHintsSurvivors_one_le V g (prefixPos 1 (by omega))
  have htail_le : ∑ m ∈ Finset.univ.erase m0,
      (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card ≤ (N - 1) * V.card ^ 2 := by
    calc ∑ m ∈ Finset.univ.erase m0, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card
        ≤ ∑ _m ∈ Finset.univ.erase m0, V.card ^ 2 := Finset.sum_le_sum fun m hm ↦ by
          have hmne : m ≠ m0 := (Finset.mem_erase.mp hm).1
          have hm2 : 2 ≤ m.1 + 1 := by
            have : m.1 ≠ 0 := fun h0 ↦ hmne (Fin.ext h0)
            omega
          exact card_noHintsSurvivors_ge_two_le V g hm2 (prefixPos (m.1 + 1) m.2) hne
      _ = (Finset.univ.erase m0).card * V.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (N - 1) * V.card ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsplit : ∑ m : Fin N, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card =
      (noHintsSurvivors V g (prefixPos 1 (by omega))).card +
        ∑ m ∈ Finset.univ.erase m0, (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun m : Fin N ↦ (noHintsSurvivors V g (prefixPos (m.1 + 1) m.2)).card)
      (Finset.mem_univ m0)]
  have hq : Fintype.card F * (Fintype.card F - 1) ≤ Fintype.card F ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [hsplit]
  omega

/-- Equivalence `[2](τ_{R₀}(P)) = [2] R₀ ↔ [2] P = [2] R₀` (`th:my_attack_no_hints`, L1081). -/
theorem two_zsmul_rrInvolution_eq_iff (W : WeierstrassCurve F) (R₀ P : W.toAffine.Point) :
    (2 : ℤ) • rrInvolution W R₀ P = (2 : ℤ) • R₀ ↔ (2 : ℤ) • P = (2 : ℤ) • R₀ := by
  rw [rrInvolution_apply, smul_sub, two_zsmul ((2 : ℤ) • R₀), add_sub_assoc, add_eq_left,
    sub_eq_zero, eq_comm]

/-- Among any 4 points distinct from `R₀`, at least one is not in `R₀ + E[2](F)`
(`th:my_attack_no_hints`, `rem:number_of_codes`, L1083). -/
theorem exists_two_zsmul_ne_of_four_distinct (W : WeierstrassCurve F) [W.IsElliptic]
    (R₀ : W.toAffine.Point) (Q : Fin 4 → W.toAffine.Point) (hQinj : Function.Injective Q)
    (hQR : ∀ k, Q k ≠ R₀) :
    ∃ k : Fin 4, (2 : ℤ) • Q k ≠ (2 : ℤ) • R₀ := by
  by_contra hall
  push Not at hall
  let f : Option (Fin 4) → AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
    | none => 0
    | some k => ⟨Q k - R₀, (Submodule.mem_torsionBy_iff _ _).mpr (by
        rw [smul_sub, hall k, sub_self])⟩
  have hfinj : Function.Injective f := by
    rintro (_ | k₁) (_ | k₂) heq
    · rfl
    · exact absurd (sub_eq_zero.mp (congrArg Subtype.val heq.symm)) (hQR k₂)
    · exact absurd (sub_eq_zero.mp (congrArg Subtype.val heq)) (hQR k₁)
    · exact congrArg some (hQinj (sub_left_inj.mp (congrArg Subtype.val heq)))
  have hmem := WeierstrassCurve.natCard_torsionBy_two_mem W
  have hpos : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) :=
    Nat.finite_of_card_ne_zero hpos
  have h5le : 5 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) := by
    have hcard := Nat.card_le_card_of_injective f hfinj
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hcard
    exact hcard
  have h4 := WeierstrassCurve.natCard_torsionBy_two_le W
  omega

/-- Monomial basis function `x^a y^b` (`b = s % 2`, `2a + 3b = s`) with exact pole divisor `s P_∞`
for `s ≥ 2`. -/
def infinityBasisFn (W : WeierstrassCurve F) (s : ℕ) : W.toAffine.FunctionField :=
  infinityMonomial W ((s - 3 * (s % 2)) / 2, ⟨s % 2, Nat.mod_lt s (by decide)⟩)

omit [DecidableEq F] in
/-- `infinityBasisFn W s` is nonzero. -/
theorem infinityBasisFn_ne_zero (W : WeierstrassCurve F) (s : ℕ) : infinityBasisFn W s ≠ 0 := by
  rw [infinityBasisFn, infinityMonomial_def]
  have hx0 : W.toAffine.genericX ≠ 0 := fun hz ↦
    W.toAffine.transcendental_genericX (by rw [hz]; exact isAlgebraic_zero)
  exact mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ W.toAffine.genericY_ne_zero)

private lemma infinityBasisFn_weight {s : ℕ} (hs : 2 ≤ s) :
    2 * ((s - 3 * (s % 2)) / 2) + 3 * (s % 2) = s := by
  omega

omit [DecidableEq F] in
/-- For `s ≥ 2`, `infinityBasisFn W s` lies in `L(s P_∞)`. -/
theorem infinityBasisFn_mem_riemannRochSpace (W : WeierstrassCurve F) [W.IsElliptic]
    {s : ℕ} (hs : 2 ≤ s) :
    infinityBasisFn W s ∈
      TauCeti.riemannRochSpace ((s : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
  have hmem : ((s - 3 * (s % 2)) / 2, ⟨s % 2, Nat.mod_lt s (by decide)⟩) ∈
      infinityBasisFinset s :=
    (mem_infinityBasisFinset_iff s _).mpr (by simpa using (infinityBasisFn_weight hs).le)
  rw [← span_infinityMonomial W s]
  exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩

omit [DecidableEq F] in
/-- Exact pole order `(ellipticPlace W 0).ord (infinityBasisFn W s) = -s` for `s ≥ 2`. -/
theorem infinityPlace_ord_infinityBasisFn (W : WeierstrassCurve F) [W.IsElliptic]
    {s : ℕ} (hs : 2 ≤ s) :
    (ellipticPlace W 0).ord (infinityBasisFn W s) = -(s : ℤ) := by
  rw [infinityBasisFn, infinityMonomial_def]
  have hx0 : W.toAffine.genericX ≠ 0 := fun hz ↦
    W.toAffine.transcendental_genericX (by rw [hz]; exact isAlgebraic_zero)
  have hx : (ellipticPlace W 0).ord W.toAffine.genericX = -2 := by
    simpa using infinity_ord_genericX_sub W 0
  rw [(ellipticPlace W 0).ord_mul (pow_ne_zero _ hx0)
    (pow_ne_zero _ W.toAffine.genericY_ne_zero), TauCeti.Place.ord_pow, TauCeti.Place.ord_pow,
    hx, infinity_ord_genericY]
  have hw := infinityBasisFn_weight hs
  change (((s - 3 * (s % 2)) / 2 : ℕ) : ℤ) * (-2) + ((s % 2 : ℕ) : ℤ) * (-3) = -(s : ℤ)
  omega

omit [DecidableEq F] in
/-- **Multiplicity test at `P_∞` (`th:my_attack_no_hints`, L1107–1110)**: for `s ≥ 2`, `0 ≤ G`,
and `deg G + s < n`, `ev_D(infinityBasisFn W s) ∈ C_L(D, G) ↔ s ≤ v_{P_∞}(G)`. -/
theorem eval_infinityBasisFn_mem_ellipticGoppaCode_iff {ι : Type*} [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] {P : ι → W.toAffine.Point}
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (h0 : ∀ i, P i ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (hdeg : TauCeti.Divisor.degree G + s < (Fintype.card ι : ℤ)) :
    let f := infinityBasisFn W s
    let H := (s : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)
    have hH : ∀ i, H.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (h0 i)), mul_zero]
    have hf_int : ∀ i, f ∈ (ellipticPlace W (P i)).integers := fun i ↦
      TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hH i)
        (infinityBasisFn_mem_riemannRochSpace W hs)
    ellipticEvalVec W P f hf_int ∈ ellipticGoppaCode W P G hG ↔
      (s : ℤ) ≤ G.coeff (ellipticPlace W 0) := by
  intro f H hH hf_int
  have hH_nonneg : 0 ≤ H := zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Int.natCast_nonneg _)
  have hH_deg : TauCeti.Divisor.degree H = s := by
    dsimp only [H]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    ring
  refine (ellipticEvalVec_mem_ellipticGoppaCode_iff W hPinj hG hH hH_nonneg hG_nonneg
    (by omega : TauCeti.Divisor.degree G + TauCeti.Divisor.degree H < Fintype.card ι)
    (infinityBasisFn_mem_riemannRochSpace W hs) hf_int).trans ?_
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (infinityBasisFn_ne_zero W s)]
  constructor
  · intro hord
    have h1 := hord (ellipticPlace W 0)
    rw [infinityPlace_ord_infinityBasisFn W hs] at h1
    omega
  · intro hsle Q
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinityPlace_ord_infinityBasisFn W hs]; omega
    · have h0_le : 0 ≤ Q.ord (infinityBasisFn W s) := by
        have hmem := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord (infinityBasisFn_ne_zero W s)).mp
          (infinityBasisFn_mem_riemannRochSpace W hs) Q
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ0] at hmem
        omega
      have hGQ : 0 ≤ G.coeff Q := hG_nonneg Q
      change -(G.coeff Q) ≤ Q.ord (infinityBasisFn W s)
      omega

/-- Among any 5 points distinct from `R₀`, at least one is affine (`≠ 0`) and outside
`R₀ + E[2](F)` (`th:my_attack_no_hints`, L1083, L1158). -/
theorem exists_ne_zero_and_two_zsmul_ne_of_five_distinct (W : WeierstrassCurve F) [W.IsElliptic]
    (R₀ : W.toAffine.Point) (Q : Fin 5 → W.toAffine.Point) (hQinj : Function.Injective Q)
    (hQR : ∀ k, Q k ≠ R₀) :
    ∃ k : Fin 5, Q k ≠ 0 ∧ (2 : ℤ) • Q k ≠ (2 : ℤ) • R₀ := by
  classical
  by_contra hall
  push Not at hall
  let E2 := AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)
  let f : Fin 5 ⊕ Unit → Option E2
    | Sum.inr () => some 0
    | Sum.inl k =>
      if h2 : (2 : ℤ) • Q k = (2 : ℤ) • R₀ then
        some ⟨Q k - R₀, (Submodule.mem_torsionBy_iff _ _).mpr (by rw [smul_sub, h2, sub_self])⟩
      else none
  have hfinj : Function.Injective f := by
    rintro (k₁ | _) (k₂ | _) heq
    · dsimp only [f] at heq
      by_cases h1 : (2 : ℤ) • Q k₁ = (2 : ℤ) • R₀ <;>
        by_cases h2 : (2 : ℤ) • Q k₂ = (2 : ℤ) • R₀
      · simp only [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
          Option.some.injEq, Subtype.mk.injEq, sub_left_inj] at heq
        exact congrArg Sum.inl (hQinj heq)
      · simp only [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2),
          reduceCtorEq] at heq
      · simp only [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
          reduceCtorEq] at heq
      · have hk1 : Q k₁ = 0 := by_contra fun hn0 ↦ h1 (hall k₁ hn0)
        have hk2 : Q k₂ = 0 := by_contra fun hn0 ↦ h2 (hall k₂ hn0)
        exact congrArg Sum.inl (hQinj (hk1.trans hk2.symm))
    · dsimp only [f] at heq
      by_cases h1 : (2 : ℤ) • Q k₁ = (2 : ℤ) • R₀
      · simp only [dite_eq_left_of_eq_true (eq_true h1), Option.some.injEq] at heq
        have hval : Q k₁ - R₀ = 0 := congrArg (fun x : E2 ↦ (x : W.toAffine.Point)) heq
        exact absurd (sub_eq_zero.mp hval) (hQR k₁)
      · simp only [dite_eq_right_of_eq_false (eq_false h1), reduceCtorEq] at heq
    · dsimp only [f] at heq
      by_cases h2 : (2 : ℤ) • Q k₂ = (2 : ℤ) • R₀
      · simp only [dite_eq_left_of_eq_true (eq_true h2), Option.some.injEq] at heq
        have hval : (0 : W.toAffine.Point) = Q k₂ - R₀ :=
          congrArg (fun x : E2 ↦ (x : W.toAffine.Point)) heq
        exact absurd (sub_eq_zero.mp hval.symm) (hQR k₂)
      · simp only [dite_eq_right_of_eq_false (eq_false h2), reduceCtorEq] at heq
    · rfl
  have hmem := WeierstrassCurve.natCard_torsionBy_two_mem W
  have hpos : Nat.card E2 ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide
  have : Finite E2 := Nat.finite_of_card_ne_zero hpos
  let _ : Fintype E2 := Fintype.ofFinite E2
  have hcard := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Option E2), Fintype.card_option,
    ← Nat.card_eq_fintype_card (α := E2), Nat.card_eq_fintype_card (α := Fin 5),
    Fintype.card_fin, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unique] at hcard
  have h4 : Nat.card E2 ≤ 4 := WeierstrassCurve.natCard_torsionBy_two_le W
  omega

/-- **Complete equivalent-key recovery without hints (`th:my_attack_no_hints`,
`alg:attack_no_hints`, L1031–1169)**: given only the public curve `W`, the public code
`C = C_L(D, G)` supported on rational points with `5 ≤ deg G` and `2 * deg G + 2 < n`, an
arbitrary affine point `R₀ = (α, β)` and index `i₁`, the translation `t_R` (`R = R₀ - P_{i₁}`)
yields an equivalent key `(D', G') = (t_R(D), t_R(G))` generating `C` with `P'_{i₁} = R₀` such
that:
1. Using `U₂^(P'_{i₁})`, the true normalization pair `(a*, b*) ∈ Fˣ × F` matches
   `f₂^(R₀)(P' m)` on `{i₁}ᶜ`;
2. Among five distinct indices `rest : Fin 5 → {i₁}ᶜ`, at least one `j` has `P' j` affine and
   `[2] P'_j ≠ [2] R₀`, and there exists `l ∉ {i₁, j}` with `P'_l ≠ τ_{P'_j}(R₀)` so the `2×2`
   system `(i₁, l)` on `U₂^(P'_j)` uniquely resolves `D'`;
3. For any effective divisor `Ĝ` supported on rational points and avoiding `D'` whose `C^(2)`
   support tests (`prop:supp_G_fast`) and multiplicity tests match `C`, `Ĝ = G'`. -/
theorem recoverEquivalentKey_no_hints {ι : Type*} [PerfectField F] [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hG_supp : ∀ Q ∈ G.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R)
    (hlow : 5 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 < (Fintype.card ι : ℤ))
    (i₁ : ι) (rest : Fin 5 → ({i₁}ᶜ : Set ι)) (hrest : Function.Injective rest)
    {α β : F} (hns : W.toAffine.Nonsingular α β) :
    let R₀ : W.toAffine.Point := .some α β hns
    let R : W.toAffine.Point := R₀ - P i₁
    let σ := translation W (Point.equivBaseChangeSelf W (-R))
    let P' : ι → W.toAffine.Point := autPointAct W σ ∘ P
    let G' : TauCeti.Divisor F W.toAffine.FunctionField := autDivisorAct W σ G
    have hG' : ∀ i, G'.coeff (ellipticPlace W (P' i)) = 0 :=
      autDivisorAct_coeff_autPointAct W σ P G hG
    let U₂ (i₀ : ι) := Submodule.schurConductor
      (Submodule.schurConductor (TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀)
        (Submodule.schurSquare (TauCeti.shortenAt (ellipticGoppaCode W P G hG) i₀)))
      (TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀)
    P' i₁ = R₀ ∧
    ellipticGoppaCode W P' G' hG' = ellipticGoppaCode W P G hG ∧
    0 ≤ G' ∧
    TauCeti.Divisor.degree G' = TauCeti.Divisor.degree G ∧
    (∃ g₁ ∈ U₂ i₁, g₁ ∉ Submodule.span F ({(1 : ({i₁}ᶜ : Set ι) → F)}) ∧
      ∃ ab₁ : F × F, ab₁.1 ≠ 0 ∧
        (∀ m : ({i₁}ᶜ : Set ι), ab₁.1 * g₁ m + ab₁.2 = rrDoublePolePointEval W α β (P' m.1)) ∧
      ∃ k : Fin 5, let j := (rest k).1;
        have hj1 : i₁ ≠ j := Ne.symm (rest k).2
        (2 : ℤ) • P' j ≠ (2 : ℤ) • R₀ ∧
        ∃ (αj βj : F) (hnsj : W.toAffine.Nonsingular αj βj), P' j = .some αj βj hnsj ∧
          ∃ (l : ι), l ≠ i₁ ∧ ∃ (hlj : l ≠ j), P' l ≠ rrInvolution W (P' j) R₀ ∧
            ∃ gj ∈ U₂ j, gj ∉ Submodule.span F ({(1 : ({j}ᶜ : Set ι) → F)}) ∧
              ∃! ab' : F × F,
                ab'.1 * gj ⟨i₁, hj1⟩ + ab'.2 = rrDoublePolePointEval W αj βj R₀ ∧
                ab'.1 * gj ⟨l, hlj⟩ + ab'.2 = rrDoublePolePointEval W αj βj (P' l) ∧
                ∀ (m : ι) (hm1 : m ≠ i₁) (hmj : m ≠ j),
                  {Q : W.toAffine.Point | Q ≠ R₀ ∧
                    rrDoublePolePointEval W α β Q = ab₁.1 * g₁ ⟨m, hm1⟩ + ab₁.2} ∩
                  {Q : W.toAffine.Point | Q ≠ P' j ∧
                    rrDoublePolePointEval W αj βj Q = ab'.1 * gj ⟨m, hmj⟩ + ab'.2} = {P' m}) ∧
    (∀ (Ghat : TauCeti.Divisor F W.toAffine.FunctionField),
      0 ≤ Ghat →
      (∀ Q ∈ Ghat.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R) →
      (∀ Q : W.toAffine.Point,
        (1 ≤ Ghat.coeff (ellipticPlace W Q) ↔ 1 ≤ G'.coeff (ellipticPlace W Q))) →
      (∀ Q : W.toAffine.Point, ∀ s : ℕ, 2 ≤ s →
        ((s : ℤ) ≤ Ghat.coeff (ellipticPlace W Q) ↔ (s : ℤ) ≤ G'.coeff (ellipticPlace W Q))) →
      Ghat = G') := by
  classical
  intro R₀ R σ P' G' hG' U₂
  have hP'inj : Function.Injective P' := (autPointAct W σ).injective.comp hPinj
  have hP'i₁ : P' i₁ = R₀ := by
    dsimp only [P', Function.comp_apply, σ, R]
    rw [autPointAct_translation_neg, add_sub_cancel]
  have hcode : ellipticGoppaCode W P' G' hG' = ellipticGoppaCode W P G hG :=
    ellipticGoppaCode_aut_eq W σ P G hG
  have hG'0 : 0 ≤ G' := (autDivisorAct_nonneg_iff W σ G).mpr hG_nonneg
  have hG'deg : TauCeti.Divisor.degree G' = TauCeti.Divisor.degree G :=
    degree_autDivisorAct W σ G
  refine ⟨hP'i₁, hcode, hG'0, hG'deg, ?_, ?_⟩
  · have hlow' : 5 ≤ TauCeti.Divisor.degree G' := hG'deg ▸ hlow
    have hhigh' : 2 * TauCeti.Divisor.degree G' + 2 ≤ (Fintype.card ι : ℤ) := by omega
    have hn4 : 4 ≤ Fintype.card ι := by omega
    have hU_eq : ∀ i₀ : ι, U₂ i₀ = pFiltrationU W P' hP'inj i₀ 2 := fun i₀ ↦ by
      dsimp only [U₂]
      rw [← hcode]
      exact (pFiltration_recover_U2_V2 W P' hP'inj hG' i₀ hlow' hhigh').2.1
    obtain ⟨g₁, hg₁, hg₁c⟩ :=
      exists_mem_pFiltrationU_two_notMem_span_one W P' hP'inj i₁ hn4 hns hP'i₁
    obtain ⟨u₁, v₁, hg₁_eq⟩ := (mem_pFiltrationU_two_iff W P' hP'inj i₁ hns hP'i₁ g₁).mp hg₁
    have hu₁ : u₁ ≠ 0 := fun hu0 ↦ hg₁c (Submodule.mem_span_singleton.mpr
      ⟨v₁, funext fun j ↦ by simp [hg₁_eq j, hu0]⟩)
    let ab₁ : F × F := (u₁⁻¹, -(u₁⁻¹ * v₁))
    have hab₁_spec : ∀ m : ({i₁}ᶜ : Set ι),
        ab₁.1 * g₁ m + ab₁.2 = rrDoublePolePointEval W α β (P' m.1) := fun m ↦ by
      dsimp only [ab₁]
      rw [hg₁_eq m]
      field_simp [hu₁]
      ring
    have hrest_inj : Function.Injective (fun k : Fin 5 ↦ P' (rest k).1) :=
      fun k₁ k₂ h ↦ hrest (Subtype.ext (hP'inj h))
    have hrest_ne : ∀ k : Fin 5, P' (rest k).1 ≠ R₀ := fun k h ↦
      (rest k).2 (hP'inj (h.trans hP'i₁.symm))
    obtain ⟨k, hk0, hk2⟩ := exists_ne_zero_and_two_zsmul_ne_of_five_distinct W R₀
      (fun k ↦ P' (rest k).1) hrest_inj hrest_ne
    set j := (rest k).1
    have hj1 : i₁ ≠ j := Ne.symm (rest k).2
    rcases hpj : P' j with _ | ⟨αj, βj, hnsj⟩
    · exact absurd hpj hk0
    have hex_l : ∃ l : ι, l ≠ i₁ ∧ l ≠ j ∧ P' l ≠ rrInvolution W (P' j) R₀ := by
      let S : Finset ι := {i₁, j}
      have hScard : S.card ≤ 2 := Finset.card_le_two
      have hcard_lt : 2 < Fintype.card ι := by omega
      have h3 : S.card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        omega
      obtain ⟨l₁, _, hl₁⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
      have hl1_1 : l₁ ≠ i₁ := fun h ↦ hl₁ (by simp [S, h])
      have hl1_j : l₁ ≠ j := fun h ↦ hl₁ (by simp [S, h])
      by_cases hτ₁ : P' l₁ ≠ rrInvolution W (P' j) R₀
      · exact ⟨l₁, hl1_1, hl1_j, hτ₁⟩
      · have hl₁_eq : P' l₁ = rrInvolution W (P' j) R₀ := not_ne_iff.mp hτ₁
        let S2 : Finset ι := {i₁, j, l₁}
        have hS2card : S2.card ≤ 3 :=
          Finset.card_le_three
        have h4 : S2.card < (Finset.univ : Finset ι).card := by
          rw [Finset.card_univ]
          omega
        obtain ⟨l₂, _, hl₂⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
        have hl2_1 : l₂ ≠ i₁ := fun h ↦ hl₂ (by simp [S2, h])
        have hl2_j : l₂ ≠ j := fun h ↦ hl₂ (by simp [S2, h])
        have hl2_l1 : l₂ ≠ l₁ := fun h ↦ hl₂ (by simp [S2, h])
        exact ⟨l₂, hl2_1, hl2_j, fun hτ₂ ↦ hl2_l1 (hP'inj (hτ₂.trans hl₁_eq.symm))⟩
    obtain ⟨l, hl1, hlj, hlτ⟩ := hex_l
    obtain ⟨gj, hgj, hgjc⟩ :=
      exists_mem_pFiltrationU_two_notMem_span_one W P' hP'inj j hn4 hnsj hpj
    obtain ⟨uj, vj, hgj_eq⟩ := (mem_pFiltrationU_two_iff W P' hP'inj j hnsj hpj gj).mp hgj
    have huj : uj ≠ 0 := fun hu0 ↦ hgjc (Submodule.mem_span_singleton.mpr
      ⟨vj, funext fun m ↦ by simp [hgj_eq m, hu0]⟩)
    have hadd_ne : P' i₁ + P' l ≠ (2 : ℤ) • P' j := by
      intro hadd
      apply hlτ
      rw [hP'i₁] at hadd
      rw [rrInvolution_apply]
      exact eq_sub_iff_add_eq'.mpr hadd
    have huniq := (unique_linear_normalization_iff W P' hP'inj j hnsj hpj huj vj
      (j₁ := ⟨i₁, hj1⟩) (j₂ := ⟨l, hlj⟩)
      (by intro h; exact hl1 (congrArg Subtype.val h).symm)).mpr hadd_ne
    refine ⟨g₁, (hU_eq i₁) ▸ hg₁, hg₁c, ab₁, inv_ne_zero hu₁, hab₁_spec,
      k, hk2, αj, βj, hnsj, hpj, l, hl1, hlj, hlτ, gj, (hU_eq j) ▸ hgj, hgjc, ?_⟩
    refine ⟨(uj⁻¹, -(uj⁻¹ * vj)), ?_, ?_⟩
    · refine ⟨?_, ?_, fun m hm1 hmj ↦ ?_⟩
      · rw [hgj_eq ⟨i₁, hj1⟩, hP'i₁]; field_simp [huj]; ring
      · rw [hgj_eq ⟨l, hlj⟩]; field_simp [huj]; ring
      · have hm1' : P' m ≠ R₀ := hP'i₁ ▸ hP'inj.ne hm1
        have hmj' : P' m ≠ .some αj βj hnsj := hpj ▸ hP'inj.ne hmj
        have heq1 : ab₁.1 * g₁ ⟨m, hm1⟩ + ab₁.2 = rrDoublePolePointEval W α β (P' m) :=
          hab₁_spec ⟨m, hm1⟩
        have heq2 : uj⁻¹ * gj ⟨m, hmj⟩ + -(uj⁻¹ * vj) = rrDoublePolePointEval W αj βj (P' m) := by
          rw [hgj_eq ⟨m, hmj⟩]; field_simp [huj]; ring
        have hS1 : {Q : W.toAffine.Point | Q ≠ R₀ ∧
            rrDoublePolePointEval W α β Q = ab₁.1 * g₁ ⟨m, hm1⟩ + ab₁.2} =
            {P' m, rrInvolution W R₀ (P' m)} := by
          rw [heq1]
          simpa only [one_mul, add_zero] using
            fibre_rrDoublePolePointEval_eq W hns one_ne_zero 0 hm1'
        have hS2 : {Q : W.toAffine.Point | Q ≠ P' j ∧
            rrDoublePolePointEval W αj βj Q = uj⁻¹ * gj ⟨m, hmj⟩ + -(uj⁻¹ * vj)} =
            {P' m, rrInvolution W (P' j) (P' m)} := by
          rw [heq2, hpj]
          simpa only [one_mul, add_zero] using
            fibre_rrDoublePolePointEval_eq W hnsj one_ne_zero 0 hmj'
        rw [hS1, hS2]
        exact candidateFibreSet_inter_eq_singleton W hk2.symm (P' m)
    · rintro ⟨a', b'⟩ ⟨ha1, ha2, _⟩
      rw [← hP'i₁] at ha1
      rw [hgj_eq ⟨i₁, hj1⟩] at ha1
      rw [hgj_eq ⟨l, hlj⟩] at ha2
      exact huniq.unique ⟨ha1, ha2⟩ ⟨by dsimp only; field_simp [huj]; ring,
        by dsimp only; field_simp [huj]; ring⟩
  · intro Ghat hGhat0 hsupp hsuppeq hmulteq
    have hG'_supp : ∀ Q ∈ G'.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R := by
      intro Q hQ
      have hQ0 : G'.coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
      have hQ0' : G.coeff (σ⁻¹ • Q) ≠ 0 := by
        have := autDivisorAct_coeff_smul W σ G (σ⁻¹ • Q)
        rw [smul_inv_smul] at this
        intro hzero
        exact hQ0 (this.trans hzero)
      obtain ⟨R₀', hR₀'⟩ := hG_supp (σ⁻¹ • Q) (Finsupp.mem_support_iff.mpr hQ0')
      refine ⟨autPointAct W σ R₀', ?_⟩
      rw [ellipticPlace_autPointAct, ← hR₀', smul_inv_smul]
    ext Q
    rcases eq_or_ne (Ghat.coeff Q) 0 with h0a | hna
    · rcases eq_or_ne (G'.coeff Q) 0 with h0b | hnb
      · exact h0a.trans h0b.symm
      · have hQb : 0 < G'.coeff Q := lt_of_le_of_ne (hG'0 Q) (Ne.symm hnb)
        obtain ⟨R', rfl⟩ := hG'_supp Q (Finsupp.mem_support_iff.mpr hnb)
        have hQa := (hsuppeq R').mpr (by omega)
        omega
    · have hQa : 0 < Ghat.coeff Q := lt_of_le_of_ne (hGhat0 Q) (Ne.symm hna)
      obtain ⟨R', rfl⟩ := hsupp Q (Finsupp.mem_support_iff.mpr hna)
      have hQb : 1 ≤ G'.coeff (ellipticPlace W R') := (hsuppeq R').mp (by omega)
      rcases eq_or_ne (Ghat.coeff (ellipticPlace W R')) 1 with hk1 | hk1
      · have hle2 : ¬ (2 : ℤ) ≤ G'.coeff (ellipticPlace W R') := fun h2 ↦ by
          have := (hmulteq R' 2 le_rfl).mpr h2
          omega
        change (Ghat.coeff (ellipticPlace W R') : ℤ) = G'.coeff (ellipticPlace W R')
        omega
      · have h2a : 2 ≤ (Ghat.coeff (ellipticPlace W R')).toNat := by omega
        have h2b := (hmulteq R' _ h2a).mp (by omega)
        have hgt : ¬ ((Ghat.coeff (ellipticPlace W R')).toNat + 1 : ℤ) ≤
            G'.coeff (ellipticPlace W R') := fun h ↦ by
          have := (hmulteq R' _ (by omega : 2 ≤ (Ghat.coeff (ellipticPlace W R')).toNat + 1)).mpr h
          omega
        change (Ghat.coeff (ellipticPlace W R') : ℤ) = G'.coeff (ellipticPlace W R')
        omega

/-- **Complete equivalent-key recovery without hints (`th:my_attack_no_hints`,
`alg:attack_no_hints`, L1031–1169)** without caller-supplied hint indices:
from `W`, `C = C_L(D, G)` (`5 ≤ deg G`, `2 * deg G + 2 < n`), and an arbitrary affine point
`R₀ = (α, β)` and index `i₁`, translating by `R = R₀ - P i₁` recovers an equivalent key
`(P', G')` on `W` with `P' i₁ = R₀` via `U₂` normalizations and code-membership tests in `C^(2)`
and `C` up to order `dim C + 1`. -/
theorem recoverEquivalentKey_no_hints_complete {ι : Type*} [PerfectField F] [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hG_nonneg : 0 ≤ G)
    (hG_supp : ∀ Q ∈ G.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R)
    (hlow : 5 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 < (Fintype.card ι : ℤ))
    (i₁ : ι) {α β : F} (hns : W.toAffine.Nonsingular α β) :
    let C := ellipticGoppaCode W P G hG
    let k := Module.finrank F C
    let R₀ : W.toAffine.Point := .some α β hns
    let R : W.toAffine.Point := R₀ - P i₁
    let σ := translation W (Point.equivBaseChangeSelf W (-R))
    let P' : ι → W.toAffine.Point := autPointAct W σ ∘ P
    let G' : TauCeti.Divisor F W.toAffine.FunctionField := autDivisorAct W σ G
    have hG' : ∀ i, G'.coeff (ellipticPlace W (P' i)) = 0 :=
      autDivisorAct_coeff_autPointAct W σ P G hG
    let U₂ (i₀ : ι) := Submodule.schurConductor
      (Submodule.schurConductor (TauCeti.punctureAt C i₀)
        (Submodule.schurSquare (TauCeti.shortenAt C i₀)))
      (TauCeti.punctureAt C i₀)
    P' i₁ = R₀ ∧
    ellipticGoppaCode W P' G' hG' = C ∧
    0 ≤ G' ∧
    TauCeti.Divisor.degree G' = TauCeti.Divisor.degree G ∧
    (∃ g₁ ∈ U₂ i₁, g₁ ∉ Submodule.span F ({(1 : ({i₁}ᶜ : Set ι) → F)}) ∧
      ∃ ab₁ : F × F, ab₁.1 ≠ 0 ∧
        (∀ m : ({i₁}ᶜ : Set ι), ab₁.1 * g₁ m + ab₁.2 = rrDoublePolePointEval W α β (P' m.1)) ∧
      ∃ (j : ι) (hj1 : i₁ ≠ j),
        (2 : ℤ) • P' j ≠ (2 : ℤ) • R₀ ∧
        ∃ (αj βj : F) (hnsj : W.toAffine.Nonsingular αj βj), P' j = .some αj βj hnsj ∧
          ∃ (l : ι), l ≠ i₁ ∧ ∃ (hlj : l ≠ j), P' l ≠ rrInvolution W (P' j) R₀ ∧
            ∃ gj ∈ U₂ j, gj ∉ Submodule.span F ({(1 : ({j}ᶜ : Set ι) → F)}) ∧
              ∃! ab' : F × F,
                ab'.1 * gj ⟨i₁, hj1⟩ + ab'.2 = rrDoublePolePointEval W αj βj R₀ ∧
                ab'.1 * gj ⟨l, hlj⟩ + ab'.2 = rrDoublePolePointEval W αj βj (P' l) ∧
                ∀ (m : ι) (hm1 : m ≠ i₁) (hmj : m ≠ j),
                  {Q : W.toAffine.Point | Q ≠ R₀ ∧
                    rrDoublePolePointEval W α β Q = ab₁.1 * g₁ ⟨m, hm1⟩ + ab₁.2} ∩
                  {Q : W.toAffine.Point | Q ≠ P' j ∧
                    rrDoublePolePointEval W αj βj Q = ab'.1 * gj ⟨m, hmj⟩ + ab'.2} = {P' m}) ∧
    (∀ (Ghat : TauCeti.Divisor F W.toAffine.FunctionField),
      0 ≤ Ghat →
      (∀ i, Ghat.coeff (ellipticPlace W (P' i)) = 0) →
      (∀ Q ∈ Ghat.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R) →
      (∀ Q : W.toAffine.Point, Ghat.coeff (ellipticPlace W Q) ≤ (k : ℤ)) →
      (∀ {αq βq : F} (hnsq : W.toAffine.Nonsingular αq βq)
          (_hqP : ∀ i, P' i ≠ .some αq βq hnsq)
          (hf₂ : ∀ i, rrDoublePoleFn W αq βq ∈ (ellipticPlace W (P' i)).integers),
        1 ≤ Ghat.coeff (ellipticPlace W (.some αq βq hnsq)) ↔
          ellipticEvalVec W P' (rrDoublePoleFn W αq βq) hf₂ ∈ C.schurSquare) →
      (∀ (_h0P : ∀ i, P' i ≠ 0)
          (hx : ∀ i, W.toAffine.genericX ∈ (ellipticPlace W (P' i)).integers),
        1 ≤ Ghat.coeff (ellipticPlace W 0) ↔
          ellipticEvalVec W P' W.toAffine.genericX hx ∈ C.schurSquare) →
      (∀ {αq βq : F} (hnsq : W.toAffine.Nonsingular αq βq)
          (_hqP : ∀ i, P' i ≠ .some αq βq hnsq) {s : ℕ}, 2 ≤ s → s ≤ k + 1 →
          ∀ (hfs : ∀ i, singlePointBasisFn W αq βq s ∈ (ellipticPlace W (P' i)).integers),
        (s : ℤ) ≤ Ghat.coeff (ellipticPlace W (.some αq βq hnsq)) ↔
          ellipticEvalVec W P' (singlePointBasisFn W αq βq s) hfs ∈ C) →
      (∀ (_h0P : ∀ i, P' i ≠ 0) {s : ℕ}, 2 ≤ s → s ≤ k + 1 →
          ∀ (hfs : ∀ i, infinityBasisFn W s ∈ (ellipticPlace W (P' i)).integers),
        (s : ℤ) ≤ Ghat.coeff (ellipticPlace W 0) ↔
          ellipticEvalVec W P' (infinityBasisFn W s) hfs ∈ C) →
      Ghat = G') := by
  classical
  intro C k R₀ R σ P' G' hG' U₂
  have h13 : 13 ≤ Fintype.card ι := by omega
  have hcompl : 12 ≤ Fintype.card ({i₁}ᶜ : Set ι) := by
    have hc : Fintype.card ({i₁}ᶜ : Set ι) = Fintype.card ι - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₁} x),
        Fintype.card_subtype_compl]
      simp
    omega
  have h5_le : 5 ≤ Fintype.card ({i₁}ᶜ : Set ι) := by omega
  let equivC : Fin (Fintype.card ({i₁}ᶜ : Set ι)) ≃ ({i₁}ᶜ : Set ι) :=
    (Fintype.equivFin ({i₁}ᶜ : Set ι)).symm
  let rest : Fin 5 → ({i₁}ᶜ : Set ι) := fun r ↦ equivC (Fin.castLE h5_le r)
  have hrest : Function.Injective rest := equivC.injective.comp (Fin.castLE_injective h5_le)
  have hbase := recoverEquivalentKey_no_hints W P hPinj hG hG_nonneg hG_supp hlow hhigh i₁ rest
    hrest hns
  rcases hbase with ⟨hP'i₁, hcode, hG'0, hG'deg,
    ⟨g₁, hg₁, hg₁c, ab₁, hab₁, hab₁_spec, t, hk2, αj, βj, hnsj, hpj,
      l, hl1, hlj, hlτ, gj, hgj, hgjc, hab'⟩, hGuniq⟩
  refine ⟨hP'i₁, hcode, hG'0, hG'deg,
    ⟨g₁, hg₁, hg₁c, ab₁, hab₁, hab₁_spec, (rest t).1, Ne.symm (rest t).2, hk2,
      αj, βj, hnsj, hpj, l, hl1, hlj, hlτ, gj, hgj, hgjc, hab'⟩, ?_⟩
  intro Ghat hGhat0 hGhatP hGhatSupp hGhatBound hTestAff2 hTestInf2 hTestAffS hTestInfS
  have hP'inj : Function.Injective P' := (autPointAct W σ).injective.comp hPinj
  have hk_eq : (k : ℤ) = TauCeti.Divisor.degree G' := by
    dsimp only [k, C, G']; rw [hG'deg]
    exact intCast_finrank_ellipticGoppaCode_of_degree_lt W hPinj hG (by omega) (by omega)
  have hG'low : 3 ≤ TauCeti.Divisor.degree G' := by dsimp only [G']; rw [hG'deg]; omega
  have hG'high : 2 * TauCeti.Divisor.degree G' + 2 < (Fintype.card ι : ℤ) := by
    dsimp only [G']; rw [hG'deg]; omega
  refine hGuniq Ghat hGhat0 hGhatSupp ?_ ?_
  · intro Q
    by_cases hQP : ∃ i, P' i = Q
    · obtain ⟨i, rfl⟩ := hQP; rw [hGhatP i, hG' i]
    · push Not at hQP
      rcases Q with _ | ⟨αq, βq, hnsq⟩
      · have h0P : ∀ i, P' i ≠ 0 := hQP
        have hx : ∀ i, W.toAffine.genericX ∈ (ellipticPlace W (P' i)).integers := fun i ↦
          TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (by
            rw [WeilDivisor.coeff_zsmul,
              WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (h0P i)), mul_zero])
            (genericX_mem_riemannRochSpace_two W)
        change (1 : ℤ) ≤ Ghat.coeff (ellipticPlace W 0) ↔ (1 : ℤ) ≤ G'.coeff (ellipticPlace W 0)
        rw [hTestInf2 h0P hx]; dsimp only [C]; rw [← hcode]
        exact eval_genericX_mem_schurSquare_iff W hP'inj hG' hG'0 hG'low hG'high h0P
      · have hqP : ∀ i, P' i ≠ .some αq βq hnsq := hQP
        have hf₂ : ∀ i, rrDoublePoleFn W αq βq ∈ (ellipticPlace W (P' i)).integers := fun i ↦
          rrDoublePoleFn_mem_integers_of_ne W hnsq ((ellipticPlace_injective W).ne (hqP i))
        rw [hTestAff2 hnsq hqP hf₂]; dsimp only [C]; rw [← hcode]
        exact eval_rrDoublePoleFn_mem_schurSquare_iff W hP'inj hG' hG'0 hG'low hG'high hnsq hqP
  · intro Q s hs2
    by_cases hQP : ∃ i, P' i = Q
    · obtain ⟨i, rfl⟩ := hQP; rw [hGhatP i, hG' i]
    · push Not at hQP
      by_cases hsle : s ≤ k + 1
      · have hdeg_lt : TauCeti.Divisor.degree G' + (s : ℤ) < (Fintype.card ι : ℤ) := by omega
        rcases Q with _ | ⟨αq, βq, hnsq⟩
        · have h0P : ∀ i, P' i ≠ 0 := hQP
          have hfs : ∀ i, infinityBasisFn W s ∈ (ellipticPlace W (P' i)).integers := fun i ↦
            TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (by
              rw [WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (h0P i)),
                mul_zero])
              (infinityBasisFn_mem_riemannRochSpace W hs2)
          change (s : ℤ) ≤ Ghat.coeff (ellipticPlace W 0) ↔
            (s : ℤ) ≤ G'.coeff (ellipticPlace W 0)
          rw [hTestInfS h0P hs2 hsle hfs]; dsimp only [C]; rw [← hcode]
          exact eval_infinityBasisFn_mem_ellipticGoppaCode_iff W hP'inj hG' hG'0 h0P hs2 hdeg_lt
        · have hqP : ∀ i, P' i ≠ .some αq βq hnsq := hQP
          have hfs : ∀ i, singlePointBasisFn W αq βq s ∈ (ellipticPlace W (P' i)).integers :=
            fun i ↦ TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (by
              rw [WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne (hqP i)),
                mul_zero])
              (singlePointBasisFn_mem_riemannRochSpace W hnsq hs2 le_rfl)
          rw [hTestAffS hnsq hqP hs2 hsle hfs]; dsimp only [C]; rw [← hcode]
          exact eval_singlePointBasisFn_mem_ellipticGoppaCode_iff W hP'inj hG' hG'0 hnsq hqP
            hs2 hdeg_lt
      · have hG'le : G'.coeff (ellipticPlace W Q) ≤ (k : ℤ) := by
          rw [hk_eq]; exact TauCeti.Divisor.coeff_le_degree W.toAffine.isFunctionField hG'0 _
        have hGhat_le := hGhatBound Q
        change (s : ℤ) ≤ Ghat.coeff (ellipticPlace W Q) ↔ (s : ℤ) ≤ G'.coeff (ellipticPlace W Q)
        constructor <;> intro h <;> omega

end AttackWithoutHints

/-! ### 4. Expected-complexity Hasse bound and usable fraction (`rem:expected_complexity`,
`rem:number_of_codes`) -/

section ComplexityRemarks

variable {F : Type*} [Field F]

/-- Hasse rational-point bounds (`Attack.tex:299–300`):
`q + 1 - ⌊2 √q⌋ ≤ |E(F)| ≤ q + 1 + ⌊2 √q⌋`. -/
theorem card_ellipticPoint_hasse_floor_bounds [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    let q : ℤ := Nat.card F
    let N : ℤ := Nat.card W.toAffine.Point
    q + 1 - ⌊2 * Real.sqrt (q : ℝ)⌋ ≤ N ∧ N ≤ q + 1 + ⌊2 * Real.sqrt (q : ℝ)⌋ := by
  intro q N
  have hhasse : ((N : ℝ) - ((q : ℝ) + 1)) ^ 2 ≤ 4 * (q : ℝ) := by
    exact_mod_cast WeierstrassCurve.hasse_bound W
  have hq_nonneg : (0 : ℝ) ≤ q := by dsimp only [q]; positivity
  have hhasse_sq : ((N : ℝ) - ((q : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    have h4 : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hq_nonneg]; ring
    linarith
  have habs : abs ((N : ℝ) - ((q : ℝ) + 1)) ≤ 2 * Real.sqrt (q : ℝ) :=
    (sq_le_sq.mp hhasse_sq).trans_eq (abs_of_nonneg (by positivity))
  have hup := Int.le_floor.mpr (show ((N - (q + 1) : ℤ) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) by
    push_cast; exact (le_abs_self _).trans habs)
  have hdn := Int.le_floor.mpr (show ((q + 1 - N : ℤ) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) by
    push_cast
    rw [show (q : ℝ) + 1 - (N : ℝ) = -((N : ℝ) - ((q : ℝ) + 1)) by ring]
    exact (neg_le_abs _).trans habs)
  exact ⟨by omega, by omega⟩

/-- Hasse upper bound on the survival ratio `ρ = |V| / q` (`rem:expected_complexity`,
`eq:rho_bound`, L1121–1124): `|V| / q ≤ 1/2 + 1/√q + 3/(2q)`. -/
theorem noHintsValueSet_ratio_le_hasse_bound [DecidableEq F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] {α β : F} (hns : W.toAffine.Nonsingular α β) :
    let q : ℝ := Nat.card F
    ((noHintsValueSet W α β hns).card : ℝ) / q ≤ 1 / 2 + 1 / Real.sqrt q + 3 / (2 * q) := by
  intro q
  have hq_pos_nat : 0 < Nat.card F := Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
  have hq_pos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast hq_pos_nat
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hhasse : ((Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1)) ^ 2 ≤
      4 * (Nat.card F : ℝ) := by
    exact_mod_cast WeierstrassCurve.hasse_bound W
  have hhasse_sq : ((Nat.card W.toAffine.Point : ℝ) - (q + 1)) ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
    have h4 : (2 * Real.sqrt q) ^ 2 = 4 * q := by rw [mul_pow, Real.sq_sqrt hq_pos.le]; ring
    dsimp only [q] at *; linarith
  have hN_le : (Nat.card W.toAffine.Point : ℝ) ≤ q + 1 + 2 * Real.sqrt q := by
    have habs : abs ((Nat.card W.toAffine.Point : ℝ) - (q + 1)) ≤ 2 * Real.sqrt q :=
      (sq_le_sq.mp hhasse_sq).trans_eq (abs_of_nonneg (by positivity))
    linarith [(le_abs_self ((Nat.card W.toAffine.Point : ℝ) - (q + 1))).trans habs]
  have hN2_le : (Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) : ℝ) ≤ 4 := by
    exact_mod_cast WeierstrassCurve.natCard_torsionBy_two_le W
  have hV_eq : 2 * ((noHintsValueSet W α β hns).card : ℝ) + 2 =
      (Nat.card W.toAffine.Point : ℝ) +
        (Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) : ℝ) := by
    exact_mod_cast (card_noHintsValueSet W hns).1
  have hV_le : ((noHintsValueSet W α β hns).card : ℝ) ≤ q / 2 + Real.sqrt q + 3 / 2 := by
    linarith
  have hinv_sqrt : Real.sqrt q / q = 1 / Real.sqrt q := by
    field_simp [hsqrt_pos.ne', hq_pos.ne']; exact Real.sq_sqrt hq_pos.le
  calc ((noHintsValueSet W α β hns).card : ℝ) / q
      ≤ (q / 2 + Real.sqrt q + 3 / 2) / q := div_le_div_of_nonneg_right hV_le hq_pos.le
    _ = 1 / 2 + Real.sqrt q / q + 3 / (2 * q) := by field_simp [hq_pos.ne']
    _ = 1 / 2 + 1 / Real.sqrt q + 3 / (2 * q) := by rw [hinv_sqrt]

/-- For `q ≥ 64`, `ρ = |V| / q < 2/3` and expected tests per incorrect pair `(1 - ρ)⁻¹ ≤ 3`
(`rem:expected_complexity`, L1125). -/
theorem noHintsValueSet_ratio_lt_two_thirds_of_le [DecidableEq F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hq64 : 64 ≤ Nat.card F) :
    let ρ : ℝ := ((noHintsValueSet W α β hns).card : ℝ) / (Nat.card F : ℝ)
    ρ < 2 / 3 ∧ (1 - ρ)⁻¹ ≤ 3 := by
  intro ρ
  have hbound := noHintsValueSet_ratio_le_hasse_bound W hns
  have hq_ge : (64 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq64
  have hsqrt_ge : 8 ≤ Real.sqrt (Nat.card F : ℝ) := by
    have h64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h64]; exact Real.sqrt_le_sqrt hq_ge
  have h1 : 1 / Real.sqrt (Nat.card F : ℝ) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hsqrt_ge
  have h2 : 3 / (2 * (Nat.card F : ℝ)) ≤ 3 / 128 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hρ_lt : ρ < 2 / 3 := by dsimp only [ρ]; linarith
  refine ⟨hρ_lt, ?_⟩
  have h1_sub : (1 : ℝ) / 3 < 1 - ρ := by linarith
  have hinv : (1 - ρ)⁻¹ < ((1 : ℝ) / 3)⁻¹ := inv_strictAnti₀ (by norm_num) h1_sub
  linarith [show ((1 : ℝ) / 3)⁻¹ = 3 by norm_num]

/-- Usable-position fraction for `Alg. 3` (`rem:number_of_codes`, L1179–1183):
a uniformly chosen position `P_j ≠ R₀` falls in `R₀ + E[2](F)` with probability
`(N₂ - 1)/(N - 1) ≤ 3/(N - 1)`, so `j = 2` succeeds with probability `≥ 1 - 3/(N - 1)`. -/
theorem unusable_noHints_position_fraction_le [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (hN : 2 ≤ Nat.card W.toAffine.Point) :
    let N : ℚ := Nat.card W.toAffine.Point
    let N₂ : ℚ := Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2)
    (N₂ - 1) / (N - 1) ≤ 3 / (N - 1) ∧ 1 - 3 / (N - 1) ≤ 1 - (N₂ - 1) / (N - 1) := by
  intro N N₂
  have hN1 : (0 : ℚ) < N - 1 := by
    have : (2 : ℚ) ≤ N := by dsimp only [N]; exact_mod_cast hN
    linarith
  have hN2 : N₂ ≤ 4 := by
    dsimp only [N₂]; exact_mod_cast WeierstrassCurve.natCard_torsionBy_two_le W
  have hfrac : (N₂ - 1) / (N - 1) ≤ 3 / (N - 1) :=
    div_le_div_of_nonneg_right (by linarith) hN1.le
  exact ⟨hfrac, by linarith⟩

end ComplexityRemarks

end Papers.arxiv_2609_17732

end
