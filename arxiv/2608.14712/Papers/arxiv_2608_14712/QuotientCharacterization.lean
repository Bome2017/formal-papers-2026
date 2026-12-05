module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14712.Characterization
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Basic.Real.Basic

/-!
# Quotient Characterization of the Content Aitchison Distance

Formalizes Lemma `lem:quotient` (`appendix.tex:2886-2893`) of `arXiv:2608.14712v1` under standard
Lean axioms: the attained quotient-minimum formula on $\mathcal{S}^D / {\sim}$, the compositional
isometry onto $(\mathcal{S}^{D-1}, d_A)$, counterexamples to the uncalibrated four-axiom phrasing,
and the repaired five-axiom quotient characterization.

## Main declarations

* `SameContent`, `sameContentSetoid`, `QuotientSimplex`, `isLeast_dA_sameContent`,
  `sInf_dA_sameContent`: content equivalence $p \sim q \iff R_0(p) = R_0(q)$ and attained minimum
  $d_A^\perp(p, q) = \min_{p^* \sim p,\, q^* \sim q} d_A(p^*, q^*)$.
* `quotientDropEquiv`, `quotientContentDist`, `isLeast_quotientContentDist`,
  `sInf_quotientContentDist`, `quotientPerturb`, `quotientPowering`, `quotientInv`,
  `quotientUniform`, `liftContentPerm`, `quotientPermute`: quotient metric and content operations.
* `IsQuotientMetric`, `IsQuotientPerturbInvariant`, `IsQuotientPowerHomog`,
  `IsQuotientParallelogram`, `IsQuotientPermInvariant`: content axioms (A1)–(A5) on the quotient.
* `quotient_characterization`, `quotient_characterization_iff`, `quotient_characterization_unit`,
  `quotient_A1_to_A4_dim_three`, `quotient_A1_to_A4_unique_dim_three`: repaired characterization
  for $D \ge 3$, unit-calibrated uniqueness, and 1D sufficiency of (A1)–(A4) at $D = 3$.
* `anisoContentDist`, `anisoQuotientDist`, `anisoQuotientDist_satisfies_A1_to_A4`,
  `anisoQuotientDist_not_scale_quotientContentDist`, `anisoQuotientDist_counterexample_dim_four`,
  `twice_quotientContentDist_counterexample`: counterexamples ($D \ge 4$ and $D \ge 3$).

## Source correspondence

Formalizes `lem:quotient` (`appendix.tex:2886-2893`) in `arXiv:2608.14712v1`.

## Formalization notes

In `arXiv:2608.14712v1`, Lemma `lem:quotient` (`appendix.tex:2886-2890`) proves the attained
quotient-minimum formula $d_A^\perp(p, q) = \min_{p^* \sim p,\, q^* \sim q} d_A(p^*, q^*)$ and
states that `thm:characterization` on the content simplex characterizes $d_A^\perp$ as *"the
unique metric on the quotient satisfying A1–A4 for content transformations"*. Two hypotheses from
`thm:characterization` are omitted in that summary clause: (1) for $D \ge 4$, omitting content
permutation invariance (A5) allows `anisoQuotientDist` ($\sqrt{2 z_0^2 + z_1^2 + z_2^2}$ at
$D = 4$), which satisfies (A1)–(A4) yet is not proportional to `quotientContentDist`
(`anisoQuotientDist_counterexample_dim_four`); (2) for $D \ge 3$, (A1)–(A5) determine the metric
up to $\kappa > 0$ rather than $\kappa = 1$, witnessed by $2 \, \widetilde{d}_A^\perp$
(`twice_quotientContentDist_counterexample`). Restoring (A5) characterizes $\widetilde{d}_A^\perp$
up to a unique $\kappa > 0$ (`quotient_characterization`) and uniquely once calibrated
(`quotient_characterization_unit`).
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace

/-! ### Content equivalence, quotient carrier, and attained minimum (`lem:quotient`) -/

/-- Content-equivalence relation $p \sim q \iff R_0(p) = R_0(q)$ (`appendix.tex:2887`). -/
def SameContent {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : Prop :=
  sinkDrop hD p = sinkDrop hD q
/-- Unfolding characterization for `SameContent`. -/
@[simp] theorem sameContent_iff {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    SameContent hD p q ↔ sinkDrop hD p = sinkDrop hD q := Iff.rfl

/-- `SameContent hD` is an equivalence relation on `OpenSimplex D`. -/
theorem sameContent_equivalence {D : ℕ} (hD : 2 ≤ D) : Equivalence (SameContent hD) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Setoid on `OpenSimplex D` identifying compositions with equal content subcomposition $R_0$. -/
def sameContentSetoid {D : ℕ} (hD : 2 ≤ D) : Setoid (OpenSimplex D) :=
  ⟨SameContent hD, sameContent_equivalence hD⟩

/-- Quotient space $\mathcal{S}^D / {\sim}$ modulo sink share (`appendix.tex:2887-2888`). -/
abbrev QuotientSimplex (D : ℕ) (hD : 2 ≤ D) : Type := Quotient (sameContentSetoid hD)
/-- Canonical quotient map $\mathcal{S}^D \to \mathcal{S}^D / {\sim}$. -/
abbrev toQuotientSimplex {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : QuotientSimplex D hD :=
  Quotient.mk (sameContentSetoid hD) p
/-- Equality in `QuotientSimplex D hD` holds iff `SameContent hD p q`. -/
@[simp] theorem toQuotientSimplex_eq_iff {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    toQuotientSimplex hD p = toQuotientSimplex hD q ↔ SameContent hD p q := Quotient.eq

/-- Lower bound $d_A^\perp(p, q) \le d_A(p^*, q^*)$ for all $p^* \sim p$ and $q^* \sim q$
(`lem:quotient`, `appendix.tex:2892`). -/
theorem dAc_le_dA_of_sameContent {D : ℕ} (hD : 2 ≤ D) {p q pStar qStar : OpenSimplex D}
    (hp : SameContent hD pStar p) (hq : SameContent hD qStar q) :
    dAc hD p q ≤ dA pStar qStar := by
  have hpyth := dA_sq_eq_dAc_sq_add_balance_sq hD pStar qStar
  rw [dAc_def, (sameContent_iff hD _ _).mp hp, (sameContent_iff hD _ _).mp hq, ← dAc_def] at hpyth
  nlinarith [sq_nonneg (sinkBalance hD pStar - sinkBalance hD qStar),
    dAc_nonneg hD p q, dA_nonneg pStar qStar]

/-- Equality $d_A(p^*, q^*) = d_A^\perp(p, q)$ holds iff $b(p^*) = b(q^*)$. -/
theorem dA_eq_dAc_iff_sinkBalance_eq {D : ℕ} (hD : 2 ≤ D) {p q pStar qStar : OpenSimplex D}
    (hp : SameContent hD pStar p) (hq : SameContent hD qStar q) :
    dA pStar qStar = dAc hD p q ↔ sinkBalance hD pStar = sinkBalance hD qStar := by
  have hpyth := dA_sq_eq_dAc_sq_add_balance_sq hD pStar qStar
  rw [dAc_def, (sameContent_iff hD _ _).mp hp, (sameContent_iff hD _ _).mp hq, ← dAc_def] at hpyth
  refine ⟨fun heq ↦ ?_, fun hbal ↦ ?_⟩
  · rw [heq] at hpyth; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · rw [hbal, sub_self, zero_pow two_ne_zero, add_zero] at hpyth
    nlinarith [dAc_nonneg hD p q, dA_nonneg pStar qStar]

/-- Sink balance can be prescribed arbitrarily while holding the content class fixed
(`appendix.tex:2892`). -/
theorem exists_sameContent_sinkBalance_eq {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) (β : ℝ) :
    ∃ pStar : OpenSimplex D, SameContent hD pStar p ∧ sinkBalance hD pStar = β := by
  let π := sinkDrop hD p; let α := Real.sqrt (((D - 1 : ℕ) : ℝ) / D)
  have hα : 0 < α := Real.sqrt_pos.mpr
    (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hg : 0 < geomMean π.1 := geomMean_pos π.pos
  let c := geomMean π.1 * Real.exp (β / α)
  have hc : 0 < c := mul_pos hg (Real.exp_pos _)
  have hs0 : 0 < c / (1 + c) := div_pos hc (by linarith)
  have hs1 : c / (1 + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨sinkEmbed hD hs0 hs1 π, sinkDrop_sinkEmbed hD hs0 hs1 π, ?_⟩
  rw [sinkBalance_sinkEmbed]; have h1c : 1 + c ≠ 0 := by linarith
  have hratio : (c / (1 + c)) / ((1 - c / (1 + c)) * geomMean π.1) = Real.exp (β / α) := by
    have hsub : 1 - c / (1 + c) = 1 / (1 + c) := by field_simp [h1c]; ring
    rw [hsub]; dsimp only [c]; field_simp [h1c, hg.ne']
  change α * Real.log ((c / (1 + c)) / ((1 - c / (1 + c)) * geomMean π.1)) = β
  rw [hratio, Real.log_exp, mul_div_cancel₀ β hα.ne']

/-- Attainment of the quotient distance minimum (`lem:quotient`, `appendix.tex:2888, 2892`). -/
theorem exists_sameContent_dA_eq_dAc {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    ∃ pStar qStar : OpenSimplex D,
      SameContent hD pStar p ∧ SameContent hD qStar q ∧ dA pStar qStar = dAc hD p q := by
  obtain ⟨pStar, hp, hbp⟩ := exists_sameContent_sinkBalance_eq hD p 0
  obtain ⟨qStar, hq, hbq⟩ := exists_sameContent_sinkBalance_eq hD q 0
  exact ⟨pStar, qStar, hp, hq, (dA_eq_dAc_iff_sinkBalance_eq hD hp hq).mpr (hbp.trans hbq.symm)⟩

/-- **Attained minimum characterization of $d_A^\perp$** (`lem:quotient`, `appendix.tex:2888`). -/
theorem isLeast_dA_sameContent {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    IsLeast { r : ℝ | ∃ pStar qStar : OpenSimplex D,
      SameContent hD pStar p ∧ SameContent hD qStar q ∧ r = dA pStar qStar } (dAc hD p q) := by
  obtain ⟨pStar, qStar, hp, hq, heq⟩ := exists_sameContent_dA_eq_dAc hD p q
  exact ⟨⟨pStar, qStar, hp, hq, heq.symm⟩,
    fun r ⟨p', q', hp', hq', hr⟩ ↦ hr ▸ dAc_le_dA_of_sameContent hD hp' hq'⟩
/-- Infimum formulation $\inf_{p^* \sim p,\, q^* \sim q} d_A(p^*, q^*) = d_A^\perp(p, q)$. -/
theorem sInf_dA_sameContent {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    sInf { r : ℝ | ∃ pStar qStar : OpenSimplex D,
      SameContent hD pStar p ∧ SameContent hD qStar q ∧ r = dA pStar qStar } = dAc hD p q :=
  (isLeast_dA_sameContent hD p q).csInf_eq

/-! ### Quotient compositional operations and bijection with `OpenSimplex (D - 1)` -/

/-- Canonical bijection `QuotientSimplex D hD ≃ OpenSimplex (D - 1)` induced by `sinkDrop hD`. -/
noncomputable def quotientDropEquiv {D : ℕ} (hD : 2 ≤ D) :
    QuotientSimplex D hD ≃ OpenSimplex (D - 1) where
  toFun := Quotient.lift (sinkDrop hD) fun _ _ h ↦ (sameContent_iff hD _ _).mp h
  invFun π := toQuotientSimplex hD
    (sinkEmbed hD (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π)
  left_inv := Quotient.ind fun p ↦
    (toQuotientSimplex_eq_iff hD _ p).mpr (sinkDrop_sinkEmbed hD _ _ (sinkDrop hD p))
  right_inv π := sinkDrop_sinkEmbed hD _ _ π
/-- `quotientDropEquiv` evaluates on `[p]` to `sinkDrop hD p`. -/
@[simp] theorem quotientDropEquiv_mk {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    quotientDropEquiv hD (toQuotientSimplex hD p) = sinkDrop hD p := by
  rw [quotientDropEquiv]; rfl
/-- Right-inverse evaluation of `quotientDropEquiv`. -/
theorem quotientDropEquiv_symm_apply {D : ℕ} (hD : 2 ≤ D) (π : OpenSimplex (D - 1)) :
    quotientDropEquiv hD ((quotientDropEquiv hD).symm π) = π :=
  (quotientDropEquiv hD).apply_symm_apply π

/-- Quotient metric $\widetilde{d}_A^\perp$ on `QuotientSimplex D hD` (`appendix.tex:2887`). -/
noncomputable def quotientContentDist {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) : ℝ :=
  Quotient.liftOn₂ x y (dAc hD) fun _ _ _ _ hp hq ↦ by
    rw [dAc_def, dAc_def, (sameContent_iff hD _ _).mp hp, (sameContent_iff hD _ _).mp hq]
/-- Evaluation of `quotientContentDist` on equivalence classes. -/
@[simp] theorem quotientContentDist_mk {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    quotientContentDist hD (toQuotientSimplex hD p) (toQuotientSimplex hD q) = dAc hD p q := by
  rw [quotientContentDist]; rfl
/-- `quotientDropEquiv` is an isometry onto `(OpenSimplex (D - 1), dA)` (`appendix.tex:2893`). -/
theorem quotientContentDist_eq_dA_equiv {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    quotientContentDist hD x y = dA (quotientDropEquiv hD x) (quotientDropEquiv hD y) := by
  induction x using Quotient.ind; induction y using Quotient.ind; simp [dAc_def]

/-- Pseudometric space structure on `OpenSimplex D` induced by $d_A^\perp$ (`thm:reversal` (iv)). -/
@[instance_reducible]
noncomputable def dAcPseudoMetricSpace {D : ℕ} (hD : 2 ≤ D) :
    PseudoMetricSpace (OpenSimplex D) :=
  PseudoMetricSpace.induced (sinkDrop hD) (aitchisonMetricSpace (D - 1)).toPseudoMetricSpace

/-- Distance under `dAcPseudoMetricSpace` agrees with `dAc`. -/
theorem dAcPseudoMetricSpace_dist {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    @dist (OpenSimplex D) (dAcPseudoMetricSpace hD).toDist p q = dAc hD p q := by
  rw [dAcPseudoMetricSpace]
  exact (aitchisonMetricSpace_dist (sinkDrop hD p) (sinkDrop hD q)).trans (dAc_def hD p q).symm

/-- Genuine metric structure on `QuotientSimplex D hD` descended from `dAc` (`thm:reversal` (iv),
`lem:quotient`). -/
noncomputable instance quotientSimplexMetricSpace {D : ℕ} (hD : 2 ≤ D) :
    MetricSpace (QuotientSimplex D hD) :=
  MetricSpace.induced (quotientDropEquiv hD) (quotientDropEquiv hD).injective
    (aitchisonMetricSpace (D - 1))

/-- Metric distance on `QuotientSimplex D hD` agrees with `quotientContentDist`. -/
theorem quotientSimplex_dist_eq {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    dist x y = quotientContentDist hD x y := by
  change @dist _ (aitchisonMetricSpace (D - 1)).toDist
    (quotientDropEquiv hD x) (quotientDropEquiv hD y) = quotientContentDist hD x y
  rw [aitchisonMetricSpace_dist, quotientContentDist_eq_dA_equiv]

/-- Distance on `QuotientSimplex D hD` evaluates to `dAc hD p q` on equivalence classes. -/
@[simp] theorem quotientSimplex_dist_mk {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    dist (toQuotientSimplex hD p) (toQuotientSimplex hD q) = dAc hD p q := by
  rw [quotientSimplex_dist_eq, quotientContentDist_mk]

/-- Metric isometry $\mathcal{S}^D / {\sim} \simeq_i (\mathcal{S}^{D-1}, d_A)$
(`thm:reversal` (iv), `appendix.tex:423-429`, `appendix.tex:2892-2893`). -/
noncomputable def quotientSimplexIsoEquiv {D : ℕ} (hD : 2 ≤ D) :
    @IsometryEquiv (QuotientSimplex D hD) (OpenSimplex (D - 1))
      inferInstance (aitchisonMetricSpace (D - 1)).toPseudoEMetricSpace :=
  @IsometryEquiv.mk (QuotientSimplex D hD) (OpenSimplex (D - 1))
    inferInstance (aitchisonMetricSpace (D - 1)).toPseudoEMetricSpace
    (quotientDropEquiv hD) (fun _ _ ↦ rfl)

/-- Evaluation of `quotientSimplexIsoEquiv` on quotient classes. -/
@[simp] theorem quotientSimplexIsoEquiv_apply {D : ℕ} (hD : 2 ≤ D) (x : QuotientSimplex D hD) :
    quotientSimplexIsoEquiv hD x = quotientDropEquiv hD x := by
  rw [quotientSimplexIsoEquiv]; rfl

/-- Quotient-class formulation of the attained quotient metric identity. -/
theorem isLeast_quotientContentDist {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    IsLeast
      { r : ℝ | ∃ p q, toQuotientSimplex hD p = x ∧ toQuotientSimplex hD q = y ∧ r = dA p q }
      (quotientContentDist hD x y) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  simpa only [toQuotientSimplex_eq_iff, quotientContentDist_mk] using
    isLeast_dA_sameContent hD p q
/-- Infimum formulation of the quotient metric identity on `QuotientSimplex D hD`. -/
theorem sInf_quotientContentDist {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    sInf { r : ℝ | ∃ p q, toQuotientSimplex hD p = x ∧ toQuotientSimplex hD q = y ∧ r = dA p q } =
      quotientContentDist hD x y := (isLeast_quotientContentDist hD x y).csInf_eq

/-- Content perturbation descending to `QuotientSimplex D hD`. -/
noncomputable def quotientPerturb {D : ℕ} (hD : 2 ≤ D)
    (x y : QuotientSimplex D hD) : QuotientSimplex D hD :=
  Quotient.liftOn₂ x y (fun p q ↦ toQuotientSimplex hD (perturb p q)) fun _ _ _ _ hp hq ↦
    (toQuotientSimplex_eq_iff hD _ _).mpr <| by
      rw [sameContent_iff, sinkDrop_perturb, sinkDrop_perturb,
        (sameContent_iff hD _ _).mp hp, (sameContent_iff hD _ _).mp hq]
/-- `quotientPerturb` on representatives. -/
@[simp] theorem quotientPerturb_mk {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    quotientPerturb hD (toQuotientSimplex hD p) (toQuotientSimplex hD q) =
      toQuotientSimplex hD (perturb p q) := by rw [quotientPerturb]; rfl
/-- `quotientDropEquiv` intertwines `quotientPerturb` with `perturb`. -/
@[simp] theorem quotientDropEquiv_perturb {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    quotientDropEquiv hD (quotientPerturb hD x y) =
      perturb (quotientDropEquiv hD x) (quotientDropEquiv hD y) := by
  induction x using Quotient.ind; induction y using Quotient.ind; simp

/-- Content powering descending to `QuotientSimplex D hD`. -/
noncomputable def quotientPowering {D : ℕ} (hD : 2 ≤ D) (α : ℝ)
    (x : QuotientSimplex D hD) : QuotientSimplex D hD :=
  Quotient.liftOn x (fun p ↦ toQuotientSimplex hD (powering α p)) fun _ _ hp ↦
    (toQuotientSimplex_eq_iff hD _ _).mpr <| by
      rw [sameContent_iff, sinkDrop_powering, sinkDrop_powering, (sameContent_iff hD _ _).mp hp]
/-- `quotientPowering` on representatives. -/
@[simp] theorem quotientPowering_mk {D : ℕ} (hD : 2 ≤ D) (α : ℝ) (p : OpenSimplex D) :
    quotientPowering hD α (toQuotientSimplex hD p) = toQuotientSimplex hD (powering α p) := by
  rw [quotientPowering]; rfl
/-- `quotientDropEquiv` intertwines `quotientPowering` with `powering`. -/
@[simp] theorem quotientDropEquiv_powering {D : ℕ} (hD : 2 ≤ D) (α : ℝ)
    (x : QuotientSimplex D hD) :
    quotientDropEquiv hD (quotientPowering hD α x) = powering α (quotientDropEquiv hD x) := by
  induction x using Quotient.ind; simp

/-- Content inverse descending to `QuotientSimplex D hD`. -/
noncomputable def quotientInv {D : ℕ} (hD : 2 ≤ D) (x : QuotientSimplex D hD) :
    QuotientSimplex D hD := quotientPowering hD (-1) x
/-- `quotientInv` on representatives agrees with `aitchisonInv`. -/
@[simp] theorem quotientInv_mk {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    quotientInv hD (toQuotientSimplex hD p) = toQuotientSimplex hD (aitchisonInv p) := by
  rw [quotientInv, quotientPowering_mk, neg_one_powering_eq_inv]
/-- `quotientDropEquiv` intertwines `quotientInv` with `aitchisonInv`. -/
@[simp] theorem quotientDropEquiv_inv {D : ℕ} (hD : 2 ≤ D) (x : QuotientSimplex D hD) :
    quotientDropEquiv hD (quotientInv hD x) = aitchisonInv (quotientDropEquiv hD x) := by
  rw [quotientInv, quotientDropEquiv_powering, neg_one_powering_eq_inv]

/-- Uniform content equivalence class $[e_D] \in \mathcal{S}^D / {\sim}$. -/
noncomputable def quotientUniform (D : ℕ) (hD : 2 ≤ D) : QuotientSimplex D hD :=
  toQuotientSimplex hD (uniformComp D (by omega))
/-- `quotientDropEquiv` maps `quotientUniform` to `uniformComp (D - 1)`. -/
@[simp] theorem quotientDropEquiv_uniform (D : ℕ) (hD : 2 ≤ D) :
    quotientDropEquiv hD (quotientUniform D hD) = uniformComp (D - 1) (by omega) := by
  rw [quotientUniform, quotientDropEquiv_mk, sinkDrop_uniformComp]

private def liftContentPermFun {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1)))
    (i : Fin D) : Fin D :=
  if _ : i.1 = 0 then ⟨0, by omega⟩ else contentIdx hD (σ ⟨i.1 - 1, by omega⟩)
private lemma liftContentPermFun_inv {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1)))
    (i : Fin D) : liftContentPermFun hD σ (liftContentPermFun hD σ⁻¹ i) = i := by
  by_cases hi : i.1 = 0
  · simp [liftContentPermFun, hi, Fin.ext_iff]
  · have hstep : liftContentPermFun hD σ⁻¹ i = contentIdx hD (σ⁻¹ ⟨i.1 - 1, by omega⟩) := by
      simp [liftContentPermFun, hi]
    rw [hstep, liftContentPermFun]; split_ifs with h0
    · exact False.elim (by rw [val_contentIdx] at h0; omega)
    · have hsub : (⟨(contentIdx hD (σ⁻¹ ⟨i.1 - 1, by omega⟩)).1 - 1, by omega⟩ : Fin (D - 1)) =
          σ⁻¹ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp [val_contentIdx])
      rw [hsub, Equiv.Perm.inv_def, σ.apply_symm_apply]; exact Fin.ext (by simp; omega)

/-- Lift of a content permutation $\sigma \in S_{D-1}$ to $\mathrm{Fin}\,D$ fixing sink `0`. -/
def liftContentPerm {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1))) : Equiv.Perm (Fin D) :=
  ⟨liftContentPermFun hD σ, liftContentPermFun hD σ⁻¹,
    liftContentPermFun_inv hD σ⁻¹, liftContentPermFun_inv hD σ⟩

/-- `sinkDrop` intertwines `permuteComp (liftContentPerm hD σ)` with `permuteComp σ`. -/
@[simp] theorem sinkDrop_permuteComp_liftContentPerm {D : ℕ} (hD : 2 ≤ D)
    (σ : Equiv.Perm (Fin (D - 1))) (p : OpenSimplex D) :
    sinkDrop hD (permuteComp (liftContentPerm hD σ) p) = permuteComp σ (sinkDrop hD p) := by
  ext j
  have h0 : (liftContentPerm hD σ)⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change liftContentPermFun hD σ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩; simp [liftContentPermFun]
  have hc : (liftContentPerm hD σ)⁻¹ (contentIdx hD j) = contentIdx hD (σ⁻¹ j) := by
    change liftContentPermFun hD σ⁻¹ (contentIdx hD j) = contentIdx hD (σ⁻¹ j)
    rw [liftContentPermFun]; split_ifs with hz
    · exact False.elim (by rw [val_contentIdx] at hz; omega)
    · congr 2; exact Fin.ext (by simp [val_contentIdx])
  rw [sinkDrop_apply, permuteComp_apply, permuteComp_apply, permuteComp_apply, hc, h0,
    sinkDrop_apply]

/-- Content permutation action descending to `QuotientSimplex D hD`. -/
noncomputable def quotientPermute {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1)))
    (x : QuotientSimplex D hD) : QuotientSimplex D hD :=
  Quotient.liftOn x (fun p ↦ toQuotientSimplex hD (permuteComp (liftContentPerm hD σ) p))
    fun _ _ hp ↦ (toQuotientSimplex_eq_iff hD _ _).mpr <| by
      rw [sameContent_iff, sinkDrop_permuteComp_liftContentPerm,
        sinkDrop_permuteComp_liftContentPerm, (sameContent_iff hD _ _).mp hp]

/-- `quotientPermute` on representatives. -/
@[simp] theorem quotientPermute_mk {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1)))
    (p : OpenSimplex D) :
    quotientPermute hD σ (toQuotientSimplex hD p) =
      toQuotientSimplex hD (permuteComp (liftContentPerm hD σ) p) := by rw [quotientPermute]; rfl

/-- `quotientDropEquiv` intertwines `quotientPermute` with `permuteComp`. -/
@[simp] theorem quotientDropEquiv_permute {D : ℕ} (hD : 2 ≤ D) (σ : Equiv.Perm (Fin (D - 1)))
    (x : QuotientSimplex D hD) :
    quotientDropEquiv hD (quotientPermute hD σ x) = permuteComp σ (quotientDropEquiv hD x) := by
  induction x using Quotient.ind; simp

/-! ### Quotient axioms (A1)–(A5) for content transformations -/

/-- Quotient axiom (A1): metric axioms on `QuotientSimplex D hD`. -/
def IsQuotientMetric {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) : Prop :=
  (∀ x y, 0 ≤ δQ x y) ∧ (∀ x y, δQ x y = 0 ↔ x = y) ∧
    (∀ x y, δQ x y = δQ y x) ∧ (∀ x y z, δQ x z ≤ δQ x y + δQ y z)
/-- Unfolding characterization for `IsQuotientMetric`. -/
@[simp] theorem isQuotientMetric_iff {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    IsQuotientMetric δQ ↔ (∀ x y, 0 ≤ δQ x y) ∧ (∀ x y, δQ x y = 0 ↔ x = y) ∧
      (∀ x y, δQ x y = δQ y x) ∧ (∀ x y z, δQ x z ≤ δQ x y + δQ y z) := Iff.rfl

/-- Quotient axiom (A2): invariance under `quotientPerturb`. -/
def IsQuotientPerturbInvariant {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) : Prop :=
  ∀ c x y : QuotientSimplex D hD, δQ (quotientPerturb hD c x) (quotientPerturb hD c y) = δQ x y
/-- Unfolding characterization for `IsQuotientPerturbInvariant`. -/
@[simp] theorem isQuotientPerturbInvariant_iff {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    IsQuotientPerturbInvariant δQ ↔ ∀ c x y : QuotientSimplex D hD,
      δQ (quotientPerturb hD c x) (quotientPerturb hD c y) = δQ x y := Iff.rfl

/-- Quotient axiom (A3): absolute homogeneity under `quotientPowering`. -/
def IsQuotientPowerHomog {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) : Prop :=
  ∀ (α : ℝ) (x y : QuotientSimplex D hD),
    δQ (quotientPowering hD α x) (quotientPowering hD α y) = |α| * δQ x y
/-- Unfolding characterization for `IsQuotientPowerHomog`. -/
@[simp] theorem isQuotientPowerHomog_iff {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    IsQuotientPowerHomog δQ ↔ ∀ (α : ℝ) (x y : QuotientSimplex D hD),
      δQ (quotientPowering hD α x) (quotientPowering hD α y) = |α| * δQ x y := Iff.rfl

/-- Quotient axiom (A4): parallelogram law relative to `quotientUniform D hD`. -/
def IsQuotientParallelogram {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) : Prop :=
  ∀ v w : QuotientSimplex D hD,
    δQ (quotientPerturb hD v w) (quotientUniform D hD) ^ 2 +
      δQ (quotientPerturb hD v (quotientInv hD w)) (quotientUniform D hD) ^ 2 =
      2 * δQ v (quotientUniform D hD) ^ 2 + 2 * δQ w (quotientUniform D hD) ^ 2
/-- Unfolding characterization for `IsQuotientParallelogram`. -/
@[simp] theorem isQuotientParallelogram_iff {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    IsQuotientParallelogram δQ ↔ ∀ v w : QuotientSimplex D hD,
      δQ (quotientPerturb hD v w) (quotientUniform D hD) ^ 2 +
        δQ (quotientPerturb hD v (quotientInv hD w)) (quotientUniform D hD) ^ 2 =
        2 * δQ v (quotientUniform D hD) ^ 2 + 2 * δQ w (quotientUniform D hD) ^ 2 := Iff.rfl

/-- Quotient axiom (A5): invariance under content permutations `quotientPermute`. -/
def IsQuotientPermInvariant {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (D - 1))) (x y : QuotientSimplex D hD),
    δQ (quotientPermute hD σ x) (quotientPermute hD σ y) = δQ x y
/-- Unfolding characterization for `IsQuotientPermInvariant`. -/
@[simp] theorem isQuotientPermInvariant_iff {D : ℕ} {hD : 2 ≤ D}
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    IsQuotientPermInvariant δQ ↔ ∀ (σ : Equiv.Perm (Fin (D - 1))) (x y : QuotientSimplex D hD),
      δQ (quotientPermute hD σ x) (quotientPermute hD σ y) = δQ x y := Iff.rfl

/-! ### Repaired quotient characterization and positive-scaling counterexample -/

private lemma quotientAxioms_iff_contentSimplex {D : ℕ} (hD : 2 ≤ D)
    (δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ) :
    let δC : OpenSimplex (D - 1) → OpenSimplex (D - 1) → ℝ :=
      fun π η ↦ δQ ((quotientDropEquiv hD).symm π) ((quotientDropEquiv hD).symm η)
    (IsQuotientMetric δQ ↔ IsSimplexMetric δC) ∧
      (IsQuotientPerturbInvariant δQ ↔ IsPerturbInvariant δC) ∧
      (IsQuotientPowerHomog δQ ↔ IsPowerHomog δC) ∧
      (IsQuotientParallelogram δQ ↔ IsParallelogramLaw δC (by omega)) ∧
      (IsQuotientPermInvariant δQ ↔ IsPermInvariant δC) := by
  intro δC; let e := quotientDropEquiv hD
  have hδC : ∀ x y, δC (e x) (e y) = δQ x y :=
    fun x y ↦ by dsimp only [δC, e]; rw [e.symm_apply_apply, e.symm_apply_apply]
  have hpert : ∀ π η, e.symm (perturb π η) = quotientPerturb hD (e.symm π) (e.symm η) :=
    fun π η ↦ e.injective (by simp [e])
  have hpow : ∀ α π, e.symm (powering α π) = quotientPowering hD α (e.symm π) :=
    fun α π ↦ e.injective (by simp [e])
  have hinv : ∀ π, e.symm (aitchisonInv π) = quotientInv hD (e.symm π) :=
    fun π ↦ e.injective (by simp [e])
  have hunif : e.symm (uniformComp (D - 1) (by omega)) = quotientUniform D hD :=
    e.injective (by simp [e])
  have hperm : ∀ σ π, e.symm (permuteComp σ π) = quotientPermute hD σ (e.symm π) :=
    fun σ π ↦ e.injective (by simp [e])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isQuotientMetric_iff, isSimplexMetric_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦
        ⟨fun _ _ ↦ h1 _ _, fun _ _ ↦ (h2 _ _).trans e.symm.injective.eq_iff,
          fun _ _ ↦ h3 _ _, fun _ _ _ ↦ h4 _ _ _⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦
        ⟨fun x y ↦ hδC x y ▸ h1 _ _, fun x y ↦ (hδC x y ▸ h2 _ _).trans e.injective.eq_iff,
          fun x y ↦ hδC x y ▸ hδC y x ▸ h3 _ _,
          fun x y z ↦ hδC x z ▸ hδC x y ▸ hδC y z ▸ h4 _ _ _⟩⟩
  · rw [isQuotientPerturbInvariant_iff, isPerturbInvariant_iff]
    refine ⟨fun h c π η ↦ ?_, fun h c x y ↦ ?_⟩
    · dsimp only [δC]; rw [hpert, hpert]; exact h _ _ _
    · rw [← hδC, ← hδC x y]; dsimp only [e]
      rw [quotientDropEquiv_perturb, quotientDropEquiv_perturb]; exact h _ _ _
  · rw [isQuotientPowerHomog_iff, isPowerHomog_iff]
    refine ⟨fun h α π η ↦ ?_, fun h α x y ↦ ?_⟩
    · dsimp only [δC]; rw [hpow, hpow]; exact h α _ _
    · rw [← hδC, ← hδC x y]; dsimp only [e]
      rw [quotientDropEquiv_powering, quotientDropEquiv_powering]; exact h α _ _
  · rw [isQuotientParallelogram_iff, isParallelogramLaw_iff]
    refine ⟨fun h v w ↦ ?_, fun h v w ↦ ?_⟩
    · dsimp only [δC]; rw [hpert, hpert, hinv, hunif]; exact h _ _
    · rw [← hδC, ← hδC _ (quotientUniform D hD), ← hδC v, ← hδC w]; dsimp only [e]
      rw [quotientDropEquiv_perturb, quotientDropEquiv_perturb, quotientDropEquiv_inv,
        quotientDropEquiv_uniform]; exact h _ _
  · rw [isQuotientPermInvariant_iff, isPermInvariant_iff]
    refine ⟨fun h σ π η ↦ ?_, fun h σ x y ↦ ?_⟩
    · dsimp only [δC]; rw [hperm, hperm]; exact h σ _ _
    · rw [← hδC, ← hδC x y]; dsimp only [e]
      rw [quotientDropEquiv_permute, quotientDropEquiv_permute]; exact h σ _ _

/-- Positive multiples $\kappa \, \widetilde{d}_A^\perp$ ($\kappa > 0$) satisfy quotient axioms
(A1)–(A5) in every dimension $D \ge 2$. -/
theorem scale_quotientContentDist_satisfies_axioms {D : ℕ} (hD : 2 ≤ D) {κ : ℝ} (hκ : 0 < κ) :
    let δQ := fun x y : QuotientSimplex D hD ↦ κ * quotientContentDist hD x y
    IsQuotientMetric δQ ∧ IsQuotientPerturbInvariant δQ ∧ IsQuotientPowerHomog δQ ∧
      IsQuotientParallelogram δQ ∧ IsQuotientPermInvariant δQ := by
  intro δQ
  obtain ⟨e1, e2, e3, e4, e5⟩ := quotientAxioms_iff_contentSimplex hD δQ
  have hfun : (fun π η : OpenSimplex (D - 1) ↦
      δQ ((quotientDropEquiv hD).symm π) ((quotientDropEquiv hD).symm η)) =
      fun π η ↦ κ * dA π η := by ext π η; simp [δQ, quotientContentDist_eq_dA_equiv]
  obtain ⟨a1, a2, a3, a4, a5⟩ := scale_dA_satisfies_axioms (D := D - 1) (by omega) hκ
  rw [e1, e2, e3, e4, e5, hfun]; exact ⟨a1, a2, a3, a4, a5⟩

/-- **Counterexample 2 ($D \ge 3$)**: `2 * quotientContentDist hD` satisfies all five quotient
axioms (A1)–(A5) yet differs from `quotientContentDist hD`. -/
theorem twice_quotientContentDist_counterexample {D : ℕ} (hD3 : 3 ≤ D) :
    let hD : 2 ≤ D := by omega
    let δQ := fun x y : QuotientSimplex D hD ↦ 2 * quotientContentDist hD x y
    IsQuotientMetric δQ ∧ IsQuotientPerturbInvariant δQ ∧ IsQuotientPowerHomog δQ ∧
      IsQuotientParallelogram δQ ∧ IsQuotientPermInvariant δQ ∧
      δQ ≠ quotientContentDist hD := by
  intro hD δQ
  obtain ⟨h1, h2, h3, h4, h5⟩ := scale_quotientContentDist_satisfies_axioms hD two_pos
  refine ⟨h1, h2, h3, h4, h5, fun heq ↦ ?_⟩
  obtain ⟨π₀, η₀, hpos⟩ := exists_dA_pos (D := D - 1) (by omega)
  have hval := congrFun (congrFun heq ((quotientDropEquiv hD).symm π₀))
    ((quotientDropEquiv hD).symm η₀)
  simp only [δQ, quotientContentDist_eq_dA_equiv, quotientDropEquiv_symm_apply] at hval; linarith

/-- **Repaired quotient characterization** (`lem:quotient` repaired, `appendix.tex:2889-2893`):
for $D \ge 3$, any dissimilarity on `QuotientSimplex D hD` satisfying quotient axioms (A1)–(A5)
equals $\kappa \, \widetilde{d}_A^\perp$ for a unique scalar $\kappa > 0$. -/
theorem quotient_characterization {D : ℕ} (hD3 : 3 ≤ D)
    {δQ : QuotientSimplex D (by omega) → QuotientSimplex D (by omega) → ℝ}
    (hA1 : IsQuotientMetric δQ) (hA2 : IsQuotientPerturbInvariant δQ)
    (hA3 : IsQuotientPowerHomog δQ) (hA4 : IsQuotientParallelogram δQ)
    (hA5 : IsQuotientPermInvariant δQ) :
    let hD : 2 ≤ D := by omega
    ∃! κ : ℝ, 0 < κ ∧ ∀ x y : QuotientSimplex D hD, δQ x y = κ * quotientContentDist hD x y := by
  intro hD
  obtain ⟨e1, e2, e3, e4, e5⟩ := quotientAxioms_iff_contentSimplex hD δQ
  obtain ⟨κ, ⟨hκ, hδC⟩, huniq⟩ := aitchison_characterization (D := D - 1) (by omega)
    (e1.mp hA1) (e2.mp hA2) (e3.mp hA3) (e4.mp hA4) (e5.mp hA5)
  refine ⟨κ, ⟨hκ, fun x y ↦ ?_⟩, fun κ' ⟨hκ', hκ'_eq⟩ ↦ huniq κ' ⟨hκ', fun π η ↦ ?_⟩⟩
  · have h := hδC (quotientDropEquiv hD x) (quotientDropEquiv hD y)
    rwa [(quotientDropEquiv hD).symm_apply_apply, (quotientDropEquiv hD).symm_apply_apply,
      ← quotientContentDist_eq_dA_equiv] at h
  · have h := hκ'_eq ((quotientDropEquiv hD).symm π) ((quotientDropEquiv hD).symm η)
    rwa [quotientContentDist_eq_dA_equiv, quotientDropEquiv_symm_apply,
      quotientDropEquiv_symm_apply] at h

/-- The canonical quotient metric `(dist : QuotientSimplex D hD → QuotientSimplex D hD → ℝ)`
satisfies all five quotient axioms (A1)–(A5) in every dimension $D \ge 2$. -/
theorem quotientSimplex_dist_satisfies_axioms {D : ℕ} (hD : 2 ≤ D) :
    let δQ : QuotientSimplex D hD → QuotientSimplex D hD → ℝ := dist
    IsQuotientMetric δQ ∧ IsQuotientPerturbInvariant δQ ∧ IsQuotientPowerHomog δQ ∧
      IsQuotientParallelogram δQ ∧ IsQuotientPermInvariant δQ := by
  intro δQ
  have hfun : δQ = fun x y : QuotientSimplex D hD ↦ 1 * quotientContentDist hD x y := by
    ext x y; simp [δQ, quotientSimplex_dist_eq]
  rw [hfun]
  exact scale_quotientContentDist_satisfies_axioms hD one_pos

/-- Equivalence form of the repaired quotient characterization for $D \ge 3$. -/
theorem quotient_characterization_iff {D : ℕ} (hD3 : 3 ≤ D)
    (δQ : QuotientSimplex D (by omega) → QuotientSimplex D (by omega) → ℝ) :
    let hD : 2 ≤ D := by omega
    (IsQuotientMetric δQ ∧ IsQuotientPerturbInvariant δQ ∧ IsQuotientPowerHomog δQ ∧
      IsQuotientParallelogram δQ ∧ IsQuotientPermInvariant δQ) ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ x y : QuotientSimplex D hD, δQ x y = κ * quotientContentDist hD x y := by
  intro hD
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_, fun ⟨κ, hκ, hδ⟩ ↦ ?_⟩
  · obtain ⟨κ, hκ, _⟩ := quotient_characterization hD3 h1 h2 h3 h4 h5; exact ⟨κ, hκ⟩
  · have hfun : δQ = fun x y ↦ κ * quotientContentDist hD x y := by ext x y; exact hδ x y
    rw [hfun]; exact scale_quotientContentDist_satisfies_axioms hD hκ

/-- Unit-normalized quotient characterization: for $D \ge 3$, quotient (A1)–(A5) plus agreement
with `quotientContentDist` at a nonuniform content class $x_0 \ne [e_D]$ forces
$\delta_Q = \widetilde{d}_A^\perp$. -/
theorem quotient_characterization_unit {D : ℕ} (hD3 : 3 ≤ D)
    {δQ : QuotientSimplex D (by omega) → QuotientSimplex D (by omega) → ℝ}
    (hA1 : IsQuotientMetric δQ) (hA2 : IsQuotientPerturbInvariant δQ)
    (hA3 : IsQuotientPowerHomog δQ) (hA4 : IsQuotientParallelogram δQ)
    (hA5 : IsQuotientPermInvariant δQ)
    {x₀ : QuotientSimplex D (by omega)} (hx₀ : x₀ ≠ quotientUniform D (by omega))
    (hcal : δQ x₀ (quotientUniform D (by omega)) =
      quotientContentDist (by omega) x₀ (quotientUniform D (by omega))) :
    δQ = quotientContentDist (by omega) := by
  let hD : 2 ≤ D := by omega
  obtain ⟨κ, ⟨_, hκ_eq⟩, _⟩ := quotient_characterization hD3 hA1 hA2 hA3 hA4 hA5
  have hne : quotientDropEquiv hD x₀ ≠ uniformComp (D - 1) (by omega) := fun h ↦
    hx₀ ((quotientDropEquiv hD).injective (h.trans (quotientDropEquiv_uniform D hD).symm))
  have hd_pos : 0 < quotientContentDist hD x₀ (quotientUniform D hD) := by
    rw [quotientContentDist_eq_dA_equiv, quotientDropEquiv_uniform]; exact dA_pos_of_ne hne
  have hκ1 : κ = 1 := mul_right_cancel₀ hd_pos.ne'
    (by linarith [hκ_eq x₀ (quotientUniform D hD), hcal])
  ext x y; rw [hκ_eq x y, hκ1, one_mul]

/-- At $D = 3$ ($\dim \mathcal{H}_2 = 1$), quotient axioms (A1)–(A4) alone force
$\delta_Q = \kappa \, \widetilde{d}_A^\perp$ for some $\kappa > 0$. -/
theorem quotient_A1_to_A4_dim_three
    (δQ : QuotientSimplex 3 (by omega) → QuotientSimplex 3 (by omega) → ℝ) :
    let h3 : 2 ≤ 3 := by omega
    (IsQuotientMetric δQ ∧ IsQuotientPerturbInvariant δQ ∧ IsQuotientPowerHomog δQ ∧
      IsQuotientParallelogram δQ) ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ x y : QuotientSimplex 3 h3, δQ x y = κ * quotientContentDist h3 x y := by
  intro h3
  refine ⟨fun ⟨hA1, hA2, hA3, _⟩ ↦ ?_, fun ⟨κ, hκ, hδ⟩ ↦ ?_⟩
  · obtain ⟨e1, e2, e3, _, _⟩ := quotientAxioms_iff_contentSimplex h3 δQ
    set δC : OpenSimplex 2 → OpenSimplex 2 → ℝ :=
      fun π η ↦ δQ ((quotientDropEquiv h3).symm π) ((quotientDropEquiv h3).symm η)
    have hm := (isSimplexMetric_iff δC).mp (e1.mp hA1)
    have hp := (isPerturbInvariant_iff δC).mp (e2.mp hA2)
    have hh := (isPowerHomog_iff δC).mp (e3.mp hA3)
    let u₀ : sumZeroHyperplane 2 := ⟨WithLp.toLp 2 ![1, -1], by
      rw [mem_sumZeroHyperplane_iff, Fin.sum_univ_two]; simp⟩
    let p₀ : OpenSimplex 2 := closureExp (by omega) u₀.1
    let e₂ : OpenSimplex 2 := uniformComp 2 (by omega)
    have hp₀_ne : p₀ ≠ e₂ := fun heq ↦ by
      have hc := congrArg clr heq; rw [clr_closureExp, clr_uniformComp] at hc
      have h0 := congrArg (fun v : sumZeroHyperplane 2 ↦ v.1 0) hc; simp [u₀] at h0
    have hδ₀_pos : 0 < δC p₀ e₂ :=
      lt_of_le_of_ne (hm.1 _ _) fun h0 ↦ hp₀_ne ((hm.2.1 _ _).mp h0.symm)
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnorm_u₀ : ‖u₀.1‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [u₀]; norm_num
    refine ⟨δC p₀ e₂ / Real.sqrt 2, div_pos hδ₀_pos hsqrt2_pos, fun x y ↦ ?_⟩
    set π := quotientDropEquiv h3 x; set η := quotientDropEquiv h3 y
    set z : sumZeroHyperplane 2 := clr π - clr η
    have hz_span : z = (z.1 0) • u₀ := by
      have hsum : z.1 0 + z.1 1 = 0 := by
        simpa [Fin.sum_univ_two] using (mem_sumZeroHyperplane_iff z.1).mp z.2
      ext k; fin_cases k <;> simp [u₀]; linarith
    have hdiff : perturb π (aitchisonInv η) = powering (z.1 0) p₀ := clr_injective <| by
      rw [clr_perturb, clr_aitchisonInv, ← sub_eq_add_neg, clr_powering, clr_closureExp]
      exact hz_span
    have hunif_pow : powering (z.1 0) e₂ = e₂ := clr_injective (by simp [e₂])
    have hδC_eq : δC π η = |z.1 0| * δC p₀ e₂ := by
      have h1 := hp (aitchisonInv η) π η
      have h2 : perturb (aitchisonInv η) η = e₂ := by rw [perturb_comm, perturb_aitchisonInv]
      rw [perturb_comm (aitchisonInv η) π, h2] at h1
      rw [← h1, hdiff, ← hunif_pow, hh (z.1 0) p₀ e₂, hunif_pow]
    have hdA_eq : dA π η = |z.1 0| * Real.sqrt 2 := by
      have hz_val : (clr π).1 - (clr η).1 = z.1 := rfl
      conv_lhs =>
        rw [dA_def, hz_val, hz_span, Submodule.coe_smul, norm_smul, Real.norm_eq_abs, hnorm_u₀]
    have hδQ_xy : δQ x y = δC π η := by
      dsimp only [δC, π, η]
      rw [(quotientDropEquiv h3).symm_apply_apply, (quotientDropEquiv h3).symm_apply_apply]
    rw [hδQ_xy, quotientContentDist_eq_dA_equiv, hδC_eq, hdA_eq]; field_simp [hsqrt2_pos.ne']
  · have hfun : δQ = fun x y ↦ κ * quotientContentDist h3 x y := by ext x y; exact hδ x y
    rw [hfun]; obtain ⟨a1, a2, a3, a4, _⟩ := scale_quotientContentDist_satisfies_axioms h3 hκ
    exact ⟨a1, a2, a3, a4⟩

/-- At $D = 3$ ($\dim \mathcal{H}_2 = 1$), quotient axioms (A1)–(A4) determine $\delta_Q$ up to a
unique positive constant $\kappa > 0$. -/
theorem quotient_A1_to_A4_unique_dim_three
    {δQ : QuotientSimplex 3 (by omega) → QuotientSimplex 3 (by omega) → ℝ}
    (hA1 : IsQuotientMetric δQ) (hA2 : IsQuotientPerturbInvariant δQ)
    (hA3 : IsQuotientPowerHomog δQ) (hA4 : IsQuotientParallelogram δQ) :
    let h3 : 2 ≤ 3 := by omega
    ∃! κ : ℝ, 0 < κ ∧ ∀ x y : QuotientSimplex 3 h3,
      δQ x y = κ * quotientContentDist h3 x y := by
  intro h3
  obtain ⟨κ, hκ, hδ⟩ := (quotient_A1_to_A4_dim_three δQ).mp ⟨hA1, hA2, hA3, hA4⟩
  refine ⟨κ, ⟨hκ, hδ⟩, fun κ' ⟨_, hδ'⟩ ↦ ?_⟩
  obtain ⟨π₀, η₀, hpos⟩ := exists_dA_pos (D := 2) (by omega)
  have hd : 0 < quotientContentDist h3 ((quotientDropEquiv h3).symm π₀)
      ((quotientDropEquiv h3).symm η₀) := by
    rwa [quotientContentDist_eq_dA_equiv, quotientDropEquiv_symm_apply,
      quotientDropEquiv_symm_apply]
  exact mul_right_cancel₀ hd.ne' ((hδ' _ _).symm.trans (hδ _ _))

/-! ### Anisotropic CLR counterexample omitting (A5) for $D \ge 4$ (`appendix.tex:2889-2890`) -/

private noncomputable def anisoVec {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ (if j.1 = 0 then Real.sqrt 2 else 1) * u j)
private lemma anisoVec_sub {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    anisoVec (u - v) = anisoVec u - anisoVec v := by
  ext j; simp [anisoVec, PiLp.toLp_apply, mul_sub]
private lemma anisoVec_add {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    anisoVec (u + v) = anisoVec u + anisoVec v := by
  ext j; simp [anisoVec, PiLp.toLp_apply, mul_add]
private lemma anisoVec_smul {m : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    anisoVec (α • u) = α • anisoVec u := by ext j; simp [anisoVec, PiLp.toLp_apply, mul_left_comm]
private lemma anisoVec_eq_zero_iff {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    anisoVec u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext j; simp [h, anisoVec]⟩
  ext j; have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) h
  simp only [anisoVec, PiLp.toLp_apply, PiLp.zero_apply, mul_eq_zero] at hj
  rcases hj with hcoef | huj
  · split_ifs at hcoef
    · exact False.elim ((Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' hcoef)
    · norm_num at hcoef
  · exact huj

/-- Anisotropic quadratic CLR content dissimilarity weighting content CLR coordinate `0` by `2`
and remaining content CLR coordinates by `1`. -/
noncomputable def anisoContentDist {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : ℝ :=
  Real.sqrt (∑ j : Fin (D - 1), (if j.1 = 0 then (2 : ℝ) else 1) *
    ((clr (sinkDrop hD p)).1 j - (clr (sinkDrop hD q)).1 j) ^ 2)

/-- Unfolding formula for `anisoContentDist`. -/
theorem anisoContentDist_def {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    anisoContentDist hD p q = Real.sqrt (∑ j : Fin (D - 1), (if j.1 = 0 then (2 : ℝ) else 1) *
      ((clr (sinkDrop hD p)).1 j - (clr (sinkDrop hD q)).1 j) ^ 2) := by rw [anisoContentDist]

/-- Anisotropic CLR metric on `QuotientSimplex D hD` induced by `anisoContentDist`. -/
noncomputable def anisoQuotientDist {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) : ℝ :=
  Quotient.liftOn₂ x y (anisoContentDist hD) fun _ _ _ _ hp hq ↦ by
    rw [anisoContentDist_def, anisoContentDist_def, (sameContent_iff hD _ _).mp hp,
      (sameContent_iff hD _ _).mp hq]

/-- Evaluation of `anisoQuotientDist` on equivalence classes. -/
@[simp] theorem anisoQuotientDist_mk {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    anisoQuotientDist hD (toQuotientSimplex hD p) (toQuotientSimplex hD q) =
      anisoContentDist hD p q := by rw [anisoQuotientDist]; rfl

private lemma anisoQuotientDist_eq_norm_equiv {D : ℕ} (hD : 2 ≤ D) (x y : QuotientSimplex D hD) :
    anisoQuotientDist hD x y =
      ‖anisoVec ((clr (quotientDropEquiv hD x)).1 - (clr (quotientDropEquiv hD y)).1)‖ := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  rw [anisoQuotientDist_mk, quotientDropEquiv_mk, quotientDropEquiv_mk, anisoContentDist_def]
  have hsq : (∑ j : Fin (D - 1), (if j.1 = 0 then (2 : ℝ) else 1) *
      ((clr (sinkDrop hD p)).1 j - (clr (sinkDrop hD q)).1 j) ^ 2) =
      ‖anisoVec ((clr (sinkDrop hD p)).1 - (clr (sinkDrop hD q)).1)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [anisoVec, PiLp.toLp_apply, PiLp.sub_apply, mul_pow]; split_ifs
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [one_pow, one_mul]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Explicit three-coordinate formula at $D = 4$:
`anisoQuotientDist ([p], [q]) = √(2 z₀² + z₁² + z₂²)` where
$z = \mathrm{clr}_3(R_0 p) - \mathrm{clr}_3(R_0 q)$. -/
theorem anisoQuotientDist_dim_four (p q : OpenSimplex 4) :
    let h4 : 2 ≤ 4 := by omega
    let z := (clr (sinkDrop h4 p) - clr (sinkDrop h4 q)).1
    anisoQuotientDist h4 (toQuotientSimplex h4 p) (toQuotientSimplex h4 q) =
      Real.sqrt (2 * (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) := by
  intro h4 z; rw [anisoQuotientDist_mk, anisoContentDist_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, one_mul, Fin.val_two,
    OfNat.ofNat_ne_zero, z, Submodule.coe_sub, PiLp.sub_apply]

/-- `anisoQuotientDist` satisfies all four quotient axioms (A1)–(A4) in every dimension
$D \ge 2$. -/
theorem anisoQuotientDist_satisfies_A1_to_A4 {D : ℕ} (hD : 2 ≤ D) :
    IsQuotientMetric (anisoQuotientDist hD) ∧
      IsQuotientPerturbInvariant (anisoQuotientDist hD) ∧
      IsQuotientPowerHomog (anisoQuotientDist hD) ∧
      IsQuotientParallelogram (anisoQuotientDist hD) := by
  obtain ⟨e1, e2, e3, e4, _⟩ := quotientAxioms_iff_contentSimplex hD (anisoQuotientDist hD)
  rw [e1, e2, e3, e4]
  have heval : ∀ π η : OpenSimplex (D - 1),
      anisoQuotientDist hD ((quotientDropEquiv hD).symm π) ((quotientDropEquiv hD).symm η) =
        ‖anisoVec ((clr π).1 - (clr η).1)‖ := fun π η ↦ by
    rw [anisoQuotientDist_eq_norm_equiv, quotientDropEquiv_symm_apply,
      quotientDropEquiv_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSimplexMetric_iff]
    refine ⟨fun _ _ ↦ by rw [heval]; exact norm_nonneg _, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ _ _ ↦ ?_⟩
    · rw [heval, norm_eq_zero, anisoVec_eq_zero_iff, sub_eq_zero]
      exact ⟨fun h ↦ clr_injective (Subtype.ext h), fun h ↦ by rw [h]⟩
    · rw [heval, heval, anisoVec_sub, anisoVec_sub, norm_sub_rev]
    · rw [heval, heval, heval, anisoVec_sub, anisoVec_sub, anisoVec_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · rw [isPerturbInvariant_iff]; intro c π η
    rw [heval, heval, clr_perturb, clr_perturb, Submodule.coe_add, Submodule.coe_add,
      add_sub_add_left_eq_sub]
  · rw [isPowerHomog_iff]; intro α π η
    rw [heval, heval, clr_powering, clr_powering, Submodule.coe_smul, Submodule.coe_smul,
      ← smul_sub, anisoVec_smul, norm_smul, Real.norm_eq_abs]
  · rw [isParallelogramLaw_iff]; intro v w
    have hunif : ∀ u : OpenSimplex (D - 1),
        ‖anisoVec ((clr u).1 - (clr (uniformComp (D - 1) (by omega))).1)‖ =
          ‖anisoVec (clr u).1‖ := fun u ↦ by rw [clr_uniformComp, Submodule.coe_zero, sub_zero]
    rw [heval, heval, heval, heval, hunif, hunif, hunif, hunif, clr_perturb, clr_perturb,
      clr_aitchisonInv, Submodule.coe_add, Submodule.coe_add, Submodule.coe_neg, ← sub_eq_add_neg,
      anisoVec_add, anisoVec_sub]
    linear_combination parallelogram_law_with_norm ℝ (anisoVec (clr v).1) (anisoVec (clr w).1)

/-- **Counterexample 1 ($D \ge 4$)**: `anisoQuotientDist` is not a scalar multiple of
`quotientContentDist`, does not equal `quotientContentDist`, and violates content permutation
invariance (A5). -/
theorem anisoQuotientDist_not_scale_quotientContentDist {D : ℕ} (hD4 : 4 ≤ D) :
    let hD : 2 ≤ D := by omega
    (¬ ∃ κ : ℝ, ∀ x y : QuotientSimplex D hD,
      anisoQuotientDist hD x y = κ * quotientContentDist hD x y) ∧
      anisoQuotientDist hD ≠ quotientContentDist hD ∧
      ¬ IsQuotientPermInvariant (anisoQuotientDist hD) := by
  intro hD
  let j0 : Fin (D - 1) := ⟨0, by omega⟩
  let j1 : Fin (D - 1) := ⟨1, by omega⟩
  let j2 : Fin (D - 1) := ⟨2, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
  let z₁ : sumZeroHyperplane (D - 1) :=
    ⟨EuclideanSpace.single j0 1 - EuclideanSpace.single j1 1, by
      rw [mem_sumZeroHyperplane_iff]; simp [PiLp.sub_apply, PiLp.single_apply]⟩
  let z₂ : sumZeroHyperplane (D - 1) :=
    ⟨EuclideanSpace.single j1 1 - EuclideanSpace.single j2 1, by
      rw [mem_sumZeroHyperplane_iff]; simp [PiLp.sub_apply, PiLp.single_apply]⟩
  let eqv := quotientDropEquiv hD
  let x₁ : QuotientSimplex D hD := eqv.symm (closureExp (by omega) z₁.1)
  let x₂ : QuotientSimplex D hD := eqv.symm (closureExp (by omega) z₂.1)
  let e : QuotientSimplex D hD := quotientUniform D hD
  have hpair : ∀ {a b : Fin (D - 1)} (hab : a ≠ b) (f : Fin (D - 1) → ℝ),
      (∀ k, k ≠ a → k ≠ b → f k = 0) → ∑ k : Fin (D - 1), f k = f a + f b :=
    fun {a b} hab f hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun k _ hk ↦
        hf k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])), Finset.sum_pair hab]
  have haniso_sq : ∀ z : sumZeroHyperplane (D - 1),
      anisoQuotientDist hD (eqv.symm (closureExp (by omega) z.1)) e ^ 2 =
        ∑ k : Fin (D - 1), (if k.1 = 0 then (2 : ℝ) else 1) * (z.1 k) ^ 2 := fun z ↦ by
    dsimp only [eqv, e]; rw [anisoQuotientDist_eq_norm_equiv, quotientDropEquiv_symm_apply,
      quotientDropEquiv_uniform, clr_closureExp, clr_uniformComp, Submodule.coe_zero, sub_zero,
      EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [anisoVec, PiLp.toLp_apply, mul_pow]; split_ifs
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [one_pow, one_mul]
  have hd_sq : ∀ z : sumZeroHyperplane (D - 1),
      quotientContentDist hD (eqv.symm (closureExp (by omega) z.1)) e ^ 2 =
        ∑ k : Fin (D - 1), (z.1 k) ^ 2 := fun z ↦ by
    dsimp only [eqv, e]; rw [quotientContentDist_eq_dA_equiv, quotientDropEquiv_symm_apply,
      quotientDropEquiv_uniform, dA_def, clr_closureExp, clr_uniformComp, Submodule.coe_zero,
      sub_zero, EuclideanSpace.real_norm_sq_eq]
  have ha₁ : anisoQuotientDist hD x₁ e ^ 2 = 3 := by
    rw [haniso_sq z₁, hpair h01 _ fun k hka hkb ↦ by simp [z₁, PiLp.sub_apply, hka, hkb]]
    simp [z₁, j0, j1, h01, h01.symm, PiLp.sub_apply]; norm_num
  have hd₁ : quotientContentDist hD x₁ e ^ 2 = 2 := by
    rw [hd_sq z₁, hpair h01 _ fun k hka hkb ↦ by simp [z₁, PiLp.sub_apply, hka, hkb]]
    simp [z₁, j0, j1, h01, h01.symm, PiLp.sub_apply]; norm_num
  have ha₂ : anisoQuotientDist hD x₂ e ^ 2 = 2 := by
    rw [haniso_sq z₂, hpair h12 _ fun k hka hkb ↦ by simp [z₂, PiLp.sub_apply, hka, hkb]]
    simp [z₂, j1, j2, h12, h12.symm, PiLp.sub_apply]; norm_num
  have hd₂ : quotientContentDist hD x₂ e ^ 2 = 2 := by
    rw [hd_sq z₂, hpair h12 _ fun k hka hkb ↦ by simp [z₂, PiLp.sub_apply, hka, hkb]]
    simp [z₂, j1, j2, h12, h12.symm, PiLp.sub_apply]; norm_num
  have hnot_scale : ¬ ∃ κ : ℝ, ∀ x y : QuotientSimplex D hD,
      anisoQuotientDist hD x y = κ * quotientContentDist hD x y := by
    rintro ⟨κ, hκ⟩
    have hsq1 : anisoQuotientDist hD x₁ e ^ 2 = κ ^ 2 * quotientContentDist hD x₁ e ^ 2 := by
      rw [hκ x₁ e, mul_pow]
    have hsq2 : anisoQuotientDist hD x₂ e ^ 2 = κ ^ 2 * quotientContentDist hD x₂ e ^ 2 := by
      rw [hκ x₂ e, mul_pow]
    rw [ha₁, hd₁] at hsq1; rw [ha₂, hd₂] at hsq2; linarith
  obtain ⟨h1, h2, h3, h4⟩ := anisoQuotientDist_satisfies_A1_to_A4 hD
  refine ⟨hnot_scale, fun heq ↦ hnot_scale ⟨1, fun x y ↦ by rw [heq, one_mul]⟩, fun hA5 ↦ ?_⟩
  obtain ⟨κ, ⟨_, hκ⟩, _⟩ := quotient_characterization (by omega : 3 ≤ D) h1 h2 h3 h4 hA5
  exact hnot_scale ⟨κ, hκ⟩

/-- **Explicit $D = 4$ counterexample** (`lem:quotient`, `appendix.tex:2889-2890`). -/
theorem anisoQuotientDist_counterexample_dim_four :
    let h4 : 2 ≤ 4 := by omega
    IsQuotientMetric (anisoQuotientDist h4) ∧ IsQuotientPerturbInvariant (anisoQuotientDist h4) ∧
      IsQuotientPowerHomog (anisoQuotientDist h4) ∧
      IsQuotientParallelogram (anisoQuotientDist h4) ∧
      ¬ IsQuotientPermInvariant (anisoQuotientDist h4) ∧
      (¬ ∃ κ : ℝ, ∀ x y : QuotientSimplex 4 h4,
        anisoQuotientDist h4 x y = κ * quotientContentDist h4 x y) ∧
      anisoQuotientDist h4 ≠ quotientContentDist h4 := by
  intro h4
  obtain ⟨h1, h2, h3, h4ax⟩ := anisoQuotientDist_satisfies_A1_to_A4 h4
  obtain ⟨hnscale, hne, hnA5⟩ :=
    anisoQuotientDist_not_scale_quotientContentDist (by omega : 4 ≤ 4)
  exact ⟨h1, h2, h3, h4ax, hnA5, hnscale, hne⟩

end Papers.arxiv_2608_14712

end
