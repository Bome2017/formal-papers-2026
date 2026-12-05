module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.FiniteJumpExpansion

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor

/-!
# Chain Expectation and Joint Measurability of Jump-Chain Evaluation

Formalization of `chainExpectation`, path-agreement invariance `evalJumpChain_congr_on_Icc`, and
joint measurability of `evalJumpChain` and `chainExpectation` (Section 3, Lemma 4, lines 366–375)
for Platon Promyslov's *"On the integro-differential equation arising in the ruin problem for
annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».chainExpectation`: iterated Brownian expectation along a strict
  jump chain on $[s_0, T]$.
* `Papers.«arxiv-2601.01447».evalJumpChain_nonneg`,
  `Papers.«arxiv-2601.01447».evalJumpChain_le_one`,
  `Papers.«arxiv-2601.01447».chainExpectation_nonneg`,
  `Papers.«arxiv-2601.01447».chainExpectation_le_one`: `[0, 1]` bounds.
* `Papers.«arxiv-2601.01447».evalJumpChain_congr_on_Icc`: pathwise invariance of `evalJumpChain`
  on `[0, T]`.
* `Papers.«arxiv-2601.01447».measurable_evalJumpChain_ofFn`,
  `Papers.«arxiv-2601.01447».measurable_evalJumpChain`,
  `Papers.«arxiv-2601.01447».measurable_chainExpectation`: joint measurability of `evalJumpChain`
  and `chainExpectation`.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `chainExpectation`, `evalJumpChain_congr_on_Icc`,
  `measurable_evalJumpChain_ofFn`, `measurable_evalJumpChain`, `measurable_chainExpectation`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section JumpChainMeasurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. Iterated Chain Expectation and `[0, 1]` Bounds -/

/-- Recursive deterministic expectation of `evalJumpChain` computed by inductively conditioning on
independent Brownian increments over $(s_0, r_1], (r_1, r_2], \dots, (r_k, T]$. -/
def chainExpectation {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T : ℝ≥0) :
    ℝ≥0 → ℝ → List (ℝ≥0 × ℝ) → ℝ
  | s₀, x₀, [] =>
      ∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
          (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P
  | s₀, x₀, (r, y) :: rest =>
      ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
        chainExpectation hp hν hγ hu₀ m T r (shiftedReserveHat p m.W s₀ x₀ r ω + y) rest
      else 0) ∂m.P

/-- Evaluation of `evalJumpChain` on the empty jump list `[]`. -/
theorem evalJumpChain_nil {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω' : Type*} (W : ℝ≥0 → Ω' → ℝ) (T s₀ : ℝ≥0)
    (x₀ : ℝ) (ω : Ω') :
    evalJumpChain hp hν hγ hu₀ W T s₀ x₀ [] ω =
      survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p W s₀ x₀) (stoppedDiffRuinTime p W s₀ x₀) T ω) := rfl

/-- One-step recursion equation for `evalJumpChain` on a nonempty jump list `(r, y) :: rest`. -/
theorem evalJumpChain_cons {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω' : Type*} (W : ℝ≥0 → Ω' → ℝ) (T s₀ r : ℝ≥0)
    (x₀ y : ℝ) (rest : List (ℝ≥0 × ℝ)) (ω : Ω') :
    evalJumpChain hp hν hγ hu₀ W T s₀ x₀ ((r, y) :: rest) ω =
      if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω then
        evalJumpChain hp hν hγ hu₀ W T r (shiftedReserveHat p W s₀ x₀ r ω + y) rest ω
      else 0 := rfl

/-- Evaluation of `chainExpectation` on the empty jump list `[]`. -/
theorem chainExpectation_nil {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T s₀ : ℝ≥0) (x₀ : ℝ) :
    chainExpectation hp hν hγ hu₀ m T s₀ x₀ [] =
      ∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
          (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P := rfl

/-- One-step recursion equation for `chainExpectation` on `(r, y) :: rest`. -/
theorem chainExpectation_cons {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T s₀ r : ℝ≥0)
    (x₀ y : ℝ) (rest : List (ℝ≥0 × ℝ)) :
    chainExpectation hp hν hγ hu₀ m T s₀ x₀ ((r, y) :: rest) =
      ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
        chainExpectation hp hν hγ hu₀ m T r (shiftedReserveHat p m.W s₀ x₀ r ω + y) rest
      else 0) ∂m.P := rfl

private lemma evalJumpChain_bounds {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω' : Type*} (W : ℝ≥0 → Ω' → ℝ) (T : ℝ≥0) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ) (ω : Ω'),
      0 ≤ evalJumpChain hp hν hγ hu₀ W T s₀ x₀ jumps ω ∧
        evalJumpChain hp hν hγ hu₀ W T s₀ x₀ jumps ω ≤ 1
  | [], _, _, _ =>
    ⟨survivalCandidate_nonneg hp hν hγ hu₀ _, survivalCandidate_le_one hp hν hγ hu₀ _⟩
  | (r, y) :: rest, s₀, x₀, ω => by
    rw [evalJumpChain_cons]
    split_ifs
    · exact evalJumpChain_bounds hp hν hγ hu₀ W T rest r
        (shiftedReserveHat p W s₀ x₀ r ω + y) ω
    · exact ⟨le_rfl, zero_le_one⟩

/-- Lower bound `0 ≤ evalJumpChain`. -/
theorem evalJumpChain_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω' : Type*} (W : ℝ≥0 → Ω' → ℝ) (T s₀ : ℝ≥0) (x₀ : ℝ)
    (jumps : List (ℝ≥0 × ℝ)) (ω : Ω') :
    0 ≤ evalJumpChain hp hν hγ hu₀ W T s₀ x₀ jumps ω :=
  (evalJumpChain_bounds hp hν hγ hu₀ W T jumps s₀ x₀ ω).1

/-- Upper bound `evalJumpChain ≤ 1`. -/
theorem evalJumpChain_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω' : Type*} (W : ℝ≥0 → Ω' → ℝ) (T s₀ : ℝ≥0) (x₀ : ℝ)
    (jumps : List (ℝ≥0 × ℝ)) (ω : Ω') :
    evalJumpChain hp hν hγ hu₀ W T s₀ x₀ jumps ω ≤ 1 :=
  (evalJumpChain_bounds hp hν hγ hu₀ W T jumps s₀ x₀ ω).2

/-- Lower bound `0 ≤ chainExpectation`. -/
theorem chainExpectation_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T : ℝ≥0) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      0 ≤ chainExpectation hp hν hγ hu₀ m T s₀ x₀ jumps
  | [], _, _ =>
    integral_nonneg fun ω ↦ survivalCandidate_nonneg hp hν hγ hu₀ _
  | (r, y) :: rest, s₀, x₀ => by
    dsimp only [chainExpectation]
    refine integral_nonneg fun ω ↦ ?_
    split_ifs
    · exact chainExpectation_nonneg hp hν hγ hu₀ m T rest r _
    · exact le_rfl

/-- Upper bound `chainExpectation ≤ 1`. -/
theorem chainExpectation_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      chainExpectation hp hν hγ hu₀ m T s₀ x₀ jumps ≤ 1
  | [], s₀, x₀ => by
    have := hm.isProbabilityMeasure
    dsimp only [chainExpectation]
    exact (integral_mono_of_nonneg
      (.of_forall fun ω ↦ survivalCandidate_nonneg hp hν hγ hu₀ _)
      (integrable_const (1 : ℝ))
      (.of_forall fun ω ↦ survivalCandidate_le_one hp hν hγ hu₀ _)).trans (by simp)
  | (r, y) :: rest, s₀, x₀ => by
    have := hm.isProbabilityMeasure
    dsimp only [chainExpectation]
    refine (integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) (integrable_const (1 : ℝ))
      (.of_forall fun ω ↦ ?_)).trans (by simp)
    · split_ifs
      · exact chainExpectation_nonneg hp hν hγ hu₀ m T rest r _
      · exact le_rfl
    · split_ifs
      · exact chainExpectation_le_one hp hν hγ hu₀ hm T rest r _
      · exact zero_le_one

/-! ### 2. Pathwise Agreement on `[0, T]` -/

omit [MeasurableSpace Ω] in
private lemma shiftedReserveHat_congr_on_Icc {Ω₁ Ω₂ : Type*} (p : AnnuityParams)
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂} {R s₀ v : ℝ≥0} (x₀ : ℝ)
    (hWeq : ∀ t ≤ R, W₁ t ω₁ = W₂ t ω₂) (hsR : s₀ ≤ R) (hvR : v ≤ R) :
    shiftedReserveHat p W₁ s₀ x₀ v ω₁ = shiftedReserveHat p W₂ s₀ x₀ v ω₂ := by
  rcases le_or_gt v s₀ with hvs | hsv
  · rw [shiftedReserveHat_of_le p W₁ x₀ hvs ω₁, shiftedReserveHat_of_le p W₂ x₀ hvs ω₂]
  · rw [shiftedReserveHat_of_ge p W₁ x₀ hsv.le ω₁, shiftedReserveHat_of_ge p W₂ x₀ hsv.le ω₂]
    have hZ₁ : discountBase p W₁ v ω₁ = discountBase p W₂ v ω₂ := by
      simp [discountBase_apply, hWeq v hvR]
    have hZ₂ : discountBase p W₁ s₀ ω₁ = discountBase p W₂ s₀ ω₂ := by
      simp [discountBase_apply, hWeq s₀ hsR]
    have hI : (∫ u in Ioc s₀ v, (discountBase p W₁ u ω₁ / discountBase p W₁ s₀ ω₁)⁻¹ ∂nnvolume) =
        ∫ u in Ioc s₀ v, (discountBase p W₂ u ω₂ / discountBase p W₂ s₀ ω₂)⁻¹ ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have huR : u ≤ R := hu.2.trans hvR
      simp [discountBase_apply, hWeq u huR, hWeq s₀ hsR]
    rw [hI, hZ₁, hZ₂]

omit [MeasurableSpace Ω] in
private lemma lt_stoppedDiffRuinTime_iff_of_continuous {Ω' : Type*} (p : AnnuityParams)
    {W : ℝ≥0 → Ω' → ℝ} {ω : Ω'} (hW : Continuous (W · ω)) {s₀ r : ℝ≥0} (x₀ : ℝ) :
    (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω ↔
      ∀ v ∈ Icc s₀ r, 0 < shiftedReserveHat p W s₀ x₀ v ω := by
  constructor
  · intro hlt v hv
    exact shiftedReserveHat_pos_of_lt_stoppedDiffRuinTime p W s₀ x₀ hv.1
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) hlt)
  · intro hpos
    by_contra hle; push Not at hle
    obtain ⟨v₀, hv₀_eq, hsv₀, hv₀_mem⟩ :=
      isClosed_Iic.exists_hittingAfter_eq (continuous_shiftedReserveHat p s₀ x₀ hW)
        (ne_top_of_lt (hle.trans_lt (WithTop.coe_lt_top r)))
    have hv₀_le_r : v₀ ≤ r := WithTop.coe_le_coe.mp (hv₀_eq.symm.trans_le hle)
    exact (hpos v₀ ⟨hsv₀, hv₀_le_r⟩).not_ge hv₀_mem

/-- Pathwise invariance of `evalJumpChain` when two continuous driving paths agree on `[0, T]`. -/
theorem evalJumpChain_congr_on_Icc {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {Ω₁ Ω₂ : Type*} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    {ω₁ : Ω₁} {ω₂ : Ω₂} (hW₁ : Continuous (W₁ · ω₁)) (hW₂ : Continuous (W₂ · ω₂))
    {T : ℝ≥0} (hWeq : ∀ t ≤ T, W₁ t ω₁ = W₂ t ω₂) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      IsStrictJumpChain s₀ T jumps →
      evalJumpChain hp hν hγ hu₀ W₁ T s₀ x₀ jumps ω₁ =
        evalJumpChain hp hν hγ hu₀ W₂ T s₀ x₀ jumps ω₂
  | [], s₀, x₀, hsT => by
    have hT : s₀ ≤ T := hsT
    rw [evalJumpChain_nil, evalJumpChain_nil]
    rcases le_or_gt x₀ 0 with hx₀ | hx₀
    · have hτ₁ : stoppedDiffRuinTime p W₁ s₀ x₀ ω₁ = s₀ :=
        stoppedDiffRuinTime_eq_of_nonpos p W₁ s₀ hx₀ ω₁
      have hτ₂ : stoppedDiffRuinTime p W₂ s₀ x₀ ω₂ = s₀ :=
        stoppedDiffRuinTime_eq_of_nonpos p W₂ s₀ hx₀ ω₂
      rw [stoppedProcess_eq_of_ge (by rw [hτ₁, WithTop.coe_le_coe]; exact hT),
        stoppedProcess_eq_of_ge (by rw [hτ₂, WithTop.coe_le_coe]; exact hT)]
      have hu₁ : (stoppedDiffRuinTime p W₁ s₀ x₀ ω₁).untopA = s₀ := by rw [hτ₁]; rfl
      have hu₂ : (stoppedDiffRuinTime p W₂ s₀ x₀ ω₂).untopA = s₀ := by rw [hτ₂]; rfl
      rw [hu₁, hu₂, shiftedReserveHat_of_le p W₁ x₀ le_rfl ω₁,
        shiftedReserveHat_of_le p W₂ x₀ le_rfl ω₂]
    · rw [survivalCandidate_stoppedProcess_eq_ite hp hν hγ hu₀ s₀ hx₀ T hW₁,
        survivalCandidate_stoppedProcess_eq_ite hp hν hγ hu₀ s₀ hx₀ T hW₂]
      have hiff : (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W₁ s₀ x₀ ω₁ ↔
          (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W₂ s₀ x₀ ω₂ := by
        rw [lt_stoppedDiffRuinTime_iff_of_continuous p hW₁ x₀,
          lt_stoppedDiffRuinTime_iff_of_continuous p hW₂ x₀]
        refine forall₂_congr fun v hv ↦ ?_
        rw [shiftedReserveHat_congr_on_Icc p x₀ hWeq hT hv.2]
      by_cases hlt : (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W₁ s₀ x₀ ω₁
      · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt),
          shiftedReserveHat_congr_on_Icc p x₀ hWeq hT le_rfl]
      · rw [ite_eq_right hlt, ite_eq_right (mt hiff.mpr hlt)]
  | (r, y) :: rest, s₀, x₀, hchain => by
    have hsr : s₀ < r := hchain.1
    have hrT : r ≤ T := hchain.2.2.le_end
    have hsT : s₀ ≤ T := hsr.le.trans hrT
    have hiff : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W₁ s₀ x₀ ω₁ ↔
        (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W₂ s₀ x₀ ω₂ := by
      rw [lt_stoppedDiffRuinTime_iff_of_continuous p hW₁ x₀,
        lt_stoppedDiffRuinTime_iff_of_continuous p hW₂ x₀]
      refine forall₂_congr fun v hv ↦ ?_
      rw [shiftedReserveHat_congr_on_Icc p x₀ hWeq hsT (hv.2.trans hrT)]
    have hhat : shiftedReserveHat p W₁ s₀ x₀ r ω₁ = shiftedReserveHat p W₂ s₀ x₀ r ω₂ :=
      shiftedReserveHat_congr_on_Icc p x₀ hWeq hsT hrT
    rw [evalJumpChain_cons, evalJumpChain_cons]
    by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W₁ s₀ x₀ ω₁
    · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt), hhat]
      exact evalJumpChain_congr_on_Icc hp hν hγ hu₀ hW₁ hW₂ hWeq rest r
        (shiftedReserveHat p W₂ s₀ x₀ r ω₂ + y) hchain.2.2
    · rw [ite_eq_right hlt, ite_eq_right (mt hiff.mpr hlt)]

/-! ### 3. Joint Measurability of `evalJumpChain` and `chainExpectation` -/

private lemma isFiniteMeasure_nnvolume_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc a b)) := by
  have h0b : IsFiniteMeasure (nnvolume.restrict (Ioc 0 b)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    infer_instance
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (nnvolume.restrict (Ioc 0 b)) univ)⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_mono (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a))

private lemma tendsto_dyadicFloor_nnreal (x : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ((⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k)) atTop (𝓝 x) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hle1 : (⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ) / 2 ^ k ≤ (x : ℝ) := by
    rw [div_le_iff₀ hpos]; exact Nat.floor_le (by positivity)
  have hlt2 : (x : ℝ) - 1 / 2 ^ k < (⌊(x : ℝ) * 2 ^ k⌋₊ : ℝ) / 2 ^ k := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) * 2 ^ k)
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  have hpow_le : (1 : ℝ) / 2 ^ k ≤ (1 / 2 : ℝ) ^ k₀ := by
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  linarith

private lemma measurable_caratheodory {Ω' : Type*} [MeasurableSpace Ω']
    {F : ℝ≥0 → Ω' → ℝ} (hF_meas : ∀ t, Measurable (F t))
    (hF_cont : ∀ ω', Continuous (F · ω')) :
    Measurable (fun a : ℝ≥0 × Ω' ↦ F a.1 a.2) := by
  refine measurable_of_tendsto_metrizable
    (fun k : ℕ ↦ ?_)
    (tendsto_pi_nhds.mpr fun a ↦
      ((hF_cont a.2).tendsto a.1).comp (tendsto_dyadicFloor_nnreal a.1))
  let g : ℕ × Ω' → ℝ := fun b ↦ F ((b.1 : ℝ≥0) / 2 ^ k) b.2
  have hg : Measurable g := fun S hS ↦ by
    rw [show g ⁻¹' S = ⋃ n : ℕ, {n} ×ˢ (F ((n : ℝ≥0) / 2 ^ k) ⁻¹' S) by
      ext ⟨n, ω'⟩; simp [g]]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hF_meas _ hS)
  exact hg.comp (((NNReal.continuous_coe.measurable.mul measurable_const).nat_floor.comp
    measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace Ω] in
/-- Joint measurability of `shiftedReserveHat` for any measurable, continuous process `W`. -/
theorem measurable_shiftedReserveHat_of_continuous {Ω' : Type*} [MeasurableSpace Ω']
    (p : AnnuityParams) {W : ℝ≥0 → Ω' → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω', Continuous (W · ω')) :
    Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦
      shiftedReserveHat p W q.1.1 q.2.1 q.1.2 q.2.2) := by
  have hW_joint : Measurable (fun a : ℝ≥0 × Ω' ↦ W a.1 a.2) :=
    measurable_caratheodory hW_meas hW_cont
  have hZ_joint : Measurable (fun a : ℝ≥0 × Ω' ↦ discountBase p W a.1 a.2) := by
    simp_rw [discountBase_apply]
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).add
        (measurable_const.mul hW_joint))
  have hint_meas (t : ℝ≥0) : Measurable (fun ω' ↦
      ∫ u in Ioc 0 t, (discountBase p W u ω')⁻¹ ∂nnvolume) := by
    have _ := isFiniteMeasure_nnvolume_Ioc 0 t
    exact (hZ_joint.inv).stronglyMeasurable.integral_prod_left'.measurable
  have hI_joint : Measurable (fun a : ℝ≥0 × Ω' ↦
      ∫ u in Ioc 0 a.1, (discountBase p W u a.2)⁻¹ ∂nnvolume) :=
    measurable_caratheodory hint_meas fun ω' ↦
      continuous_integral_Ioc_of_forall_integrable (integrableOn_inv_discountBase p (hW_cont ω'))
  have heq : (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦ shiftedReserveHat p W q.1.1 q.2.1 q.1.2 q.2.2) =
      fun q ↦ if q.1.2 ≤ q.1.1 then q.2.1
        else (discountBase p W q.1.2 q.2.2 / discountBase p W q.1.1 q.2.2) *
          (q.2.1 - p.c * discountBase p W q.1.1 q.2.2 *
            ((∫ u in Ioc 0 q.1.2, (discountBase p W u q.2.2)⁻¹ ∂nnvolume) -
              ∫ u in Ioc 0 q.1.1, (discountBase p W u q.2.2)⁻¹ ∂nnvolume)) := by
    ext ⟨⟨s₀, r⟩, x, ω'⟩
    split_ifs with hrs
    · exact shiftedReserveHat_of_le p W x hrs ω'
    · rw [shiftedReserveHat_of_ge p W x (le_of_not_ge hrs) ω']
      have hZs₀ : discountBase p W s₀ ω' ≠ 0 := discountBase_ne_zero p W s₀ ω'
      have h1 : (∫ u in Ioc s₀ r, (discountBase p W u ω' / discountBase p W s₀ ω')⁻¹ ∂nnvolume) =
          discountBase p W s₀ ω' * ∫ u in Ioc s₀ r, (discountBase p W u ω')⁻¹ ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        field_simp [hZs₀, discountBase_ne_zero p W u ω']
      rw [h1, ← eq_sub_of_add_eq'
        (integral_Ioc_split_nnreal (le_of_not_ge hrs)
          (integrableOn_inv_discountBase p (hW_cont ω') r)).symm]
      ring
  rw [heq]
  have hZs₀ : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦ discountBase p W q.1.1 q.2.2) :=
    hZ_joint.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hZr : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦ discountBase p W q.1.2 q.2.2) :=
    hZ_joint.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hIs₀ : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦
      ∫ u in Ioc 0 q.1.1, (discountBase p W u q.2.2)⁻¹ ∂nnvolume) :=
    hI_joint.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hIr : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦
      ∫ u in Ioc 0 q.1.2, (discountBase p W u q.2.2)⁻¹ ∂nnvolume) :=
    hI_joint.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact Measurable.ite
    (measurableSet_le (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst))
    (measurable_fst.comp measurable_snd)
    ((hZr.div hZs₀).mul ((measurable_fst.comp measurable_snd).sub
      ((measurable_const.mul hZs₀).mul (hIr.sub hIs₀))))

omit [MeasurableSpace Ω] in
/-- Joint measurability of `s₀ ≤ r ∧ r < stoppedDiffRuinTime p W s₀ x₀ ω'` for any measurable,
continuous process `W`. -/
theorem measurableSet_le_and_lt_stoppedDiffRuinTime_of_continuous
    {Ω' : Type*} [MeasurableSpace Ω'] (p : AnnuityParams) {W : ℝ≥0 → Ω' → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω', Continuous (W · ω')) :
    MeasurableSet {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2.1 q.2.2} := by
  have hY_meas := measurable_shiftedReserveHat_of_continuous p hW_meas hW_cont
  have hiff (s₀ r : ℝ≥0) (x : ℝ) (ω' : Ω') :
      s₀ ≤ r ∧ (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x ω' ↔
        ∃ n : ℕ, s₀ ≤ r ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x s₀ ω' ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x r ω' ∧
          ∀ q : ℚ≥0, s₀ ≤ (q : ℝ≥0) → (q : ℝ≥0) ≤ r →
            (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x (q : ℝ≥0) ω' := by
    have hcont : Continuous (fun v ↦ shiftedReserveHat p W s₀ x v ω') :=
      continuous_shiftedReserveHat p s₀ x (hW_cont ω')
    constructor
    · rintro ⟨hsr, hlt⟩
      have hpos : ∀ v ∈ Icc s₀ r, 0 < shiftedReserveHat p W s₀ x v ω' :=
        (lt_stoppedDiffRuinTime_iff_of_continuous p (hW_cont ω') x).mp hlt
      obtain ⟨v_min, hv_mem, hv_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨s₀, left_mem_Icc.mpr hsr⟩ hcont.continuousOn
      have hmin_pos : 0 < shiftedReserveHat p W s₀ x v_min ω' := hpos v_min hv_mem
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / shiftedReserveHat p W s₀ x v_min ω')
      have hle_v : 1 / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x v_min ω' := by
        rw [div_le_iff₀ (by positivity)]
        have hn' := (div_lt_iff₀ hmin_pos).mp hn
        nlinarith
      exact ⟨n, hsr, hle_v.trans (hv_min (left_mem_Icc.mpr hsr)),
        hle_v.trans (hv_min (right_mem_Icc.mpr hsr)),
        fun q hsq hqr ↦ hle_v.trans (hv_min ⟨hsq, hqr⟩)⟩
    · rintro ⟨n, hsr, hs0, hr0, hrat⟩
      refine ⟨hsr, ?_⟩
      by_contra hle; push Not at hle
      obtain ⟨v₀, hv₀_eq, hv₀_ge, hv₀_mem⟩ :=
        isClosed_Iic.exists_hittingAfter_eq hcont
          (ne_top_of_lt (hle.trans_lt (WithTop.coe_lt_top r)))
      have hv₀_le_r : v₀ ≤ r := WithTop.coe_le_coe.mp (hv₀_eq.symm.trans_le hle)
      have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hv₀_lt_c : shiftedReserveHat p W s₀ x v₀ ω' < 1 / ((n : ℝ) + 1) :=
        lt_of_le_of_lt hv₀_mem hc_pos
      have hv₀_ne_s₀ : v₀ ≠ s₀ := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hs0)
      have hv₀_ne_r : v₀ ≠ r := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hr0)
      have hs₀_lt_v₀ : s₀ < v₀ := lt_of_le_of_ne hv₀_ge hv₀_ne_s₀.symm
      have hv₀_lt_r : v₀ < r := lt_of_le_of_ne hv₀_le_r hv₀_ne_r
      let U : Set ℝ≥0 := {v | shiftedReserveHat p W s₀ x v ω' < 1 / ((n : ℝ) + 1)} ∩ Ioo s₀ r
      have hU_open : IsOpen U := (isOpen_lt hcont continuous_const).inter isOpen_Ioo
      obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hU_open v₀ ⟨hv₀_lt_c, hs₀_lt_v₀, hv₀_lt_r⟩
      let b : ℝ≥0 := min r (v₀ + Real.toNNReal (δ / 2))
      have hv₀_lt_b : v₀ < b := lt_min hv₀_lt_r
        (lt_add_of_pos_right v₀ (Real.toNNReal_pos.mpr (by positivity)))
      obtain ⟨q, hq_btwn⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv₀_lt_b)
      have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg v₀).trans hq_btwn.1.le
      let q₀ : ℚ≥0 := ⟨q, hq_nn⟩
      have hv₀_lt_q₀ : v₀ < (q₀ : ℝ≥0) := NNReal.coe_lt_coe.mp hq_btwn.1
      have hq₀_lt_b : (q₀ : ℝ≥0) < b := NNReal.coe_lt_coe.mp hq_btwn.2
      have hq₀_mem_ball : (q₀ : ℝ≥0) ∈ Metric.ball v₀ δ := by
        rw [Metric.mem_ball, NNReal.dist_eq,
          abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv₀_lt_q₀))]
        have h1 : ((q₀ : ℝ≥0) : ℝ) < (v₀ : ℝ) + δ / 2 := by
          have hb2 : (b : ℝ) ≤ (v₀ : ℝ) + δ / 2 := by
            have := NNReal.coe_le_coe.mpr (min_le_right r (v₀ + Real.toNNReal (δ / 2)))
            rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
            exact this
          exact (NNReal.coe_lt_coe.mpr hq₀_lt_b).trans_le hb2
        linarith
      have hq₀_U := hball hq₀_mem_ball
      exact hq₀_U.1.not_ge (hrat q₀ hq₀_U.2.1.le hq₀_U.2.2.le)
  have heq : {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2.1 q.2.2} =
      ⋃ n : ℕ, {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' | q.1.1 ≤ q.1.2} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2.1 q.1.1 q.2.2} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2.1 q.1.2 q.2.2} ∩
        ⋂ r : ℚ≥0, ({q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' | q.1.1 ≤ (r : ℝ≥0) ∧ (r : ℝ≥0) ≤ q.1.2}ᶜ ∪
          {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2.1 (r : ℝ≥0) q.2.2}) := by
    ext ⟨⟨s₀, r⟩, x, ω'⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    rw [hiff]
    refine exists_congr fun n ↦ ?_
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun q ↦ by
        by_cases hq : s₀ ≤ (q : ℝ≥0) ∧ (q : ℝ≥0) ≤ r
        · exact Or.inr (h4 q hq.1 hq.2)
        · exact Or.inl hq⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, fun q hq1 hq2 ↦ ?_⟩
      rcases h4 q with hnot | hle
      · exact absurd ⟨hq1, hq2⟩ hnot
      · exact hle
  rw [heq]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine (((measurableSet_le
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).inter
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)))).inter
    (measurableSet_le measurable_const hY_meas)).inter
    (MeasurableSet.iInter fun r ↦ ?_)
  refine (((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))).compl).union
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)))

omit [MeasurableSpace Ω] in
/-- Joint measurability of `evalJumpChain` over an arbitrary continuous measurable process and
arbitrary measurable jump arrays of length `n`. -/
theorem measurable_evalJumpChain_ofFn {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {W : ℝ≥0 → Ω' → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω', Continuous (W · ω')) (T : ℝ≥0) :
    ∀ (n : ℕ) {s₀ : α → ℝ≥0} {x₀ : α → ℝ} {t : α → Fin n → ℝ≥0}
      {y : α → Fin n → ℝ} {ω : α → Ω'},
      Measurable s₀ → Measurable x₀ → Measurable t → Measurable y → Measurable ω →
      Measurable (fun a ↦ evalJumpChain hp hν hγ hu₀ W T (s₀ a) (x₀ a)
        (List.ofFn fun i : Fin n ↦ (t a i, y a i)) (ω a))
  | 0, s₀, x₀, t, y, ω, hs₀, hx₀, _, _, hω => by
    have hY_meas := measurable_shiftedReserveHat_of_continuous p hW_meas hW_cont
    have hsurv := measurableSet_le_and_lt_stoppedDiffRuinTime_of_continuous p hW_meas hW_cont
    have heq : (fun a ↦ evalJumpChain hp hν hγ hu₀ W T (s₀ a) (x₀ a)
        (List.ofFn fun i : Fin 0 ↦ (t a i, y a i)) (ω a)) = fun a ↦
        if s₀ a ≤ T then
          if s₀ a ≤ T ∧ (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a) then
            survivalCandidate p hp hν hγ hu₀ (shiftedReserveHat p W (s₀ a) (x₀ a) T (ω a))
          else 0
        else survivalCandidate p hp hν hγ hu₀ (x₀ a) := by
      ext a
      rw [List.ofFn_zero, evalJumpChain_nil]
      by_cases hsT : s₀ a ≤ T
      · rw [ite_eq_left hsT]
        rcases le_or_gt (x₀ a) 0 with hx | hx
        · have hτ : stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a) = s₀ a :=
            stoppedDiffRuinTime_eq_of_nonpos p W (s₀ a) hx (ω a)
          have hnot : ¬ (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a) := by
            rw [hτ, WithTop.coe_lt_coe]; exact not_lt.mpr hsT
          rw [ite_eq_right (fun h ↦ hnot h.2),
            stoppedProcess_eq_of_ge (by rw [hτ, WithTop.coe_le_coe]; exact hsT)]
          have hu : (stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a)).untopA = s₀ a := by
            rw [hτ]; rfl
          rw [hu, shiftedReserveHat_of_le p W (x₀ a) le_rfl (ω a)]
          exact survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hx
        · rw [survivalCandidate_stoppedProcess_eq_ite hp hν hγ hu₀ (s₀ a) hx T (hW_cont (ω a))]
          by_cases hlt : (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a)
          · simp only [hsT, hlt, and_self, ↓reduceIte]
          · simp only [hlt, and_false, ↓reduceIte]
      · rw [ite_eq_right hsT]
        have hle : (T : WithTop ℝ≥0) ≤ stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a) :=
          (WithTop.coe_le_coe.mpr (not_le.mp hsT).le).trans
            (stoppedDiffRuinTime_ge p W (s₀ a) (x₀ a) (ω a))
        rw [stoppedProcess_eq_of_le hle,
          shiftedReserveHat_of_le p W (x₀ a) (not_le.mp hsT).le (ω a)]
    rw [heq]
    let mapT : α → (ℝ≥0 × ℝ≥0) × ℝ × Ω' := fun a ↦ ((s₀ a, T), (x₀ a, ω a))
    have hmapT : Measurable mapT := (hs₀.prodMk measurable_const).prodMk (hx₀.prodMk hω)
    exact Measurable.ite (measurableSet_le hs₀ measurable_const)
      (Measurable.ite (hmapT hsurv)
        ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp (hY_meas.comp hmapT))
        measurable_const)
      ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp hx₀)
  | n + 1, s₀, x₀, t, y, ω, hs₀, hx₀, ht, hy, hω => by
    have hY_meas := measurable_shiftedReserveHat_of_continuous p hW_meas hW_cont
    have hsurv := measurableSet_le_and_lt_stoppedDiffRuinTime_of_continuous p hW_meas hW_cont
    have heq_set : {a : α |
        (t a 0 : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a)} =
        {a : α | t a 0 < s₀ a} ∪ {a : α | s₀ a ≤ t a 0 ∧
          (t a 0 : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a)} := by
      ext a
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro hlt
        rcases lt_or_ge (t a 0) (s₀ a) with hlt' | hle'
        · exact Or.inl hlt'
        · exact Or.inr ⟨hle', hlt⟩
      · rintro (hlt' | ⟨_, hlt⟩)
        · exact (WithTop.coe_lt_coe.mpr hlt').trans_le
            (stoppedDiffRuinTime_ge p W (s₀ a) (x₀ a) (ω a))
        · exact hlt
    have ht0 : Measurable (fun a ↦ t a 0) := (measurable_pi_apply 0).comp ht
    have hy0 : Measurable (fun a ↦ y a 0) := (measurable_pi_apply 0).comp hy
    let map0 : α → (ℝ≥0 × ℝ≥0) × ℝ × Ω' := fun a ↦ ((s₀ a, t a 0), (x₀ a, ω a))
    have hmap0 : Measurable map0 := (hs₀.prodMk ht0).prodMk (hx₀.prodMk hω)
    have hcond_meas : MeasurableSet {a : α |
        (t a 0 : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a)} := by
      rw [heq_set]
      exact (measurableSet_lt ht0 hs₀).union (hmap0 hsurv)
    have hrec := measurable_evalJumpChain_ofFn hp hν hγ hu₀ hW_meas hW_cont T n
      (s₀ := fun a ↦ t a 0)
      (x₀ := fun a ↦ shiftedReserveHat p W (s₀ a) (x₀ a) (t a 0) (ω a) + y a 0)
      (t := fun a i ↦ t a i.succ) (y := fun a i ↦ y a i.succ) (ω := ω)
      ht0 ((hY_meas.comp hmap0).add hy0)
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp ht)
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp hy) hω
    have heq_fn : (fun a ↦ evalJumpChain hp hν hγ hu₀ W T (s₀ a) (x₀ a)
        (List.ofFn fun i : Fin (n + 1) ↦ (t a i, y a i)) (ω a)) = fun a ↦
        if (t a 0 : WithTop ℝ≥0) < stoppedDiffRuinTime p W (s₀ a) (x₀ a) (ω a) then
          evalJumpChain hp hν hγ hu₀ W T (t a 0)
            (shiftedReserveHat p W (s₀ a) (x₀ a) (t a 0) (ω a) + y a 0)
            (List.ofFn fun i : Fin n ↦ (t a i.succ, y a i.succ)) (ω a)
        else 0 := by
      ext a
      rw [List.ofFn_succ]
      rfl
    rw [heq_fn]
    exact Measurable.ite hcond_meas hrec measurable_const

/-- Measurability of `ω ↦ evalJumpChain ... jumps ω` on any `ReserveModel`. -/
theorem measurable_evalJumpChain {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) {x : Ω → ℝ}
    (hx : Measurable[m.ℱ s₀] x) :
    Measurable (fun ω ↦ evalJumpChain hp hν hγ hu₀ m.W T s₀ (x ω) jumps ω) := by
  have hW_meas : ∀ t, Measurable (m.W t) :=
    fun t ↦ (hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
  have heq : (fun ω ↦ evalJumpChain hp hν hγ hu₀ m.W T s₀ (x ω) jumps ω) =
      fun ω ↦ evalJumpChain hp hν hγ hu₀ m.W T s₀ (x ω)
        (List.ofFn fun i : Fin jumps.length ↦ jumps.get i) ω := by
    ext ω; rw [List.ofFn_get]
  rw [heq]
  exact measurable_evalJumpChain_ofFn hp hν hγ hu₀ hW_meas hm.continuous_W T jumps.length
    measurable_const (hx.mono (m.ℱ.le s₀) le_rfl) measurable_const measurable_const measurable_id

/-- Joint measurability of `chainExpectation` in initial time, initial capital, and jump array. -/
theorem measurable_chainExpectation {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) :
    ∀ n : ℕ, Measurable (fun q : (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) ↦
      chainExpectation hp hν hγ hu₀ m T q.1.1 q.1.2
        (List.ofFn fun i : Fin n ↦ (q.2.1 i, q.2.2 i)))
  | 0 => by
    have := hm.isProbabilityMeasure
    have hW_meas : ∀ t, Measurable (m.W t) :=
      fun t ↦ (hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
    have hint_meas := measurable_evalJumpChain_ofFn hp hν hγ hu₀ hW_meas hm.continuous_W T 0
      (s₀ := fun z : ((ℝ≥0 × ℝ) × (Fin 0 → ℝ≥0) × (Fin 0 → ℝ)) × Ω ↦ z.1.1.1)
      (x₀ := fun z ↦ z.1.1.2) (t := fun z ↦ z.1.2.1) (y := fun z ↦ z.1.2.2) (ω := Prod.snd)
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd
    have heq : (fun q : (ℝ≥0 × ℝ) × (Fin 0 → ℝ≥0) × (Fin 0 → ℝ) ↦
        chainExpectation hp hν hγ hu₀ m T q.1.1 q.1.2
          (List.ofFn fun i : Fin 0 ↦ (q.2.1 i, q.2.2 i))) =
        fun q ↦ ∫ ω, evalJumpChain hp hν hγ hu₀ m.W T q.1.1 q.1.2
          (List.ofFn fun i : Fin 0 ↦ (q.2.1 i, q.2.2 i)) ω ∂m.P := by
      ext q; simp only [List.ofFn_zero]; rfl
    rw [heq]
    exact hint_meas.stronglyMeasurable.integral_prod_right'.measurable
  | n + 1 => by
    have := hm.isProbabilityMeasure
    have hW_meas : ∀ t, Measurable (m.W t) :=
      fun t ↦ (hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
    have hY_meas := measurable_shiftedReserveHat_of_continuous p hW_meas hm.continuous_W
    have hsurv :=
      measurableSet_le_and_lt_stoppedDiffRuinTime_of_continuous p hW_meas hm.continuous_W
    have ih := measurable_chainExpectation hp hν hγ hu₀ hm T n
    let s₀_fn : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω → ℝ≥0 :=
      fun z ↦ z.1.1.1
    let x₀_fn : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω → ℝ :=
      fun z ↦ z.1.1.2
    let t0_fn : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω → ℝ≥0 :=
      fun z ↦ z.1.2.1 0
    let y0_fn : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω → ℝ :=
      fun z ↦ z.1.2.2 0
    have hs₀_m : Measurable s₀_fn := measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hx₀_m : Measurable x₀_fn := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have ht0_m : Measurable t0_fn :=
      (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hy0_m : Measurable y0_fn :=
      (measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    let map0 : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω →
        (ℝ≥0 × ℝ≥0) × ℝ × Ω := fun z ↦ ((s₀_fn z, t0_fn z), (x₀_fn z, z.2))
    have hmap0 : Measurable map0 := (hs₀_m.prodMk ht0_m).prodMk (hx₀_m.prodMk measurable_snd)
    have hcond_set : MeasurableSet {z : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω |
        (t0_fn z : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W (s₀_fn z) (x₀_fn z) z.2} := by
      have heq_s : {z |
          (t0_fn z : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W (s₀_fn z) (x₀_fn z) z.2} =
          {z | t0_fn z < s₀_fn z} ∪ {z | s₀_fn z ≤ t0_fn z ∧
            (t0_fn z : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W (s₀_fn z) (x₀_fn z) z.2} := by
        ext z; simp only [mem_ofPred_eq, mem_union]
        constructor
        · intro hlt
          rcases lt_or_ge (t0_fn z) (s₀_fn z) with hlt' | hle'
          · exact Or.inl hlt'
          · exact Or.inr ⟨hle', hlt⟩
        · rintro (hlt' | ⟨_, hlt⟩)
          · exact (WithTop.coe_lt_coe.mpr hlt').trans_le
              (stoppedDiffRuinTime_ge p m.W (s₀_fn z) (x₀_fn z) z.2)
          · exact hlt
      rw [heq_s]
      exact (measurableSet_lt ht0_m hs₀_m).union (hmap0 hsurv)
    let shiftQ : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω →
        (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) :=
      fun z ↦ ((t0_fn z, shiftedReserveHat p m.W (s₀_fn z) (x₀_fn z) (t0_fn z) z.2 + y0_fn z),
        (fun i ↦ z.1.2.1 i.succ, fun i ↦ z.1.2.2 i.succ))
    have hshiftQ : Measurable shiftQ :=
      (ht0_m.prodMk ((hY_meas.comp hmap0).add hy0_m)).prodMk
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hint_meas : Measurable (fun z : ((ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ)) × Ω ↦
        if (t0_fn z : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W (s₀_fn z) (x₀_fn z) z.2 then
          chainExpectation hp hν hγ hu₀ m T (shiftQ z).1.1 (shiftQ z).1.2
            (List.ofFn fun i : Fin n ↦ ((shiftQ z).2.1 i, (shiftQ z).2.2 i))
        else 0) :=
      Measurable.ite hcond_set (ih.comp hshiftQ) measurable_const
    have heq : (fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) ↦
        chainExpectation hp hν hγ hu₀ m T q.1.1 q.1.2
          (List.ofFn fun i : Fin (n + 1) ↦ (q.2.1 i, q.2.2 i))) =
        fun q ↦ ∫ ω, (if (t0_fn (q, ω) : WithTop ℝ≥0) <
            stoppedDiffRuinTime p m.W (s₀_fn (q, ω)) (x₀_fn (q, ω)) ω then
          chainExpectation hp hν hγ hu₀ m T (shiftQ (q, ω)).1.1 (shiftQ (q, ω)).1.2
            (List.ofFn fun i : Fin n ↦ ((shiftQ (q, ω)).2.1 i, (shiftQ (q, ω)).2.2 i))
        else 0) ∂m.P := by
      ext q; simp only [List.ofFn_succ]; rfl
    rw [heq]
    exact hint_meas.stronglyMeasurable.integral_prod_right'.measurable

end JumpChainMeasurability

end Papers.arxiv_2601_01447

end
