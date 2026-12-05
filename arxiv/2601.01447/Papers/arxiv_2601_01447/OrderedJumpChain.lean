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

public import PaperLib.Probability.BrownianMotion.ParabolicDrift
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Papers.arxiv_2601_01447.StrongMarkovFactorization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic

/-!
# Ordered Jump Chains and Measurable Point-Measure Enumeration

Path-rescaling helpers, measurable enumeration of finite integer-valued jump measures on
$\mathbb{R}_{\ge 0} \times \mathbb{R}$, and permutation-invariant evaluation `evalOrderedChain` /
`evalConfig` (Section 3, Lemma 4, lines 366–375) for Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».pathToReal`: rescaled unit-interval path evaluation on $[0, R]$.
* `Papers.«arxiv-2601.01447».GoodJumpMeasure`: set of finite integer-valued measures on
  $\mathbb{R}_{\ge 0} \times \mathbb{R}$.
* `Papers.«arxiv-2601.01447».jumpCard`, `Papers.«arxiv-2601.01447».goodJumpPt`: measurable
  point-count and occurrence enumeration on `GoodJumpMeasure`.
* `Papers.«arxiv-2601.01447».evalOrderedChain`, `Papers.«arxiv-2601.01447».evalConfig`: sorted
  jump-chain evaluator on unordered tuples and finite integer-valued jump measures.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `pathToReal`, `GoodJumpMeasure`, `jumpCard`,
  `goodJumpPt`, `evalOrderedChain`, `evalConfig`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section OrderedJumpChain

/-! ### 1. Path Reindexing and Congruence Helpers -/

/-- Rescaled unit-interval path evaluation on $[0, R]$. -/
@[expose] def pathToReal (R : ℝ≥0) (t : ℝ≥0) (γ : C(unitInterval, ℝ)) : ℝ :=
  if 0 < R then γ (Set.projIcc 0 1 zero_le_one ((t : ℝ) / R)) else 0

theorem pathToReal_apply (R t : ℝ≥0) (γ : C(unitInterval, ℝ)) :
    pathToReal R t γ =
      if 0 < R then γ (Set.projIcc 0 1 zero_le_one ((t : ℝ) / R)) else 0 := rfl

theorem measurable_pathToReal (R t : ℝ≥0) : Measurable (pathToReal R t) := by
  change Measurable fun γ ↦ pathToReal R t γ
  by_cases hR : 0 < R
  · simp only [pathToReal_apply, hR, ↓reduceIte]
    exact ContinuousMap.measurable_eval _
  · simp only [pathToReal_apply, hR, ↓reduceIte]
    exact measurable_const

theorem continuous_pathToReal (R : ℝ≥0) (γ : C(unitInterval, ℝ)) :
    Continuous (pathToReal R · γ) := by
  simp only [pathToReal_apply]
  split_ifs
  · exact γ.continuous.comp (continuous_projIcc.comp (NNReal.continuous_coe.div_const (R : ℝ)))
  · exact continuous_const

theorem pathToReal_pathOnIcc_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (W · ω)) {R t : ℝ≥0} (hR : 0 < R) (htR : t ≤ R) :
    pathToReal R t (pathOnIcc R W ω) = W t ω := by
  have hmem : (t : ℝ) / R ∈ unitInterval :=
    ⟨div_nonneg t.coe_nonneg R.coe_nonneg,
      (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr htR)⟩
  rw [pathToReal_apply, ite_eq_left hR, Set.projIcc_of_mem zero_le_one hmem,
    pathOnIcc_apply_of_continuous hW]
  congr 1
  ext
  simp [Real.coe_toNNReal _ hmem.1, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hR).ne']

theorem measurable_pathOnIcc_of_eval {Ω' : Type*} [MeasurableSpace Ω']
    (R : ℝ≥0) (W : ℝ≥0 → Ω' → ℝ) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_meas : Measurable (fun ω t ↦ W t ω)) :
    Measurable (pathOnIcc R W) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  have hev : (fun ω ↦ pathOnIcc R W ω u) =
      (Function.eval (R * (u : ℝ).toNNReal)) ∘ (fun ω t ↦ W t ω) := by
    ext ω; exact pathOnIcc_apply_of_continuous (hW_cont ω) u
  rw [hev]
  exact (measurable_pi_apply _).comp hW_meas

private lemma shiftedReserveHat_congr_on_Icc' {Ω₁ Ω₂ : Type*} (p : AnnuityParams)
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
    have hI :
        (∫ u in Ioc s₀ v, (discountBase p W₁ u ω₁ / discountBase p W₁ s₀ ω₁)⁻¹ ∂nnvolume) =
          ∫ u in Ioc s₀ v, (discountBase p W₂ u ω₂ / discountBase p W₂ s₀ ω₂)⁻¹ ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      simp [discountBase_apply, hWeq u (hu.2.trans hvR), hWeq s₀ hsR]
    rw [hI, hZ₁, hZ₂]

private lemma hittingAfter_eq_coe_iff_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {s₀ r : ℝ≥0} (hsr : s₀ ≤ r) :
    hittingAfter (fun v (_ : Unit) ↦ f v) (Iic 0) s₀ () = (r : WithTop ℝ≥0) ↔
      (∀ v ∈ Ico s₀ r, 0 < f v) ∧ f r ≤ 0 := by
  constructor
  · intro heq
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · by_contra hvle; push Not at hvle
      have hle : hittingAfter (fun v (_ : Unit) ↦ f v) (Iic 0) s₀ () ≤ (v : WithTop ℝ≥0) :=
        hittingAfter_le_of_mem hv.1 (show f v ∈ Iic 0 from hvle)
      rw [heq, WithTop.coe_le_coe] at hle
      exact hv.2.not_ge hle
    · obtain ⟨v, hv_eq, _, hv_mem⟩ := isClosed_Iic.exists_hittingAfter_eq hf
        (by rw [heq]; exact WithTop.coe_ne_top)
      have hvr : v = r := WithTop.coe_injective (hv_eq.symm.trans heq)
      exact hvr ▸ hv_mem
  · rintro ⟨hpos, hle⟩
    refine le_antisymm (hittingAfter_le_of_mem hsr hle) ?_
    simp only [hittingAfter_def, mem_Iic]
    split_ifs with h
    · refine WithTop.coe_le_coe.mpr (le_csInf h fun v ⟨hsv, hfv⟩ ↦ ?_)
      by_contra hvr; push Not at hvr
      exact (hpos v ⟨hsv, hvr⟩).not_ge hfv
    · exact le_top

private lemma chainAvoidsHitting_cons_iff {Ω' : Type*} (p : AnnuityParams) (W : ℝ≥0 → Ω' → ℝ)
    (s₀ r : ℝ≥0) (x₀ y : ℝ) (rest : List (ℝ≥0 × ℝ)) (ω : Ω') :
    ChainAvoidsHitting p W s₀ x₀ ((r, y) :: rest) ω ↔
      (r : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W s₀ x₀ ω ∧
        ChainAvoidsHitting p W r (shiftedReserveHat p W s₀ x₀ r ω + y) rest ω := Iff.rfl

theorem chainAvoidsHitting_congr_on_Icc {Ω₁ Ω₂ : Type*} (p : AnnuityParams)
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hW₁ : Continuous (W₁ · ω₁)) (hW₂ : Continuous (W₂ · ω₂))
    {T : ℝ≥0} (hWeq : ∀ t ≤ T, W₁ t ω₁ = W₂ t ω₂) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      IsStrictJumpChain s₀ T jumps →
      (ChainAvoidsHitting p W₁ s₀ x₀ jumps ω₁ ↔ ChainAvoidsHitting p W₂ s₀ x₀ jumps ω₂)
  | [], _, _, _ => Iff.rfl
  | (r, y) :: rest, s₀, x₀, hchain => by
    have hsr : s₀ < r := hchain.1
    have hrT : r ≤ T := hchain.2.2.le_end
    have hsT : s₀ ≤ T := hsr.le.trans hrT
    have hhat : shiftedReserveHat p W₁ s₀ x₀ r ω₁ = shiftedReserveHat p W₂ s₀ x₀ r ω₂ :=
      shiftedReserveHat_congr_on_Icc' p x₀ hWeq hsT hrT
    have hiff_eq : (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W₁ s₀ x₀ ω₁ ↔
        (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W₂ s₀ x₀ ω₂ := by
      have h1 : stoppedDiffRuinTime p W₁ s₀ x₀ ω₁ = (r : WithTop ℝ≥0) ↔
          (∀ v ∈ Ico s₀ r, 0 < shiftedReserveHat p W₁ s₀ x₀ v ω₁) ∧
            shiftedReserveHat p W₁ s₀ x₀ r ω₁ ≤ 0 :=
        hittingAfter_eq_coe_iff_of_continuous (continuous_shiftedReserveHat p s₀ x₀ hW₁) hsr.le
      have h2 : stoppedDiffRuinTime p W₂ s₀ x₀ ω₂ = (r : WithTop ℝ≥0) ↔
          (∀ v ∈ Ico s₀ r, 0 < shiftedReserveHat p W₂ s₀ x₀ v ω₂) ∧
            shiftedReserveHat p W₂ s₀ x₀ r ω₂ ≤ 0 :=
        hittingAfter_eq_coe_iff_of_continuous (continuous_shiftedReserveHat p s₀ x₀ hW₂) hsr.le
      rw [eq_comm, h1, eq_comm (a := (r : WithTop ℝ≥0)), h2, hhat]
      refine and_congr (forall₂_congr fun v hv ↦ ?_) Iff.rfl
      rw [shiftedReserveHat_congr_on_Icc' p x₀ hWeq hsT (hv.2.le.trans hrT)]
    rw [chainAvoidsHitting_cons_iff, chainAvoidsHitting_cons_iff]
    refine and_congr (not_congr hiff_eq) ?_
    rw [hhat]
    exact chainAvoidsHitting_congr_on_Icc p hW₁ hW₂ hWeq rest r
      (shiftedReserveHat p W₂ s₀ x₀ r ω₂ + y) hchain.2.2

/-! ### 2. Finite Integer-Valued Jump Measures and Enumeration -/

/-- Finite integer-valued point measures on $\mathbb{R}_{\ge 0} \times \mathbb{R}$. -/
def GoodJumpMeasure : Set (Measure (ℝ≥0 × ℝ)) :=
  {ξ | IsFiniteMeasure ξ ∧ ξ.IsIntegerValued}

theorem mem_goodJumpMeasure_iff {ξ : Measure (ℝ≥0 × ℝ)} :
    ξ ∈ GoodJumpMeasure ↔ IsFiniteMeasure ξ ∧ ξ.IsIntegerValued := Iff.rfl

theorem measurableSet_goodJumpMeasure : MeasurableSet GoodJumpMeasure := by
  let S₁ : Set (Set ℝ≥0) := {A | ∃ q : ℚ≥0, A = Iic (q : ℝ≥0)}
  let S₂ : Set (Set ℝ) := {B | ∃ q : ℚ, B = Iic (q : ℝ)}
  let S_rect : Set (Set (ℝ≥0 × ℝ)) :=
    {s | ∃ (q₁ : ℚ≥0) (q₂ : ℚ), s = Iic (q₁ : ℝ≥0) ×ˢ Iic (q₂ : ℝ)}
  have hpi : IsPiSystem S_rect := by
    rintro _ ⟨q₁, q₂, rfl⟩ _ ⟨q₁', q₂', rfl⟩ _
    refine ⟨min q₁ q₁', min q₂ q₂', ?_⟩
    ext ⟨t, y⟩
    simp [le_min_iff]
  have hm₁ : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, rfl⟩
      have heq : Iic a = ⋂ (q : ℚ≥0), ⋂ (_ : a < (q : ℝ≥0)), Iic (q : ℝ≥0) := by
        ext x
        simp only [mem_Iic, mem_iInter]
        constructor
        · intro hxa q haq; exact hxa.trans haq.le
        · intro hq
          by_contra hax; push Not at hax
          obtain ⟨r, har, hrx⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hax)
          have hr_nn : 0 ≤ r := by exact_mod_cast (NNReal.coe_nonneg a).trans har.le
          let q : ℚ≥0 := ⟨r, hr_nn⟩
          have h1 : x ≤ (q : ℝ≥0) := hq q (NNReal.coe_lt_coe.mp har)
          have h1' : (x : ℝ) ≤ r := by exact_mod_cast h1
          exact hrx.not_ge h1'
      rw [heq]
      have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
      exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨q, rfl⟩
    · rintro _ ⟨q, rfl⟩; exact measurableSet_Iic
  have hm₂ : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s hs
      rw [mem_iUnion] at hs
      obtain ⟨q, hq⟩ := hs
      rw [mem_singleton_iff] at hq
      exact MeasurableSpace.measurableSet_generateFrom ⟨q, hq⟩
    · rintro _ ⟨q, rfl⟩; exact measurableSet_Iic
  have hgen :
      (inferInstance : MeasurableSpace (ℝ≥0 × ℝ)) = MeasurableSpace.generateFrom S_rect := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ≥0) ⊔
          MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace ℝ) ≤
        MeasurableSpace.generateFrom S_rect
      refine sup_le ?_ ?_
      · rw [hm₁, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨q₁, rfl⟩, rfl⟩
        have heq : (Prod.fst : ℝ≥0 × ℝ → ℝ≥0) ⁻¹' Iic (q₁ : ℝ≥0) =
            ⋃ n : ℕ, Iic (q₁ : ℝ≥0) ×ˢ Iic ((n : ℚ) : ℝ) := by
          ext ⟨t, y⟩
          simp only [mem_preimage, mem_Iic, mem_iUnion, mem_prod]
          refine ⟨fun h ↦ ?_, fun ⟨_, hn⟩ ↦ hn.1⟩
          obtain ⟨n, hn⟩ := exists_nat_ge y
          exact ⟨n, h, by exact_mod_cast hn⟩
        rw [heq]
        exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom S_rect) _ _ fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨q₁, (n : ℚ), rfl⟩
      · rw [hm₂, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨q₂, rfl⟩, rfl⟩
        have heq : (Prod.snd : ℝ≥0 × ℝ → ℝ) ⁻¹' Iic (q₂ : ℝ) =
            ⋃ n : ℕ, Iic ((n : ℚ≥0) : ℝ≥0) ×ˢ Iic (q₂ : ℝ) := by
          ext ⟨t, y⟩
          simp only [mem_preimage, mem_Iic, mem_iUnion, mem_prod]
          refine ⟨fun h ↦ ?_, fun ⟨_, hn⟩ ↦ hn.2⟩
          obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
          exact ⟨n, by exact_mod_cast hn, h⟩
        rw [heq]
        exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom S_rect) _ _ fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨(n : ℚ≥0), q₂, rfl⟩
    · rintro _ ⟨q₁, q₂, rfl⟩
      exact measurableSet_Iic.prod measurableSet_Iic
  have heq_good : GoodJumpMeasure =
      {ξ : Measure (ℝ≥0 × ℝ) | ∃ n : ℕ, ξ univ = n} ∩
        ⋂ q₁ : ℚ≥0, ⋂ q₂ : ℚ,
          {ξ : Measure (ℝ≥0 × ℝ) | ∃ n : ℕ, ξ (Iic (q₁ : ℝ≥0) ×ˢ Iic (q₂ : ℝ)) = n} := by
    ext ξ
    simp only [mem_goodJumpMeasure_iff, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hfin, hint⟩
      exact ⟨hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top ξ univ),
        fun q₁ q₂ ↦ hint.exists_eq_natCast (measurableSet_Iic.prod measurableSet_Iic)
          (measure_lt_top ξ _)⟩
    · rintro ⟨⟨n₀, hn₀⟩, hrect⟩
      have hfin : IsFiniteMeasure ξ := ⟨by rw [hn₀]; exact ENNReal.natCast_lt_top n₀⟩
      refine ⟨hfin, Measure.isIntegerValued_of_isPiSystem hgen hpi ?_ ⟨n₀, hn₀⟩⟩
      rintro _ ⟨q₁, q₂, rfl⟩
      exact hrect q₁ q₂
  rw [heq_good]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦ ?_)
  · have hU : {ξ : Measure (ℝ≥0 × ℝ) | ∃ n : ℕ, ξ univ = n} =
        ⋃ n : ℕ, (fun ξ : Measure (ℝ≥0 × ℝ) ↦ ξ univ) ⁻¹' {(n : ℝ≥0∞)} := by
      ext ξ; simp
    rw [hU]
    exact MeasurableSet.iUnion fun n ↦
      Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton _)
  · have hR : {ξ : Measure (ℝ≥0 × ℝ) | ∃ n : ℕ, ξ (Iic (q₁ : ℝ≥0) ×ˢ Iic (q₂ : ℝ)) = n} =
        ⋃ n : ℕ, (fun ξ : Measure (ℝ≥0 × ℝ) ↦ ξ (Iic (q₁ : ℝ≥0) ×ˢ Iic (q₂ : ℝ))) ⁻¹'
          {(n : ℝ≥0∞)} := by
      ext ξ; simp
    rw [hR]
    exact MeasurableSet.iUnion fun n ↦
      Measure.measurable_coe (measurableSet_Iic.prod measurableSet_Iic) (measurableSet_singleton _)

private lemma exists_goodJumpEnum :
    ∃ e : Measure (ℝ≥0 × ℝ) → ℕ → Option (ℝ≥0 × ℝ), Measurable e ∧
      (∀ ξ ∈ GoodJumpMeasure, ∀ k : ℕ, e ξ k = none ↔ ξ univ ≤ k) ∧
      (∀ ξ ∈ GoodJumpMeasure, ξ = Measure.sum fun k ↦ (e ξ k).elim 0 Measure.dirac) := by
  classical
  let G := GoodJumpMeasure
  obtain ⟨e₀, he₀_meas, he₀_none, he₀_sum⟩ :=
    Measurable.exists_finite_occurrence_enumeration
      (measurable_subtype_coe : Measurable (Subtype.val : G → Measure (ℝ≥0 × ℝ)))
      (fun ξ ↦ ξ.2.1) (fun ξ ↦ ξ.2.2)
  let e : Measure (ℝ≥0 × ℝ) → ℕ → Option (ℝ≥0 × ℝ) :=
    fun ξ ↦ if h : ξ ∈ GoodJumpMeasure then e₀ ⟨ξ, h⟩ else fun _ ↦ none
  have he_meas : Measurable e := by
    rw [measurable_pi_iff]
    intro k S hS
    let φ : G → Measure (ℝ≥0 × ℝ) := Subtype.val
    have hφ_emb : MeasurableEmbedding φ :=
      MeasurableEmbedding.subtype_coe measurableSet_goodJumpMeasure
    have hpre : (fun ξ ↦ e ξ k) ⁻¹' S =
        (φ '' ((fun η : G ↦ e₀ η k) ⁻¹' S)) ∪
          (if none ∈ S then GoodJumpMeasureᶜ else ∅) := by
      ext ξ
      simp only [mem_preimage, e, mem_union, mem_image, Subtype.exists, φ]
      by_cases hξ : ξ ∈ GoodJumpMeasure
      · by_cases hnone : none ∈ S
        · simp only [hξ, ↓reduceDIte, hnone, ↓reduceIte, mem_compl_iff, not_true_eq_false,
            or_false]
          exact ⟨fun hs ↦ ⟨ξ, hξ, hs, rfl⟩, fun ⟨_, _, hs, heq⟩ ↦ heq ▸ hs⟩
        · simp only [hξ, ↓reduceDIte, hnone, ↓reduceIte, mem_empty_iff_false, or_false]
          exact ⟨fun hs ↦ ⟨ξ, hξ, hs, rfl⟩, fun ⟨_, _, hs, heq⟩ ↦ heq ▸ hs⟩
      · by_cases hnone : none ∈ S
        · simp only [hξ, ↓reduceDIte, hnone, ↓reduceIte, mem_compl_iff, not_false_eq_true, or_true]
        · simp only [hξ, ↓reduceDIte, hnone, ↓reduceIte, mem_empty_iff_false, or_false]
          exact ⟨False.elim, fun ⟨_, hη, _, heq⟩ ↦ hξ (heq ▸ hη)⟩
    rw [hpre]
    refine (hφ_emb.measurableSet_image.mpr
      (((measurable_pi_apply k).comp he₀_meas) hS)).union ?_
    split_ifs
    · exact measurableSet_goodJumpMeasure.compl
    · exact MeasurableSet.empty
  refine ⟨e, he_meas, ?_, ?_⟩
  · intro ξ hξ k
    simp only [e, hξ, ↓reduceDIte]
    exact he₀_none ⟨ξ, hξ⟩ k
  · intro ξ hξ
    simp only [e, hξ, ↓reduceDIte]
    exact he₀_sum ⟨ξ, hξ⟩

private def goodJumpEnum (ξ : Measure (ℝ≥0 × ℝ)) (k : ℕ) : Option (ℝ≥0 × ℝ) :=
  exists_goodJumpEnum.choose ξ k

private lemma measurable_goodJumpEnum : Measurable goodJumpEnum :=
  exists_goodJumpEnum.choose_spec.1

private lemma goodJumpEnum_none_iff {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∈ GoodJumpMeasure) (k : ℕ) :
    goodJumpEnum ξ k = none ↔ ξ univ ≤ k :=
  exists_goodJumpEnum.choose_spec.2.1 ξ hξ k

private lemma eq_sum_goodJumpEnum {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∈ GoodJumpMeasure) :
    ξ = Measure.sum fun k ↦ (goodJumpEnum ξ k).elim 0 Measure.dirac :=
  exists_goodJumpEnum.choose_spec.2.2 ξ hξ

/-- Total number of jump occurrences in a finite integer-valued jump measure. -/
def jumpCard (ξ : Measure (ℝ≥0 × ℝ)) : ℕ :=
  ⌊(ξ univ).toReal⌋₊

theorem measurable_jumpCard : Measurable jumpCard :=
  (ENNReal.measurable_toReal.comp (Measure.measurable_coe MeasurableSet.univ)).nat_floor

theorem jumpCard_eq_of_univ_eq {ξ : Measure (ℝ≥0 × ℝ)} {n : ℕ} (h : ξ univ = n) :
    jumpCard ξ = n := by
  simp [jumpCard, h]

theorem coe_jumpCard_eq {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∈ GoodJumpMeasure) :
    (jumpCard ξ : ℝ≥0∞) = ξ univ := by
  have := hξ.1
  obtain ⟨n, hn⟩ := hξ.2.exists_eq_natCast MeasurableSet.univ (measure_lt_top ξ univ)
  rw [jumpCard_eq_of_univ_eq hn, hn]

/-- $k$-th measurably enumerated jump atom `(time, size)` of `ξ` (defaulting to `(0, 0)`). -/
def goodJumpPt (ξ : Measure (ℝ≥0 × ℝ)) (k : ℕ) : ℝ≥0 × ℝ :=
  (goodJumpEnum ξ k).elim (0, 0) id

theorem measurable_goodJumpPt (k : ℕ) : Measurable (fun ξ ↦ goodJumpPt ξ k) :=
  (Option.measurable_elim (0, 0) measurable_id).comp
    ((measurable_pi_apply k).comp measurable_goodJumpEnum)

theorem eq_sum_dirac_goodJumpPt {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∈ GoodJumpMeasure) :
    ξ = ∑ i : Fin (jumpCard ξ), Measure.dirac (goodJumpPt ξ i.val) := by
  have := hξ.1
  have hsum := eq_sum_goodJumpEnum hξ
  let m := jumpCard ξ
  have hm : ξ univ = m := (coe_jumpCard_eq hξ).symm
  change ξ = ∑ i : Fin m, Measure.dirac (goodJumpPt ξ i.val)
  ext S hS
  conv_lhs => rw [hsum]
  rw [Measure.sum_apply _ hS]
  have hfin : (∑ i : Fin m, Measure.dirac (goodJumpPt ξ i.val)) S =
      ∑ k ∈ Finset.range m, (goodJumpEnum ξ k).elim 0 Measure.dirac S := by
    have hsum_dirac : (∑ i : Fin m, Measure.dirac (goodJumpPt ξ i.val)) S =
        ∑ i : Fin m, Measure.dirac (goodJumpPt ξ i.val) S := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [hsum_dirac, Fin.sum_univ_eq_sum_range (fun k ↦ Measure.dirac (goodJumpPt ξ k) S)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : (k : ℝ≥0∞) < ξ univ := by
      rw [hm]; exact Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    have hne : goodJumpEnum ξ k ≠ none :=
      mt (goodJumpEnum_none_iff hξ k).mp (not_le_of_gt hk_lt)
    cases hopt : goodJumpEnum ξ k with
    | none => exact absurd hopt hne
    | some q => simp [goodJumpPt, hopt]
  rw [hfin, tsum_eq_sum (s := Finset.range m)]
  intro k hk
  have hle : ξ univ ≤ k := by
    rw [hm]; exact Nat.cast_le.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  simp [(goodJumpEnum_none_iff hξ k).mpr hle]

theorem goodJumpPt_perm_of_sum_dirac_eq {n : ℕ} {x : Fin n → ℝ≥0 × ℝ}
    (hx : Function.Injective x) {ξ : Measure (ℝ≥0 × ℝ)}
    (hξ : ξ = ∑ i : Fin n, Measure.dirac (x i)) :
    ξ ∈ GoodJumpMeasure ∧ jumpCard ξ = n ∧
      ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, goodJumpPt ξ j.val = x (π j) := by
  have hmem : ξ ∈ GoodJumpMeasure := by
    rw [hξ]
    refine ⟨inferInstance, Finset.isIntegerValued_sum Finset.univ fun i _ ↦
      Measure.isIntegerValued_dirac (x i)⟩
  have huniv : ξ univ = n := by
    rw [hξ]
    have hsum : (∑ i : Fin n, Measure.dirac (x i)) univ =
        ∑ i : Fin n, Measure.dirac (x i) univ := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [hsum]
    simp
  have hcard : jumpCard ξ = n := jumpCard_eq_of_univ_eq huniv
  have hsum_eq :
      ∑ j : Fin n, Measure.dirac (goodJumpPt ξ j.val) = ∑ i : Fin n, Measure.dirac (x i) := by
    have h1 := eq_sum_dirac_goodJumpPt hmem
    rw [hcard] at h1
    rw [← h1, hξ]
  let z : Fin n → ℝ≥0 × ℝ := fun j ↦ goodJumpPt ξ j.val
  have hsub : ∀ i : Fin n, ∃ j : Fin n, z j = x i := by
    intro i
    have hlhs : (∑ k : Fin n, Measure.dirac (x k)) {x i} = 1 := by
      have hsum : (∑ k : Fin n, Measure.dirac (x k)) {x i} =
          ∑ k : Fin n, Measure.dirac (x k) {x i} := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      rw [hsum, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hx.ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : (∑ j : Fin n, Measure.dirac (z j)) {x i} = 1 := by
      simpa [z, hsum_eq] using hlhs
    by_contra hno; push Not at hno
    have hzero : (∑ j : Fin n, Measure.dirac (z j)) {x i} = 0 := by
      have hsum : (∑ j : Fin n, Measure.dirac (z j)) {x i} =
          ∑ j : Fin n, Measure.dirac (z j) {x i} := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [hno j]
    rw [hzero] at hrhs
    exact zero_ne_one hrhs
  have him_sub : Finset.univ.image x ⊆ Finset.univ.image z := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j, hj⟩ := hsub i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hcard_x : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hcard_z : (Finset.univ.image z).card = n :=
    le_antisymm (Finset.card_image_le.trans (Finset.card_fin n).le)
      (le_trans hcard_x.ge (Finset.card_le_card him_sub))
  have hz_inj : Function.Injective z := by
    have hinj : Set.InjOn z (Finset.univ : Finset (Fin n)) :=
      (Finset.card_image_iff (f := z) (s := Finset.univ)).mp (by simpa using hcard_z)
    exact fun a b hab ↦ hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
  have him_eq : Finset.univ.image x = Finset.univ.image z :=
    Finset.eq_of_subset_of_card_le him_sub (by rw [hcard_x, hcard_z])
  have hz_in_x : ∀ j : Fin n, ∃ i : Fin n, x i = z j := by
    intro j
    have hj : z j ∈ Finset.univ.image x :=
      him_eq ▸ Finset.mem_image_of_mem z (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi⟩
  choose σ hσ using hz_in_x
  have hσ_inj : Function.Injective σ := fun j₁ j₂ h ↦ hz_inj (by rw [← hσ j₁, ← hσ j₂, h])
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  exact ⟨hmem, hcard, π, fun j ↦ (hσ j).symm⟩

/-! ### 3. Sorted Jump-Chain Evaluation on Unordered Configurations -/

/-- Evaluation of `evalJumpChain` along an unordered tuple `(t, y)` sorted in time. -/
@[expose] def evalOrderedChain {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) (n : ℕ)
    (t : Fin n → ℝ≥0) (y : Fin n → ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  evalJumpChain hp hν hγ hu₀ (pathToReal T) T 0 u
    (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) γ

theorem evalOrderedChain_def {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) (n : ℕ)
    (t : Fin n → ℝ≥0) (y : Fin n → ℝ) (γ : C(unitInterval, ℝ)) :
    evalOrderedChain hp hν hγ hu₀ T u n t y γ =
      evalJumpChain hp hν hγ hu₀ (pathToReal T) T 0 u
        (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) γ := rfl

theorem evalOrderedChain_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) (n : ℕ)
    (t : Fin n → ℝ≥0) (y : Fin n → ℝ) (γ : C(unitInterval, ℝ)) :
    0 ≤ evalOrderedChain hp hν hγ hu₀ T u n t y γ :=
  evalJumpChain_nonneg hp hν hγ hu₀ _ _ _ _ _ _

theorem evalOrderedChain_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) (n : ℕ)
    (t : Fin n → ℝ≥0) (y : Fin n → ℝ) (γ : C(unitInterval, ℝ)) :
    evalOrderedChain hp hν hγ hu₀ T u n t y γ ≤ 1 :=
  evalJumpChain_le_one hp hν hγ hu₀ _ _ _ _ _ _

theorem measurableSet_tupleSort_eq (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MeasurableSet {t : Fin n → ℝ≥0 | Tuple.sort t = τ} := by
  have heq : {t : Fin n → ℝ≥0 | Tuple.sort t = τ} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {t : Fin n → ℝ≥0 | t (τ i) ≤ t (τ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : ¬ τ i ≤ τ j),
        {t : Fin n → ℝ≥0 | t (τ i) ≠ t (τ j)}) := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨fun i j hij ↦ hm hij, fun i j hij hle hfij ↦ hle (hs hij hfij)⟩
    · rintro ⟨hm, hne⟩
      refine ⟨fun i j hij ↦ hm i j hij, fun i j hij hfij ↦ ?_⟩
      by_contra hnot
      exact hne i j hij hnot hfij
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply (τ i)) (measurable_pi_apply (τ j))
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (measurable_pi_apply (τ i)) (measurable_pi_apply (τ j))).compl

theorem measurable_evalOrderedChain {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) (n : ℕ) :
    Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) ↦
      evalOrderedChain hp hν hγ hu₀ T u n q.1 q.2.1 q.2.2) := by
  classical
  have heq : (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) ↦
      evalOrderedChain hp hν hγ hu₀ T u n q.1 q.2.1 q.2.2) =
      fun q ↦ ∑ τ : Equiv.Perm (Fin n),
        ({q' : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) | Tuple.sort q'.1 = τ}).indicator
          (fun q' ↦ evalJumpChain hp hν hγ hu₀ (pathToReal T) T 0 u
            (List.ofFn fun i : Fin n ↦ (q'.1 (τ i), q'.2.1 (τ i))) q'.2.2) q := by
    ext q
    rw [Finset.sum_eq_single (Tuple.sort q.1)]
    · rw [indicator_of_mem rfl]; rfl
    · intro τ _ hτ
      exact indicator_of_notMem (fun (h : Tuple.sort q.1 = τ) ↦ hτ h.symm) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun τ _ ↦ ?_
  have hm_set : MeasurableSet
      {q' : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) | Tuple.sort q'.1 = τ} :=
    measurable_fst (measurableSet_tupleSort_eq n τ)
  have hm_val : Measurable
      (fun q' : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) ↦
        evalJumpChain hp hν hγ hu₀ (pathToReal T) T 0 u
          (List.ofFn fun i : Fin n ↦ (q'.1 (τ i), q'.2.1 (τ i))) q'.2.2) :=
    measurable_evalJumpChain_ofFn hp hν hγ hu₀ (measurable_pathToReal T) (continuous_pathToReal T)
      T n measurable_const measurable_const
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst)
      (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (τ i)).comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)
  exact hm_val.indicator hm_set

theorem evalOrderedChain_perm {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) {n : ℕ}
    {t : Fin n → ℝ≥0} (ht : Function.Injective t) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (γ : C(unitInterval, ℝ)) :
    evalOrderedChain hp hν hγ hu₀ T u n (t ∘ π) (y ∘ π) γ =
      evalOrderedChain hp hν hγ hu₀ T u n t y γ := by
  simp only [evalOrderedChain_def]
  have hcomp_t : (t ∘ π) ∘ Tuple.sort (t ∘ π) = t ∘ Tuple.sort t :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  have hidx : ∀ i : Fin n, π (Tuple.sort (t ∘ π) i) = Tuple.sort t i :=
    fun i ↦ ht (congrFun hcomp_t i)
  have hlist : (List.ofFn fun i : Fin n ↦ ((t ∘ π) (Tuple.sort (t ∘ π) i),
      (y ∘ π) (Tuple.sort (t ∘ π) i))) =
      List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i)) := by
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    simp only [Function.comp_apply, hidx i]
  rw [hlist]

/-- Evaluation of `evalOrderedChain` on a jump measure `ξ` via `goodJumpPt ξ`. -/
def evalConfig {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ)
    (ξ : Measure (ℝ≥0 × ℝ)) (γ : C(unitInterval, ℝ)) : ℝ :=
  let := Classical.dec (ξ ∈ GoodJumpMeasure)
  if ξ ∈ GoodJumpMeasure then
    evalOrderedChain hp hν hγ hu₀ T u (jumpCard ξ)
      (fun i ↦ (goodJumpPt ξ i.val).1) (fun i ↦ (goodJumpPt ξ i.val).2) γ
  else 0

theorem evalConfig_of_mem {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ)
    {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∈ GoodJumpMeasure) (γ : C(unitInterval, ℝ)) :
    evalConfig hp hν hγ hu₀ T u ξ γ =
      evalOrderedChain hp hν hγ hu₀ T u (jumpCard ξ)
        (fun i ↦ (goodJumpPt ξ i.val).1) (fun i ↦ (goodJumpPt ξ i.val).2) γ := by
  classical
  simp [evalConfig, hξ]

theorem evalConfig_of_notMem {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ)
    {ξ : Measure (ℝ≥0 × ℝ)} (hξ : ξ ∉ GoodJumpMeasure) (γ : C(unitInterval, ℝ)) :
    evalConfig hp hν hγ hu₀ T u ξ γ = 0 := by
  classical
  simp [evalConfig, hξ]

theorem evalConfig_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ)
    (ξ : Measure (ℝ≥0 × ℝ)) (γ : C(unitInterval, ℝ)) :
    0 ≤ evalConfig hp hν hγ hu₀ T u ξ γ := by
  by_cases hξ : ξ ∈ GoodJumpMeasure
  · rw [evalConfig_of_mem hp hν hγ hu₀ T u hξ γ]
    exact evalOrderedChain_nonneg hp hν hγ hu₀ T u _ _ _ γ
  · rw [evalConfig_of_notMem hp hν hγ hu₀ T u hξ γ]

theorem evalConfig_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ)
    (ξ : Measure (ℝ≥0 × ℝ)) (γ : C(unitInterval, ℝ)) :
    evalConfig hp hν hγ hu₀ T u ξ γ ≤ 1 := by
  by_cases hξ : ξ ∈ GoodJumpMeasure
  · rw [evalConfig_of_mem hp hν hγ hu₀ T u hξ γ]
    exact evalOrderedChain_le_one hp hν hγ hu₀ T u _ _ _ γ
  · rw [evalConfig_of_notMem hp hν hγ hu₀ T u hξ γ]
    exact zero_le_one

theorem measurable_evalConfig {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) :
    Measurable (fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
      evalConfig hp hν hγ hu₀ T u q.1 q.2) := by
  classical
  let f : ℕ → Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) → ℝ := fun n q ↦
    if q.1 ∈ GoodJumpMeasure ∧ jumpCard q.1 = n then
      evalOrderedChain hp hν hγ hu₀ T u n
        (fun i ↦ (goodJumpPt q.1 i.val).1) (fun i ↦ (goodJumpPt q.1 i.val).2) q.2
    else 0
  have hf_meas (n : ℕ) : Measurable (f n) := by
    have hset : MeasurableSet {q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) |
        q.1 ∈ GoodJumpMeasure ∧ jumpCard q.1 = n} :=
      (measurable_fst measurableSet_goodJumpMeasure).inter
        (measurableSet_eq_fun (measurable_jumpCard.comp measurable_fst) measurable_const)
    have hmap : Measurable (fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
        ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).1),
          ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).2), q.2))) :=
      Measurable.prodMk
        (measurable_pi_iff.mpr fun i : Fin n ↦
          measurable_fst.comp ((measurable_goodJumpPt i.val).comp measurable_fst))
        (Measurable.prodMk
          (measurable_pi_iff.mpr fun i : Fin n ↦
            measurable_snd.comp ((measurable_goodJumpPt i.val).comp measurable_fst))
          measurable_snd)
    exact Measurable.ite hset
      ((measurable_evalOrderedChain hp hν hγ hu₀ T u n).comp hmap) measurable_const
  refine measurable_of_tendsto_metrizable
    (fun K : ℕ ↦ Finset.measurable_sum (Finset.range K) fun n _ ↦ hf_meas n) ?_
  rw [tendsto_pi_nhds]
  intro q
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨jumpCard q.1 + 1, fun K hK ↦ ?_⟩)
  by_cases hq : q.1 ∈ GoodJumpMeasure
  · dsimp only
    rw [evalConfig_of_mem hp hν hγ hu₀ T u hq q.2, Finset.sum_eq_single (jumpCard q.1)]
    · simp [f, hq]
    · intro n _ hne
      simp [f, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hK)) hnot
  · dsimp only
    rw [evalConfig_of_notMem hp hν hγ hu₀ T u hq q.2]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [f, hq]

private lemma evalOrderedChain_congr_card {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) {m n : ℕ} (hmn : m = n)
    {t₁ : Fin m → ℝ≥0} {t₂ : Fin n → ℝ≥0} {y₁ : Fin m → ℝ} {y₂ : Fin n → ℝ}
    (ht : ∀ i : Fin m, t₁ i = t₂ (Fin.cast hmn i))
    (hy : ∀ i : Fin m, y₁ i = y₂ (Fin.cast hmn i)) (γ : C(unitInterval, ℝ)) :
    evalOrderedChain hp hν hγ hu₀ T u m t₁ y₁ γ =
      evalOrderedChain hp hν hγ hu₀ T u n t₂ y₂ γ := by
  subst hmn
  have ht' : t₁ = t₂ := funext ht
  have hy' : y₁ = y₂ := funext hy
  subst ht' hy'
  rfl

theorem evalConfig_sum_dirac {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (T : ℝ≥0) (u : ℝ) {n : ℕ}
    {t : Fin n → ℝ≥0} (ht : Function.Injective t) (y : Fin n → ℝ)
    (γ : C(unitInterval, ℝ)) :
    evalConfig hp hν hγ hu₀ T u (∑ i : Fin n, Measure.dirac (t i, y i)) γ =
      evalOrderedChain hp hν hγ hu₀ T u n t y γ := by
  have hx : Function.Injective (fun i : Fin n ↦ (t i, y i)) :=
    fun _ _ h ↦ ht (congrArg Prod.fst h)
  obtain ⟨hmem, hcard, π, hπ⟩ := goodJumpPt_perm_of_sum_dirac_eq hx rfl
  rw [evalConfig_of_mem hp hν hγ hu₀ T u hmem γ]
  rw [evalOrderedChain_congr_card hp hν hγ hu₀ T u hcard
    (t₂ := t ∘ π) (y₂ := y ∘ π)
    (fun i ↦ by
      rw [← Fin.val_cast hcard i]
      exact congrArg Prod.fst (hπ (Fin.cast hcard i)))
    (fun i ↦ by
      rw [← Fin.val_cast hcard i]
      exact congrArg Prod.snd (hπ (Fin.cast hcard i)))]
  exact evalOrderedChain_perm hp hν hγ hu₀ T u ht y π γ

end OrderedJumpChain

end Papers.arxiv_2601_01447

end
