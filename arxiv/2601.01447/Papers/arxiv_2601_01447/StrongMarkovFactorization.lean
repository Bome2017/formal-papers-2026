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

public import Papers.arxiv_2601_01447.JumpChainMeasurability

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Strong Markov Factorization and Iterated Simplex Integral Identity

Formalization of the strong Markov Brownian increment factorization along a strict jump chain
`evalJumpChain` and its identification with the $n$-fold Lebesgue–jump-measure simplex integral
representing `iteratedTerm` (Section 3, Lemma 4, lines 366–375) for Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.integral_evalJumpChain_eq_chainExpectation`: strong Markov
  factorization $\mathbb{E}[\mathrm{evalJumpChain}\;W\;T\;s_0\;x_0\;\mathrm{jumps}] =
  \mathrm{chainExpectation}\;m\;T\;s_0\;x_0\;\mathrm{jumps}$.
* `Papers.arxiv_2601_01447.iteratedTerm_eq_simplex_integral`: representation of `iteratedTerm`
  as a Poisson-weighted simplex integral of `chainExpectation`.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `integral_evalJumpChain_eq_chainExpectation`,
  `iteratedTerm_eq_simplex_integral`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

/-! ### 1. Strong Markov Path-Shift Invariance -/

section PathwiseShift

variable {Ω : Type*}

private lemma stoppedDiffRuinTime_apply (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0)
    (x₀ : ℝ) (ω : Ω) :
    stoppedDiffRuinTime p W s₀ x₀ ω = hittingAfter (shiftedReserveHat p W s₀ x₀) (Iic 0) s₀ ω :=
  rfl

private lemma shiftedReserveHat_shiftedBrownian (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (r : ℝ≥0) (x₀ : ℝ) (v : ℝ≥0) (ω : Ω) :
    shiftedReserveHat p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₀ v ω =
      shiftedReserveHat p W r x₀ (v + r) ω := by
  have hsh_eq (u : ℝ≥0) :
      shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)) u ω = W (u + r) ω - W r ω :=
    shiftedBrownian_const W r u ω
  have hZ_rel (u : ℝ≥0) :
      discountBase p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) u ω =
        discountBase p W (u + r) ω / discountBase p W r ω := by
    simp only [discountBase_apply, hsh_eq, NNReal.coe_add]
    rw [← Real.exp_sub]
    congr 1
    ring
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ v) with hv0 | _
  · subst hv0
    rw [shiftedReserveHat_of_le p _ x₀ le_rfl ω, zero_add,
      shiftedReserveHat_of_le p W x₀ le_rfl ω]
  · have hrv : r ≤ v + r := le_add_self
    rw [shiftedReserveHat_of_ge p _ x₀ (zero_le : (0 : ℝ≥0) ≤ v) ω,
      shiftedReserveHat_of_ge p W x₀ hrv ω,
      discountBase_zero p (shiftedBrownian_zero W _ ω), div_one, hZ_rel v]
    have hIoc_eq : (∫ u in Ioc 0 v,
        (discountBase p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) u ω / 1)⁻¹ ∂nnvolume) =
        ∫ u in Ioc r (v + r), (discountBase p W u ω / discountBase p W r ω)⁻¹ ∂nnvolume := by
      let f₁ : ℝ → ℝ := fun x ↦ (discountBase p W (x.toNNReal + r) ω / discountBase p W r ω)⁻¹
      let f₂ : ℝ → ℝ := fun y ↦ (discountBase p W y.toNNReal ω / discountBase p W r ω)⁻¹
      have hdiv1 : (fun u : ℝ≥0 ↦
          (discountBase p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) u ω / 1)⁻¹) =
          fun u : ℝ≥0 ↦ f₁ (u : ℝ) := by
        ext u
        simp only [f₁, div_one, hZ_rel u, Real.toNNReal_coe]
      have hf₂_eq : (fun u : ℝ≥0 ↦ (discountBase p W u ω / discountBase p W r ω)⁻¹) =
          fun u : ℝ≥0 ↦ f₂ (u : ℝ) := by
        ext u
        simp only [f₂, Real.toNNReal_coe]
      rw [hdiv1, hf₂_eq]
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (r : ℝ) ((v + r : ℝ≥0) : ℝ) = Ioc r (v + r) := rfl
      have hcomap₂ : nnvolume.restrict (Ioc r (v + r)) =
          (volume.restrict (Ioc (r : ℝ) ((v + r : ℝ≥0) : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
        rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_restrict, hpre]
      rw [hcomap₂, nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
      change (∫ x : Ici (0 : ℝ), f₁ (x : ℝ)
          ∂Measure.comap Subtype.val (volume.restrict (Ioc 0 (v : ℝ)))) =
        ∫ y : Ici (0 : ℝ), f₂ (y : ℝ)
          ∂Measure.comap Subtype.val (volume.restrict (Ioc (r : ℝ) ((v + r : ℝ≥0) : ℝ)))
      have hsub_ci1 : Ioc (0 : ℝ) (v : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
      have hsub_ci2 : Ioc (r : ℝ) ((v + r : ℝ≥0) : ℝ) ⊆ Ici (0 : ℝ) :=
        fun _ hx ↦ (NNReal.coe_nonneg r).trans hx.1.le
      rw [MeasureTheory.integral_subtype_comap measurableSet_Ici f₁,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub_ci1,
        MeasureTheory.integral_subtype_comap measurableSet_Ici f₂,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub_ci2,
        NNReal.coe_add, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg v),
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_left (NNReal.coe_nonneg v))]
      have htrans := intervalIntegral.integral_comp_add_right
        f₂ (r : ℝ) (a := (0 : ℝ)) (b := (v : ℝ))
      simp only [zero_add] at htrans
      rw [← htrans]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (NNReal.coe_nonneg v)] at hx
      dsimp only [f₁, f₂]
      rw [show (x + (r : ℝ)).toNNReal = x.toNNReal + r by
        ext
        simp [Real.coe_toNNReal _ hx.1,
          Real.coe_toNNReal _ (add_nonneg hx.1 (NNReal.coe_nonneg r))]]
    rw [hIoc_eq]

private lemma stoppedDiffRuinTime_shiftedBrownian (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (r : ℝ≥0) (x₀ : ℝ) (ω : Ω) :
    stoppedDiffRuinTime p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₀ ω +
        (r : WithTop ℝ≥0) =
      stoppedDiffRuinTime p W r x₀ ω := by
  classical
  let Y₁ := shiftedReserveHat p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₀
  let Y₂ := shiftedReserveHat p W r x₀
  have hY_eq (v : ℝ≥0) : Y₁ v ω = Y₂ (v + r) ω :=
    shiftedReserveHat_shiftedBrownian p W r x₀ v ω
  let S₁ : Set ℝ≥0 := {s : ℝ≥0 | 0 ≤ s ∧ Y₁ s ω ∈ Iic 0}
  let S₂ : Set ℝ≥0 := {s : ℝ≥0 | r ≤ s ∧ Y₂ s ω ∈ Iic 0}
  have hS_bij : ∀ s : ℝ≥0, s ∈ S₁ ↔ s + r ∈ S₂ := fun s ↦ by
    simp only [S₁, S₂, mem_ofPred_eq, zero_le, true_and, le_add_self, hY_eq s]
  have hS_nonempty : S₁.Nonempty ↔ S₂.Nonempty := by
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s + r, (hS_bij s).mp hs⟩
    · rintro ⟨s, hs⟩
      refine ⟨s - r, ?_⟩
      have hsr : s - r + r = s := tsub_add_cancel_of_le hs.1
      rwa [hS_bij, hsr]
  rw [stoppedDiffRuinTime_apply, stoppedDiffRuinTime_apply, hittingAfter_def, hittingAfter_def]
  change (if _ : S₁.Nonempty then ((sInf S₁ : ℝ≥0) : WithTop ℝ≥0) else ⊤) + (r : WithTop ℝ≥0) =
    if _ : S₂.Nonempty then ((sInf S₂ : ℝ≥0) : WithTop ℝ≥0) else ⊤
  split_ifs with h1 h2 h2
  · rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    refine le_antisymm ?_ ?_
    · refine le_csInf h2 fun s hs ↦ ?_
      have hsr : s - r + r = s := tsub_add_cancel_of_le hs.1
      have hsr_mem : s - r + r ∈ S₂ := by rwa [hsr]
      rw [← hsr]
      exact add_le_add
        (csInf_le ⟨0, fun _ (hw : _ ∈ S₁) ↦ hw.1⟩ ((hS_bij (s - r)).mpr hsr_mem)) le_rfl
    · rw [← tsub_le_iff_right]
      refine le_csInf h1 fun s hs ↦ ?_
      rw [tsub_le_iff_right]
      exact csInf_le ⟨r, fun _ (hw : _ ∈ S₂) ↦ hw.1⟩ ((hS_bij s).mp hs)
  · exact absurd (hS_nonempty.mp h1) h2
  · exact absurd (hS_nonempty.mpr h2) h1
  · rfl

private lemma shiftedBrownian_const_comp (W : ℝ≥0 → Ω → ℝ) (r a t : ℝ≥0) (ω : Ω) :
    shiftedBrownian (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)))
      (fun _ ↦ (a : WithTop ℝ≥0)) t ω =
      shiftedBrownian W (fun _ ↦ ((a + r : ℝ≥0) : WithTop ℝ≥0)) t ω := by
  simp only [shiftedBrownian_const]
  rw [add_assoc]
  ring

private lemma evalJumpChain_eq_shiftedBrownian {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (r T : ℝ≥0) (x₁ : ℝ),
      IsStrictJumpChain r T jumps →
      evalJumpChain hp hν hγ hu₀ W T r x₁ jumps ω =
        evalJumpChain hp hν hγ hu₀ (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)))
          (T - r) 0 x₁ (jumps.map fun q ↦ (q.1 - r, q.2)) ω
  | [], r, T, x₁, hrT => by
    have hT : r ≤ T := hrT
    rw [List.map_nil, evalJumpChain_nil, evalJumpChain_nil]
    have hτ := stoppedDiffRuinTime_shiftedBrownian p W r x₁ ω
    have hY (v : ℝ≥0) :
        shiftedReserveHat p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₁ v ω =
          shiftedReserveHat p W r x₁ (v + r) ω :=
      shiftedReserveHat_shiftedBrownian p W r x₁ v ω
    congr 1
    cases hτ1 : stoppedDiffRuinTime p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₁ ω with
    | top =>
      have hτ2 : stoppedDiffRuinTime p W r x₁ ω = ⊤ := by rw [← hτ, hτ1]; rfl
      rw [stoppedProcess_eq_of_le (hτ2 ▸ le_top), stoppedProcess_eq_of_le (hτ1 ▸ le_top)]
      conv_lhs => rw [← tsub_add_cancel_of_le hT]
      rw [← hY (T - r)]
    | coe u =>
      have hτ2 : stoppedDiffRuinTime p W r x₁ ω = ((u + r : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← hτ, hτ1]; rfl
      rcases le_or_gt (u + r) T with huT | hTu
      · have huT' : u ≤ T - r := le_tsub_of_add_le_right huT
        rw [stoppedProcess_eq_of_ge (hτ2 ▸ WithTop.coe_le_coe.mpr huT),
          stoppedProcess_eq_of_ge (hτ1 ▸ WithTop.coe_le_coe.mpr huT')]
        have huntop1 :
            (stoppedDiffRuinTime p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)))
              0 x₁ ω).untopA = u := by rw [hτ1]; rfl
        have huntop2 : (stoppedDiffRuinTime p W r x₁ ω).untopA = u + r := by rw [hτ2]; rfl
        rw [huntop1, huntop2, hY u]
      · have hTu' : T - r < u := (tsub_lt_iff_right hT).mpr hTu
        rw [stoppedProcess_eq_of_le (hτ2 ▸ WithTop.coe_le_coe.mpr hTu.le),
          stoppedProcess_eq_of_le (hτ1 ▸ WithTop.coe_le_coe.mpr hTu'.le)]
        conv_lhs => rw [← tsub_add_cancel_of_le hT]
        rw [← hY (T - r)]
  | (r', y') :: rest, r, T, x₁, hchain => by
    have hrr' : r < r' := hchain.1
    have hτ := stoppedDiffRuinTime_shiftedBrownian p W r x₁ ω
    have hY : shiftedReserveHat p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)))
        0 x₁ (r' - r) ω = shiftedReserveHat p W r x₁ r' ω := by
      rw [shiftedReserveHat_shiftedBrownian p W r x₁ (r' - r) ω,
        tsub_add_cancel_of_le hrr'.le]
    have hlt_iff : ((r' - r : ℝ≥0) : WithTop ℝ≥0) <
        stoppedDiffRuinTime p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₁ ω ↔
        (r' : WithTop ℝ≥0) < stoppedDiffRuinTime p W r x₁ ω := by
      rw [← hτ]
      cases stoppedDiffRuinTime p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₁ ω with
      | top =>
        rw [WithTop.top_add]
        exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
      | coe u =>
        rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        exact tsub_lt_iff_right hrr'.le
    rw [List.map_cons, evalJumpChain_cons, evalJumpChain_cons]
    by_cases hlt : (r' : WithTop ℝ≥0) < stoppedDiffRuinTime p W r x₁ ω
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.mpr hlt)]
      have ih := evalJumpChain_eq_shiftedBrownian hp hν hγ hu₀ W ω rest r' T
        (shiftedReserveHat p W r x₁ r' ω + y') hchain.2.2
      have ih_sh := evalJumpChain_eq_shiftedBrownian hp hν hγ hu₀
        (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) ω
        (rest.map fun q ↦ (q.1 - r, q.2)) (r' - r) (T - r)
        (shiftedReserveHat p (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0))) 0 x₁ (r' - r) ω + y')
        hchain.shift.2.2
      rw [ih, ih_sh, hY]
      have hsh_eq : shiftedBrownian (shiftedBrownian W (fun _ ↦ (r : WithTop ℝ≥0)))
            (fun _ ↦ ((r' - r : ℝ≥0) : WithTop ℝ≥0)) =
          shiftedBrownian W (fun _ ↦ (r' : WithTop ℝ≥0)) := by
        ext t ω'
        rw [shiftedBrownian_const_comp, tsub_add_cancel_of_le hrr'.le]
      have hT_sub : T - r - (r' - r) = T - r' := by
        ext
        simp only [NNReal.coe_sub (hrr'.le.trans hchain.2.2.le_end),
          NNReal.coe_sub hchain.2.2.le_end,
          NNReal.coe_sub (tsub_le_tsub_right hchain.2.2.le_end r),
          NNReal.coe_sub hrr'.le]
        ring
      have hmap_eq : ((rest.map fun q ↦ (q.1 - r, q.2)).map
            fun q ↦ (q.1 - (r' - r), q.2)) =
          rest.map fun q ↦ (q.1 - r', q.2) := by
        rw [List.map_map]
        refine List.map_congr_left fun q hq ↦ ?_
        have hqr' : r' ≤ q.1 := (hchain.2.2.forall_mem q hq).1.le
        ext1
        · dsimp only [Function.comp_apply]
          ext
          simp only [NNReal.coe_sub (hrr'.le.trans hqr'), NNReal.coe_sub hqr',
            NNReal.coe_sub (tsub_le_tsub_right hqr' r), NNReal.coe_sub hrr'.le]
          ring
        · rfl
      rw [hsh_eq, hT_sub, hmap_eq]
    · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.mp hlt)]
termination_by jumps => jumps.length
decreasing_by all_goals simp [List.length_map]

private def pathToReal (R : ℝ≥0) (t : ℝ≥0) (γ : C(unitInterval, ℝ)) : ℝ :=
  if 0 < R then γ (Set.projIcc 0 1 zero_le_one ((t : ℝ) / R)) else 0

private lemma measurable_pathToReal (R t : ℝ≥0) : Measurable (pathToReal R t) := by
  change Measurable fun γ ↦ pathToReal R t γ
  by_cases hR : 0 < R
  · simp only [pathToReal, hR, ↓reduceIte]
    exact ContinuousMap.measurable_eval _
  · simp only [pathToReal, hR, ↓reduceIte]
    exact measurable_const

private lemma continuous_pathToReal (R : ℝ≥0) (γ : C(unitInterval, ℝ)) :
    Continuous (pathToReal R · γ) := by
  dsimp only [pathToReal]
  split_ifs
  · exact γ.continuous.comp (continuous_projIcc.comp (NNReal.continuous_coe.div_const (R : ℝ)))
  · exact continuous_const

private lemma pathToReal_pathOnIcc_eq {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous (W · ω))
    {R t : ℝ≥0} (hR : 0 < R) (htR : t ≤ R) :
    pathToReal R t (pathOnIcc R W ω) = W t ω := by
  have hmem : (t : ℝ) / R ∈ unitInterval :=
    ⟨div_nonneg t.coe_nonneg R.coe_nonneg,
      (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr htR)⟩
  rw [pathToReal, ite_eq_left hR, Set.projIcc_of_mem zero_le_one hmem,
    pathOnIcc_apply_of_continuous hW]
  congr 1
  ext
  simp [Real.coe_toNNReal _ hmem.1, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hR).ne']

end PathwiseShift

/-! ### 2. Strong Markov Factorization and Iterated Simplex Integral Identity -/

section StrongMarkovFactorization

private lemma measurable_prodMk_ite {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω' → ℝ}
    {P : Ω' → Prop} [DecidablePred P] (hf : Measurable f)
    (hP : MeasurableSet {ω | P ω}) (y : ℝ) :
    Measurable (fun ω ↦ (f ω + y, if P ω then (1 : ℝ) else 0)) :=
  (hf.add_const y).prodMk (Measurable.ite hP measurable_const measurable_const)

private lemma measurable_pathOnIcc_of_eval {Ω' : Type*} [MeasurableSpace Ω']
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

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strong Markov Brownian factorization along a strict jump chain on `[s₀, T]`. -/
theorem integral_evalJumpChain_eq_chainExpectation {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (T : ℝ≥0) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      IsStrictJumpChain s₀ T jumps →
      ∫ ω, evalJumpChain hp hν hγ hu₀ m.W T s₀ x₀ jumps ω ∂m.P =
        chainExpectation hp hν hγ hu₀ m T s₀ x₀ jumps
  | [], s₀, x₀, _ => rfl
  | (r, y) :: rest, s₀, x₀, hchain => by
    have := hm.isProbabilityMeasure
    let R : ℝ≥0 := max T 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
    have hTR : T - r ≤ R := tsub_le_self.trans (le_max_left T 1)
    let W_r : ℝ≥0 → Ω → ℝ := shiftedBrownian m.W (fun _ ↦ (r : WithTop ℝ≥0))
    have hW_r_cont (ω : Ω) : Continuous (W_r · ω) := by
      have hfun : (fun t ↦ W_r t ω) = fun t ↦ m.W (t + r) ω - m.W r ω := by
        ext t; exact shiftedBrownian_const m.W r t ω
      rw [hfun]
      exact ((hm.continuous_W ω).comp (continuous_id.add continuous_const)).sub continuous_const
    have hW_r_meas (t : ℝ≥0) : Measurable (W_r t) := by
      have hfun : W_r t = fun ω ↦ m.W (t + r) ω - m.W r ω := by
        ext ω; exact shiftedBrownian_const m.W r t ω
      rw [hfun]
      exact ((hm.isFilteredPreBrownian.adapted (t + r)).mono (m.ℱ.le _) le_rfl).sub
        ((hm.isFilteredPreBrownian.adapted r).mono (m.ℱ.le _) le_rfl)
    let past : Ω → ℝ × ℝ := fun ω ↦
      (shiftedReserveHat p m.W s₀ x₀ r ω + y,
        if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then 1 else 0)
    have hpast_meas_r : Measurable[m.ℱ r] past :=
      @measurable_prodMk_ite Ω (m.ℱ r) _ _ inferInstance
        (adapted_shiftedReserveHat p hm.isFilteredPreBrownian.adapted hm.continuous_W s₀ x₀ r)
        ((isStoppingTime_stoppedDiffRuinTime hm s₀ x₀).measurableSet_gt r) y
    have hpast_meas : Measurable past := hpast_meas_r.mono (m.ℱ.le r) le_rfl
    let fut : Ω → C(unitInterval, ℝ) := pathOnIcc R W_r
    have hfut_meas_proc :
        Measurable[MeasurableSpace.comap (fun ω t ↦ W_r t ω) inferInstance] fut :=
      @measurable_pathOnIcc_of_eval Ω
        (MeasurableSpace.comap (fun ω t ↦ W_r t ω) inferInstance) R W_r hW_r_cont
        (comap_measurable _)
    have hm_proc_le :
        MeasurableSpace.comap (fun ω t ↦ W_r t ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
      (measurable_pi_iff.mpr hW_r_meas).comap_le
    have hfut_meas : Measurable fut := hfut_meas_proc.mono hm_proc_le le_rfl
    have hind_raw := hm.isFilteredPreBrownian.indep_shiftedBrownian_stoppedMeasurableSpace
      hm.continuous_W (isStoppingTime_const m.ℱ r) (.of_forall fun _ ↦ WithTop.coe_ne_top)
    rw [IsStoppingTime.measurableSpace_const] at hind_raw
    have hind : past ⟂ᵢ[m.P] fut :=
      indep_of_indep_of_le hind_raw.symm hpast_meas_r.comap_le hfut_meas_proc.comap_le
    let rest' : List (ℝ≥0 × ℝ) := rest.map fun q ↦ (q.1 - r, q.2)
    have hchain_rest' : IsStrictJumpChain 0 (T - r) rest' := hchain.2.2.shift
    let F : ℝ × C(unitInterval, ℝ) → ℝ := fun q ↦
      evalJumpChain hp hν hγ hu₀ (pathToReal R) (T - r) 0 q.1 rest' q.2
    have hF_meas : Measurable F := by
      have heq_F : F = fun q : ℝ × C(unitInterval, ℝ) ↦
          evalJumpChain hp hν hγ hu₀ (pathToReal R) (T - r) 0 q.1
            (List.ofFn fun i : Fin rest'.length ↦ rest'.get i) q.2 := by
        ext q; rw [List.ofFn_get]
      rw [heq_F]
      exact measurable_evalJumpChain_ofFn hp hν hγ hu₀ (measurable_pathToReal R)
        (continuous_pathToReal R) (T - r) rest'.length measurable_const measurable_fst
        measurable_const measurable_const measurable_snd
    let G : (ℝ × ℝ) × C(unitInterval, ℝ) → ℝ := fun z ↦ if z.1.2 = 1 then F (z.1.1, z.2) else 0
    have hG_meas : Measurable G :=
      Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)
        (hF_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    have hG_bound (z : (ℝ × ℝ) × C(unitInterval, ℝ)) : ‖G z‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; dsimp only [G]
      split_ifs
      · rw [abs_of_nonneg (evalJumpChain_nonneg hp hν hγ hu₀ _ _ _ _ _ _)]
        exact evalJumpChain_le_one hp hν hγ hu₀ _ _ _ _ _ _
      · rw [abs_zero]; exact zero_le_one
    have hG_eq_ω (ω : Ω) :
        evalJumpChain hp hν hγ hu₀ m.W T s₀ x₀ ((r, y) :: rest) ω = G (past ω, fut ω) := by
      rw [evalJumpChain_cons]
      dsimp only [G, past, F, fut, rest']
      by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
      · rw [ite_eq_left hlt, ite_eq_left (by rw [ite_eq_left hlt])]
        rw [evalJumpChain_eq_shiftedBrownian hp hν hγ hu₀ m.W ω rest r T _ hchain.2.2]
        exact evalJumpChain_congr_on_Icc hp hν hγ hu₀ (hW_r_cont ω)
          (continuous_pathToReal R (pathOnIcc R W_r ω))
          (fun t ht ↦ (pathToReal_pathOnIcc_eq (hW_r_cont ω) hR (ht.trans hTR)).symm)
          rest' 0 _ hchain_rest'
      · rw [ite_eq_right hlt, ite_eq_right (by rw [ite_eq_right hlt]; exact zero_ne_one)]
    have hmap_prod : m.P.map (fun ω ↦ (past ω, fut ω)) = (m.P.map past).prod (m.P.map fut) :=
      (indepFun_iff_map_prod_eq_prod_map_map hpast_meas.aemeasurable
        hfut_meas.aemeasurable).mp hind
    have hprob_past : IsProbabilityMeasure (m.P.map past) :=
      (Measure.isProbabilityMeasure_map_iff hpast_meas.aemeasurable).mpr inferInstance
    have hprob_fut : IsProbabilityMeasure (m.P.map fut) :=
      (Measure.isProbabilityMeasure_map_iff hfut_meas.aemeasurable).mpr inferInstance
    have hG_int : Integrable G ((m.P.map past).prod (m.P.map fut)) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 1 (.of_forall hG_bound)
    have hLHS : ∫ ω, evalJumpChain hp hν hγ hu₀ m.W T s₀ x₀ ((r, y) :: rest) ω ∂m.P =
        ∫ a, ∫ γ, G (a, γ) ∂(m.P.map fut) ∂(m.P.map past) := by
      calc ∫ ω, evalJumpChain hp hν hγ hu₀ m.W T s₀ x₀ ((r, y) :: rest) ω ∂m.P
          = ∫ ω, G (past ω, fut ω) ∂m.P := by simp_rw [hG_eq_ω]
        _ = ∫ z, G z ∂(m.P.map (fun ω ↦ (past ω, fut ω))) :=
            (integral_map_of_stronglyMeasurable (hpast_meas.prodMk hfut_meas)
              hG_meas.stronglyMeasurable).symm
        _ = ∫ z, G z ∂((m.P.map past).prod (m.P.map fut)) := by rw [hmap_prod]
        _ = ∫ a, ∫ γ, G (a, γ) ∂(m.P.map fut) ∂(m.P.map past) := integral_prod G hG_int
    have hinner (a : ℝ × ℝ) :
        (∫ γ, G (a, γ) ∂(m.P.map fut)) =
          if a.2 = 1 then chainExpectation hp hν hγ hu₀ m T r a.1 rest else 0 := by
      dsimp only [G]
      by_cases ha2 : a.2 = 1
      · simp only [ite_eq_left ha2]
        have hFa : Measurable (fun γ ↦ F (a.1, γ)) :=
          hF_meas.comp (measurable_const.prodMk measurable_id)
        rw [integral_map_of_stronglyMeasurable hfut_meas hFa.stronglyMeasurable]
        calc ∫ ω', F (a.1, fut ω') ∂m.P
            = ∫ ω', evalJumpChain hp hν hγ hu₀ W_r (T - r) 0 a.1 rest' ω' ∂m.P := by
              refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
              exact evalJumpChain_congr_on_Icc hp hν hγ hu₀
                (continuous_pathToReal R (pathOnIcc R W_r ω')) (hW_r_cont ω')
                (fun t ht ↦ pathToReal_pathOnIcc_eq (hW_r_cont ω') hR (ht.trans hTR))
                rest' 0 a.1 hchain_rest'
          _ = ∫ ω', evalJumpChain hp hν hγ hu₀ m.W T r a.1 rest ω' ∂m.P := by
              refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
              exact (evalJumpChain_eq_shiftedBrownian hp hν hγ hu₀ m.W ω' rest r T a.1
                hchain.2.2).symm
          _ = chainExpectation hp hν hγ hu₀ m T r a.1 rest :=
              integral_evalJumpChain_eq_chainExpectation hp hν hγ hu₀ hm T rest r a.1 hchain.2.2
      · simp [ha2]
    let H : ℝ × ℝ → ℝ := fun a ↦
      if a.2 = 1 then chainExpectation hp hν hγ hu₀ m T r a.1 rest else 0
    have hH_meas : Measurable H := by
      have hce_x : Measurable (fun x : ℝ ↦ chainExpectation hp hν hγ hu₀ m T r x rest) := by
        have heq_ce : (fun x : ℝ ↦ chainExpectation hp hν hγ hu₀ m T r x rest) = fun x ↦
            chainExpectation hp hν hγ hu₀ m T r x
              (List.ofFn fun i : Fin rest.length ↦ ((rest.get i).1, (rest.get i).2)) := by
          ext x
          congr 1
          exact (List.ofFn_get rest).symm
        rw [heq_ce]
        exact Measurable.comp (measurable_chainExpectation hp hν hγ hu₀ hm T rest.length)
          (f := fun x : ℝ ↦ ((r, x), (fun i ↦ (rest.get i).1, fun i ↦ (rest.get i).2)))
          ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        (hce_x.comp measurable_fst) measurable_const
    rw [hLHS]
    simp_rw [hinner]
    change (∫ a, H a ∂(m.P.map past)) = _
    rw [integral_map_of_stronglyMeasurable hpast_meas hH_meas.stronglyMeasurable,
      chainExpectation_cons]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [H, past]
    by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, zero_ne_one]

private def simplexSet (s₀ T : ℝ≥0) (n : ℕ) : Set (Fin n → ℝ≥0) :=
  {t : Fin n → ℝ≥0 | (∀ i, s₀ < t i) ∧ StrictMono t ∧ ∀ i, t i ≤ T}

private lemma measurableSet_simplexSet (s₀ T : ℝ≥0) (n : ℕ) :
    MeasurableSet (simplexSet s₀ T n) := by
  have heq : simplexSet s₀ T n =
      (⋂ i : Fin n, {t : Fin n → ℝ≥0 | s₀ < t i}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {t : Fin n → ℝ≥0 | t i < t j}) ∩
      (⋂ i : Fin n, {t : Fin n → ℝ≥0 | t i ≤ T}) := by
    ext t
    simp only [simplexSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun i j hij ↦ h2 hij⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun {i j} hij ↦ h2 i j hij, h3⟩⟩
  rw [heq]
  exact
    ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)

private lemma measurableSet_simplexSet_pair (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {p : ℝ≥0 × (Fin n → ℝ≥0) | p.2 ∈ simplexSet p.1 T n} := by
  have heq : {p : ℝ≥0 × (Fin n → ℝ≥0) | p.2 ∈ simplexSet p.1 T n} =
      (⋂ i : Fin n, {p : ℝ≥0 × (Fin n → ℝ≥0) | p.1 < p.2 i}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
        {p : ℝ≥0 × (Fin n → ℝ≥0) | p.2 i < p.2 j}) ∩
      (⋂ i : Fin n, {p : ℝ≥0 × (Fin n → ℝ≥0) | p.2 i ≤ T}) := by
    ext ⟨r, t⟩
    simp only [simplexSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun i j hij ↦ h2 hij⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun {i j} hij ↦ h2 i j hij, h3⟩⟩
  rw [heq]
  exact ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd))).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_const)

private lemma simplexSet_succ_iff {s₀ T : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    t ∈ simplexSet s₀ T (n + 1) ↔
      t 0 ∈ Ioc s₀ T ∧ (fun i : Fin n ↦ t i.succ) ∈ simplexSet (t 0) T n := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1 0, h3 0⟩, fun i ↦ h2 (Fin.succ_pos i),
      fun i j hij ↦ h2 (Fin.succ_lt_succ_iff.mpr hij), fun i ↦ h3 i.succ⟩
  · rintro ⟨⟨h0s, h0T⟩, h1, h2, h3⟩
    refine ⟨fun k ↦ Fin.cases h0s (fun i ↦ h0s.trans (h1 i)) k, ?_,
      fun k ↦ Fin.cases h0T (fun i ↦ h3 i) k⟩
    intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> intro j
    · exact Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun j' _ ↦ h1 j') j
    · exact Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
        (fun j' hij' ↦ h2 (Fin.succ_lt_succ_iff.mp hij')) j

private lemma simplexSet_subset_pi_Ioc (s₀ T : ℝ≥0) (n : ℕ) :
    simplexSet s₀ T n ⊆ Set.univ.pi (fun _ : Fin n ↦ Ioc s₀ T) := by
  intro t ht i _; exact ⟨ht.1 i, ht.2.2 i⟩

private lemma iteratedTerm_succ {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (m : ReserveModel Ω) (T : ℝ≥0)
    (n : ℕ) (s₀ : ℝ≥0) (x₀ : ℝ) :
    iteratedTerm hp hν hγ hu₀ m T (n + 1) s₀ x₀ =
      p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
          ∫ y, iteratedTerm hp hν hγ hu₀ m T n r (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
        else 0) ∂m.P ∂nnvolume := rfl

private lemma norm_integral_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (g : α → ℝ) (hg : ∀ x, ‖g x‖ ≤ 1) : ‖∫ x, g x ∂μ‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const (1 : ℝ)) (.of_forall hg)).trans (by simp))

/-- Representation of `iteratedTerm` as an $n$-fold Lebesgue–jump-measure simplex integral of
`chainExpectation` over $s_0 < t_0 < \dots < t_{n-1} \le T$. -/
theorem iteratedTerm_eq_simplex_integral {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) :
    ∀ (n : ℕ) {s₀ : ℝ≥0}, s₀ ≤ T → ∀ (x₀ : ℝ),
      iteratedTerm hp hν hγ hu₀ m T n s₀ x₀ =
        p.lam ^ n * Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) *
          ∫ t in {t : Fin n → ℝ≥0 | (∀ i, s₀ < t i) ∧ StrictMono t ∧ ∀ i, t i ≤ T},
            ∫ y : Fin n → ℝ,
              chainExpectation hp hν hγ hu₀ m T s₀ x₀ (List.ofFn fun i ↦ (t i, y i))
                ∂(Measure.pi fun _ : Fin n ↦ ν)
            ∂(Measure.pi fun _ : Fin n ↦ nnvolume)
  | 0, s₀, _, x₀ => by
    have hset : {t : Fin 0 → ℝ≥0 | (∀ i, s₀ < t i) ∧ StrictMono t ∧ ∀ i, t i ≤ T} = univ := by
      ext t; simp [StrictMono]
    rw [pow_zero, one_mul, hset, Measure.restrict_univ,
      Measure.pi_of_empty (fun _ : Fin 0 ↦ nnvolume), integral_dirac,
      Measure.pi_of_empty (fun _ : Fin 0 ↦ ν), integral_dirac, List.ofFn_zero]
    rfl
  | n + 1, s₀, hsT, x₀ => by
    classical
    have := hm.isProbabilityMeasure
    have := hν.isProbabilityMeasure
    have hY_meas := measurable_shiftedReserveHat_triple hm
    have hsurv_set := measurableSet_le_and_lt_stoppedDiffRuinTime hm
    have hce_meas := measurable_chainExpectation hp hν hγ hu₀ hm T n
    have hce_meas_succ := measurable_chainExpectation hp hν hγ hu₀ hm T (n + 1)
    let μ₀ : Measure ℝ≥0 := nnvolume.restrict (Ioc s₀ T)
    have hμ₀_fin : IsFiniteMeasure μ₀ :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    let μt' : Measure (Fin n → ℝ≥0) := Measure.pi (fun _ : Fin n ↦ μ₀)
    let μt : Measure (Fin (n + 1) → ℝ≥0) := Measure.pi (fun _ : Fin (n + 1) ↦ μ₀)
    let μy' : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
    let μy : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ ν)
    let f_succ : (Fin (n + 1) → ℝ≥0) → (Fin (n + 1) → ℝ) → ℝ := fun t y ↦
      chainExpectation hp hν hγ hu₀ m T s₀ x₀ (List.ofFn fun i ↦ (t i, y i))
    let F_succ : (Fin (n + 1) → ℝ≥0) → ℝ := fun t ↦
      if t ∈ simplexSet s₀ T (n + 1) then ∫ y, f_succ t y ∂μy else 0
    have hf_succ_meas : Measurable (Function.uncurry f_succ) :=
      hce_meas_succ.comp ((measurable_const.prodMk measurable_const).prodMk
        (measurable_fst.prodMk measurable_snd))
    have hF_succ_meas : Measurable F_succ :=
      Measurable.ite (measurableSet_simplexSet s₀ T (n + 1))
        (hf_succ_meas.stronglyMeasurable.integral_prod_right'.measurable) measurable_const
    have hRHS_eq : (∫ t in {t : Fin (n + 1) → ℝ≥0 | (∀ i, s₀ < t i) ∧ StrictMono t ∧ ∀ i, t i ≤ T},
          ∫ y : Fin (n + 1) → ℝ,
            chainExpectation hp hν hγ hu₀ m T s₀ x₀ (List.ofFn fun i ↦ (t i, y i))
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ nnvolume)) =
        ∫ t, F_succ t ∂μt := by
      have hres_eq : (Measure.pi fun _ : Fin (n + 1) ↦ nnvolume).restrict
          (simplexSet s₀ T (n + 1)) = μt.restrict (simplexSet s₀ T (n + 1)) := by
        dsimp only [μt, μ₀]
        rw [← Measure.restrict_pi_pi,
          Measure.restrict_restrict (measurableSet_simplexSet s₀ T (n + 1)),
          inter_eq_left.mpr (simplexSet_subset_pi_Ioc s₀ T (n + 1))]
      change (∫ t in simplexSet s₀ T (n + 1), ∫ y, f_succ t y ∂μy
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ nnvolume)) = ∫ t, F_succ t ∂μt
      rw [hres_eq, ← integral_indicator (measurableSet_simplexSet s₀ T (n + 1))]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [F_succ, indicator]
    let mp_t := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
    let mp_y := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
    let G : ((ℝ≥0 × (Fin n → ℝ≥0)) × (ℝ × (Fin n → ℝ))) × Ω → ℝ := fun z ↦
      if z.1.1.2 ∈ simplexSet z.1.1.1 T n then
        if (z.1.1.1 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ z.2 then
          chainExpectation hp hν hγ hu₀ m T z.1.1.1
            (shiftedReserveHat p m.W s₀ x₀ z.1.1.1 z.2 + z.1.2.1)
            (List.ofFn fun i : Fin n ↦ (z.1.1.2 i, z.1.2.2 i))
        else 0
      else 0
    let mapG : ((ℝ≥0 × (Fin n → ℝ≥0)) × (ℝ × (Fin n → ℝ))) × Ω →
        (ℝ≥0 × ℝ≥0) × ℝ × Ω := fun z ↦ ((s₀, z.1.1.1), (x₀, z.2))
    have hmapG : Measurable mapG :=
      (measurable_const.prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_const.prodMk measurable_snd)
    have hcond_G : MeasurableSet
        {z : ((ℝ≥0 × (Fin n → ℝ≥0)) × (ℝ × (Fin n → ℝ))) × Ω |
          (z.1.1.1 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ z.2} := by
      have heq_set : {z : ((ℝ≥0 × (Fin n → ℝ≥0)) × (ℝ × (Fin n → ℝ))) × Ω |
            (z.1.1.1 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ z.2} =
          {z | z.1.1.1 < s₀} ∪ {z | s₀ ≤ z.1.1.1 ∧
            (z.1.1.1 : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ z.2} := by
        ext z; simp only [mem_ofPred_eq, mem_union]
        constructor
        · intro hlt
          rcases lt_or_ge z.1.1.1 s₀ with hlt' | hle'
          · exact Or.inl hlt'
          · exact Or.inr ⟨hle', hlt⟩
        · rintro (hlt' | ⟨_, hlt⟩)
          · exact (WithTop.coe_lt_coe.mpr hlt').trans_le
              (stoppedDiffRuinTime_ge p m.W s₀ x₀ z.2)
          · exact hlt
      rw [heq_set]
      exact (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_fst))
        measurable_const).union (hmapG hsurv_set)
    have hG_meas : Measurable G := by
      refine Measurable.ite
        ((measurable_fst.comp measurable_fst) (measurableSet_simplexSet_pair T n))
        (Measurable.ite hcond_G ?_ measurable_const) measurable_const
      exact hce_meas.comp
        ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((hY_meas.comp hmapG).add
            (measurable_fst.comp (measurable_snd.comp measurable_fst))))).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hG_bound (z : ((ℝ≥0 × (Fin n → ℝ≥0)) × (ℝ × (Fin n → ℝ))) × Ω) : ‖G z‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; dsimp only [G]
      split_ifs
      · rw [abs_of_nonneg (chainExpectation_nonneg hp hν hγ hu₀ m T _ _ _)]
        exact chainExpectation_le_one hp hν hγ hu₀ hm T _ _ _
      · rw [abs_zero]; exact zero_le_one
      · rw [abs_zero]; exact zero_le_one
    have hRHS_fubini : (∫ t, F_succ t ∂μt) =
        ∫ r, ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
          ∫ y₀, ∫ t' in simplexSet r T n, ∫ y',
            chainExpectation hp hν hγ hu₀ m T r (shiftedReserveHat p m.W s₀ x₀ r ω + y₀)
              (List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂μt' ∂ν
        else 0) ∂m.P ∂μ₀ := by
      let e_t := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) 0
      rw [← mp_t.integral_comp' F_succ, integral_prod (fun q_t ↦ F_succ (e_t.symm q_t))
        (Integrable.of_bound (hF_succ_meas.comp mp_t.measurable).aestronglyMeasurable 1
          (.of_forall fun p_t ↦ by
            rw [Real.norm_eq_abs]; dsimp only [F_succ]
            split_ifs
            · have hle1 : ∫ y, f_succ (e_t.symm p_t) y ∂μy ≤ 1 :=
                (integral_mono_of_nonneg
                  (.of_forall fun y ↦ chainExpectation_nonneg hp hν hγ hu₀ m T _ s₀ x₀)
                  (integrable_const (1 : ℝ))
                  (.of_forall fun y ↦ chainExpectation_le_one hp hν hγ hu₀ hm T _ s₀ x₀)).trans
                  (by simp)
              have hnn : 0 ≤ ∫ y, f_succ (e_t.symm p_t) y ∂μy :=
                integral_nonneg fun y ↦ chainExpectation_nonneg hp hν hγ hu₀ m T _ s₀ x₀
              rw [abs_of_nonneg hnn]; exact hle1
            · rw [abs_zero]; exact zero_le_one))]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
      dsimp only
      have hsub_simplex (t' : Fin n → ℝ≥0) :
          e_t.symm (r, t') ∈ simplexSet s₀ T (n + 1) ↔ t' ∈ simplexSet r T n := by
        dsimp only [e_t]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, simplexSet_succ_iff,
          Fin.cons_zero]
        simp [hr, Fin.cons_succ]
      have hint_t' : (∫ t', F_succ (e_t.symm (r, t')) ∂μt') =
          ∫ t' in simplexSet r T n, ∫ y₀, ∫ y',
            chainExpectation hp hν hγ hu₀ m T s₀ x₀
              ((r, y₀) :: List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂ν ∂μt' := by
        rw [← integral_indicator (measurableSet_simplexSet r T n)]
        refine integral_congr_ae (.of_forall fun t' ↦ ?_)
        dsimp only [F_succ, indicator]
        rw [hsub_simplex]
        split_ifs with ht'
        · let e_y := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
          rw [← mp_y.integral_comp' (f_succ (e_t.symm (r, t')))]
          have hfy_int : Integrable (fun q_y : ℝ × (Fin n → ℝ) ↦
              f_succ (e_t.symm (r, t')) (e_y.symm q_y)) (ν.prod μy') :=
            Integrable.of_bound
              ((hf_succ_meas.comp (measurable_const.prodMk mp_y.measurable)).aestronglyMeasurable)
              1 (.of_forall fun q_y ↦ by
                rw [Real.norm_eq_abs,
                  abs_of_nonneg (chainExpectation_nonneg hp hν hγ hu₀ m T _ _ _)]
                exact chainExpectation_le_one hp hν hγ hu₀ hm T _ _ _)
          rw [integral_prod (fun q_y ↦ f_succ (e_t.symm (r, t')) (e_y.symm q_y)) hfy_int]
          refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
          refine integral_congr_ae (.of_forall fun y' ↦ ?_)
          dsimp only [f_succ, e_t, e_y]
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
            MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, List.ofFn_succ,
            Fin.cons_zero, Fin.cons_zero]
          simp [Fin.cons_succ]
        · rfl
      rw [hint_t']
      have h1 : (∫ t' in simplexSet r T n, ∫ y₀, ∫ y',
            chainExpectation hp hν hγ hu₀ m T s₀ x₀
              ((r, y₀) :: List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂ν ∂μt') =
          ∫ t', ∫ y₀, ∫ y', ∫ ω, G (((r, t'), (y₀, y')), ω) ∂m.P ∂μy' ∂ν ∂μt' := by
        rw [← integral_indicator (measurableSet_simplexSet r T n)]
        refine integral_congr_ae (.of_forall fun t' ↦ ?_)
        by_cases ht' : t' ∈ simplexSet r T n
        · rw [indicator_of_mem ht']
          refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
          refine integral_congr_ae (.of_forall fun y' ↦ ?_)
          dsimp only
          rw [chainExpectation_cons]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [G]
          rw [ite_eq_left ht']
        · rw [indicator_of_notMem ht']
          symm
          calc ∫ y₀, ∫ y', ∫ ω, G (((r, t'), (y₀, y')), ω) ∂m.P ∂μy' ∂ν
              = ∫ y₀, ∫ y', ∫ ω, (0 : ℝ) ∂m.P ∂μy' ∂ν := by
                simp only [G, ht', ↓reduceIte]
            _ = 0 := by simp
      let f_t_y0_y' (t' : Fin n → ℝ≥0) (y₀ : ℝ) (y' : Fin n → ℝ) (ω : Ω) : ℝ :=
        G (((r, t'), (y₀, y')), ω)
      have hm_int_y' : Measurable (fun q : (Fin n → ℝ≥0) × ℝ × Ω ↦
          ∫ y', f_t_y0_y' q.1 q.2.1 y' q.2.2 ∂μy') := by
        have hm0 : Measurable (fun z : ((Fin n → ℝ≥0) × ℝ × Ω) × (Fin n → ℝ) ↦
            f_t_y0_y' z.1.1 z.1.2.1 z.2 z.1.2.2) :=
          hG_meas.comp (((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        exact hm0.stronglyMeasurable.integral_prod_right'.measurable
      have hm_int_y0_y' : Measurable (fun q : (Fin n → ℝ≥0) × Ω ↦
          ∫ y₀, ∫ y', f_t_y0_y' q.1 y₀ y' q.2 ∂μy' ∂ν) := by
        have hm0 : Measurable (fun z : ((Fin n → ℝ≥0) × Ω) × ℝ ↦
            ∫ y', f_t_y0_y' z.1.1 z.2 y' z.1.2 ∂μy') :=
          hm_int_y'.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        exact hm0.stronglyMeasurable.integral_prod_right'.measurable
      have hswap1 (t' : Fin n → ℝ≥0) (y₀ : ℝ) :
          (∫ y', ∫ ω, f_t_y0_y' t' y₀ y' ω ∂m.P ∂μy') =
            ∫ ω, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂m.P := by
        refine integral_integral_swap (Integrable.of_bound
          ((hG_meas.comp (((measurable_const.prodMk measurable_const).prodMk
            (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).aestronglyMeasurable)
          1 (.of_forall fun _ ↦ hG_bound _))
      have hswap2 (t' : Fin n → ℝ≥0) :
          (∫ y₀, ∫ ω, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂m.P ∂ν) =
            ∫ ω, ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂m.P := by
        refine integral_integral_swap (Integrable.of_bound
          ((hm_int_y'.comp (measurable_const.prodMk
            (measurable_fst.prodMk measurable_snd))).aestronglyMeasurable)
          1 (.of_forall fun _ ↦ norm_integral_le_one _ fun _ ↦ hG_bound _))
      have hswap3 :
          (∫ t', ∫ ω, ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂m.P ∂μt') =
            ∫ ω, ∫ t', ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂μt' ∂m.P :=
        integral_integral_swap (Integrable.of_bound hm_int_y0_y'.aestronglyMeasurable
          1 (.of_forall fun _ ↦ norm_integral_le_one _ fun _ ↦ norm_integral_le_one _ fun _ ↦
            hG_bound _))
      have hswap4 (ω : Ω) :
          (∫ t', ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂μt') =
            ∫ y₀, ∫ t', ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂μt' ∂ν :=
        integral_integral_swap (Integrable.of_bound
          ((hm_int_y'.comp (measurable_fst.prodMk
            (measurable_snd.prodMk measurable_const))).aestronglyMeasurable)
          1 (.of_forall fun _ ↦ norm_integral_le_one _ fun _ ↦ hG_bound _))
      have h2 : (∫ t', ∫ y₀, ∫ y', ∫ ω, f_t_y0_y' t' y₀ y' ω ∂m.P ∂μy' ∂ν ∂μt') =
          ∫ ω, ∫ y₀, ∫ t', ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂μt' ∂ν ∂m.P := by
        calc (∫ t', ∫ y₀, ∫ y', ∫ ω, f_t_y0_y' t' y₀ y' ω ∂m.P ∂μy' ∂ν ∂μt')
            = ∫ t', ∫ y₀, ∫ ω, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂m.P ∂ν ∂μt' := by
              simp_rw [hswap1]
          _ = ∫ t', ∫ ω, ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂m.P ∂μt' := by
              simp_rw [hswap2]
          _ = ∫ ω, ∫ t', ∫ y₀, ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂ν ∂μt' ∂m.P := hswap3
          _ = ∫ ω, ∫ y₀, ∫ t', ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂μt' ∂ν ∂m.P := by
              simp_rw [hswap4]
      rw [h1, h2]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
      · rw [ite_eq_left hlt]
        refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
        dsimp only
        rw [← integral_indicator (measurableSet_simplexSet r T n)]
        refine integral_congr_ae (.of_forall fun t' ↦ ?_)
        by_cases ht' : t' ∈ simplexSet r T n
        · rw [indicator_of_mem ht']
          refine integral_congr_ae (.of_forall fun y' ↦ ?_)
          dsimp only [f_t_y0_y', G]
          rw [ite_eq_left ht', ite_eq_left hlt]
        · rw [indicator_of_notMem ht']
          simp only [f_t_y0_y', G, ht', ↓reduceIte, integral_zero]
      · rw [ite_eq_right hlt]
        calc (∫ y₀, ∫ t', ∫ y', f_t_y0_y' t' y₀ y' ω ∂μy' ∂μt' ∂ν)
            = ∫ y₀, ∫ t', ∫ y', (0 : ℝ) ∂μy' ∂μt' ∂ν := by
              refine integral_congr_ae (.of_forall fun y₀ ↦ ?_)
              refine integral_congr_ae (.of_forall fun t' ↦ ?_)
              refine integral_congr_ae (.of_forall fun y' ↦ ?_)
              simp only [f_t_y0_y', G, ite_eq_right hlt, ite_self]
          _ = 0 := by simp
    have hμt'_eq (r : ℝ≥0) (hr : r ∈ Ioc s₀ T) :
        μt'.restrict (simplexSet r T n) =
          (Measure.pi fun _ : Fin n ↦ nnvolume).restrict (simplexSet r T n) := by
      have hsub_r : simplexSet r T n ⊆ Set.univ.pi (fun _ : Fin n ↦ Ioc s₀ T) :=
        fun t' ht' i _ ↦ ⟨hr.1.trans (ht'.1 i), ht'.2.2 i⟩
      dsimp only [μt', μ₀]
      rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (measurableSet_simplexSet r T n),
        inter_eq_left.mpr hsub_r]
    have hih_eq : iteratedTerm hp hν hγ hu₀ m T (n + 1) s₀ x₀ =
        p.lam ^ (n + 1) * Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) * ∫ t, F_succ t ∂μt := by
      rw [hRHS_fubini, iteratedTerm_succ]
      have hrew : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
            ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
              ∫ y₀, iteratedTerm hp hν hγ hu₀ m T n r
                (shiftedReserveHat p m.W s₀ x₀ r ω + y₀) ∂ν
            else 0) ∂m.P ∂nnvolume) =
          ∫ r, (p.lam ^ n * Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ)))) *
            ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
              ∫ y₀, ∫ t' in simplexSet r T n, ∫ y',
                chainExpectation hp hν hγ hu₀ m T r
                  (shiftedReserveHat p m.W s₀ x₀ r ω + y₀)
                  (List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂μt' ∂ν
            else 0) ∂m.P ∂μ₀ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        have hih_r (x₁ : ℝ) :
            iteratedTerm hp hν hγ hu₀ m T n r x₁ =
              p.lam ^ n * Real.exp (-p.lam * ((T : ℝ) - (r : ℝ))) *
                ∫ t' in simplexSet r T n, ∫ y',
                  chainExpectation hp hν hγ hu₀ m T r x₁
                    (List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂μt' := by
          rw [iteratedTerm_eq_simplex_integral hp hν hγ hu₀ hm T n hr.2 x₁, hμt'_eq r hr]
          rfl
        have hcon_ω : (∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
              ∫ y₀, iteratedTerm hp hν hγ hu₀ m T n r
                (shiftedReserveHat p m.W s₀ x₀ r ω + y₀) ∂ν
            else 0) ∂m.P) =
            (p.lam ^ n * Real.exp (-p.lam * ((T : ℝ) - (r : ℝ)))) *
              ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
                ∫ y₀, ∫ t' in simplexSet r T n, ∫ y',
                  chainExpectation hp hν hγ hu₀ m T r
                    (shiftedReserveHat p m.W s₀ x₀ r ω + y₀)
                    (List.ofFn fun i : Fin n ↦ (t' i, y' i)) ∂μy' ∂μt' ∂ν
              else 0) ∂m.P := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
          · rw [ite_eq_left hlt, ite_eq_left hlt,
              integral_congr_ae (.of_forall fun y₀ ↦ hih_r _), integral_const_mul]
          · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero]
        rw [hcon_ω, ← mul_assoc, mul_left_comm (Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))))
          (p.lam ^ n), mul_assoc (p.lam ^ n), ← Real.exp_add,
          show -p.lam * ((r : ℝ) - (s₀ : ℝ)) + -p.lam * ((T : ℝ) - (r : ℝ)) =
            -p.lam * ((T : ℝ) - (s₀ : ℝ)) by ring, ← mul_assoc]
      rw [hrew, integral_const_mul, ← mul_assoc, ← mul_assoc, ← pow_succ']
    rw [hih_eq, hRHS_eq]

end StrongMarkovFactorization

end Papers.arxiv_2601_01447

end
