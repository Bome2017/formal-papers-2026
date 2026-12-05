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

public import Papers.arxiv_2601_01447.PathExplosion
public import Papers.arxiv_2601_01447.RuinProbability
public import Papers.arxiv_2601_01447.SurvivalCandidate

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2601_01447.PoissonChainConfig
import Papers.arxiv_2601_01447.StrongMarkovFactorization
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Martingale and Renewal Verification of the Survival Probability

Formalization of Section 3, Lemma 4 (lines 363–377) of Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`), proving that the normalized integro-differential equation solution $G(u)$
equals the infinite-horizon survival probability $\Phi(u)$ for all $u \ge 0$ when $\gamma > 1$.

## Main declarations

* `Papers.arxiv_2601_01447.integral_survivalCandidate_stopped_eq`: for every finite horizon
  $T \ge 0$ and initial capital $u \in \mathbb{R}$,
  $\mathbb{E}[G(X^u_{T \wedge \tau^u})] = G(u)$.
* `Papers.arxiv_2601_01447.survivalCandidate_eq_infSurvivalProb`: Section 3, Lemma 4 —
  $\Phi(u) = G(u)$ for all $u \in \mathbb{R}$ (in particular for all $u \ge 0$).
* `Papers.arxiv_2601_01447.one_sub_survivalCandidate_eq_infRuinProb`: $\Psi(u) = 1 - G(u)$
  for all $u \in \mathbb{R}$.

## Source correspondence

* Section 3 (Lemma 4, lines 363–377): `integral_survivalCandidate_stopped_eq`,
  `survivalCandidate_eq_infSurvivalProb`, `one_sub_survivalCandidate_eq_infRuinProb`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section MartingaleVerification

/-! ### 1. Pathwise Restriction to `[0, T]` and `pathToReal` Alignment -/

private lemma measurable_measure_restrict' {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun μ : Measure X ↦ μ.restrict A) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h1 : (fun μ : Measure X ↦ (μ.restrict A) S) = fun μ ↦ μ (S ∩ A) := by
    ext μ; exact Measure.restrict_apply hS
  rw [h1]
  exact Measure.measurable_coe (hS.inter hA)

private lemma measure_finset_sum_apply' {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (S : Set X) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measurable_jumpMeasure_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)} (hm : Measurable jumpMeasure) (T : ℝ≥0) :
    Measurable fun ω ↦ (jumpMeasure ω).restrict (Ioc 0 T ×ˢ (univ : Set ℝ)) :=
  (measurable_measure_restrict' (measurableSet_Ioc.prod MeasurableSet.univ)).comp hm

private lemma measurable_pathOnIcc_model {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (T : ℝ≥0) :
    Measurable (pathOnIcc T m.W) :=
  measurable_pathOnIcc_of_eval T m.W hm.continuous_W
    (measurable_pi_iff.mpr fun s ↦ (hm.isFilteredPreBrownian.adapted s).mono (m.ℱ.le s) le_rfl)

private lemma hittingAfter_eq_coe_le_of_rightContinuous {f : ℝ≥0 → ℝ} {u : ℝ≥0}
    (hrc : ContinuousWithinAt f (Ici u) u)
    (hu : hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () = (u : WithTop ℝ≥0)) :
    f u ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp (hrc.eventually (Ioi_mem_nhds hpos))
  let S : Set ℝ≥0 := {j : ℝ≥0 | 0 ≤ j ∧ f j ≤ 0}
  have hex : S.Nonempty := by
    by_contra hno
    have htop : hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () = ⊤ := by
      simp only [hittingAfter_def, mem_Iic, S] at hno ⊢
      split_ifs with h
      · exact absurd h hno
      · rfl
    rw [hu] at htop
    exact WithTop.coe_ne_top htop
  have hu_inf : sInf S = u := by
    have h1 : hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () =
        ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [hittingAfter_def, mem_Iic, S]
      split_ifs with h
      · rfl
      · exact absurd hex h
    rw [hu] at h1
    exact (WithTop.coe_injective h1).symm
  have hbdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff hbdd hex).mp
    (by rw [hu_inf]; exact lt_add_of_pos_right u (Real.toNNReal_pos.mpr hδ_pos))
  have hus : u ≤ s := by rw [← hu_inf]; exact csInf_le hbdd hs_mem
  have hdist : dist s u < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus))]
    have h1 : (s : ℝ) < (u : ℝ) + (Real.toNNReal δ : ℝ) := NNReal.coe_lt_coe.mpr hs_lt
    rw [Real.coe_toNNReal _ hδ_pos.le] at h1
    linarith
  exact (hδ_mem ⟨hdist, hus⟩).not_ge hs_mem.2

private lemma rightContinuous_reserveProcess_of_intVal {Ω : Type*}
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (u : ℝ) {ω : Ω} (hW : Continuous (W · ω))
    {μ : Measure (ℝ≥0 × ℝ)} (hint : μ.IsIntegerValued)
    (hfin : ∀ n : ℕ, μ (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞) (t₀ : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ reserveProcess p W (fun _ ↦ μ) u s ω) (Ici t₀) t₀ := by
  classical
  let k : ℕ := ⌊(t₀ : ℝ)⌋₊ + 1
  have hlt_k : t₀ < (k : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
    push_cast [k]
    exact Nat.lt_floor_add_one (t₀ : ℝ)
  let μk : Measure (ℝ≥0 × ℝ) := μ.restrict (Iic (k : ℝ≥0) ×ˢ (univ : Set ℝ))
  have hμk_fin : IsFiniteMeasure μk :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin k⟩
  have hμk_int : μk.IsIntegerValued := hint.restrict
  obtain ⟨e, -, he_none, he_sum⟩ :=
    (measurable_const : Measurable (fun _ : Unit ↦ μk)).exists_finite_occurrence_enumeration
      (fun _ ↦ hμk_fin) (fun _ ↦ hμk_int)
  obtain ⟨m_cnt, hm_cnt⟩ := hμk_int.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)
  have hμk_sum : μk = ∑ i ∈ Finset.range m_cnt, (e () i).elim 0 Measure.dirac := by
    rw [he_sum ()]
    ext S hS
    rw [Measure.sum_apply _ hS, measure_finset_sum_apply' _ _ S,
      tsum_eq_sum (s := Finset.range m_cnt)]
    intro n hn
    simp [(he_none () n).mpr
      (by rw [hm_cnt]; exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]
  let S_gt : Finset ℝ≥0 := (Finset.range m_cnt).biUnion fun i ↦
    match e () i with
    | none => ∅
    | some q => if t₀ < q.1 then {q.1} else ∅
  let b₀ : ℝ≥0 := if h : S_gt.Nonempty then min (k : ℝ≥0) (S_gt.min' h) else (k : ℝ≥0)
  have ht₀_lt_b₀ : t₀ < b₀ := by
    dsimp only [b₀]
    split_ifs with hne
    · refine lt_min hlt_k ?_
      have hmem := S_gt.min'_mem hne
      simp only [S_gt, Finset.mem_biUnion, Finset.mem_range] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      cases hei : e () i with
      | none => simp [hei] at hi
      | some q =>
        simp only [hei] at hi
        split_ifs at hi with hlt_q
        · rw [Finset.mem_singleton] at hi; rwa [hi]
        · simp at hi
    · exact hlt_k
  let b₁ : ℝ≥0 := (t₀ + b₀) / 2
  have ht₀_lt_b₁ : t₀ < b₁ := by
    dsimp only [b₁]
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [NNReal.coe_lt_coe.mpr ht₀_lt_b₀]
  have hb₁_lt_b₀ : b₁ < b₀ := by
    dsimp only [b₁]
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [NNReal.coe_lt_coe.mpr ht₀_lt_b₀]
  have hb₀_le_k : b₀ ≤ (k : ℝ≥0) := by
    dsimp only [b₀]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hno_jump : μ (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) = 0 := by
    have hres : μ (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) = μk (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) := by
      dsimp only [μk]
      rw [Measure.restrict_apply (measurableSet_Ioc.prod MeasurableSet.univ),
        inter_eq_left.mpr (prod_mono
          (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (hb₁_lt_b₀.le.trans hb₀_le_k)))
          Subset.rfl)]
    rw [hres, hμk_sum, measure_finset_sum_apply']
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    cases hei : e () i with
    | none => simp
    | some q =>
      dsimp only [Option.elim_some]
      rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine indicator_of_notMem (fun hmem ↦ ?_) _
      have hq_mem : q.1 ∈ S_gt := by
        simp only [S_gt, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨i, Finset.mem_range.mp hi, by simp [hei, hmem.1.1]⟩
      have hb₀_le_q : b₀ ≤ q.1 := by
        simp only [b₀, show S_gt.Nonempty from ⟨q.1, hq_mem⟩, ↓reduceDIte]
        exact (min_le_right _ _).trans (S_gt.min'_le q.1 hq_mem)
      exact (hb₁_lt_b₀.trans_le hb₀_le_q).not_ge hmem.1.2
  let J₀ : ℝ := ∫ q in (Ioc 0 t₀ ×ˢ (univ : Set ℝ)), (discountBase p W q.1 ω)⁻¹ * q.2 ∂μ
  let g : ℝ≥0 → ℝ := fun s ↦ reserveHat p W u s ω + discountBase p W s ω * J₀
  have hg_cont : Continuous g :=
    (continuous_reserveHat p u hW).add ((continuous_discountBase p hW).mul continuous_const)
  have hfg_eq : (fun s ↦ reserveProcess p W (fun _ ↦ μ) u s ω) =ᶠ[𝓝[Ici t₀] t₀] g := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt_b₁), self_mem_nhdsWithin] with
      s (hsb : s < b₁) (ht₀s : t₀ ≤ s)
    dsimp only [g, J₀]
    rw [reserveProcess_eq_reserveHat_add,
      jumpIntegral_eq_of_no_jump p W (fun _ ↦ μ) ht₀s ω
        (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hsb.le) Subset.rfl) hno_jump)]
  have hgr : reserveProcess p W (fun _ ↦ μ) u t₀ ω = g t₀ := by
    dsimp only [g, J₀]
    rw [reserveProcess_eq_reserveHat_add,
      jumpIntegral_eq_of_no_jump p W (fun _ ↦ μ) le_rfl ω
        (measure_mono_null (prod_mono (Ioc_subset_Ioc_right ht₀_lt_b₁.le) Subset.rfl) hno_jump)]
  exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hfg_eq hgr

private lemma stopped_reserveProcess_eq_restrict {Ω : Type*}
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ))
    (u : ℝ) (T : ℝ≥0) {ω : Ω} (hW : Continuous (W · ω))
    (hint : (jumpMeasure ω).IsIntegerValued)
    (hfin : ∀ n : ℕ, jumpMeasure ω (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞) :
    let μB := (jumpMeasure ω).restrict (Ioc 0 T ×ˢ (univ : Set ℝ))
    stoppedProcess (reserveProcess p W jumpMeasure u) (ruinTime p W jumpMeasure u) T ω =
      stoppedProcess (reserveProcess p W (fun _ ↦ μB) u)
        (ruinTime p W (fun _ ↦ μB) u) T ω := by
  intro μB
  let f₁ : ℝ≥0 → ℝ := fun t ↦ reserveProcess p W jumpMeasure u t ω
  let f₂ : ℝ≥0 → ℝ := fun t ↦ reserveProcess p W (fun _ ↦ μB) u t ω
  have hfeq : ∀ t ≤ T, f₁ t = f₂ t := by
    intro t ht
    dsimp only [f₁, f₂]
    simp only [reserveProcess_apply]
    have hres : μB.restrict (Ioc 0 t ×ˢ (univ : Set ℝ)) =
        (jumpMeasure ω).restrict (Ioc 0 t ×ˢ (univ : Set ℝ)) :=
      Measure.restrict_restrict_of_subset (prod_mono (Ioc_subset_Ioc_right ht) Subset.rfl)
    rw [hres]
  have hint_B : μB.IsIntegerValued := hint.restrict
  have hfin_B : ∀ n : ℕ, μB (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞ := fun n ↦
    lt_of_le_of_lt (Measure.restrict_apply_le _ _) (hfin n)
  let τ₁ : WithTop ℝ≥0 := ruinTime p W jumpMeasure u ω
  let τ₂ : WithTop ℝ≥0 := ruinTime p W (fun _ ↦ μB) u ω
  have hτ₁_le : ∀ {t : ℝ≥0}, t ≤ T → τ₁ = (t : WithTop ℝ≥0) → τ₂ ≤ (t : WithTop ℝ≥0) := by
    intro t ht hτ
    have hhit : hittingAfter (fun r (_ : Unit) ↦ f₁ r) (Iic 0) 0 () = (t : WithTop ℝ≥0) := hτ
    have hf1_le : f₁ t ≤ 0 := hittingAfter_eq_coe_le_of_rightContinuous
      (rightContinuous_reserveProcess_of_intVal p u hW hint hfin t) hhit
    have hf2_le : f₂ t ≤ 0 := hfeq t ht ▸ hf1_le
    exact hittingAfter_le_of_mem bot_le
      (show reserveProcess p W (fun _ ↦ μB) u t ω ∈ Iic 0 from hf2_le)
  have hτ₂_le : ∀ {t : ℝ≥0}, t ≤ T → τ₂ = (t : WithTop ℝ≥0) → τ₁ ≤ (t : WithTop ℝ≥0) := by
    intro t ht hτ
    have hhit : hittingAfter (fun r (_ : Unit) ↦ f₂ r) (Iic 0) 0 () = (t : WithTop ℝ≥0) := hτ
    have hf2_le : f₂ t ≤ 0 := hittingAfter_eq_coe_le_of_rightContinuous
      (rightContinuous_reserveProcess_of_intVal p u hW hint_B hfin_B t) hhit
    have hf1_le : f₁ t ≤ 0 := (hfeq t ht).symm ▸ hf2_le
    exact hittingAfter_le_of_mem bot_le
      (show reserveProcess p W jumpMeasure u t ω ∈ Iic 0 from hf1_le)
  change stoppedProcess (reserveProcess p W jumpMeasure u)
      (fun ω' ↦ (ruinTime p W jumpMeasure u ω' : WithTop ℝ≥0)) T ω =
    stoppedProcess (reserveProcess p W (fun _ ↦ μB) u)
      (fun ω' ↦ (ruinTime p W (fun _ ↦ μB) u ω' : WithTop ℝ≥0)) T ω
  rcases le_or_gt τ₁ (T : WithTop ℝ≥0) with h1T | hT1
  · cases hτ1 : τ₁ with
    | top => exact absurd (hτ1 ▸ h1T) (not_le_of_gt (WithTop.coe_lt_top T))
    | coe u₁ =>
      have hu₁T : u₁ ≤ T := WithTop.coe_le_coe.mp (hτ1 ▸ h1T)
      have h2_le : τ₂ ≤ (u₁ : WithTop ℝ≥0) := hτ₁_le hu₁T hτ1
      cases hτ2 : τ₂ with
      | top => exact absurd (hτ2 ▸ h2_le) (not_le_of_gt (WithTop.coe_lt_top u₁))
      | coe u₂ =>
        have hu₂_le : u₂ ≤ u₁ := WithTop.coe_le_coe.mp (hτ2 ▸ h2_le)
        have h1_le : τ₁ ≤ (u₂ : WithTop ℝ≥0) := hτ₂_le (hu₂_le.trans hu₁T) hτ2
        have hu₁_le : u₁ ≤ u₂ := WithTop.coe_le_coe.mp (hτ1 ▸ h1_le)
        have hu_eq : u₁ = u₂ := le_antisymm hu₁_le hu₂_le
        subst hu_eq
        have h2T : (ruinTime p W (fun _ ↦ μB) u ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
          le_of_eq_of_le hτ2 (WithTop.coe_le_coe.mpr hu₁T)
        rw [stoppedProcess_eq_of_ge (τ := fun ω' ↦ (ruinTime p W jumpMeasure u ω' : WithTop ℝ≥0))
            h1T,
          stoppedProcess_eq_of_ge (τ := fun ω' ↦ (ruinTime p W (fun _ ↦ μB) u ω' : WithTop ℝ≥0))
            h2T]
        have hun1 : (ruinTime p W jumpMeasure u ω).untopA = u₁ := by
          change τ₁.untopA = u₁; rw [hτ1]; rfl
        have hun2 : (ruinTime p W (fun _ ↦ μB) u ω).untopA = u₁ := by
          change τ₂.untopA = u₁; rw [hτ2]; rfl
        rw [hun1, hun2]
        exact hfeq u₁ hu₁T
  · have hT2 : (T : WithTop ℝ≥0) < τ₂ := by
      by_contra h2T; push Not at h2T
      cases hτ2 : τ₂ with
      | top => exact absurd (hτ2 ▸ h2T) (not_le_of_gt (WithTop.coe_lt_top T))
      | coe u₂ =>
        have hu₂T : u₂ ≤ T := WithTop.coe_le_coe.mp (hτ2 ▸ h2T)
        exact hT1.not_ge ((hτ₂_le hu₂T hτ2).trans (WithTop.coe_le_coe.mpr hu₂T))
    rw [stoppedProcess_eq_of_le (τ := fun ω' ↦ (ruinTime p W jumpMeasure u ω' : WithTop ℝ≥0))
        hT1.le,
      stoppedProcess_eq_of_le (τ := fun ω' ↦ (ruinTime p W (fun _ ↦ μB) u ω' : WithTop ℝ≥0))
        hT2.le]
    exact hfeq T le_rfl

/-! ### 2. Poisson–Brownian Factorization and Factorial Simplex Reduction -/

private lemma isStrictJumpChain_nil_iff' (s₀ T : ℝ≥0) :
    IsStrictJumpChain s₀ T [] ↔ s₀ ≤ T := Iff.rfl

private lemma isStrictJumpChain_cons_iff' (s₀ T r : ℝ≥0) (y : ℝ) (rest : List (ℝ≥0 × ℝ)) :
    IsStrictJumpChain s₀ T ((r, y) :: rest) ↔
      s₀ < r ∧ 0 < y ∧ IsStrictJumpChain r T rest := Iff.rfl

private lemma isStrictJumpChain_of_strictMono :
    ∀ (n : ℕ) (t : Fin n → ℝ≥0) (y : Fin n → ℝ) (s₀ T : ℝ≥0),
      (∀ i : Fin n, s₀ < t i) → StrictMono t → (∀ i : Fin n, t i ≤ T) →
      (∀ i : Fin n, 0 < y i) → s₀ ≤ T →
      IsStrictJumpChain s₀ T (List.ofFn fun i : Fin n ↦ (t i, y i))
  | 0, _, _, s₀, T, _, _, _, _, hsT => by
    rw [List.ofFn_zero]
    exact (isStrictJumpChain_nil_iff' s₀ T).mpr hsT
  | n + 1, t, y, s₀, T, h1, ht, h2, hy, hsT => by
    rw [List.ofFn_succ, isStrictJumpChain_cons_iff']
    exact ⟨h1 0, hy 0, isStrictJumpChain_of_strictMono n (fun i ↦ t i.succ) (fun i ↦ y i.succ)
      (t 0) T (fun i ↦ ht (Fin.succ_pos i))
      (fun i j hij ↦ ht (Fin.succ_lt_succ_iff.mpr hij)) (fun i ↦ h2 i.succ)
      (fun i ↦ hy i.succ) (h2 0)⟩

private lemma strictMono_comp_perm_unique {n : ℕ} {t : Fin n → ℝ≥0}
    {τ₁ τ₂ : Equiv.Perm (Fin n)} (h₁ : StrictMono (t ∘ τ₁)) (h₂ : StrictMono (t ∘ τ₂)) :
    τ₁ = τ₂ := by
  let σ : Equiv.Perm (Fin n) := τ₂⁻¹ * τ₁
  have hσ : StrictMono σ := fun i j hij ↦ by
    by_contra hle
    have hmono : t (τ₂ (σ j)) ≤ t (τ₂ (σ i)) := h₂.monotone (not_lt.mp hle)
    simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hmono
    exact hmono.not_gt (h₁ hij)
  have hσ_inv : StrictMono (σ⁻¹ : Equiv.Perm (Fin n)) := fun i j hij ↦ by
    by_contra hle
    have hmono : t (τ₁ (σ⁻¹ j)) ≤ t (τ₁ (σ⁻¹ i)) := h₁.monotone (not_lt.mp hle)
    have hrel (k : Fin n) : τ₁ (σ⁻¹ k) = τ₂ k := by
      have h1 : σ (σ⁻¹ k) = k := by simp
      dsimp only [σ] at h1
      rw [Equiv.Perm.mul_apply] at h1
      have h2 := congrArg τ₂ h1
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
      exact h2
    rw [hrel j, hrel i] at hmono
    exact hmono.not_gt (h₂ hij)
  have hle_val : ∀ (ρ : Equiv.Perm (Fin n)) (_ : StrictMono ρ) (k : ℕ) (hk : k < n),
      k ≤ (ρ ⟨k, hk⟩).val := by
    intro ρ hρ k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hk)).trans_lt
        (hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hσ_id : σ = 1 := by
    ext i
    have h1 : i.val ≤ (σ i).val := hle_val σ hσ i.val i.isLt
    have h2 : (σ i).val ≤ (σ⁻¹ (σ i)).val :=
      hle_val σ⁻¹ hσ_inv (σ i).val (σ i).isLt
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h2
    exact le_antisymm h2 h1
  calc τ₁ = τ₂ * σ := by simp [σ]
    _ = τ₂ * 1 := by rw [hσ_id]
    _ = τ₂ := mul_one _

private lemma pi_smul_measure {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) (μ : Measure α)
    [SigmaFinite μ] [SigmaFinite (c • μ)] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ c • μ) = (c ^ n) • Measure.pi (fun _ : Fin n ↦ μ) := by
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ c • μ) fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_evalOrderedChain_eq_chainExpectation {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T : ℝ≥0} (hT : 0 < T) (u : ℝ) {n : ℕ} {t : Fin n → ℝ≥0}
    (ht_ioc : ∀ i : Fin n, 0 < t i ∧ t i ≤ T) (ht_inj : Function.Injective t)
    {y : Fin n → ℝ} (hy_pos : ∀ i : Fin n, 0 < y i) :
    ∫ γ, evalOrderedChain hp hν hγ hu₀ T u n t y γ ∂(m.P.map (pathOnIcc T m.W)) =
      chainExpectation hp hν hγ hu₀ m T 0 u
        (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) := by
  have hγW_meas : Measurable (pathOnIcc T m.W) := measurable_pathOnIcc_model hm T
  have heval_m : Measurable (evalOrderedChain hp hν hγ hu₀ T u n t y) :=
    (measurable_evalOrderedChain hp hν hγ hu₀ T u n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [integral_map_of_stronglyMeasurable hγW_meas heval_m.stronglyMeasurable]
  let σ : Equiv.Perm (Fin n) := Tuple.sort t
  let jumps : List (ℝ≥0 × ℝ) := List.ofFn fun i : Fin n ↦ (t (σ i), y (σ i))
  have ht_strict : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht_inj.comp σ.injective)
  have hchain : IsStrictJumpChain 0 T jumps :=
    isStrictJumpChain_of_strictMono n (t ∘ σ) (y ∘ σ) 0 T (fun i ↦ (ht_ioc (σ i)).1)
      ht_strict (fun i ↦ (ht_ioc (σ i)).2) (fun i ↦ hy_pos (σ i)) hT.le
  calc ∫ ω, evalOrderedChain hp hν hγ hu₀ T u n t y (pathOnIcc T m.W ω) ∂m.P
      = ∫ ω, evalJumpChain hp hν hγ hu₀ m.W T 0 u jumps ω ∂m.P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [evalOrderedChain_def]
        exact evalJumpChain_congr_on_Icc hp hν hγ hu₀
          (continuous_pathToReal T (pathOnIcc T m.W ω)) (hm.continuous_W ω)
          (fun s hs ↦ pathToReal_pathOnIcc_eq (hm.continuous_W ω) hT hs) jumps 0 u hchain
    _ = chainExpectation hp hν hγ hu₀ m T 0 u jumps :=
        integral_evalJumpChain_eq_chainExpectation hp hν hγ hu₀ hm T jumps 0 u hchain

private lemma term_eq_iteratedTerm {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T : ℝ≥0} (hT : 0 < T) (u : ℝ) (n : ℕ) :
    (Real.exp (-(p.lam.toNNReal * T : ℝ≥0)) *
        ((p.lam.toNNReal * T : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ)) *
      ∫ x, ∫ γ, evalConfig hp hν hγ hu₀ T u
          (∑ i ∈ Finset.range n, Measure.dirac (x i)) γ ∂(m.P.map (pathOnIcc T m.W))
        ∂(Measure.infinitePi fun _ : ℕ ↦
          (((T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))).prod ν)) =
      iteratedTerm hp hν hγ hu₀ m T n 0 u := by
  classical
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let ν₀ : Measure ℝ≥0 := (T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_scaled_nnvolume_Ioc hT
  let Q_T : Measure (ℝ≥0 × ℝ) := ν₀.prod ν
  let P_W : Measure C(unitInterval, ℝ) := m.P.map (pathOnIcc T m.W)
  have hγW_meas : Measurable (pathOnIcc T m.W) := measurable_pathOnIcc_model hm T
  have hprob_PW : IsProbabilityMeasure P_W :=
    (Measure.isProbabilityMeasure_map_iff hγW_meas.aemeasurable).mpr inferInstance
  let Φ_outer : Measure (ℝ≥0 × ℝ) → ℝ := fun ξ ↦
    ∫ γ, evalConfig hp hν hγ hu₀ T u ξ γ ∂P_W
  have hΦ_meas : Measurable Φ_outer :=
    (measurable_evalConfig hp hν hγ hu₀ T u).stronglyMeasurable.integral_prod_right'.measurable
  let proj_n : (ℕ → ℝ≥0 × ℝ) → (Fin n → ℝ≥0 × ℝ) := fun x i ↦ x i.val
  let split_n : (Fin n → ℝ≥0 × ℝ) → (Fin n → ℝ≥0) × (Fin n → ℝ) :=
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  have hproj_m : Measurable proj_n :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hsplit_m : Measurable split_n :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hcomp_m : Measurable (split_n ∘ proj_n) := hsplit_m.comp hproj_m
  have hcomp_map : (Measure.infinitePi fun _ : ℕ ↦ Q_T).map (split_n ∘ proj_n) =
      (Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν) := by
    rw [← Measure.map_map hsplit_m hproj_m, map_infinitePi_fin Q_T n, map_pi_prod_split ν₀ ν n]
  let Ψ : (Fin n → ℝ≥0) × (Fin n → ℝ) → ℝ := fun q ↦
    Φ_outer (∑ i : Fin n, Measure.dirac (q.1 i, q.2 i))
  have hΨ_meas : Measurable Ψ :=
    hΦ_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      Measure.measurable_dirac.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  have hΨ_eq (x : ℕ → ℝ≥0 × ℝ) :
      Φ_outer (∑ i ∈ Finset.range n, Measure.dirac (x i)) = Ψ (split_n (proj_n x)) := by
    dsimp only [Ψ, split_n, proj_n]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Measure.dirac (x i)) n]
  let C_exp : (Fin n → ℝ≥0) × (Fin n → ℝ) → ℝ := fun q ↦
    chainExpectation hp hν hγ hu₀ m T 0 u
      (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2 (Tuple.sort q.1 i)))
  have hC_meas : Measurable C_exp := by
    have heq : C_exp = fun q ↦ ∑ τ : Equiv.Perm (Fin n),
        {q : (Fin n → ℝ≥0) × (Fin n → ℝ) | Tuple.sort q.1 = τ}.indicator
          (fun q ↦ chainExpectation hp hν hγ hu₀ m T 0 u
            (List.ofFn fun i : Fin n ↦ (q.1 (τ i), q.2 (τ i)))) q := by
      ext q
      rw [Finset.sum_eq_single (Tuple.sort q.1)]
      · simp [C_exp]
      · intro τ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [heq]
    refine Finset.measurable_sum _ fun τ _ ↦ Measurable.indicator ?_
      (measurable_fst (measurableSet_tupleSort_eq n τ))
    have hm_arg : Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦
        (((0 : ℝ≥0), u), (fun i : Fin n ↦ q.1 (τ i), fun i : Fin n ↦ q.2 (τ i)))) :=
      (measurable_const : Measurable fun _ : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦ ((0 : ℝ≥0), u)).prodMk
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_snd))
    exact (measurable_chainExpectation hp hν hγ hu₀ hm T n).comp hm_arg
  have hC_int : Integrable C_exp
      ((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)) :=
    Integrable.of_bound hC_meas.aestronglyMeasurable 1 (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (chainExpectation_nonneg hp hν hγ hu₀ m T _ _ _)]
      exact chainExpectation_le_one hp hν hγ hu₀ hm T _ _ _)
  have hae_eq_C : Ψ =ᵐ[(Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)]
      C_exp := by
    refine (ae_good_prod_finite_tuple hν hT n).mono fun ⟨t, y⟩ ⟨ht1, hy, ht_inj⟩ ↦ ?_
    dsimp only [Ψ, Φ_outer, C_exp, P_W]
    rw [show (fun γ ↦ evalConfig hp hν hγ hu₀ T u
        (∑ i : Fin n, Measure.dirac (t i, y i)) γ) =
        fun γ ↦ evalOrderedChain hp hν hγ hu₀ T u n t y γ from
      funext fun γ ↦ evalConfig_sum_dirac hp hν hγ hu₀ T u ht_inj y γ]
    exact integral_evalOrderedChain_eq_chainExpectation hp hν hγ hu₀ hm hT u ht1 ht_inj hy
  let F_t : (Fin n → ℝ≥0) → ℝ := fun s ↦
    ∫ y : Fin n → ℝ, chainExpectation hp hν hγ hu₀ m T 0 u
      (List.ofFn fun i : Fin n ↦ (s i, y i)) ∂(Measure.pi fun _ : Fin n ↦ ν)
  have hF_t_meas : Measurable F_t := by
    have hm_arg : Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦
        (((0 : ℝ≥0), u), (q.1, q.2))) :=
      (measurable_const : Measurable fun _ : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦ ((0 : ℝ≥0), u)).prodMk
        (measurable_fst.prodMk measurable_snd)
    have hm0 : Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦
        chainExpectation hp hν hγ hu₀ m T 0 u (List.ofFn fun i : Fin n ↦ (q.1 i, q.2 i))) :=
      (measurable_chainExpectation hp hν hγ hu₀ hm T n).comp hm_arg
    exact hm0.stronglyMeasurable.integral_prod_right'.measurable
  have hF_t_bdd (s : Fin n → ℝ≥0) : ‖F_t s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦
      chainExpectation_nonneg hp hν hγ hu₀ m T _ _ _)]
    exact (integral_mono_of_nonneg
      (.of_forall fun y ↦ chainExpectation_nonneg hp hν hγ hu₀ m T _ _ _)
      (integrable_const (1 : ℝ))
      (.of_forall fun y ↦ chainExpectation_le_one hp hν hγ hu₀ hm T _ _ _)).trans (by simp)
  have hpi_eq : (∫ x, Φ_outer (∑ i ∈ Finset.range n, Measure.dirac (x i))
        ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T)) =
      ∫ t : Fin n → ℝ≥0, F_t (t ∘ Tuple.sort t) ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
    calc (∫ x, Φ_outer (∑ i ∈ Finset.range n, Measure.dirac (x i))
          ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T))
        = ∫ x, Ψ (split_n (proj_n x)) ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T) := by
          simp_rw [hΨ_eq]
      _ = ∫ q, Ψ q ∂((Measure.infinitePi fun _ : ℕ ↦ Q_T).map (split_n ∘ proj_n)) :=
          (integral_map_of_stronglyMeasurable hcomp_m hΨ_meas.stronglyMeasurable).symm
      _ = ∫ q, Ψ q ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
          rw [hcomp_map]
      _ = ∫ q, C_exp q ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)) :=
          integral_congr_ae hae_eq_C
      _ = ∫ t : Fin n → ℝ≥0, ∫ y : Fin n → ℝ, C_exp (t, y)
            ∂(Measure.pi fun _ : Fin n ↦ ν) ∂(Measure.pi fun _ : Fin n ↦ ν₀) :=
          integral_prod C_exp hC_int
      _ = ∫ t : Fin n → ℝ≥0, F_t (t ∘ Tuple.sort t) ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          let e_y := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Tuple.sort t)).symm
          have hmp_y := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) (Tuple.sort t)).symm
          have he_y : (fun y : Fin n → ℝ ↦
              chainExpectation hp hν hγ hu₀ m T 0 u
                (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), (e_y y) i))) =
              fun y ↦ C_exp (t, y) := rfl
          rw [← he_y]
          exact hmp_y.integral_comp' (fun y' : Fin n → ℝ ↦
            chainExpectation hp hν hγ hu₀ m T 0 u
              (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y' i)))
  let A : Equiv.Perm (Fin n) → Set (Fin n → ℝ≥0) := fun τ ↦
    {t : Fin n → ℝ≥0 | (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧ StrictMono (t ∘ τ)}
  have hA_meas (τ : Equiv.Perm (Fin n)) : MeasurableSet (A τ) := by
    have heq : A τ =
        (⋂ i : Fin n, {t : Fin n → ℝ≥0 | 0 < t i} ∩ {t | t i ≤ T}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
          {t : Fin n → ℝ≥0 | t (τ i) < t (τ j)}) := by
      ext t
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 hij⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun {i j} hij ↦ h2 i j hij⟩⟩
    rw [heq]
    exact (MeasurableSet.iInter fun i ↦
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply (τ i)) (measurable_pi_apply (τ j)))
  have hA_disj : Pairwise fun τ₁ τ₂ ↦ Disjoint (A τ₁) (A τ₂) := fun τ₁ τ₂ hne ↦
    Set.disjoint_left.mpr fun t h1 h2 ↦
      hne (strictMono_comp_perm_unique h1.2 h2.2)
  have hae_A : ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
      t ∈ ⋃ τ : Equiv.Perm (Fin n), A τ := by
    have hm_t : MeasurableSet {t : Fin n → ℝ≥0 |
        (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧ Function.Injective t} := by
      have heq : {t : Fin n → ℝ≥0 | (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧ Function.Injective t} =
          (⋂ i : Fin n, {t : Fin n → ℝ≥0 | 0 < t i} ∩ {t | t i ≤ T}) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {t : Fin n → ℝ≥0 | t i ≠ t j}) := by
        ext t
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Function.Injective]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij heq' ↦ hij (h2 heq')⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j heq' ↦ by_contra fun hij ↦ h2 i j hij heq'⟩⟩
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦
          (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
            (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl)
    have hprod_ae : ∀ᵐ t ∂(Measure.pi fun _ : Fin n ↦ ν₀),
        ∀ᵐ _ : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ ν),
          (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧ Function.Injective t :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst hm_t)).mp
        ((ae_good_prod_finite_tuple hν hT n).mono fun q hq ↦ ⟨hq.1, hq.2.2⟩)
    refine hprod_ae.mono fun t ht ↦ ?_
    obtain ⟨_, h1, hinj⟩ := ht.exists
    refine mem_iUnion.mpr ⟨Tuple.sort t, h1, ?_⟩
    exact (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp (Tuple.sort t).injective)
  let S_simp : Set (Fin n → ℝ≥0) :=
    {s : Fin n → ℝ≥0 | (∀ i, 0 < s i) ∧ StrictMono s ∧ ∀ i, s i ≤ T}
  have hS_simp_meas : MeasurableSet S_simp := by
    have heq : S_simp =
        (⋂ i : Fin n, {s : Fin n → ℝ≥0 | 0 < s i}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {s : Fin n → ℝ≥0 | s i < s j}) ∩
        (⋂ i : Fin n, {s : Fin n → ℝ≥0 | s i ≤ T}) := by
      ext s
      simp only [S_simp, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun i j hij ↦ h2 hij⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun {i j} hij ↦ h2 i j hij, h3⟩⟩
    rw [heq]
    exact ((MeasurableSet.iInter fun i ↦
          measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)
  have hτ_int (τ : Equiv.Perm (Fin n)) :
      (∫ t, (A τ).indicator (fun t ↦ F_t (t ∘ τ)) t ∂(Measure.pi fun _ : Fin n ↦ ν₀)) =
        ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
    let e_τ := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ≥0) τ).symm
    have hmp_τ := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν₀) τ).symm
    have hind_eq : (A τ).indicator (fun t ↦ F_t (t ∘ τ)) =
        fun t ↦ S_simp.indicator F_t (e_τ t) := by
      ext t
      have hmem : t ∈ A τ ↔ e_τ t ∈ S_simp := by
        simp only [A, S_simp, mem_ofPred_eq]
        constructor
        · rintro ⟨ht1, hst⟩
          exact ⟨fun i ↦ (ht1 (τ i)).1, hst, fun i ↦ (ht1 (τ i)).2⟩
        · rintro ⟨hs1, hst, hs2⟩
          refine ⟨fun i ↦ ?_, hst⟩
          have heq_i : t i = e_τ t (τ⁻¹ i) := by
            change t i = t (τ (τ⁻¹ i))
            simp
          rw [heq_i]
          exact ⟨hs1 (τ⁻¹ i), hs2 (τ⁻¹ i)⟩
      by_cases ht : t ∈ A τ
      · rw [indicator_of_mem ht, indicator_of_mem (hmem.mp ht)]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mpr ht)]
    rw [hind_eq, hmp_τ.integral_comp' (S_simp.indicator F_t), integral_indicator hS_simp_meas]
  have hsum_ind : (fun t : Fin n → ℝ≥0 ↦
        (⋃ τ : Equiv.Perm (Fin n), A τ).indicator (fun t ↦ F_t (t ∘ Tuple.sort t)) t) =
      fun t ↦ ∑ τ : Equiv.Perm (Fin n), (A τ).indicator (fun t ↦ F_t (t ∘ τ)) t := by
    ext t
    by_cases ht : t ∈ ⋃ τ : Equiv.Perm (Fin n), A τ
    · obtain ⟨τ₀, hτ₀⟩ := mem_iUnion.mp ht
      have hsort : Tuple.sort t = τ₀ := by
        have ht_inj : Function.Injective t := fun i j hij ↦ by
          have := hτ₀.2.injective (show t (τ₀ (τ₀⁻¹ i)) = t (τ₀ (τ₀⁻¹ j)) by simpa using hij)
          exact τ₀⁻¹.injective this
        exact strictMono_comp_perm_unique
          ((Tuple.monotone_sort t).strictMono_of_injective (ht_inj.comp (Tuple.sort t).injective))
          hτ₀.2
      rw [indicator_of_mem ht, Finset.sum_eq_single τ₀]
      · rw [indicator_of_mem hτ₀, hsort]
      · intro τ _ hne
        have hnot : t ∉ A τ := fun hmem ↦ Set.disjoint_left.mp (hA_disj hne) hmem hτ₀
        rw [indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [indicator_of_notMem ht]
      symm
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      exact indicator_of_notMem (fun hmem ↦ ht (mem_iUnion.mpr ⟨τ, hmem⟩)) _
  have hterm_int (τ : Equiv.Perm (Fin n)) :
      Integrable ((A τ).indicator fun t ↦ F_t (t ∘ τ)) (Measure.pi fun _ : Fin n ↦ ν₀) := by
    have hm_piece : Measurable (fun t : Fin n → ℝ≥0 ↦ F_t (t ∘ τ)) :=
      hF_t_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i))
    refine Integrable.of_bound (hm_piece.indicator (hA_meas τ)).aestronglyMeasurable 1
      (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ A τ
    · rw [indicator_of_mem ht]; exact hF_t_bdd _
    · rw [indicator_of_notMem ht, norm_zero]; exact zero_le_one
  have hpi_fact : (∫ t : Fin n → ℝ≥0, F_t (t ∘ Tuple.sort t) ∂(Measure.pi fun _ : Fin n ↦ ν₀)) =
      (n.factorial : ℝ) * ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
    calc (∫ t : Fin n → ℝ≥0, F_t (t ∘ Tuple.sort t) ∂(Measure.pi fun _ : Fin n ↦ ν₀))
        = ∫ t, (⋃ τ : Equiv.Perm (Fin n), A τ).indicator
            (fun t ↦ F_t (t ∘ Tuple.sort t)) t ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
          refine integral_congr_ae (hae_A.mono fun t ht ↦ ?_)
          rw [indicator_of_mem ht]
      _ = ∫ t, ∑ τ : Equiv.Perm (Fin n), (A τ).indicator (fun t ↦ F_t (t ∘ τ)) t
            ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
          rw [hsum_ind]
      _ = ∑ τ : Equiv.Perm (Fin n), ∫ t, (A τ).indicator (fun t ↦ F_t (t ∘ τ)) t
            ∂(Measure.pi fun _ : Fin n ↦ ν₀) :=
          integral_finsetSum Finset.univ fun τ _ ↦ hterm_int τ
      _ = ∑ _ : Equiv.Perm (Fin n), ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
          refine Finset.sum_congr rfl fun τ _ ↦ hτ_int τ
      _ = (n.factorial : ℝ) * ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfin_Ioc : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hpi_smul : (Measure.pi fun _ : Fin n ↦ ν₀).restrict S_simp =
      ((T : ℝ≥0∞)⁻¹ ^ n) • ((Measure.pi fun _ : Fin n ↦ nnvolume).restrict S_simp) := by
    have hsub : S_simp ⊆ Set.univ.pi (fun _ : Fin n ↦ Ioc 0 T) := fun s hs i _ ↦
      ⟨hs.1 i, hs.2.2 i⟩
    dsimp only [ν₀]
    rw [pi_smul_measure (T : ℝ≥0∞)⁻¹ (nnvolume.restrict (Ioc 0 T)) n,
      Measure.restrict_smul, ← Measure.restrict_pi_pi,
      Measure.restrict_restrict hS_simp_meas, inter_eq_left.mpr hsub]
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hpi_scale : (∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ ν₀)) =
      (T : ℝ)⁻¹ ^ n * ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ nnvolume) := by
    rw [hpi_smul, integral_smul_measure]
    congr 1
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hr_eq : ((p.lam.toNNReal * T : ℝ≥0) : ℝ) = p.lam * (T : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal p.lam hp.lam_pos.le]
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [hpi_eq, hpi_fact, hpi_scale]
  calc (Real.exp (-(p.lam.toNNReal * T : ℝ≥0)) *
          ((p.lam.toNNReal * T : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ)) *
        ((n.factorial : ℝ) * ((T : ℝ)⁻¹ ^ n *
          ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ nnvolume)))
      = p.lam ^ n * Real.exp (-p.lam * ((T : ℝ) - ((0 : ℝ≥0) : ℝ))) *
          ∫ s in S_simp, F_t s ∂(Measure.pi fun _ : Fin n ↦ nnvolume) := by
        rw [hr_eq, NNReal.coe_zero, sub_zero, mul_pow, inv_pow]
        field_simp [hfact_ne, hT_ne]
    _ = iteratedTerm hp hν hγ hu₀ m T n 0 u :=
        (iteratedTerm_eq_simplex_integral hp hν hγ hu₀ hm T n zero_le u).symm

private lemma ae_stopped_reserveProcess_eq_evalConfig {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    let B : Set (ℝ≥0 × ℝ) := Ioc 0 T ×ˢ (univ : Set ℝ)
    let N_T : Ω → Measure (ℝ≥0 × ℝ) := fun ω ↦ (m.jumpMeasure ω).restrict B
    let γ_W : Ω → C(unitInterval, ℝ) := pathOnIcc T m.W
    m.P.map (fun ω ↦ (N_T ω, γ_W ω)) =
        (finitePoissonLaw (p.lam.toNNReal * T)
          (((T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))).prod ν)).prod (m.P.map γ_W) ∧
      (fun ω ↦ survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω)) =ᵐ[m.P]
        fun ω ↦ evalConfig hp hν hγ hu₀ T u (N_T ω) (γ_W ω) := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let B : Set (ℝ≥0 × ℝ) := Ioc 0 T ×ˢ (univ : Set ℝ)
  have hB : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  let N_T : Ω → Measure (ℝ≥0 × ℝ) := fun ω ↦ (m.jumpMeasure ω).restrict B
  let γ_W : Ω → C(unitInterval, ℝ) := pathOnIcc T m.W
  have hNT_meas : Measurable N_T :=
    measurable_jumpMeasure_Ioc hm.isPoissonRandomMeasure.measurable T
  have hγW_meas : Measurable γ_W := measurable_pathOnIcc_model hm T
  have hNT_comap :
      MeasurableSpace.comap N_T inferInstance ≤
        MeasurableSpace.comap m.jumpMeasure inferInstance :=
    ((measurable_measure_restrict' hB).comp (comap_measurable m.jumpMeasure)).comap_le
  have hγW_comap :
      Measurable[MeasurableSpace.comap (fun ω t ↦ m.W t ω) inferInstance] γ_W :=
    @measurable_pathOnIcc_of_eval Ω (MeasurableSpace.comap (fun ω t ↦ m.W t ω) inferInstance)
      T m.W hm.continuous_W (comap_measurable _)
  have hind : IndepFun N_T γ_W m.P :=
    indep_of_indep_of_le hm.indepFun_jumpMeasure_W hNT_comap hγW_comap.comap_le
  let ν₀ : Measure ℝ≥0 := (T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_scaled_nnvolume_Ioc hT
  let Q_T : Measure (ℝ≥0 × ℝ) := ν₀.prod ν
  let r_T : ℝ≥0 := p.lam.toNNReal * T
  have hΛ_eq : ((ENNReal.ofReal p.lam • nnvolume).prod ν).restrict B =
      (r_T : ℝ≥0∞) • Q_T := by
    have hcoe_lam : ENNReal.ofReal p.lam = (p.lam.toNNReal : ℝ≥0∞) := by
      conv_lhs => rw [← Real.coe_toNNReal p.lam hp.lam_pos.le]
      exact ENNReal.ofReal_coe_nnreal
    have hsmul : (ENNReal.ofReal p.lam • nnvolume).restrict (Ioc 0 T) =
        (r_T : ℝ≥0∞) • ν₀ := by
      dsimp only [ν₀, r_T]
      rw [Measure.restrict_smul, smul_smul, ENNReal.coe_mul, mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hT.ne') ENNReal.coe_ne_top,
        mul_one, hcoe_lam]
    dsimp only [B, Q_T]
    rw [← Measure.prod_restrict, Measure.restrict_univ, hsmul, Measure.prod_smul_left]
  have hident_NT : IdentDistrib N_T id m.P (finitePoissonLaw r_T Q_T) :=
    (hΛ_eq ▸ hm.isPoissonRandomMeasure.restrict hB).identDistrib
      (isPoissonRandomMeasure_finitePoissonLaw r_T Q_T)
  have hmap_NT : m.P.map N_T = finitePoissonLaw r_T Q_T := by
    rw [hident_NT.map_eq, Measure.map_id]
  have hmap_prod : m.P.map (fun ω ↦ (N_T ω, γ_W ω)) =
      (finitePoissonLaw r_T Q_T).prod (m.P.map γ_W) := by
    rw [← hmap_NT]
    exact (indepFun_iff_map_prod_eq_prod_map_map hNT_meas.aemeasurable
      hγW_meas.aemeasurable).mp hind
  have hae_good : ∀ᵐ ω ∂m.P, (N_T ω, γ_W ω) ∈ GoodConfigSet p T u := by
    have hswap_meas : MeasurableSet
        {q : C(unitInterval, ℝ) × Measure (ℝ≥0 × ℝ) |
          q.swap ∈ GoodConfigSet p T u} :=
      measurable_swap (measurableSet_goodConfigSet p T u)
    have hae_prod : ∀ᵐ q ∂((finitePoissonLaw r_T Q_T).prod (m.P.map γ_W)),
        q ∈ GoodConfigSet p T u := by
      rw [← Measure.prod_swap (μ := m.P.map γ_W) (ν := finitePoissonLaw r_T Q_T)]
      refine (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_goodConfigSet p T u)).mpr ?_
      change ∀ᵐ q ∂((m.P.map γ_W).prod (finitePoissonLaw r_T Q_T)),
        q.swap ∈ GoodConfigSet p T u
      rw [Measure.ae_prod_iff_ae_ae hswap_meas]
      exact .of_forall fun γ ↦ ae_goodConfigSet_finitePoissonLaw p hν hT u r_T γ
    refine (ae_map_iff (hNT_meas.prodMk hγW_meas).aemeasurable
      (measurableSet_goodConfigSet p T u)).mp ?_
    rwa [hmap_prod]
  have hsf_lam : SigmaFinite (ENNReal.ofReal p.lam • nnvolume) :=
    ⟨⟨⟨fun k : ℕ ↦ Iic (k : ℝ≥0), fun _ ↦ mem_univ _, fun k ↦ by
      rw [smul_apply, smul_eq_mul, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top,
      iUnion_eq_univ_iff.mpr fun s ↦ ⟨⌈(s : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩⟩⟩⟩
  have hfin_box : ∀ᵐ ω ∂m.P, ∀ k : ℕ, m.jumpMeasure ω (Iic (k : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞ :=
    ae_all_iff.mpr fun k ↦ hm.isPoissonRandomMeasure.ae_lt_top
      (measurableSet_Iic.prod MeasurableSet.univ) (by
        rw [Measure.prod_prod, smul_apply, smul_eq_mul, nnvolume_Iic, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  refine ⟨hmap_prod, ?_⟩
  filter_upwards [(hm.isPoissonRandomMeasure).ae_isIntegerValued, hfin_box, hae_good] with
    ω hint hbox hgood
  rw [stopped_reserveProcess_eq_restrict p m.jumpMeasure u T (hm.continuous_W ω) hint hbox]
  exact stopped_reserveProcess_eq_evalConfig_of_mem_goodConfigSet hp hν hγ hu₀ hT u
    (hm.continuous_W ω) hm.eval_zero_W hgood

private lemma stopped_reserveProcess_zero_eq {Ω : Type*} (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) {ω : Ω} (h0 : W 0 ω = 0) :
    stoppedProcess (reserveProcess p W jumpMeasure u) (ruinTime p W jumpMeasure u) 0 ω = u := by
  let τ : Ω → WithTop ℝ≥0 := fun ω' ↦ ruinTime p W jumpMeasure u ω'
  have h0_le : (0 : WithTop ℝ≥0) ≤ τ ω := bot_le
  exact (stoppedProcess_eq_of_le (u := reserveProcess p W jumpMeasure u) (τ := τ) h0_le).trans
    (reserveProcess_zero p W jumpMeasure u h0)

/-! ### 3. Main Martingale Verification Theorems (Lemma 4) -/

/-- For every finite horizon $T \ge 0$ and initial capital $u \in \mathbb{R}$,
$$\mathbb{E}[G(X^u_{T \wedge \tau^u})] = G(u).$$ -/
theorem integral_survivalCandidate_stopped_eq {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (T : ℝ≥0) (u : ℝ) :
    ∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω) ∂m.P =
      survivalCandidate p hp hν hγ hu₀ u := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · simp_rw [stopped_reserveProcess_zero_eq p m.W m.jumpMeasure u (hm.eval_zero_W _),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  let B : Set (ℝ≥0 × ℝ) := Ioc 0 T ×ˢ (univ : Set ℝ)
  let N_T : Ω → Measure (ℝ≥0 × ℝ) := fun ω ↦ (m.jumpMeasure ω).restrict B
  let γ_W : Ω → C(unitInterval, ℝ) := pathOnIcc T m.W
  have hNT_meas : Measurable N_T :=
    measurable_jumpMeasure_Ioc hm.isPoissonRandomMeasure.measurable T
  have hγW_meas : Measurable γ_W := measurable_pathOnIcc_model hm T
  let ν₀ : Measure ℝ≥0 := (T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_scaled_nnvolume_Ioc hT
  let Q_T : Measure (ℝ≥0 × ℝ) := ν₀.prod ν
  let r_T : ℝ≥0 := p.lam.toNNReal * T
  obtain ⟨hmap_prod, hae_eq_eval⟩ :=
    ae_stopped_reserveProcess_eq_evalConfig hp hν hγ hu₀ hm hT u
  have hprob_PW : IsProbabilityMeasure (m.P.map γ_W) :=
    (Measure.isProbabilityMeasure_map_iff hγW_meas.aemeasurable).mpr inferInstance
  have hec_meas : Measurable (fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
      evalConfig hp hν hγ hu₀ T u q.1 q.2) :=
    measurable_evalConfig hp hν hγ hu₀ T u
  have hec_int : Integrable (fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
      evalConfig hp hν hγ hu₀ T u q.1 q.2)
      ((finitePoissonLaw r_T Q_T).prod (m.P.map γ_W)) :=
    Integrable.of_bound hec_meas.aestronglyMeasurable 1 (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (evalConfig_nonneg hp hν hγ hu₀ T u q.1 q.2)]
      exact evalConfig_le_one hp hν hγ hu₀ T u q.1 q.2)
  let D : ℕ × (ℕ → ℝ≥0 × ℝ) → Measure (ℝ≥0 × ℝ) :=
    fun q ↦ ∑ i ∈ Finset.range q.1, Measure.dirac (q.2 i)
  have hD_meas : Measurable D :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  let Φ_outer : Measure (ℝ≥0 × ℝ) → ℝ := fun ξ ↦
    ∫ γ, evalConfig hp hν hγ hu₀ T u ξ γ ∂(m.P.map γ_W)
  have hΦ_meas : Measurable Φ_outer :=
    hec_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hΦ_int : Integrable (fun q : ℕ × (ℕ → ℝ≥0 × ℝ) ↦ Φ_outer (D q))
      ((poissonMeasure r_T).prod (Measure.infinitePi fun _ : ℕ ↦ Q_T)) :=
    Integrable.of_bound (hΦ_meas.comp hD_meas).aestronglyMeasurable 1 (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun γ ↦
        evalConfig_nonneg hp hν hγ hu₀ T u (D q) γ)]
      exact (integral_mono_of_nonneg
        (.of_forall fun γ ↦ evalConfig_nonneg hp hν hγ hu₀ T u (D q) γ)
        (integrable_const (1 : ℝ))
        (.of_forall fun γ ↦ evalConfig_le_one hp hν hγ hu₀ T u (D q) γ)).trans (by simp))
  have hLHS_tsum : (∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω) ∂m.P) =
      ∑' n : ℕ, iteratedTerm hp hν hγ hu₀ m T n 0 u := by
    calc (∫ ω, survivalCandidate p hp hν hγ hu₀
            (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
              (ruinTime p m.W m.jumpMeasure u) T ω) ∂m.P)
        = ∫ ω, evalConfig hp hν hγ hu₀ T u (N_T ω) (γ_W ω) ∂m.P :=
          integral_congr_ae hae_eq_eval
      _ = ∫ q, evalConfig hp hν hγ hu₀ T u q.1 q.2 ∂(m.P.map (fun ω ↦ (N_T ω, γ_W ω))) :=
          (integral_map_of_stronglyMeasurable (hNT_meas.prodMk hγW_meas)
            hec_meas.stronglyMeasurable).symm
      _ = ∫ q, evalConfig hp hν hγ hu₀ T u q.1 q.2
            ∂((finitePoissonLaw r_T Q_T).prod (m.P.map γ_W)) := by
          rw [hmap_prod]
      _ = ∫ ξ, Φ_outer ξ ∂(finitePoissonLaw r_T Q_T) := integral_prod _ hec_int
      _ = ∫ q, Φ_outer (D q) ∂((poissonMeasure r_T).prod (Measure.infinitePi fun _ : ℕ ↦ Q_T)) := by
          rw [finitePoissonLaw_eq_map_prod_infinitePi,
            integral_map_of_stronglyMeasurable hD_meas hΦ_meas.stronglyMeasurable]
      _ = ∫ n : ℕ, ∫ x : ℕ → ℝ≥0 × ℝ, Φ_outer (D (n, x))
            ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T) ∂poissonMeasure r_T :=
          integral_prod _ hΦ_int
      _ = ∑' n : ℕ, (Real.exp (-r_T) * (r_T : ℝ) ^ n / (n.factorial : ℝ)) *
            ∫ x : ℕ → ℝ≥0 × ℝ, Φ_outer (D (n, x)) ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T) := by
          rw [integral_poissonMeasure]
          rfl
      _ = ∑' n : ℕ, iteratedTerm hp hν hγ hu₀ m T n 0 u := by
          refine tsum_congr fun n ↦ ?_
          exact term_eq_iteratedTerm hp hν hγ hu₀ hm hT u n
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, iteratedTerm hp hν hγ hu₀ m T n 0 u)
      atTop (𝓝 (survivalCandidate p hp hν hγ hu₀ u)) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, iteratedTerm hp hν hγ hu₀ m T n 0 u) =
        fun N ↦ survivalCandidate p hp hν hγ hu₀ u -
          iteratedRemainder hp hν hγ hu₀ m T N 0 u := by
      ext N
      linarith [sum_iteratedTerm_add_iteratedRemainder_eq hp hν hγ hu₀ hm hT.le u N]
    rw [hsub]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := survivalCandidate p hp hν hγ hu₀ u)).sub
        (tendsto_iteratedRemainder_atTop hp hν hγ hu₀ hm T u)
  have hhas_sum : HasSum (fun n : ℕ ↦ iteratedTerm hp hν hγ hu₀ m T n 0 u)
      (survivalCandidate p hp hν hγ hu₀ u) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ iteratedTerm_nonneg hp hν hγ hu₀ hm hT.le u n) _).mpr hsum_lim
  rw [hLHS_tsum, hhas_sum.tsum_eq]

/-- **Section 3, Lemma 4**: for every valid reserve model `m`, $\gamma > 1$, and initial capital
$u \in \mathbb{R}$, the normalized IDE solution equals the infinite-horizon survival probability:
$$G(u) = \Phi(u) = \mathbf{P}(\tau^u = \infty).$$ -/
theorem survivalCandidate_eq_infSurvivalProb {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (u : ℝ) :
    survivalCandidate p hp hν hγ hu₀ u = infSurvivalProb p m u := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let F : ℕ → Ω → ℝ := fun N ω ↦
    survivalCandidate p hp hν hγ hu₀
      (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
        (ruinTime p m.W m.jumpMeasure u) (N : ℝ≥0) ω)
  let F_inf : Ω → ℝ := fun ω ↦
    if ruinTime p m.W m.jumpMeasure u ω = ⊤ then 1 else 0
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) m.P := by
    cases N with
    | zero =>
      have heq : F 0 = fun _ ↦ survivalCandidate p hp hν hγ hu₀ u := by
        ext ω
        dsimp only [F]
        rw [Nat.cast_zero, stopped_reserveProcess_zero_eq p m.W m.jumpMeasure u (hm.eval_zero_W ω)]
      rw [heq]
      exact aestronglyMeasurable_const
    | succ N =>
      let T : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
      have hT : 0 < T := by positivity
      obtain ⟨_, hae_eq⟩ := ae_stopped_reserveProcess_eq_evalConfig hp hν hγ hu₀ hm hT u
      have hm_eval : Measurable fun ω ↦ evalConfig hp hν hγ hu₀ T u
          ((m.jumpMeasure ω).restrict (Ioc 0 T ×ˢ (univ : Set ℝ))) (pathOnIcc T m.W ω) :=
        (measurable_evalConfig hp hν hγ hu₀ T u).comp
          ((measurable_jumpMeasure_Ioc hm.isPoissonRandomMeasure.measurable T).prodMk
            (measurable_pathOnIcc_model hm T))
      exact hm_eval.aestronglyMeasurable.congr hae_eq.symm
  have hF_bdd : ∀ N : ℕ, ∀ᵐ ω ∂m.P, ‖F N ω‖ ≤ (1 : ℝ) := fun N ↦ .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (survivalCandidate_nonneg hp hν hγ hu₀ _)]
    exact survivalCandidate_le_one hp hν hγ hu₀ _
  have hF_lim : ∀ᵐ ω ∂m.P, Tendsto (fun N : ℕ ↦ F N ω) atTop (𝓝 (F_inf ω)) :=
    (ae_tendsto_survivalCandidate_reserveProcess hp hν hm hγ hu₀ u).mono fun ω hω ↦
      hω.comp tendsto_natCast_atTop_atTop
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (.of_forall hF_meas) (.of_forall hF_bdd) (integrable_const (1 : ℝ)) hF_lim
  have hconst_lim : Tendsto (fun N : ℕ ↦ ∫ ω, F N ω ∂m.P) atTop
      (𝓝 (survivalCandidate p hp hν hγ hu₀ u)) := by
    simp_rw [show ∀ N : ℕ, ∫ ω, F N ω ∂m.P = survivalCandidate p hp hν hγ hu₀ u from fun N ↦
      integral_survivalCandidate_stopped_eq hp hν hγ hu₀ hm (N : ℝ≥0) u]
    exact tendsto_const_nhds
  have hG_eq_int : survivalCandidate p hp hν hγ hu₀ u = ∫ ω, F_inf ω ∂m.P :=
    tendsto_nhds_unique hconst_lim hdom
  let S : Set Ω := {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤}
  have hS_null : NullMeasurableSet S m.P := by
    have heq : S = {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤}ᶜ := by
      ext ω; simp only [S, mem_ofPred_eq, mem_compl_iff, not_lt, top_le_iff]
    rw [heq]
    exact (nullMeasurableSet_ruinTime_lt_top hm u).compl
  have hFinf_ae : F_inf =ᵐ[m.P] (toMeasurable m.P S).indicator (fun _ ↦ (1 : ℝ)) := by
    have hS_ind : F_inf = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      dsimp only [F_inf, S, indicator]
      split_ifs <;> simp_all
    rw [hS_ind]
    filter_upwards [hS_null.toMeasurable_ae_eq] with ω hω
    by_cases hmem : ω ∈ toMeasurable m.P S
    · have hmem' : ω ∈ S := hω.mp hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmem']
    · have hmem' : ω ∉ S := fun h ↦ hmem (hω.mpr h)
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem']
  rw [hG_eq_int, integral_congr_ae hFinf_ae,
    integral_indicator_const (1 : ℝ) (measurableSet_toMeasurable m.P S), smul_eq_mul, mul_one,
    infSurvivalProb_apply, Measure.real_def, Measure.real_def, measure_toMeasurable]

/-- **Section 3, Lemma 4**: for every valid reserve model `m`, $\gamma > 1$, and initial capital
$u \in \mathbb{R}$, $1 - G(u) = \Psi(u) = \mathbf{P}(\tau^u < \infty)$. -/
theorem one_sub_survivalCandidate_eq_infRuinProb {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (u : ℝ) :
    1 - survivalCandidate p hp hν hγ hu₀ u = infRuinProb p m u := by
  have hsum := infSurvivalProb_add_infRuinProb hν hm u
  rw [survivalCandidate_eq_infSurvivalProb hp hν hγ hu₀ hm u]
  linarith

end MartingaleVerification

end Papers.arxiv_2601_01447

end
