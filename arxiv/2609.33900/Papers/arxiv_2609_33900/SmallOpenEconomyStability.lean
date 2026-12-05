module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, Qingyin Ma, John
   Stachurski, "Monotone Mixing and Distribution Dynamics", arXiv:2609.33900,
   https://arxiv.org/abs/2609.33900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_33900.Defs
public import Papers.arxiv_2609_33900.SmallOpenEconomy

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Small Open Economy Dynamics: Mixing Failure, Borrowing Binding, and Global Stability

Formalization of Section 5.3 (`\label{s:app}`) of Takashi Kamihigashi, Qingyin Ma, and John
Stachurski, *Monotone Mixing and Distribution Dynamics* (`arXiv:2609.33900`), together with an
explicit non-degenerate Cobb–Douglas economy witness.

## Main declarations

- `Papers.«arxiv-2609.33900».policyKernel`,
  `Papers.«arxiv-2609.33900».isStochasticallyMonotoneKernel_policyKernel`: the Markov transition
  kernel `P` induced by the optimal savings policy `g` and its stochastic monotonicity.
- `Papers.«arxiv-2609.33900».not_satisfiesMMC_policyKernel`: failure of the monotone mixing
  condition at every horizon `n` and candidate straddle point `s`, because equilibrium factor
  prices `(r, W(r))` lie on a strictly decreasing curve with atomless `r`-marginal.
- `Papers.«arxiv-2609.33900».shockEta`, `Papers.«arxiv-2609.33900».kMarginal`,
  `Papers.«arxiv-2609.33900».pow_policyKernel_map_eq_prod`: product factorization
  `P^n_x = λ^x_n ⊗ η` (`\eqref{eq:prod}`) of the time-`n` state distribution into next-period
  wealth and exogenous shock/price marginals.
- `Papers.«arxiv-2609.33900».lemma_binding`: positive-probability hitting of the zero-asset
  borrowing constraint (`\label{l:binding}`) from the top state `⊤` when `g(x) < kMax` everywhere.
- `Papers.«arxiv-2609.33900».satisfiesWMMC_policyKernel`,
  `Papers.«arxiv-2609.33900».isGloballyStable_policyKernel`: verification of the weak monotone
  mixing condition and global stability of `policyKernel E` under interior asset-cap choices.
- `Papers.«arxiv-2609.33900».cobbDouglasEconomy`,
  `Papers.«arxiv-2609.33900».cobbDouglasEconomy_interior_cap`: concrete non-degenerate Cobb–Douglas
  small open economy witness satisfying `g(x) < kMax` everywhere.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2609_33900

/-! ### Optimal Policy Transition Kernel and Stochastic Monotonicity -/

section PolicyKernel

variable (E : SmallOpenEconomy)

private lemma clamp_r_mem (r : ℝ) : max E.rMin (min E.rMax r) ∈ Set.Icc E.rMin E.rMax :=
  ⟨le_max_left _ _, max_le E.hr_lt.le (min_le_left _ _)⟩

private lemma clamp_r_gt_neg_d (r : ℝ) : -E.d < max E.rMin (min E.rMax r) :=
  lt_of_lt_of_le E.hrMin (clamp_r_mem E r).1

private lemma continuous_nextState_uncurry :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ nextState E p.1 p.2.1 p.2.2) := by
  refine Continuous.subtype_mk ?_ _
  have hval : (fun p : ℝ × (ℝ × ℝ) ↦ (nextState E p.1 p.2.1 p.2.2).1) =
      (fun p : ℝ × (ℝ × ℝ) ↦
        (max 0 (min E.kMax p.1), max E.zMin (min E.zMax p.2.1),
          max E.rMin (min E.rMax p.2.2),
          wageCurve E (max E.rMin (min E.rMax p.2.2)))) := by
    ext p : 1
    exact nextState_val_eq E p.1 p.2.1 p.2.2
  rw [hval]
  have hk : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ max 0 (min E.kMax p.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hz : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ max E.zMin (min E.zMax p.2.1)) :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  have hr : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ max E.rMin (min E.rMax p.2.2)) :=
    continuous_const.max (continuous_const.min (continuous_snd.comp continuous_snd))
  have hw : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ wageCurve E (max E.rMin (min E.rMax p.2.2))) :=
    (continuousOn_wageCurve E).comp_continuous hr (fun _ ↦ clamp_r_mem E _)
  exact hk.prodMk (hz.prodMk (hr.prodMk hw))

private lemma continuous_stepMap :
    Continuous (fun p : StateSpace E × (ℝ × ℝ) ↦
      nextState E (savingsPolicy E p.1) p.2.1 p.2.2) :=
  (continuous_nextState_uncurry E).comp ((continuous_savingsPolicy E).prodMap continuous_id)

private lemma measurable_stepMap :
    Measurable (fun p : StateSpace E × (ℝ × ℝ) ↦
      nextState E (savingsPolicy E p.1) p.2.1 p.2.2) :=
  (continuous_stepMap E).measurable

private lemma measurable_stepMap_left (x : StateSpace E) :
    Measurable (fun zr : ℝ × ℝ ↦ nextState E (savingsPolicy E x) zr.1 zr.2) :=
  (continuous_nextState_snd E (savingsPolicy E x)).measurable

/-- Markov transition kernel `P` on `StateSpace E` induced by the optimal savings policy `g` and
the i.i.d. exogenous shock distribution `shockLaw`. -/
@[expose] noncomputable def policyKernel :
    ProbabilityTheory.Kernel (StateSpace E) (StateSpace E) where
  toFun x := (E.shockLaw : Measure (ℝ × ℝ)).map
    (fun zr ↦ nextState E (savingsPolicy E x) zr.1 zr.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x : StateSpace E ↦
        ((E.shockLaw : Measure (ℝ × ℝ)).map
          (fun zr ↦ nextState E (savingsPolicy E x) zr.1 zr.2)) s) =
        (fun x : StateSpace E ↦
          (E.shockLaw : Measure (ℝ × ℝ))
            {zr : ℝ × ℝ | nextState E (savingsPolicy E x) zr.1 zr.2 ∈ s}) := by
      ext x
      exact Measure.map_apply (measurable_stepMap_left E x) hs
    rw [heq]
    exact measurable_measure_prodMk_left ((measurable_stepMap E) hs)

theorem policyKernel_apply (x : StateSpace E) :
    policyKernel E x =
      (E.shockLaw : Measure (ℝ × ℝ)).map
        (fun zr ↦ nextState E (savingsPolicy E x) zr.1 zr.2) := rfl

instance instIsMarkovKernelPolicyKernel :
    ProbabilityTheory.IsMarkovKernel (policyKernel E) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [policyKernel_apply, Measure.map_apply (measurable_stepMap_left E x) MeasurableSet.univ,
    Set.preimage_univ]
  exact measure_univ

private lemma nextState_mono_fst {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (z' r' : ℝ) :
    nextState E k₁ z' r' ≤ nextState E k₂ z' r' := by
  change (nextState E k₁ z' r').1 ≤ (nextState E k₂ z' r').1
  rw [nextState_val_eq E k₁ z' r', nextState_val_eq E k₂ z' r']
  exact ⟨max_le_max_left 0 (min_le_min_left E.kMax hk), le_rfl, le_rfl, le_rfl⟩

/-- The optimal policy transition kernel `policyKernel E` is stochastically monotone on
`StateSpace E`. -/
theorem isStochasticallyMonotoneKernel_policyKernel :
    ProbabilityTheory.IsStochasticallyMonotoneKernel (policyKernel E) := by
  rw [ProbabilityTheory.isStochasticallyMonotoneKernel_iff]
  intro x₁ x₂ hxx'
  rw [ProbabilityTheory.isStochasticallyDominated_iff]
  refine ⟨by simp only [measure_univ], fun U hU_meas hU_upper ↦ ?_⟩
  rw [policyKernel_apply, policyKernel_apply,
    Measure.map_apply (measurable_stepMap_left E x₁) hU_meas,
    Measure.map_apply (measurable_stepMap_left E x₂) hU_meas]
  refine measure_mono fun zr hzr ↦ ?_
  exact hU_upper (nextState_mono_fst E (savingsPolicy_monotone E hxx') zr.1 zr.2) hzr

/-! ### Failure of the Monotone Mixing Condition -/

private lemma shockLaw_support_ae :
    ∀ᵐ zr ∂(E.shockLaw : Measure (ℝ × ℝ)),
      zr ∈ Set.Icc E.zMin E.zMax ×ˢ Set.Icc E.rMin E.rMax := by
  have hmeas : MeasurableSet (Set.Icc E.zMin E.zMax ×ˢ Set.Icc E.rMin E.rMax) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 := (prob_compl_eq_zero_iff (μ := (E.shockLaw : Measure (ℝ × ℝ))) hmeas).mpr E.hshock_supp
  rw [ae_iff]
  convert h1 using 2

private lemma shockLaw_snd_singleton_eq_zero (r₀ : ℝ) :
    (E.shockLaw : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {r₀}) = 0 := by
  have hmap : ((E.shockLaw : Measure (ℝ × ℝ)).map Prod.snd) {r₀} =
      (E.shockLaw : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {r₀}) :=
    Measure.map_apply measurable_snd (MeasurableSet.singleton r₀)
  rw [← hmap]
  exact @measure_singleton _ _ _ E.hr_noAtoms r₀

private lemma pow_policyKernel_succ_apply (m : ℕ) (x : StateSpace E) :
    (policyKernel E ^ (m + 1)) x = (policyKernel E) ∘ₘ ((policyKernel E ^ m) x) := by
  rw [Nat.add_comm m 1, pow_add, pow_one]
  exact Kernel.comp_apply (policyKernel E) (policyKernel E ^ m) x

/-- The optimal policy transition kernel `policyKernel E` fails the monotone mixing condition
(`SatisfiesMMC`) at every time horizon and candidate straddle point. -/
theorem not_satisfiesMMC_policyKernel : ¬ SatisfiesMMC (policyKernel E) := by
  rw [satisfiesMMC_iff]
  rintro ⟨n, s, hbot, htop⟩
  cases n with
  | zero =>
    have h0_bot : (policyKernel E ^ 0) ⊥ = Measure.dirac ⊥ := by
      simp [pow_zero, Kernel.one_def, Kernel.id_apply]
    have h0_top : (policyKernel E ^ 0) ⊤ = Measure.dirac ⊤ := by
      simp [pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [h0_bot, Measure.dirac_apply' _ (measurableSet_Icc_of_orderClosedTopology s ⊤)] at hbot
    rw [h0_top, Measure.dirac_apply' _ (measurableSet_Icc_of_orderClosedTopology ⊥ s)] at htop
    have hs_bot : (⊥ : StateSpace E) ∈ Set.Icc s ⊤ := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hbot
      exact lt_irrefl 0 hbot
    have hs_top : (⊤ : StateSpace E) ∈ Set.Icc ⊥ s := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at htop
      exact lt_irrefl 0 htop
    have heq : (⊥ : StateSpace E) = (⊤ : StateSpace E) :=
      le_antisymm bot_le (hs_top.2.trans hs_bot.1)
    have hk : (⊥ : StateSpace E).1.1 = (⊤ : StateSpace E).1.1 := congrArg (fun z ↦ z.1.1) heq
    change (0 : ℝ) = E.kMax at hk
    linarith [E.hkMax_pos]
  | succ m =>
    rw [pow_policyKernel_succ_apply E m ⊥,
      Measure.bind_apply (measurableSet_Icc_of_orderClosedTopology s ⊤)
        (Kernel.aemeasurable _)] at hbot
    rw [pow_policyKernel_succ_apply E m ⊤,
      Measure.bind_apply (measurableSet_Icc_of_orderClosedTopology ⊥ s)
        (Kernel.aemeasurable _)] at htop
    have hex1 : ∃ y₁ : StateSpace E, 0 < (policyKernel E y₁) (Set.Icc s ⊤) := by
      by_contra! hall
      have hzero : ∫⁻ y, (policyKernel E y) (Set.Icc s ⊤) ∂((policyKernel E ^ m) ⊥) ≤ 0 := by
        calc ∫⁻ y, (policyKernel E y) (Set.Icc s ⊤) ∂((policyKernel E ^ m) ⊥)
            ≤ ∫⁻ _, (0 : ℝ≥0∞) ∂((policyKernel E ^ m) ⊥) := lintegral_mono hall
          _ = 0 := lintegral_zero
      exact not_lt_of_ge hzero hbot
    have hex2 : ∃ y₂ : StateSpace E, 0 < (policyKernel E y₂) (Set.Icc ⊥ s) := by
      by_contra! hall
      have hzero : ∫⁻ y, (policyKernel E y) (Set.Icc ⊥ s) ∂((policyKernel E ^ m) ⊤) ≤ 0 := by
        calc ∫⁻ y, (policyKernel E y) (Set.Icc ⊥ s) ∂((policyKernel E ^ m) ⊤)
            ≤ ∫⁻ _, (0 : ℝ≥0∞) ∂((policyKernel E ^ m) ⊤) := lintegral_mono hall
          _ = 0 := lintegral_zero
      exact not_lt_of_ge hzero htop
    obtain ⟨y₁, hy₁⟩ := hex1
    obtain ⟨y₂, hy₂⟩ := hex2
    rw [policyKernel_apply, Measure.map_apply (measurable_stepMap_left E y₁)
      (measurableSet_Icc_of_orderClosedTopology s ⊤)] at hy₁
    rw [policyKernel_apply, Measure.map_apply (measurable_stepMap_left E y₂)
      (measurableSet_Icc_of_orderClosedTopology ⊥ s)] at hy₂
    have hne2 : {zr : ℝ × ℝ | nextState E (savingsPolicy E y₂) zr.1 zr.2 ∈ Set.Icc ⊥ s}.Nonempty :=
      nonempty_of_measure_ne_zero hy₂.ne'
    obtain ⟨zr₂, hzr₂⟩ := hne2
    set r₂ := max E.rMin (min E.rMax zr₂.2)
    have hval₂ := nextState_val_eq E (savingsPolicy E y₂) zr₂.1 zr₂.2
    have hr₂_le : r₂ ≤ s.1.2.2.1 := by
      have h := hzr₂.2.2.2.1
      rw [hval₂] at h
      exact h
    have hw₂_le : wageCurve E r₂ ≤ s.1.2.2.2 := by
      have h := hzr₂.2.2.2.2
      rw [hval₂] at h
      exact h
    have hw_le_s : wageCurve E s.1.2.2.1 ≤ s.1.2.2.2 :=
      ((strictAntiOn_wageCurve E).antitoneOn (clamp_r_gt_neg_d E zr₂.2)
        (lt_of_lt_of_le E.hrMin s.2.2.2.1.1) hr₂_le).trans hw₂_le
    have hsub1 : {zr : ℝ × ℝ | nextState E (savingsPolicy E y₁) zr.1 zr.2 ∈ Set.Icc s ⊤} ⊆
        {zr : ℝ × ℝ | max E.rMin (min E.rMax zr.2) = s.1.2.2.1} := by
      intro zr hzr
      set r₁ := max E.rMin (min E.rMax zr.2)
      have hval₁ := nextState_val_eq E (savingsPolicy E y₁) zr.1 zr.2
      have hr₁_ge : s.1.2.2.1 ≤ r₁ := by
        have h := hzr.1.2.2.1
        rw [hval₁] at h
        exact h
      have hw₁_ge : s.1.2.2.2 ≤ wageCurve E r₁ := by
        have h := hzr.1.2.2.2
        rw [hval₁] at h
        exact h
      have hw_ge_s : s.1.2.2.2 ≤ wageCurve E s.1.2.2.1 :=
        hw₁_ge.trans ((strictAntiOn_wageCurve E).antitoneOn
          (lt_of_lt_of_le E.hrMin s.2.2.2.1.1) (clamp_r_gt_neg_d E zr.2) hr₁_ge)
      have hw_eq : s.1.2.2.2 = wageCurve E s.1.2.2.1 := le_antisymm hw_ge_s hw_le_s
      by_contra hne_r
      have hlt_r : s.1.2.2.1 < r₁ := lt_of_le_of_ne hr₁_ge (Ne.symm hne_r)
      have hlt_w := strictAntiOn_wageCurve E
        (lt_of_lt_of_le E.hrMin s.2.2.2.1.1) (clamp_r_gt_neg_d E zr.2) hlt_r
      linarith
    have hzero1 : (E.shockLaw : Measure (ℝ × ℝ))
        {zr : ℝ × ℝ | max E.rMin (min E.rMax zr.2) = s.1.2.2.1} = 0 := by
      refine measure_mono_null ?_
        (measure_union_null (ae_iff.mp (shockLaw_support_ae E))
          (shockLaw_snd_singleton_eq_zero E s.1.2.2.1))
      intro zr hzr
      by_cases hsupp : zr ∈ Set.Icc E.zMin E.zMax ×ˢ Set.Icc E.rMin E.rMax
      · right
        change zr.2 = s.1.2.2.1
        have hcl : max E.rMin (min E.rMax zr.2) = s.1.2.2.1 := hzr
        rwa [min_eq_right hsupp.2.2, max_eq_right hsupp.2.1] at hcl
      · left
        exact hsupp
    exact hy₁.ne' (measure_mono_null hsub1 hzero1)

end PolicyKernel

/-! ### Product Factorization of Time-`n` State Distributions -/

section ProductFactorization

variable (E : SmallOpenEconomy)

/-- Common i.i.d. distribution `η` of `(z, r, W(r))` in `ℝ × ℝ × ℝ`. -/
@[expose] noncomputable def shockEta : Measure (ℝ × ℝ × ℝ) :=
  (E.shockLaw : Measure (ℝ × ℝ)).map (fun zr ↦ (zr.1, zr.2, wageCurve E zr.2))

/-- Time-`n` marginal distribution `λ^x_n` of household assets `k_n` starting from `x`. -/
@[expose] noncomputable def kMarginal (n : ℕ) (x : StateSpace E) : Measure ℝ :=
  ((policyKernel E ^ n) x).map (fun y ↦ y.1.1)

private instance instIsProbabilityMeasureKMarginal (n : ℕ) (x : StateSpace E) :
    IsProbabilityMeasure (kMarginal E n x) where
  measure_univ := by
    rw [kMarginal]
    change (Measure.map (Prod.fst ∘ Subtype.val) ((policyKernel E ^ n) x)) Set.univ = 1
    rw [Measure.map_apply
      (continuous_fst.comp continuous_subtype_val).measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ

private def shockCoords (zr : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max E.zMin (min E.zMax zr.1), max E.rMin (min E.rMax zr.2),
    wageCurve E (max E.rMin (min E.rMax zr.2)))

private lemma continuous_shockCoords : Continuous (shockCoords E) := by
  have hz : Continuous (fun zr : ℝ × ℝ ↦ max E.zMin (min E.zMax zr.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hr : Continuous (fun zr : ℝ × ℝ ↦ max E.rMin (min E.rMax zr.2)) :=
    continuous_const.max (continuous_const.min continuous_snd)
  exact hz.prodMk (hr.prodMk ((continuousOn_wageCurve E).comp_continuous hr
    (fun _ ↦ clamp_r_mem E _)))

private lemma shockEta_eq_map_shockCoords :
    shockEta E = (E.shockLaw : Measure (ℝ × ℝ)).map (shockCoords E) := by
  refine Measure.map_congr ?_
  filter_upwards [shockLaw_support_ae E] with zr hzr
  simp only [shockCoords, min_eq_right hzr.1.2, max_eq_right hzr.1.1,
    min_eq_right hzr.2.2, max_eq_right hzr.2.1]

private instance instIsProbabilityMeasureShockEta : IsProbabilityMeasure (shockEta E) where
  measure_univ := by
    rw [shockEta_eq_map_shockCoords,
      Measure.map_apply (continuous_shockCoords E).measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ

private def stateToProd (y : StateSpace E) : ℝ × (ℝ × ℝ × ℝ) :=
  (y.1.1, y.1.2)

private lemma continuous_stateToProd : Continuous (stateToProd E) :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val)

private lemma stateToProd_nextState_savingsPolicy (y : StateSpace E) (zr : ℝ × ℝ) :
    stateToProd E (nextState E (savingsPolicy E y) zr.1 zr.2) =
      (savingsPolicy E y, shockCoords E zr) := by
  have hg := savingsPolicy_mem_Icc E y
  have hg_hi : savingsPolicy E y ≤ E.kMax := hg.2.trans (min_le_left _ _)
  simp only [stateToProd, nextState_val_eq, shockCoords, min_eq_right hg_hi, max_eq_right hg.1]

private lemma policyKernel_map_stateToProd (y : StateSpace E) :
    (policyKernel E y).map (stateToProd E) =
      (Measure.dirac (savingsPolicy E y)).prod (shockEta E) := by
  have hcomp : ((policyKernel E y).map (stateToProd E)) =
      (E.shockLaw : Measure (ℝ × ℝ)).map
        (fun zr ↦ (savingsPolicy E y, shockCoords E zr)) := by
    rw [policyKernel_apply,
      Measure.map_map (continuous_stateToProd E).measurable (measurable_stepMap_left E y)]
    congr 1
    ext zr : 1
    exact stateToProd_nextState_savingsPolicy E y zr
  rw [hcomp, shockEta_eq_map_shockCoords]
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  have hmeas_pair : Measurable (fun zr : ℝ × ℝ ↦ (savingsPolicy E y, shockCoords E zr)) :=
    measurable_const.prodMk (continuous_shockCoords E).measurable
  rw [Measure.map_apply hmeas_pair (hA.prod hB),
    Measure.map_apply (continuous_shockCoords E).measurable hB,
    Measure.dirac_apply' _ hA]
  by_cases hyA : savingsPolicy E y ∈ A
  · have hpre : (fun zr : ℝ × ℝ ↦ (savingsPolicy E y, shockCoords E zr)) ⁻¹' (A ×ˢ B) =
        shockCoords E ⁻¹' B := by
      ext zr; simp [hyA]
    simp [hyA, hpre]
  · have hpre : (fun zr : ℝ × ℝ ↦ (savingsPolicy E y, shockCoords E zr)) ⁻¹' (A ×ˢ B) = ∅ := by
      ext zr; simp [hyA]
    simp [hyA, hpre]

/-- For every `n ≥ 1` and initial state `x`, the time-`n` state distribution
`(policyKernel E ^ n) x` factorizes as the product of the asset marginal `kMarginal E n x` and
the exogenous shock/price law `shockEta E`. -/
theorem pow_policyKernel_map_eq_prod {n : ℕ} (hn : 1 ≤ n) (x : StateSpace E) :
    ((policyKernel E ^ n) x).map (fun y ↦ (y.1.1, y.1.2)) =
      (kMarginal E n x).prod (shockEta E) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  set ν : Measure (StateSpace E) := (policyKernel E ^ m) x
  have hpow : (policyKernel E ^ (m + 1)) x = (policyKernel E) ∘ₘ ν :=
    pow_policyKernel_succ_apply E m x
  have hrect : ∀ (A : Set ℝ) (B : Set (ℝ × ℝ × ℝ)), MeasurableSet A → MeasurableSet B →
      (((policyKernel E ^ (m + 1)) x).map (stateToProd E)) (A ×ˢ B) =
        (kMarginal E (m + 1) x A) * (shockEta E B) := by
    intro A B hA hB
    rw [Measure.map_apply (continuous_stateToProd E).measurable (hA.prod hB), hpow,
      Measure.bind_apply ((continuous_stateToProd E).measurable (hA.prod hB))
        (Kernel.aemeasurable _)]
    have hfun : (fun y : StateSpace E ↦
        (policyKernel E y) (stateToProd E ⁻¹' (A ×ˢ B))) =
        (fun y : StateSpace E ↦
          (Measure.dirac (savingsPolicy E y) A) * (shockEta E B)) := by
      ext y
      rw [← Measure.map_apply (continuous_stateToProd E).measurable (hA.prod hB),
        policyKernel_map_stateToProd E y, Measure.prod_prod]
    have hmeas_dirac : Measurable (fun y : StateSpace E ↦ Measure.dirac (savingsPolicy E y) A) :=
      (Measure.measurable_coe hA).comp
        (Measure.measurable_dirac.comp (continuous_savingsPolicy E).measurable)
    rw [hfun, lintegral_mul_const _ hmeas_dirac]
    have hk_eq : kMarginal E (m + 1) x A =
        ∫⁻ y, Measure.dirac (savingsPolicy E y) A ∂ν := by
      have huniv : ((policyKernel E ^ (m + 1)) x).map (stateToProd E) (A ×ˢ Set.univ) =
          kMarginal E (m + 1) x A := by
        rw [Measure.map_apply (continuous_stateToProd E).measurable (hA.prod MeasurableSet.univ),
          kMarginal]
        change ((policyKernel E ^ (m + 1)) x) (stateToProd E ⁻¹' (A ×ˢ Set.univ)) =
          (Measure.map (Prod.fst ∘ Subtype.val) ((policyKernel E ^ (m + 1)) x)) A
        rw [Measure.map_apply (continuous_fst.comp continuous_subtype_val).measurable hA]
        congr 1
        ext y
        simp [stateToProd]
      rw [← huniv, Measure.map_apply (continuous_stateToProd E).measurable
        (hA.prod MeasurableSet.univ), hpow,
        Measure.bind_apply ((continuous_stateToProd E).measurable (hA.prod MeasurableSet.univ))
          (Kernel.aemeasurable _)]
      have hfun_u : (fun y : StateSpace E ↦
          (policyKernel E y) (stateToProd E ⁻¹' (A ×ˢ Set.univ))) =
          (fun y : StateSpace E ↦ Measure.dirac (savingsPolicy E y) A) := by
        ext y
        rw [← Measure.map_apply (continuous_stateToProd E).measurable (hA.prod MeasurableSet.univ),
          policyKernel_map_stateToProd E y, Measure.prod_prod, measure_univ, mul_one]
      rw [hfun_u]
    rw [hk_eq]
  change (((policyKernel E ^ (m + 1)) x).map (stateToProd E)) =
    (kMarginal E (m + 1) x).prod (shockEta E)
  symm
  exact Measure.prod_eq fun A B hA hB ↦ hrect A B hA hB

end ProductFactorization

/-! ### Borrowing Constraint Binding, Weak Monotone Mixing, and Global Stability -/

section BindingAndWMMC

variable (E : SmallOpenEconomy)

private lemma strictAntiOn_deriv_u_stab : StrictAntiOn (deriv E.u) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro c hc
    have h1 : ContDiffOn ℝ 1 (deriv E.u) (Set.Ioi 0) :=
      E.hu_contDiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact ((h1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hc)).hasDerivAt.continuousAt.continuousWithinAt
  · intro c hc
    rw [isOpen_Ioi.interior_eq] at hc
    exact E.hu_deriv2_neg c hc

private lemma deriv_u_le_of_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    deriv E.u c₂ ≤ deriv E.u c₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (strictAntiOn_deriv_u_stab E hc₁ (hc₁.trans hlt) hlt).le

private lemma continuous_deriv_u_comp_consumption :
    Continuous (fun x : StateSpace E ↦ deriv E.u (consumptionPolicy E x)) := by
  obtain ⟨cMin, hcMin_pos, hcMin_le⟩ := exists_minConsumption_pos E
  have hcont_u' : ContinuousOn (deriv E.u) (Set.Ioi 0) := by
    intro c hc
    have h1 : ContDiffOn ℝ 1 (deriv E.u) (Set.Ioi 0) :=
      E.hu_contDiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact ((h1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hc)).hasDerivAt.continuousAt.continuousWithinAt
  have hcont_c : Continuous (consumptionPolicy E) := by
    have hval : Continuous (fun x : StateSpace E ↦ x.1) := continuous_subtype_val
    have hw := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hval))
    have hz := continuous_fst.comp (continuous_snd.comp hval)
    have hr := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hval))
    have hcash : Continuous (cashOnHand E) :=
      (hw.mul hz).add ((continuous_const.add hr).mul (continuous_fst.comp hval))
    exact hcash.sub (continuous_savingsPolicy E)
  exact hcont_u'.comp_continuous hcont_c fun x ↦ lt_of_lt_of_le hcMin_pos (hcMin_le x)

/-- Starting from the maximal state `⊤`, the household hits the zero-asset borrowing constraint
`k_n = 0` with strictly positive probability at some finite horizon `n ≥ 1`. -/
theorem lemma_binding
    (hcap : ∀ x : StateSpace E, savingsPolicy E x < E.kMax) :
    ∃ (n : ℕ) (p : ℝ),
      1 ≤ n ∧ 0 < p ∧
      ENNReal.ofReal p ≤ ((policyKernel E ^ n) ⊤) {x : StateSpace E | x.1.1 = 0} := by
  let zeroK : Set (StateSpace E) := {x : StateSpace E | x.1.1 = 0}
  have hzeroK_meas : MeasurableSet zeroK :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const |>.measurableSet
  by_contra! hall
  have hzero_pos : ∀ n : ℕ, 1 ≤ n → ((policyKernel E ^ n) ⊤) zeroK = 0 := by
    intro n hn
    by_contra hne
    have hlt_top : ((policyKernel E ^ n) ⊤) zeroK < ⊤ := measure_lt_top _ _
    have hp_pos : 0 < (((policyKernel E ^ n) ⊤) zeroK).toReal :=
      ENNReal.toReal_pos hne hlt_top.ne
    have hlt := hall n (((policyKernel E ^ n) ⊤) zeroK).toReal hn hp_pos
    rw [ENNReal.ofReal_toReal hlt_top.ne] at hlt
    exact lt_irrefl _ hlt
  have hzero_all : ∀ n : ℕ, ((policyKernel E ^ n) ⊤) zeroK = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (policyKernel E ^ 0) ⊤ = Measure.dirac ⊤ := by
        simp [pow_zero, Kernel.one_def, Kernel.id_apply]
      rw [h0, Measure.dirac_apply' _ hzeroK_meas]
      have htop_not : (⊤ : StateSpace E) ∉ zeroK := by
        change E.kMax ≠ 0
        exact E.hkMax_pos.ne'
      simp [htop_not]
    · exact hzero_pos n hn
  have hae_savings_pos : ∀ t : ℕ, ∀ᵐ x ∂((policyKernel E ^ t) ⊤), 0 < savingsPolicy E x := by
    intro t
    let Z : Set (StateSpace E) := {x : StateSpace E | savingsPolicy E x = 0}
    have hZ_meas : MeasurableSet Z :=
      isClosed_eq (continuous_savingsPolicy E) continuous_const |>.measurableSet
    have hZ_zero : ((policyKernel E ^ t) ⊤) Z = 0 := by
      by_contra hne
      have hpow : (policyKernel E ^ (t + 1)) ⊤ =
          (policyKernel E) ∘ₘ ((policyKernel E ^ t) ⊤) :=
        pow_policyKernel_succ_apply E t ⊤
      have h1 : ((policyKernel E ^ (t + 1)) ⊤) zeroK =
          ∫⁻ x, (policyKernel E x) zeroK ∂((policyKernel E ^ t) ⊤) := by
        rw [hpow, Measure.bind_apply hzeroK_meas (Kernel.aemeasurable _)]
      have hge : ((policyKernel E ^ t) ⊤) Z ≤
          ∫⁻ x, (policyKernel E x) zeroK ∂((policyKernel E ^ t) ⊤) := by
        calc ((policyKernel E ^ t) ⊤) Z
            = ∫⁻ _ in Z, (1 : ℝ≥0∞) ∂((policyKernel E ^ t) ⊤) := by simp
          _ ≤ ∫⁻ x in Z, (policyKernel E x) zeroK ∂((policyKernel E ^ t) ⊤) := by
              refine setLIntegral_mono' hZ_meas fun x hx ↦ ?_
              have hx0 : savingsPolicy E x = 0 := hx
              rw [policyKernel_apply, Measure.map_apply (measurable_stepMap_left E x) hzeroK_meas]
              have huniv : {zr : ℝ × ℝ | nextState E (savingsPolicy E x) zr.1 zr.2 ∈ zeroK} =
                  Set.univ := by
                ext zr
                simp only [zeroK, Set.mem_ofPred_eq, Set.mem_univ, nextState_val_eq,
                  hx0, min_eq_right E.hkMax_pos.le, max_self]
              change (1 : ℝ≥0∞) ≤ (E.shockLaw : Measure (ℝ × ℝ))
                {zr : ℝ × ℝ | nextState E (savingsPolicy E x) zr.1 zr.2 ∈ zeroK}
              rw [huniv, measure_univ]
          _ ≤ ∫⁻ x, (policyKernel E x) zeroK ∂((policyKernel E ^ t) ⊤) :=
              setLIntegral_le_lintegral Z _
      rw [← h1, hzero_all (t + 1)] at hge
      exact hne (nonpos_iff_eq_zero.mp hge)
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hZ_zero
    exact le_antisymm (not_lt.mp hx) (savingsPolicy_mem_Icc E x).1
  obtain ⟨cMin, hcMin_pos, hcMin_le⟩ := exists_minConsumption_pos E
  set B : ℝ := deriv E.u cMin
  let f : StateSpace E → ℝ := fun x ↦ deriv E.u (consumptionPolicy E x)
  have hf_cont : Continuous f := continuous_deriv_u_comp_consumption E
  have hf_bound : ∀ x : StateSpace E, ‖f x‖ ≤ B := by
    intro x
    have hc_pos : 0 < consumptionPolicy E x := lt_of_lt_of_le hcMin_pos (hcMin_le x)
    rw [Real.norm_eq_abs, abs_of_pos (E.hu_deriv_pos _ hc_pos)]
    exact deriv_u_le_of_le E hcMin_pos (hcMin_le x)
  let M : ℕ → ℝ := fun t ↦ ∫ x, f x ∂((policyKernel E ^ t) ⊤)
  set ρ : ℝ := E.β * (1 + E.rMax)
  have hρ_nonneg : 0 ≤ ρ := by
    have hr_pos : 0 < 1 + E.rMax := by linarith [E.hd_lt_one, E.hrMin, E.hr_lt]
    exact mul_nonneg E.hβ_pos.le hr_pos.le
  have hstep : ∀ t : ℕ, M t ≤ ρ * M (t + 1) := by
    intro t
    set μt : Measure (StateSpace E) := (policyKernel E ^ t) ⊤
    have hint_f : Integrable f μt := Integrable.of_bound hf_cont.aestronglyMeasurable B
      (Filter.Eventually.of_forall hf_bound)
    let g : StateSpace E → ℝ := fun x ↦
      E.β * ∫ zr, (1 + zr.2) * f (nextState E (savingsPolicy E x) zr.1 zr.2)
        ∂(E.shockLaw : Measure (ℝ × ℝ))
    let h : StateSpace E → ℝ := fun x ↦ ρ * ∫ y, f y ∂(policyKernel E x)
    have hh_eq : ∀ x : StateSpace E, h x =
        ρ * ∫ zr, f (nextState E (savingsPolicy E x) zr.1 zr.2)
          ∂(E.shockLaw : Measure (ℝ × ℝ)) := by
      intro x
      dsimp only [h]
      rw [policyKernel_apply,
        integral_map (measurable_stepMap_left E x).aemeasurable hf_cont.aestronglyMeasurable]
    have hh_bound : ∀ x : StateSpace E, ‖h x‖ ≤ ρ * B := by
      intro x
      dsimp only [h]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ hρ_nonneg
      have hint_x : Integrable f (policyKernel E x) :=
        Integrable.of_bound hf_cont.aestronglyMeasurable B (Filter.Eventually.of_forall hf_bound)
      calc ‖∫ y, f y ∂(policyKernel E x)‖
          ≤ ∫ y, ‖f y‖ ∂(policyKernel E x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, B ∂(policyKernel E x) :=
            integral_mono hint_x.norm (integrable_const B) hf_bound
        _ = B := by simp [Measure.real, measure_univ]
    have hh_cont : Continuous h := by
      have h_int_cont : Continuous (fun x : StateSpace E ↦
          ∫ zr, f (nextState E (savingsPolicy E x) zr.1 zr.2)
            ∂(E.shockLaw : Measure (ℝ × ℝ))) := by
        refine continuous_of_dominated
          (fun x ↦
            (hf_cont.comp (continuous_nextState_snd E (savingsPolicy E x))).aestronglyMeasurable)
          (fun x ↦ Filter.Eventually.of_forall fun zr ↦ hf_bound _)
          (integrable_const B)
          (Filter.Eventually.of_forall fun zr ↦
            hf_cont.comp ((continuous_nextState_uncurry E).comp
              ((continuous_savingsPolicy E).prodMk continuous_const)))
      have heq_fn : h = fun x ↦ ρ * ∫ zr, f (nextState E (savingsPolicy E x) zr.1 zr.2)
          ∂(E.shockLaw : Measure (ℝ × ℝ)) := funext hh_eq
      rw [heq_fn]
      exact continuous_const.mul h_int_cont
    have hint_h : Integrable h μt := Integrable.of_bound hh_cont.aestronglyMeasurable (ρ * B)
      (Filter.Eventually.of_forall hh_bound)
    have hfg_ae : f =ᵐ[μt] g := by
      filter_upwards [hae_savings_pos t] with x hx_pos
      exact euler_eq_of_interior E hx_pos (hcap x)
    have hgh_pt : ∀ x : StateSpace E, g x ≤ h x := by
      intro x
      rw [hh_eq x]
      dsimp only [g, ρ]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ E.hβ_pos.le
      rw [← integral_const_mul]
      have hint_base : Integrable (fun zr : ℝ × ℝ ↦
          f (nextState E (savingsPolicy E x) zr.1 zr.2)) (E.shockLaw : Measure (ℝ × ℝ)) :=
        Integrable.of_bound
          (hf_cont.comp (continuous_nextState_snd E (savingsPolicy E x))).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun _ ↦ hf_bound _)
      have hint_lhs : Integrable (fun zr : ℝ × ℝ ↦
          (1 + zr.2) * f (nextState E (savingsPolicy E x) zr.1 zr.2))
          (E.shockLaw : Measure (ℝ × ℝ)) := by
        have hcont_lhs : Continuous (fun zr : ℝ × ℝ ↦
            (1 + zr.2) * f (nextState E (savingsPolicy E x) zr.1 zr.2)) :=
          (continuous_const.add continuous_snd).mul
            (hf_cont.comp (continuous_nextState_snd E (savingsPolicy E x)))
        refine Integrable.mono' (integrable_const ((1 + E.rMax) * B))
          hcont_lhs.aestronglyMeasurable ?_
        filter_upwards [shockLaw_support_ae E] with zr hzr
        have hr_nn : 0 ≤ 1 + zr.2 := by linarith [E.hd_lt_one, E.hrMin, hzr.2.1]
        have hrMax_nn : 0 ≤ 1 + E.rMax := by linarith [E.hd_lt_one, E.hrMin, E.hr_lt]
        have hf_nn : 0 ≤ f (nextState E (savingsPolicy E x) zr.1 zr.2) :=
          (E.hu_deriv_pos _ (lt_of_lt_of_le hcMin_pos (hcMin_le _))).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nn hf_nn)]
        exact mul_le_mul (by linarith [hzr.2.2])
          (le_of_abs_le (hf_bound _)) hf_nn hrMax_nn
      refine integral_mono_ae hint_lhs (hint_base.const_mul (1 + E.rMax)) ?_
      filter_upwards [shockLaw_support_ae E] with zr hzr
      have hf_nn : 0 ≤ f (nextState E (savingsPolicy E x) zr.1 zr.2) :=
        (E.hu_deriv_pos _ (lt_of_lt_of_le hcMin_pos (hcMin_le _))).le
      exact mul_le_mul_of_nonneg_right (by linarith [hzr.2.2]) hf_nn
    have hint_g : Integrable g μt := hint_f.congr hfg_ae
    have hbind_eq : ∫ x, h x ∂μt = ρ * M (t + 1) := by
      dsimp only [h, M]
      rw [integral_const_mul]
      congr 1
      have hint_succ : Integrable f ((policyKernel E ^ (t + 1)) ⊤) :=
        Integrable.of_bound hf_cont.aestronglyMeasurable B (Filter.Eventually.of_forall hf_bound)
      rw [pow_policyKernel_succ_apply E t ⊤, Measure.comp_eq_comp_const_apply] at hint_succ ⊢
      rw [Kernel.integral_comp hint_succ]
      simp only [Kernel.const_apply, μt]
    calc M t = ∫ x, f x ∂μt := rfl
      _ = ∫ x, g x ∂μt := integral_congr_ae hfg_ae
      _ ≤ ∫ x, h x ∂μt := integral_mono hint_g hint_h hgh_pt
      _ = ρ * M (t + 1) := hbind_eq
  have hM_le_B : ∀ n : ℕ, M n ≤ B := by
    intro n
    dsimp only [M]
    have hint_n : Integrable f ((policyKernel E ^ n) ⊤) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable B (Filter.Eventually.of_forall hf_bound)
    calc ∫ x, f x ∂((policyKernel E ^ n) ⊤)
        ≤ ∫ _, B ∂((policyKernel E ^ n) ⊤) :=
          integral_mono hint_n (integrable_const B) fun x ↦ le_of_abs_le (hf_bound x)
      _ = B := by simp [Measure.real, measure_univ]
  have hiter : ∀ n : ℕ, M 0 ≤ ρ ^ n * M n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc M 0 ≤ ρ ^ n * M n := ih
        _ ≤ ρ ^ n * (ρ * M (n + 1)) :=
            mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hρ_nonneg n)
        _ = ρ ^ (n + 1) * M (n + 1) := by dsimp only [ρ]; ring
  have hiter_B : ∀ n : ℕ, M 0 ≤ ρ ^ n * B := fun n ↦
    (hiter n).trans (mul_le_mul_of_nonneg_left (hM_le_B n) (pow_nonneg hρ_nonneg n))
  have htendsto : Filter.Tendsto (fun n : ℕ ↦ ρ ^ n * B) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg E.himpatience).mul_const B
  have hM0_le : M 0 ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htendsto hiter_B
  have hM0_pos : 0 < M 0 := by
    dsimp only [M]
    have h0 : (policyKernel E ^ 0) ⊤ = Measure.dirac ⊤ := by
      simp [pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [h0, integral_dirac]
    exact E.hu_deriv_pos _ (lt_of_lt_of_le hcMin_pos (hcMin_le ⊤))
  linarith

/-- When optimal savings never hits the asset cap `kMax`, `policyKernel E` satisfies the weak
monotone mixing condition (`SatisfiesWMMC`). -/
theorem satisfiesWMMC_policyKernel
    (hcap : ∀ x : StateSpace E, savingsPolicy E x < E.kMax) :
    SatisfiesWMMC (policyKernel E) := by
  obtain ⟨n, p, hn, hp, htop_zero⟩ := lemma_binding E hcap
  let zeroK : Set (StateSpace E) := {y : StateSpace E | y.1.1 = 0}
  let posK : Set (StateSpace E) := {y : StateSpace E | 0 < y.1.1}
  have hposK_meas : MeasurableSet posK :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val) |>.measurableSet
  have hposK_upper : IsUpperSet posK := fun _ _ hxy hx ↦ lt_of_lt_of_le hx hxy.1
  have hcompl : posKᶜ = zeroK := by
    ext y
    simp only [posK, zeroK, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ le_antisymm h y.2.1.1, fun h ↦ h.le⟩
  have hdom : ProbabilityTheory.IsStochasticallyDominated
      ((policyKernel E ^ n) ⊥) ((policyKernel E ^ n) ⊤) :=
    isStochasticallyDominated_pow_of_le (isStochasticallyMonotoneKernel_policyKernel E) n bot_le
  have hbot_zero : ENNReal.ofReal p ≤ ((policyKernel E ^ n) ⊥) zeroK := by
    have htop_c : ENNReal.ofReal p ≤ ((policyKernel E ^ n) ⊤) posKᶜ := by
      rw [hcompl]; exact htop_zero
    rw [← hcompl]
    exact htop_c.trans (hdom.measure_lowerSet_le hposK_meas.compl hposK_upper.compl)
  let embedZero : ℝ × ℝ → StateSpace E := fun zr ↦ nextState E 0 zr.1 zr.2
  have hembed_cont : Continuous embedZero := continuous_nextState_snd E 0
  let η₀ : Measure (StateSpace E) := (E.shockLaw : Measure (ℝ × ℝ)).map embedZero
  let μ' : Measure (StateSpace E) := ENNReal.ofReal p • η₀
  have hη₀_univ : η₀ Set.univ = 1 := by
    rw [Measure.map_apply hembed_cont.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have hμ'_univ : μ' Set.univ = ENNReal.ofReal p := by
    simp [μ', hη₀_univ]
  let Graph : Set (StateSpace E) := {y : StateSpace E | y.1.2.2.2 = wageCurve E y.1.2.2.1}
  have hGraph_closed : IsClosed Graph :=
    isClosed_eq
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      ((continuousOn_wageCurve E).comp_continuous
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
        fun y ↦ y.2.2.2.1)
  have hGraph_compl : ∀ x : StateSpace E, ((policyKernel E ^ n) x) Graphᶜ = 0 := by
    intro x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m, pow_policyKernel_succ_apply E m x,
      Measure.bind_apply hGraph_closed.measurableSet.compl (Kernel.aemeasurable _)]
    have hzero_y : ∀ y : StateSpace E,
        (policyKernel E y) Graphᶜ = 0 := by
      intro y
      rw [policyKernel_apply,
        Measure.map_apply (measurable_stepMap_left E y) hGraph_closed.measurableSet.compl]
      refine measure_mono_null (fun zr hzr ↦ ?_) (ae_iff.mp (shockLaw_support_ae E))
      intro hsupp
      apply hzr
      change (nextState E (savingsPolicy E y) zr.1 zr.2).1.2.2.2 =
        wageCurve E (nextState E (savingsPolicy E y) zr.1 zr.2).1.2.2.1
      rw [nextState_val_eq]
    calc ∫⁻ y, (policyKernel E y) Graphᶜ ∂((policyKernel E ^ m) x)
        = ∫⁻ _, (0 : ℝ≥0∞) ∂((policyKernel E ^ m) x) := by simp_rw [hzero_y]
      _ = 0 := lintegral_zero
  have hle_of_zeroK : ∀ x : StateSpace E,
      ENNReal.ofReal p ≤ ((policyKernel E ^ n) x) zeroK → μ' ≤ (policyKernel E ^ n) x := by
    intro x hx
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    let B : Set (ℝ × ℝ × ℝ) := (fun u : ℝ × ℝ × ℝ ↦ nextState E 0 u.1 u.2.1) ⁻¹' S
    have hB_cont : Continuous (fun u : ℝ × ℝ × ℝ ↦ nextState E 0 u.1 u.2.1) :=
      (continuous_nextState_snd E 0).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hB_meas : MeasurableSet B := hB_cont.measurable hS
    have hη₀_eq : η₀ S = shockEta E B := by
      rw [Measure.map_apply hembed_cont.measurable hS, shockEta_eq_map_shockCoords,
        Measure.map_apply (continuous_shockCoords E).measurable hB_meas]
      refine measure_congr ?_
      filter_upwards [shockLaw_support_ae E] with zr hzr
      simp [embedZero, B, shockCoords, min_eq_right hzr.1.2, max_eq_right hzr.1.1,
        min_eq_right hzr.2.2, max_eq_right hzr.2.1]
    have hsub_S : stateToProd E ⁻¹' ({0} ×ˢ B) ∩ Graph ⊆ S := by
      rintro y ⟨⟨hy0, hyB⟩, hyG⟩
      change y.1.1 = 0 at hy0
      change y.1.2.2.2 = wageCurve E y.1.2.2.1 at hyG
      have hnext_eq : nextState E 0 y.1.2.1 y.1.2.2.1 = y := by
        apply Subtype.ext
        rw [nextState_val_eq]
        simp only [min_eq_right E.hkMax_pos.le, max_self,
          min_eq_right y.2.2.1.2, max_eq_right y.2.2.1.1,
          min_eq_right y.2.2.2.1.2, max_eq_right y.2.2.2.1.1]
        ext
        · exact hy0.symm
        · rfl
        · rfl
        · exact hyG.symm
      rw [← hnext_eq]
      exact hyB
    have hk0_eq : kMarginal E n x {0} = ((policyKernel E ^ n) x) zeroK := by
      rw [kMarginal]
      change (Measure.map (Prod.fst ∘ Subtype.val) ((policyKernel E ^ n) x)) {0} =
        ((policyKernel E ^ n) x) zeroK
      rw [Measure.map_apply (continuous_fst.comp continuous_subtype_val).measurable
        (MeasurableSet.singleton 0)]
      rfl
    have hprod_eq : ((kMarginal E n x).prod (shockEta E)) ({0} ×ˢ B) =
        (((policyKernel E ^ n) x).map (stateToProd E)) ({0} ×ˢ B) := by
      have hmap_eq : ((policyKernel E ^ n) x).map (stateToProd E) =
          (kMarginal E n x).prod (shockEta E) :=
        pow_policyKernel_map_eq_prod E hn x
      rw [hmap_eq]
    have hinter_eq : ((policyKernel E ^ n) x) (stateToProd E ⁻¹' ({0} ×ˢ B)) =
        ((policyKernel E ^ n) x) (stateToProd E ⁻¹' ({0} ×ˢ B) ∩ Graph) := by
      have hsplit := measure_inter_add_sdiff (μ := (policyKernel E ^ n) x)
        (stateToProd E ⁻¹' ({0} ×ˢ B)) hGraph_closed.measurableSet
      have hdiff0 : ((policyKernel E ^ n) x) (stateToProd E ⁻¹' ({0} ×ˢ B) \ Graph) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) (hGraph_compl x)
      rw [hdiff0, add_zero] at hsplit
      exact hsplit.symm
    calc μ' S = ENNReal.ofReal p * shockEta E B := by simp [μ', hη₀_eq]
      _ ≤ kMarginal E n x {0} * shockEta E B :=
          mul_le_mul_left (hk0_eq ▸ hx) _
      _ = ((kMarginal E n x).prod (shockEta E)) ({0} ×ˢ B) :=
          (Measure.prod_prod _ _).symm
      _ = (((policyKernel E ^ n) x).map (stateToProd E)) ({0} ×ˢ B) := hprod_eq
      _ = ((policyKernel E ^ n) x) (stateToProd E ⁻¹' ({0} ×ˢ B)) :=
          Measure.map_apply (continuous_stateToProd E).measurable
            ((MeasurableSet.singleton 0).prod hB_meas)
      _ = ((policyKernel E ^ n) x) (stateToProd E ⁻¹' ({0} ×ˢ B) ∩ Graph) := hinter_eq
      _ ≤ ((policyKernel E ^ n) x) S := measure_mono hsub_S
  rw [satisfiesWMMC_iff]
  refine ⟨n, p, hp, ?_⟩
  rw [ProbabilityTheory.isPartiallyDominatedAt_iff]
  exact ⟨μ', μ', hle_of_zeroK ⊤ htop_zero, hle_of_zeroK ⊥ hbot_zero,
    hμ'_univ, hμ'_univ, ProbabilityTheory.IsStochasticallyDominated.refl μ'⟩

/-- When optimal savings never hits the asset cap `kMax`, `policyKernel E` is globally stable
on `StateSpace E`. -/
theorem isGloballyStable_policyKernel
    (hcap : ∀ x : StateSpace E, savingsPolicy E x < E.kMax) :
    IsGloballyStable (policyKernel E) := by
  obtain ⟨n, p, hwmmc⟩ := satisfiesWMMC_policyKernel E hcap
  have hmono := isStochasticallyMonotoneKernel_policyKernel E
  have hminor_eval := hwmmc.orderedAffinity_kernelEval_ge hmono
  have heval_eq : ∀ (m : ℕ) (x : StateSpace E),
      ProbabilityTheory.kernelEval (policyKernel E ^ m) x =
        ⟨(policyKernel E ^ m) x, inferInstance⟩ := fun m x ↦
    Subtype.ext (ProbabilityTheory.coe_kernelEval (policyKernel E ^ m) x)
  have hminor : ∀ x x' : StateSpace E,
      p ≤ ProbabilityTheory.orderedAffinity
        ⟨(policyKernel E ^ n) x, inferInstance⟩
        ⟨(policyKernel E ^ n) x', inferInstance⟩ := fun x x' ↦ by
    simpa only [heval_eq n x, heval_eq n x'] using hminor_eval x x'
  obtain ⟨μStar, ⟨hinv, hrate⟩, huniq⟩ :=
    ProbabilityTheory.existsUnique_invariant_of_orderedAffinity_pos hmono hwmmc.pos hminor
  have hn_ne : n ≠ 0 := by
    rintro rfl
    have h0 := hminor_eval ⊤ ⊥
    have htop : ProbabilityTheory.kernelEval (policyKernel E ^ 0) ⊤ =
        MeasureTheory.diracProba ⊤ := kernelEval_pow_zero (policyKernel E) ⊤
    have hbot : ProbabilityTheory.kernelEval (policyKernel E ^ 0) ⊥ =
        MeasureTheory.diracProba ⊥ := kernelEval_pow_zero (policyKernel E) ⊥
    rw [htop, hbot] at h0
    let posK : Set (StateSpace E) := {y : StateSpace E | 0 < y.1.1}
    have hposK_meas : MeasurableSet posK :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val) |>.measurableSet
    have hposK_upper : IsUpperSet posK := fun _ _ hxy hx ↦ lt_of_lt_of_le hx hxy.1
    have hbd := ProbabilityTheory.orderedAffinity_le_one_sub_measureReal_upperSet
      (MeasureTheory.diracProba (⊤ : StateSpace E))
      (MeasureTheory.diracProba (⊥ : StateSpace E)) hposK_meas hposK_upper
    have hbot_not : (⊥ : StateSpace E) ∉ posK := by
      change ¬ ((0 : ℝ) < 0)
      exact lt_irrefl 0
    have htop_mem : (⊤ : StateSpace E) ∈ posK := E.hkMax_pos
    have hreal_bot :
        (MeasureTheory.diracProba (⊥ : StateSpace E) : Measure (StateSpace E)).real posK = 0 := by
      simp [MeasureTheory.diracProba, measureReal_def, Measure.dirac_apply' _ hposK_meas, hbot_not]
    have hreal_top :
        (MeasureTheory.diracProba (⊤ : StateSpace E) : Measure (StateSpace E)).real posK = 1 := by
      simp [MeasureTheory.diracProba, measureReal_def, Measure.dirac_apply' _ hposK_meas, htop_mem]
    rw [hreal_bot, hreal_top] at hbd
    linarith [hwmmc.pos]
  have h1mp_nn : 0 ≤ 1 - p := by linarith [hwmmc.le_one]
  have h1mp_lt1 : 1 - p < 1 := by linarith [hwmmc.pos]
  have hpush_eq : ∀ (m : ℕ) (μ : MeasureTheory.ProbabilityMeasure (StateSpace E)),
      ProbabilityTheory.kernelPushforward (policyKernel E ^ m) μ =
        ⟨((policyKernel E ^ m : ProbabilityTheory.Kernel (StateSpace E) (StateSpace E)) ∘ₘ
          (μ : Measure (StateSpace E))), inferInstance⟩ := fun m μ ↦
    Subtype.ext (ProbabilityTheory.coe_kernelPushforward (policyKernel E ^ m) μ)
  rw [isGloballyStable_iff_tendsto_totalOrderedVariation]
  refine ⟨μStar, ⟨hinv, fun μ ↦ ?_⟩, fun μ' ⟨hinv', _⟩ ↦ huniq μ' ⟨hinv', fun μ t ↦ ?_⟩⟩
  · have htend : Filter.Tendsto
        (fun t : ℕ ↦ (1 - p) ^ (t / n) * ProbabilityTheory.totalOrderedVariation μ μStar)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h1mp_nn h1mp_lt1).comp
          (Nat.tendsto_div_const_atTop hn_ne)).mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun t ↦ ProbabilityTheory.totalOrderedVariation_nonneg _ _) (fun t ↦ ?_)
    rw [hpush_eq t μ]
    exact hrate μ t
  · have hfix : ProbabilityTheory.kernelPushforward (policyKernel E ^ t) μ' = μ' :=
      hinv'.kernelPushforward_pow_eq t
    have hfix' : (⟨((policyKernel E ^ t : ProbabilityTheory.Kernel (StateSpace E) (StateSpace E)) ∘ₘ
        (μ' : Measure (StateSpace E))), inferInstance⟩ :
        MeasureTheory.ProbabilityMeasure (StateSpace E)) = μ' :=
      (hpush_eq t μ').symm.trans hfix
    have hstep_t := ProbabilityTheory.totalOrderedVariation_pow_comp_le_div hmono hminor μ μ' t
    rw [hfix'] at hstep_t
    exact hstep_t

end BindingAndWMMC

/-! ### Concrete Non-Degenerate Cobb–Douglas Economy Witness -/

section CobbDouglasWitness

private def sqrtTwo (x : ℝ) : ℝ := 2 * Real.sqrt x

private lemma sqrtTwo_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt sqrtTwo ((Real.sqrt x)⁻¹) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').const_mul 2
  refine h.congr_deriv ?_
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp

private lemma sqrtTwo_deriv {x : ℝ} (hx : 0 < x) :
    deriv sqrtTwo x = (Real.sqrt x)⁻¹ :=
  (sqrtTwo_hasDerivAt hx).deriv

private lemma sqrtTwo_deriv2_neg {x : ℝ} (hx : 0 < x) :
    deriv (deriv sqrtTwo) x < 0 := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.sqrt y)⁻¹)
      (-(1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2) x :=
    (Real.hasDerivAt_sqrt hx.ne').inv hs_pos.ne'
  have hev : deriv sqrtTwo =ᶠ[nhds x] fun y : ℝ ↦ (Real.sqrt y)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact sqrtTwo_deriv hy
  rw [(hinv.congr_of_eventuallyEq hev).deriv]
  have hpos : 0 < (1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2 := by positivity
  linarith [show -(1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2 =
    -((1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2) by ring]

private lemma sqrtTwo_contDiffOn : ContDiffOn ℝ 2 sqrtTwo (Set.Ioi 0) :=
  fun _ hx ↦
    (ContDiffAt.mul contDiffAt_const (Real.contDiffAt_sqrt (ne_of_gt hx))).contDiffWithinAt

private lemma sqrtTwo_strictConcaveOn : StrictConcaveOn ℝ (Set.Ioi 0) sqrtTwo := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) sqrtTwo_contDiffOn.continuousOn ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  exact sqrtTwo_deriv2_neg hx

private lemma sqrtTwo_inada_zero :
    Filter.Tendsto (deriv sqrtTwo) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hev : (fun x : ℝ ↦ (Real.sqrt x)⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] deriv sqrtTwo := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (sqrtTwo_deriv hx).symm
  have hsqrt : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ hx ↦ Real.sqrt_pos.mpr hx⟩
    have hcont0 : Filter.Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto
    rw [Real.sqrt_zero] at hcont0
    exact hcont0.mono_left nhdsWithin_le_nhds
  exact (tendsto_inv_nhdsGT_zero.comp hsqrt).congr' hev

private lemma sqrtTwo_inada_top :
    Filter.Tendsto (deriv sqrtTwo) Filter.atTop (nhds 0) := by
  have hev : (fun x : ℝ ↦ (Real.sqrt x)⁻¹) =ᶠ[Filter.atTop] deriv sqrtTwo := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (sqrtTwo_deriv hx).symm
  exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' hev

private def cdBox : Set (ℝ × ℝ) :=
  Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 / 4 : ℝ) (-1 / 8)

private noncomputable def cdMeasure : Measure (ℝ × ℝ) :=
  ENNReal.ofReal 8 • volume.restrict cdBox

private lemma volume_cdBox : volume cdBox = ENNReal.ofReal (1 / 8) := by
  rw [cdBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (-1 / 8 : ℝ) - (-1 / 4) = 1 / 8 := by norm_num
  rw [h1, h2, ENNReal.ofReal_one, one_mul]

private instance instIsProbabilityMeasureCdMeasure : IsProbabilityMeasure cdMeasure where
  measure_univ := by
    rw [cdMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, volume_cdBox, smul_eq_mul,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num

private lemma cdMeasure_nullSingleton :
    MeasureTheory.NullSingletonClass (cdMeasure.map Prod.snd) := by
  refine ⟨fun r ↦ ?_⟩
  rw [Measure.map_apply measurable_snd (MeasurableSet.singleton r), cdMeasure,
    smul_apply, Measure.restrict_apply (measurable_snd (MeasurableSet.singleton r)),
    smul_eq_mul]
  have hsub : Prod.snd ⁻¹' {r} ∩ cdBox ⊆ (Set.univ : Set ℝ) ×ˢ {r} := by
    rintro ⟨z, r'⟩ ⟨hr', _⟩
    exact ⟨Set.mem_univ z, hr'⟩
  have hvol0 : volume ((Set.univ : Set ℝ) ×ˢ ({r} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [measure_mono_null hsub hvol0, mul_zero]

/-- Concrete non-degenerate Cobb–Douglas small open economy with `f(k) = 2√k`, `u(c) = 2√c`,
`d = 1/2`, `β = 1/2`, `kMax = 100`, and uniform i.i.d. shocks on `[1, 2] × [-1/4, -1/8]`. -/
noncomputable def cobbDouglasEconomy : SmallOpenEconomy where
  d := 1 / 2
  rMin := -1 / 4
  rMax := -1 / 8
  zMin := 1
  zMax := 2
  β := 1 / 2
  kMax := 100
  hd_pos := by norm_num
  hd_lt_one := by norm_num
  hrMin := by norm_num
  hr_lt := by norm_num
  hzMin_pos := by norm_num
  hz_lt := by norm_num
  hβ_pos := by norm_num
  hβ_lt_one := by norm_num
  himpatience := by norm_num
  hkMax_pos := by norm_num
  f := sqrtTwo
  hf_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hf0_nonneg := by simp [sqrtTwo]
  hf_strictMono := fun _ hx _ _ hxy ↦
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy) (by norm_num)
  hf_strictConcave := sqrtTwo_strictConcaveOn
  hf_contDiff := sqrtTwo_contDiffOn
  hf_deriv_pos := fun k hk ↦ by
    rw [sqrtTwo_deriv hk]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hk)
  hf_deriv2_neg := fun _ hk ↦ sqrtTwo_deriv2_neg hk
  hf_inada_zero := sqrtTwo_inada_zero
  hf_inada_top := sqrtTwo_inada_top
  u := sqrtTwo
  hu_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hu_strictMono := fun _ hx _ _ hxy ↦
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy) (by norm_num)
  hu_strictConcave := sqrtTwo_strictConcaveOn
  hu_contDiff := sqrtTwo_contDiffOn
  hu_deriv_pos := fun c hc ↦ by
    rw [sqrtTwo_deriv hc]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hc)
  hu_deriv2_neg := fun _ hc ↦ sqrtTwo_deriv2_neg hc
  hu_inada_zero := sqrtTwo_inada_zero
  hu_inada_top := sqrtTwo_inada_top
  shockLaw := ⟨cdMeasure, instIsProbabilityMeasureCdMeasure⟩
  hshock_supp := by
    change cdMeasure cdBox = 1
    rw [cdMeasure, smul_apply, cdBox,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      Set.inter_self, ← cdBox, volume_cdBox, smul_eq_mul,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  hr_noAtoms := cdMeasure_nullSingleton

private lemma wMax_cobbDouglasEconomy : wMax cobbDouglasEconomy = 4 := by
  have h16 : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [h16, Real.sqrt_sq (by norm_num)]
  have hderiv16 : deriv cobbDouglasEconomy.f 16 =
      cobbDouglasEconomy.rMin + cobbDouglasEconomy.d := by
    change deriv sqrtTwo 16 = (-1 / 4 : ℝ) + 1 / 2
    rw [sqrtTwo_deriv (by norm_num), hsqrt16]
    norm_num
  have hkint : capitalIntensity cobbDouglasEconomy cobbDouglasEconomy.rMin = 16 :=
    capitalIntensity_eq_of_deriv_eq cobbDouglasEconomy cobbDouglasEconomy.hrMin
      (by norm_num) hderiv16
  change cobbDouglasEconomy.f (capitalIntensity cobbDouglasEconomy cobbDouglasEconomy.rMin) -
      capitalIntensity cobbDouglasEconomy cobbDouglasEconomy.rMin *
        (cobbDouglasEconomy.rMin + cobbDouglasEconomy.d) = 4
  rw [hkint]
  change sqrtTwo 16 - 16 * ((-1 / 4 : ℝ) + 1 / 2) = 4
  dsimp only [sqrtTwo]
  rw [hsqrt16]
  norm_num

/-- Every state in `cobbDouglasEconomy` induces an optimal savings choice strictly below the
asset cap `kMax = 100`. -/
theorem cobbDouglasEconomy_interior_cap (x : StateSpace cobbDouglasEconomy) :
    savingsPolicy cobbDouglasEconomy x < cobbDouglasEconomy.kMax := by
  have hk_le : x.1.1 ≤ 100 := x.2.1.2
  have hk_nn : 0 ≤ x.1.1 := x.2.1.1
  have hz_le : x.1.2.1 ≤ 2 := x.2.2.1.2
  have hz_nn : 0 ≤ x.1.2.1 := by
    have hz1 : cobbDouglasEconomy.zMin ≤ x.1.2.1 := x.2.2.1.1
    change (1 : ℝ) ≤ x.1.2.1 at hz1
    linarith
  have hr_le : x.1.2.2.1 ≤ -1 / 8 := x.2.2.2.1.2
  have hw_le : x.1.2.2.2 ≤ 4 := wMax_cobbDouglasEconomy ▸ x.2.2.2.2.2
  have hw_nn : 0 ≤ x.1.2.2.2 := (wMin_pos cobbDouglasEconomy).le.trans x.2.2.2.2.1
  have hcash : cashOnHand cobbDouglasEconomy x ≤ 95.5 := by
    change x.1.2.2.2 * x.1.2.1 + (1 + x.1.2.2.1) * x.1.1 ≤ 95.5
    have h1 : x.1.2.2.2 * x.1.2.1 ≤ 4 * 2 :=
      mul_le_mul hw_le hz_le hz_nn (by norm_num)
    have h2 : (1 + x.1.2.2.1) * x.1.1 ≤ (7 / 8 : ℝ) * 100 :=
      mul_le_mul (by linarith) hk_le hk_nn (by norm_num)
    linarith
  have hg_le : savingsPolicy cobbDouglasEconomy x ≤ cashOnHand cobbDouglasEconomy x :=
    (savingsPolicy_mem_Icc cobbDouglasEconomy x).2.trans (min_le_right _ _)
  change savingsPolicy cobbDouglasEconomy x < 100
  linarith

/-- The Cobb–Douglas economy transition kernel fails the monotone mixing condition. -/
theorem cobbDouglasEconomy_not_satisfiesMMC :
    ¬ SatisfiesMMC (policyKernel cobbDouglasEconomy) :=
  not_satisfiesMMC_policyKernel cobbDouglasEconomy

/-- The Cobb–Douglas economy transition kernel satisfies the weak monotone mixing condition. -/
theorem cobbDouglasEconomy_satisfiesWMMC :
    SatisfiesWMMC (policyKernel cobbDouglasEconomy) :=
  satisfiesWMMC_policyKernel cobbDouglasEconomy cobbDouglasEconomy_interior_cap

/-- The Cobb–Douglas economy transition kernel is globally stable. -/
theorem cobbDouglasEconomy_isGloballyStable :
    IsGloballyStable (policyKernel cobbDouglasEconomy) :=
  isGloballyStable_policyKernel cobbDouglasEconomy cobbDouglasEconomy_interior_cap

end CobbDouglasWitness

end Papers.arxiv_2609_33900
