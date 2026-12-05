module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MaskedStates
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flow-Cancelled Momentum Lift for VGB Masked Diffusion Chains

General flow-cancelled momentum lift `flowCancelledKernel` on `LiftedState n V`, categorical
weight implementation, Markov property (`prop:flow_cancelled_markov`,
`prop:generic_mdm_momentum_markov`), equal-split stationary measure `liftedMeasure`, and
projected leaf-conditioned law (`thm:flow_cancelled_stationary`,
`thm:bg_aoar_momentum_stationarity`, `thm:generic_mdm_momentum_stationarity`).

## Source correspondence

From `arXiv:2606.28301v1`:
- `main/main_results.tex`: `\label{def:main_flow_cancelled_momentum}`.
- `appendix/momentum_balanced_aoar_vgb.tex`: `\label{def:flow_cancelled_momentum_kernel}`,
  `\label{rem:flow_cancelled_categorical_implementation}`, `\label{prop:flow_cancelled_markov}`,
  `\label{thm:flow_cancelled_stationary}`, `\label{def:bg_aoar_momentum_kernel}`,
  `\label{thm:bg_aoar_momentum_stationarity}`.
- `appendix/balanced_parallel_mdms.tex`: `\label{def:generic_mdm_flow_cancelled_kernel}`,
  `\label{prop:generic_mdm_momentum_markov}`, `\label{thm:generic_mdm_momentum_stationarity}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### Lifted State Space and Directional Masses -/

/-- Lifted state space `Z̃ = Z × {↓, ↑}` augmenting a masked configuration with momentum. -/
abbrev LiftedState (n : ℕ) (V : Type*) : Type _ := MaskedState n V × MomentumDir

section DirectionalMasses

variable {n : ℕ} {V : Type*} [Fintype V] [MeasurableSpace (MaskedState n V)]

/-- Forward directional mass `p_↓(z) = ∑_{c : depth z < depth c} K(z, {c})`. -/
noncomputable def fwdMass (K : Kernel (MaskedState n V) (MaskedState n V))
    (z : MaskedState n V) : ℝ :=
  ∑ c : MaskedState n V with depth z < depth c, (K z).real {c}

theorem fwdMass_def (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    fwdMass K z = ∑ c : MaskedState n V with depth z < depth c, (K z).real {c} := by rfl

theorem fwdMass_nonneg (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    0 ≤ fwdMass K z := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

theorem fwdMass_eq_zero_of_isLeaf (K : Kernel (MaskedState n V) (MaskedState n V))
    {z : MaskedState n V} (hz : isLeaf z) : fwdMass K z = 0 := by
  rw [fwdMass_def]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  have := (Finset.mem_filter.mp hc).2; have := depth_eq_iff_isLeaf.mpr hz; have := depth_le c
  omega

/-- Backward directional mass `p_↑(z) = ∑_{q : depth q < depth z} K(z, {q})`. -/
noncomputable def bwdMass (K : Kernel (MaskedState n V) (MaskedState n V))
    (z : MaskedState n V) : ℝ :=
  ∑ q : MaskedState n V with depth q < depth z, (K z).real {q}

theorem bwdMass_def (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    bwdMass K z = ∑ q : MaskedState n V with depth q < depth z, (K z).real {q} := by rfl

theorem bwdMass_nonneg (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    0 ≤ bwdMass K z := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

@[simp] theorem bwdMass_rootState (K : Kernel (MaskedState n V) (MaskedState n V)) :
    bwdMass K (rootState n V) = 0 := by
  rw [bwdMass_def]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  have h1 := (Finset.mem_filter.mp hq).2; rw [depth_rootState] at h1; omega

/-- Minimum directional mass `m(z) = min(p_↓(z), p_↑(z))`. -/
noncomputable def minDirMass (K : Kernel (MaskedState n V) (MaskedState n V))
    (z : MaskedState n V) : ℝ := min (fwdMass K z) (bwdMass K z)

theorem minDirMass_def (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    minDirMass K z = min (fwdMass K z) (bwdMass K z) := by rfl

theorem minDirMass_nonneg (K : Kernel (MaskedState n V) (MaskedState n V)) (z : MaskedState n V) :
    0 ≤ minDirMass K z := le_min (fwdMass_nonneg K z) (bwdMass_nonneg K z)

theorem minDirMass_le_fwdMass (K : Kernel (MaskedState n V) (MaskedState n V))
    (z : MaskedState n V) : minDirMass K z ≤ fwdMass K z := min_le_left _ _

theorem minDirMass_le_bwdMass (K : Kernel (MaskedState n V) (MaskedState n V))
    (z : MaskedState n V) : minDirMass K z ≤ bwdMass K z := min_le_right _ _

@[simp] theorem minDirMass_rootState (K : Kernel (MaskedState n V) (MaskedState n V)) :
    minDirMass K (rootState n V) = 0 := by
  rw [minDirMass_def, bwdMass_rootState]; exact min_eq_right (fwdMass_nonneg K _)

theorem minDirMass_of_isLeaf (K : Kernel (MaskedState n V) (MaskedState n V))
    {z : MaskedState n V} (hz : isLeaf z) : minDirMass K z = 0 := by
  rw [minDirMass_def, fwdMass_eq_zero_of_isLeaf K hz]; exact min_eq_left (bwdMass_nonneg K _)

theorem fwdMass_add_bwdMass_eq_one [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K] {z : MaskedState n V}
    (hz : ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z) :
    fwdMass K z + bwdMass K z = 1 := by
  have huniv : (∑ u : MaskedState n V, K z {u}) = 1 := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun u _ ↦ measurableSet_singleton u)]
    have hset : (⋃ u ∈ (Finset.univ : Finset (MaskedState n V)),
        ({u} : Set (MaskedState n V))) = Set.univ := by ext u; simp
    rw [hset, measure_univ]
  have hunivR : ∑ u : MaskedState n V, (K z).real {u} = 1 := by
    have hto := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hto
    simpa [Measure.real_def] using hto
  rw [fwdMass_def, bwdMass_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← hunivR]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h1 : depth z < depth u
  · have h2 : ¬ depth u < depth z := by omega
    simp [h1, h2]
  · by_cases h2 : depth u < depth z
    · simp [h1, h2]
    · have h0 : (K z).real {u} = 0 := by
        by_contra hne
        rcases hz u (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)) with hlt | hgt
        · exact h1 hlt
        · exact h2 hgt
      simp [h1, h2, h0]

theorem fwdMass_add_bwdMass_eq_zero_or_one [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (z : MaskedState n V) : fwdMass K z + bwdMass K z = 0 ∨ fwdMass K z + bwdMass K z = 1 :=
  (hstep z).imp id (fwdMass_add_bwdMass_eq_one K)

end DirectionalMasses

/-! ### Flow-Cancelled Momentum Kernel and Row Evaluations -/

section FlowCancelledKernelDef

variable {n : ℕ} {V : Type*} [Fintype V] [MeasurableSpace (MaskedState n V)]

/-- Row measure of the flow-cancelled momentum lift of `K` with cancellation strength `chi`.
Safely totalizes to `Measure.dirac p` whenever `fwdMass K z + bwdMass K z = 0` or `chi ∉ [0, 1]`.
-/
noncomputable def flowCancelledRow (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ)
    (p : LiftedState n V) : Measure (LiftedState n V) :=
  let z := p.1
  if fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi then Measure.dirac (z, p.2)
  else match p.2 with
    | .down => (∑ c : MaskedState n V with depth z < depth c,
        ENNReal.ofReal ((K z).real {c}) • Measure.dirac (c, MomentumDir.down)) +
      ENNReal.ofReal (bwdMass K z - chi * minDirMass K z) • Measure.dirac (z, MomentumDir.up) +
      ENNReal.ofReal (chi * minDirMass K z) • Measure.dirac (z, MomentumDir.down)
    | .up => (∑ q : MaskedState n V with depth q < depth z,
        ENNReal.ofReal ((K z).real {q}) • Measure.dirac (q, MomentumDir.up)) +
      ENNReal.ofReal (fwdMass K z - chi * minDirMass K z) • Measure.dirac (z, MomentumDir.down) +
      ENNReal.ofReal (chi * minDirMass K z) • Measure.dirac (z, MomentumDir.up)

theorem flowCancelledRow_def (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ)
    (p : LiftedState n V) :
    flowCancelledRow K chi p =
      let z := p.1
      if fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi then Measure.dirac (z, p.2)
      else match p.2 with
        | .down => (∑ c : MaskedState n V with depth z < depth c,
            ENNReal.ofReal ((K z).real {c}) • Measure.dirac (c, MomentumDir.down)) +
          ENNReal.ofReal (bwdMass K z - chi * minDirMass K z) •
            Measure.dirac (z, MomentumDir.up) +
          ENNReal.ofReal (chi * minDirMass K z) • Measure.dirac (z, MomentumDir.down)
        | .up => (∑ q : MaskedState n V with depth q < depth z,
            ENNReal.ofReal ((K z).real {q}) • Measure.dirac (q, MomentumDir.up)) +
          ENNReal.ofReal (fwdMass K z - chi * minDirMass K z) •
            Measure.dirac (z, MomentumDir.down) +
          ENNReal.ofReal (chi * minDirMass K z) • Measure.dirac (z, MomentumDir.up) := by rfl

/-- Flow-cancelled momentum lift `K̃^{fc, χ}` on `MaskedState n V × MomentumDir`. -/
noncomputable def flowCancelledKernel [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) :
    Kernel (LiftedState n V) (LiftedState n V) :=
  Kernel.ofFunOfCountable (flowCancelledRow K chi)

theorem flowCancelledKernel_def [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) :
    flowCancelledKernel K chi = Kernel.ofFunOfCountable (flowCancelledRow K chi) := by rfl

theorem flowCancelledKernel_apply [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) (p : LiftedState n V) :
    flowCancelledKernel K chi p = flowCancelledRow K chi p := by rfl

theorem flowCancelledKernel_apply_of_inactive [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} {z : MaskedState n V}
    (d : MomentumDir) (h : fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi) :
    flowCancelledKernel K chi (z, d) = Measure.dirac (z, d) := by
  rw [flowCancelledKernel_apply, flowCancelledRow_def]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

omit [Fintype V] in
private lemma dirac_pair_self [MeasurableSingletonClass (MaskedState n V)]
    (a : MaskedState n V) (d : MomentumDir) : Measure.dirac (a, d) {(a, d)} = 1 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]

omit [Fintype V] in
lemma dirac_pair_of_ne [MeasurableSingletonClass (MaskedState n V)]
    {a b : MaskedState n V} {d₁ d₂ : MomentumDir} (h : (a, d₁) ≠ (b, d₂)) :
    Measure.dirac (a, d₁) {(b, d₂)} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem fun hm ↦ h hm]

omit [Fintype V] in
lemma dirac_pair_of_ne_dir [MeasurableSingletonClass (MaskedState n V)]
    {a b : MaskedState n V} {d₁ d₂ : MomentumDir} (h : d₁ ≠ d₂) :
    Measure.dirac (a, d₁) {(b, d₂)} = 0 := dirac_pair_of_ne fun heq ↦ h (Prod.ext_iff.mp heq).2

omit [Fintype V] in
lemma dirac_pair_of_ne_fst [MeasurableSingletonClass (MaskedState n V)]
    {a b : MaskedState n V} {d₁ d₂ : MomentumDir} (h : a ≠ b) :
    Measure.dirac (a, d₁) {(b, d₂)} = 0 := dirac_pair_of_ne fun heq ↦ h (Prod.ext_iff.mp heq).1

omit [Fintype V] in
private lemma dirac_pair_real_self [MeasurableSingletonClass (MaskedState n V)]
    (a : MaskedState n V) (d : MomentumDir) : (Measure.dirac (a, d)).real {(a, d)} = 1 := by
  rw [Measure.real_def, dirac_pair_self, ENNReal.toReal_one]

omit [Fintype V] in
private lemma dirac_pair_real_of_ne [MeasurableSingletonClass (MaskedState n V)]
    {a b : MaskedState n V} {d₁ d₂ : MomentumDir} (h : (a, d₁) ≠ (b, d₂)) :
    (Measure.dirac (a, d₁)).real {(b, d₂)} = 0 := by
  rw [Measure.real_def, dirac_pair_of_ne h, ENNReal.toReal_zero]

private lemma sum_smul_dirac_pair_of_mem [MeasurableSingletonClass (MaskedState n V)]
    (d₀ : MomentumDir) (P : MaskedState n V → Prop) [DecidablePred P]
    (f : MaskedState n V → ℝ≥0∞) {u : MaskedState n V} (hu : P u) :
    (∑ c : MaskedState n V with P c, f c • Measure.dirac (c, d₀)) {(u, d₀)} = f u := by
  rw [sum_apply]
  refine (Finset.sum_eq_single u (fun c _ hne ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)))).trans ?_
  · rw [smul_apply, smul_eq_mul, dirac_pair_of_ne_fst hne, mul_zero]
  · rw [smul_apply, smul_eq_mul, dirac_pair_self, mul_one]

private lemma sum_smul_dirac_pair_eq_zero [MeasurableSingletonClass (MaskedState n V)]
    (d₀ : MomentumDir) (P : MaskedState n V → Prop) [DecidablePred P]
    (f : MaskedState n V → ℝ≥0∞) {u : MaskedState n V} {d' : MomentumDir}
    (h : ¬ P u ∨ d' ≠ d₀) :
    (∑ c : MaskedState n V with P c, f c • Measure.dirac (c, d₀)) {(u, d')} = 0 := by
  rw [sum_apply]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hne : (c, d₀) ≠ (u, d') := fun heq ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact h.elim (fun hPu ↦ hPu (Finset.mem_filter.mp hc).2) (fun hd ↦ hd rfl)
  rw [smul_apply, smul_eq_mul, dirac_pair_of_ne hne, mul_zero]

private lemma active_cond (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ}
    {z : MaskedState n V} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hz : fwdMass K z + bwdMass K z ≠ 0) :
    ¬ (fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi) := by push Not; exact ⟨hz, hchi0, hchi1⟩

section NamedEvaluations

variable [MeasurableSingletonClass (MaskedState n V)]
  (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
  {z : MaskedState n V} (hz : fwdMass K z + bwdMass K z ≠ 0)

include hchi0 hchi1 hz

private lemma active_down_apply (u : MaskedState n V) (d' : MomentumDir) :
    flowCancelledKernel K chi (z, MomentumDir.down) {(u, d')} =
      (∑ c : MaskedState n V with depth z < depth c,
          ENNReal.ofReal ((K z).real {c}) • Measure.dirac (c, MomentumDir.down)) {(u, d')} +
        ENNReal.ofReal (bwdMass K z - chi * minDirMass K z) *
          Measure.dirac (z, MomentumDir.up) {(u, d')} +
        ENNReal.ofReal (chi * minDirMass K z) *
          Measure.dirac (z, MomentumDir.down) {(u, d')} := by
  rw [flowCancelledKernel_apply, flowCancelledRow_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (active_cond K hchi0 hchi1 hz)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma active_up_apply (u : MaskedState n V) (d' : MomentumDir) :
    flowCancelledKernel K chi (z, MomentumDir.up) {(u, d')} =
      (∑ q : MaskedState n V with depth q < depth z,
          ENNReal.ofReal ((K z).real {q}) • Measure.dirac (q, MomentumDir.up)) {(u, d')} +
        ENNReal.ofReal (fwdMass K z - chi * minDirMass K z) *
          Measure.dirac (z, MomentumDir.down) {(u, d')} +
        ENNReal.ofReal (chi * minDirMass K z) *
          Measure.dirac (z, MomentumDir.up) {(u, d')} := by
  rw [flowCancelledKernel_apply, flowCancelledRow_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (active_cond K hchi0 hchi1 hz)]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem flowCancelledKernel_apply_down_child {c : MaskedState n V} (hc : depth z < depth c) :
    flowCancelledKernel K chi (z, MomentumDir.down) {(c, MomentumDir.down)} =
      ENNReal.ofReal ((K z).real {c}) := by
  have hne : z ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hc
  rw [active_down_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_of_mem .down (fun x ↦ depth z < depth x) _ hc,
    dirac_pair_of_ne_dir (by decide), dirac_pair_of_ne_fst hne]; simp

theorem flowCancelledKernel_real_down_child {c : MaskedState n V} (hc : depth z < depth c) :
    (flowCancelledKernel K chi (z, MomentumDir.down)).real {(c, MomentumDir.down)} =
      (K z).real {c} := by
  rw [Measure.real_def, flowCancelledKernel_apply_down_child K hchi0 hchi1 hz hc,
    ENNReal.toReal_ofReal measureReal_nonneg]

theorem flowCancelledKernel_apply_down_switch :
    flowCancelledKernel K chi (z, MomentumDir.down) {(z, MomentumDir.up)} =
      ENNReal.ofReal (bwdMass K z - chi * minDirMass K z) := by
  rw [active_down_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .down (fun x ↦ depth z < depth x) _ (Or.inr (by decide)),
    dirac_pair_self, dirac_pair_of_ne_dir (by decide)]; simp

theorem flowCancelledKernel_real_down_switch :
    (flowCancelledKernel K chi (z, MomentumDir.down)).real {(z, MomentumDir.up)} =
      bwdMass K z - chi * minDirMass K z := by
  have := mul_le_mul_of_nonneg_right hchi1 (minDirMass_nonneg K z)
  rw [Measure.real_def, flowCancelledKernel_apply_down_switch K hchi0 hchi1 hz,
    ENNReal.toReal_ofReal (by linarith [minDirMass_le_bwdMass K z])]

theorem flowCancelledKernel_apply_down_stay :
    flowCancelledKernel K chi (z, MomentumDir.down) {(z, MomentumDir.down)} =
      ENNReal.ofReal (chi * minDirMass K z) := by
  rw [active_down_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .down (fun x ↦ depth z < depth x) _ (Or.inl (lt_irrefl _)),
    dirac_pair_of_ne_dir (by decide), dirac_pair_self]; simp

theorem flowCancelledKernel_real_down_stay :
    (flowCancelledKernel K chi (z, MomentumDir.down)).real {(z, MomentumDir.down)} =
      chi * minDirMass K z := by
  rw [Measure.real_def, flowCancelledKernel_apply_down_stay K hchi0 hchi1 hz,
    ENNReal.toReal_ofReal (mul_nonneg hchi0 (minDirMass_nonneg K z))]

theorem flowCancelledKernel_apply_down_down_of_not_lt_of_ne {u : MaskedState n V}
    (hnot : ¬ depth z < depth u) (hne : u ≠ z) :
    flowCancelledKernel K chi (z, MomentumDir.down) {(u, MomentumDir.down)} = 0 := by
  rw [active_down_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .down (fun x ↦ depth z < depth x) _ (Or.inl hnot),
    dirac_pair_of_ne_dir (by decide), dirac_pair_of_ne_fst hne.symm]; simp

theorem flowCancelledKernel_apply_down_up_of_ne {u : MaskedState n V} (hne : u ≠ z) :
    flowCancelledKernel K chi (z, MomentumDir.down) {(u, MomentumDir.up)} = 0 := by
  rw [active_down_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .down (fun x ↦ depth z < depth x) _ (Or.inr (by decide)),
    dirac_pair_of_ne_fst hne.symm]; simp

theorem flowCancelledKernel_apply_up_parent {q : MaskedState n V} (hq : depth q < depth z) :
    flowCancelledKernel K chi (z, MomentumDir.up) {(q, MomentumDir.up)} =
      ENNReal.ofReal ((K z).real {q}) := by
  have hne : z ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hq
  rw [active_up_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_of_mem .up (fun x ↦ depth x < depth z) _ hq,
    dirac_pair_of_ne_dir (by decide), dirac_pair_of_ne_fst hne]; simp

theorem flowCancelledKernel_real_up_parent {q : MaskedState n V} (hq : depth q < depth z) :
    (flowCancelledKernel K chi (z, MomentumDir.up)).real {(q, MomentumDir.up)} =
      (K z).real {q} := by
  rw [Measure.real_def, flowCancelledKernel_apply_up_parent K hchi0 hchi1 hz hq,
    ENNReal.toReal_ofReal measureReal_nonneg]

theorem flowCancelledKernel_apply_up_switch :
    flowCancelledKernel K chi (z, MomentumDir.up) {(z, MomentumDir.down)} =
      ENNReal.ofReal (fwdMass K z - chi * minDirMass K z) := by
  rw [active_up_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .up (fun x ↦ depth x < depth z) _ (Or.inr (by decide)),
    dirac_pair_self, dirac_pair_of_ne_dir (by decide)]; simp

theorem flowCancelledKernel_real_up_switch :
    (flowCancelledKernel K chi (z, MomentumDir.up)).real {(z, MomentumDir.down)} =
      fwdMass K z - chi * minDirMass K z := by
  have := mul_le_mul_of_nonneg_right hchi1 (minDirMass_nonneg K z)
  rw [Measure.real_def, flowCancelledKernel_apply_up_switch K hchi0 hchi1 hz,
    ENNReal.toReal_ofReal (by linarith [minDirMass_le_fwdMass K z])]

theorem flowCancelledKernel_apply_up_stay :
    flowCancelledKernel K chi (z, MomentumDir.up) {(z, MomentumDir.up)} =
      ENNReal.ofReal (chi * minDirMass K z) := by
  rw [active_up_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .up (fun x ↦ depth x < depth z) _ (Or.inl (lt_irrefl _)),
    dirac_pair_of_ne_dir (by decide), dirac_pair_self]; simp

theorem flowCancelledKernel_real_up_stay :
    (flowCancelledKernel K chi (z, MomentumDir.up)).real {(z, MomentumDir.up)} =
      chi * minDirMass K z := by
  rw [Measure.real_def, flowCancelledKernel_apply_up_stay K hchi0 hchi1 hz,
    ENNReal.toReal_ofReal (mul_nonneg hchi0 (minDirMass_nonneg K z))]

theorem flowCancelledKernel_apply_up_up_of_not_lt_of_ne {u : MaskedState n V}
    (hnot : ¬ depth u < depth z) (hne : u ≠ z) :
    flowCancelledKernel K chi (z, MomentumDir.up) {(u, MomentumDir.up)} = 0 := by
  rw [active_up_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .up (fun x ↦ depth x < depth z) _ (Or.inl hnot),
    dirac_pair_of_ne_dir (by decide), dirac_pair_of_ne_fst hne.symm]; simp

theorem flowCancelledKernel_apply_up_down_of_ne {u : MaskedState n V} (hne : u ≠ z) :
    flowCancelledKernel K chi (z, MomentumDir.up) {(u, MomentumDir.down)} = 0 := by
  rw [active_up_apply K hchi0 hchi1 hz,
    sum_smul_dirac_pair_eq_zero .up (fun x ↦ depth x < depth z) _ (Or.inr (by decide)),
    dirac_pair_of_ne_fst hne.symm]; simp

end NamedEvaluations

end FlowCancelledKernelDef

/-! ### Markov Property and Categorical Weight Formulation -/

section MarkovAndCategorical

variable {n : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]

/-- **Proposition (`prop:flow_cancelled_markov`, `prop:generic_mdm_momentum_markov`)**:
whenever `K` is a Markov kernel whose active transitions strictly change depth,
`flowCancelledKernel K chi` is a Markov kernel. -/
theorem isMarkovKernel_flowCancelledKernel
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (chi : ℝ) : IsMarkovKernel (flowCancelledKernel K chi) := by
  refine ⟨fun ⟨z, d⟩ ↦ ⟨?_⟩⟩
  by_cases hinact : fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi
  · rw [flowCancelledKernel_apply_of_inactive K d hinact, measure_univ]
  · push Not at hinact
    rcases hinact with ⟨hz0, hchi0, hchi1⟩
    have hsum1 := (fwdMass_add_bwdMass_eq_zero_or_one K hstep z).resolve_left hz0
    have hchi_min := mul_le_of_le_one_left (minDirMass_nonneg K z) hchi1
    rw [flowCancelledKernel_apply, flowCancelledRow_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (active_cond K hchi0 hchi1 hz0)]
    cases d
    · have hsw := sub_nonneg.mpr (hchi_min.trans (minDirMass_le_bwdMass K z))
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg), ← fwdMass_def,
        ← ENNReal.ofReal_add (fwdMass_nonneg K z) hsw, ← ENNReal.ofReal_add
          (add_nonneg (fwdMass_nonneg K z) hsw) (mul_nonneg hchi0 (minDirMass_nonneg K z)),
        show fwdMass K z + (bwdMass K z - chi * minDirMass K z) + chi * minDirMass K z =
          fwdMass K z + bwdMass K z by ring, hsum1, ENNReal.ofReal_one]
    · have hsw := sub_nonneg.mpr (hchi_min.trans (minDirMass_le_fwdMass K z))
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg), ← bwdMass_def,
        ← ENNReal.ofReal_add (bwdMass_nonneg K z) hsw, ← ENNReal.ofReal_add
          (add_nonneg (bwdMass_nonneg K z) hsw) (mul_nonneg hchi0 (minDirMass_nonneg K z)),
        show bwdMass K z + (fwdMass K z - chi * minDirMass K z) + chi * minDirMass K z =
          fwdMass K z + bwdMass K z by ring, hsum1, ENNReal.ofReal_one]

/-- **Definition (`def:main_flow_cancelled_momentum`) and Remark
(`rem:flow_cancelled_categorical_implementation`)**: categorical unnormalized weight formulation of
the flow-cancelled momentum transitions when `K(z, {u}) = w(z → u) / (F(z) + B(z))`. -/
theorem flowCancelledKernel_categorical_weights
    (K : Kernel (MaskedState n V) (MaskedState n V)) {z : MaskedState n V}
    (wFwd wBwd : MaskedState n V → ℝ) (hwFwd_nn : ∀ c, depth z < depth c → 0 ≤ wFwd c)
    (hwBwd_nn : ∀ q, depth q < depth z → 0 ≤ wBwd q) (F B M W : ℝ)
    (hF : F = ∑ c : MaskedState n V with depth z < depth c, wFwd c)
    (hB : B = ∑ q : MaskedState n V with depth q < depth z, wBwd q)
    (hM : M = min F B) (hW : W = F + B) (hW_pos : 0 < W)
    (hK_fwd : ∀ c, depth z < depth c → (K z).real {c} = wFwd c / W)
    (hK_bwd : ∀ q, depth q < depth z → (K z).real {q} = wBwd q / W)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    fwdMass K z = F / W ∧ bwdMass K z = B / W ∧ minDirMass K z = M / W ∧
      0 ≤ B - chi * M ∧ 0 ≤ F - chi * M ∧ 0 ≤ chi * M ∧
      (∀ c, depth z < depth c →
        (flowCancelledKernel K chi (z, .down)).real {(c, .down)} = wFwd c / W) ∧
      (flowCancelledKernel K chi (z, .down)).real {(z, .up)} = (B - chi * M) / W ∧
      (flowCancelledKernel K chi (z, .down)).real {(z, .down)} = (chi * M) / W ∧
      (∀ q, depth q < depth z →
        (flowCancelledKernel K chi (z, .up)).real {(q, .up)} = wBwd q / W) ∧
      (flowCancelledKernel K chi (z, .up)).real {(z, .down)} = (F - chi * M) / W ∧
      (flowCancelledKernel K chi (z, .up)).real {(z, .up)} = (chi * M) / W := by
  have hF_nn : 0 ≤ F := hF ▸ Finset.sum_nonneg fun c hc ↦ hwFwd_nn c (Finset.mem_filter.mp hc).2
  have hB_nn : 0 ≤ B := hB ▸ Finset.sum_nonneg fun q hq ↦ hwBwd_nn q (Finset.mem_filter.mp hq).2
  have hM_nn : 0 ≤ M := hM ▸ le_min hF_nn hB_nn
  have hfwd_eq : fwdMass K z = F / W := by
    rw [fwdMass_def, hF, Finset.sum_div]
    exact Finset.sum_congr rfl fun c hc ↦ hK_fwd c (Finset.mem_filter.mp hc).2
  have hbwd_eq : bwdMass K z = B / W := by
    rw [bwdMass_def, hB, Finset.sum_div]
    exact Finset.sum_congr rfl fun q hq ↦ hK_bwd q (Finset.mem_filter.mp hq).2
  have hmin_eq : minDirMass K z = M / W := by
    rw [minDirMass_def, hfwd_eq, hbwd_eq, hM, min_div_div_right hW_pos.le]
  have hz_ne : fwdMass K z + bwdMass K z ≠ 0 := by
    rw [hfwd_eq, hbwd_eq, ← add_div, ← hW, div_self hW_pos.ne']; exact one_ne_zero
  have hchiM_le_M := mul_le_of_le_one_left hM_nn hchi1
  refine ⟨hfwd_eq, hbwd_eq, hmin_eq, sub_nonneg.mpr (hchiM_le_M.trans (hM ▸ min_le_right F B)),
    sub_nonneg.mpr (hchiM_le_M.trans (hM ▸ min_le_left F B)), mul_nonneg hchi0 hM_nn,
    fun c hc ↦ ?_, ?_, ?_, fun q hq ↦ ?_, ?_, ?_⟩
  · rw [flowCancelledKernel_real_down_child K hchi0 hchi1 hz_ne hc, hK_fwd c hc]
  · rw [flowCancelledKernel_real_down_switch K hchi0 hchi1 hz_ne, hbwd_eq, hmin_eq]; ring
  · rw [flowCancelledKernel_real_down_stay K hchi0 hchi1 hz_ne, hmin_eq]; ring
  · rw [flowCancelledKernel_real_up_parent K hchi0 hchi1 hz_ne hq, hK_bwd q hq]
  · rw [flowCancelledKernel_real_up_switch K hchi0 hchi1 hz_ne, hfwd_eq, hmin_eq]; ring
  · rw [flowCancelledKernel_real_up_stay K hchi0 hchi1 hz_ne, hmin_eq]; ring

end MarkovAndCategorical

/-! ### Equal-Split Stationary Measure and Leaf-Conditioned Law -/

section Stationarity

/-- Uniform probability measure on `MomentumDir = {↓, ↑}` assigning `1 / 2` to each mode. -/
noncomputable def dirUniform : Measure MomentumDir :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac MomentumDir.down + Measure.dirac MomentumDir.up)

theorem dirUniform_def : dirUniform =
    (1 / 2 : ℝ≥0∞) • (Measure.dirac MomentumDir.down + Measure.dirac MomentumDir.up) := by rfl

theorem dirUniform_univ : dirUniform Set.univ = 1 := by
  rw [dirUniform_def, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ, ← two_mul,
    ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

instance instIsProbabilityMeasureDirUniform : IsProbabilityMeasure dirUniform := ⟨dirUniform_univ⟩

@[simp] theorem dirUniform_singleton (d : MomentumDir) : dirUniform {d} = 1 / 2 := by
  rw [dirUniform_def, smul_apply, smul_eq_mul, add_apply]; cases d <;> simp

/-- Equal-split lifted measure `π̃ = π ⊗ Unif({↓, ↑})` on `MaskedState n V × MomentumDir`. -/
noncomputable def liftedMeasure {n : ℕ} {V : Type*} [MeasurableSpace (MaskedState n V)]
    (pi : Measure (MaskedState n V)) : Measure (LiftedState n V) := pi.prod dirUniform

theorem liftedMeasure_def {n : ℕ} {V : Type*} [MeasurableSpace (MaskedState n V)]
    (pi : Measure (MaskedState n V)) : liftedMeasure pi = pi.prod dirUniform := by rfl

@[simp] theorem liftedMeasure_apply_singleton {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)] (pi : Measure (MaskedState n V))
    (z : MaskedState n V) (d : MomentumDir) :
    liftedMeasure pi {(z, d)} = (1 / 2 : ℝ≥0∞) * pi {z} := by
  rw [liftedMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod, dirUniform_singleton,
    mul_comm]

theorem liftedMeasure_real_singleton {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)] (pi : Measure (MaskedState n V))
    (z : MaskedState n V) (d : MomentumDir) :
    (liftedMeasure pi).real {(z, d)} = (1 / 2 : ℝ) * pi.real {z} := by
  rw [Measure.real_def, liftedMeasure_apply_singleton, ENNReal.toReal_mul, Measure.real_def]
  simp [one_div]

instance instIsFiniteMeasureLiftedMeasure {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)] (pi : Measure (MaskedState n V)) [IsFiniteMeasure pi] :
    IsFiniteMeasure (liftedMeasure pi) := inferInstanceAs (IsFiniteMeasure (pi.prod dirUniform))

instance instIsProbabilityMeasureLiftedMeasure {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)] (pi : Measure (MaskedState n V))
    [IsProbabilityMeasure pi] : IsProbabilityMeasure (liftedMeasure pi) :=
  inferInstanceAs (IsProbabilityMeasure (pi.prod dirUniform))

@[simp] theorem map_fst_liftedMeasure {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)] (pi : Measure (MaskedState n V)) :
    (liftedMeasure pi).map Prod.fst = pi := by
  rw [liftedMeasure_def, Measure.map_fst_prod, dirUniform_univ, one_smul]

lemma sum_momentumDir {α : Type*} [AddCommMonoid α] (f : MomentumDir → α) :
    ∑ d : MomentumDir, f d = f MomentumDir.down + f MomentumDir.up := by
  rw [show (Finset.univ : Finset MomentumDir) = {.down, .up} by decide, Finset.sum_pair (by decide)]

private lemma real_down_to_down_of_ne {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    {u z : MaskedState n V} (hne : u ≠ z) :
    (flowCancelledKernel K chi (u, MomentumDir.down)).real {(z, MomentumDir.down)} =
      if depth u < depth z then (K u).real {z} else 0 := by
  classical
  by_cases hu : fwdMass K u + bwdMass K u = 0
  · rw [flowCancelledKernel_apply_of_inactive K .down (Or.inl hu),
      dirac_pair_real_of_ne (fun h ↦ hne (Prod.ext_iff.mp h).1)]
    split_ifs with huz
    · have hfwd0 : fwdMass K u = 0 := by linarith [fwdMass_nonneg K u, bwdMass_nonneg K u]
      have hle : (K u).real {z} ≤ fwdMass K u := Finset.single_le_sum
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, huz⟩)
      exact (le_antisymm (by linarith) measureReal_nonneg).symm
    · rfl
  · split_ifs with huz
    · exact flowCancelledKernel_real_down_child K hchi0 hchi1 hu huz
    · rw [Measure.real_def,
        flowCancelledKernel_apply_down_down_of_not_lt_of_ne K hchi0 hchi1 hu huz hne.symm,
        ENNReal.toReal_zero]

private lemma real_up_to_up_of_ne {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    {u z : MaskedState n V} (hne : u ≠ z) :
    (flowCancelledKernel K chi (u, MomentumDir.up)).real {(z, MomentumDir.up)} =
      if depth z < depth u then (K u).real {z} else 0 := by
  classical
  by_cases hu : fwdMass K u + bwdMass K u = 0
  · rw [flowCancelledKernel_apply_of_inactive K .up (Or.inl hu),
      dirac_pair_real_of_ne (fun h ↦ hne (Prod.ext_iff.mp h).1)]
    split_ifs with hzu
    · have hbwd0 : bwdMass K u = 0 := by linarith [fwdMass_nonneg K u, bwdMass_nonneg K u]
      have hle : (K u).real {z} ≤ bwdMass K u := Finset.single_le_sum
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzu⟩)
      exact (le_antisymm (by linarith) measureReal_nonneg).symm
    · rfl
  · split_ifs with hzu
    · exact flowCancelledKernel_real_up_parent K hchi0 hchi1 hu hzu
    · rw [Measure.real_def,
        flowCancelledKernel_apply_up_up_of_not_lt_of_ne K hchi0 hchi1 hu hzu hne.symm,
        ENNReal.toReal_zero]

private lemma real_cross_of_ne {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    {u z : MaskedState n V} (hne : u ≠ z) {d₁ d₂ : MomentumDir} (hd : d₁ ≠ d₂) :
    (flowCancelledKernel K chi (u, d₁)).real {(z, d₂)} = 0 := by
  by_cases hu : fwdMass K u + bwdMass K u = 0
  · rw [flowCancelledKernel_apply_of_inactive K d₁ (Or.inl hu),
      dirac_pair_real_of_ne (fun h ↦ hne (Prod.ext_iff.mp h).1)]
  · cases d₁ <;> cases d₂
    · exact absurd rfl hd
    · rw [Measure.real_def, flowCancelledKernel_apply_down_up_of_ne K hchi0 hchi1 hu hne.symm,
        ENNReal.toReal_zero]
    · rw [Measure.real_def, flowCancelledKernel_apply_up_down_of_ne K hchi0 hchi1 hu hne.symm,
        ENNReal.toReal_zero]
    · exact absurd rfl hd

private lemma sum_same_dir_pi {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) (pi : Measure (MaskedState n V))
    (hrev : K.IsReversible pi) (chi : ℝ)
    (z : MaskedState n V) (d : MomentumDir) (P : MaskedState n V → Prop) [DecidablePred P]
    (hPz : ¬ P z) (hoff : ∀ u ≠ z, (flowCancelledKernel K chi (u, d)).real {(z, d)} =
      if P u then (K u).real {z} else 0) :
    (∑ u : MaskedState n V,
        (1 / 2 * pi.real {u}) * (flowCancelledKernel K chi (u, d)).real {(z, d)}) =
      (1 / 2 * pi.real {z}) * (flowCancelledKernel K chi (z, d)).real {(z, d)} +
        1 / 2 * pi.real {z} * (∑ u : MaskedState n V with P u, (K z).real {u}) := by
  classical
  have hreal_rev : ∀ u, pi.real {u} * (K u).real {z} = pi.real {z} * (K z).real {u} := fun u ↦ by
    simpa [Measure.real_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal ((Kernel.isReversible_iff_singleton.mp hrev) u z)
  have h0 : (if P z then 1 / 2 * pi.real {z} * (K z).real {z} else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hPz
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]; congr 1
  calc ∑ u ∈ Finset.univ.erase z,
        1 / 2 * pi.real {u} * (flowCancelledKernel K chi (u, d)).real {(z, d)}
    _ = ∑ u ∈ Finset.univ.erase z, if P u then 1 / 2 * pi.real {u} * (K u).real {z} else 0 :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [hoff u (Finset.ne_of_mem_erase hu)]; split_ifs <;> simp
    _ = ∑ u : MaskedState n V with P u, 1 / 2 * pi.real {u} * (K u).real {z} := by
        symm; rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), h0,
          zero_add]
    _ = 1 / 2 * pi.real {z} * ∑ u : MaskedState n V with P u, (K z).real {u} := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_assoc, hreal_rev u, ← mul_assoc]

/-- **Theorem (`thm:flow_cancelled_stationary`, `thm:bg_aoar_momentum_stationarity`,
`thm:generic_mdm_momentum_stationarity`)**: if `K` is reversible with respect to `pi` and its
active transitions strictly change depth, then `liftedMeasure pi` is invariant for
`flowCancelledKernel K chi`. -/
theorem invariant_liftedMeasure_flowCancelledKernel {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (pi : Measure (MaskedState n V)) [IsFiniteMeasure pi]
    (hrev : K.IsReversible pi) (chi : ℝ) :
    (flowCancelledKernel K chi).Invariant (liftedMeasure pi) := by
  classical
  have := isMarkovKernel_flowCancelledKernel K hstep chi
  rw [Kernel.invariant_iff_singleton]; rintro ⟨z, d⟩; rw [tsum_fintype]
  suffices hsum_real :
      ∑ p : LiftedState n V,
        (liftedMeasure pi).real {p} * (flowCancelledKernel K chi p).real {(z, d)} =
      (liftedMeasure pi).real {(z, d)} by
    have hof := congrArg ENNReal.ofReal hsum_real
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg),
      ofReal_measureReal] at hof
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hof
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  by_cases hinact_chi : chi < 0 ∨ 1 < chi
  · refine (Finset.sum_eq_single (z, d) (fun p _ hpq ↦ ?_)
      (fun hq ↦ absurd (Finset.mem_univ _) hq)).trans ?_
    · rcases p with ⟨zp, dp⟩
      rw [flowCancelledKernel_apply_of_inactive K dp (Or.inr hinact_chi),
        dirac_pair_real_of_ne hpq, mul_zero]
    · rw [flowCancelledKernel_apply_of_inactive K d (Or.inr hinact_chi),
        dirac_pair_real_self, mul_one]
  · push Not at hinact_chi; rcases hinact_chi with ⟨hchi0, hchi1⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [sum_momentumDir, liftedMeasure_real_singleton]
    have hcross_sum : ∀ d₁ d₂ : MomentumDir, d₁ ≠ d₂ →
        ∑ u : MaskedState n V,
          (1 / 2 * pi.real {u}) * (flowCancelledKernel K chi (u, d₁)).real {(z, d₂)} =
        (1 / 2 * pi.real {z}) * (flowCancelledKernel K chi (z, d₁)).real {(z, d₂)} :=
      fun d₁ d₂ hd ↦ Finset.sum_eq_single z
        (fun u _ huz ↦ by rw [real_cross_of_ne K hchi0 hchi1 huz hd, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ z) h)
    have hup_ne_dn : (z, MomentumDir.up) ≠ (z, MomentumDir.down) :=
      fun h ↦ by cases (Prod.ext_iff.mp h).2
    cases d
    · rw [sum_same_dir_pi K pi hrev chi z .down (fun u ↦ depth u < depth z) (lt_irrefl _)
          (fun _ h ↦ real_down_to_down_of_ne K hchi0 hchi1 h), ← bwdMass_def,
        hcross_sum .up .down (by decide)]
      by_cases hz0 : fwdMass K z + bwdMass K z = 0
      · have hb0 : bwdMass K z = 0 := by linarith [fwdMass_nonneg K z, bwdMass_nonneg K z]
        rw [flowCancelledKernel_apply_of_inactive K .down (Or.inl hz0),
          flowCancelledKernel_apply_of_inactive K .up (Or.inl hz0),
          dirac_pair_real_self, dirac_pair_real_of_ne hup_ne_dn, hb0]; ring
      · have hsum1 := (fwdMass_add_bwdMass_eq_zero_or_one K hstep z).resolve_left hz0
        rw [flowCancelledKernel_real_down_stay K hchi0 hchi1 hz0,
          flowCancelledKernel_real_up_switch K hchi0 hchi1 hz0,
          show 1 / 2 * pi.real {z} * (chi * minDirMass K z) + 1 / 2 * pi.real {z} * bwdMass K z +
            1 / 2 * pi.real {z} * (fwdMass K z - chi * minDirMass K z) =
            1 / 2 * pi.real {z} * (fwdMass K z + bwdMass K z) by ring, hsum1, mul_one]
    · rw [hcross_sum .down .up (by decide), sum_same_dir_pi K pi hrev chi z .up
          (fun u ↦ depth z < depth u) (lt_irrefl _)
          (fun _ h ↦ real_up_to_up_of_ne K hchi0 hchi1 h), ← fwdMass_def]
      by_cases hz0 : fwdMass K z + bwdMass K z = 0
      · have hf0 : fwdMass K z = 0 := by linarith [fwdMass_nonneg K z, bwdMass_nonneg K z]
        rw [flowCancelledKernel_apply_of_inactive K .down (Or.inl hz0),
          flowCancelledKernel_apply_of_inactive K .up (Or.inl hz0),
          dirac_pair_real_self, dirac_pair_real_of_ne hup_ne_dn.symm, hf0]; ring
      · have hsum1 := (fwdMass_add_bwdMass_eq_zero_or_one K hstep z).resolve_left hz0
        rw [flowCancelledKernel_real_down_switch K hchi0 hchi1 hz0,
          flowCancelledKernel_real_up_stay K hchi0 hchi1 hz0,
          show 1 / 2 * pi.real {z} * (bwdMass K z - chi * minDirMass K z) +
            (1 / 2 * pi.real {z} * (chi * minDirMass K z) + 1 / 2 * pi.real {z} * fwdMass K z) =
            1 / 2 * pi.real {z} * (fwdMass K z + bwdMass K z) by ring, hsum1, mul_one]

/-- **Projected leaf-conditioned law** (`thm:main_momentum_stationarity`,
`thm:flow_cancelled_stationary`, `thm:bg_aoar_momentum_stationarity`,
`thm:generic_mdm_momentum_stationarity`): projecting `liftedMeasure pi` onto `MaskedState n V`
recovers `pi`, preserving the leaf-conditioned tilted target law `π*`. -/
theorem leafCond_map_fst_liftedMeasure {n : ℕ} {V : Type*}
    [Fintype V] [MeasurableSpace (MaskedState n V)]
    (pi : Measure (MaskedState n V)) (piRef tau : LeafSeq n V → ℝ)
    (hleaf : ∀ y : LeafSeq n V,
      pi.real {embedLeaf y} / pi.real {z : MaskedState n V | isLeaf z} =
        tiltedTarget piRef tau y) (y : LeafSeq n V) :
    ((liftedMeasure pi).map Prod.fst).real {embedLeaf y} /
        ((liftedMeasure pi).map Prod.fst).real {z : MaskedState n V | isLeaf z} =
      tiltedTarget piRef tau y := by rw [map_fst_liftedMeasure]; exact hleaf y

end Stationarity


end Papers.arxiv_2606_28301
