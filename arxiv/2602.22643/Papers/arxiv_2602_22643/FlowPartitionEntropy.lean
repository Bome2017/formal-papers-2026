module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.PartitionEntropy
public import Papers.arxiv_2602_22643.FactorShiftEntropy
public import PaperLib.Dynamics.OrbitEquivalence.FlowEquivalence

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Flow Partition Topological Entropy and Rescaled Flows

This module formalizes Section 3.4 of Lei Jin and Yixiao Qiao, *Topological entropy, mean
dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms:
continuous-time Bowen metrics `flowBowenDist` and `flowBowenDistIcc`, compatibility with the
underlying topology, partition submultiplicativity, continuous-time Fekete convergence, metric
independence, small-scale convergence, factor monotonicity, the time-$1$ bridge to homeomorphism
entropy `topEntropyHomeo`, the sharp $|N|$-scaling law for rescaled flows $\phi_{N \cdot t}$, and
the negative-time suspension counterexample refuting signed $N$-scaling for $N < 0$.

## Main declarations

- `Papers.«arxiv-2602.22643».flowBowenDist`, `Papers.«arxiv-2602.22643».flowBowenDistIcc`,
  `Papers.«arxiv-2602.22643».isCompatibleMetric_flowBowenDist`,
  `Papers.«arxiv-2602.22643».isCompatibleMetric_flowBowenDistIcc`,
  `Papers.«arxiv-2602.22643».flowBowenDistIcc_add_eq_max`: continuous-time Bowen metrics,
  topology compatibility, and additive splitting.
- `Papers.«arxiv-2602.22643».partEps_flowBowenDistIcc_add_le`,
  `Papers.«arxiv-2602.22643».partEps_flowBowenDistIcc_mono`,
  `Papers.«arxiv-2602.22643».flowPartScaleEntropy`,
  `Papers.«arxiv-2602.22643».tendsto_log_partEps_flowBowenDistIcc_div_atTop`: continuous-time
  partition submultiplicativity, horizon monotonicity, and Fekete convergence.
- `Papers.«arxiv-2602.22643».topEntropyFlow`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_eq_sSup_flowPartScaleEntropy`,
  `Papers.«arxiv-2602.22643».tendsto_flowPartScaleEntropy_nhdsGT_zero`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_le_of_semiconj_surjective`: flow topological entropy,
  metric independence, small-scale convergence, and factor monotonicity.
- `Papers.«arxiv-2602.22643».dynDist_one_flowBowenDistIcc_eq`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_eq_topEntropyHomeo_one`,
  `Papers.«arxiv-2602.22643».flowPartScaleEntropy_rescaled_eq`,
  `Papers.«arxiv-2602.22643».topEntropyFlow_rescaled_eq`,
  `Papers.«arxiv-2602.22643».exists_flow_neg_iterate_scaleEntropy_ne`: time-$1$ entropy identity,
  sharp $|N|$-scaling laws, and the $N = -1$ suspension counterexample.

## Source correspondence

Corresponds to Section 3.4 ("Definition of topological entropy for flows") of Lei Jin and Yixiao
Qiao, *Topological entropy, mean dimension, and weakly equivalent flows*, `arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2602_22643

universe u v

/-! ### Section 3.4: Continuous-time Bowen metrics, flow partition entropy, and rescaled flows -/

section FlowEntropy

/-- Continuous-time Bowen metric
$d^\phi_A(x, x') = \sup_{t \in A} d(\phi_t(x), \phi_t(x'))$. -/
noncomputable def flowBowenDist {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (A : Set ℝ) (x x' : X) : ℝ :=
  sSup ((fun t : ℝ ↦ d (ϕ t x) (ϕ t x')) '' A)

/-- Definitional formula for `flowBowenDist`. -/
theorem flowBowenDist_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (d : X → X → ℝ)
    (A : Set ℝ) (x x' : X) :
    flowBowenDist ϕ d A x x' = sSup ((fun t : ℝ ↦ d (ϕ t x) (ϕ t x')) '' A) := by rfl

/-- Continuous-time Bowen metric $d^\phi_{[0, T]}(x, x')$ over $[0, \max(T, 0)]$. -/
noncomputable def flowBowenDistIcc {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (T : ℝ) (x x' : X) : ℝ :=
  flowBowenDist ϕ d (Icc 0 (max T 0)) x x'

/-- Definitional formula for `flowBowenDistIcc`. -/
theorem flowBowenDistIcc_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (d : X → X → ℝ)
    (T : ℝ) (x x' : X) :
    flowBowenDistIcc ϕ d T x x' = flowBowenDist ϕ d (Icc 0 (max T 0)) x x' := by rfl

/-- For $T \ge 0$, `flowBowenDistIcc ϕ d T` equals `flowBowenDist ϕ d (Icc 0 T)`. -/
theorem flowBowenDistIcc_of_nonneg {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) {T : ℝ} (hT : 0 ≤ T) (x x' : X) :
    flowBowenDistIcc ϕ d T x x' = flowBowenDist ϕ d (Icc 0 T) x x' := by
  rw [flowBowenDistIcc_def, max_eq_left hT]

/-- Boundedness above of the distance image along a compact time set $K \subseteq \mathbb{R}$. -/
theorem bddAbove_image_flow {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {K : Set ℝ} (hK : IsCompact K)
    (x x' : X) : BddAbove ((fun t : ℝ ↦ d (ϕ t x) (ϕ t x')) '' K) :=
  (hK.image (hd.continuous.comp
    ((ϕ.continuous continuous_id continuous_const).prodMk
      (ϕ.continuous continuous_id continuous_const)))).bddAbove

/-- Non-strict pointwise characterization of `flowBowenDist` on a nonempty compact $K$. -/
theorem flowBowenDist_le_iff {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) {x x' : X} {r : ℝ} :
    flowBowenDist ϕ d K x x' ≤ r ↔ ∀ t ∈ K, d (ϕ t x) (ϕ t x') ≤ r := by
  rw [flowBowenDist_def, csSup_le_iff (bddAbove_image_flow ϕ hd hK x x') (hKne.image _)]
  simp

/-- Strict pointwise characterization of `flowBowenDist` on a nonempty compact $K$. -/
theorem flowBowenDist_lt_iff {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) {x x' : X} {r : ℝ} :
    flowBowenDist ϕ d K x x' < r ↔ ∀ t ∈ K, d (ϕ t x) (ϕ t x') < r := by
  refine ⟨fun hlt t ht ↦
    (le_csSup (bddAbove_image_flow ϕ hd hK x x') (mem_image_of_mem _ ht)).trans_lt hlt,
    fun hall ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hKne
    (hd.continuous.comp
      ((ϕ.continuous continuous_id continuous_const).prodMk
        (ϕ.continuous continuous_id continuous_const))).continuousOn
  exact ((flowBowenDist_le_iff ϕ hd hK hKne).mpr fun t ht ↦ isMaxOn_iff.mp hmax t ht).trans_lt
    (hall t₀ ht₀)

/-- Non-strict pointwise characterization of `flowBowenDistIcc`. -/
theorem flowBowenDistIcc_le_iff {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {T : ℝ} {x x' : X} {r : ℝ} :
    flowBowenDistIcc ϕ d T x x' ≤ r ↔ ∀ t ∈ Icc 0 (max T 0), d (ϕ t x) (ϕ t x') ≤ r :=
  flowBowenDist_le_iff ϕ hd isCompact_Icc (nonempty_Icc.mpr (le_max_right T 0))

/-- Strict pointwise characterization of `flowBowenDistIcc`. -/
theorem flowBowenDistIcc_lt_iff {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {T : ℝ} {x x' : X} {r : ℝ} :
    flowBowenDistIcc ϕ d T x x' < r ↔ ∀ t ∈ Icc 0 (max T 0), d (ϕ t x) (ϕ t x') < r :=
  flowBowenDist_lt_iff ϕ hd isCompact_Icc (nonempty_Icc.mpr (le_max_right T 0))

/-- **Compatibility of `flowBowenDist ϕ d K` with the topology of $X$** for nonempty compact
$K$. -/
theorem isCompatibleMetric_flowBowenDist {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    TopologicalSpace.IsCompatibleMetric (flowBowenDist ϕ d K) where
  nonneg x x' := let ⟨t₀, ht₀⟩ := hKne
    (hd.nonneg (ϕ t₀ x) (ϕ t₀ x')).trans
      (le_csSup (bddAbove_image_flow ϕ hd hK x x') (mem_image_of_mem _ ht₀))
  dist_self x := le_antisymm
    ((flowBowenDist_le_iff ϕ hd hK hKne).mpr fun t _ ↦ (hd.dist_self (ϕ t x)).le)
    (let ⟨t₀, ht₀⟩ := hKne; (hd.nonneg (ϕ t₀ x) (ϕ t₀ x)).trans
      (le_csSup (bddAbove_image_flow ϕ hd hK x x) (mem_image_of_mem _ ht₀)))
  dist_comm x x' := by
    have himg : ((fun t : ℝ ↦ d (ϕ t x) (ϕ t x')) '' K) =
        ((fun t : ℝ ↦ d (ϕ t x') (ϕ t x)) '' K) := by
      ext v; simp only [mem_image]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [hd.dist_comm]
    rw [flowBowenDist_def, flowBowenDist_def, himg]
  dist_triangle x y z := (flowBowenDist_le_iff ϕ hd hK hKne).mpr fun t ht ↦
    (hd.dist_triangle (ϕ t x) (ϕ t y) (ϕ t z)).trans (add_le_add
      (le_csSup (bddAbove_image_flow ϕ hd hK x y) (mem_image_of_mem _ ht))
      (le_csSup (bddAbove_image_flow ϕ hd hK y z) (mem_image_of_mem _ ht)))
  eq_of_dist_eq_zero {x x'} h0 := by
    have ⟨t₀, ht₀⟩ := hKne
    exact (ϕ.toHomeomorph t₀).injective (hd.eq_of_dist_eq_zero (le_antisymm
      ((flowBowenDist_le_iff ϕ hd hK hKne).mp h0.le t₀ ht₀) (hd.nonneg _ _)))
  isOpen_iff U := ⟨fun hU x hxU ↦ by
    have ⟨t₀, ht₀⟩ := hKne
    have hx_mem : ϕ t₀ x ∈ ϕ (-t₀) ⁻¹' U := by
      change ϕ (-t₀) (ϕ t₀ x) ∈ U
      rwa [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
    obtain ⟨r₀, hr₀, hball₀⟩ :=
      (hd.isOpen_iff (ϕ (-t₀) ⁻¹' U)).mp (hU.preimage (ϕ.continuous_toFun (-t₀))) (ϕ t₀ x) hx_mem
    refine ⟨r₀, hr₀, fun y hy ↦ ?_⟩
    have hy_mem := hball₀ (ϕ t₀ y) ((flowBowenDist_lt_iff ϕ hd hK hKne).mp hy t₀ ht₀)
    change ϕ (-t₀) (ϕ t₀ y) ∈ U at hy_mem
    rwa [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply] at hy_mem,
    fun h ↦ isOpen_iff_mem_nhds.mpr fun x hxU ↦ by
      obtain ⟨r, hr, hball⟩ := h x hxU
      have hW_open : IsOpen {p : (X × X) × ℝ | d (ϕ p.2 p.1.1) (ϕ p.2 p.1.2) < r} := isOpen_lt
        (hd.continuous.comp
          ((ϕ.continuous continuous_snd (continuous_fst.comp continuous_fst)).prodMk
            (ϕ.continuous continuous_snd (continuous_snd.comp continuous_fst))))
        continuous_const
      obtain ⟨V, U', hVo, _, hxV, hKU, hVU⟩ :=
        generalized_tube_lemma (isCompact_singleton (x := (x, x))) hK hW_open
          fun ⟨⟨u, v⟩, t⟩ ⟨huv, _⟩ ↦ by
            rw [mem_singleton_iff] at huv
            have ⟨hu, hv⟩ := Prod.mk.inj huv
            change d (ϕ t u) (ϕ t v) < r
            rw [hu, hv, hd.dist_self]
            exact hr
      refine mem_of_superset
        ((hVo.preimage (continuous_id.prodMk (continuous_const (y := x)))).mem_nhds
          (hxV (mem_singleton _)))
        fun y hyO ↦ hball y ?_
      exact (flowBowenDist_lt_iff ϕ hd hK hKne).mpr fun t ht ↦
        hVU (show ((y, x), t) ∈ V ×ˢ U' from ⟨hyO, hKU ht⟩)⟩

/-- Compatibility of `flowBowenDistIcc ϕ d T` with the topology of $X$. -/
theorem isCompatibleMetric_flowBowenDistIcc {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) (T : ℝ) :
    TopologicalSpace.IsCompatibleMetric (flowBowenDistIcc ϕ d T) :=
  isCompatibleMetric_flowBowenDist ϕ hd isCompact_Icc (nonempty_Icc.mpr (le_max_right T 0))

/-- Additive splitting of `flowBowenDistIcc` for $T_1, T_2 \ge 0$. -/
theorem flowBowenDistIcc_add_eq_max {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (x x' : X) :
    flowBowenDistIcc ϕ d (T₁ + T₂) x x' =
      max (flowBowenDistIcc ϕ d T₁ x x') (flowBowenDistIcc ϕ d T₂ (ϕ T₁ x) (ϕ T₁ x')) := by
  refine le_antisymm ((flowBowenDistIcc_le_iff ϕ hd).mpr fun t ht ↦ ?_) (max_le ?_ ?_)
  · rw [max_eq_left (add_nonneg hT₁ hT₂)] at ht
    by_cases ht₁ : t ≤ T₁
    · exact (le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc x x')
        (mem_image_of_mem _ ⟨ht.1, ht₁.trans (le_max_left T₁ 0)⟩)).trans (le_max_left _ _)
    · push Not at ht₁
      have hs : t - T₁ ∈ Icc 0 (max T₂ 0) :=
        ⟨by linarith, (by linarith [ht.2] : t - T₁ ≤ T₂).trans (le_max_left T₂ 0)⟩
      have heq : d (ϕ t x) (ϕ t x') = d (ϕ (t - T₁) (ϕ T₁ x)) (ϕ (t - T₁) (ϕ T₁ x')) := by
        rw [← ϕ.map_add, ← ϕ.map_add, sub_add_cancel]
      exact heq ▸ (le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc (ϕ T₁ x) (ϕ T₁ x'))
        (mem_image_of_mem _ hs)).trans (le_max_right _ _)
  · refine (flowBowenDistIcc_le_iff ϕ hd).mpr fun t ht ↦ ?_
    rw [max_eq_left hT₁] at ht
    exact le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc x x')
      (mem_image_of_mem _ ⟨ht.1, (ht.2.trans (by linarith)).trans (le_max_left _ _)⟩)
  · refine (flowBowenDistIcc_le_iff ϕ hd).mpr fun s hs ↦ ?_
    rw [max_eq_left hT₂] at hs; rw [← ϕ.map_add, ← ϕ.map_add]
    exact le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc x x')
      (mem_image_of_mem _ ⟨by linarith [hs.1],
        (by linarith [hs.2] : s + T₁ ≤ T₁ + T₂).trans (le_max_left _ _)⟩)

/-- **Continuous-time partition submultiplicativity** for $T_1, T_2 \ge 0$. -/
theorem partEps_flowBowenDistIcc_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    partEps (flowBowenDistIcc ϕ d (T₁ + T₂)) ε ≤
      partEps (flowBowenDistIcc ϕ d T₁) ε * partEps (flowBowenDistIcc ϕ d T₂) ε := by
  obtain ⟨f₁, hf₁⟩ := exists_isEpsPartition_fin_partEps
    (isCompatibleMetric_flowBowenDistIcc ϕ hd T₁) hε
  obtain ⟨f₂, hf₂⟩ := exists_isEpsPartition_fin_partEps
    (isCompatibleMetric_flowBowenDistIcc ϕ hd T₂) hε
  have hg : IsEpsPartition (flowBowenDistIcc ϕ d (T₁ + T₂)) ε (fun x ↦ (f₁ x, f₂ (ϕ T₁ x))) :=
    fun x x' h ↦ by
      rw [flowBowenDistIcc_add_eq_max ϕ hd hT₁ hT₂]
      exact max_le (hf₁ x x' (congr_arg Prod.fst h))
        (hf₂ (ϕ T₁ x) (ϕ T₁ x') (congr_arg Prod.snd h))
  exact (partEps_le_card_of_isEpsPartition hg).trans_eq (by simp)

/-- Horizon monotonicity of `partEps (flowBowenDistIcc ϕ d ·) ε` for $0 \le T_1 \le T_2$. -/
theorem partEps_flowBowenDistIcc_mono {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    partEps (flowBowenDistIcc ϕ d T₁) ε ≤ partEps (flowBowenDistIcc ϕ d T₂) ε :=
  partEps_le_of_imp_le (isCompatibleMetric_flowBowenDistIcc ϕ hd T₂) hε (g := id) fun _ _ h ↦
    (flowBowenDistIcc_le_iff ϕ hd).mpr fun t ht ↦ by
      rw [max_eq_left hT₁] at ht
      exact (flowBowenDistIcc_le_iff ϕ hd).mp h t
        ⟨ht.1, ht.2.trans (hle.trans (le_max_left T₂ 0))⟩

/-- Continuous-time scale-$\varepsilon$ partition entropy $\inf_{T > 0} \frac{1}{T} \log
\mathrm{part}_\varepsilon(X, d^\phi_{[0, T]}) \in \mathbb{R}$. -/
noncomputable def flowPartScaleEntropy {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun T : ℝ ↦ Real.log (partEps (flowBowenDistIcc ϕ d T) ε : ℝ) / T) '' Ioi 0)

/-- Definitional formula for `flowPartScaleEntropy`. -/
theorem flowPartScaleEntropy_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) :
    flowPartScaleEntropy ϕ d ε =
      sInf ((fun T : ℝ ↦ Real.log (partEps (flowBowenDistIcc ϕ d T) ε : ℝ) / T) '' Ioi 0) := by
  rfl

/-- Nonnegativity of `flowPartScaleEntropy ϕ d ε`. -/
theorem flowPartScaleEntropy_nonneg {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) : 0 ≤ flowPartScaleEntropy ϕ d ε := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨T, hT, rfl⟩
  exact div_nonneg (log_natCast_nonneg _) hT.le

/-- Upper bound `flowPartScaleEntropy ϕ d ε ≤ log (partEps (flowBowenDistIcc ϕ d T) ε) / T` for
$T > 0$. -/
theorem flowPartScaleEntropy_le_div {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) {T : ℝ} (hT : 0 < T) :
    flowPartScaleEntropy ϕ d ε ≤ Real.log (partEps (flowBowenDistIcc ϕ d T) ε : ℝ) / T := by
  refine csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩
  rintro _ ⟨S, hS, rfl⟩
  exact div_nonneg (log_natCast_nonneg _) hS.le

/-- **Continuous-time Fekete convergence of flow partition entropy** as $T \to +\infty$. -/
theorem tendsto_log_partEps_flowBowenDistIcc_div_atTop {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ Real.log (partEps (flowBowenDistIcc ϕ d T) ε : ℝ) / T) atTop
      (𝓝 (flowPartScaleEntropy ϕ d ε)) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hzero : ∀ T : ℝ, partEps (flowBowenDistIcc ϕ d T) ε = 0 := fun _ ↦ partEps_of_isEmpty _ _
    have hse : flowPartScaleEntropy ϕ d ε = 0 := by
      simp [flowPartScaleEntropy_def, hzero, Nonempty.image_const (nonempty_Ioi (a := (0 : ℝ)))]
    simp [hzero, hse]
  · refine tendsto_order.mpr ⟨fun a ha ↦ (eventually_gt_atTop 0).mono
      fun _ hT ↦ ha.trans_le (flowPartScaleEntropy_le_div ϕ d ε hT), fun b hb ↦ ?_⟩
    obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image _) hb
    have hT₀_pos : 0 < T₀ := hT₀
    let c₀ : ℝ := Real.log (partEps (flowBowenDistIcc ϕ d T₀) ε : ℝ)
    have hc₀_nn : 0 ≤ c₀ := log_natCast_nonneg _
    have hpow_le : ∀ k : ℕ, partEps (flowBowenDistIcc ϕ d (((k : ℝ) + 1) * T₀)) ε ≤
        partEps (flowBowenDistIcc ϕ d T₀) ε ^ (k + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        have hstep : (((m + 1 : ℕ) : ℝ) + 1) * T₀ = ((m : ℝ) + 1) * T₀ + T₀ := by
          push_cast; ring
        rw [hstep, pow_succ]
        exact (partEps_flowBowenDistIcc_add_le ϕ hd hε (by positivity) hT₀_pos.le).trans
          (Nat.mul_le_mul_right _ ih)
    have hlim_aux : Tendsto (fun T : ℝ ↦ c₀ / T₀ + c₀ / T) atTop (𝓝 (c₀ / T₀ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hlim_aux
    refine (hlim_aux.eventually (gt_mem_nhds hlt)).mp ?_
    filter_upwards [eventually_gt_atTop 0] with T hT hT_lt
    let k : ℕ := ⌊T / T₀⌋₊
    have hk_le : (k : ℝ) * T₀ ≤ T :=
      (le_div_iff₀ hT₀_pos).mp (Nat.floor_le (div_nonneg hT.le hT₀_pos.le))
    have hT_lt_succ : T ≤ ((k : ℝ) + 1) * T₀ :=
      ((div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one (T / T₀))).le
    have hp_le := (partEps_flowBowenDistIcc_mono ϕ hd hε hT.le hT_lt_succ).trans (hpow_le k)
    have hcast : (partEps (flowBowenDistIcc ϕ d T) ε : ℝ) ≤
        (partEps (flowBowenDistIcc ϕ d T₀) ε : ℝ) ^ (k + 1) := by exact_mod_cast hp_le
    have hlog_le := (Real.log_le_log (Nat.cast_pos.mpr
      (partEps_pos (isCompatibleMetric_flowBowenDistIcc ϕ hd T) hε)) hcast).trans_eq
      (by rw [Real.log_pow, Nat.cast_add, Nat.cast_one])
    have hk_div : (k : ℝ) / T ≤ 1 / T₀ := by rw [div_le_div_iff₀ hT hT₀_pos]; linarith
    refine (div_le_div_of_nonneg_right hlog_le hT.le).trans_lt ?_
    calc (((k : ℝ) + 1) * c₀) / T = ((k : ℝ) / T) * c₀ + c₀ / T := by ring
      _ ≤ (1 / T₀) * c₀ + c₀ / T := add_le_add (mul_le_mul_of_nonneg_right hk_div hc₀_nn) le_rfl
      _ = c₀ / T₀ + c₀ / T := by ring
      _ < b := hT_lt

/-- Sequential evaluation of continuous-time Fekete convergence along $n \in \mathbb{N}$. -/
theorem tendsto_log_partEps_flowBowenDistIcc_nat_div_atTop {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (partEps (flowBowenDistIcc ϕ d (n : ℝ)) ε : ℝ) / (n : ℝ)) atTop
      (𝓝 (flowPartScaleEntropy ϕ d ε)) :=
  (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp tendsto_natCast_atTop_atTop

/-- Scale antitonicity of `flowPartScaleEntropy ϕ d` for $0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem flowPartScaleEntropy_anti {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    flowPartScaleEntropy ϕ d ε₂ ≤ flowPartScaleEntropy ϕ d ε₁ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd (hε₁.trans_le hε))
    (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd hε₁) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rcases isEmpty_or_nonempty X with _ | _
  · simp [partEps_of_isEmpty]
  · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr
      (partEps_pos (isCompatibleMetric_flowBowenDistIcc ϕ hd T) (hε₁.trans_le hε)))
      (by exact_mod_cast partEps_anti (isCompatibleMetric_flowBowenDistIcc ϕ hd T) hε₁ hε)) hT.le

/-- **Topological entropy of a continuous flow** $\phi$ on $X$. -/
noncomputable def topEntropyFlow {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
    ∃ ε : ℝ, 0 < ε ∧ v = ENNReal.ofReal (flowPartScaleEntropy ϕ d ε)}

/-- Definitional formula for `topEntropyFlow`. -/
theorem topEntropyFlow_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) :
    topEntropyFlow ϕ =
      sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
        ∃ ε : ℝ, 0 < ε ∧ v = ENNReal.ofReal (flowPartScaleEntropy ϕ d ε)} := by rfl

private lemma flowPartScaleEntropy_le_of_forall_le {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d₁ d₂ : X → X → ℝ}
    (hd₁ : TopologicalSpace.IsCompatibleMetric d₁) (hd₂ : TopologicalSpace.IsCompatibleMetric d₂)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (himp : ∀ x x' : X, d₂ x x' ≤ δ → d₁ x x' ≤ ε) :
    flowPartScaleEntropy ϕ d₁ ε ≤ flowPartScaleEntropy ϕ d₂ δ := by
  refine le_of_tendsto_of_tendsto (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd₁ hε)
    (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd₂ hδ) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rcases isEmpty_or_nonempty X with _ | _
  · simp [partEps_of_isEmpty]
  · refine div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr
      (partEps_pos (isCompatibleMetric_flowBowenDistIcc ϕ hd₁ T) hε)) ?_) hT.le
    exact_mod_cast partEps_le_of_imp_le (isCompatibleMetric_flowBowenDistIcc ϕ hd₂ T) hδ (g := id)
      fun _ _ hle ↦ (flowBowenDistIcc_le_iff ϕ hd₁).mpr fun t ht ↦
        himp _ _ ((flowBowenDistIcc_le_iff ϕ hd₂).mp hle t ht)

/-- **Metric independence of flow partition topological entropy** on compact spaces. -/
theorem topEntropyFlow_eq_sSup_flowPartScaleEntropy {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    topEntropyFlow ϕ =
      sSup ((fun ε : ℝ ↦ ENNReal.ofReal (flowPartScaleEntropy ϕ d ε)) '' Ioi 0) := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨d', hd', ε, hε, rfl⟩
    obtain ⟨δ, hδ, himp⟩ := hd'.exists_pos_forall_lt_of_compact hd hε
    exact (ENNReal.ofReal_le_ofReal
      (flowPartScaleEntropy_le_of_forall_le ϕ hd' hd hε (half_pos hδ)
        fun x x' h ↦ (himp x x' (h.trans_lt (half_lt_self hδ))).le)).trans
      (le_sSup ⟨δ / 2, half_pos hδ, rfl⟩)
  · rintro _ ⟨ε, hε, rfl⟩
    exact le_sSup ⟨d, hd, ε, hε, rfl⟩

/-- **Small-scale convergence of flow partition scale entropy** as $\varepsilon \to 0^+$. -/
theorem tendsto_flowPartScaleEntropy_nhdsGT_zero {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (flowPartScaleEntropy ϕ d ε))
      (𝓝[>] 0) (𝓝 (topEntropyFlow ϕ)) := by
  rw [topEntropyFlow_eq_sSup_flowPartScaleEntropy ϕ hd]
  exact AntitoneOn.tendsto_nhdsGT
    (fun a ha _ _ hab ↦ ENNReal.ofReal_le_ofReal (flowPartScaleEntropy_anti ϕ hd ha hab))
    (OrderTop.bddAbove _)

/-- **Factor monotonicity of flow topological entropy** under a continuous surjection
$\pi : X \to Y$ intertwining $\phi$ and $\psi$. -/
theorem topEntropyFlow_le_of_semiconj_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} {π : X → Y}
    (hπ_cont : Continuous π) (hπ_surj : Surjective π)
    (hconj : ∀ t : ℝ, Semiconj π (ϕ t) (ψ t)) : topEntropyFlow ψ ≤ topEntropyFlow ϕ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  apply sSup_le
  rintro _ ⟨ρ, hρ, ε, hε, rfl⟩
  have hρπ_cont : Continuous (fun p : X × X ↦ ρ (π p.1) (π p.2)) :=
    hρ.continuous.comp ((hπ_cont.comp continuous_fst).prodMk (hπ_cont.comp continuous_snd))
  obtain ⟨δ, hδ, himp⟩ := exists_pos_forall_lt_of_compact_continuous
    (f := fun x x' ↦ ρ (π x) (π x')) (g := d) (ε := ε)
    hρπ_cont hd.continuous fun x x' hge ↦ hd.dist_pos.mpr fun heq ↦ by
      rw [heq, hρ.dist_self] at hge; linarith
  have himp_le : ∀ x x' : X, d x x' ≤ δ / 2 → ρ (π x) (π x') ≤ ε :=
    fun x x' hle ↦ (himp x x' (hle.trans_lt (half_lt_self hδ))).le
  refine le_trans ?_ (le_sSup ⟨d, hd, δ / 2, half_pos hδ, rfl⟩)
  refine ENNReal.ofReal_le_ofReal <| le_of_tendsto_of_tendsto
    (tendsto_log_partEps_flowBowenDistIcc_div_atTop ψ hρ hε)
    (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd (half_pos hδ)) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rcases isEmpty_or_nonempty X with _ | _
  · have : IsEmpty Y := ⟨fun y ↦ ‹IsEmpty X›.false (hπ_surj y).choose⟩
    simp [partEps_of_isEmpty]
  · have : Nonempty Y := Nonempty.map π ‹Nonempty X›
    choose sec hsec using hπ_surj
    have hpart_le : partEps (flowBowenDistIcc ψ ρ T) ε ≤
        partEps (flowBowenDistIcc ϕ d T) (δ / 2) :=
      partEps_le_of_imp_le (isCompatibleMetric_flowBowenDistIcc ϕ hd T) (half_pos hδ) (g := sec)
        fun y y' hle ↦ (flowBowenDistIcc_le_iff ψ hρ).mpr fun t ht ↦ by
          have h1 := (hconj t) (sec y); have h2 := (hconj t) (sec y')
          rw [hsec y] at h1; rw [hsec y'] at h2; rw [← h1, ← h2]
          exact himp_le _ _ ((flowBowenDistIcc_le_iff ϕ hd).mp hle t ht)
    exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr
      (partEps_pos (isCompatibleMetric_flowBowenDistIcc ψ hρ T) hε))
      (by exact_mod_cast hpart_le)) hT.le

private lemma flow_iterate_eq_natCast {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (k : ℕ)
    (x : X) : (⇑(ϕ.toHomeomorph 1))^[k] x = ϕ (k : ℝ) x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Flow.toHomeomorph_apply, ← ϕ.map_add, add_comm]
    push_cast; rfl

/-- Exact bridge `dynDist (ϕ.toHomeomorph 1) (flowBowenDistIcc ϕ d 1) n = flowBowenDistIcc ϕ d n`
for $0 < n$. -/
theorem dynDist_one_flowBowenDistIcc_eq {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {n : ℕ} (hn : 0 < n) :
    Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) (flowBowenDistIcc ϕ d 1) n =
      flowBowenDistIcc ϕ d (n : ℝ) := by
  ext x x'
  refine le_antisymm
    ((Dynamics.dynDist_le_iff hn).mpr fun k hk ↦
      (flowBowenDistIcc_le_iff ϕ hd).mpr fun s hs ↦ ?_)
    ((flowBowenDistIcc_le_iff ϕ hd).mpr fun t ht ↦ ?_)
  · rw [max_eq_left zero_le_one] at hs
    rw [flow_iterate_eq_natCast, flow_iterate_eq_natCast, ← ϕ.map_add, ← ϕ.map_add]
    have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    exact le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc x x') (mem_image_of_mem _
      ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k],
        (by linarith [hs.2] : s + (k : ℝ) ≤ (n : ℝ)).trans (le_max_left _ _)⟩)
  · rw [max_eq_left (Nat.cast_nonneg n)] at ht
    by_cases htn : t = (n : ℝ)
    · subst htn
      let k : ℕ := n - 1
      have hk : k < n := by omega
      have heq : d (ϕ (n : ℝ) x) (ϕ (n : ℝ) x') =
          d (ϕ 1 ((⇑(ϕ.toHomeomorph 1))^[k] x)) (ϕ 1 ((⇑(ϕ.toHomeomorph 1))^[k] x')) := by
        rw [flow_iterate_eq_natCast, flow_iterate_eq_natCast, ← ϕ.map_add, ← ϕ.map_add]
        have h1k : (1 : ℝ) + (k : ℝ) = (n : ℝ) := by
          dsimp [k]; rw [Nat.cast_sub hn, Nat.cast_one]; ring
        rw [h1k]
      exact heq ▸ (le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc _ _)
        (mem_image_of_mem _ ⟨zero_le_one, le_max_left 1 0⟩)).trans
        (Dynamics.le_dynDist_of_lt (⇑(ϕ.toHomeomorph 1)) (flowBowenDistIcc ϕ d 1) hk x x')
    · let k : ℕ := ⌊t⌋₊
      have hk : k < n := (Nat.floor_lt ht.1).mpr (lt_of_le_of_ne ht.2 htn)
      have hs : t - (k : ℝ) ∈ Icc 0 (max (1 : ℝ) 0) :=
        ⟨sub_nonneg.mpr (Nat.floor_le ht.1),
          (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le).trans (le_max_left 1 0)⟩
      have heq : d (ϕ t x) (ϕ t x') =
          d (ϕ (t - (k : ℝ)) ((⇑(ϕ.toHomeomorph 1))^[k] x))
            (ϕ (t - (k : ℝ)) ((⇑(ϕ.toHomeomorph 1))^[k] x')) := by
        rw [flow_iterate_eq_natCast, flow_iterate_eq_natCast, ← ϕ.map_add, ← ϕ.map_add,
          sub_add_cancel]
      exact heq ▸ (le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc _ _)
        (mem_image_of_mem _ hs)).trans
        (Dynamics.le_dynDist_of_lt (⇑(ϕ.toHomeomorph 1)) (flowBowenDistIcc ϕ d 1) hk x x')

/-- **Time-$1$ identity for flow topological entropy**:
$\mathrm{topEntropyFlow}(\phi) = \mathrm{topEntropyHomeo}(\phi_1)$. -/
theorem topEntropyFlow_eq_topEntropyHomeo_one {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ϕ : Flow ℝ X) :
    topEntropyFlow ϕ = topEntropyHomeo (ϕ.toHomeomorph 1) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  let d₁ := flowBowenDistIcc ϕ d 1
  have hd₁ : TopologicalSpace.IsCompatibleMetric d₁ := isCompatibleMetric_flowBowenDistIcc ϕ hd 1
  rw [topEntropyFlow_eq_sSup_flowPartScaleEntropy ϕ hd,
    topEntropyHomeo_eq_sSup_partScaleEntropy (ϕ.toHomeomorph 1) hd₁]
  congr 1; ext v; simp only [mem_image, mem_Ioi]
  refine exists_congr fun ε ↦ and_congr_right fun hε ↦ ?_
  have heq : flowPartScaleEntropy ϕ d ε = partScaleEntropy (⇑(ϕ.toHomeomorph 1)) d₁ ε :=
    tendsto_nhds_unique (tendsto_log_partEps_flowBowenDistIcc_nat_div_atTop ϕ hd hε)
      ((tendsto_log_partEps_dynDist_div_atTop (ϕ.toHomeomorph 1).continuous hd₁ hε).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ by rw [dynDist_one_flowBowenDistIcc_eq ϕ hd hn]))
  rw [heq]

/-- Negative time-rescaling identity for `flowBowenDistIcc`:
$d^{\phi_N}_{[0, T]}(x, x') = d^\phi_{[0, -NT]}(\phi_{NT} x, \phi_{NT} x')$ when $N < 0$ and
$T > 0$. -/
theorem flowBowenDistIcc_rescaled_neg {X : Type u} [TopologicalSpace X]
    (ϕ ϕ_N : Flow ℝ X) {N T : ℝ} (hN_neg : N < 0) (hT : 0 < T)
    (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x) {d : X → X → ℝ}
    (hd : TopologicalSpace.IsCompatibleMetric d) (x x' : X) :
    flowBowenDistIcc ϕ_N d T x x' =
      flowBowenDistIcc ϕ d ((-N) * T) (ϕ (N * T) x) (ϕ (N * T) x') := by
  have hpos : 0 < -N := neg_pos.mpr hN_neg
  refine le_antisymm ((flowBowenDistIcc_le_iff ϕ_N hd).mpr fun t ht ↦ ?_)
    ((flowBowenDistIcc_le_iff ϕ hd).mpr fun s hs ↦ ?_)
  · rw [max_eq_left hT.le] at ht; rw [hϕ_N, hϕ_N]
    let s : ℝ := (-N) * T + N * t
    have hs_mem : s ∈ Icc 0 (max ((-N) * T) 0) :=
      ⟨by dsimp [s]; nlinarith [ht.1, ht.2],
        (by dsimp [s]; nlinarith [ht.1] : s ≤ (-N) * T).trans (le_max_left _ _)⟩
    have heq : d (ϕ (N * t) x) (ϕ (N * t) x') = d (ϕ s (ϕ (N * T) x)) (ϕ s (ϕ (N * T) x')) := by
      rw [← ϕ.map_add, ← ϕ.map_add, show s + N * T = N * t by dsimp [s]; ring]
    exact heq ▸ le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc _ _) (mem_image_of_mem _ hs_mem)
  · rw [max_eq_left (mul_nonneg hpos.le hT.le)] at hs
    let t : ℝ := T + s / N
    have ht_mem : t ∈ Icc 0 (max T 0) := by
      have h1 : (-T) ≤ s / N := (le_div_iff_of_neg hN_neg).mpr (by linarith [hs.2])
      have h2 : s / N ≤ 0 := div_nonpos_of_nonneg_of_nonpos hs.1 hN_neg.le
      exact ⟨by dsimp [t]; linarith, (by dsimp [t]; linarith : t ≤ T).trans (le_max_left T 0)⟩
    have heq : d (ϕ s (ϕ (N * T) x)) (ϕ s (ϕ (N * T) x')) = d (ϕ_N t x) (ϕ_N t x') := by
      rw [← ϕ.map_add, ← ϕ.map_add, hϕ_N, hϕ_N]
      have hmul : s + N * T = N * t := by
        dsimp [t]; rw [mul_add, mul_div_cancel₀ s hN_neg.ne, add_comm]
      rw [hmul]
    exact heq ▸ le_csSup (bddAbove_image_flow ϕ_N hd isCompact_Icc x x')
      (mem_image_of_mem _ ht_mem)

/-- Positive time-rescaling identity for `flowBowenDistIcc`:
$d^{\phi_N}_{[0, T]} = d^\phi_{[0, N T]}$ when $N > 0$ and $T > 0$. -/
theorem flowBowenDistIcc_rescaled_pos {X : Type u} [TopologicalSpace X]
    (ϕ ϕ_N : Flow ℝ X) {N T : ℝ} (hN_pos : 0 < N) (hT : 0 < T)
    (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x) {d : X → X → ℝ}
    (hd : TopologicalSpace.IsCompatibleMetric d) :
    flowBowenDistIcc ϕ_N d T = flowBowenDistIcc ϕ d (N * T) :=
  funext₂ fun x x' ↦ le_antisymm
    ((flowBowenDistIcc_le_iff ϕ_N hd).mpr fun t ht ↦ by
      rw [max_eq_left hT.le] at ht; rw [hϕ_N, hϕ_N]
      exact le_csSup (bddAbove_image_flow ϕ hd isCompact_Icc x x') (mem_image_of_mem _
        ⟨mul_nonneg hN_pos.le ht.1,
          (mul_le_mul_of_nonneg_left ht.2 hN_pos.le).trans (le_max_left _ _)⟩))
    ((flowBowenDistIcc_le_iff ϕ hd).mpr fun s hs ↦ by
      rw [max_eq_left (mul_nonneg hN_pos.le hT.le)] at hs
      let t : ℝ := s / N
      have ht : t ∈ Icc 0 (max T 0) :=
        ⟨div_nonneg hs.1 hN_pos.le,
          ((div_le_iff₀ hN_pos).mpr (by linarith [hs.2])).trans (le_max_left T 0)⟩
      have heq : d (ϕ s x) (ϕ s x') = d (ϕ_N t x) (ϕ_N t x') := by
        rw [hϕ_N, hϕ_N]; dsimp [t]; rw [mul_div_cancel₀ s hN_pos.ne']
      exact heq ▸ le_csSup (bddAbove_image_flow ϕ_N hd isCompact_Icc x x')
        (mem_image_of_mem _ ht))

/-- **Sharp scale-entropy law for rescaled flows**:
`flowPartScaleEntropy ϕ_N d ε = |N| * flowPartScaleEntropy ϕ d ε` for all $N \in \mathbb{R}$. -/
theorem flowPartScaleEntropy_rescaled_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ ϕ_N : Flow ℝ X) {N : ℝ} (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    flowPartScaleEntropy ϕ_N d ε = |N| * flowPartScaleEntropy ϕ d ε := by
  rcases lt_trichotomy N 0 with hN_neg | rfl | hN_pos
  · have hpos : 0 < -N := neg_pos.mpr hN_neg
    rw [abs_of_neg hN_neg]
    have hbowen : ∀ {T : ℝ}, 0 < T →
        partEps (flowBowenDistIcc ϕ_N d T) ε = partEps (flowBowenDistIcc ϕ d ((-N) * T)) ε :=
      fun {T} hT ↦ by
        let e : X ≃ₜ X := ϕ.toHomeomorph (N * T)
        have hdist := flowBowenDistIcc_rescaled_neg ϕ ϕ_N hN_neg hT hϕ_N hd
        exact le_antisymm
          (partEps_le_of_imp_le (isCompatibleMetric_flowBowenDistIcc ϕ hd ((-N) * T)) hε (g := e)
            fun x x' h ↦ (hdist x x').trans_le h)
          (partEps_le_of_imp_le (isCompatibleMetric_flowBowenDistIcc ϕ_N hd T) hε (g := e.symm)
            fun y y' h ↦ by
              have hd_eq := hdist (e.symm y) (e.symm y')
              change _ = flowBowenDistIcc ϕ d ((-N) * T) (e (e.symm y)) (e (e.symm y')) at hd_eq
              rw [e.apply_symm_apply, e.apply_symm_apply] at hd_eq
              exact hd_eq.symm.trans_le h)
    refine tendsto_nhds_unique (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      ((((tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp
        (Tendsto.const_mul_atTop hpos tendsto_id)).const_mul (-N)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with T hT
    dsimp only [Function.comp_apply]; rw [hbowen hT]
    have hmul : -N * (Real.log (partEps (flowBowenDistIcc ϕ d (-N * T)) ε : ℝ) / (-N * T)) =
        Real.log (partEps (flowBowenDistIcc ϕ d (-N * T)) ε : ℝ) / T := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hpos.ne']
    exact hmul
  · rw [abs_zero, zero_mul]
    have hconst : ∀ {T : ℝ}, 0 < T → flowBowenDistIcc ϕ_N d T = d := fun {T} _ ↦
      funext₂ fun x x' ↦ le_antisymm ((flowBowenDistIcc_le_iff ϕ_N hd).mpr fun t _ ↦ by
          simp_rw [hϕ_N, zero_mul, ϕ.map_zero_apply]; exact le_rfl)
        (by
          have hle : d (ϕ_N 0 x) (ϕ_N 0 x') ≤ flowBowenDistIcc ϕ_N d T x x' := by
            rw [flowBowenDistIcc_def, flowBowenDist_def]
            exact le_csSup (bddAbove_image_flow ϕ_N hd isCompact_Icc x x')
              (mem_image_of_mem _ ⟨le_rfl, le_max_right T 0⟩)
          simpa [hϕ_N, zero_mul, ϕ.map_zero_apply] using hle)
    exact tendsto_nhds_unique (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      (((tendsto_const_nhds (x := Real.log (partEps d ε : ℝ))).div_atTop tendsto_id).congr'
        ((eventually_gt_atTop 0).mono fun T hT ↦ by dsimp only; rw [hconst hT]; rfl))
  · rw [abs_of_pos hN_pos]
    refine tendsto_nhds_unique (tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      ((((tendsto_log_partEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp
        (Tendsto.const_mul_atTop hN_pos tendsto_id)).const_mul N).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with T hT
    dsimp only [Function.comp_apply]
    rw [flowBowenDistIcc_rescaled_pos ϕ ϕ_N hN_pos hT hϕ_N hd]
    have hmul : N * (Real.log (partEps (flowBowenDistIcc ϕ d (N * T)) ε : ℝ) / (N * T)) =
        Real.log (partEps (flowBowenDistIcc ϕ d (N * T)) ε : ℝ) / T := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hN_pos.ne']
    exact hmul

/-- **Sharp $|N|$-scaling law for topological entropy of rescaled flows**:
$\mathrm{topEntropyFlow}(\phi_N) = \mathrm{ENNReal.ofReal}(|N|) \cdot
\mathrm{topEntropyFlow}(\phi)$ for every $N \in \mathbb{R}$. -/
theorem topEntropyFlow_rescaled_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ϕ ϕ_N : Flow ℝ X) {N : ℝ}
    (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x) :
    topEntropyFlow ϕ_N = ENNReal.ofReal |N| * topEntropyFlow ϕ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  rw [topEntropyFlow_eq_sSup_flowPartScaleEntropy ϕ_N hd,
    topEntropyFlow_eq_sSup_flowPartScaleEntropy ϕ hd]
  by_cases hN0 : N = 0
  · subst hN0; simp only [abs_zero, ENNReal.ofReal_zero, zero_mul]
    refine nonpos_iff_eq_zero.mp <| sSup_le ?_
    rintro _ ⟨ε, hε, rfl⟩
    dsimp only
    rw [flowPartScaleEntropy_rescaled_eq ϕ ϕ_N hϕ_N hd hε, abs_zero, zero_mul,
      ENNReal.ofReal_zero]
  · rw [ENNReal.mul_sSup]
    refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
    · rintro _ ⟨ε, hε, rfl⟩
      dsimp only
      rw [flowPartScaleEntropy_rescaled_eq ϕ ϕ_N hϕ_N hd hε, ENNReal.ofReal_mul (abs_nonneg N)]
      exact le_iSup₂
        (f := fun y (_ : y ∈ (fun r ↦ ENNReal.ofReal (flowPartScaleEntropy ϕ d r)) '' Ioi 0) ↦
          ENNReal.ofReal |N| * y)
        (ENNReal.ofReal (flowPartScaleEntropy ϕ d ε)) ⟨ε, hε, rfl⟩
    · rintro _ ⟨ε, hε, rfl⟩
      dsimp only
      rw [← ENNReal.ofReal_mul (abs_nonneg N),
        ← flowPartScaleEntropy_rescaled_eq ϕ ϕ_N hϕ_N hd hε]
      exact le_sSup ⟨ε, hε, rfl⟩

/-- **Counterexample to unguarded signed rescaling at $N = -1$** on the unit suspension of the
full two-shift. -/
theorem exists_flow_neg_iterate_scaleEntropy_ne :
    let σ := Dynamics.twoSidedShift Bool
    let X := σ.SuspensionSpace
    let ϕ := σ.suspensionFlow
    let ϕ_neg : Flow ℝ X := ϕ.reverse
    CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧
      (∀ x : X, ∃ t : ℝ, ϕ t x ≠ x) ∧
      (∀ t x, ϕ_neg t x = ϕ ((-1 : ℝ) * t) x) ∧
      0 < topEntropyFlow ϕ ∧
      ∃ (d : X → X → ℝ) (_ : TopologicalSpace.IsCompatibleMetric d) (ε : ℝ),
        0 < ε ∧ 0 < flowPartScaleEntropy ϕ_neg d ε ∧
        flowPartScaleEntropy ϕ_neg d ε ≠ (-1 : ℝ) * flowPartScaleEntropy ϕ d ε := by
  dsimp only
  let σ := Dynamics.twoSidedShift Bool
  let X := σ.SuspensionSpace
  let ϕ := σ.suspensionFlow
  let ϕ_neg : Flow ℝ X := ϕ.reverse
  have hX_sc : SecondCountableTopology X :=
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap
      σ.isOpenMap_quotientMk_suspension isQuotientMap_quotient_mk').secondCountableTopology
  have hX_met : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have hnofix : ∀ z : X, ∃ t : ℝ, ϕ t z ≠ z := fun z ↦ by
    obtain ⟨⟨x, u⟩, ⟨_, rfl⟩, _⟩ := σ.existsUnique_rep_Ico z
    refine ⟨1 / 2, fun heq ↦ ?_⟩
    dsimp only [ϕ] at heq
    rw [Homeomorph.suspensionFlow_suspensionMk] at heq
    obtain ⟨k, _, hk2⟩ := Homeomorph.suspensionMk_eq_iff.mp heq
    have hk_eq : (k : ℝ) = -1 / 2 := by
      have h2 : u = u + 1 / 2 + (k : ℝ) := hk2
      linarith
    have h2 : (-2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (-2 : ℝ) * (k : ℝ) = 1)
    omega
  have hrev : ∀ t x, ϕ_neg t x = ϕ ((-1 : ℝ) * t) x := fun t x ↦ by simp [ϕ_neg]
  have hent_pos : 0 < topEntropyFlow ϕ := by
    have hle : topEntropyHomeo σ ≤ topEntropyFlow ϕ := by
      rw [topEntropyFlow_eq_topEntropyHomeo_one ϕ]
      let ι : (ℤ → Bool) → X := fun x ↦ σ.suspensionMk x 0
      have hι_cont : Continuous ι := by
        have hfun : ι = fun x ↦ Quotient.mk σ.suspensionSetoid (x, (0 : ℝ)) := by
          funext x; exact σ.suspensionMk_def x 0
        rw [hfun]
        exact continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
      have hι_inj : Injective ι := fun x x' heq ↦ by
        obtain ⟨k, hk1, hk2⟩ := Homeomorph.suspensionMk_eq_iff.mp heq
        have hk0 : k = 0 := by exact_mod_cast (by linarith : (k : ℝ) = 0)
        subst hk0; simpa using hk1.symm
      have hconj_ι : Semiconj ι (⇑σ) (⇑(ϕ.toHomeomorph 1)) := fun x ↦ by
        dsimp only [ι, ϕ]
        rw [Flow.toHomeomorph_apply, Homeomorph.suspensionFlow_suspensionMk,
          Homeomorph.suspensionMk_add_one]
      obtain ⟨dX, hdX⟩ := TopologicalSpace.exists_isCompatibleMetric X
      let dZ : (ℤ → Bool) → (ℤ → Bool) → ℝ := fun x x' ↦ dX (ι x) (ι x')
      have hdZ : TopologicalSpace.IsCompatibleMetric dZ :=
        hdX.comap (hι_cont.isClosedEmbedding hι_inj).isEmbedding
      rw [topEntropyHomeo_eq_sSup_partScaleEntropy σ hdZ,
        topEntropyHomeo_eq_sSup_partScaleEntropy (ϕ.toHomeomorph 1) hdX]
      apply sSup_le
      rintro _ ⟨ε, hε, rfl⟩
      refine le_trans ?_ (le_sSup ⟨ε, hε, rfl⟩)
      refine ENNReal.ofReal_le_ofReal <| le_of_tendsto_of_tendsto
        (tendsto_log_partEps_dynDist_div_atTop σ.continuous hdZ hε)
        (tendsto_log_partEps_dynDist_div_atTop (ϕ.toHomeomorph 1).continuous hdX hε) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have _ : Nonempty X := ⟨ι (fun _ ↦ false)⟩
      have hpart : partEps (Dynamics.dynDist (⇑σ) dZ n) ε ≤
          partEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) dX n) ε :=
        partEps_le_of_imp_le (hdX.dynDist (ϕ.toHomeomorph 1).continuous hn) hε (g := ι)
          fun x x' h ↦ (Dynamics.dynDist_le_iff hn).mpr fun i hi ↦ by
            have hd_i := (Dynamics.dynDist_le_iff hn).mp h i hi
            rw [← hconj_ι.iterate_right i x, ← hconj_ι.iterate_right i x'] at hd_i
            exact hd_i
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (partEps_pos (hdZ.dynDist σ.continuous hn) hε))
          (by exact_mod_cast hpart)) (Nat.cast_nonneg n)
    exact ((ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_eq
      topEntropyHomeo_twoSidedShift_bool.symm).trans_le hle
  obtain ⟨_, ⟨d, hd, ε, hε, rfl⟩, hpos_ent⟩ := exists_lt_of_lt_csSup
    (by
      obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_isCompatibleMetric X
      exact ⟨ENNReal.ofReal (flowPartScaleEntropy ϕ d₀ 1), d₀, hd₀, 1, zero_lt_one, rfl⟩)
    hent_pos
  have hse_pos : 0 < flowPartScaleEntropy ϕ d ε := ENNReal.ofReal_pos.mp hpos_ent
  have hneg_eq : flowPartScaleEntropy ϕ_neg d ε = flowPartScaleEntropy ϕ d ε := by
    simpa using flowPartScaleEntropy_rescaled_eq ϕ ϕ_neg hrev hd hε
  exact ⟨inferInstance, hX_met, hnofix, hrev, hent_pos, d, hd, ε, hε, by linarith, by linarith⟩

end FlowEntropy

end Papers.arxiv_2602_22643
