module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.Probability.Decision.OnlineRegret.AdaHedge
public import Papers.arxiv_2610_04600.LaplaceTree

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Dyadic Laplace Forest Mechanism and Post-Processing Kernels for `AO-Pri-BAI`

This module formalizes the forced-exploration schedule $\gamma_t = t^{-\alpha}$, the mixed played
sampling distribution $\hat{\lambda}_t$, the normalized $[0, 1]$ AdaHedge losses, the $\ell_1$-
sensitivity $m_T$ and pure $(\varepsilon, 0)$-differential privacy of the dyadic Laplace forest
mechanism `laplaceForestMechanism`, and the inductive round-by-round Markov kernels
`forestPrefixKernel` and `forestRunKernel` of Algorithm 1 (`AO-Pri-BAI`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04600.explorationGamma`, `Papers.arxiv_2610_04600.playedWeight`,
  `Papers.arxiv_2610_04600.playedPMF`, `Papers.arxiv_2610_04600.adaLoss`:
  forced exploration, mixed sampling design, and normalized $[0, 1]$ AdaHedge losses.
- `Papers.arxiv_2610_04600.ForestIdx`, `Papers.arxiv_2610_04600.rawForestSums`,
  `Papers.arxiv_2610_04600.l1_sensitivity_rawForestSums`,
  `Papers.arxiv_2610_04600.laplaceForestMechanism`,
  `Papers.arxiv_2610_04600.isDifferentiallyPrivate_laplaceForestMechanism`:
  dyadic Laplace forest mechanism and its $\ell_1$-sensitivity / $(\varepsilon, 0)$-DP guarantee.
- `Papers.arxiv_2610_04600.RoundPrefix`, `Papers.arxiv_2610_04600.forestRoundStepKernel`,
  `Papers.arxiv_2610_04600.forestPrefixKernel`, `Papers.arxiv_2610_04600.forestFinalKernel`,
  `Papers.arxiv_2610_04600.forestRunKernel`:
  inductive Markov kernels post-processing a noisy Laplace forest into Algorithm 1 trajectories.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Sections/methodology.tex`, Algorithm 1:
  `explorationGamma`, `playedWeight`, `playedPMF`, `adaLoss`, `forestRoundStepKernel`,
  `forestPrefixKernel`, `forestFinalKernel`, `forestRunKernel`.
- `Appendix/privacy_proof.tex`, lines 83–185: `rawForestSums`,
  `l1_sensitivity_rawForestSums`, `laplaceForestMechanism`,
  `isDifferentiallyPrivate_laplaceForestMechanism`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Forced Exploration, Played Design, and Normalized AdaHedge Losses -/

/-- Forced-exploration weight $\gamma_t = \min(1, \max(0, t^{-\alpha}))$, equal to $t^{-\alpha}$
for all $\alpha \ge 0$ and $t \ge 1$. -/
noncomputable def explorationGamma (α : ℝ) (t : ℕ) : ℝ :=
  min 1 (max 0 ((t : ℝ) ^ (-α)))

lemma explorationGamma_def (α : ℝ) (t : ℕ) :
    explorationGamma α t = min 1 (max 0 ((t : ℝ) ^ (-α))) := rfl

theorem explorationGamma_mem_Icc (α : ℝ) (t : ℕ) : explorationGamma α t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

theorem explorationGamma_eq_rpow {α : ℝ} (hα : 0 ≤ α) {t : ℕ} (ht : 1 ≤ t) :
    explorationGamma α t = (t : ℝ) ^ (-α) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hle1 : (t : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (neg_nonpos.mpr hα)
  have hnn : 0 ≤ (t : ℝ) ^ (-α) := Real.rpow_nonneg (by positivity) (-α)
  rw [explorationGamma_def, max_eq_right hnn, min_eq_right hle1]

/-- Mixed sampling design $\hat{\lambda}_{t, a} = (1 - \gamma_t) \lambda_{t, a} + \gamma_t / K$. -/
noncomputable def playedWeight {K : ℕ} (α : ℝ) (t : ℕ) (w : Fin K → ℝ) (a : Fin K) : ℝ :=
  (1 - explorationGamma α t) * w a + explorationGamma α t / (K : ℝ)

lemma playedWeight_def {K : ℕ} (α : ℝ) (t : ℕ) (w : Fin K → ℝ) (a : Fin K) :
    playedWeight α t w a =
      (1 - explorationGamma α t) * w a + explorationGamma α t / (K : ℝ) := rfl

theorem playedWeight_nonneg {K : ℕ} (α : ℝ) (t : ℕ) {w : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (a : Fin K) : 0 ≤ playedWeight α t w a := by
  obtain ⟨h0, h1⟩ := explorationGamma_mem_Icc α t
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hw a)) (div_nonneg h0 (Nat.cast_nonneg K))

theorem explorationGamma_div_le_playedWeight {K : ℕ} (α : ℝ) (t : ℕ) {w : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (a : Fin K) :
    explorationGamma α t / (K : ℝ) ≤ playedWeight α t w a := by
  rw [playedWeight_def]
  linarith [mul_nonneg (sub_nonneg.mpr (explorationGamma_mem_Icc α t).2) (hw a)]

theorem isProbDist_playedWeight {K : ℕ} [NeZero K] (α : ℝ) (t : ℕ) {w : Fin K → ℝ}
    (hw : IsProbDist w) : IsProbDist (playedWeight α t w) := by
  refine isProbDist_iff.mpr ⟨playedWeight_nonneg α t hw.nonneg, ?_⟩
  simp_rw [playedWeight_def, Finset.sum_add_distrib, ← Finset.mul_sum, hw.sum_eq_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [mul_div_cancel₀ _ hK0]
  ring

/-- `PMF (Fin K)` corresponding to the mixed played distribution $\hat{\lambda}_t$. -/
noncomputable def playedPMF {K : ℕ} [NeZero K] (α : ℝ) (t : ℕ) (w : Fin K → ℝ)
    (hw : IsProbDist w) : PMF (Fin K) :=
  (isProbDist_playedWeight α t hw).toPMF

@[simp]
lemma toReal_playedPMF_apply {K : ℕ} [NeZero K] (α : ℝ) (t : ℕ) {w : Fin K → ℝ}
    (hw : IsProbDist w) (a : Fin K) :
    (playedPMF α t w hw a).toReal = playedWeight α t w a :=
  (isProbDist_playedWeight α t hw).toReal_toPMF_apply a

/-- Normalized $[0, 1]$-valued AdaHedge loss
$\ell_{t, a} = 1 - \varepsilon^{-1} d_\varepsilon^{\mathrm{Ber}}(\theta'_{t, a}, m_{a, t-1})$. -/
noncomputable def adaLoss {K : ℕ} (ε : ℝ) (θ_chal m : Fin K → ℝ) (a : Fin K) : ℝ :=
  @ite _ (0 < ε) (Classical.dec _) (1 - bernoulliDiv ε (θ_chal a) (m a) / ε) 0

lemma adaLoss_of_pos {K : ℕ} {ε : ℝ} (hε : 0 < ε) (θ_chal m : Fin K → ℝ) (a : Fin K) :
    adaLoss ε θ_chal m a = 1 - bernoulliDiv ε (θ_chal a) (m a) / ε :=
  ite_eq_left hε

theorem adaLoss_mem_Icc {K : ℕ} {ε : ℝ} (hε : 0 < ε) {θ_chal m : Fin K → ℝ}
    (hθ : ∀ a, θ_chal a ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ paramSpace K) (a : Fin K) :
    adaLoss ε θ_chal m a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [adaLoss_of_pos hε]
  have hma := mem_paramSpace_iff.mp hm a
  have hnn := bernoulliDiv_nonneg hε.le hma (θ_chal a)
  have hle := bernoulliDiv_le_eps hε.le (hθ a) hma
  exact ⟨sub_nonneg.mpr ((div_le_one hε).mpr hle),
    sub_le_self 1 (div_nonneg hnn hε.le)⟩

/-! ### 2. Dyadic Laplace Forest Mechanism and $\ell_1$-Sensitivity -/

/-- Node coordinate $(a, u)$ in the $K$-arm dyadic Laplace forest of horizon $T$. -/
abbrev ForestIdx (K T : ℕ) := Fin K × TreeNode (treeDepth T)

/-- Raw subtree sum $S_{a, u}(r) = \sum_{s + 1 \in [\ell_u, r_u]} r_{a, s}$ on reward table $r$. -/
def rawForestSums {K T : ℕ} (r : RewardTable K T) (p : ForestIdx K T) : ℝ :=
  ∑ s ∈ Finset.univ.filter
    (fun s : Fin T ↦ s.val + 1 ∈ Set.Icc (nodeLeft p.2) (nodeRight p.2)),
    if r (tableCell p.1 s) then 1 else 0

lemma rawForestSums_def {K T : ℕ} (r : RewardTable K T) (p : ForestIdx K T) :
    rawForestSums r p =
      ∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ s.val + 1 ∈ Set.Icc (nodeLeft p.2) (nodeRight p.2)),
        if r (tableCell p.1 s) then 1 else 0 := rfl

/-- On neighboring reward tables $r, r'$, `rawForestSums` has $\ell_1$-sensitivity $\le m_T$. -/
theorem l1_sensitivity_rawForestSums {K T : ℕ} {r r' : RewardTable K T}
    (hAdj : InformationTheory.AdjacentDatasets r r') :
    ∑ p : ForestIdx K T, |rawForestSums r p - rawForestSums r' p| ≤ (treeHeight T : ℝ) := by
  obtain ⟨a₀, s₀, hEq⟩ := neighboringTables_iff_adjacentDatasets.mpr hAdj
  rw [Fintype.sum_prod_type]
  have harm_zero : ∀ a : Fin K, a ≠ a₀ →
      ∑ u : TreeNode (treeDepth T), |rawForestSums r (a, u) - rawForestSums r' (a, u)| = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have heq : rawForestSums r (a, u) = rawForestSums r' (a, u) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hEq a s (fun h ↦ ha (congrArg Prod.fst h))]
    simp [heq]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ harm_zero a ha) (by simp)]
  let activeNodes : Finset (TreeNode (treeDepth T)) :=
    Finset.univ.filter (fun u ↦ s₀.val + 1 ∈ Set.Icc (nodeLeft u) (nodeRight u))
  have hterm : ∀ u : TreeNode (treeDepth T),
      |rawForestSums r (a₀, u) - rawForestSums r' (a₀, u)| ≤
        if u ∈ activeNodes then 1 else 0 := by
    intro u
    by_cases hu : u ∈ activeNodes
    · rw [ite_eq_left hu]
      have hmem : s₀ ∈ Finset.univ.filter
          (fun s : Fin T ↦ s.val + 1 ∈ Set.Icc (nodeLeft u) (nodeRight u)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, (Finset.mem_filter.mp hu).2⟩
      have hdiff : rawForestSums r (a₀, u) - rawForestSums r' (a₀, u) =
          (if r (tableCell a₀ s₀) then (1 : ℝ) else 0) -
            (if r' (tableCell a₀ s₀) then 1 else 0) := by
        rw [rawForestSums_def, rawForestSums_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_single s₀ (fun s _ hs ↦ ?_) (fun h ↦ absurd hmem h)
        rw [hEq a₀ s (fun h ↦ hs (congrArg Prod.snd h)), sub_self]
      rw [hdiff]
      cases r (tableCell a₀ s₀) <;> cases r' (tableCell a₀ s₀) <;> norm_num
    · rw [ite_eq_right hu]
      have heq : rawForestSums r (a₀, u) = rawForestSums r' (a₀, u) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ s₀ := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          h ▸ (Finset.mem_filter.mp hs).2⟩)
        rw [hEq a₀ s (fun h ↦ hne (congrArg Prod.snd h))]
      simp [heq]
  have hs₀_mem : s₀.val + 1 ∈ Set.Icc 1 (2 ^ treeDepth T) :=
    ⟨Nat.succ_le_of_lt (Nat.zero_lt_succ _),
      (Nat.succ_le_of_lt s₀.isLt).trans (le_treeLeaves T)⟩
  calc ∑ u : TreeNode (treeDepth T), |rawForestSums r (a₀, u) - rawForestSums r' (a₀, u)|
      ≤ ∑ u : TreeNode (treeDepth T), if u ∈ activeNodes then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (activeNodes.card : ℝ) := by simp [activeNodes]
    _ = (treeHeight T : ℝ) := by
        exact_mod_cast (card_filter_mem_nodeInterval_eq hs₀_mem).trans (treeHeight_def T).symm

/-- Noisy Laplace forest mechanism adding $\mathrm{Lap}(m_T / \varepsilon)$ to `rawForestSums r`. -/
noncomputable def laplaceForestMechanism (K T : ℕ) (ε : ℝ) (r : RewardTable K T) :
    Measure (ForestIdx K T → ℝ) :=
  InformationTheory.laplacePiMeasure (rawForestSums r) (laplaceScale ε T)

lemma laplaceForestMechanism_def (K T : ℕ) (ε : ℝ) (r : RewardTable K T) :
    laplaceForestMechanism K T ε r =
      InformationTheory.laplacePiMeasure (rawForestSums r) (laplaceScale ε T) := rfl

/-- The noisy Laplace forest mechanism `laplaceForestMechanism K T ε` is $(\varepsilon, 0)$-DP. -/
theorem isDifferentiallyPrivate_laplaceForestMechanism (K T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate (laplaceForestMechanism K T ε) ε 0 := by
  have hm : (0 : ℝ) < (treeHeight T : ℝ) := Nat.cast_pos.mpr (treeHeight_pos T)
  exact InformationTheory.isDifferentiallyPrivate_laplaceMechanism hm hε
    fun _ _ hAdj ↦ l1_sensitivity_rawForestSums hAdj

/-! ### 3. Measurability of AdaHedge Forecaster Weights -/

private lemma measurable_adaHedgeWeight {E : Type*} [Fintype E] {X : Type*}
    [MeasurableSpace X] {Δ : X → ℝ} {L : X → E → ℝ} (hΔ : Measurable Δ)
    (hL : ∀ e, Measurable fun x ↦ L x e) (e : E) :
    Measurable fun x ↦ adaHedgeWeight (Δ x) (L x) e := by
  classical
  have hmem : ∀ b : E, MeasurableSet {x : X | b ∈ adaHedgeLeaders (L x)} := fun b ↦ by
    have heq : {x : X | b ∈ adaHedgeLeaders (L x)} = ⋂ e' : E, {x : X | L x b ≤ L x e'} := by
      ext x; simp
    rw [heq]; exact MeasurableSet.iInter fun e' ↦ measurableSet_le (hL b) (hL e')
  have hcard : Measurable fun x : X ↦ ((adaHedgeLeaders (L x)).card : ℝ) := by
    have heq : (fun x : X ↦ ((adaHedgeLeaders (L x)).card : ℝ)) =
        fun x ↦ ∑ b : E, Set.indicator {y | b ∈ adaHedgeLeaders (L y)} (fun _ ↦ (1 : ℝ)) x := by
      ext x
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
        Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq]; exact Finset.measurable_sum _ fun b _ ↦ measurable_const.indicator (hmem b)
  have hposBranch : Measurable fun x : X ↦
      Real.exp (-(Real.log (Fintype.card E) / Δ x) * L x e) /
        ∑ b : E, Real.exp (-(Real.log (Fintype.card E) / Δ x) * L x b) := by
    refine (Real.measurable_exp.comp ((measurable_const.div hΔ).neg.mul (hL e))).div ?_
    exact Finset.measurable_sum _ fun b _ ↦
      Real.measurable_exp.comp ((measurable_const.div hΔ).neg.mul (hL b))
  have hnonposBranch : Measurable fun x : X ↦
      if e ∈ adaHedgeLeaders (L x) then 1 / ((adaHedgeLeaders (L x)).card : ℝ) else 0 :=
    Measurable.ite (hmem e) (measurable_const.div hcard) measurable_const
  have heq : (fun x ↦ adaHedgeWeight (Δ x) (L x) e) = fun x ↦
      if Δ x ≤ 0 then
        if e ∈ adaHedgeLeaders (L x) then 1 / ((adaHedgeLeaders (L x)).card : ℝ) else 0
      else
        Real.exp (-(Real.log (Fintype.card E) / Δ x) * L x e) /
          ∑ b : E, Real.exp (-(Real.log (Fintype.card E) / Δ x) * L x b) := by
    ext x; rw [adaHedgeWeight_def]
  rw [heq]; exact Measurable.ite (measurableSet_le hΔ measurable_const) hnonposBranch hposBranch

private lemma measurable_finset_inf' {E : Type*} {X : Type*} [MeasurableSpace X]
    (s : Finset E) (hs : s.Nonempty) {f : X → E → ℝ} (hf : ∀ e, Measurable fun x ↦ f x e) :
    Measurable fun x ↦ s.inf' hs (f x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.inf'_singleton]; exact hf a
  | cons a t _ hne ih => simp_rw [Finset.inf'_cons hne]; exact (hf a).min ih

private lemma measurable_adaHedgeMixGap {E : Type*} [Fintype E] [Nonempty E] {X : Type*}
    [MeasurableSpace X] {Δ : X → ℝ} {L ℓ : X → E → ℝ} (hΔ : Measurable Δ)
    (hL : ∀ e, Measurable fun x ↦ L x e) (hℓ : ∀ e, Measurable fun x ↦ ℓ x e) :
    Measurable fun x ↦ adaHedgeMixGap (Δ x) (L x) (ℓ x) := by
  classical
  have hw : ∀ e, Measurable fun x ↦ adaHedgeWeight (Δ x) (L x) e :=
    measurable_adaHedgeWeight hΔ hL
  have hh : Measurable fun x ↦ adaHedgeHedgeLoss (Δ x) (L x) (ℓ x) := by
    simp_rw [adaHedgeHedgeLoss_def]
    exact Finset.measurable_sum _ fun e _ ↦ (hw e).mul (hℓ e)
  have hmemSet : ∀ S : Finset E, MeasurableSet {x : X | adaHedgeLeaders (L x) = S} := fun S ↦ by
    have heq : {x : X | adaHedgeLeaders (L x) = S} =
        ⋂ b : E, if b ∈ S then {x | ∀ e', L x b ≤ L x e'} else {x | ∀ e', L x b ≤ L x e'}ᶜ := by
      ext x
      simp only [Finset.ext_iff, mem_adaHedgeLeaders_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
      · specialize h b; split_ifs with hb
        · exact h.mpr hb
        · simpa [hb] using h
      · specialize h b; split_ifs at h with hb
        · exact ⟨fun _ ↦ hb, fun _ ↦ h⟩
        · exact ⟨fun hx ↦ absurd hx h, fun hb' ↦ absurd hb' hb⟩
    rw [heq]; refine MeasurableSet.iInter fun b ↦ ?_
    have hb_set : MeasurableSet {x : X | ∀ e', L x b ≤ L x e'} := by
      have : {x : X | ∀ e', L x b ≤ L x e'} = ⋂ e' : E, {x | L x b ≤ L x e'} := by ext x; simp
      rw [this]; exact MeasurableSet.iInter fun e' ↦ measurableSet_le (hL b) (hL e')
    split_ifs <;> [exact hb_set; exact hb_set.compl]
  have hinfLeader : Measurable fun x : X ↦
      (adaHedgeLeaders (L x)).inf' (adaHedgeLeaders_nonempty (L x)) (ℓ x) := by
    let valS (S : Finset E) (x : X) : ℝ :=
      if hS : S.Nonempty then S.inf' hS (ℓ x) else 0
    have hvalS : ∀ S, Measurable (valS S) := fun S ↦ by
      dsimp only [valS]; split_ifs with hS
      · exact measurable_finset_inf' S hS hℓ
      · exact measurable_const
    have heq : (fun x : X ↦ (adaHedgeLeaders (L x)).inf' (adaHedgeLeaders_nonempty (L x)) (ℓ x)) =
        fun x ↦ ∑ S : Finset E, Set.indicator {y | adaHedgeLeaders (L y) = S} (valS S) x := by
      ext x
      rw [Finset.sum_eq_single (adaHedgeLeaders (L x))]
      · simp [valS, adaHedgeLeaders_nonempty (L x)]
      · intro S _ hS; simp [hS.symm]
      · simp
    rw [heq]
    exact Finset.measurable_sum _ fun S _ ↦ (hvalS S).indicator (hmemSet S)
  have hexpBranch : Measurable fun x : X ↦
      -(1 / (Real.log (Fintype.card E) / Δ x)) *
        Real.log (∑ e : E, adaHedgeWeight (Δ x) (L x) e *
          Real.exp (-(Real.log (Fintype.card E) / Δ x) * ℓ x e)) := by
    refine ((measurable_const.div (measurable_const.div hΔ)).neg).mul (Real.measurable_log.comp ?_)
    exact Finset.measurable_sum _ fun e _ ↦
      (hw e).mul (Real.measurable_exp.comp ((measurable_const.div hΔ).neg.mul (hℓ e)))
  have hm : Measurable fun x : X ↦ adaHedgeMixLoss (Δ x) (L x) (ℓ x) := by
    simp_rw [adaHedgeMixLoss_def]
    exact Measurable.ite
      ((measurableSet_le hΔ measurable_const).union (MeasurableSet.const _))
      hinfLeader hexpBranch
  simp_rw [adaHedgeMixGap_def]
  exact hh.sub hm

private lemma measurable_adaHedgeCumGap {E : Type*} [Fintype E] [Nonempty E] {X : Type*}
    [MeasurableSpace X] {ℓ : X → ℕ → E → ℝ}
    (hℓ : ∀ t e, Measurable fun x ↦ ℓ x t e) :
    ∀ t, Measurable fun x ↦ adaHedgeCumGap (ℓ x) t
  | 0 => by simp_rw [adaHedgeCumGap_zero]; exact measurable_const
  | t + 1 => by
    simp_rw [adaHedgeCumGap_succ]
    have ih := measurable_adaHedgeCumGap hℓ t
    have hcum : ∀ e, Measurable fun x ↦ cumExpertLoss (ℓ x) t e := fun e ↦ by
      simp_rw [cumExpertLoss_def]; exact Finset.measurable_sum _ fun s _ ↦ hℓ s e
    exact ih.add (measurable_adaHedgeMixGap ih hcum (fun e ↦ hℓ t e))

lemma measurable_adaHedgeForecaster_toReal {E : Type*} [Fintype E] [Nonempty E]
    {X : Type*} [MeasurableSpace X] {ℓ : X → ℕ → E → ℝ}
    (hℓ : ∀ t e, Measurable fun x ↦ ℓ x t e) (t : ℕ) (e : E) :
    Measurable fun x ↦ (adaHedgeForecaster (ℓ x) t e).toReal := by
  simp_rw [adaHedgeForecaster_def, adaHedgeDist_apply_toReal]
  have hcum : ∀ b, Measurable fun x ↦ cumExpertLoss (ℓ x) t b := fun b ↦ by
    simp_rw [cumExpertLoss_def]; exact Finset.measurable_sum _ fun s _ ↦ hℓ s b
  exact measurable_adaHedgeWeight (measurable_adaHedgeCumGap hℓ t) hcum e

/-! ### 4. Inductive Round Prefixes and Forest Kernels -/

/-- One-round draw $(\theta'_t, A_{t-1}) \in \mathbb{R}^K \times [K]$ of `AO-Pri-BAI`. -/
abbrev RoundDraw (K : ℕ) := (Fin K → ℝ) × Fin K

/-- Recursive $k$-round draw prefix `((), (\theta'_1, A_0), ..., (\theta'_k, A_{k-1}))`. -/
@[reducible]
def RoundPrefix (K : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => RoundPrefix K k × RoundDraw K

@[reducible]
instance instMeasurableSpaceRoundPrefix (K : ℕ) : (k : ℕ) → MeasurableSpace (RoundPrefix K k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => @MeasurableSpace.prod _ _ (instMeasurableSpaceRoundPrefix K k) inferInstance

/-- Extract the $i$-th round draw $(\theta'_{i+1}, A_i)$ from `RoundPrefix K k`. -/
def prefixDraw {K : ℕ} : {k : ℕ} → RoundPrefix K k → Fin k → RoundDraw K
  | 0, _, i => i.elim0
  | k + 1, (pre, d), i =>
    if h : i.val < k then prefixDraw pre ⟨i.val, h⟩ else d

lemma measurable_prefixDraw {K : ℕ} :
    ∀ {k : ℕ} (i : Fin k), Measurable fun pre : RoundPrefix K k ↦ prefixDraw pre i
  | 0, i => i.elim0
  | k + 1, i => by
    by_cases h : i.val < k
    · have heq : (fun pre : RoundPrefix K k × RoundDraw K ↦ prefixDraw pre i) =
          fun pre ↦ prefixDraw pre.1 ⟨i.val, h⟩ := by ext ⟨pre, d⟩ : 1; simp [prefixDraw, h]
      rw [heq]; exact (measurable_prefixDraw ⟨i.val, h⟩).comp measurable_fst
    · have heq : (fun pre : RoundPrefix K k × RoundDraw K ↦ prefixDraw pre i) = Prod.snd := by
        ext ⟨pre, d⟩ : 1; simp [prefixDraw, h]
      rw [heq]; exact measurable_snd

/-- Challenger sequence $(\theta'_1, \dots, \theta'_k)$ extracted from `RoundPrefix K k`. -/
def prefixChallenger {K k : ℕ} (pre : RoundPrefix K k) (i : Fin k) : Fin K → ℝ :=
  (prefixDraw pre i).1

/-- Action sequence $(A_0, \dots, A_{k-1})$ extracted from `RoundPrefix K k`. -/
def prefixAction {K k : ℕ} (pre : RoundPrefix K k) (i : Fin k) : Fin K :=
  (prefixDraw pre i).2

@[simp]
lemma prefixAction_snoc_castSucc {K k : ℕ} (pre : RoundPrefix K k) (d : RoundDraw K)
    (i : Fin k) : prefixAction (k := k + 1) (pre, d) i.castSucc = prefixAction pre i := by
  simp [prefixAction, prefixDraw, i.isLt]

@[simp]
lemma prefixAction_snoc_last {K k : ℕ} (pre : RoundPrefix K k) (d : RoundDraw K) :
    prefixAction (k := k + 1) (pre, d) (Fin.last k) = d.2 := by
  simp [prefixAction, prefixDraw]

@[simp]
lemma prefixChallenger_snoc_castSucc {K k : ℕ} (pre : RoundPrefix K k) (d : RoundDraw K)
    (i : Fin k) : prefixChallenger (k := k + 1) (pre, d) i.castSucc = prefixChallenger pre i := by
  simp [prefixChallenger, prefixDraw, i.isLt]

@[simp]
lemma prefixChallenger_snoc_last {K k : ℕ} (pre : RoundPrefix K k) (d : RoundDraw K) :
    prefixChallenger (k := k + 1) (pre, d) (Fin.last k) = d.1 := by
  simp [prefixChallenger, prefixDraw]

/-- Pull count of arm $a$ across the $k$ actions of `pre : RoundPrefix K k`. -/
def prefixPullCount {K k : ℕ} (pre : RoundPrefix K k) (a : Fin K) : ℕ :=
  (Finset.univ.filter (fun i : Fin k ↦ prefixAction pre i = a)).card

lemma prefixPullCount_def {K k : ℕ} (pre : RoundPrefix K k) (a : Fin K) :
    prefixPullCount pre a =
      (Finset.univ.filter (fun i : Fin k ↦ prefixAction pre i = a)).card := rfl

lemma measurable_prefixAction_tuple {K : ℕ} (k : ℕ) :
    Measurable (fun pre : RoundPrefix K k ↦ prefixAction pre) :=
  Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_prefixDraw i)

lemma measurableSet_prefixAction_pred {K k : ℕ} (P : (Fin k → Fin K) → Prop) :
    MeasurableSet {pre : RoundPrefix K k | P (prefixAction pre)} :=
  (Set.toFinite {A : Fin k → Fin K | P A}).measurableSet.preimage (measurable_prefixAction_tuple k)

lemma measurable_from_fintype_addCommMonoid {α β γ : Type*} [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [AddCommMonoid γ] [MeasurableSpace γ] [MeasurableAdd₂ γ]
    {g : α → β} (hg : Measurable g) {f : α → β → γ}
    (hf : ∀ b, Measurable fun x ↦ f x b) :
    Measurable fun x ↦ f x (g x) := by
  classical
  cases nonempty_fintype β
  have heq : (fun x ↦ f x (g x)) =
      fun x ↦ ∑ b : β, Set.indicator {y | g y = b} (fun y ↦ f y b) x := by
    ext x
    rw [Finset.sum_eq_single (g x)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  rw [heq]
  exact Finset.measurable_sum _ fun b _ ↦ (hf b).indicator ((measurableSet_singleton b).preimage hg)

/-- Private prefix sum $\tilde{S}_{a, k}$ read from noisy forest `y` and prefix `pre`. -/
def forestNoisySum {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k) (a : Fin K) : ℝ :=
  ∑ u ∈ prefixNodes (treeDepth T) (prefixPullCount pre a), y (a, u)

lemma forestNoisySum_def {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k)
    (a : Fin K) :
    forestNoisySum y pre a =
      ∑ u ∈ prefixNodes (treeDepth T) (prefixPullCount pre a), y (a, u) := rfl

/-- Private empirical mean $m_{a, k}$ read from noisy forest `y` and prefix `pre`. -/
noncomputable def forestPrivMean {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k)
    (a : Fin K) : ℝ :=
  privMeanEst (forestNoisySum y pre a) (prefixPullCount pre a)

lemma forestPrivMean_def {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k)
    (a : Fin K) :
    forestPrivMean y pre a = privMeanEst (forestNoisySum y pre a) (prefixPullCount pre a) := rfl

lemma forestPrivMean_mem_paramSpace {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k) :
    forestPrivMean y pre ∈ paramSpace K :=
  mem_paramSpace_iff.mpr fun _ ↦ privMeanEst_mem_Ioo _ _

lemma measurable_forestPrivMean {K T k : ℕ} (a : Fin K) :
    Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ forestPrivMean p.1 p.2 a := by
  refine measurable_from_fintype_addCommMonoid
    (g := fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ prefixAction p.2)
    ((measurable_prefixAction_tuple k).comp measurable_snd)
    (f := fun p A ↦ privMeanEst
      (∑ u ∈ prefixNodes (treeDepth T) (Finset.univ.filter (fun i : Fin k ↦ A i = a)).card,
        p.1 (a, u))
      (Finset.univ.filter (fun i : Fin k ↦ A i = a)).card) fun A ↦ ?_
  set N := (Finset.univ.filter (fun i : Fin k ↦ A i = a)).card
  simp_rw [privMeanEst_eq, clipToCount_def]
  have hsum : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
      ∑ u ∈ prefixNodes (treeDepth T) N, p.1 (a, u) :=
    Finset.measurable_sum _ fun u _ ↦ (measurable_pi_apply (a, u)).comp measurable_fst
  exact (measurable_const.add (measurable_const.min (measurable_const.max hsum))).div
    measurable_const

/-- Running private mean $m_{\cdot, i}$ at step $i \le k$ structurally extracted from `pre`. -/
noncomputable def forestMeanAt {K T : ℕ} (y : ForestIdx K T → ℝ) :
    {k : ℕ} → RoundPrefix K k → ℕ → Fin K → ℝ
  | 0, (), _ => fun _ ↦ 1 / 2
  | k + 1, (pre, d), i =>
    if i ≤ k then forestMeanAt y pre i else forestPrivMean y (k := k + 1) (pre, d)

@[simp]
lemma forestMeanAt_zero {K T : ℕ} (y : ForestIdx K T → ℝ) (i : ℕ) :
    forestMeanAt y (k := 0) () i = fun _ ↦ 1 / 2 := rfl

lemma forestMeanAt_succ {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k)
    (d : RoundDraw K) (i : ℕ) :
    forestMeanAt y (k := k + 1) (pre, d) i =
      if i ≤ k then forestMeanAt y pre i else forestPrivMean y (k := k + 1) (pre, d) := rfl

@[simp]
lemma forestMeanAt_self {K T : ℕ} (y : ForestIdx K T → ℝ) :
    ∀ {k : ℕ} (pre : RoundPrefix K k), forestMeanAt y pre k = forestPrivMean y pre
  | 0, () => by ext a; simp [forestMeanAt, forestPrivMean, forestNoisySum, prefixPullCount]
  | k + 1, (pre, d) => by simp [forestMeanAt]

@[simp]
lemma forestMeanAt_snoc_of_le {K T k : ℕ} (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k)
    (d : RoundDraw K) {i : ℕ} (hi : i ≤ k) :
    forestMeanAt y (k := k + 1) (pre, d) i = forestMeanAt y pre i := by
  simp [forestMeanAt, hi]

lemma forestMeanAt_mem_paramSpace {K T : ℕ} (y : ForestIdx K T → ℝ) :
    ∀ {k : ℕ} (pre : RoundPrefix K k) (i : ℕ), forestMeanAt y pre i ∈ paramSpace K
  | 0, (), _ => mem_paramSpace_iff.mpr fun _ ↦ by simp [forestMeanAt]; norm_num
  | k + 1, (pre, d), i => by
    dsimp only [forestMeanAt]; split_ifs
    · exact forestMeanAt_mem_paramSpace y pre i
    · exact forestPrivMean_mem_paramSpace y (k := k + 1) (pre, d)

lemma measurable_forestMeanAt {K T : ℕ} :
    ∀ (k i : ℕ) (a : Fin K),
      Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ forestMeanAt p.1 p.2 i a
  | 0, _, _ => measurable_const
  | k + 1, i, a => by
    by_cases hi : i ≤ k
    · have heq : (fun p : (ForestIdx K T → ℝ) × (RoundPrefix K k × RoundDraw K) ↦
          forestMeanAt p.1 (k := k + 1) p.2 i a) =
          fun p ↦ forestMeanAt p.1 p.2.1 i a := by ext ⟨y, pre, d⟩; simp [forestMeanAt, hi]
      rw [heq]; exact (measurable_forestMeanAt k i a).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · have heq : (fun p : (ForestIdx K T → ℝ) × (RoundPrefix K k × RoundDraw K) ↦
          forestMeanAt p.1 (k := k + 1) p.2 i a) =
          fun p ↦ forestPrivMean p.1 (k := k + 1) p.2 a := by
        ext ⟨y, pre, d⟩; simp [forestMeanAt, hi]
      rw [heq]; exact measurable_forestPrivMean (k := k + 1) a

/-- Loss sequence $\ell_0, \dots, \ell_{k-1}$ generated by `y` and `pre : RoundPrefix K k`. -/
noncomputable def forestAdaLossSeq {K T k : ℕ} (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (i : ℕ) (a : Fin K) : ℝ :=
  if hi : i < k then
    adaLoss ε (prefixChallenger pre ⟨i, hi⟩) (forestMeanAt y pre i) a
  else 0

lemma forestAdaLossSeq_def {K T k : ℕ} (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (i : ℕ) (a : Fin K) :
    forestAdaLossSeq ε y pre i a =
      if hi : i < k then
        adaLoss ε (prefixChallenger pre ⟨i, hi⟩) (forestMeanAt y pre i) a
      else 0 := rfl

lemma measurable_forestAdaLossSeq {K T k : ℕ} (ε : ℝ) (i : ℕ) (a : Fin K) :
    Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
      forestAdaLossSeq ε p.1 p.2 i a := by
  by_cases hi : i < k
  · simp only [forestAdaLossSeq, hi, ↓reduceDIte]
    by_cases hε : 0 < ε
    · simp_rw [adaLoss_of_pos hε]
      refine measurable_const.sub ((measurable_bernoulliDiv hε.le ?_ ?_ ?_).div measurable_const)
      · exact ((measurable_pi_apply a).comp measurable_fst).comp
          ((measurable_prefixDraw ⟨i, hi⟩).comp measurable_snd)
      · exact measurable_forestMeanAt k i a
      · intro p; exact mem_paramSpace_iff.mp (forestMeanAt_mem_paramSpace _ _ _) a
    · have h0 : ∀ p : (ForestIdx K T → ℝ) × RoundPrefix K k,
          adaLoss ε (prefixChallenger p.2 ⟨i, hi⟩) (forestMeanAt p.1 p.2 i) a = 0 :=
        fun _ ↦ ite_eq_right hε
      simp_rw [h0]; exact measurable_const
  · simp only [forestAdaLossSeq, hi, ↓reduceDIte]; exact measurable_const

/-- AdaHedge design $\lambda_{k+1}$ computed from `y` and `pre : RoundPrefix K k`. -/
noncomputable def forestAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (a : Fin K) : ℝ :=
  (adaHedgeForecaster (forestAdaLossSeq ε y pre) k a).toReal

lemma forestAdaWeight_def {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (a : Fin K) :
    forestAdaWeight ε y pre a =
      (adaHedgeForecaster (forestAdaLossSeq ε y pre) k a).toReal := rfl

lemma measurable_forestAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (a : Fin K) :
    Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
      forestAdaWeight ε p.1 p.2 a :=
  measurable_adaHedgeForecaster_toReal (measurable_forestAdaLossSeq ε) k a

lemma isProbDist_forestAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) : IsProbDist (forestAdaWeight ε y pre) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg,
    (adaHedgeForecaster (forestAdaLossSeq ε y pre) k).sum_toReal_eq_one⟩

lemma measurable_prod_measure_fin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : ℕ} {μ : X → Measure Y} (hμ : Measurable μ) [∀ x, IsProbabilityMeasure (μ x)]
    {w : X → Fin K → ℝ} (hw : ∀ a, Measurable fun x ↦ w x a)
    (hprob : ∀ x, IsProbDist (w x)) :
    Measurable fun x ↦ (μ x).prod (hprob x).toPMF.toMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heq : (fun x ↦ ((μ x).prod (hprob x).toPMF.toMeasure) E) = fun x ↦
      ∑ a : Fin K, μ x ((fun θ ↦ (θ, a)) ⁻¹' E) * ENNReal.ofReal (w x a) := by
    ext x
    rw [Measure.prod_apply_symm hE, lintegral_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a), IsProbDist.toPMF_apply]
  rw [heq]
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  exact ((Measure.measurable_coe (hE.preimage (measurable_id.prodMk measurable_const))).comp
    hμ).mul (hw a).ennreal_ofReal

/-- One-round Markov kernel sampling $(\theta'_{k+1}, A_k) \sim q_{k+1} \otimes \hat{\lambda}_{k+1}$
from noisy forest `y` and prefix `pre : RoundPrefix K k`. -/
noncomputable def forestRoundStepKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T k : ℕ) : Kernel ((ForestIdx K T → ℝ) × RoundPrefix K k) (RoundDraw K) where
  toFun p :=
    let m := forestPrivMean p.1 p.2
    let lam := forestAdaWeight ε p.1 p.2
    (challengerGibbsMeasure hK ε (β (k + 1)) (bestArm m) lam m).prod
      (playedPMF α (k + 1) lam (isProbDist_forestAdaWeight ε p.1 p.2)).toMeasure
  measurable' := by
    have hm_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        forestPrivMean p.1 p.2 := Measurable.of_eval fun a ↦ measurable_forestPrivMean a
    have hlam : ∀ a, Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        forestAdaWeight ε p.1 p.2 a := fun a ↦
      measurable_adaHedgeForecaster_toReal (measurable_forestAdaLossSeq ε) k a
    have hlam_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        forestAdaWeight ε p.1 p.2 := Measurable.of_eval hlam
    have hgibbs : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        challengerGibbsMeasure hK ε (β (k + 1)) (bestArm (forestPrivMean p.1 p.2))
          (forestAdaWeight ε p.1 p.2) (forestPrivMean p.1 p.2) :=
      (measurable_challengerGibbsMeasure hK ε (β (k + 1))).comp
        ((measurable_bestArm.comp hm_vec).prodMk (hlam_vec.prodMk hm_vec))
    exact measurable_prod_measure_fin hgibbs
      (fun a ↦ (measurable_const.mul (hlam a)).add measurable_const)
      (fun p ↦ isProbDist_playedWeight α (k + 1) (isProbDist_forestAdaWeight ε p.1 p.2))

lemma forestRoundStepKernel_apply {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T k : ℕ) (p : (ForestIdx K T → ℝ) × RoundPrefix K k) :
    forestRoundStepKernel hK ε α β T k p =
      (challengerGibbsMeasure hK ε (β (k + 1)) (bestArm (forestPrivMean p.1 p.2))
        (forestAdaWeight ε p.1 p.2) (forestPrivMean p.1 p.2)).prod
      (playedPMF α (k + 1) (forestAdaWeight ε p.1 p.2)
        (isProbDist_forestAdaWeight ε p.1 p.2)).toMeasure := rfl

instance instIsMarkovKernelForestRoundStep {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (T k : ℕ) : IsMarkovKernel (forestRoundStepKernel hK ε α β T k) :=
  ⟨fun p ↦ by rw [forestRoundStepKernel_apply]; infer_instance⟩

/-- $k$-round Markov kernel from noisy forest `y` to `RoundPrefix K k`. -/
noncomputable def forestPrefixKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : (k : ℕ) → Kernel (ForestIdx K T → ℝ) (RoundPrefix K k)
  | 0 => Kernel.const _ (Measure.dirac ())
  | k + 1 => forestPrefixKernel hK ε α β T k ⊗ₖ forestRoundStepKernel hK ε α β T k

@[simp]
lemma forestPrefixKernel_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ) (T : ℕ) :
    forestPrefixKernel hK ε α β T 0 = Kernel.const _ (Measure.dirac ()) := rfl

lemma forestPrefixKernel_succ {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T k : ℕ) :
    forestPrefixKernel hK ε α β T (k + 1) =
      forestPrefixKernel hK ε α β T k ⊗ₖ forestRoundStepKernel hK ε α β T k := rfl

instance instIsMarkovKernelForestPrefix {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : (k : ℕ) → IsMarkovKernel (forestPrefixKernel hK ε α β T k)
  | 0 => by rw [forestPrefixKernel_zero]; infer_instance
  | k + 1 => by
    have := instIsMarkovKernelForestPrefix hK ε α β T k
    rw [forestPrefixKernel_succ]; infer_instance

/-- Final Gibbs sampling kernel $q_{\mathrm{Final}}$ from `(y, pre)` to $\hat{\theta}_{T+1}$. -/
noncomputable def forestFinalKernel {K : ℕ} (ε : ℝ) (T : ℕ) :
    Kernel ((ForestIdx K T → ℝ) × RoundPrefix K T) (Fin K → ℝ) where
  toFun p := finalGibbsMeasure ε (prefixPullCount p.2) (forestPrivMean p.1 p.2)
  measurable' := by
    have hm_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K T ↦
        forestPrivMean p.1 p.2 := Measurable.of_eval fun a ↦ measurable_forestPrivMean a
    have hN_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K T ↦
        prefixPullCount p.2 := by
      refine Measurable.of_eval fun a ↦ measurable_from_fintype_addCommMonoid
        ((measurable_prefixAction_tuple T).comp measurable_snd)
        (f := fun _ A ↦ (Finset.univ.filter (fun i : Fin T ↦ A i = a)).card)
        fun _ ↦ measurable_const
    exact (measurable_finalGibbsMeasure ε).comp (hN_vec.prodMk hm_vec)

lemma forestFinalKernel_apply {K : ℕ} (ε : ℝ) (T : ℕ)
    (p : (ForestIdx K T → ℝ) × RoundPrefix K T) :
    forestFinalKernel ε T p = finalGibbsMeasure ε (prefixPullCount p.2) (forestPrivMean p.1 p.2) :=
  rfl

instance instIsMarkovKernelForestFinal {K : ℕ} (ε : ℝ) (T : ℕ) :
    IsMarkovKernel (forestFinalKernel (K := K) ε T) :=
  ⟨fun p ↦ by rw [forestFinalKernel_apply]; infer_instance⟩

/-- Full horizon-$T$ post-processing Markov kernel from `y` to `RoundPrefix K T × (Fin K → ℝ)`. -/
noncomputable def forestRunKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : Kernel (ForestIdx K T → ℝ) (RoundPrefix K T × (Fin K → ℝ)) :=
  forestPrefixKernel hK ε α β T T ⊗ₖ forestFinalKernel ε T

lemma forestRunKernel_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ) (T : ℕ) :
    forestRunKernel hK ε α β T =
      forestPrefixKernel hK ε α β T T ⊗ₖ forestFinalKernel ε T := rfl

instance instIsMarkovKernelForestRun {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : IsMarkovKernel (forestRunKernel hK ε α β T) := by
  rw [forestRunKernel_def]; infer_instance

end Papers.arxiv_2610_04600
