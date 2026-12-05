module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles",
   arXiv:2607.22211v1, https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.Hypervolume
public import Papers.arxiv_2607_22211.MemoryHierarchyBridge
public import Papers.arxiv_2607_22211.NoisyClosedLoop
public import Papers.arxiv_2607_22211.OneMaxModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Intended-Domain Witnesses across All Main Results

Concrete intended-domain witnesses verifying that the hypotheses of the paper's main theorems hold
**jointly** on genuine finite molecular/combinatorial landscapes, multi-objective hypervolume
landscapes, non-monotone window-memory kernels, and sub-Gaussian noisy evaluation loops, proved
under standard Lean axioms:

1. `exists_joint_oneMax_window_and_emsgs_witness`: `OneMax` on $\{0, 1\}^3$ with $N = 2$, $M = 2$,
   floor $\alpha' = 1 / 4$, jointly instantiating `window_conv`, `window_htb`, `nm_exit`,
   `nm_exit_le_windowLayeredBound`, `expected_evalCount_le_static`, and coupled `prop_emsgs`
   (including `distinctEvalCount` and exact `earlyStopRounds` on `emsgsCoupledPathLaw`).
2. `exists_joint_nm_strict_and_exact_witness`: concrete $3$-level landscape $\varphi = (0, 1, 2)$ on
   `Fin 3` ($N = 1$, $M = 1$, $m = 2$, $\varepsilon = 0$) verifying:
   (a) a $2$-step warmup window kernel $G_{\mathrm{warm}}$ with `HasWindowUniformPositivity`,
       $\rho_1(1) = 1 / 4 < 1 / 2 = \rho_1(2)$, and strict improvement $T_1(2) < 1 / p_1^2$
       (`profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb`); and
   (b) a $2$-step composition-homogeneous window kernel $G_{\mathrm{hom}}$ with
       `HasWindowUniformPositivity`, `IsCompositionHomogeneous`, and `NoLevelSkipping`, realizing
       exact trajectory expectation $\mathbb{E}[\tau_0 \mid P_0] = T_1(2) = 4$ (`nm_exact`).
3. `exists_joint_hv_conv_and_htb_witness`: concrete $2$-objective Pareto landscape on `Fin 3` into
   `Fin 2 → ℝ` with $N = 2$, $K = 1$, strict reference dominance, `IsHVGapPartition`, `IsHVTopN`,
   uniform floor, and non-empty `hvReplacementEscapeSet`, jointly instantiating `hv_conv_and_htb`
   with strict initial gap $\mathcal{H}(P_0) = 5 < 9 = \mathcal{H}^*$.
4. `exists_joint_remsgs_subgaussian_witness`: an independent Rademacher-corrupted `OneMax` oracle
   on $\{0, 1\}^3$ ($r_{\max} = 350$, $\sigma = 1$, $\delta = 1 / 10$, per-step scaled confidence
   $\delta' = 1 / 7000$) jointly instantiating `remsgsCertifyLoop_stop_witness`,
   `remsgs_anytime_false_stop_scaled_le` ($\le 1 / 40 < 1$), `remsgs_complete_at_cap`,
   `remsgsRun_false_stop_le`, and `remsgsRun_complete_singleton_at_cap`.
5. `exists_joint_multilevel_nm_exact_and_emsgs_opt_witness`: genuine multi-level landscape
   $\varphi = (0, 1, 2)$ on `Fin 3` ($N = 1$, $M = 1$, $\varepsilon = 0$, $P_0 = \{0\}$ with
   $\ell(P_0) = 0$ and $K(0) = 2$, two transient levels $\{0, 1\}$) simultaneously instantiating
   `nm_exact` ($\mathbb{E}[\tau_0 \mid P_0] = 4$), `strict_nm_exact` with strictly degrading
   `strictLearningProfile` at $k_1 = 1$ ($\mathbb{E}[\tau_0 \mid P_0] = 5$),
   `prop_emsgs_optimal_depth` ($\mathbb{E}[\mathrm{evalCount}] \le 5 < 7$ vs.\ all fixed depths),
   and `prop_emsgs_strict_optimal_depth` on a U-shaped `HasStrictSharedProfile` family
   ($\mathbb{E}[\mathrm{evalCount}] \le 11 / 2$ strictly beating every fixed depth $m \ge 1$,
   together with the line-2082 window-escape upper bound).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22211

public section

/-! ### 1. Joint `OneMax` witness for window memory, non-monotone bounds, and EM-SGS -/

section OneMaxJoint

/-- Concrete `OneMax` witness on $X = \{0, 1\}^3$ ($N = 2$, $M = 2$, $m = 2$, $\alpha' = 1 / 4$)
jointly instantiating `window_conv`, `window_htb`, `nm_exit`, `nm_exit_le_windowLayeredBound`,
`expected_evalCount_le_static`, and coupled `prop_emsgs` from a strictly transient pool $P_0$. -/
theorem exists_joint_oneMax_window_and_emsgs_witness :
    let φ := oneMaxFitness (n := 3)
    let Gfam : (m : ℕ) → (Fin m → Population (Fin 3 → Bool) 2) →
        GenKernelSpace (Fin 3 → Bool) 2 :=
      fun m ↦ oneMaxWindowKernel m (1 / 4) (by norm_num) (by norm_num)
    let depth : Fin (numLevels φ) → ℕ := fun _ ↦ 2
    let sel2 := defaultTopN (M := 2) (N := 2) φ
    let sel1 := defaultTopN (M := 1) (N := 2) φ
    ∃ P₀ : Population (Fin 3 → Bool) 2,
      level φ 0 P₀ < targetLevel φ 0 ∧
      (∀ᵐ ω ∂(windowPathLaw (by decide : 1 ≤ 2) (Measure.dirac P₀) (Gfam 2) 2 sel2),
        hittingTime φ 0 (fun t ω ↦ ω t) ω < ⊤) ∧
      (∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw (by decide : 1 ≤ 2) (Measure.dirac P₀) (Gfam 2) 2 sel2) ≤
        ∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          profileExitTime (learningProfile (by decide : 1 ≤ 2) φ 0 (Gfam 2) k) 2 2) ∧
      (∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          profileExitTime (learningProfile (by decide : 1 ≤ 2) φ 0 (Gfam 2) k) 2 2 ≤
        ∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          1 / windowBatchEscapeProb (by decide : 1 ≤ 2) φ 0 (Gfam 2) 2 k) ∧
      (∫ ω, (evalCount 2 φ 0 (fun t ω ↦ ω t) ω : ℝ)
          ∂(staticChainLaw (Measure.dirac P₀) (oneMaxUniformKernel (n := 3) (N := 2)) 2 sel2) ≤
        2 + ∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          evalCost (staticSingleEscapeProb φ 0
            (oneMaxUniformKernel (n := 3) (N := 2)) k) 2) ∧
      (let μ_c := emsgsCoupledPathLaw (Measure.dirac P₀) φ 0 Gfam depth sel1
       let Pseq : ℕ → (ℕ → EmsgsState (Fin 3 → Bool) 2) → Population (Fin 3 → Bool) 2 :=
         fun t ω ↦ (ω t).pop
       let y : (ℕ → EmsgsState (Fin 3 → Bool) 2) → ℕ → (Fin 3 → Bool) :=
         fun ω ↦ emsgsRealizedProposal ω
       (∀ᵐ ω ∂μ_c, hittingTime φ 0 Pseq ω < ⊤) ∧
       (∫ ω, (evalCount 1 φ 0 Pseq ω : ℝ) ∂μ_c ≤
         2 + ∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
           1 / windowSingleEscapeProb (by decide : 1 ≤ 2) φ 0 (Gfam 2) k) ∧
       (∀ᵐ ω ∂μ_c,
         distinctEvalCount P₀ (y ω)
           (earlyStopRounds φ 0 (y ω) (ENat.toNat (hittingTime φ 0 Pseq ω))) ≤
             evalCount 1 φ 0 Pseq ω ∧
         earlyStopRounds φ 0 (y ω) (ENat.toNat (hittingTime φ 0 Pseq ω)) =
           ENat.toNat (hittingTime φ 0 Pseq ω))) := by
  let φ := oneMaxFitness (n := 3)
  let Gfam : (m : ℕ) → (Fin m → Population (Fin 3 → Bool) 2) →
      GenKernelSpace (Fin 3 → Bool) 2 :=
    fun m ↦ oneMaxWindowKernel m (1 / 4) (by norm_num) (by norm_num)
  let depth : Fin (numLevels φ) → ℕ := fun _ ↦ 2
  let sel2 := defaultTopN (M := 2) (N := 2) φ
  let sel1 := defaultTopN (M := 1) (N := 2) φ
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  let x₁ : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hne : x₀ ≠ x₁ := by
    intro h; have h0 : x₀ 0 = x₁ 0 := congrFun h 0; simp [x₀, x₁] at h0
  let P₀ : Population (Fin 3 → Bool) 2 := ⟨{x₀, x₁}, Finset.card_pair hne⟩
  have hfit₀ : eliteFitness φ P₀ ≤ 1 := by
    rw [eliteFitness_le_iff]; intro y hy
    rcases (by simpa [P₀] using hy : y = x₀ ∨ y = x₁) with rfl | rfl
    · dsimp [φ]; rw [oneMaxFitness_apply, oneMaxWeight_all_false]; norm_num
    · have hw1 : oneMaxWeight x₁ = 1 := by
        have hf : Finset.univ.filter (fun i : Fin 3 ↦ x₁ i = true) = {0} := by
          ext i; simp [x₁]
        rw [oneMaxWeight_apply, hf, Finset.card_singleton]
      dsimp [φ]; rw [oneMaxFitness_apply, hw1]; norm_num
  have hlt : level φ 0 P₀ < targetLevel φ 0 := by
    have hlt_K : eliteRank φ P₀ < targetLevel φ 0 := by
      rw [lt_targetLevel_iff φ le_rfl, levelVal_eliteRank, optimalFitness_oneMax]
      norm_num at hfit₀ ⊢; linarith
    rw [level_def]; exact lt_of_le_of_lt (min_le_right _ _) hlt_K
  have hP0_not : P₀ ∉ OmegaStar φ 0 2 := fun hp ↦ by
    rw [mem_OmegaStar_iff_eliteFitness le_rfl P₀] at hp
    dsimp [φ] at hp hfit₀
    rw [optimalFitness_oneMax] at hp
    norm_num at hp hfit₀
    linarith
  have hpos2 : HasWindowUniformPositivity (by decide : 1 ≤ 2) ((1 / 4 : ℝ) ^ 3) (Gfam 2) :=
    (hasWindowUniformPositivity_iff (by decide : 1 ≤ 2)).mpr fun S ↦
      hasUniformFloor_oneMaxWindowKernel 2 (by norm_num) (by norm_num) S _
  have hsel2 : ∀ P c, IsTopN φ P c (sel2 P c) := isTopN_defaultTopN φ
  have hsel1 : ∀ P c, IsTopN φ P c (sel1 P c) := isTopN_defaultTopN φ
  have hconv := window_conv (by decide : 1 ≤ 2) φ le_rfl (by decide : 1 ≤ 2)
    (Measure.dirac P₀) (Gfam 2) sel2 hsel2 hpos2
  have hnm := nm_exit (by decide : 1 ≤ 2) φ le_rfl (by decide : 1 ≤ 2) P₀ (Gfam 2)
    sel2 hsel2 hpos2
  have hnm_le := nm_exit_le_windowLayeredBound (by decide : 1 ≤ 2) φ le_rfl
    (by decide : 1 ≤ 2) P₀ (Gfam 2) hpos2
  have heval_stat := expected_evalCount_le_static φ le_rfl (by decide : 1 ≤ 2) P₀
    (oneMaxUniformKernel (n := 3) (N := 2)) sel2 hsel2 hasUniformFloor_oneMaxUniformKernel
  have hemsgs := prop_emsgs φ le_rfl P₀ Gfam depth (fun _ ↦ by decide) sel1 hsel1
    (fun _ ↦ hpos2)
  refine ⟨P₀, hlt, hconv.2.2.2.1, hnm, hnm_le, ?_, hemsgs.1, ?_, ?_⟩
  · simpa using heval_stat
  · exact hemsgs.2.1.trans (by simpa using hemsgs.2.2.1)
  · exact (hemsgs.2.2.2.1.and (hemsgs.2.2.2.2 hP0_not)).mono fun ω ⟨h1, h2⟩ ↦
      ⟨h1.1.trans h1.2, h2⟩

end OneMaxJoint

/-! ### 2. Joint strict non-monotone improvement and composition-homogeneous exactness -/

section NonMonotoneStrictExactJoint

/-- Concrete $3$-level fitness landscape $(0, 1, 2)$ on `Fin 3`. -/
def threeLevelFitness : Fin 3 → ℝ := ![0, 1, 2]

private lemma optimalFitness_threeLevel : optimalFitness threeLevelFitness = 2 := by
  apply le_antisymm
  · rw [optimalFitness_le_iff]; intro x; fin_cases x <;> norm_num [threeLevelFitness]
  · exact (show (2 : ℝ) = threeLevelFitness 2 by norm_num [threeLevelFitness]).trans_le
      (le_optimalFitness threeLevelFitness 2)

private lemma fitnessImage_threeLevel : fitnessImage threeLevelFitness = {0, 1, 2} := by
  ext v; rw [mem_fitnessImage_iff]
  constructor
  · rintro ⟨x, rfl⟩; fin_cases x <;> simp [threeLevelFitness]
  · intro hv
    rcases (by simpa using hv : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · exact ⟨0, by simp [threeLevelFitness]⟩
    · exact ⟨1, by simp [threeLevelFitness]⟩
    · exact ⟨2, by simp [threeLevelFitness]⟩

private lemma numLevels_threeLevel : numLevels threeLevelFitness = 3 := by
  rw [numLevels_def, fitnessImage_threeLevel]; norm_num

private lemma levelVal_threeLevel (j : Fin (numLevels threeLevelFitness)) :
    levelVal threeLevelFitness j = (j.1 : ℝ) := by
  have h01 : levelVal threeLevelFitness ⟨0, by rw [numLevels_threeLevel]; decide⟩ <
      levelVal threeLevelFitness ⟨1, by rw [numLevels_threeLevel]; decide⟩ :=
    strictMono_levelVal threeLevelFitness (by decide)
  have h12 : levelVal threeLevelFitness ⟨1, by rw [numLevels_threeLevel]; decide⟩ <
      levelVal threeLevelFitness ⟨2, by rw [numLevels_threeLevel]; decide⟩ :=
    strictMono_levelVal threeLevelFitness (by decide)
  have hmem : ∀ i : Fin (numLevels threeLevelFitness),
      levelVal threeLevelFitness i = 0 ∨ levelVal threeLevelFitness i = 1 ∨
        levelVal threeLevelFitness i = 2 := fun i ↦ by
    obtain ⟨x, hx⟩ := levelVal_mem_range threeLevelFitness i
    rw [← hx]; fin_cases x <;> simp [threeLevelFitness]
  have hv0 : levelVal threeLevelFitness ⟨0, by rw [numLevels_threeLevel]; decide⟩ = 0 := by
    rcases hmem ⟨0, _⟩ with h | h | h <;> rcases hmem ⟨1, _⟩ with h' | h' | h' <;>
      rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hv1 : levelVal threeLevelFitness ⟨1, by rw [numLevels_threeLevel]; decide⟩ = 1 := by
    rcases hmem ⟨1, _⟩ with h' | h' | h' <;> rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hv2 : levelVal threeLevelFitness ⟨2, by rw [numLevels_threeLevel]; decide⟩ = 2 := by
    rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hj_lt : j.1 < 3 := j.2.trans_eq numLevels_threeLevel
  interval_cases hj : j.1
  · exact (congrArg (levelVal threeLevelFitness) (Fin.ext hj)).trans (by simpa using hv0)
  · exact (congrArg (levelVal threeLevelFitness) (Fin.ext hj)).trans (by simpa using hv1)
  · exact (congrArg (levelVal threeLevelFitness) (Fin.ext hj)).trans (by simpa using hv2)

private lemma targetLevel_threeLevel : (targetLevel threeLevelFitness 0).1 = 2 := by
  have hopt := (targetLevel_le_iff threeLevelFitness le_rfl
    (j := targetLevel threeLevelFitness 0)).mp le_rfl
  rw [optimalFitness_threeLevel, levelVal_threeLevel] at hopt
  have hge : 2 ≤ (targetLevel threeLevelFitness 0).1 := by
    by_contra hlt
    have hle1 : ((targetLevel threeLevelFitness 0).1 : ℝ) ≤ 1 := by
      exact_mod_cast (show (targetLevel threeLevelFitness 0).1 ≤ 1 by omega)
    linarith
  have hlt : (targetLevel threeLevelFitness 0).1 < 3 :=
    (targetLevel threeLevelFitness 0).2.trans_eq numLevels_threeLevel
  omega

private lemma levelNat_singleton_threeLevel (x : Fin 3) :
    levelNat threeLevelFitness 0 (⟨{x}, Finset.card_singleton x⟩ : Population (Fin 3) 1) =
      x.1 := by
  let P : Population (Fin 3) 1 := ⟨{x}, Finset.card_singleton x⟩
  have hfit : eliteFitness threeLevelFitness P = (x.1 : ℝ) := by
    rw [eliteFitness_def, Finset.sup'_singleton]; fin_cases x <;> norm_num [threeLevelFitness]
  have hrk : (eliteRank threeLevelFitness P).1 = x.1 := by
    have hv := levelVal_eliteRank threeLevelFitness P
    rw [hfit, levelVal_threeLevel] at hv
    exact_mod_cast hv
  have hle : (eliteRank threeLevelFitness P).1 ≤ (targetLevel threeLevelFitness 0).1 := by
    rw [hrk, targetLevel_threeLevel]; omega
  change levelNat threeLevelFitness 0 P = x.1
  rw [levelNat_def, level_def, min_eq_right (Fin.le_def.mpr hle), hrk]

private def k₀_three : Fin (numLevels threeLevelFitness) :=
  ⟨0, by rw [numLevels_threeLevel]; decide⟩

private def k₁_three : Fin (numLevels threeLevelFitness) :=
  ⟨1, by rw [numLevels_threeLevel]; decide⟩

private lemma escapeSet_threeLevel_zero : escapeSet threeLevelFitness k₀_three = {1, 2} := by
  ext x; rw [mem_escapeSet_iff, levelVal_threeLevel]
  fin_cases x <;> norm_num [threeLevelFitness, k₀_three]

private lemma escapeSet_threeLevel_one : escapeSet threeLevelFitness k₁_three = {2} := by
  ext x; rw [mem_escapeSet_iff, levelVal_threeLevel]
  fin_cases x <;> norm_num [threeLevelFitness, k₁_three]

private noncomputable def fin3PMF (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun x : Fin 3 ↦
      if x = 0 then ENNReal.ofReal a
      else if x = 1 then ENNReal.ofReal b
      else ENNReal.ofReal c)
    (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
      rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hsum,
        ENNReal.ofReal_one])

private lemma hasUniformFloor_fin3PMF {α a b c : ℝ} (hα : 0 < α) (ha : α ≤ a) (hb : α ≤ b)
    (hc : α ≤ c) (hsum : a + b + c = 1) :
    HasUniformFloor α (fin3PMF a b c (by linarith) (by linarith) (by linarith) hsum) := by
  refine hasUniformFloor_iff.mpr ⟨hα, fun x ↦ ?_⟩
  fin_cases x
  · change α ≤ (ENNReal.ofReal a).toReal; rw [ENNReal.toReal_ofReal (by linarith)]; exact ha
  · change α ≤ (ENNReal.ofReal b).toReal; rw [ENNReal.toReal_ofReal (by linarith)]; exact hb
  · change α ≤ (ENNReal.ofReal c).toReal; rw [ENNReal.toReal_ofReal (by linarith)]; exact hc

private lemma pmfSetProb_fin3PMF_escape_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    pmfSetProb (fin3PMF a b c ha hb hc hsum) (escapeSet threeLevelFitness k₀_three) = b + c := by
  rw [escapeSet_threeLevel_zero, pmfSetProb_def, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_three]
  simp only [Set.indicator, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.isValue, Fin.reduceEq,
    or_self, ↓reduceIte, true_or, or_true, fin3PMF, PMF.ofFintype_apply, one_ne_zero]
  rw [zero_add, ← ENNReal.ofReal_add hb hc, ENNReal.toReal_ofReal (add_nonneg hb hc)]

private lemma pmfSetProb_fin3PMF_escape_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    pmfSetProb (fin3PMF a b c ha hb hc hsum) (escapeSet threeLevelFitness k₁_three) = c := by
  rw [escapeSet_threeLevel_one, pmfSetProb_def, PMF.toOuterMeasure_apply_singleton]
  simp only [fin3PMF, PMF.ofFintype_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact ENNReal.toReal_ofReal hc

private noncomputable def threePointPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) : PMF (Fin 3) :=
  fin3PMF (1 / 4) (3 / 4 - q) q (by norm_num) (by linarith) hq0 (by ring)

private lemma hasUniformFloor_threePointPMF {q : ℝ} (hq_lo : 1 / 8 ≤ q) (hq_hi : q ≤ 1 / 2) :
    HasUniformFloor (1 / 8 : ℝ) (threePointPMF q (by linarith) hq_hi) :=
  hasUniformFloor_fin3PMF (by norm_num) (by norm_num) (by linarith) hq_lo (by ring)

private lemma pmfSetProb_threePointPMF_escape_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    pmfSetProb (threePointPMF q hq0 hq1)
      (escapeSet threeLevelFitness ⟨1, by rw [numLevels_threeLevel]; decide⟩) = q :=
  pmfSetProb_fin3PMF_escape_one (by norm_num) (by linarith) hq0 (by ring)

private noncomputable def pmfToGenKernel {X : Type*} [Fintype X] {N : ℕ} (p : PMF X) :
    GenKernelSpace X N :=
  fun _ ↦ ⟨p.toProbDist, p.isProbDist_toProbDist⟩

private lemma genKernelToPMF_pmfToGenKernel {X : Type*} [Fintype X] {N : ℕ} (p : PMF X)
    (P : Population X N) : genKernelToPMF (pmfToGenKernel p) P = p := by
  rw [genKernelToPMF_def, pmfToGenKernel, PMF.toPMF_toProbDist]

/-- Joint witness on `Fin 3` ($\varphi = (0, 1, 2)$, $N = 1$, $M = 1$, $m = 2$, $\varepsilon = 0$)
for both **strict non-monotone improvement**
(`profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb`) and **composition-homogeneous
trajectory exactness** (`nm_exact`). -/
theorem exists_joint_nm_strict_and_exact_witness :
    let k₁ : Fin (numLevels threeLevelFitness) := ⟨1, by rw [numLevels_threeLevel]; decide⟩
    let P₀ : Population (Fin 3) 1 := ⟨{1}, Finset.card_singleton 1⟩
    let hm2 : 1 ≤ 2 := Nat.le_succ 1
    let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
    ∃ (G_warm G_hom : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1),
      HasWindowUniformPositivity hm2 (1 / 8 : ℝ) G_warm ∧
      learningProfile hm2 threeLevelFitness 0 G_warm k₁ 1 = 1 / 4 ∧
      learningProfile hm2 threeLevelFitness 0 G_warm k₁ 2 = 1 / 2 ∧
      profileExitTime (learningProfile hm2 threeLevelFitness 0 G_warm k₁) 1 2 <
        1 / windowBatchEscapeProb hm2 threeLevelFitness 0 G_warm 1 k₁ ∧
      HasWindowUniformPositivity hm2 (1 / 8 : ℝ) G_hom ∧
      (∀ k ∈ Finset.Ico (level threeLevelFitness 0 P₀) (targetLevel threeLevelFitness 0),
        IsCompositionHomogeneous hm2 threeLevelFitness 0 G_hom k) ∧
      NoLevelSkipping threeLevelFitness 0 (fun t ω ↦ ω t)
        (windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel) ∧
      ∫ ω, (ENat.toNat (hittingTime threeLevelFitness 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel) = 4 := by
  let φ := threeLevelFitness
  let k₁ : Fin (numLevels φ) := ⟨1, by rw [numLevels_threeLevel]; decide⟩
  let P₀ : Population (Fin 3) 1 := ⟨{1}, Finset.card_singleton 1⟩
  let P_zero : Population (Fin 3) 1 := ⟨{0}, Finset.card_singleton 0⟩
  let hm2 : 1 ≤ 2 := Nat.le_succ 1
  let sel := defaultTopN (M := 1) (N := 1) φ
  let p_lo := threePointPMF (1 / 4) (by norm_num) (by norm_num)
  let p_hi := threePointPMF (1 / 2) (by norm_num) (by norm_num)
  let G_warm : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun S ↦ if 1 ≤ levelNat φ 0 (S 0) then pmfToGenKernel p_hi else pmfToGenKernel p_lo
  let G_hom : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun _ ↦ pmfToGenKernel p_lo
  have hlev_P0 : level φ 0 P₀ = k₁ := Fin.ext (levelNat_singleton_threeLevel 1)
  have hlev_Pz : (level φ 0 P_zero).1 = 0 := levelNat_singleton_threeLevel 0
  have hk₁_lt : k₁ < targetLevel φ 0 := by
    rw [Fin.lt_def, targetLevel_threeLevel]; decide
  have hpos_warm : HasWindowUniformPositivity hm2 (1 / 8 : ℝ) G_warm := by
    refine (hasWindowUniformPositivity_iff hm2).mpr fun S ↦ ?_
    dsimp [G_warm]
    split_ifs <;> rw [genKernelToPMF_pmfToGenKernel]
    · exact hasUniformFloor_threePointPMF (by norm_num) (by norm_num)
    · exact hasUniformFloor_threePointPMF (by norm_num) (by norm_num)
  have hpos_hom : HasWindowUniformPositivity hm2 (1 / 8 : ℝ) G_hom :=
    (hasWindowUniformPositivity_iff hm2).mpr fun _ ↦ by
      rw [genKernelToPMF_pmfToGenKernel]
      exact hasUniformFloor_threePointPMF (by norm_num) (by norm_num)
  have hρ1 : learningProfile hm2 φ 0 G_warm k₁ 1 = 1 / 4 := by
    apply le_antisymm
    · let S_stale : Fin 2 → Population (Fin 3) 1 := ![P_zero, P₀]
      have hmem : S_stale ∈ profileWindowSet φ 0 k₁ 1 := by
        rw [mem_profileWindowSet_iff]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i
          · simp at hi
          · exact hlev_P0
        · fin_cases i
          · rw [Fin.le_def]; simp [S_stale, hlev_Pz, k₁]
          · simp at hi
      have hle := learningProfile_le_pmfSetProb hm2 φ 0 G_warm k₁ hmem
      have hS0 : ¬ 1 ≤ levelNat φ 0 (S_stale 0) := by
        change ¬ 1 ≤ (level φ 0 P_zero).1; rw [hlev_Pz]; omega
      dsimp [G_warm] at hle
      rw [ite_eq_right_of_eq_false _ _ (eq_false hS0), genKernelToPMF_pmfToGenKernel] at hle
      exact hle.trans_eq (pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num))
    · rw [learningProfile_def]
      refine le_csInf ⟨pmfSetProb (genKernelToPMF (G_warm (fun _ ↦ P₀))
        (lastPool hm2 (fun _ ↦ P₀))) (escapeSet φ k₁), fun _ ↦ P₀,
        const_mem_profileWindowSet φ 0 hlev_P0 1, rfl⟩ ?_
      rintro _ ⟨S, -, rfl⟩
      dsimp [G_warm]
      split_ifs <;> rw [genKernelToPMF_pmfToGenKernel,
        pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num)]
      norm_num
  have hρ2 : learningProfile hm2 φ 0 G_warm k₁ 2 = 1 / 2 := by
    apply le_antisymm
    · have hle := learningProfile_le_pmfSetProb hm2 φ 0 G_warm k₁
        (const_mem_profileWindowSet (m := 2) φ 0 hlev_P0 2)
      have hS0 : 1 ≤ levelNat φ 0 P₀ := by change 1 ≤ (level φ 0 P₀).1; rw [hlev_P0]
      dsimp [G_warm] at hle
      rw [ite_eq_left_of_eq_true _ _ (eq_true hS0), genKernelToPMF_pmfToGenKernel] at hle
      exact hle.trans_eq (pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num))
    · rw [learningProfile_def]
      refine le_csInf ⟨pmfSetProb (genKernelToPMF (G_warm (fun _ ↦ P₀))
        (lastPool hm2 (fun _ ↦ P₀))) (escapeSet φ k₁), fun _ ↦ P₀,
        const_mem_profileWindowSet φ 0 hlev_P0 2, rfl⟩ ?_
      rintro _ ⟨S, hS, rfl⟩
      rw [mem_profileWindowSet_iff] at hS
      have hS0_eq : level φ 0 (S 0) = k₁ := hS.1 0 (by simp)
      have hS0 : 1 ≤ levelNat φ 0 (S 0) := by
        change 1 ≤ (level φ 0 (S 0)).1; rw [hS0_eq]
      dsimp [G_warm]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hS0), genKernelToPMF_pmfToGenKernel,
        pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num)]
  have hstrict : profileExitTime (learningProfile hm2 φ 0 G_warm k₁) 1 2 <
      1 / windowBatchEscapeProb hm2 φ 0 G_warm 1 k₁ :=
    profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb hm2 φ le_rfl
      le_rfl G_warm hpos_warm hk₁_lt ⟨P₀, hlev_P0⟩
      ⟨1, by simp, 2, by simp, by rw [hρ1, hρ2]; norm_num⟩
  have hρ_hom : ∀ j, learningProfile hm2 φ 0 G_hom k₁ j = 1 / 4 := fun j ↦ by
    apply le_antisymm
    · have hle := learningProfile_le_pmfSetProb hm2 φ 0 G_hom k₁
        (const_mem_profileWindowSet (m := 2) φ 0 hlev_P0 j)
      dsimp [G_hom] at hle
      rw [genKernelToPMF_pmfToGenKernel] at hle
      exact hle.trans_eq (pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num))
    · rw [learningProfile_def]
      refine le_csInf ⟨pmfSetProb (genKernelToPMF (G_hom (fun _ ↦ P₀))
        (lastPool hm2 (fun _ ↦ P₀))) (escapeSet φ k₁), fun _ ↦ P₀,
        const_mem_profileWindowSet φ 0 hlev_P0 j, rfl⟩ ?_
      rintro _ ⟨S, -, rfl⟩
      dsimp [G_hom]
      rw [genKernelToPMF_pmfToGenKernel,
        pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num)]
  have hIco : Finset.Ico (level φ 0 P₀) (targetLevel φ 0) = {k₁} := by
    ext k; rw [Finset.mem_Ico, Finset.mem_singleton, hlev_P0, Fin.le_def, Fin.lt_def, Fin.ext_iff,
      targetLevel_threeLevel]
    change (1 ≤ k.1 ∧ k.1 < 2) ↔ k.1 = 1
    omega
  have hcomp_hom : ∀ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
      IsCompositionHomogeneous hm2 φ 0 G_hom k := by
    intro k hk
    rw [hIco, Finset.mem_singleton] at hk; subst hk
    rw [isCompositionHomogeneous_iff]
    intro j _ _ S _
    dsimp [G_hom]
    rw [genKernelToPMF_pmfToGenKernel,
      pmfSetProb_threePointPMF_escape_one (by norm_num) (by norm_num), hρ_hom j]
  have hnonskip : NoLevelSkipping φ 0 (fun t ω ↦ ω t)
      (windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel) := by
    rw [noLevelSkipping_iff]
    intro t
    have hae_init : ∀ᵐ ω ∂(windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel), ω 0 = P₀ := by
      rw [ae_iff, show (windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel) {ω | ¬ ω 0 = P₀} =
          ((windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
        rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
        windowPathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
    have hae_mono : ∀ᵐ ω ∂(windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel),
        Monotone (fun s ↦ levelNat φ 0 (ω s)) := by
      rw [windowPathLaw_def]
      exact (monotone_level_and_absorbing_adaptivePathLaw φ 0 (Measure.dirac P₀) _
        sel (isTopN_defaultTopN φ)).mono fun _ h ↦ h.1
    filter_upwards [hae_init, hae_mono] with ω h0 hmo
    have hge1 : 1 ≤ levelNat φ 0 (ω t) := by
      have h0_eq : levelNat φ 0 (ω 0) = 1 := by rw [h0, levelNat_def, hlev_P0]
      exact h0_eq.symm.trans_le (hmo (Nat.zero_le t))
    have hle2 : levelNat φ 0 (ω (t + 1)) ≤ 2 := by
      rw [levelNat_def, level_def]
      exact (Fin.le_def.mp (min_le_left _ _)).trans_eq targetLevel_threeLevel
    omega
  have hpos_esc_hom : ∀ j ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
      0 < windowSingleEscapeProb hm2 φ 0 G_hom j := by
    intro j hj
    rw [hIco, Finset.mem_singleton] at hj; subst hj
    exact windowSingleEscapeProb_pos hm2 φ le_rfl G_hom hpos_hom hk₁_lt ⟨P₀, hlev_P0⟩
  have hexact := nm_exact hm2 φ 0 le_rfl P₀ G_hom sel (isTopN_defaultTopN φ)
    hpos_esc_hom hcomp_hom hnonskip
  have hexact4 : ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
      ∂(windowPathLaw hm2 (Measure.dirac P₀) G_hom 1 sel) = 4 := by
    rw [hexact, hIco, Finset.sum_singleton]
    rw [profileExitTime_def, Finset.sum_range_one, profileSurvProd_zero, profileSurvProd_def]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton, profileLift_def, pow_one,
      sub_sub_cancel, hρ_hom]
    norm_num
  exact ⟨G_warm, G_hom, hpos_warm, hρ1, hρ2, hstrict, hpos_hom, hcomp_hom, hnonskip, hexact4⟩

end NonMonotoneStrictExactJoint

/-! ### 3. Joint multi-objective hypervolume witness (`hv_conv_and_htb`) -/

section HypervolumeJoint

private lemma hv_pair_twoD (r : Fin 2 → ℝ) (Φ : Fin 3 → Fin 2 → ℝ) (x y : Fin 3)
    (hrx : r ≤ Φ x) (hry : r ≤ Φ y) :
    hypervolume r Φ ({x, y} : Set (Fin 3)) =
      (∏ i : Fin 2, (Φ x i - r i)) + (∏ i : Fin 2, (Φ y i - r i)) -
        (∏ i : Fin 2, (min (Φ x i) (Φ y i) - r i)) := by
  let A := Set.Icc r (Φ x); let B := Set.Icc r (Φ y)
  have hreg : hvRegion r Φ ({x, y} : Set (Fin 3)) = A ∪ B := by ext z; simp [A, B]
  have hinter : A ∩ B = Set.Icc r (Φ x ⊓ Φ y) := by rw [Set.Icc_inter_Icc, sup_idem]
  have hA : MeasureTheory.volume A ≠ ⊤ := by
    rw [show A = hvBox r Φ x by rw [hvBox_apply]]
    simpa [hvRegion_apply] using volume_hvRegion_ne_top r Φ (Set.finite_singleton x)
  have hB : MeasureTheory.volume B ≠ ⊤ := by
    rw [show B = hvBox r Φ y by rw [hvBox_apply]]
    simpa [hvRegion_apply] using volume_hvRegion_ne_top r Φ (Set.finite_singleton y)
  have hAB : MeasureTheory.volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (MeasureTheory.measure_union_le A B)
  have hInt : MeasureTheory.volume (A ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hA (MeasureTheory.measure_mono Set.inter_subset_left)
  have hreal : (MeasureTheory.volume (A ∪ B)).toReal + (MeasureTheory.volume (A ∩ B)).toReal =
      (MeasureTheory.volume A).toReal + (MeasureTheory.volume B).toReal := by
    rw [← ENNReal.toReal_add hAB hInt,
      MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) A
        (measurableSet_Icc (a := r) (b := Φ y)),
      show MeasureTheory.volume A + MeasureTheory.volume (Set.Icc r (Φ y)) =
        MeasureTheory.volume A + MeasureTheory.volume B from rfl,
      ENNReal.toReal_add hA hB]
  rw [Real.volume_Icc_pi_toReal hrx, Real.volume_Icc_pi_toReal hry, hinter,
    Real.volume_Icc_pi_toReal (le_inf hrx hry)] at hreal
  change (MeasureTheory.volume (A ∪ B)).toReal + ∏ i : Fin 2, (min (Φ x i) (Φ y i) - r i) =
      (∏ i : Fin 2, (Φ x i - r i)) + (∏ i : Fin 2, (Φ y i - r i)) at hreal
  rw [hypervolume_apply, hreg]; linarith

/-- Concrete $2$-objective Pareto landscape on `Fin 3` into `Fin 2 → ℝ` with $N = 2$, $M = 1$,
$K = 1$, $r = 0$, $\Phi(0) = (3, 1)$, $\Phi(1) = (1, 3)$, $\Phi(2) = (3, 3)$, $P_0 = \{0, 1\}$,
$H_{\mathrm{target}} = 9 = \mathcal{H}^*$, and gap partition $\delta = (0, 4)$, jointly satisfying
all hypotheses of `hv_conv_and_htb` with $\mathcal{H}(P_0) = 5 < 9$. -/
theorem exists_joint_hv_conv_and_htb_witness :
    let r : Fin 2 → ℝ := 0
    let Φ : Fin 3 → Fin 2 → ℝ := fun x ↦
      if x = 0 then ![3, 1] else if x = 1 then ![1, 3] else ![3, 3]
    let δ : Fin 2 → ℝ := ![0, 4]
    let P₀ : Population (Fin 3) 2 := ⟨{0, 1}, by decide⟩
    let F : (t : ℕ) → (Fin (t + 1) → Population (Fin 3) 2) →
        (Population (Fin 3) 2 → PMF (Fin 3)) :=
      fun _ _ _ ↦ uniformPMF (Fin 3)
    let sel := defaultHVTopN (M := 1) (N := 2) r Φ
    let μ := adaptivePathLaw (Measure.dirac P₀) F 1 sel
    (∀ (x : Fin 3) (i : Fin 2), r i < Φ x i) ∧
    optimalHypervolume r Φ = 9 ∧
    popHypervolume r Φ P₀ = 5 ∧
    IsHVGapPartition δ 4 ∧
    (∀ᵐ ω ∂μ, hvHittingTime r Φ 9 (fun t ω ↦ ω t) ω < ⊤) ∧
    (∀ k ∈ hvActiveBands r Φ 9 δ P₀, 0 < hvFullBatchEscapeProb r Φ 9 δ F 1 k) ∧
    (∫ ω, (ENat.toNat (hvHittingTime r Φ 9 (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ hvActiveBands r Φ 9 δ P₀,
        1 / hvFullBatchEscapeProb r Φ 9 δ F 1 k) := by
  let r : Fin 2 → ℝ := 0
  let Φ : Fin 3 → Fin 2 → ℝ := fun x ↦
    if x = 0 then ![3, 1] else if x = 1 then ![1, 3] else ![3, 3]
  let δ : Fin 2 → ℝ := ![0, 4]
  let P₀ : Population (Fin 3) 2 := ⟨{0, 1}, by decide⟩
  let P₀₂ : Population (Fin 3) 2 := ⟨{0, 2}, by decide⟩
  let F : (t : ℕ) → (Fin (t + 1) → Population (Fin 3) 2) →
      (Population (Fin 3) 2 → PMF (Fin 3)) :=
    fun _ _ _ ↦ uniformPMF (Fin 3)
  let sel := defaultHVTopN (M := 1) (N := 2) r Φ
  have hr_lt : ∀ (x : Fin 3) (i : Fin 2), r i < Φ x i := fun x i ↦ by
    fin_cases x <;> fin_cases i <;> simp [r, Φ]
  have hr_le : ∀ x : Fin 3, r ≤ Φ x := fun x i ↦ (hr_lt x i).le
  have hdom2 : ∀ x : Fin 3, Φ x ≤ Φ 2 := fun x i ↦ by
    fin_cases x <;> fin_cases i <;> norm_num [Φ]
  have hopt : optimalHypervolume r Φ = 9 := by
    have hreg : hvRegion r Φ (Set.univ : Set (Fin 3)) = Set.Icc r (Φ 2) := Set.Subset.antisymm
      (fun z hz ↦ by
        rw [hvRegion_apply, Set.mem_iUnion₂] at hz; obtain ⟨x, -, hzx⟩ := hz
        rw [hvBox_apply] at hzx
        exact ⟨hzx.1, fun i ↦ (hzx.2 i).trans (hdom2 x i)⟩)
      (fun z hz ↦ by
        rw [hvRegion_apply, Set.mem_iUnion₂]
        exact ⟨2, Set.mem_univ 2, by rwa [hvBox_apply]⟩)
    rw [optimalHypervolume_def, hypervolume_apply, hreg, Real.volume_Icc_pi_toReal (hr_le 2),
      Fin.prod_univ_two]; norm_num [r, Φ]
  have hP0_hv : popHypervolume r Φ P₀ = 5 := by
    rw [popHypervolume_apply, show (P₀ : Set (Fin 3)) = {0, 1} by ext x; simp [P₀],
      hv_pair_twoD r Φ 0 1 (hr_le 0) (hr_le 1), Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]; norm_num [r, Φ]
  have hP02_hv : popHypervolume r Φ P₀₂ = 9 := by
    rw [popHypervolume_apply, show (P₀₂ : Set (Fin 3)) = {0, 2} by ext x; simp [P₀₂],
      hv_pair_twoD r Φ 0 2 (hr_le 0) (hr_le 2), Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]; norm_num [r, Φ]
  have hδ : IsHVGapPartition δ 4 := by
    rw [isHVGapPartition_iff]
    refine ⟨by simp [δ], by simp [δ, Fin.last], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [δ] at hij ⊢
  have hpos : ∀ t (h : Fin (t + 1) → Population (Fin 3) 2),
      HasUniformFloor (1 / 3 : ℝ) (F t h (h (Fin.last t))) := fun _ _ ↦
    hasUniformFloor_iff.mpr ⟨by norm_num, fun x ↦ by rw [toReal_uniformPMF_apply]; norm_num⟩
  have hatt : ∀ (k : Fin 1) (P : Population (Fin 3) 2), hvBandLevel r Φ 9 δ P = k.1 →
      (hvReplacementEscapeSet r Φ 9 δ k P).Nonempty := by
    intro k P _
    fin_cases k
    obtain ⟨a, ha⟩ := P.val_nonempty
    by_cases ha2 : a = 2
    · subst ha2
      refine ⟨0, mem_hvReplacementEscapeSet_iff.mpr ⟨P₀₂, ?_, ?_⟩⟩
      · intro z hz
        rcases (by simpa [P₀₂] using hz : z = 0 ∨ z = 2) with rfl | rfl
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 ha
      · rw [hP02_hv]; simp [δ]
    · let Q : Population (Fin 3) 2 := ⟨{a, 2}, Finset.card_pair ha2⟩
      have hQ_hv : popHypervolume r Φ Q = 9 := by
        rw [popHypervolume_apply, show (Q : Set (Fin 3)) = {a, 2} by ext z; simp [Q],
          hv_pair_twoD r Φ a 2 (hr_le a) (hr_le 2), Fin.prod_univ_two, Fin.prod_univ_two,
          Fin.prod_univ_two]
        fin_cases a <;> first | exact absurd rfl ha2 | norm_num [r, Φ]
      refine ⟨2, mem_hvReplacementEscapeSet_iff.mpr ⟨Q, ?_, ?_⟩⟩
      · intro z hz
        rcases (by simpa [Q] using hz : z = a ∨ z = 2) with rfl | rfl
        · exact Set.mem_insert_of_mem 2 ha
        · exact Set.mem_insert 2 _
      · rw [hQ_hv]; simp [δ]
  have hmain := hv_conv_and_htb r Φ hδ le_rfl P₀ F sel (isHVTopN_defaultHVTopN r Φ) hpos hatt
  exact ⟨hr_lt, hopt, hP0_hv, hδ, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.1⟩

end HypervolumeJoint

/-! ### 4. Joint R-EM-SGS sub-Gaussian certification witness -/

section NoisyJoint

private noncomputable def coinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinBool : IsProbabilityMeasure coinBool where
  measure_univ := by
    simp only [coinBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Concrete Rademacher-corrupted `OneMax` witness on $X = \{0, 1\}^3$ ($\varepsilon = 1 / 2$,
$r_{\max} = 350$, $\sigma = 1$, $\delta = 1 / 10$, $\delta' = \delta / (2 r_{\max}) = 1 / 7000$)
jointly instantiating `remsgsCertifyLoop_stop_witness`, `remsgs_anytime_false_stop_scaled_le`
($\le 1 / 40 < 1$) on the suboptimal molecule
$b_{\mathrm{bad}} = (0, 0, 0) \notin \mathcal{N}_{1/2}$, `remsgs_complete_at_cap`
($\ge 1 - 1 / 14000$) on $b^* = (1, 1, 1) \in \mathcal{N}_{1/2}$, plus end-to-end
`remsgsRun_false_stop_le` and `remsgsRun_complete_singleton_at_cap` initialized via
`remsgsInitCache`. -/
theorem exists_joint_remsgs_subgaussian_witness :
    let φ := oneMaxFitness (n := 3)
    let b_bad : Fin 3 → Bool := fun _ ↦ false
    let b_opt : Fin 3 → Bool := fun _ ↦ true
    let δ' : ℝ := (1 / 10 : ℝ) / (2 * 350)
    let δRun : ℝ := (1 / 10 : ℝ) / (2 * (Fintype.card (Fin 3 → Bool) : ℝ) * (350 : ℝ))
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (Y_bad Y_opt : Fin 350 → Ω → ℝ) (obs : (Fin 3 → Bool) → ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun Y_bad P ∧
      iIndepFun Y_opt P ∧
      (∀ x, iIndepFun (fun i : Fin 350 ↦ fun ω ↦ obs x i.1 ω) P) ∧
      (∀ i : Fin 350, HasSubgaussianMGF (fun ω ↦ Y_bad i ω - φ b_bad) 1 P) ∧
      (∀ i : Fin 350, HasSubgaussianMGF (fun ω ↦ Y_opt i ω - φ b_opt) 1 P) ∧
      (∀ x (i : Fin 350), HasSubgaussianMGF (fun ω ↦ obs x i.1 ω - φ x) 1 P) ∧
      P.real {ω | Y_bad 0 ω = φ b_bad + 1} = 1 / 2 ∧
      P.real {ω | Y_opt 0 ω = φ b_opt + 1} = 1 / 2 ∧
      b_bad ∉ targetSet φ (1 / 2) ∧
      0 < topLevelCertGap φ (1 / 2) b_opt ∧
      P.real {ω | optimalFitness φ - 1 / 2 ≤
          cacheLcbAt (remsgsCertifyLoop φ (1 / 2) 1 δ' 350 b_bad
            (fun i ↦ if h : i < 350 then Y_bad ⟨i, h⟩ ω else 0)
            (fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0))) 1 δ' b_bad} ≤
        (1 / 10 : ℝ) / 4 ∧
      P.real {ω | ∃ s : Fin 350,
          optimalFitness φ - 1 / 2 ≤
            lcb 1 δ' (fun i : Fin (s.1 + 1) ↦ Y_bad ⟨i.1, by omega⟩ ω)} ≤
        (1 / 10 : ℝ) / 4 ∧
      1 - δ' / 2 ≤
        P.real {ω | ∃ s : Fin 350,
          optimalFitness φ - 1 / 2 ≤
            lcb 1 δ' (fun i : Fin (s.1 + 1) ↦ Y_opt ⟨i.1, by omega⟩ ω)} ∧
      (∀ hne : b_bad ≠ b_opt,
        let P₀ : Population (Fin 3 → Bool) 2 := ⟨{b_bad, b_opt}, Finset.card_pair hne⟩
        P.real {ω | ∃ b : Fin 3 → Bool,
          remsgsRun φ (1 / 2) 1 δRun 349 ⟨1, by decide⟩ (fun x i ↦ obs x i ω)
            (fun _ ↦ b_bad) 1 P₀ (remsgsInitCache P₀ ⟨1, by decide⟩ (fun x i ↦ obs x i ω)) =
              some b ∧ b ∉ targetSet φ (1 / 2)} ≤ (1 / 10 : ℝ) / 4) ∧
      (let P_opt : Population (Fin 3 → Bool) 1 := ⟨{b_opt}, Finset.card_singleton b_opt⟩
       1 - (1 / 10 : ℝ) ≤ P.real {ω |
         remsgsRun φ (1 / 2) 1 (1 / 10) 350 ⟨72, by decide⟩ (fun x i ↦ obs x i ω)
           (fun _ ↦ b_bad) 1 P_opt
           (remsgsInitCache P_opt ⟨72, by decide⟩ (fun x i ↦ obs x i ω)) = some b_opt}) := by
  let φ := oneMaxFitness (n := 3)
  let b_bad : Fin 3 → Bool := fun _ ↦ false
  let b_opt : Fin 3 → Bool := fun _ ↦ true
  let δ' : ℝ := (1 / 10 : ℝ) / (2 * 350)
  let _ : IsProbabilityMeasure coinBool := isProbabilityMeasure_coinBool
  let Ω := Fin 350 → Bool
  let P : Measure Ω := Measure.pi fun _ : Fin 350 ↦ coinBool
  let rad : Bool → ℝ := fun c ↦ if c then 1 else -1
  let Y_bad : Fin 350 → Ω → ℝ := fun i ω ↦ φ b_bad + rad (ω i)
  let Y_opt : Fin 350 → Ω → ℝ := fun i ω ↦ φ b_opt + rad (ω i)
  let obs : (Fin 3 → Bool) → ℕ → Ω → ℝ :=
    fun x i ω ↦ φ x + if h : i < 350 then rad (ω ⟨i, h⟩) else 0
  have hindep_eval : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hindep_bad : iIndepFun Y_bad P :=
    hindep_eval.comp (fun _ c ↦ φ b_bad + rad c) fun _ ↦ Measurable.of_discrete
  have hindep_opt : iIndepFun Y_opt P :=
    hindep_eval.comp (fun _ c ↦ φ b_opt + rad c) fun _ ↦ Measurable.of_discrete
  have hindep_obs : ∀ x, iIndepFun (fun i : Fin 350 ↦ fun ω ↦ obs x i.1 ω) P := fun x ↦ by
    have hfun : (fun i : Fin 350 ↦ fun ω : Ω ↦ obs x i.1 ω) =
        (fun i : Fin 350 ↦ fun ω : Ω ↦ φ x + rad (ω i)) := by
      ext i ω; simp [obs, i.2]
    rw [hfun]
    exact hindep_eval.comp (fun _ c ↦ φ x + rad c) fun _ ↦ Measurable.of_discrete
  have hint_rad : ∀ i : Fin 350, ∫ ω : Ω, rad (ω i) ∂P = 0 := fun i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete : Measurable rad).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin 350 ↦ coinBool) i).map_eq,
      show coinBool = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
        from rfl,
      integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
        (Integrable.smul_measure Integrable.of_finite (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv, smul_eq_mul, rad]
  have hconst1 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := Subtype.ext (by norm_num)
  have hSub_rad : ∀ i : Fin 350, HasSubgaussianMGF (fun ω : Ω ↦ rad (ω i)) (1 : ℝ≥0) P :=
    fun i ↦ hconst1 ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      ((Measurable.of_discrete : Measurable rad).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all P fun ω ↦ by cases ω i <;> simp [rad])
      (hint_rad i)
  have hSub_bad : ∀ i : Fin 350, HasSubgaussianMGF (fun ω ↦ Y_bad i ω - φ b_bad) 1 P :=
    fun i ↦ by simpa [Y_bad] using hSub_rad i
  have hSub_opt : ∀ i : Fin 350, HasSubgaussianMGF (fun ω ↦ Y_opt i ω - φ b_opt) 1 P :=
    fun i ↦ by simpa [Y_opt] using hSub_rad i
  have hSub_obs : ∀ x (i : Fin 350), HasSubgaussianMGF (fun ω : Ω ↦ obs x i.1 ω - φ x) 1 P :=
    fun x i ↦ by
      have heq : (fun ω : Ω ↦ obs x i.1 ω - φ x) = (fun ω ↦ rad (ω i)) := by
        ext ω; simp [obs, i.2]
      exact heq ▸ hSub_rad i
  have hprob_true : P.real {ω : Ω | ω 0 = true} = 1 / 2 := by
    have hpre : {ω : Ω | ω 0 = true} = (fun ω : Ω ↦ ω 0) ⁻¹' {true} := rfl
    rw [Measure.real, hpre,
      (measurePreserving_eval (fun _ : Fin 350 ↦ coinBool) 0).measure_preimage
        (MeasurableSet.of_discrete (s := {true})).nullMeasurableSet]
    simp [coinBool, ENNReal.toReal_inv]
  have hnondeg_bad : P.real {ω | Y_bad 0 ω = φ b_bad + 1} = 1 / 2 := by
    have hset : {ω : Ω | Y_bad 0 ω = φ b_bad + 1} = {ω : Ω | ω 0 = true} := by
      ext ω; cases h0 : ω 0 <;> simp [Y_bad, rad, h0]; norm_num
    rw [hset, hprob_true]
  have hnondeg_opt : P.real {ω | Y_opt 0 ω = φ b_opt + 1} = 1 / 2 := by
    have hset : {ω : Ω | Y_opt 0 ω = φ b_opt + 1} = {ω : Ω | ω 0 = true} := by
      ext ω; cases h0 : ω 0 <;> simp [Y_opt, rad, h0]; norm_num
    rw [hset, hprob_true]
  have hbad_not : b_bad ∉ targetSet φ (1 / 2) := by
    rw [mem_targetSet_iff]
    dsimp [φ]
    rw [optimalFitness_oneMax, oneMaxFitness_apply, oneMaxWeight_all_false]
    norm_num
  have hgap_eq : topLevelCertGap φ (1 / 2) b_opt = 1 / 2 := by
    have hopt_val : φ b_opt = optimalFitness φ := by
      dsimp [φ]
      rw [optimalFitness_oneMax, oneMaxFitness_apply]
      have hf : Finset.univ.filter (fun i : Fin 3 ↦ b_opt i = true) = Finset.univ := by
        ext i; simp [b_opt]
      rw [oneMaxWeight_apply, hf]; simp
    exact (topLevelCertGap_discrete_and_optimal φ (ε := 1 / 2) (cRep := 1) (σ := 1) (δ := 1)
      (by norm_num) one_pos one_pos one_pos le_rfl hopt_val).1
  have hgap_pos : 0 < topLevelCertGap φ (1 / 2) b_opt := by rw [hgap_eq]; norm_num
  have hlog_pow : ∀ (x : ℝ) (k : ℕ), 0 < x → x ≤ (2.7 : ℝ) ^ k → Real.log x ≤ (k : ℝ) := by
    intro x k hx hle
    refine (Real.log_le_iff_le_exp hx).mpr (hle.trans ?_)
    calc (2.7 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
          pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hcap : 8 * (1 : ℝ) ^ 2 / (topLevelCertGap φ (1 / 2) b_opt) ^ 2 *
      Real.log (2 / δ') ≤ (350 : ℕ) := by
    rw [hgap_eq]
    have hlog10 : Real.log (2 / δ') ≤ 10 :=
      hlog_pow (2 / δ') 10 (by dsimp [δ']; norm_num) (by dsimp [δ']; norm_num)
    norm_num at hlog10 ⊢; linarith
  have hfalse : P.real {ω | ∃ s : Fin 350,
      optimalFitness φ - 1 / 2 ≤
        lcb 1 δ' (fun i : Fin (s.1 + 1) ↦ Y_bad ⟨i.1, by omega⟩ ω)} ≤
      (1 / 10 : ℝ) / 4 := by
    simpa [δ'] using remsgs_anytime_false_stop_scaled_le (X := Fin 3 → Bool) φ (1 / 2) b_bad
      hbad_not (by decide : 1 ≤ 350) one_pos (σSq := (1 : ℝ≥0)) (by norm_num)
      (by norm_num) (by norm_num) hindep_bad hSub_bad
  have hloop_sub : {ω | optimalFitness φ - 1 / 2 ≤
      cacheLcbAt (remsgsCertifyLoop φ (1 / 2) 1 δ' 350 b_bad
        (fun i ↦ if h : i < 350 then Y_bad ⟨i, h⟩ ω else 0)
        (fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0))) 1 δ' b_bad} ⊆
      {ω | ∃ s : Fin 350, optimalFitness φ - 1 / 2 ≤
        lcb 1 δ' (fun i : Fin (s.1 + 1) ↦ Y_bad ⟨i.1, by omega⟩ ω)} := by
    intro ω hω
    have hsum1 : ((fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0)) b_bad).1 =
        ∑ i : Fin ((fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0)) b_bad).2,
          if h : i.1 < 350 then Y_bad ⟨i.1, h⟩ ω else 0 :=
      (ite_eq_left_of_eq_true (Y_bad 0 ω, 1) (0, 0) (eq_true rfl)).symm ▸
        (by simp :
          (Y_bad 0 ω, 1).1 = ∑ i : Fin (Y_bad 0 ω, 1).2,
            if h : i.1 < 350 then Y_bad ⟨i.1, h⟩ ω else 0)
    have hw := remsgsCertifyLoop_stop_witness φ (1 / 2) 1 δ' b_bad
      (fun i ↦ if h : i < 350 then Y_bad ⟨i, h⟩ ω else 0)
      (fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0))
      (by simp) (by simp) hsum1 hω
    rcases hw with ⟨s, hs⟩
    refine ⟨s, hs.trans_eq ?_⟩
    congr 1; ext i; simp [i.2.trans_le s.isLt]
  have hloop : P.real {ω | optimalFitness φ - 1 / 2 ≤
      cacheLcbAt (remsgsCertifyLoop φ (1 / 2) 1 δ' 350 b_bad
        (fun i ↦ if h : i < 350 then Y_bad ⟨i, h⟩ ω else 0)
        (fun x ↦ if x = b_bad then (Y_bad 0 ω, 1) else (0, 0))) 1 δ' b_bad} ≤
      (1 / 10 : ℝ) / 4 := (measureReal_mono hloop_sub).trans hfalse
  have hcomp : 1 - δ' / 2 ≤ P.real {ω | ∃ s : Fin 350,
      optimalFitness φ - 1 / 2 ≤
        lcb 1 δ' (fun i : Fin (s.1 + 1) ↦ Y_opt ⟨i.1, by omega⟩ ω)} :=
    remsgs_complete_at_cap (X := Fin 3 → Bool) φ (1 / 2) b_opt hgap_pos (by decide : 1 ≤ 350)
      one_pos (σSq := (1 : ℝ≥0)) (by norm_num) (by dsimp [δ']; norm_num) (by dsimp [δ']; norm_num)
      hindep_opt hSub_opt hcap
  have hrun_false : ∀ hne : b_bad ≠ b_opt,
      let P₀ : Population (Fin 3 → Bool) 2 := ⟨{b_bad, b_opt}, Finset.card_pair hne⟩
      let δRun : ℝ := (1 / 10 : ℝ) / (2 * (Fintype.card (Fin 3 → Bool) : ℝ) * (350 : ℝ))
      P.real {ω | ∃ b : Fin 3 → Bool,
        remsgsRun φ (1 / 2) 1 δRun 349 ⟨1, by decide⟩ (fun x i ↦ obs x i ω)
          (fun _ ↦ b_bad) 1 P₀ (remsgsInitCache P₀ ⟨1, by decide⟩ (fun x i ↦ obs x i ω)) =
            some b ∧ b ∉ targetSet φ (1 / 2)} ≤ (1 / 10 : ℝ) / 4 := fun hne ↦ by
    simpa [show max 349 ((⟨1, by decide⟩ : ℕ+) : ℕ) + 1 * ((⟨1, by decide⟩ : ℕ+) : ℕ) = 350 by
        decide] using
      remsgsRun_false_stop_le (X := Fin 3 → Bool) φ (1 / 2)
        ⟨{b_bad, b_opt}, Finset.card_pair hne⟩ 1 349 ⟨1, by decide⟩ obs (fun _ _ ↦ b_bad)
        one_pos (σSq := (1 : ℝ≥0)) (by norm_num) (by norm_num) (by norm_num)
        (fun x _ ↦ hindep_obs x) (fun x _ i ↦ hSub_obs x i)
  have hrun_comp :
      let P_opt : Population (Fin 3 → Bool) 1 := ⟨{b_opt}, Finset.card_singleton b_opt⟩
      1 - (1 / 10 : ℝ) ≤ P.real {ω |
        remsgsRun φ (1 / 2) 1 (1 / 10) 350 ⟨72, by decide⟩ (fun x i ↦ obs x i ω)
          (fun _ ↦ b_bad) 1 P_opt
          (remsgsInitCache P_opt ⟨72, by decide⟩ (fun x i ↦ obs x i ω)) = some b_opt} := by
    have hr0_bd : 2 * (1 : ℝ) ^ 2 / (topLevelCertGap φ (1 / 2) b_opt) ^ 2 *
        Real.log (2 * (350 : ℝ) / (1 / 10)) ≤ ((⟨72, by decide⟩ : ℕ+) : ℕ) := by
      rw [hgap_eq]
      have hlog9 : Real.log (2 * (350 : ℝ) / (1 / 10)) ≤ 9 :=
        hlog_pow _ 9 (by norm_num) (by norm_num)
      norm_num at hlog9 ⊢; linarith
    have hcap_bd : 8 * (1 : ℝ) ^ 2 / (topLevelCertGap φ (1 / 2) b_opt) ^ 2 *
        Real.log (2 / (1 / 10)) ≤ (350 : ℕ) := by
      rw [hgap_eq]
      have hlog4 : Real.log (2 / (1 / 10 : ℝ)) ≤ 4 :=
        hlog_pow _ 4 (by norm_num) (by norm_num)
      norm_num at hlog4 ⊢; linarith
    exact remsgsRun_complete_singleton_at_cap (X := Fin 3 → Bool) φ (1 / 2) b_opt hgap_pos
      le_rfl ⟨72, by decide⟩ (by decide) obs (fun _ _ ↦ b_bad) one_pos (σSq := (1 : ℝ≥0))
      (by norm_num) (by norm_num) (by norm_num) (hindep_obs b_opt) (hSub_obs b_opt) hr0_bd hcap_bd
  exact ⟨Ω, inferInstance, P, Y_bad, Y_opt, obs, inferInstance, hindep_bad, hindep_opt, hindep_obs,
    hSub_bad, hSub_opt, hSub_obs, hnondeg_bad, hnondeg_opt, hbad_not, hgap_pos, hloop, hfalse,
    hcomp, hrun_false, hrun_comp⟩

end NoisyJoint

/-! ### 5. Multi-level joint witness for exact hitting times and optimal EM-SGS depths -/

section MultiLevelExactAndOptJoint

private def P₀_three : Population (Fin 3) 1 := ⟨{0}, Finset.card_singleton 0⟩

private def P₁_three : Population (Fin 3) 1 := ⟨{1}, Finset.card_singleton 1⟩

private lemma level_P₀_three : level threeLevelFitness 0 P₀_three = k₀_three :=
  Fin.ext (levelNat_singleton_threeLevel 0)

private lemma level_P₁_three : level threeLevelFitness 0 P₁_three = k₁_three :=
  Fin.ext (levelNat_singleton_threeLevel 1)

private lemma k₀_ne_k₁_three : k₀_three ≠ k₁_three := by decide

private lemma Ico_threeLevel_zero :
    Finset.Ico (level threeLevelFitness 0 P₀_three) (targetLevel threeLevelFitness 0) =
      {k₀_three, k₁_three} := by
  ext k; rw [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton, level_P₀_three, Fin.le_def,
    Fin.lt_def, Fin.ext_iff, Fin.ext_iff, targetLevel_threeLevel]
  change (0 ≤ k.1 ∧ k.1 < 2) ↔ k.1 = 0 ∨ k.1 = 1
  omega

private lemma csInf_image_eq_const {α : Type*} {p : α → Prop} {f : α → ℝ} {c : ℝ}
    (hne : ∃ a, p a) (hconst : ∀ a, p a → f a = c) :
    sInf {r : ℝ | ∃ a, p a ∧ r = f a} = c := by
  obtain ⟨a₀, ha₀⟩ := hne
  apply le_antisymm
  · refine (csInf_le (⟨c, ?_⟩ : BddBelow {r : ℝ | ∃ a, p a ∧ r = f a})
      ⟨a₀, ha₀, rfl⟩).trans_eq (hconst a₀ ha₀)
    rintro _ ⟨a, ha, rfl⟩; exact (hconst a ha).ge
  · exact le_csInf ⟨f a₀, a₀, ha₀, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact (hconst a ha).ge)

private lemma levelNat_threeLevel_le_two (P : Population (Fin 3) 1) :
    levelNat threeLevelFitness 0 P ≤ 2 := by
  rw [levelNat_def, level_def]
  exact (Fin.le_def.mp (min_le_left _ _)).trans_eq targetLevel_threeLevel

private lemma stepPMF_threeLevel_level_two_eq_zero (p : Population (Fin 3) 1 → PMF (Fin 3))
    (P : Population (Fin 3) 1) (hP : levelNat threeLevelFitness 0 P = 0) (hp2 : p P 2 = 0) :
    (stepPMF 1 (defaultTopN (M := 1) (N := 1) threeLevelFitness) p P).toMeasure
      {Q : Population (Fin 3) 1 | levelNat threeLevelFitness 0 Q = 2} = 0 := by
  rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  intro P' hmem hP'
  rw [stepPMF_def, PMF.mem_support_map_iff] at hmem
  obtain ⟨c, hc, rfl⟩ := hmem
  rw [PMF.mem_support_iff, prodPMF_apply, Fin.prod_univ_one] at hc
  have hc0_ne : c 0 ≠ 2 := fun h2 ↦ hc (h2 ▸ hp2)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp P.2
  have hx0 : x = 0 := by
    have hlev := hP
    rw [show P = ⟨{x}, Finset.card_singleton x⟩ from Subtype.ext hx,
      levelNat_singleton_threeLevel] at hlev
    exact Fin.ext hlev
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (defaultTopN (M := 1) (N := 1) threeLevelFitness P c).2
  have hy_mem : y ∈ P.1 ∪ Finset.univ.image c :=
    (isTopN_defaultTopN threeLevelFitness P c).1 (by rw [hy]; exact Finset.mem_singleton_self y)
  have hy_ne2 : y ≠ 2 := by
    rcases Finset.mem_union.mp hy_mem with hyP | hyc
    · rw [hx, Finset.mem_singleton] at hyP; rw [hyP, hx0]; decide
    · rw [Finset.mem_image] at hyc; obtain ⟨i, -, rfl⟩ := hyc; fin_cases i; exact hc0_ne
  change levelNat threeLevelFitness 0 (defaultTopN (M := 1) (N :=
    1) threeLevelFitness P c) = 2 at hP'
  rw [show defaultTopN (M := 1) (N := 1) threeLevelFitness P c = ⟨{y}, Finset.card_singleton y⟩
      from Subtype.ext hy, levelNat_singleton_threeLevel] at hP'
  exact hy_ne2 (Fin.ext hP')

private def depth_three (k : Fin (numLevels threeLevelFitness)) : ℕ := if k.1 = 0 then 1 else 2

private lemma one_le_depth_three (k : Fin (numLevels threeLevelFitness)) : 1 ≤ depth_three k := by
  dsimp [depth_three]; split_ifs <;> decide

private lemma noLevelSkipping_threeLevel_of_zero_top
    (G : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1) (P₀ : Population (Fin 3) 1)
    (h0 : ∀ S : Fin 2 → Population (Fin 3) 1,
      levelNat threeLevelFitness 0 (lastPool (Nat.le_succ 1) S) = 0 →
        genKernelToPMF (G S) (lastPool (Nat.le_succ 1) S) 2 = 0) :
    NoLevelSkipping threeLevelFitness 0 (fun t ω ↦ ω t)
      (windowPathLaw (Nat.le_succ 1) (Measure.dirac P₀) G 1
        (defaultTopN (M := 1) (N := 1) threeLevelFitness)) := by
  let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
  let F : (t : ℕ) → (Fin (t + 1) → Population (Fin 3) 1) →
      (Population (Fin 3) 1 → PMF (Fin 3)) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow 2 h))
  let μ := adaptivePathLaw (Measure.dirac P₀) F 1 sel
  have hμ : windowPathLaw (Nat.le_succ 1) (Measure.dirac P₀) G 1 sel = μ := windowPathLaw_def ..
  rw [noLevelSkipping_iff, hμ]
  intro t
  rw [ae_iff]
  let B₀ : Set (Population (Fin 3) 1) := {P | levelNat threeLevelFitness 0 P = 0}
  let B : Set (ℕ → Population (Fin 3) 1) := (fun ω : ℕ → Population (Fin 3) 1 ↦ ω t) ⁻¹' B₀
  let C : Set (Population (Fin 3) 1) := {P | levelNat threeLevelFitness 0 P = 2}
  have hsub : {ω : ℕ → Population (Fin 3) 1 |
      ¬ levelNat threeLevelFitness 0 (ω (t + 1)) ≤ levelNat threeLevelFitness 0 (ω t) + 1} ⊆
      B ∩ (fun ω ↦ ω (t + 1)) ⁻¹' C := fun ω hω ↦ by
    have hgt : levelNat threeLevelFitness 0 (ω t) + 1 <
        levelNat threeLevelFitness 0 (ω (t + 1)) := Nat.lt_of_not_ge hω
    have hle := levelNat_threeLevel_le_two (ω (t + 1))
    exact ⟨by change levelNat threeLevelFitness 0 (ω t) = 0; omega,
      by change levelNat threeLevelFitness 0 (ω (t + 1)) = 2; omega⟩
  have hB_meas : MeasurableSet[Filtration.piLE t] B :=
    Filtration.adapted_piLE t (MeasurableSet.of_discrete (s := B₀))
  have hzero : μ (B ∩ (fun ω ↦ ω (t + 1)) ⁻¹' C) = 0 := by
    rw [show μ = adaptivePathLaw (Measure.dirac P₀) F 1 sel from rfl,
      adaptivePathLaw_inter_succ (Measure.dirac P₀) F sel t hB_meas C]
    have hle : ∫⁻ ω in B, (stepPMF 1 sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure C ∂μ ≤
        ∫⁻ _ in B, (0 : ℝ≥0∞) ∂μ := by
      refine setLIntegral_mono' (Filtration.piLE.le t _ hB_meas) fun ω hω ↦ ?_
      have hlast : lastPool (Nat.le_succ 1) (paddedWindow 2 (fun i : Fin (t + 1) ↦ ω i.1)) = ω t :=
        lastPool_paddedWindow (Nat.le_succ 1) (fun i : Fin (t + 1) ↦ ω i.1)
      have hp2 : F t (fun i ↦ ω i.1) (ω t) 2 = 0 := by
        dsimp [F]
        have := h0 (paddedWindow 2 (fun i : Fin (t + 1) ↦ ω i.1)) (by rwa [hlast])
        rwa [hlast] at this
      exact (stepPMF_threeLevel_level_two_eq_zero _ (ω t) hω hp2).le
    exact le_antisymm (hle.trans (by simp)) bot_le
  exact measure_mono_null hsub hzero

private lemma uShaped_profileExitTime (m : ℕ) (hm : 1 ≤ m) :
    profileExitTime (fun j ↦ if j = 2 then (1 / 2 : ℝ) else 1 / 4) 1 m =
      if m = 1 then 4 else if m = 2 then 5 / 2 else 13 / 4 := by
  let ρ : ℕ → ℝ := fun j ↦ if j = 2 then (1 / 2 : ℝ) else 1 / 4
  change profileExitTime ρ 1 m = _
  have hlift : ∀ j, profileLift 1 ρ j = ρ j := fun j ↦ by
    rw [profileLift_def, pow_one, sub_sub_cancel]
  have hp1 : profileSurvProd ρ 1 1 = 3 / 4 := by
    rw [profileSurvProd_succ, profileSurvProd_zero, hlift]; norm_num [ρ]
  have hp2 : profileSurvProd ρ 1 2 = 3 / 8 := by
    rw [profileSurvProd_succ, hp1, hlift]; norm_num [ρ]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, profileExitTime_def, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
      zero_add, profileSurvProd_zero, hlift]
    norm_num [ρ]
  · by_cases hm2 : m = 2
    · subst hm2
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, profileExitTime_def, Nat.reduceSub,
        Finset.sum_range_one, profileSurvProd_zero, hp1, hlift]
      norm_num [ρ]
    · simp only [hm1, hm2, ↓reduceIte]
      have hge3 : ∀ r : ℕ, profileExitTime ρ 1 (r + 3) = 13 / 4 := fun r ↦ by
        induction r with
        | zero =>
          rw [profileExitTime_def, show 0 + 3 - 1 = 2 by rfl, Finset.sum_range_succ,
            Finset.sum_range_one, profileSurvProd_zero, hp1, hp2, hlift]
          norm_num [ρ]
        | succ r ih =>
          rw [profileExitTime_def, show r + 1 + 3 - 1 = (r + 2) + 1 by omega,
            Finset.sum_range_succ, profileSurvProd_succ ρ 1 (r + 2), hlift, hlift]
          have hρ3 : ρ (r + 2 + 1) = 1 / 4 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          have hρ4 : ρ (r + 1 + 3) = 1 / 4 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hρ3, hρ4]
          have ih' := ih
          rw [profileExitTime_def, show r + 3 - 1 = r + 2 by omega, hlift,
            show ρ (r + 3) = 1 / 4 from ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at ih'
          linarith
      have hm' : m - 3 + 3 = m := by omega
      rw [← hm']; exact hge3 (m - 3)

private noncomputable def p01_three : PMF (Fin 3) :=
  fin3PMF (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def p12_three : PMF (Fin 3) :=
  fin3PMF 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def p12_deg_three : PMF (Fin 3) :=
  fin3PMF 0 (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma multilevel_nm_exact_part :
    let hm2 : 1 ≤ 2 := Nat.le_succ 1
    let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
    let s := Finset.Ico (level threeLevelFitness 0 P₀_three) (targetLevel threeLevelFitness 0)
    ∃ G_lit : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k ∈ s, 0 < windowSingleEscapeProb hm2 threeLevelFitness 0 G_lit k) ∧
      (∀ k ∈ s, IsCompositionHomogeneous hm2 threeLevelFitness 0 G_lit k) ∧
      NoLevelSkipping threeLevelFitness 0 (fun t ω ↦ ω t)
        (windowPathLaw hm2 (Measure.dirac P₀_three) G_lit 1 sel) ∧
      ∫ ω, (ENat.toNat (hittingTime threeLevelFitness 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm2 (Measure.dirac P₀_three) G_lit 1 sel) = 4 := by
  let φ := threeLevelFitness; let hm2 : 1 ≤ 2 := Nat.le_succ 1
  let sel := defaultTopN (M := 1) (N := 1) φ
  let G_lit : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun S ↦ if levelNat φ 0 (lastPool hm2 S) = 0 then pmfToGenKernel p01_three
      else pmfToGenKernel p12_three
  have hesc_eq : ∀ k ∈ ({k₀_three, k₁_three} : Finset (Fin (numLevels φ))),
      ∀ S : Fin 2 → Population (Fin 3) 1, level φ 0 (lastPool hm2 S) = k →
        pmfSetProb (genKernelToPMF (G_lit S) (lastPool hm2 S)) (escapeSet φ k) = 1 / 2 := by
    intro k hk S hS
    have hnat : levelNat φ 0 (lastPool hm2 S) = k.1 := by rw [levelNat_def, hS]
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · rw [show G_lit S = pmfToGenKernel p01_three from ite_eq_left_iff.mpr fun h ↦ absurd hnat h,
        genKernelToPMF_pmfToGenKernel, p01_three, pmfSetProb_fin3PMF_escape_zero]
      norm_num
    · rw [Finset.mem_singleton.mp hk1] at hnat ⊢
      rw [show G_lit S = pmfToGenKernel p12_three from
          ite_eq_right_iff.mpr fun h ↦ absurd (hnat.symm.trans h) (by decide),
        genKernelToPMF_pmfToGenKernel, p12_three, pmfSetProb_fin3PMF_escape_one]
  have hinh : ∀ k ∈ ({k₀_three, k₁_three} : Finset (Fin (numLevels φ))),
      ∃ P : Population (Fin 3) 1, level φ 0 P = k := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact ⟨P₀_three, level_P₀_three⟩
    · rw [Finset.mem_singleton.mp hk1]; exact ⟨P₁_three, level_P₁_three⟩
  have hpos_esc : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      0 < windowSingleEscapeProb hm2 φ 0 G_lit k := fun k hk ↦ by
    rw [Ico_threeLevel_zero] at hk; obtain ⟨P, hP⟩ := hinh k hk
    rw [windowSingleEscapeProb_def, csInf_image_eq_const
      ⟨fun _ ↦ P, by simpa [lastPool_apply] using hP⟩ (hesc_eq k hk)]; norm_num
  have hρ_lit : ∀ k ∈ ({k₀_three, k₁_three} : Finset (Fin (numLevels φ))), ∀ j, 1 ≤ j →
      learningProfile hm2 φ 0 G_lit k j = 1 / 2 := fun k hk j hj ↦ by
    obtain ⟨P, hP⟩ := hinh k hk; rw [learningProfile_def]
    exact csInf_image_eq_const ⟨fun _ ↦ P, const_mem_profileWindowSet φ 0 hP j⟩ fun S hS ↦
      hesc_eq k hk S (level_lastPool_of_mem_profileWindowSet hm2 hj hS)
  have hcomp : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      IsCompositionHomogeneous hm2 φ 0 G_lit k := fun k hk ↦ by
    rw [Ico_threeLevel_zero] at hk; rw [isCompositionHomogeneous_iff]
    intro j hj _ S hS
    rw [hesc_eq k hk S (level_lastPool_of_mem_profileWindowSet hm2 hj hS), hρ_lit k hk j hj]
  have hnonskip : NoLevelSkipping φ 0 (fun t ω ↦ ω t)
      (windowPathLaw hm2 (Measure.dirac P₀_three) G_lit 1 sel) :=
    noLevelSkipping_threeLevel_of_zero_top G_lit P₀_three fun S hS ↦ by
      rw [show G_lit S = pmfToGenKernel p01_three from ite_eq_left_iff.mpr fun h ↦ absurd hS h,
        genKernelToPMF_pmfToGenKernel]
      simp [p01_three, fin3PMF]
  have hexact := nm_exact hm2 φ 0 le_rfl P₀_three G_lit sel (isTopN_defaultTopN φ)
    hpos_esc hcomp hnonskip
  refine ⟨G_lit, hpos_esc, hcomp, hnonskip, ?_⟩
  rw [hexact, Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three]
  have hT : ∀ k ∈ ({k₀_three, k₁_three} : Finset (Fin (numLevels φ))),
      profileExitTime (learningProfile hm2 φ 0 G_lit k) 1 2 = 2 := fun k hk ↦ by
    rw [profileExitTime_def, Finset.sum_range_one, profileSurvProd_zero, profileSurvProd_succ,
      profileSurvProd_zero]
    simp only [profileLift_def, pow_one, sub_sub_cancel, hρ_lit k hk 1 le_rfl,
      hρ_lit k hk 2 (by decide)]
    norm_num
  rw [hT k₀_three (Finset.mem_insert_self _ _),
    hT k₁_three (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]; norm_num

private lemma multilevel_strict_nm_exact_part :
    let hm2 : 1 ≤ 2 := Nat.le_succ 1
    let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
    let s := Finset.Ico (level threeLevelFitness 0 P₀_three) (targetLevel threeLevelFitness 0)
    ∃ G_str : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k ∈ s, 0 < windowSingleEscapeProb hm2 threeLevelFitness 0 G_str k) ∧
      (∀ k ∈ s, IsStrictCompositionHomogeneous hm2 threeLevelFitness 0 G_str k) ∧
      strictLearningProfile hm2 threeLevelFitness 0 G_str k₁_three 2 <
        strictLearningProfile hm2 threeLevelFitness 0 G_str k₁_three 1 ∧
      NoLevelSkipping threeLevelFitness 0 (fun t ω ↦ ω t)
        (windowPathLaw hm2 (Measure.dirac P₀_three) G_str 1 sel) ∧
      ∫ ω, (ENat.toNat (hittingTime threeLevelFitness 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm2 (Measure.dirac P₀_three) G_str 1 sel) = 5 := by
  let φ := threeLevelFitness; let hm2 : 1 ≤ 2 := Nat.le_succ 1
  let sel := defaultTopN (M := 1) (N := 1) φ
  let G_str : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun S ↦
      if levelNat φ 0 (lastPool hm2 S) = 0 then pmfToGenKernel p01_three
      else if levelNat φ 0 (lastPool hm2 S) = 1 ∧ 1 ≤ levelNat φ 0 (S 0) then
        pmfToGenKernel p12_deg_three
      else pmfToGenKernel p12_three
  have hesc0 : ∀ S : Fin 2 → Population (Fin 3) 1, level φ 0 (lastPool hm2 S) = k₀_three →
      pmfSetProb (genKernelToPMF (G_str S) (lastPool hm2 S)) (escapeSet φ k₀_three) = 1 / 2 := by
    intro S hS
    have hnat : levelNat φ 0 (lastPool hm2 S) = 0 := by rw [levelNat_def, hS]; rfl
    rw [show G_str S = pmfToGenKernel p01_three from ite_eq_left_iff.mpr fun h ↦ absurd hnat h,
      genKernelToPMF_pmfToGenKernel, p01_three, pmfSetProb_fin3PMF_escape_zero]
    norm_num
  have hpos_esc : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      0 < windowSingleEscapeProb hm2 φ 0 G_str k := fun k hk ↦ by
    rw [Ico_threeLevel_zero] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · rw [windowSingleEscapeProb_def, csInf_image_eq_const
        ⟨fun _ ↦ P₀_three, by simpa [lastPool_apply] using level_P₀_three⟩ hesc0]; norm_num
    · rw [Finset.mem_singleton.mp hk1]
      have hge : (1 / 4 : ℝ) ≤ windowSingleEscapeProb hm2 φ 0 G_str k₁_three := by
        rw [windowSingleEscapeProb_def]
        refine le_csInf ⟨_, fun _ ↦ P₁_three,
          by simpa [lastPool_apply] using level_P₁_three, rfl⟩ ?_
        rintro _ ⟨S, hS, rfl⟩
        have hnat : levelNat φ 0 (lastPool hm2 S) = 1 := by rw [levelNat_def, hS]; rfl
        dsimp [G_str]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnat]; decide))]
        split_ifs
        · rw [genKernelToPMF_pmfToGenKernel, p12_deg_three, pmfSetProb_fin3PMF_escape_one]
        · rw [genKernelToPMF_pmfToGenKernel, p12_three, pmfSetProb_fin3PMF_escape_one]; norm_num
      linarith
  have hρ0_2 : strictLearningProfile hm2 φ 0 G_str k₀_three 2 = 1 / 2 := by
    rw [strictLearningProfile_def]
    exact csInf_image_eq_const ⟨fun _ ↦ P₀_three,
      const_mem_strictProfileWindowSet_self φ 0 level_P₀_three⟩ fun S hS ↦
      hesc0 S (level_lastPool_of_mem_strictProfileWindowSet hm2 (by decide) hS)
  have hS1_eq : ∀ S ∈ strictProfileWindowSet (m := 2) φ 0 k₁_three 1,
      pmfSetProb (genKernelToPMF (G_str S) (lastPool hm2 S)) (escapeSet φ k₁_three) = 1 / 2 := by
    intro S hS
    have hlast : levelNat φ 0 (lastPool hm2 S) = 1 := by
      rw [levelNat_def, level_lastPool_of_mem_strictProfileWindowSet hm2 le_rfl hS]; rfl
    have hS0_lt : (level φ 0 (S 0)).1 < 1 :=
      Fin.lt_def.mp ((mem_strictProfileWindowSet_iff.mp hS).2 0 (by decide))
    have hG : G_str S = pmfToGenKernel p12_three := by
      dsimp [G_str]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hlast]; decide)),
        ite_eq_right_of_eq_false _ _ (eq_false (by change ¬ (_ ∧ 1 ≤ (level φ 0 (S 0)).1); omega))]
    rw [hG, genKernelToPMF_pmfToGenKernel, p12_three, pmfSetProb_fin3PMF_escape_one]
  have hS2_eq : ∀ S ∈ strictProfileWindowSet (m := 2) φ 0 k₁_three 2,
      pmfSetProb (genKernelToPMF (G_str S) (lastPool hm2 S)) (escapeSet φ k₁_three) = 1 / 4 := by
    intro S hS
    have hlast : levelNat φ 0 (lastPool hm2 S) = 1 := by
      rw [levelNat_def, level_lastPool_of_mem_strictProfileWindowSet hm2 (by decide) hS]; rfl
    have hS0_ge : 1 ≤ levelNat φ 0 (S 0) := by
      rw [levelNat_def, (mem_strictProfileWindowSet_iff.mp hS).1 0 (by decide)]; exact le_rfl
    have hG : G_str S = pmfToGenKernel p12_deg_three := by
      dsimp [G_str]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hlast]; decide)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hlast, hS0_ge⟩)]
    rw [hG, genKernelToPMF_pmfToGenKernel, p12_deg_three, pmfSetProb_fin3PMF_escape_one]
  have hS01_mem : (![P₀_three, P₁_three] : Fin 2 → Population (Fin 3) 1) ∈
      strictProfileWindowSet (m := 2) φ 0 k₁_three 1 := by
    rw [mem_strictProfileWindowSet_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · simp at hi
      · simpa using level_P₁_three
    · fin_cases i
      · change level φ 0 P₀_three < k₁_three; rw [level_P₀_three]; decide
      · simp at hi
  have hρ1_1 : strictLearningProfile hm2 φ 0 G_str k₁_three 1 = 1 / 2 := by
    rw [strictLearningProfile_def]; exact csInf_image_eq_const ⟨_, hS01_mem⟩ hS1_eq
  have hρ1_2 : strictLearningProfile hm2 φ 0 G_str k₁_three 2 = 1 / 4 := by
    rw [strictLearningProfile_def]
    exact csInf_image_eq_const
      ⟨fun _ ↦ P₁_three, const_mem_strictProfileWindowSet_self φ 0 level_P₁_three⟩ hS2_eq
  have hcomp : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      IsStrictCompositionHomogeneous hm2 φ 0 G_str k := fun k hk ↦ by
    rw [Ico_threeLevel_zero] at hk; rw [isStrictCompositionHomogeneous_iff]
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · intro j hj1 hj2 S hS; interval_cases j
      · exact absurd (Fin.lt_def.mp ((mem_strictProfileWindowSet_iff.mp hS).2 0 (by decide)))
          (Nat.not_lt_zero _)
      · rw [hesc0 S (level_lastPool_of_mem_strictProfileWindowSet hm2 (by decide) hS), hρ0_2]
    · rw [Finset.mem_singleton.mp hk1]; intro j hj1 hj2 S hS; interval_cases j
      · rw [hS1_eq S hS, hρ1_1]
      · rw [hS2_eq S hS, hρ1_2]
  have hdeg : strictLearningProfile hm2 φ 0 G_str k₁_three 2 <
      strictLearningProfile hm2 φ 0 G_str k₁_three 1 := by rw [hρ1_2, hρ1_1]; norm_num
  have hnonskip : NoLevelSkipping φ 0 (fun t ω ↦ ω t)
      (windowPathLaw hm2 (Measure.dirac P₀_three) G_str 1 sel) :=
    noLevelSkipping_threeLevel_of_zero_top G_str P₀_three fun S hS ↦ by
      rw [show G_str S = pmfToGenKernel p01_three from ite_eq_left_iff.mpr fun h ↦ absurd hS h,
        genKernelToPMF_pmfToGenKernel]
      simp [p01_three, fin3PMF]
  have hexact := strict_nm_exact hm2 φ 0 le_rfl P₀_three G_str sel (isTopN_defaultTopN φ)
    hpos_esc hcomp hnonskip
  refine ⟨G_str, hpos_esc, hcomp, hdeg, hnonskip, ?_⟩
  rw [hexact, Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three]
  have hT0 : levelSojournTarget (level φ 0 P₀_three)
      (strictLearningProfile hm2 φ 0 G_str) 1 2 k₀_three = 2 := by
    rw [levelSojournTarget_apply, level_P₀_three, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      profileLift_def, pow_one, sub_sub_cancel, hρ0_2]; norm_num
  have hT1 : levelSojournTarget (level φ 0 P₀_three)
      (strictLearningProfile hm2 φ 0 G_str) 1 2 k₁_three = 3 := by
    rw [levelSojournTarget_apply, level_P₀_three,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm k₀_ne_k₁_three, profileExitTime_def,
      show 2 - 1 = 1 by rfl, Finset.sum_range_one, profileSurvProd_zero, profileSurvProd_succ,
      profileSurvProd_zero, profileLift_def, profileLift_def, pow_one, pow_one, sub_sub_cancel,
      sub_sub_cancel, hρ1_1, hρ1_2]; norm_num
  rw [hT0, hT1]; norm_num

private lemma multilevel_emsgs_opt_part :
    let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
    let s := Finset.Ico (level threeLevelFitness 0 P₀_three) (targetLevel threeLevelFitness 0)
    ∃ Gfam_lit : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k, HasWindowUniformPositivity (one_le_depth_three k) (1 / 8 : ℝ)
        (Gfam_lit (depth_three k))) ∧
      (∀ k ∈ s, ∀ (m : ℕ) (hm : 1 ≤ m),
        profileExitTime (learningProfile (one_le_depth_three k) threeLevelFitness 0
            (Gfam_lit (depth_three k)) k) 1 (depth_three k) ≤
          profileExitTime (learningProfile hm threeLevelFitness 0 (Gfam_lit m) k) 1 m) ∧
      ((1 : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (one_le_depth_three k) threeLevelFitness 0
          (Gfam_lit (depth_three k)) k) 1 (depth_three k) = 5) ∧
      let μ_l := emsgsCoupledPathLaw (Measure.dirac P₀_three) threeLevelFitness 0 Gfam_lit
        depth_three sel
      (∀ᵐ ω ∂μ_l, hittingTime threeLevelFitness 0 (fun t ω ↦ (ω t).pop) ω < ⊤) ∧
      (∫ ω, (evalCount 1 threeLevelFitness 0 (fun t ω ↦ (ω t).pop) ω : ℝ) ∂μ_l ≤ 5) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m),
        5 < (1 : ℝ) + ∑ k ∈ s,
          profileExitTime (learningProfile hm threeLevelFitness 0 (Gfam_lit m) k) 1 m) := by
  let φ := threeLevelFitness; let sel := defaultTopN (M := 1) (N := 1) φ
  let p0_hi := fin3PMF (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let p0_lo := fin3PMF (3 / 4) (1 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let p1_hi := fin3PMF (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let p1_lo := fin3PMF (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let Gfam_lit : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun m S ↦
      if hm : 1 ≤ m then
        if levelNat φ 0 (lastPool hm S) = 0 then
          if m = 1 then pmfToGenKernel p0_hi else pmfToGenKernel p0_lo
        else if m = 2 then pmfToGenKernel p1_hi else pmfToGenKernel p1_lo
      else pmfToGenKernel p1_lo
  have hpos_all : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm (1 / 8 : ℝ) (Gfam_lit m) :=
    fun m hm ↦ (hasWindowUniformPositivity_iff hm).mpr fun S ↦ by
      dsimp [Gfam_lit]; rw [dite_eq_left hm]
      split_ifs <;> rw [genKernelToPMF_pmfToGenKernel] <;>
        exact hasUniformFloor_fin3PMF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
  have hρ0 : ∀ (m : ℕ) (hm : 1 ≤ m) (j : ℕ), 1 ≤ j →
      learningProfile hm φ 0 (Gfam_lit m) k₀_three j = if m = 1 then 1 / 2 else 1 / 4 :=
    fun m hm j hj ↦ by
      rw [learningProfile_def]
      refine csInf_image_eq_const ⟨fun _ ↦ P₀_three,
        const_mem_profileWindowSet φ 0 level_P₀_three j⟩ fun S hS ↦ ?_
      have hnat : levelNat φ 0 (lastPool hm S) = 0 := by
        rw [levelNat_def, level_lastPool_of_mem_profileWindowSet hm hj hS]; rfl
      dsimp [Gfam_lit]; rw [dite_eq_left hm, ite_eq_left_of_eq_true _ _ (eq_true hnat)]
      split_ifs <;> rw [genKernelToPMF_pmfToGenKernel, pmfSetProb_fin3PMF_escape_zero] <;> norm_num
  have hρ1 : ∀ (m : ℕ) (hm : 1 ≤ m) (j : ℕ), 1 ≤ j →
      learningProfile hm φ 0 (Gfam_lit m) k₁_three j = if m = 2 then 1 / 2 else 1 / 4 :=
    fun m hm j hj ↦ by
      rw [learningProfile_def]
      refine csInf_image_eq_const ⟨fun _ ↦ P₁_three,
        const_mem_profileWindowSet φ 0 level_P₁_three j⟩ fun S hS ↦ ?_
      have hnat : levelNat φ 0 (lastPool hm S) = 1 := by
        rw [levelNat_def, level_lastPool_of_mem_profileWindowSet hm hj hS]; rfl
      dsimp [Gfam_lit]
      rw [dite_eq_left hm, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnat]; decide))]
      split_ifs <;> rw [genKernelToPMF_pmfToGenKernel, pmfSetProb_fin3PMF_escape_one]
  have hT0 : ∀ (m : ℕ) (hm : 1 ≤ m),
      profileExitTime (learningProfile hm φ 0 (Gfam_lit m) k₀_three) 1 m =
        if m = 1 then 2 else 4 := fun m hm ↦ by
    rw [profileExitTime_congr hm fun j hj _ ↦ hρ0 m hm j hj,
      profileExitTime_const_eq_inv_profileLift] <;>
    · simp only [profileLift_def, pow_one, sub_sub_cancel]; split_ifs <;> norm_num
  have hT1 : ∀ (m : ℕ) (hm : 1 ≤ m),
      profileExitTime (learningProfile hm φ 0 (Gfam_lit m) k₁_three) 1 m =
        if m = 2 then 2 else 4 := fun m hm ↦ by
    rw [profileExitTime_congr hm fun j hj _ ↦ hρ1 m hm j hj,
      profileExitTime_const_eq_inv_profileLift] <;>
    · simp only [profileLift_def, pow_one, sub_sub_cancel]; split_ifs <;> norm_num
  have hopt : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0), ∀ (m : ℕ) (hm : 1 ≤ m),
      profileExitTime (learningProfile (one_le_depth_three k) φ 0 (Gfam_lit (depth_three k)) k) 1
          (depth_three k) ≤
        profileExitTime (learningProfile hm φ 0 (Gfam_lit m) k) 1 m := fun k hk m hm ↦ by
    rw [Ico_threeLevel_zero] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · rw [hT0 (depth_three k₀_three) (one_le_depth_three k₀_three), hT0 m hm,
        show depth_three k₀_three = 1 from rfl]
      by_cases hm1 : m = 1 <;> simp [hm1]; norm_num
    · rw [Finset.mem_singleton.mp hk1, hT1 (depth_three k₁_three) (one_le_depth_three k₁_three),
        hT1 m hm, show depth_three k₁_three = 2 from rfl]
      by_cases hm2 : m = 2 <;> simp [hm2]; norm_num
  have he := prop_emsgs_optimal_depth φ le_rfl P₀_three Gfam_lit depth_three one_le_depth_three
    hopt sel (isTopN_defaultTopN φ) (fun k ↦ hpos_all (depth_three k) (one_le_depth_three k))
  have hadapt5 : (1 : ℝ) + ∑ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      profileExitTime (learningProfile (one_le_depth_three k) φ 0 (Gfam_lit (depth_three k)) k) 1
        (depth_three k) = 5 := by
    rw [Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three,
      hT0 (depth_three k₀_three) (one_le_depth_three k₀_three),
      hT1 (depth_three k₁_three) (one_le_depth_three k₁_three),
      show depth_three k₀_three = 1 from rfl, show depth_three k₁_three = 2 from rfl]
    norm_num
  refine ⟨Gfam_lit, fun k ↦ hpos_all (depth_three k) (one_le_depth_three k), hopt, hadapt5, he.1,
    he.2.1.trans_eq (by simpa using hadapt5), fun m hm ↦ ?_⟩
  rw [Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three, hT0 m hm, hT1 m hm]
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · by_cases hm2 : m = 2
    · subst hm2; norm_num
    · simp only [hm1, hm2, ↓reduceIte]; norm_num

private lemma multilevel_emsgs_strict_opt_part :
    let sel := defaultTopN (M := 1) (N := 1) threeLevelFitness
    let s := Finset.Ico (level threeLevelFitness 0 P₀_three) (targetLevel threeLevelFitness 0)
    ∃ (Gfam_str : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1)
      (ρ_str : Fin (numLevels threeLevelFitness) → ℕ → ℝ),
      HasStrictSharedProfile threeLevelFitness 0 Gfam_str ρ_str ∧
      (∀ k, HasWindowUniformPositivity (one_le_depth_three k) (1 / 12 : ℝ)
        (Gfam_str (depth_three k))) ∧
      (∀ k ∈ s, ∀ m : ℕ, 1 ≤ m →
        levelSojournTarget (level threeLevelFitness 0 P₀_three) ρ_str 1 (depth_three k) k ≤
          levelSojournTarget (level threeLevelFitness 0 P₀_three) ρ_str 1 m k) ∧
      ((1 : ℝ) + ∑ k ∈ s,
        levelSojournTarget (level threeLevelFitness 0 P₀_three) ρ_str 1 (depth_three k) k =
          11 / 2) ∧
      let μ_s := emsgsCoupledPathLaw (Measure.dirac P₀_three) threeLevelFitness 0 Gfam_str
        depth_three sel
      (∀ᵐ ω ∂μ_s, hittingTime threeLevelFitness 0 (fun t ω ↦ (ω t).pop) ω < ⊤) ∧
      (∫ ω, (evalCount 1 threeLevelFitness 0 (fun t ω ↦ (ω t).pop) ω : ℝ) ∂μ_s ≤ 11 / 2) ∧
      (∀ m : ℕ, 1 ≤ m →
        (11 / 2 : ℝ) < (1 : ℝ) + ∑ k ∈ s,
          levelSojournTarget (level threeLevelFitness 0 P₀_three) ρ_str 1 m k) ∧
      ((11 / 2 : ℝ) ≤ (1 : ℝ) + ∑ k ∈ s,
        1 / windowSingleEscapeProb (one_le_depth_three k) threeLevelFitness 0
          (Gfam_str (depth_three k)) k) := by
  let φ := threeLevelFitness; let sel := defaultTopN (M := 1) (N := 1) φ
  let ρ_str : Fin (numLevels φ) → ℕ → ℝ :=
    fun k j ↦ if k.1 = 0 then (if j = 1 then 1 / 2 else 1 / 4)
      else (if j = 2 then 1 / 2 else 1 / 4)
  obtain ⟨Gfam_str, hpos_all, hsh, _⟩ :=
    exists_strictSharedProfile_realizing (N := 1) φ le_rfl ρ_str (α := 1 / 12) (by norm_num)
      (by norm_num) (fun k _ j _ ↦ by dsimp [ρ_str]; split_ifs <;> norm_num)
  have hT0 : ∀ m : ℕ, levelSojournTarget (level φ 0 P₀_three) ρ_str 1 m k₀_three =
      if m = 1 then 2 else 4 := fun m ↦ by
    rw [levelSojournTarget_apply, level_P₀_three, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      profileLift_def, pow_one, sub_sub_cancel,
      show ρ_str k₀_three m = if m = 1 then 1 / 2 else 1 / 4 by simp [ρ_str, k₀_three]]
    by_cases hm1 : m = 1 <;> simp [hm1]
  have hT1 : ∀ m : ℕ, 1 ≤ m → levelSojournTarget (level φ 0 P₀_three) ρ_str 1 m k₁_three =
      if m = 1 then 4 else if m = 2 then 5 / 2 else 13 / 4 := fun m hm ↦ by
    rw [levelSojournTarget_apply, level_P₀_three,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm k₀_ne_k₁_three,
      show ρ_str k₁_three = fun j ↦ if j = 2 then (1 / 2 : ℝ) else 1 / 4 by
        ext j; simp [ρ_str, k₁_three]]
    exact uShaped_profileExitTime m hm
  have hopt : ∀ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0), ∀ m : ℕ, 1 ≤ m →
      levelSojournTarget (level φ 0 P₀_three) ρ_str 1 (depth_three k) k ≤
        levelSojournTarget (level φ 0 P₀_three) ρ_str 1 m k := fun k hk m hm ↦ by
    rw [Ico_threeLevel_zero] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · rw [hT0 (depth_three k₀_three), hT0 m, show depth_three k₀_three = 1 from rfl]
      by_cases hm1 : m = 1 <;> simp [hm1]; norm_num
    · rw [Finset.mem_singleton.mp hk1, hT1 (depth_three k₁_three) (one_le_depth_three k₁_three),
        hT1 m hm, show depth_three k₁_three = 2 from rfl]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · by_cases hm2 : m = 2
        · subst hm2; norm_num
        · simp only [hm1, hm2, ↓reduceIte]; norm_num
  have he := prop_emsgs_strict_optimal_depth φ le_rfl P₀_three Gfam_str ρ_str hsh depth_three
    one_le_depth_three hopt sel (isTopN_defaultTopN φ)
    (fun k ↦ hpos_all (depth_three k) (one_le_depth_three k))
  have hadapt : (1 : ℝ) + ∑ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      levelSojournTarget (level φ 0 P₀_three) ρ_str 1 (depth_three k) k = 11 / 2 := by
    rw [Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three, hT0 (depth_three k₀_three),
      hT1 (depth_three k₁_three) (one_le_depth_three k₁_three),
      show depth_three k₀_three = 1 from rfl, show depth_three k₁_three = 2 from rfl]
    norm_num
  have h2082 : (11 / 2 : ℝ) ≤ (1 : ℝ) + ∑ k ∈ Finset.Ico (level φ 0 P₀_three) (targetLevel φ 0),
      1 / windowSingleEscapeProb (one_le_depth_three k) φ 0 (Gfam_str (depth_three k)) k := by
    have h := he.2.2.2.1; rw [Nat.cast_one, hadapt] at h; exact h
  refine ⟨Gfam_str, ρ_str, hsh, fun k ↦ hpos_all (depth_three k) (one_le_depth_three k), hopt,
    hadapt, he.1, he.2.1.trans_eq (by simpa using hadapt), fun m hm ↦ ?_, h2082⟩
  rw [Ico_threeLevel_zero, Finset.sum_pair k₀_ne_k₁_three, hT0 m, hT1 m hm]
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · by_cases hm2 : m = 2
    · subst hm2; norm_num
    · simp only [hm1, hm2, ↓reduceIte]; norm_num

/-- Multi-level intended-domain joint witness on `Fin 3` ($\varphi = (0, 1, 2)$, $N = 1$, $M = 1$,
$\varepsilon = 0$, $P_0 = \{0\}$ with $\ell(P_0) = 0$ and $K(0) = 2$, two transient levels
$\{0, 1\}$) simultaneously instantiating `nm_exact` ($\mathbb{E}[\tau_0 \mid P_0] = 4$),
`strict_nm_exact` with strictly degrading `strictLearningProfile` at $k_1 = 1$
($\mathbb{E}[\tau_0 \mid P_0] = 5$), `prop_emsgs_optimal_depth` ($\mathbb{E}[\mathrm{evalCount}]
\le 5$, strictly beating every fixed depth $m \ge 1$), and `prop_emsgs_strict_optimal_depth` on a
U-shaped `HasStrictSharedProfile` family ($\mathbb{E}[\mathrm{evalCount}] \le 11 / 2$, strictly
beating every fixed depth $m \ge 1$, together with the line-2082 window-escape upper bound). -/
theorem exists_joint_multilevel_nm_exact_and_emsgs_opt_witness :
    let φ := threeLevelFitness
    let P₀ : Population (Fin 3) 1 := ⟨{0}, Finset.card_singleton 0⟩
    let k₀ : Fin (numLevels φ) := ⟨0, by rw [numLevels_threeLevel]; decide⟩
    let k₁ : Fin (numLevels φ) := ⟨1, by rw [numLevels_threeLevel]; decide⟩
    let hm2 : 1 ≤ 2 := Nat.le_succ 1
    let depth : Fin (numLevels φ) → ℕ := fun k ↦ if k.1 = 0 then 1 else 2
    let hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k := fun k ↦ by
      dsimp [depth]; split_ifs <;> decide
    let sel := defaultTopN (M := 1) (N := 1) φ
    let s := Finset.Ico (level φ 0 P₀) (targetLevel φ 0)
    (level φ 0 P₀).1 + 2 ≤ (targetLevel φ 0).1 ∧
    s = {k₀, k₁} ∧
    (∃ G_lit : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k ∈ s, 0 < windowSingleEscapeProb hm2 φ 0 G_lit k) ∧
      (∀ k ∈ s, IsCompositionHomogeneous hm2 φ 0 G_lit k) ∧
      NoLevelSkipping φ 0 (fun t ω ↦ ω t)
        (windowPathLaw hm2 (Measure.dirac P₀) G_lit 1 sel) ∧
      ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm2 (Measure.dirac P₀) G_lit 1 sel) = 4) ∧
    (∃ G_str : (Fin 2 → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k ∈ s, 0 < windowSingleEscapeProb hm2 φ 0 G_str k) ∧
      (∀ k ∈ s, IsStrictCompositionHomogeneous hm2 φ 0 G_str k) ∧
      strictLearningProfile hm2 φ 0 G_str k₁ 2 <
        strictLearningProfile hm2 φ 0 G_str k₁ 1 ∧
      NoLevelSkipping φ 0 (fun t ω ↦ ω t)
        (windowPathLaw hm2 (Measure.dirac P₀) G_str 1 sel) ∧
      ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm2 (Measure.dirac P₀) G_str 1 sel) = 5) ∧
    (∃ Gfam_lit : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1,
      (∀ k, HasWindowUniformPositivity (hdepth k) (1 / 8 : ℝ) (Gfam_lit (depth k))) ∧
      (∀ k ∈ s, ∀ (m : ℕ) (hm : 1 ≤ m),
        profileExitTime (learningProfile (hdepth k) φ 0 (Gfam_lit (depth k)) k) 1 (depth k) ≤
          profileExitTime (learningProfile hm φ 0 (Gfam_lit m) k) 1 m) ∧
      ((1 : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (hdepth k) φ 0 (Gfam_lit (depth k)) k) 1 (depth k) =
          5) ∧
      let μ_l := emsgsCoupledPathLaw (Measure.dirac P₀) φ 0 Gfam_lit depth sel
      (∀ᵐ ω ∂μ_l, hittingTime φ 0 (fun t ω ↦ (ω t).pop) ω < ⊤) ∧
      (∫ ω, (evalCount 1 φ 0 (fun t ω ↦ (ω t).pop) ω : ℝ) ∂μ_l ≤ 5) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m),
        5 < (1 : ℝ) + ∑ k ∈ s,
          profileExitTime (learningProfile hm φ 0 (Gfam_lit m) k) 1 m)) ∧
    (∃ (Gfam_str : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1)
       (ρ_str : Fin (numLevels φ) → ℕ → ℝ),
      HasStrictSharedProfile φ 0 Gfam_str ρ_str ∧
      (∀ k, HasWindowUniformPositivity (hdepth k) (1 / 12 : ℝ) (Gfam_str (depth k))) ∧
      (∀ k ∈ s, ∀ m : ℕ, 1 ≤ m →
        levelSojournTarget (level φ 0 P₀) ρ_str 1 (depth k) k ≤
          levelSojournTarget (level φ 0 P₀) ρ_str 1 m k) ∧
      ((1 : ℝ) + ∑ k ∈ s, levelSojournTarget (level φ 0 P₀) ρ_str 1 (depth k) k = 11 / 2) ∧
      let μ_s := emsgsCoupledPathLaw (Measure.dirac P₀) φ 0 Gfam_str depth sel
      (∀ᵐ ω ∂μ_s, hittingTime φ 0 (fun t ω ↦ (ω t).pop) ω < ⊤) ∧
      (∫ ω, (evalCount 1 φ 0 (fun t ω ↦ (ω t).pop) ω : ℝ) ∂μ_s ≤ 11 / 2) ∧
      (∀ m : ℕ, 1 ≤ m →
        (11 / 2 : ℝ) < (1 : ℝ) + ∑ k ∈ s, levelSojournTarget (level φ 0 P₀) ρ_str 1 m k) ∧
      ((11 / 2 : ℝ) ≤ (1 : ℝ) + ∑ k ∈ s,
        1 / windowSingleEscapeProb (hdepth k) φ 0 (Gfam_str (depth k)) k)) := by
  have hgap : (level threeLevelFitness 0 P₀_three).1 + 2 ≤ (targetLevel threeLevelFitness 0).1 := by
    rw [level_P₀_three, targetLevel_threeLevel]; decide
  exact ⟨hgap, Ico_threeLevel_zero, multilevel_nm_exact_part, multilevel_strict_nm_exact_part,
    multilevel_emsgs_opt_part, multilevel_emsgs_strict_opt_part⟩

end MultiLevelExactAndOptJoint

end

end Papers.arxiv_2607_22211
