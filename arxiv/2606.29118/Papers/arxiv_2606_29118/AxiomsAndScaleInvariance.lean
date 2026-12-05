module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2606_29118.Combinators

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Scale Invariance, Maximin Extraction, and Axiomatic Characterization of the Geometric Mean

Ranking invariance under uniform power rescaling across the compensability spectrum, ordinal
invariance and counterexample for maximin storyline extraction on coherence graphs, conditional
axiomatic characterization of the geometric mean under axioms A1--A4, and independence (ablation)
of each axiom.

## Main declarations

- `Papers.arxiv_2606_29118.IsRankingInvariant`,
  `Papers.arxiv_2606_29118.StrictMonoBothChannels`: ranking-invariance and strict
  two-channel monotonicity predicates.
- `Papers.arxiv_2606_29118.neg_log_rpow_cost`,
  `Papers.arxiv_2606_29118.powerMean_rpow_eq_powerMean_mul`,
  `Papers.arxiv_2606_29118.isRankingInvariant_coherenceGM`,
  `Papers.arxiv_2606_29118.isRankingInvariant_coherenceMin`,
  `Papers.arxiv_2606_29118.isRankingInvariant_coherenceMax`,
  `Papers.arxiv_2606_29118.not_isRankingInvariant_powerMean`,
  `Papers.arxiv_2606_29118.powerMean_rankingInvariant_iff`,
  `Papers.arxiv_2606_29118.am_ranking_reversal_benchmark`: Proposition (Scale invariance).
- `Papers.arxiv_2606_29118.CoherenceGraph`, `Papers.arxiv_2606_29118.Storyline`,
  `Papers.arxiv_2606_29118.bottleneckScore`, `Papers.arxiv_2606_29118.bottleneckEdges`,
  `Papers.arxiv_2606_29118.bottleneckScore_comp_strictMonoOn`,
  `Papers.arxiv_2606_29118.maximin_scale_invariant_GM_Min_Max`,
  `Papers.arxiv_2606_29118.exists_coherenceGraph_not_maximin_scale_invariant`: Corollary
  (Scale invariance of maximin extraction).
- `Papers.arxiv_2606_29118.AxiomA1`, `Papers.arxiv_2606_29118.AxiomA2`,
  `Papers.arxiv_2606_29118.AxiomA3`, `Papers.arxiv_2606_29118.AxiomA4`,
  `Papers.arxiv_2606_29118.coherenceGM_satisfies_axioms`,
  `Papers.arxiv_2606_29118.axiomatic_characterization_GM`: Theorem (Axiomatic characterization).
- `Papers.arxiv_2606_29118.survivingChannelGM`, `Papers.arxiv_2606_29118.weightedGM`,
  `Papers.arxiv_2606_29118.powerScaledGM`,
  `Papers.arxiv_2606_29118.axiom_ablation_A1`, `Papers.arxiv_2606_29118.axiom_ablation_A2`,
  `Papers.arxiv_2606_29118.axiom_ablation_A3`, `Papers.arxiv_2606_29118.axiom_ablation_A4`:
  Table 1 axiom-ablation constructions proving each axiom is load-bearing.

## Source correspondence

In `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`):
- Section 2.1: coherence graphs and temporally ordered
  storylines.
- Section 4.2: ranking invariance and maximin storyline scale invariance.
- Section 4.3:
  axiomatic characterization of $C_{\mathrm{GM}}$ and Table 1 axiom ablations.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29118

/-! ### Section 1: Ranking Invariance Under Uniform Power Rescaling -/

/-- A combinator $F \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is ranking-invariant on
$[0, 1]^2$ if for every $\lambda > 0$, replacing $(a, t)$ by $(a^\lambda, t^\lambda)$ preserves
the induced weak order on $[0, 1]^2$. -/
def IsRankingInvariant (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∀ a₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
    ∀ a₂ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      F a₁ t₁ ≤ F a₂ t₂ ↔ F (a₁ ^ lam) (t₁ ^ lam) ≤ F (a₂ ^ lam) (t₂ ^ lam)

theorem isRankingInvariant_def (F : ℝ → ℝ → ℝ) :
    IsRankingInvariant F =
      (∀ lam : ℝ, 0 < lam →
        ∀ a₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
        ∀ a₂ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
          F a₁ t₁ ≤ F a₂ t₂ ↔ F (a₁ ^ lam) (t₁ ^ lam) ≤ F (a₂ ^ lam) (t₂ ^ lam)) := by
  rfl

/-- Ranking invariance also preserves strict comparisons on $[0, 1]^2$. -/
theorem IsRankingInvariant.lt_iff {F : ℝ → ℝ → ℝ} (hF : IsRankingInvariant F)
    {lam : ℝ} (hlam : 0 < lam)
    {a₁ t₁ a₂ t₂ : ℝ} (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    F a₁ t₁ < F a₂ t₂ ↔ F (a₁ ^ lam) (t₁ ^ lam) < F (a₂ ^ lam) (t₂ ^ lam) := by
  rw [← not_le, ← not_le, hF lam hlam a₂ ha₂ t₂ ht₂ a₁ ha₁ t₁ ht₁]

/-- A combinator is strictly increasing in both channels on $(0, 1]^2$ if each one-variable
section with the other channel fixed in $(0, 1]$ is strictly monotone on $(0, 1]$. -/
def StrictMonoBothChannels (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun a ↦ F a t) (Set.Ioc 0 1)) ∧
  (∀ a ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun t ↦ F a t) (Set.Ioc 0 1))

theorem strictMonoBothChannels_def (F : ℝ → ℝ → ℝ) :
    StrictMonoBothChannels F =
      ((∀ t ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun a ↦ F a t) (Set.Ioc 0 1)) ∧
       (∀ a ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun t ↦ F a t) (Set.Ioc 0 1))) := by
  rfl

/-- Multiplicative rescaling of per-channel logarithmic costs and composite $C_{\mathrm{GM}}$
cost under $a \mapsto a^\lambda, t \mapsto t^\lambda$ for $a, t > 0$. -/
theorem neg_log_rpow_cost {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (lam : ℝ) :
    -Real.log (a ^ lam) = lam * (-Real.log a) ∧
    -Real.log (coherenceGM (a ^ lam) (t ^ lam)) = lam * (-Real.log (coherenceGM a t)) := by
  refine ⟨by rw [Real.log_rpow ha]; ring, ?_⟩
  rw [coherenceGM_def, coherenceGM_def, ← Real.mul_rpow ha.le ht.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.log_rpow (Real.rpow_pos_of_pos (mul_pos ha ht) lam),
    Real.log_rpow (mul_pos ha ht), Real.log_rpow (mul_pos ha ht)]
  ring

/-- Homogeneity of `coherenceGM` under uniform power rescaling:
$C_{\mathrm{GM}}(a^\lambda, t^\lambda) = C_{\mathrm{GM}}(a, t)^\lambda$ for $a, t \ge 0$ and
$\lambda \ge 0$. -/
theorem coherenceGM_rpow_distrib {a t lam : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    coherenceGM (a ^ lam) (t ^ lam) = (coherenceGM a t) ^ lam := by
  rw [coherenceGM_def, coherenceGM_def, ← Real.mul_rpow ha ht,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha ht),
    ← Real.rpow_mul (mul_nonneg ha ht), mul_comm lam (1 / 2 : ℝ)]

/-- Homogeneity of `coherenceMin` under uniform power rescaling for $a, t \ge 0$,
$\lambda \ge 0$. -/
theorem coherenceMin_rpow_distrib {a t lam : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    coherenceMin (a ^ lam) (t ^ lam) = (coherenceMin a t) ^ lam := by
  rw [coherenceMin_def, coherenceMin_def]
  rcases le_total a t with hat | hta
  · rw [min_eq_left hat, min_eq_left (Real.rpow_le_rpow ha hat hlam)]
  · rw [min_eq_right hta, min_eq_right (Real.rpow_le_rpow ht hta hlam)]

/-- Homogeneity of `coherenceMax` under uniform power rescaling for $a, t \ge 0$,
$\lambda \ge 0$. -/
theorem coherenceMax_rpow_distrib {a t lam : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    coherenceMax (a ^ lam) (t ^ lam) = (coherenceMax a t) ^ lam := by
  rw [coherenceMax_def, coherenceMax_def]
  rcases le_total a t with hat | hta
  · rw [max_eq_right hat, max_eq_right (Real.rpow_le_rpow ha hat hlam)]
  · rw [max_eq_left hta, max_eq_left (Real.rpow_le_rpow ht hta hlam)]

/-- `coherenceGM` is ranking-invariant under uniform power rescaling. -/
theorem isRankingInvariant_coherenceGM : IsRankingInvariant coherenceGM := by
  intro lam hlam a₁ ha₁ t₁ ht₁ a₂ ha₂ t₂ ht₂
  rw [coherenceGM_rpow_distrib ha₁.1 ht₁.1,
    coherenceGM_rpow_distrib ha₂.1 ht₂.1,
    Real.rpow_le_rpow_iff (coherenceGM_nonneg a₁ t₁) (coherenceGM_nonneg a₂ t₂) hlam]

/-- `coherenceMin` ($M_{-\infty}$) is ranking-invariant under uniform power rescaling. -/
theorem isRankingInvariant_coherenceMin : IsRankingInvariant coherenceMin := by
  intro lam hlam a₁ ha₁ t₁ ht₁ a₂ ha₂ t₂ ht₂
  rw [coherenceMin_rpow_distrib ha₁.1 ht₁.1 hlam.le,
    coherenceMin_rpow_distrib ha₂.1 ht₂.1 hlam.le,
    Real.rpow_le_rpow_iff (coherenceMin_mem_Icc ha₁ ht₁).1
      (coherenceMin_mem_Icc ha₂ ht₂).1 hlam]

/-- `coherenceMax` ($M_{+\infty}$) is ranking-invariant under uniform power rescaling. -/
theorem isRankingInvariant_coherenceMax : IsRankingInvariant coherenceMax := by
  intro lam hlam a₁ ha₁ t₁ ht₁ a₂ ha₂ t₂ ht₂
  rw [coherenceMax_rpow_distrib ha₁.1 ht₁.1 hlam.le,
    coherenceMax_rpow_distrib ha₂.1 ht₂.1 hlam.le,
    Real.rpow_le_rpow_iff (coherenceMax_mem_Icc ha₁ ht₁).1
      (coherenceMax_mem_Icc ha₂ ht₂).1 hlam]

/-- Exponent-shift identity (Equation `eq:exponent-shift`): for $\alpha \ne 0$, $\lambda > 0$,
and $a, t > 0$, $M_\alpha(a^\lambda, t^\lambda) = M_{\lambda \alpha}(a, t)^\lambda$. -/
theorem powerMean_rpow_eq_powerMean_mul {α lam a t : ℝ} (hα : α ≠ 0) (hlam : 0 < lam)
    (ha : 0 < a) (ht : 0 < t) :
    powerMean α (a ^ lam) (t ^ lam) = (powerMean (lam * α) a t) ^ lam := by
  have hlamα : lam * α ≠ 0 := mul_ne_zero hlam.ne' hα
  rw [powerMean_of_ne_zero_of_pos hα (Real.rpow_pos_of_pos ha lam) (Real.rpow_pos_of_pos ht lam),
    powerMean_of_ne_zero_of_pos hlamα ha ht, ← Real.rpow_mul ha.le, ← Real.rpow_mul ht.le,
    ← Real.rpow_mul (by positivity)]
  have hexp : (1 / (lam * α)) * lam = 1 / α := by field_simp [hlam.ne', hα]
  rw [hexp]

private lemma exists_opposite_pairs_powerMean {α : ℝ} (hα : α ≠ 0) :
    ∃ a₁ t₁ a₂ t₂ : ℝ,
      a₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ t₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      a₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ t₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      powerMean α a₁ t₁ < powerMean α a₂ t₂ ∧
      powerMean (2 * α) a₂ t₂ < powerMean (2 * α) a₁ t₁ := by
  let q : ℝ := (3 / 2 : ℝ) * α
  have h14_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have h34_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have h14_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨h14_pos, by norm_num⟩
  have h34_mem : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨h34_pos, by norm_num⟩
  let a : ℝ := powerMean q (1 / 4) (3 / 4)
  have ha_pos : 0 < a := powerMean_pos q h14_pos h34_pos
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos, powerMean_lt_one_of_mem_Ioo q h14_mem h34_mem⟩
  have hmono := powerMean_strictMonoOn h14_pos h34_pos (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · refine ⟨a, a, 1 / 4, 3 / 4, ha_mem, ha_mem, h14_mem, h34_mem, ?_, ?_⟩
    · rw [powerMean_self α ha_pos.le]
      exact hmono trivial trivial (by dsimp only [q]; linarith)
    · rw [powerMean_self (2 * α) ha_pos.le]
      exact hmono trivial trivial (by dsimp only [q]; linarith)
  · refine ⟨1 / 4, 3 / 4, a, a, h14_mem, h34_mem, ha_mem, ha_mem, ?_, ?_⟩
    · rw [powerMean_self α ha_pos.le]
      exact hmono trivial trivial (by dsimp only [q]; linarith)
    · rw [powerMean_self (2 * α) ha_pos.le]
      exact hmono trivial trivial (by dsimp only [q]; linarith)

/-- Non-invariance of `powerMean α` for every finite $\alpha \ne 0$: uniform power rescaling
with $\lambda = 2$ strictly reverses the ranking of two interior pairs in $(0, 1)^2$. -/
theorem not_isRankingInvariant_powerMean {α : ℝ} (hα : α ≠ 0) :
    ¬ IsRankingInvariant (powerMean α) := by
  intro hinv
  obtain ⟨a₁, t₁, a₂, t₂, ha₁, ht₁, ha₂, ht₂, hlt1, hlt2⟩ := exists_opposite_pairs_powerMean hα
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hpow_le : powerMean α (a₂ ^ (2 : ℝ)) (t₂ ^ (2 : ℝ)) ≤
      powerMean α (a₁ ^ (2 : ℝ)) (t₁ ^ (2 : ℝ)) := by
    rw [powerMean_rpow_eq_powerMean_mul hα h2_pos ha₂.1 ht₂.1,
      powerMean_rpow_eq_powerMean_mul hα h2_pos ha₁.1 ht₁.1]
    exact Real.rpow_le_rpow (powerMean_pos (2 * α) ha₂.1 ht₂.1).le hlt2.le h2_pos.le
  have hle := (hinv 2 h2_pos a₂ (Set.Ioo_subset_Icc_self ha₂) t₂ (Set.Ioo_subset_Icc_self ht₂)
    a₁ (Set.Ioo_subset_Icc_self ha₁) t₁ (Set.Ioo_subset_Icc_self ht₁)).mpr hpow_le
  exact not_lt_of_ge hle hlt1

/-- Concrete arithmetic-mean ranking reversal under $\lambda = 2$:
$C_{\mathrm{AM}}(0.9, 0.1) = 0.50 < 0.52 = C_{\mathrm{AM}}(0.52, 0.52)$, whereas
$C_{\mathrm{AM}}(0.9^2, 0.1^2) = 0.41 > 0.2704 = C_{\mathrm{AM}}(0.52^2, 0.52^2)$. -/
theorem am_ranking_reversal_benchmark :
    coherenceAM (9 / 10) (1 / 10) < coherenceAM (52 / 100) (52 / 100) ∧
    coherenceAM ((52 / 100) ^ (2 : ℝ)) ((52 / 100) ^ (2 : ℝ)) <
      coherenceAM ((9 / 10) ^ (2 : ℝ)) ((1 / 10) ^ (2 : ℝ)) ∧
    ¬ IsRankingInvariant coherenceAM := by
  have hbefore : coherenceAM (9 / 10) (1 / 10) < coherenceAM (52 / 100) (52 / 100) := by
    rw [coherenceAM_def, coherenceAM_def]; norm_num
  have hafter : coherenceAM ((52 / 100) ^ (2 : ℝ)) ((52 / 100) ^ (2 : ℝ)) <
      coherenceAM ((9 / 10) ^ (2 : ℝ)) ((1 / 10) ^ (2 : ℝ)) := by
    rw [coherenceAM_def, coherenceAM_def]
    norm_num [Real.rpow_two]
  refine ⟨hbefore, hafter, fun hinv ↦ ?_⟩
  have hiff := hinv 2 (by norm_num) (52 / 100) (by constructor <;> norm_num)
    (52 / 100) (by constructor <;> norm_num) (9 / 10) (by constructor <;> norm_num)
    (1 / 10) (by constructor <;> norm_num)
  linarith [hiff.mpr hafter.le]

/-- `coherenceGM` is strictly increasing in both channels on $(0, 1]^2$. -/
theorem strictMonoBothChannels_coherenceGM : StrictMonoBothChannels coherenceGM := by
  refine ⟨fun t ht a₁ ha₁ a₂ ha₂ ha₁₂ ↦ ?_, fun a ha t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
  · dsimp only
    rw [coherenceGM_def, coherenceGM_def]
    exact Real.sqrt_lt_sqrt (mul_nonneg ha₁.1.le ht.1.le) (mul_lt_mul_of_pos_right ha₁₂ ht.1)
  · dsimp only
    rw [coherenceGM_def, coherenceGM_def]
    exact Real.sqrt_lt_sqrt (mul_nonneg ha.1.le ht₁.1.le) (mul_lt_mul_of_pos_left ht₁₂ ha.1)

/-- `coherenceMin` is not strictly increasing in both channels on $(0, 1]^2$. -/
theorem not_strictMonoBothChannels_coherenceMin : ¬ StrictMonoBothChannels coherenceMin := by
  rintro ⟨hleft, _⟩
  have hlt := hleft (1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) < 1)
  dsimp only at hlt
  rw [coherenceMin_def, coherenceMin_def] at hlt
  norm_num at hlt

/-- `coherenceMax` is not strictly increasing in both channels on $(0, 1]^2$. -/
theorem not_strictMonoBothChannels_coherenceMax : ¬ StrictMonoBothChannels coherenceMax := by
  rintro ⟨hleft, _⟩
  have hlt := hleft 1 ⟨zero_lt_one, le_rfl⟩
    ⟨by norm_num, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) < 1)
  dsimp only at hlt
  rw [coherenceMax_def, coherenceMax_def] at hlt
  norm_num at hlt

/-- Within the power-mean spectrum $\{M_\alpha : \alpha \in \mathbb{R}\}$, `powerMean α` is
ranking-invariant if and only if $\alpha = 0$ (the geometric mean). -/
theorem powerMean_rankingInvariant_iff (α : ℝ) :
    IsRankingInvariant (powerMean α) ↔ α = 0 := by
  constructor
  · intro hinv
    by_contra hα
    exact not_isRankingInvariant_powerMean hα hinv
  · rintro rfl
    have hfun : powerMean 0 = coherenceGM := funext₂ powerMean_zero
    rw [hfun]
    exact isRankingInvariant_coherenceGM

/-! ### Section 2: Scale Invariance of Maximin Storyline Extraction -/

/-- A coherence graph on $n$ temporally ordered vertices (`Fin n`), with forward-temporal directed
edges (`i < j`) and channel similarity weights $A, T \colon V \times V \to [0, 1]$. -/
structure CoherenceGraph (n : ℕ) where
  /-- Directed adjacency predicate on vertices. -/
  adj : Fin n → Fin n → Prop
  temporal : ∀ {i j : Fin n}, adj i j → i < j
  /-- First channel similarity weight $A(i, j) \in [0, 1]$. -/
  A : Fin n → Fin n → ℝ
  /-- Second channel similarity weight $T(i, j) \in [0, 1]$. -/
  T : Fin n → Fin n → ℝ
  A_mem : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1
  T_mem : ∀ i j, T i j ∈ Set.Icc (0 : ℝ) 1

/-- Uniform power rescaling $A' = A^\lambda, T' = T^\lambda$ ($\lambda > 0$) of a coherence
graph, preserving its vertex set and temporal edge structure. -/
@[expose] def CoherenceGraph.rescale {n : ℕ} (G : CoherenceGraph n) (lam : ℝ) (hlam : 0 < lam) :
    CoherenceGraph n where
  adj := G.adj
  temporal := G.temporal
  A := fun i j ↦ G.A i j ^ lam
  T := fun i j ↦ G.T i j ^ lam
  A_mem := fun i j ↦ ⟨Real.rpow_nonneg (G.A_mem i j).1 lam,
    Real.rpow_le_one (G.A_mem i j).1 (G.A_mem i j).2 hlam.le⟩
  T_mem := fun i j ↦ ⟨Real.rpow_nonneg (G.T_mem i j).1 lam,
    Real.rpow_le_one (G.T_mem i j).1 (G.T_mem i j).2 hlam.le⟩

/-- The sequence of directed edges $(v_1, v_2), (v_2, v_3), \dots, (v_{L-1}, v_L)$ along a
vertex path. -/
@[expose] def pathEdges {n : ℕ} : List (Fin n) → List (Fin n × Fin n)
  | [] | [_] => []
  | u :: v :: vs => (u, v) :: pathEdges (v :: vs)

@[simp] theorem pathEdges_nil {n : ℕ} : pathEdges ([] : List (Fin n)) = [] := rfl
@[simp] theorem pathEdges_singleton {n : ℕ} (u : Fin n) : pathEdges [u] = [] := rfl
@[simp] theorem pathEdges_cons_cons {n : ℕ} (u v : Fin n) (vs : List (Fin n)) :
    pathEdges (u :: v :: vs) = (u, v) :: pathEdges (v :: vs) := rfl

/-- Any vertex list of length at least two induces a nonempty edge list. -/
theorem pathEdges_ne_nil_of_two_le_length {n : ℕ} {vs : List (Fin n)} (h : 2 ≤ vs.length) :
    pathEdges vs ≠ [] := by
  match vs with
  | [] | [_] => simp at h
  | u :: v :: ws => simp

private lemma pathEdges_adj_of_isChain {n : ℕ} {G : CoherenceGraph n} {vs : List (Fin n)}
    (hc : List.IsChain G.adj vs) {e : Fin n × Fin n} (he : e ∈ pathEdges vs) :
    G.adj e.1 e.2 := by
  match vs with
  | [] | [_] => simp at he
  | u :: v :: ws =>
    rw [List.isChain_cons_cons] at hc
    rw [pathEdges_cons_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hc.1
    · exact pathEdges_adj_of_isChain hc.2 he'

/-- Minimum element of a nonempty `List ℝ`. -/
@[expose] def listMin : (l : List ℝ) → l ≠ [] → ℝ
  | [], h => False.elim (h rfl)
  | [x], _ => x
  | x :: y :: zs, _ => min x (listMin (y :: zs) (List.cons_ne_nil y zs))

private lemma listMin_le_of_mem {l : List ℝ} (hl : l ≠ []) {x : ℝ} (hx : x ∈ l) :
    listMin l hl ≤ x := by
  match l with
  | [] => exact False.elim (hl rfl)
  | [a] =>
    rw [List.mem_singleton] at hx
    subst hx; rfl
  | a :: b :: cs =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (listMin_le_of_mem (List.cons_ne_nil b cs) hx')

private lemma exists_mem_listMin (l : List ℝ) (hl : l ≠ []) :
    ∃ x ∈ l, listMin l hl = x := by
  match l with
  | [] => exact False.elim (hl rfl)
  | [a] => exact ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: cs =>
    obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_listMin (b :: cs) (List.cons_ne_nil b cs)
    rcases le_total a m with ham | hma
    · refine ⟨a, List.mem_cons_self, ?_⟩
      simp [listMin, hm_eq, min_eq_left ham]
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
      simp [listMin, hm_eq, min_eq_right hma]

private lemma listMin_map_of_monotoneOn {φ : ℝ → ℝ} {S : Set ℝ} (hφ : MonotoneOn φ S)
    {l : List ℝ} (hl : l ≠ []) (hlS : ∀ x ∈ l, x ∈ S) :
    listMin (l.map φ) (mt List.map_eq_nil_iff.mp hl) = φ (listMin l hl) := by
  match l with
  | [] => exact False.elim (hl rfl)
  | [a] => rfl
  | a :: b :: cs =>
    have hbcs_S : ∀ x ∈ b :: cs, x ∈ S := fun x hx ↦ hlS x (List.mem_cons_of_mem a hx)
    have ih := listMin_map_of_monotoneOn hφ (List.cons_ne_nil b cs) hbcs_S
    obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_listMin (b :: cs) (List.cons_ne_nil b cs)
    have haS : a ∈ S := hlS a List.mem_cons_self
    have hmS : listMin (b :: cs) (List.cons_ne_nil b cs) ∈ S := hm_eq ▸ hbcs_S m hm_mem
    change min (φ a)
      (listMin ((b :: cs).map φ) (mt List.map_eq_nil_iff.mp (List.cons_ne_nil b cs))) =
      φ (min a (listMin (b :: cs) (List.cons_ne_nil b cs)))
    rw [ih]
    rcases le_total a (listMin (b :: cs) (List.cons_ne_nil b cs)) with hle | hge
    · rw [min_eq_left hle, min_eq_left (hφ haS hmS hle)]
    · rw [min_eq_right hge, min_eq_right (hφ hmS haS hge)]

/-- A temporally ordered storyline from vertex $s$ to vertex $t$ in a coherence graph $G$,
having at least two vertices (at least one edge) and consecutive edges in $G$. -/
structure Storyline {n : ℕ} (G : CoherenceGraph n) (s t : Fin n) where
  /-- Ordered list of vertices visited by the storyline. -/
  vertices : List (Fin n)
  two_le_length : 2 ≤ vertices.length
  isChain_adj : List.IsChain G.adj vertices
  head_eq : vertices.head (List.ne_nil_of_length_pos (by omega)) = s
  getLast_eq : vertices.getLast (List.ne_nil_of_length_pos (by omega)) = t

/-- Extensionality for storylines with the same endpoints. -/
theorem Storyline.ext {n : ℕ} {G : CoherenceGraph n} {s t : Fin n}
    {π₁ π₂ : Storyline G s t} (h : π₁.vertices = π₂.vertices) : π₁ = π₂ := by
  cases π₁; cases π₂; subst h; rfl

/-- Transport a storyline along a uniform power rescaling of the coherence graph. -/
@[expose] def Storyline.rescale {n : ℕ} {G : CoherenceGraph n} {s t : Fin n}
    (π : Storyline G s t) (lam : ℝ) (hlam : 0 < lam) :
    Storyline (G.rescale lam hlam) s t where
  vertices := π.vertices
  two_le_length := π.two_le_length
  isChain_adj := π.isChain_adj
  head_eq := π.head_eq
  getLast_eq := π.getLast_eq

/-- The vertices of any storyline are strictly temporally ordered. -/
theorem Storyline.isChain_lt {n : ℕ} {G : CoherenceGraph n} {s t : Fin n}
    (π : Storyline G s t) : List.IsChain (· < ·) π.vertices :=
  π.isChain_adj.imp (fun _ _ h ↦ G.temporal h)

/-- Every edge along a storyline belongs to the coherence graph and satisfies $e_1 < e_2$. -/
theorem Storyline.adj_of_mem_pathEdges {n : ℕ} {G : CoherenceGraph n} {s t : Fin n}
    (π : Storyline G s t) {e : Fin n × Fin n} (he : e ∈ pathEdges π.vertices) :
    G.adj e.1 e.2 ∧ e.1 < e.2 := by
  have hadj := pathEdges_adj_of_isChain π.isChain_adj he
  exact ⟨hadj, G.temporal hadj⟩

/-- The maximin (bottleneck) score $\sigma(\pi) = \min_{e \in \pi} F(A_e, T_e)$ of a storyline
$\pi$ under combinator $F$. -/
def bottleneckScore (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) : ℝ :=
  listMin ((pathEdges π.vertices).map (fun e ↦ F (G.A e.1 e.2) (G.T e.1 e.2)))
    (mt List.map_eq_nil_iff.mp (pathEdges_ne_nil_of_two_le_length π.two_le_length))

theorem bottleneckScore_def (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) :
    bottleneckScore F G π =
      listMin ((pathEdges π.vertices).map (fun e ↦ F (G.A e.1 e.2) (G.T e.1 e.2)))
        (mt List.map_eq_nil_iff.mp (pathEdges_ne_nil_of_two_le_length π.two_le_length)) := by
  rfl

/-- A storyline $\pi$ between $s$ and $t$ is maximin-optimal under $F$ if its bottleneck score
is at least that of every $s$--$t$ storyline in $G$. -/
def IsMaximinOptimal (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) : Prop :=
  ∀ π' : Storyline G s t, bottleneckScore F G π' ≤ bottleneckScore F G π

theorem isMaximinOptimal_def (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) :
    IsMaximinOptimal F G π =
      (∀ π' : Storyline G s t, bottleneckScore F G π' ≤ bottleneckScore F G π) := by
  rfl

/-- The bottleneck edge set $\arg\min_{e \in \pi} F(A_e, T_e)$ of a storyline $\pi$. -/
def bottleneckEdges (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) : Set (Fin n × Fin n) :=
  { e | e ∈ pathEdges π.vertices ∧ F (G.A e.1 e.2) (G.T e.1 e.2) = bottleneckScore F G π }

theorem bottleneckEdges_def (F : ℝ → ℝ → ℝ) {n : ℕ} (G : CoherenceGraph n) {s t : Fin n}
    (π : Storyline G s t) :
    bottleneckEdges F G π =
      { e | e ∈ pathEdges π.vertices ∧ F (G.A e.1 e.2) (G.T e.1 e.2) = bottleneckScore F G π } :=
  by rfl

/-- Step 1 of Corollary `cor:maximin-scale-inv`: any strictly increasing transformation $\varphi$
commutes with the bottleneck score and leaves the maximin preorder, optimal storylines, and
bottleneck edge sets invariant. -/
theorem bottleneckScore_comp_strictMonoOn {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : StrictMonoOn φ S)
    (hFS : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t ∈ S)
    {n : ℕ} (G : CoherenceGraph n) {s t : Fin n} (π : Storyline G s t) :
    bottleneckScore (fun a t ↦ φ (F a t)) G π = φ (bottleneckScore F G π) := by
  rw [bottleneckScore_def, bottleneckScore_def]
  have hmap : (pathEdges π.vertices).map (fun e ↦ φ (F (G.A e.1 e.2) (G.T e.1 e.2))) =
      ((pathEdges π.vertices).map (fun e ↦ F (G.A e.1 e.2) (G.T e.1 e.2))).map φ := by
    simp [List.map_map]
  have hmemS : ∀ x ∈ (pathEdges π.vertices).map (fun e ↦ F (G.A e.1 e.2) (G.T e.1 e.2)),
      x ∈ S := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, _, rfl⟩
    exact hFS _ (G.A_mem e.1 e.2) _ (G.T_mem e.1 e.2)
  simpa only [hmap] using listMin_map_of_monotoneOn hφ.monotoneOn
    (mt List.map_eq_nil_iff.mp (pathEdges_ne_nil_of_two_le_length π.two_le_length)) hmemS

/-- Step 1 (preorder, optimal set, and bottleneck edges): postcomposing $F$ with a strictly
increasing map $\varphi$ preserves the maximin storyline preorder, optimal storylines, and
bottleneck edge sets. -/
theorem maximin_invariant_comp_strictMonoOn {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : StrictMonoOn φ S)
    (hFS : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t ∈ S)
    {n : ℕ} (G : CoherenceGraph n) {s t : Fin n} :
    (∀ π₁ π₂ : Storyline G s t,
      bottleneckScore (fun a t ↦ φ (F a t)) G π₁ ≤ bottleneckScore (fun a t ↦ φ (F a t)) G π₂ ↔
      bottleneckScore F G π₁ ≤ bottleneckScore F G π₂) ∧
    (∀ π : Storyline G s t,
      IsMaximinOptimal (fun a t ↦ φ (F a t)) G π ↔ IsMaximinOptimal F G π) ∧
    (∀ π : Storyline G s t,
      bottleneckEdges (fun a t ↦ φ (F a t)) G π = bottleneckEdges F G π) := by
  have hscore_mem : ∀ π : Storyline G s t, bottleneckScore F G π ∈ S := by
    intro π
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_mem_listMin
      ((pathEdges π.vertices).map (fun e ↦ F (G.A e.1 e.2) (G.T e.1 e.2)))
      (mt List.map_eq_nil_iff.mp (pathEdges_ne_nil_of_two_le_length π.two_le_length))
    rw [bottleneckScore_def, hx_eq]
    rw [List.mem_map] at hx_mem
    rcases hx_mem with ⟨e, _, rfl⟩
    exact hFS _ (G.A_mem e.1 e.2) _ (G.T_mem e.1 e.2)
  have hpre : ∀ π₁ π₂ : Storyline G s t,
      bottleneckScore (fun a t ↦ φ (F a t)) G π₁ ≤ bottleneckScore (fun a t ↦ φ (F a t)) G π₂ ↔
      bottleneckScore F G π₁ ≤ bottleneckScore F G π₂ := by
    intro π₁ π₂
    rw [bottleneckScore_comp_strictMonoOn hφ hFS G π₁,
      bottleneckScore_comp_strictMonoOn hφ hFS G π₂,
      hφ.le_iff_le (hscore_mem π₁) (hscore_mem π₂)]
  refine ⟨hpre, fun π ↦ ?_, fun π ↦ ?_⟩
  · simp only [isMaximinOptimal_def, hpre]
  · ext e
    simp only [bottleneckEdges_def, Set.mem_ofPred_eq,
      bottleneckScore_comp_strictMonoOn hφ hFS G π]
    refine and_congr_right fun _ ↦ ?_
    exact hφ.injOn.eq_iff (hFS _ (G.A_mem e.1 e.2) _ (G.T_mem e.1 e.2)) (hscore_mem π)

/-- Step 2 of Corollary `cor:maximin-scale-inv`: for $C_{\mathrm{GM}}$, $C_{\min}$, and
$C_{\max}$, uniform power rescaling $A' = A^\lambda, T' = T^\lambda$ ($\lambda > 0$) leaves
the maximin storyline preorder, optimal storylines, and bottleneck edges invariant on every
coherence graph. -/
theorem maximin_scale_invariant_GM_Min_Max {F : ℝ → ℝ → ℝ}
    (hF : F = coherenceGM ∨ F = coherenceMin ∨ F = coherenceMax)
    {n : ℕ} (G : CoherenceGraph n) (lam : ℝ) (hlam : 0 < lam) {s t : Fin n} :
    (∀ π₁ π₂ : Storyline G s t,
      bottleneckScore F (G.rescale lam hlam) (π₁.rescale lam hlam) ≤
        bottleneckScore F (G.rescale lam hlam) (π₂.rescale lam hlam) ↔
      bottleneckScore F G π₁ ≤ bottleneckScore F G π₂) ∧
    (∀ π : Storyline G s t,
      IsMaximinOptimal F (G.rescale lam hlam) (π.rescale lam hlam) ↔
      IsMaximinOptimal F G π) ∧
    (∀ π : Storyline G s t,
      bottleneckEdges F (G.rescale lam hlam) (π.rescale lam hlam) =
      bottleneckEdges F G π) := by
  have hφ : StrictMonoOn (fun x : ℝ ↦ x ^ lam) (Set.Ici 0) :=
    fun x hx y _ hxy ↦ Real.rpow_lt_rpow hx hxy hlam
  have hFS : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t ∈ Set.Ici (0 : ℝ) := by
    intro a ha t ht
    rcases hF with rfl | rfl | rfl
    · exact (coherenceGM_mem_Icc ha ht).1
    · exact (coherenceMin_mem_Icc ha ht).1
    · exact (coherenceMax_mem_Icc ha ht).1
  have hresc : ∀ π : Storyline G s t,
      bottleneckScore F (G.rescale lam hlam) (π.rescale lam hlam) =
      bottleneckScore (fun a t ↦ (F a t) ^ lam) G π := by
    intro π
    simp only [bottleneckScore_def, CoherenceGraph.rescale, Storyline.rescale]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    rcases hF with rfl | rfl | rfl
    · exact coherenceGM_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1
    · exact coherenceMin_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1 hlam.le
    · exact coherenceMax_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1 hlam.le
  have hresc_edges : ∀ π : Storyline G s t,
      bottleneckEdges F (G.rescale lam hlam) (π.rescale lam hlam) =
      bottleneckEdges (fun a t ↦ (F a t) ^ lam) G π := by
    intro π
    rw [bottleneckEdges_def, bottleneckEdges_def, hresc π]
    ext e
    simp only [Set.mem_ofPred_eq, CoherenceGraph.rescale, Storyline.rescale]
    refine and_congr_right fun _ ↦ ?_
    rcases hF with rfl | rfl | rfl
    · rw [coherenceGM_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1]
    · rw [coherenceMin_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1 hlam.le]
    · rw [coherenceMax_rpow_distrib (G.A_mem e.1 e.2).1 (G.T_mem e.1 e.2).1 hlam.le]
  obtain ⟨hpre, hopt, hedges⟩ := maximin_invariant_comp_strictMonoOn hφ hFS G (s := s) (t := t)
  refine ⟨fun π₁ π₂ ↦ ?_, fun π ↦ ?_, fun π ↦ ?_⟩
  · rw [hresc π₁, hresc π₂]; exact hpre π₁ π₂
  · constructor
    · intro h π'
      have h' := h (π'.rescale lam hlam)
      rw [hresc π', hresc π] at h'
      exact (hpre π' π).mp h'
    · intro h π'
      let π₀ : Storyline G s t :=
        ⟨π'.vertices, π'.two_le_length, π'.isChain_adj, π'.head_eq, π'.getLast_eq⟩
      have hπ₀ : π₀.rescale lam hlam = π' := by cases π'; rfl
      rw [← hπ₀, hresc π₀, hresc π]
      exact (hpre π₀ π).mpr (h π₀)
  · rw [hresc_edges π]; exact hedges π

private def diamondAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

private lemma diamondAdj_temporal {u v : Fin 4} (h : diamondAdj u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def diamondGraph (a₁ t₁ a₂ t₂ : ℝ)
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    CoherenceGraph 4 where
  adj := diamondAdj
  temporal := diamondAdj_temporal
  A := fun u v ↦ if u = 0 ∧ v = 1 then a₁ else if u = 0 ∧ v = 2 then a₂ else 1
  T := fun u v ↦ if u = 0 ∧ v = 1 then t₁ else if u = 0 ∧ v = 2 then t₂ else 1
  A_mem := fun u v ↦ by
    split_ifs
    · exact ha₁
    · exact ha₂
    · exact ⟨zero_le_one, le_rfl⟩
  T_mem := fun u v ↦ by
    split_ifs
    · exact ht₁
    · exact ht₂
    · exact ⟨zero_le_one, le_rfl⟩

private def diamondPath₁ (G : CoherenceGraph 4)
    (h01 : G.adj 0 1) (h13 : G.adj 1 3) : Storyline G 0 3 where
  vertices := [0, 1, 3]
  two_le_length := by decide
  isChain_adj := List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h13, .singleton 3⟩⟩
  head_eq := rfl
  getLast_eq := rfl

private def diamondPath₂ (G : CoherenceGraph 4)
    (h02 : G.adj 0 2) (h23 : G.adj 2 3) : Storyline G 0 3 where
  vertices := [0, 2, 3]
  two_le_length := by decide
  isChain_adj := List.isChain_cons_cons.mpr ⟨h02, List.isChain_cons_cons.mpr ⟨h23, .singleton 3⟩⟩
  head_eq := rfl
  getLast_eq := rfl

private lemma diamond_storylines_exhaust {a₁ t₁ a₂ t₂ : ℝ}
    {ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1} {ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1}
    {ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1} {ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1}
    (π : Storyline (diamondGraph a₁ t₁ a₂ t₂ ha₁ ht₁ ha₂ ht₂) 0 3) :
    π.vertices = [0, 1, 3] ∨ π.vertices = [0, 2, 3] := by
  have hlen := π.two_le_length
  have hchain := π.isChain_adj
  have hhead := π.head_eq
  have hlast := π.getLast_eq
  match hvs : π.vertices with
  | [] | [_] => simp [hvs] at hlen
  | u :: v :: ws =>
    simp only [hvs, List.head_cons] at hhead
    subst hhead
    rw [hvs, List.isChain_cons_cons] at hchain
    have hadj0 : diamondAdj 0 v := hchain.1
    have hv12 : v = 1 ∨ v = 2 := by
      rcases hadj0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) h)
      · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) h)
    match ws with
    | [] =>
      simp only [hvs, List.getLast_cons_cons, List.getLast_singleton] at hlast
      rcases hv12 with rfl | rfl
      · exact False.elim ((by decide : (1 : Fin 4) ≠ 3) hlast)
      · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) hlast)
    | [w] =>
      simp only [hvs, List.getLast_cons_cons, List.getLast_singleton] at hlast
      subst hlast
      rcases hv12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    | w :: z :: zs =>
      have hchain2 := hchain.2
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hchain2
      have hadj_vw : diamondAdj v w := hchain2.1
      have hadj_wz : diamondAdj w z := hchain2.2.1
      have hw3 : w = 3 := by
        rcases hv12 with rfl | rfl
        · rcases hadj_vw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact False.elim ((by decide : (1 : Fin 4) ≠ 0) h)
          · exact False.elim ((by decide : (1 : Fin 4) ≠ 0) h)
          · rfl
          · exact False.elim ((by decide : (1 : Fin 4) ≠ 2) h)
        · rcases hadj_vw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact False.elim ((by decide : (2 : Fin 4) ≠ 0) h)
          · exact False.elim ((by decide : (2 : Fin 4) ≠ 0) h)
          · exact False.elim ((by decide : (2 : Fin 4) ≠ 1) h)
          · rfl
      subst hw3
      rcases hadj_wz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 0) h)
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 0) h)
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 1) h)
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 2) h)

/-- Step 3 of Corollary `cor:maximin-scale-inv`: for every finite $\alpha \ne 0$, there exist
a 4-vertex coherence graph and rescaling $\lambda = 2 > 0$ that strictly reverses which
storyline between endpoints $0$ and $3$ is maximin-optimal. -/
theorem exists_coherenceGraph_not_maximin_scale_invariant {α : ℝ} (hα : α ≠ 0) :
    ∃ (G : CoherenceGraph 4) (lam : ℝ) (hlam : 0 < lam) (π₁ π₂ : Storyline G 0 3),
      IsMaximinOptimal (powerMean α) G π₂ ∧
      ¬ IsMaximinOptimal (powerMean α) G π₁ ∧
      IsMaximinOptimal (powerMean α) (G.rescale lam hlam) (π₁.rescale lam hlam) ∧
      ¬ IsMaximinOptimal (powerMean α) (G.rescale lam hlam) (π₂.rescale lam hlam) := by
  obtain ⟨a₁, t₁, a₂, t₂, ha₁, ht₁, ha₂, ht₂, hlt1, hlt2⟩ := exists_opposite_pairs_powerMean hα
  let G := diamondGraph a₁ t₁ a₂ t₂
    (Set.Ioo_subset_Icc_self ha₁) (Set.Ioo_subset_Icc_self ht₁)
    (Set.Ioo_subset_Icc_self ha₂) (Set.Ioo_subset_Icc_self ht₂)
  have h01 : G.adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : G.adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : G.adj 1 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : G.adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let π₁ : Storyline G 0 3 := diamondPath₁ G h01 h13
  let π₂ : Storyline G 0 3 := diamondPath₂ G h02 h23
  have hexh : ∀ π : Storyline G 0 3, π = π₁ ∨ π = π₂ := fun π ↦
    (diamond_storylines_exhaust π).imp Storyline.ext Storyline.ext
  have hscore1 : bottleneckScore (powerMean α) G π₁ = powerMean α a₁ t₁ := by
    simp only [bottleneckScore_def, π₁, diamondPath₁, pathEdges_cons_cons, pathEdges_singleton,
      List.map_cons, List.map_nil, listMin, G, diamondGraph]
    norm_num [powerMean_self α zero_le_one,
      min_eq_left (powerMean_lt_one_of_mem_Ioo α ha₁ ht₁).le]
  have hscore2 : bottleneckScore (powerMean α) G π₂ = powerMean α a₂ t₂ := by
    simp only [bottleneckScore_def, π₂, diamondPath₂, pathEdges_cons_cons, pathEdges_singleton,
      List.map_cons, List.map_nil, listMin, G, diamondGraph]
    norm_num [powerMean_self α zero_le_one,
      min_eq_left (powerMean_lt_one_of_mem_Ioo α ha₂ ht₂).le]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h1_eq : powerMean α ((1 : ℝ) ^ (2 : ℝ)) ((1 : ℝ) ^ (2 : ℝ)) = 1 := by
    rw [Real.one_rpow, powerMean_self α zero_le_one]
  have hscore1_resc : bottleneckScore (powerMean α) (G.rescale 2 h2_pos) (π₁.rescale 2 h2_pos) =
      (powerMean (2 * α) a₁ t₁) ^ (2 : ℝ) := by
    simp only [bottleneckScore_def, π₁, diamondPath₁, pathEdges_cons_cons, pathEdges_singleton,
      List.map_cons, List.map_nil, listMin, CoherenceGraph.rescale, Storyline.rescale, G,
      diamondGraph, Fin.reduceEq, and_self, ↓reduceIte, h1_eq,
      powerMean_rpow_eq_powerMean_mul hα h2_pos ha₁.1 ht₁.1]
    exact min_eq_left (Real.rpow_le_one (powerMean_pos (2 * α) ha₁.1 ht₁.1).le
      (powerMean_lt_one_of_mem_Ioo (2 * α) ha₁ ht₁).le h2_pos.le)
  have hscore2_resc : bottleneckScore (powerMean α) (G.rescale 2 h2_pos) (π₂.rescale 2 h2_pos) =
      (powerMean (2 * α) a₂ t₂) ^ (2 : ℝ) := by
    simp only [bottleneckScore_def, π₂, diamondPath₂, pathEdges_cons_cons, pathEdges_singleton,
      List.map_cons, List.map_nil, listMin, CoherenceGraph.rescale, Storyline.rescale, G,
      diamondGraph, Fin.reduceEq, and_self, and_false, ↓reduceIte, h1_eq,
      powerMean_rpow_eq_powerMean_mul hα h2_pos ha₂.1 ht₂.1]
    exact min_eq_left (Real.rpow_le_one (powerMean_pos (2 * α) ha₂.1 ht₂.1).le
      (powerMean_lt_one_of_mem_Ioo (2 * α) ha₂ ht₂).le h2_pos.le)
  have hlt_resc : bottleneckScore (powerMean α) (G.rescale 2 h2_pos) (π₂.rescale 2 h2_pos) <
      bottleneckScore (powerMean α) (G.rescale 2 h2_pos) (π₁.rescale 2 h2_pos) := by
    rw [hscore1_resc, hscore2_resc]
    exact Real.rpow_lt_rpow (powerMean_pos (2 * α) ha₂.1 ht₂.1).le hlt2 h2_pos
  have hexh_resc : ∀ π' : Storyline (G.rescale 2 h2_pos) 0 3,
      π' = π₁.rescale 2 h2_pos ∨ π' = π₂.rescale 2 h2_pos := by
    intro π'
    let π₀ : Storyline G 0 3 :=
      ⟨π'.vertices, π'.two_le_length, π'.isChain_adj, π'.head_eq, π'.getLast_eq⟩
    rcases hexh π₀ with h1 | h2
    · left; apply Storyline.ext
      exact (congrArg Storyline.vertices h1 : π₀.vertices = π₁.vertices)
    · right; apply Storyline.ext
      exact (congrArg Storyline.vertices h2 : π₀.vertices = π₂.vertices)
  refine ⟨G, 2, h2_pos, π₁, π₂, ?_, ?_, ?_, ?_⟩
  · intro π'
    rcases hexh π' with rfl | rfl
    · rw [hscore1, hscore2]; exact hlt1.le
    · exact le_rfl
  · intro hopt
    exact not_lt_of_ge (hopt π₂) (by rw [hscore1, hscore2]; exact hlt1)
  · intro π'
    rcases hexh_resc π' with rfl | rfl
    · exact le_rfl
    · exact hlt_resc.le
  · intro hopt
    exact not_lt_of_ge (hopt (π₁.rescale 2 h2_pos)) hlt_resc

/-! ### Section 3: Conditional Axiomatic Characterization of the Geometric Mean -/

/-- A function $F \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a coherence combinator on
$[0, 1]^2$ if it maps $[0, 1]^2$ into $[0, 1]$. -/
def IsCoherenceCombinator (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t ∈ Set.Icc (0 : ℝ) 1

theorem isCoherenceCombinator_def (F : ℝ → ℝ → ℝ) :
    IsCoherenceCombinator F =
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t ∈ Set.Icc (0 : ℝ) 1) := by
  rfl

/-- **Axiom A1** (Boundary/veto): $F(0, t) = F(t, 0) = 0$ for all $t \in [0, 1]$, and
$F(1, 1) = 1$. -/
def AxiomA1 (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, F 0 t = 0 ∧ F t 0 = 0) ∧ F 1 1 = 1

theorem axiomA1_def (F : ℝ → ℝ → ℝ) :
    AxiomA1 F = ((∀ t ∈ Set.Icc (0 : ℝ) 1, F 0 t = 0 ∧ F t 0 = 0) ∧ F 1 1 = 1) := by
  rfl

/-- **Axiom A2** (Symmetry): $F(a, t) = F(t, a)$ for all $a, t \in (0, 1]$. -/
def AxiomA2 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, F a t = F t a

theorem axiomA2_def (F : ℝ → ℝ → ℝ) :
    AxiomA2 F = (∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, F a t = F t a) := by
  rfl

/-- **Axiom A3** (Log-additivity): $F > 0$ on $(0, 1]^2$ and there exist
$f, g \colon [0, \infty) \to [0, \infty)$ such that
$-\log F(a, t) = f(-\log a) + g(-\log t)$ for all $a, t \in (0, 1]$. -/
def AxiomA3 (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < F a t) ∧
  ∃ f g : ℝ → ℝ, (∀ x ≥ 0, 0 ≤ f x ∧ 0 ≤ g x) ∧
    ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -Real.log (F a t) = f (-Real.log a) + g (-Real.log t)

theorem axiomA3_def (F : ℝ → ℝ → ℝ) :
    AxiomA3 F =
      ((∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < F a t) ∧
       ∃ f g : ℝ → ℝ, (∀ x ≥ 0, 0 ≤ f x ∧ 0 ≤ g x) ∧
         ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
           -Real.log (F a t) = f (-Real.log a) + g (-Real.log t)) := by
  rfl

/-- **Axiom A4** (Normalization): $F(a, a) = a$ for all $a \in [0, 1]$. -/
def AxiomA4 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) 1, F a a = a

theorem axiomA4_def (F : ℝ → ℝ → ℝ) :
    AxiomA4 F = (∀ a ∈ Set.Icc (0 : ℝ) 1, F a a = a) := by
  rfl

/-- `coherenceGM` is a coherence combinator satisfying Axioms A1--A4. -/
theorem coherenceGM_satisfies_axioms :
    IsCoherenceCombinator coherenceGM ∧
    AxiomA1 coherenceGM ∧ AxiomA2 coherenceGM ∧ AxiomA3 coherenceGM ∧ AxiomA4 coherenceGM := by
  refine ⟨fun a ha t ht ↦ coherenceGM_mem_Icc ha ht,
    ⟨fun t _ ↦ ⟨coherenceGM_zero_left t, coherenceGM_zero_right t⟩, coherenceGM_one_one⟩,
    fun a _ t _ ↦ coherenceGM_comm a t, ?_, fun a ha ↦ coherenceGM_self ha.1⟩
  refine ⟨fun a ha t ht ↦ coherenceGM_pos ha.1 ht.1,
    fun x ↦ x / 2, fun x ↦ x / 2, fun x hx ↦ ⟨by linarith, by linarith⟩, fun a ha t ht ↦ ?_⟩
  linarith [neg_log_coherenceGM ha ht]

/-- **Theorem `thm:axioms` (Conditional axiomatic characterization)**: any combinator
$F \colon [0, 1]^2 \to [0, 1]$ satisfying Axioms A1--A4 coincides with $C_{\mathrm{GM}}(a, t) =
\sqrt{a \cdot t}$ on all of $[0, 1]^2$. -/
theorem axiomatic_characterization_GM {F : ℝ → ℝ → ℝ}
    (h1 : AxiomA1 F) (h2 : AxiomA2 F) (h3 : AxiomA3 F) (h4 : AxiomA4 F) :
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, F a t = coherenceGM a t := by
  obtain ⟨hpos, f, g, hfg_nonneg, hfg⟩ := h3
  have h1_mem_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have h0_sum : f 0 + g 0 = 0 := by
    have h := hfg 1 h1_mem_Ioc 1 h1_mem_Ioc
    rw [h1.2, Real.log_one, neg_zero] at h
    exact h.symm
  have hf0 : f 0 = 0 := by linarith [(hfg_nonneg 0 le_rfl).1, (hfg_nonneg 0 le_rfl).2, h0_sum]
  have hg0 : g 0 = 0 := by linarith [(hfg_nonneg 0 le_rfl).1, (hfg_nonneg 0 le_rfl).2, h0_sum]
  have hexp_mem : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ∈ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    ⟨Real.exp_pos (-x), Real.exp_le_one_iff.mpr (by linarith)⟩
  have hfg_eq : ∀ x : ℝ, 0 ≤ x → f x = g x := by
    intro x hx
    have hsym := h2 (Real.exp (-x)) (hexp_mem x hx) 1 h1_mem_Ioc
    have hlog := congrArg (fun r ↦ -Real.log r) hsym
    rw [hfg (Real.exp (-x)) (hexp_mem x hx) 1 h1_mem_Ioc,
      hfg 1 h1_mem_Ioc (Real.exp (-x)) (hexp_mem x hx),
      Real.log_exp, neg_neg, Real.log_one, neg_zero, hf0, hg0] at hlog
    linarith
  have hf_half : ∀ x : ℝ, 0 ≤ x → f x = x / 2 := by
    intro x hx
    have hexp_Icc : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (hexp_mem x hx)
    have hdiag := h4 (Real.exp (-x)) hexp_Icc
    have hlog := congrArg (fun r ↦ -Real.log r) hdiag
    have hfx : f x = g x := hfg_eq x hx
    rw [hfg (Real.exp (-x)) (hexp_mem x hx) (Real.exp (-x)) (hexp_mem x hx),
      Real.log_exp, neg_neg, hfx] at hlog
    linarith
  have hIoc : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, F a t = coherenceGM a t := by
    intro a ha t ht
    have hna : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2)
    have hnt : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    have hlog_eq : Real.log (F a t) = Real.log (coherenceGM a t) := by
      have h1_eq := hfg a ha t ht
      rw [← hfg_eq (-Real.log t) hnt, hf_half (-Real.log a) hna,
        hf_half (-Real.log t) hnt] at h1_eq
      have h2_eq := neg_log_coherenceGM ha ht
      linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos a ha t ht))
      (Set.mem_Ioi.mpr (coherenceGM_pos ha.1 ht.1)) hlog_eq
  intro a ha t ht
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · rw [(h1.1 t ht).1, coherenceGM_zero_left]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [(h1.1 a ha).2, coherenceGM_zero_right]
    · exact hIoc a ⟨ha_pos, ha.2⟩ t ⟨ht_pos, ht.2⟩

/-! ### Section 4: Axiom Ablation (Table 1) -/

/-- Row 1 of Table 1: surviving-channel extension $F(0, t) = F(t, 0) = t$, equal to
$\sqrt{a \cdot t}$ on $(0, 1]^2$. -/
def survivingChannelGM (a t : ℝ) : ℝ :=
  if a = 0 then t else if t = 0 then a else √(a * t)

theorem survivingChannelGM_def (a t : ℝ) :
    survivingChannelGM a t = if a = 0 then t else if t = 0 then a else √(a * t) := by
  rfl

/-- Row 2 of Table 1: asymmetric weighted geometric mean $F_w(a, t) = a^w t^{1 - w}$. -/
def weightedGM (w a t : ℝ) : ℝ :=
  a ^ w * t ^ (1 - w)

theorem weightedGM_def (w a t : ℝ) : weightedGM w a t = a ^ w * t ^ (1 - w) := by rfl

/-- Row 4 of Table 1: power-scaled geometric mean $F_\beta(a, t) = (a \cdot t)^\beta$. -/
def powerScaledGM (β a t : ℝ) : ℝ :=
  (a * t) ^ β

theorem powerScaledGM_def (β a t : ℝ) : powerScaledGM β a t = (a * t) ^ β := by rfl

/-- **Table 1, Row 1 (Drop A1)**: `survivingChannelGM` is a coherence combinator satisfying
A2, A3, and A4, failing A1, and differing from `coherenceGM` on $[0, 1]^2$. -/
theorem axiom_ablation_A1 :
    IsCoherenceCombinator survivingChannelGM ∧
    ¬ AxiomA1 survivingChannelGM ∧
    AxiomA2 survivingChannelGM ∧
    AxiomA3 survivingChannelGM ∧
    AxiomA4 survivingChannelGM ∧
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      survivingChannelGM a t ≠ coherenceGM a t := by
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hopen : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      survivingChannelGM a t = coherenceGM a t := by
    intro a ha t ht
    rw [survivingChannelGM_def, coherenceGM_def]
    split_ifs with h1 h2
    · exact False.elim (ha.1.ne' h1)
    · exact False.elim (ht.1.ne' h2)
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, 0, h0_mem, 1, h1_mem, ?_⟩
  · intro a ha t ht
    rw [survivingChannelGM_def]
    split_ifs with ha0 ht0
    · exact ht
    · exact ha
    · rw [← coherenceGM_def]; exact coherenceGM_mem_Icc ha ht
  · intro h1
    have h01 := (h1.1 1 h1_mem).1
    rw [survivingChannelGM_def] at h01
    norm_num at h01
  · intro a ha t ht
    rw [hopen a ha t ht, hopen t ht a ha, coherenceGM_comm]
  · refine ⟨fun a ha t ht ↦ ?_, fun x ↦ x / 2, fun x ↦ x / 2,
      fun x hx ↦ ⟨by linarith, by linarith⟩, fun a ha t ht ↦ ?_⟩
    · rw [hopen a ha t ht]; exact coherenceGM_pos ha.1 ht.1
    · rw [hopen a ha t ht]; linarith [neg_log_coherenceGM ha ht]
  · intro a ha
    rw [survivingChannelGM_def]
    split_ifs with ha0
    · rfl
    · exact Real.sqrt_mul_self ha.1
  · rw [survivingChannelGM_def, coherenceGM_zero_left]
    norm_num

/-- **Table 1, Row 2 (Drop A2)**: for any $w \in (0, 1)$ with $w \ne 1/2$, `weightedGM w` is a
coherence combinator satisfying A1, A3, and A4, failing A2, and differing from `coherenceGM` on
$[0, 1]^2$. -/
theorem axiom_ablation_A2 {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : w ≠ 1 / 2) :
    IsCoherenceCombinator (weightedGM w) ∧
    AxiomA1 (weightedGM w) ∧
    ¬ AxiomA2 (weightedGM w) ∧
    AxiomA3 (weightedGM w) ∧
    AxiomA4 (weightedGM w) ∧
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      weightedGM w a t ≠ coherenceGM a t := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have h1_mem_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_mem_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hhalf_mem_Ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlog_half : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hne_val : weightedGM w 1 (1 / 2) ≠ coherenceGM 1 (1 / 2) := by
    intro heq
    rw [weightedGM_def, coherenceGM_def, Real.one_rpow, one_mul, one_mul,
      Real.sqrt_eq_rpow] at heq
    have hlog := congrArg Real.log heq
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hweq : 1 - w = 1 / 2 := (mul_eq_mul_right_iff.mp hlog).resolve_right hlog_half
    exact hw_ne (by linear_combination -hweq)
  refine ⟨?_, ?_, ?_, ?_, ?_, 1, h1_mem_Icc, 1 / 2, hhalf_mem_Icc, hne_val⟩
  · intro a ha t ht
    rw [weightedGM_def]
    refine ⟨mul_nonneg (Real.rpow_nonneg ha.1 w) (Real.rpow_nonneg ht.1 (1 - w)), ?_⟩
    calc
      a ^ w * t ^ (1 - w) ≤ 1 * 1 :=
        mul_le_mul (Real.rpow_le_one ha.1 ha.2 hw.1.le)
          (Real.rpow_le_one ht.1 ht.2 h1w.le) (Real.rpow_nonneg ht.1 (1 - w)) zero_le_one
      _ = 1 := one_mul 1
  · refine ⟨fun t _ ↦ ?_, ?_⟩
    · rw [weightedGM_def, weightedGM_def, Real.zero_rpow hw.1.ne', Real.zero_rpow h1w.ne']
      simp
    · rw [weightedGM_def, Real.one_rpow, Real.one_rpow, one_mul]
  · intro h2
    have hsym := h2 1 h1_mem_Ioc (1 / 2) hhalf_mem_Ioc
    rw [weightedGM_def, weightedGM_def, Real.one_rpow, Real.one_rpow, one_mul, mul_one] at hsym
    have hlog := congrArg Real.log hsym
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hweq : 1 - w = w := (mul_eq_mul_right_iff.mp hlog).resolve_right hlog_half
    have hw_half : w = 1 / 2 := by
      have h2w : 2 * w = 1 := by linear_combination -hweq
      linarith
    exact hw_ne hw_half
  · refine ⟨fun a ha t ht ↦ ?_, fun x ↦ w * x, fun x ↦ (1 - w) * x,
      fun x hx ↦ ⟨mul_nonneg hw.1.le hx, mul_nonneg h1w.le hx⟩, fun a ha t ht ↦ ?_⟩
    · rw [weightedGM_def]
      exact mul_pos (Real.rpow_pos_of_pos ha.1 w) (Real.rpow_pos_of_pos ht.1 (1 - w))
    · rw [weightedGM_def, Real.log_mul (Real.rpow_pos_of_pos ha.1 w).ne'
        (Real.rpow_pos_of_pos ht.1 (1 - w)).ne', Real.log_rpow ha.1, Real.log_rpow ht.1]
      ring
  · intro a ha
    rw [weightedGM_def]
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · rw [Real.zero_rpow hw.1.ne', zero_mul]
    · rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]

/-- **Table 1, Row 3 (Drop A3)**: for any $\alpha < 0$, `powerMean α` is a coherence combinator
satisfying A1, A2, and A4, failing A3, and differing from `coherenceGM` on $[0, 1]^2$. -/
theorem axiom_ablation_A3 {α : ℝ} (hα : α < 0) :
    IsCoherenceCombinator (powerMean α) ∧
    AxiomA1 (powerMean α) ∧
    AxiomA2 (powerMean α) ∧
    ¬ AxiomA3 (powerMean α) ∧
    AxiomA4 (powerMean α) ∧
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      powerMean α a t ≠ coherenceGM a t := by
  have hlt : powerMean α (1 / 2) 1 < coherenceGM (1 / 2) 1 := by
    rw [← powerMean_zero]
    exact powerMean_strictMonoOn (by norm_num) zero_lt_one (by norm_num) trivial trivial hα
  refine ⟨fun a ha t ht ↦ powerMean_mem_Icc α ha ht,
    ⟨fun t _ ↦ ⟨powerMean_of_neg_of_nonpos hα (Or.inl le_rfl),
      powerMean_of_neg_of_nonpos hα (Or.inr le_rfl)⟩, powerMean_self α zero_le_one⟩,
    fun a _ t _ ↦ powerMean_comm α a t,
    fun ⟨_, f, g, _, hfg⟩ ↦ not_log_additive_powerMean hα.ne ⟨f, g, hfg⟩,
    fun a ha ↦ powerMean_self α ha.1,
    1 / 2, ⟨by norm_num, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩, hlt.ne⟩

/-- Table 1, Row 3 specialization: `coherenceMin` ($M_{-\infty}$) also satisfies A1, A2, A4,
fails A3, and differs from `coherenceGM` on $[0, 1]^2$. -/
theorem axiom_ablation_A3_coherenceMin :
    IsCoherenceCombinator coherenceMin ∧
    AxiomA1 coherenceMin ∧
    AxiomA2 coherenceMin ∧
    ¬ AxiomA3 coherenceMin ∧
    AxiomA4 coherenceMin ∧
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      coherenceMin a t ≠ coherenceGM a t := by
  have hne : coherenceMin (1 / 2) 1 ≠ coherenceGM (1 / 2) 1 :=
    (lt_trans (coherenceMin_lt_coherenceHM (by norm_num) zero_lt_one (by norm_num))
      (coherenceHM_lt_coherenceGM (by norm_num) zero_lt_one (by norm_num))).ne
  refine ⟨fun a ha t ht ↦ coherenceMin_mem_Icc ha ht,
    ⟨fun t ht ↦ ⟨by rw [coherenceMin_def, min_eq_left ht.1],
      by rw [coherenceMin_def, min_eq_right ht.1]⟩, coherenceMin_self 1⟩,
    fun a _ t _ ↦ coherenceMin_comm a t,
    fun ⟨_, f, g, _, hfg⟩ ↦ not_log_additive_coherenceMin ⟨f, g, hfg⟩,
    fun a _ ↦ coherenceMin_self a,
    1 / 2, ⟨by norm_num, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩, hne⟩

/-- **Table 1, Row 4 (Drop A4)**: for any $\beta > 0$ with $\beta \ne 1/2$, `powerScaledGM β` is
a coherence combinator satisfying A1, A2, and A3, failing A4, and differing from `coherenceGM`
on $[0, 1]^2$. -/
theorem axiom_ablation_A4 {β : ℝ} (hβ : 0 < β) (hβ_ne : β ≠ 1 / 2) :
    IsCoherenceCombinator (powerScaledGM β) ∧
    AxiomA1 (powerScaledGM β) ∧
    AxiomA2 (powerScaledGM β) ∧
    AxiomA3 (powerScaledGM β) ∧
    ¬ AxiomA4 (powerScaledGM β) ∧
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      powerScaledGM β a t ≠ coherenceGM a t := by
  have hhalf_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlog_half : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hnot_diag : powerScaledGM β (1 / 2) (1 / 2) ≠ 1 / 2 := by
    intro heq
    rw [powerScaledGM_def, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)] at heq
    have hlog := congrArg Real.log heq
    rw [Real.log_rpow (by norm_num)] at hlog
    have h2β : 2 * β = 1 := by
      have hmul : (2 * β) * Real.log (1 / 2 : ℝ) = 1 * Real.log (1 / 2 : ℝ) := by linarith
      exact (mul_eq_mul_right_iff.mp hmul).resolve_right hlog_half
    exact hβ_ne (by linarith)
  have hne_gm : powerScaledGM β (1 / 2) (1 / 2) ≠ coherenceGM (1 / 2) (1 / 2) := by
    rwa [coherenceGM_self (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, fun h4 ↦ hnot_diag (h4 (1 / 2) hhalf_mem_Icc),
    1 / 2, hhalf_mem_Icc, 1 / 2, hhalf_mem_Icc, hne_gm⟩
  · intro a ha t ht
    rw [powerScaledGM_def]
    have hmul_le : a * t ≤ 1 := by
      calc
        a * t ≤ 1 * 1 := mul_le_mul ha.2 ht.2 ht.1 zero_le_one
        _ = 1 := one_mul 1
    exact ⟨Real.rpow_nonneg (mul_nonneg ha.1 ht.1) β,
      Real.rpow_le_one (mul_nonneg ha.1 ht.1) hmul_le hβ.le⟩
  · refine ⟨fun t _ ↦ ?_, ?_⟩
    · rw [powerScaledGM_def, powerScaledGM_def, zero_mul, mul_zero, Real.zero_rpow hβ.ne']
      exact ⟨rfl, rfl⟩
    · rw [powerScaledGM_def, mul_one, Real.one_rpow]
  · intro a _ t _
    rw [powerScaledGM_def, powerScaledGM_def, mul_comm]
  · refine ⟨fun a ha t ht ↦ ?_, fun x ↦ β * x, fun x ↦ β * x,
      fun x hx ↦ ⟨mul_nonneg hβ.le hx, mul_nonneg hβ.le hx⟩, fun a ha t ht ↦ ?_⟩
    · rw [powerScaledGM_def]
      exact Real.rpow_pos_of_pos (mul_pos ha.1 ht.1) β
    · rw [powerScaledGM_def, Real.log_rpow (mul_pos ha.1 ht.1), Real.log_mul ha.1.ne' ht.1.ne']
      ring

end Papers.arxiv_2606_29118
