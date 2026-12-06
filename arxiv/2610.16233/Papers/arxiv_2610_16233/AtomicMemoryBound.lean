module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16233.RandomFactBase

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Combinatorial Atomic-Fact Memory Lower Bound and Hallucination Rate Bounds

This module formalizes the combinatorial atomic-fact memory lower bound and the resulting
finite-density and sparse-limit false-positive hallucination bounds under perfect atomic recall for
*Learning Rules, Memorizing Facts: An Information-Theoretic View of Hallucination*
(`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.selectSubtuple_injective`,
  `Papers.arxiv_2610_16233.selectSubtupleRetract`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_selectSubtuple_eq`,
  `Papers.arxiv_2610_16233.condMutualInfoRVReal_selectSubtuple_eq`:
  injectivity of `selectSubtuple b_pool` on distinct candidate pools, measurable left-inverse
  retraction onto `Selector N₁ n₁`, and exact conditional mutual information equivalence
  $I_P(W; B \mid \Theta) = I_P(W; K_1 \mid \Theta)$.
* `Papers.arxiv_2610_16233.pow_mul_choose_le`,
  `Papers.arxiv_2610_16233.mul_log_div_le_log_choose_div`:
  combinatorial binomial-ratio inequality $(N_1 / L)^{n_1} \le \binom{N_1}{n_1} / \binom{L}{n_1}$
  and its logarithmic lower bound for $1 \le n_1 \le L \le N_1$.
* `Papers.arxiv_2610_16233.expect_log_choose_div_le_mutualInfoRV`,
  `Papers.arxiv_2610_16233.mutualInfoRV_acceptedSet_le_condMutualInfoRV`,
  `Papers.arxiv_2610_16233.toReal_mutualInfoRV_acceptedSet_le_condMutualInfoRVReal`:
  subset-counting mutual information lower bound
  $\mathbb E[\log(\binom{N_1}{n_1} / \binom{|\widehat K_1|}{n_1})] \le I_P(\widehat K_1; K_1)$
  and data-processing reduction to $I_P(W; K_1 \mid \Theta)$ when $K_1 \perp\!\!\!\perp \Theta$.
* `Papers.arxiv_2610_16233.integral_card_acceptedSet_eq_add_falsePositiveRate`,
  `Papers.arxiv_2610_16233.combinatorial_le_condMutualInfoRVReal`,
  `Papers.arxiv_2610_16233.atomicFactInfo_lower_bound`,
  `Papers.arxiv_2610_16233.atomicFalsePositiveRate_ge_of_condMutualInfo_le`,
  `Papers.arxiv_2610_16233.atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le`,
  `Papers.arxiv_2610_16233.liminf_ge_exp_of_finiteDensityFPR`:
  expected accepted-set cardinality $\mathbb E[L] = n_1 + (N_1 - n_1)\beta_\tau$, combinatorial and
  Jensen information lower bounds under perfect atomic recall $\alpha_\tau = 1$, finite-density
  false-positive bound
  $\beta_\tau \ge \max\{0, (\exp(-B_{\mathrm{rem}}/n_1) - \rho_1)/(1-\rho_1)\}$, and sparse
  atomic-fact limit $\rho_1 \to 0$.
* `Papers.arxiv_2610_16233.exists_atomicMemoryBound_witness`:
  non-degenerate joint witness (`N₁ = 6`, `n₁ = 2`) instantiating all hypotheses with distinct
  atomic claims, strictly positive sub-maximal atomic memory, perfect recall, and strictly interior
  false-positive rate `0 < bound ≤ β_τ < 1`.

## Source correspondence

* `rules-and-facts.tex`:
  atomic-fact recall and false-positive hallucination lower bound under a residual information
  budget.
* `Appendix.tex` (Eqs. (16)–(22), Lines 562–761): selector bijection
  equivalence,
  perfect-recall subset containment, expected accepted-set size, subset-counting entropy bound,
  binomial-ratio and Jensen inequalities, and finite-density/sparse-limit hallucination bounds.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
open InformationTheory hiding condMutualInfoRVReal condMutualInfoRVReal_comm
  condMutualInfoRVReal_nonneg condMutualInfoRVReal_eq_zero_iff

namespace Papers.arxiv_2610_16233

/-! ### 1. Atomic pool selector bijection and CMI equivalence -/

section SelectorBijection

/-- When the candidate pool `b_pool : Fin N₁ → Z_ato` consists of pairwise distinct elements,
order-preserving subtuple extraction `selectSubtuple b_pool : Selector N₁ n₁ → (Fin n₁ → Z_ato)` is
injective. -/
theorem selectSubtuple_injective {Z_ato : Type*} {N₁ n₁ : ℕ} {b_pool : Fin N₁ → Z_ato}
    (hb_inj : Function.Injective b_pool) :
    Function.Injective (selectSubtuple (n := n₁) b_pool) := by
  intro u₁ u₂ h
  rw [selectSubtuple_def, selectSubtuple_def] at h
  have hfun : ((u₁ : Finset (Fin N₁)).orderEmbOfFin u₁.card_val : Fin n₁ → Fin N₁) =
      ((u₂ : Finset (Fin N₁)).orderEmbOfFin u₂.card_val : Fin n₁ → Fin N₁) :=
    funext fun i ↦ hb_inj (congrFun h i)
  have hrange := congrArg Set.range hfun
  rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hrange
  exact Subtype.ext hrange

/-- Left-inverse retraction mapping an extracted subtuple `x : Fin n₁ → Z_ato` back to a selector in
`Selector N₁ n₁` when `x` lies in the range of `selectSubtuple b_pool`, with an arbitrary fallback
outside that range. -/
@[nolint defsWithUnderscore]
noncomputable def selectSubtupleRetract {Z_ato : Type*} {N₁ n₁ : ℕ}
    [Nonempty (Selector N₁ n₁)] (b_pool : Fin N₁ → Z_ato) (x : Fin n₁ → Z_ato) :
    Selector N₁ n₁ :=
  have := Classical.propDecidable (∃ u : Selector N₁ n₁, selectSubtuple b_pool u = x)
  if h : ∃ u : Selector N₁ n₁, selectSubtuple b_pool u = x then h.choose
  else Classical.arbitrary (Selector N₁ n₁)

/-- Definitional unfolding of `selectSubtupleRetract`. -/
theorem selectSubtupleRetract_def {Z_ato : Type*} {N₁ n₁ : ℕ}
    [Nonempty (Selector N₁ n₁)] (b_pool : Fin N₁ → Z_ato) (x : Fin n₁ → Z_ato) :
    selectSubtupleRetract b_pool x =
      have := Classical.propDecidable (∃ u : Selector N₁ n₁, selectSubtuple b_pool u = x)
      if h : ∃ u : Selector N₁ n₁, selectSubtuple b_pool u = x then h.choose
      else Classical.arbitrary (Selector N₁ n₁) := by rfl

/-- When `b_pool` is injective, `selectSubtupleRetract b_pool` is a left inverse to
`selectSubtuple b_pool`. -/
theorem selectSubtupleRetract_selectSubtuple {Z_ato : Type*} {N₁ n₁ : ℕ}
    [Nonempty (Selector N₁ n₁)] {b_pool : Fin N₁ → Z_ato} (hb_inj : Function.Injective b_pool)
    (u : Selector N₁ n₁) :
    selectSubtupleRetract b_pool (selectSubtuple b_pool u) = u := by
  rw [selectSubtupleRetract_def]
  have hex : ∃ u' : Selector N₁ n₁, selectSubtuple b_pool u' = selectSubtuple b_pool u := ⟨u, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact selectSubtuple_injective hb_inj hex.choose_spec

private lemma selectSubtupleRetract_of_not_mem_range {Z_ato : Type*} {N₁ n₁ : ℕ}
    [Nonempty (Selector N₁ n₁)] (b_pool : Fin N₁ → Z_ato) {x : Fin n₁ → Z_ato}
    (hx : x ∉ Set.range (selectSubtuple (n := n₁) b_pool)) :
    selectSubtupleRetract b_pool x = Classical.arbitrary (Selector N₁ n₁) := by
  rw [selectSubtupleRetract_def]
  dsimp only
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- Measurability of `selectSubtupleRetract b_pool` whenever `Z_ato` has measurable singletons:
`Selector N₁ n₁` is finite, so the image of `selectSubtuple b_pool` is a finite union of measurable
singletons in `Fin n₁ → Z_ato`. -/
@[fun_prop]
theorem measurable_selectSubtupleRetract {Z_ato : Type*} [MeasurableSpace Z_ato]
    [MeasurableSingletonClass Z_ato] {N₁ n₁ : ℕ} [Nonempty (Selector N₁ n₁)]
    (b_pool : Fin N₁ → Z_ato) :
    Measurable (selectSubtupleRetract (N₁ := N₁) (n₁ := n₁) b_pool) := by
  refine measurable_to_countable' fun v ↦ ?_
  set R : Set (Fin n₁ → Z_ato) := Set.range (selectSubtuple (n := n₁) b_pool)
  have hR_fin : R.Finite := Set.finite_range _
  set S : Set (Fin n₁ → Z_ato) := selectSubtupleRetract b_pool ⁻¹' {v}
  rw [(Set.inter_union_sdiff S R).symm]
  refine MeasurableSet.union (hR_fin.subset Set.inter_subset_right).measurableSet ?_
  by_cases hv : Classical.arbitrary (Selector N₁ n₁) = v
  · have hdiff : S \ R = Rᶜ := by
      ext x
      simp only [S, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        and_iff_right_iff_imp]
      intro hx; rw [selectSubtupleRetract_of_not_mem_range b_pool hx, hv]
    rw [hdiff]; exact hR_fin.measurableSet.compl
  · have hdiff : S \ R = ∅ := by
      ext x
      simp only [S, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hxv hxR; exact hv ((selectSubtupleRetract_of_not_mem_range b_pool hxR).symm.trans hxv)
    rw [hdiff]; exact MeasurableSet.empty

section CMIEquivalence

variable {Ω W Z_ato γ : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [StandardBorelSpace W]
  [Nonempty W] [MeasurableSpace Z_ato] [StandardBorelSpace Z_ato] [Nonempty Z_ato]
  [MeasurableSpace γ] {N₁ n₁ : ℕ} [Nonempty (Selector N₁ n₁)]

/-- Exact conditional mutual information equivalence $I_P(W; B \mid \Theta) = I_P(W; K_1 \mid
\Theta)$ in `ℝ≥0∞` when $B = b_{\mathrm{pool}}(K_1)$ is extracted from a fixed pool of distinct
atomic claims. -/
theorem condMutualInfoRV_selectSubtuple_eq {b_pool : Fin N₁ → Z_ato}
    (hb_inj : Function.Injective b_pool)
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hK₁ : AEMeasurable K₁ P) (hΘ : AEMeasurable Θ P) :
    condMutualInfoRV W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P =
      condMutualInfoRV W_rv K₁ Θ P := by
  have hg₁ : Measurable (fun p : γ × Selector N₁ n₁ ↦ selectSubtuple b_pool p.2) :=
    measurable_selectSubtuple.comp (measurable_const.prodMk measurable_snd)
  have hg₂ : Measurable (fun p : γ × (Fin n₁ → Z_ato) ↦ selectSubtupleRetract b_pool p.2) :=
    (measurable_selectSubtupleRetract b_pool).comp measurable_snd
  have hB : AEMeasurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) P :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hK₁
  refine le_antisymm (condMutualInfoRV_comp_right_le hg₁ hW hK₁ hΘ) ?_
  simpa only [selectSubtupleRetract_selectSubtuple hb_inj] using
    condMutualInfoRV_comp_right_le hg₂ hW hB hΘ

/-- Real-valued conditional mutual information equivalence
$I_P(W; B \mid \Theta) = I_P(W; K_1 \mid \Theta)$ for an injective atomic candidate pool
`b_pool`. -/
theorem condMutualInfoRVReal_selectSubtuple_eq {b_pool : Fin N₁ → Z_ato}
    (hb_inj : Function.Injective b_pool)
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hK₁ : AEMeasurable K₁ P) (hΘ : AEMeasurable Θ P) :
    condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P =
      condMutualInfoRVReal W_rv K₁ Θ P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condMutualInfoRV_selectSubtuple_eq hb_inj hW hK₁ hΘ]

end CMIEquivalence

end SelectorBijection

/-! ### 2. Combinatorial binomial-ratio inequality -/

section BinomialRatio

private lemma pow_mul_descFactorial_le {n₁ L N₁ : ℕ} (hnL : n₁ ≤ L) (hLN : L ≤ N₁) :
    N₁ ^ n₁ * Nat.descFactorial L n₁ ≤ L ^ n₁ * Nat.descFactorial N₁ n₁ := by
  induction n₁ with
  | zero => simp
  | succ k ih =>
    have hkL : k ≤ L := Nat.le_of_succ_le hnL
    have hkN : k ≤ N₁ := hkL.trans hLN
    have hstep : N₁ * (L - k) ≤ L * (N₁ - k) := by zify [hkL, hkN]; nlinarith
    calc N₁ ^ (k + 1) * Nat.descFactorial L (k + 1)
        = (N₁ * (L - k)) * (N₁ ^ k * Nat.descFactorial L k) := by
            rw [pow_succ', Nat.descFactorial_succ]; ring
      _ ≤ (L * (N₁ - k)) * (L ^ k * Nat.descFactorial N₁ k) := Nat.mul_le_mul hstep (ih hkL)
      _ = L ^ (k + 1) * Nat.descFactorial N₁ (k + 1) := by
            rw [pow_succ', Nat.descFactorial_succ]; ring

/-- Polynomial-binomial comparison: for natural numbers `n₁ ≤ L ≤ N₁`,
$N_1^{n_1} \binom{L}{n_1} \le L^{n_1} \binom{N_1}{n_1}$ in $\mathbb R$. -/
theorem pow_mul_choose_le {n₁ L N₁ : ℕ} (hnL : n₁ ≤ L) (hLN : L ≤ N₁) :
    (N₁ : ℝ) ^ n₁ * (Nat.choose L n₁ : ℝ) ≤ (L : ℝ) ^ n₁ * (Nat.choose N₁ n₁ : ℝ) := by
  have hnat : N₁ ^ n₁ * Nat.choose L n₁ ≤ L ^ n₁ * Nat.choose N₁ n₁ := by
    rw [← Nat.mul_le_mul_left_iff (Nat.factorial_pos n₁)]
    calc n₁.factorial * (N₁ ^ n₁ * Nat.choose L n₁)
        = N₁ ^ n₁ * (n₁.factorial * Nat.choose L n₁) := by ring
      _ = N₁ ^ n₁ * Nat.descFactorial L n₁ := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ L ^ n₁ * Nat.descFactorial N₁ n₁ := pow_mul_descFactorial_le hnL hLN
      _ = n₁.factorial * (L ^ n₁ * Nat.choose N₁ n₁) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact_mod_cast hnat

/-- Logarithmic binomial-ratio inequality: for `1 ≤ n₁`, `n₁ ≤ L`, and `L ≤ N₁`,
$n_1 \log(N_1 / L) \le \log(\binom{N_1}{n_1} / \binom{L}{n_1})$. -/
theorem mul_log_div_le_log_choose_div {n₁ L N₁ : ℕ} (hn₁ : 1 ≤ n₁) (hnL : n₁ ≤ L)
    (hLN : L ≤ N₁) :
    (n₁ : ℝ) * Real.log ((N₁ : ℝ) / (L : ℝ)) ≤
      Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose L n₁ : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (hn₁.trans hnL)
  have hN_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr ((hn₁.trans hnL).trans hLN)
  have hcL_pos : (0 : ℝ) < (Nat.choose L n₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnL)
  have hpow_le : ((N₁ : ℝ) / (L : ℝ)) ^ n₁ ≤ (Nat.choose N₁ n₁ : ℝ) / (Nat.choose L n₁ : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hL_pos n₁) hcL_pos, mul_comm ((Nat.choose N₁ n₁ : ℝ))]
    exact pow_mul_choose_le hnL hLN
  have hlog := Real.log_le_log (pow_pos (div_pos hN_pos hL_pos) n₁) hpow_le
  rwa [Real.log_pow] at hlog

end BinomialRatio

/-! ### 3. Subset-counting mutual information lower bound and CMI reduction -/

section SubsetCountingBound

private def compatSelectors (N₁ n₁ : ℕ) (A : Finset (Fin N₁)) : Finset (Selector N₁ n₁) :=
  Finset.univ.filter fun u : Selector N₁ n₁ ↦ (u : Finset (Fin N₁)) ⊆ A

private lemma card_compatSelectors (N₁ n₁ : ℕ) (A : Finset (Fin N₁)) :
    (compatSelectors N₁ n₁ A).card = Nat.choose A.card n₁ := by
  rw [← Finset.card_powersetCard n₁ A]
  refine Finset.card_bij (fun u _ ↦ (u : Finset (Fin N₁)))
    (fun u hu ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hu).2, u.card_val⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦ ?_
  have hs_univ : s ∈ (Finset.univ : Finset (Fin N₁)).powersetCard n₁ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (Finset.mem_powersetCard.mp hs).2⟩
  exact ⟨⟨s, hs_univ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hs).1⟩,
    rfl⟩

private lemma integrable_comp_finset {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {K_hat : Ω → Finset (Fin M)}
    (hK_hat : Measurable K_hat) (g : Finset (Fin M) → ℝ) :
    Integrable (fun ω ↦ g (K_hat ω)) P := by
  let B : ℝ := ∑ A : Finset (Fin M), |g A|
  have hm : Measurable (fun ω ↦ g (K_hat ω)) := (measurable_of_countable g).comp hK_hat
  refine Integrable.of_mem_Icc (-B) B hm.aemeasurable (Eventually.of_forall fun ω ↦ abs_le.mp ?_)
  exact Finset.single_le_sum (fun A _ ↦ abs_nonneg (g A)) (Finset.mem_univ (K_hat ω))

private lemma integral_comp_finset_eq_sum {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {K_hat : Ω → Finset (Fin M)}
    (hK_hat : Measurable K_hat) (g : Finset (Fin M) → ℝ) :
    ∫ ω, g (K_hat ω) ∂P = ∑ A : Finset (Fin M), (P.map K_hat).real {A} * g A := by
  have : IsProbabilityMeasure (P.map K_hat) :=
    (Measure.isProbabilityMeasure_map_iff hK_hat.aemeasurable).mpr inferInstance
  have hint : Integrable g (P.map K_hat) := by
    let B : ℝ := ∑ A : Finset (Fin M), |g A|
    refine Integrable.of_mem_Icc (-B) B (measurable_of_countable g).aemeasurable
      (Eventually.of_forall fun A ↦ abs_le.mp
        (Finset.single_le_sum (fun s _ ↦ abs_nonneg (g s)) (Finset.mem_univ A)))
  rw [← integral_map hK_hat.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    integral_fintype hint]
  simp only [smul_eq_mul]

private lemma fiber_entropy_le_log_choose {N₁ n₁ : ℕ}
    (ρ : Measure (Selector N₁ n₁ × Finset (Fin N₁))) [IsProbabilityMeasure ρ]
    (A : Finset (Fin N₁))
    (hsupp : ∀ u : Selector N₁ n₁, ¬ ((u : Finset (Fin N₁)) ⊆ A) → ρ.real {(u, A)} = 0) :
    ∑ u : Selector N₁ n₁, ρ.real {(u, A)} * Real.log (ρ.snd.real {A} / ρ.real {(u, A)}) ≤
      ρ.snd.real {A} * Real.log (Nat.choose A.card n₁ : ℝ) := by
  have hsnd_eq : ρ.snd.real {A} = ∑ u : Selector N₁ n₁, ρ.real {(u, A)} := by
    have hpre : Prod.snd ⁻¹' ({A} : Set (Finset (Fin N₁))) =
        ⋃ u : Selector N₁ n₁, ({(u, A)} : Set (Selector N₁ n₁ × Finset (Fin N₁))) := by
      ext ⟨u, B⟩; simp [eq_comm]
    have hdisj : Pairwise fun u₁ u₂ : Selector N₁ n₁ ↦
        Disjoint ({(u₁, A)} : Set (Selector N₁ n₁ × Finset (Fin N₁))) {(u₂, A)} :=
      fun u₁ u₂ hu ↦ disjoint_singleton.mpr fun h ↦ hu (Prod.mk.inj h).1
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton A), hpre,
      measure_iUnion hdisj (fun u ↦ measurableSet_singleton (u, A)), tsum_fintype,
      ENNReal.toReal_sum (fun u _ ↦ measure_ne_top ρ _)]
    rfl
  by_cases hA0 : ρ.snd.real {A} = 0
  · have hu0 (u : Selector N₁ n₁) : ρ.real {(u, A)} = 0 := by
      have hle : ρ.real {(u, A)} ≤ ∑ v : Selector N₁ n₁, ρ.real {(v, A)} :=
        Finset.single_le_sum (f := fun v : Selector N₁ n₁ ↦ ρ.real {(v, A)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ u)
      exact le_antisymm (hle.trans_eq (hsnd_eq.symm.trans hA0)) measureReal_nonneg
    simp [hA0, hu0]
  · have hA_pos : 0 < ρ.snd.real {A} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
    set S_A := compatSelectors N₁ n₁ A
    have hsum_SA : ∑ u ∈ S_A, ρ.real {(u, A)} = ρ.snd.real {A} := by
      rw [hsnd_eq]
      exact Finset.sum_subset (Finset.subset_univ S_A) fun u _ hu ↦
        hsupp u (by simpa [S_A, compatSelectors] using hu)
    have hlhs_SA :
        ∑ u : Selector N₁ n₁, ρ.real {(u, A)} * Real.log (ρ.snd.real {A} / ρ.real {(u, A)}) =
          ∑ u ∈ S_A, ρ.real {(u, A)} * Real.log (ρ.snd.real {A} / ρ.real {(u, A)}) := by
      refine (Finset.sum_subset (Finset.subset_univ S_A) fun u _ hu ↦ ?_).symm
      simp [hsupp u (by simpa [S_A, compatSelectors] using hu)]
    have hSA_ne : S_A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hA_pos.ne (by rw [hemp, Finset.sum_empty] at hsum_SA; exact hsum_SA)
    set c : ℝ := (Nat.choose A.card n₁ : ℝ)
    have hc_eq : (S_A.card : ℝ) = c := congrArg Nat.cast (card_compatSelectors N₁ n₁ A)
    have hc_pos : 0 < c := hc_eq ▸ Nat.cast_pos.mpr hSA_ne.card_pos
    have hterm (u : Selector N₁ n₁) (hu : u ∈ S_A) :
        ρ.real {(u, A)} * Real.log (ρ.snd.real {A} / ρ.real {(u, A)}) -
            ρ.real {(u, A)} * Real.log c ≤
          ρ.snd.real {A} / c - ρ.real {(u, A)} := by
      by_cases hu0 : ρ.real {(u, A)} = 0
      · simp only [hu0, zero_mul, sub_zero]; exact div_nonneg hA_pos.le hc_pos.le
      · have hu_pos : 0 < ρ.real {(u, A)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hA_pos (mul_pos hc_pos hu_pos))
        rw [div_mul_eq_div_div_swap, Real.log_div (div_pos hA_pos hu_pos).ne' hc_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
        have hrhs : ρ.real {(u, A)} * ((ρ.snd.real {A} / ρ.real {(u, A)}) / c - 1) =
            ρ.snd.real {A} / c - ρ.real {(u, A)} := by field_simp [hu_pos.ne', hc_pos.ne']
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_SA, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hc_eq, mul_div_cancel₀ _ hc_pos.ne', hsum_SA,
      sub_self, sub_nonpos] at hsum_le
    rwa [hlhs_SA]

/-- Combinatorial subset-counting mutual information lower bound: if `K₁` is uniformly distributed
over `Selector N₁ n₁` (`n₁ ≤ N₁`) and `(K₁ ω : Finset (Fin N₁)) ⊆ K_hat ω` almost surely, then
$\mathbb E[\log(\binom{N_1}{n_1} / \binom{|\widehat K_1|}{n_1})] \le I_P(\widehat K_1; K_1)$. -/
theorem expect_log_choose_div_le_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω] {N₁ n₁ : ℕ}
    (hnN : n₁ ≤ N₁) {P : Measure Ω} [IsProbabilityMeasure P]
    {K₁ : Ω → Selector N₁ n₁} {K_hat : Ω → Finset (Fin N₁)}
    (hK₁ : Measurable K₁) (hK_hat : Measurable K_hat)
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hsub : ∀ᵐ ω ∂P, (K₁ ω : Finset (Fin N₁)) ⊆ K_hat ω) :
    ∫ ω, Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose (K_hat ω).card n₁ : ℝ)) ∂P ≤
      (mutualInfoRV K_hat K₁ P).toReal := by
  have : Nonempty (Selector N₁ n₁) := Selector.nonempty_of_le hnN
  let ρ : Measure (Selector N₁ n₁ × Finset (Fin N₁)) := P.map fun ω ↦ (K₁ ω, K_hat ω)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hK₁.prodMk hK_hat).aemeasurable).mpr inferInstance
  have hρ_snd : ρ.snd = P.map K_hat := Measure.snd_map_prodMk hK₁ hK_hat
  have hsh_K₁ : InformationTheory.shannonEntropyRVReal K₁ P =
      Real.log (Nat.choose N₁ n₁ : ℝ) := by
    rw [InformationTheory.shannonEntropyRVReal_def, hK₁_law]
    have : IsProbabilityMeasure (uniformSelectorMeasure N₁ n₁) :=
      isProbabilityMeasure_uniformSelectorMeasure hnN
    have heq := (InformationTheory.shannonEntropyReal_eq_log_card_iff
      (uniformSelectorMeasure N₁ n₁)).mpr fun u ↦ by
        rw [uniformSelectorMeasure_singleton, Selector.card]
    rwa [Selector.card] at heq
  have hsupp (A : Finset (Fin N₁)) (u : Selector N₁ n₁)
      (hu : ¬ ((u : Finset (Fin N₁)) ⊆ A)) : ρ.real {(u, A)} = 0 := by
    have hnull : P ((fun ω ↦ (K₁ ω, K_hat ω)) ⁻¹' {(u, A)}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hsub
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; rwa [hω.1, hω.2]
    rw [Measure.real, Measure.map_apply (hK₁.prodMk hK_hat) (measurableSet_singleton (u, A)),
      hnull, ENNReal.toReal_zero]
  have hcond_le :
      InformationTheory.condEntropyRVReal K₁ K_hat P ≤
        ∫ ω, Real.log (Nat.choose (K_hat ω).card n₁ : ℝ) ∂P := by
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      integral_comp_finset_eq_sum hK_hat (fun A ↦ Real.log (Nat.choose A.card n₁ : ℝ))]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [← hρ_snd]; exact fiber_entropy_le_log_choose ρ A (hsupp A)
  have hae_log :
      (fun ω ↦ Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose (K_hat ω).card n₁ : ℝ))) =ᵐ[P]
        fun ω ↦ Real.log (Nat.choose N₁ n₁ : ℝ) -
          Real.log (Nat.choose (K_hat ω).card n₁ : ℝ) := by
    have hcN_pos : (0 : ℝ) < (Nat.choose N₁ n₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnN)
    filter_upwards [hsub] with ω hω
    have hn_card : n₁ ≤ (K_hat ω).card := (K₁ ω).card_val ▸ Finset.card_le_card hω
    exact Real.log_div hcN_pos.ne' (Nat.cast_pos.mpr (Nat.choose_pos hn_card)).ne'
  have hint_card : Integrable (fun ω ↦ Real.log (Nat.choose (K_hat ω).card n₁ : ℝ)) P :=
    integrable_comp_finset hK_hat fun A ↦ Real.log (Nat.choose A.card n₁ : ℝ)
  rw [integral_congr_ae hae_log, integral_sub (integrable_const _) hint_card, integral_const,
    probReal_univ, smul_eq_mul, one_mul,
    mutualInfoRV_comm hK_hat.aemeasurable hK₁.aemeasurable,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hK₁.aemeasurable
      hK_hat.aemeasurable, hsh_K₁]
  linarith

section AcceptedSetReduction

variable {Ω W Z_ato γ : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [StandardBorelSpace W]
  [Nonempty W] [MeasurableSpace γ] {N₁ n₁ : ℕ} [Nonempty (Selector N₁ n₁)]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Data-processing and independence reduction in `ℝ≥0∞`: when $K_1 \perp\!\!\!\perp \Theta$ and
$\widehat K_1(\omega) = \{j : q_{\mathrm{ato}}(W(\omega), b_j) \ge \tau\}$ is computed from $W$,
$I_P(\widehat K_1; K_1) \le I_P(W; K_1 \mid \Theta)$. -/
theorem mutualInfoRV_acceptedSet_le_condMutualInfoRV
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (τ : ℝ) :
    mutualInfoRV (fun ω ↦ acceptedSet τ (fun j ↦ q_ato (W_rv ω) (b_pool j))) K₁ P ≤
      condMutualInfoRV W_rv K₁ Θ P := by
  have : DiscreteMeasurableSpace (Finset (Fin N₁)) := inferInstance
  let f_acc : W → Finset (Fin N₁) := fun w ↦ acceptedSet τ (fun j ↦ q_ato w (b_pool j))
  have hf_acc : Measurable f_acc := (measurable_acceptedSet τ).comp (measurable_pi_iff.mpr hq)
  let K_hat : Ω → Finset (Fin N₁) := fun ω ↦ f_acc (W_rv ω)
  have hK_hat : Measurable K_hat := hf_acc.comp hW
  have hmi_prod : mutualInfoRV K_hat K₁ P ≤ mutualInfoRV (fun ω ↦ (Θ ω, K_hat ω)) K₁ P :=
    InformationTheory.mutualInfoRV_comp_le (f := Prod.snd) (g := id)
      (hΘ.prodMk hK_hat).aemeasurable hK₁.aemeasurable measurable_snd measurable_id
  have hchain : mutualInfoRV (fun ω ↦ (Θ ω, K_hat ω)) K₁ P =
      mutualInfoRV Θ K₁ P + condMutualInfoRV K_hat K₁ Θ P :=
    mutualInfoRV_prod_left_eq_add_condMutualInfoRV hK_hat.aemeasurable hK₁.aemeasurable
      hΘ.aemeasurable
  have hmi_zero : mutualInfoRV Θ K₁ P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hΘ.aemeasurable hK₁.aemeasurable).mpr hind_KΘ.symm
  have hcmi_dp : condMutualInfoRV K_hat K₁ Θ P ≤ condMutualInfoRV W_rv K₁ Θ P :=
    condMutualInfoRV_comp_left_le (f := fun p : γ × W ↦ f_acc p.2)
      (hf_acc.comp measurable_snd) hW.aemeasurable hK₁.aemeasurable hΘ.aemeasurable
  calc mutualInfoRV K_hat K₁ P
      ≤ mutualInfoRV (fun ω ↦ (Θ ω, K_hat ω)) K₁ P := hmi_prod
    _ = condMutualInfoRV K_hat K₁ Θ P := by rw [hchain, hmi_zero, zero_add]
    _ ≤ condMutualInfoRV W_rv K₁ Θ P := hcmi_dp

/-- Real-valued data-processing and independence reduction: when $K_1 \perp\!\!\!\perp \Theta$,
$I_P(\widehat K_1; K_1) \le I_P(W; K_1 \mid \Theta)$ in $\mathbb R$ without any auxiliary
finiteness assumption. -/
theorem toReal_mutualInfoRV_acceptedSet_le_condMutualInfoRVReal
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (τ : ℝ) :
    (mutualInfoRV (fun ω ↦ acceptedSet τ (fun j ↦ q_ato (W_rv ω) (b_pool j))) K₁ P).toReal ≤
      condMutualInfoRVReal W_rv K₁ Θ P := by
  have hcmi_fin : condMutualInfoRV W_rv K₁ Θ P ≠ ∞ := by
    rw [condMutualInfoRV_comm hW.aemeasurable hK₁.aemeasurable hΘ.aemeasurable]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_fintype_le_log_card hK₁.aemeasurable hW.aemeasurable hΘ.aemeasurable)
  rw [condMutualInfoRVReal_def]
  exact ENNReal.toReal_mono hcmi_fin
    (mutualInfoRV_acceptedSet_le_condMutualInfoRV hW hK₁ hΘ hq hind_KΘ τ)

end AcceptedSetReduction

end SubsetCountingBound

/-! ### 4. Perfect atomic recall, Jensen lower bound, and false-positive hallucination bounds -/

section AtomicMemoryBounds

/-- Under perfect atomic recall $\alpha_\tau = 1$ with $1 \le n_1 < N_1$, the expected cardinality
of the accepted atomic claim set satisfies
$\mathbb E[|\widehat K_1|] = n_1 + (N_1 - n_1)\beta_\tau$. -/
theorem integral_card_acceptedSet_eq_add_falsePositiveRate
    {Ω W Z_ato : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {N₁ n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hnN : n₁ < N₁) {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ∫ ω, ((acceptedSet τ (fun j ↦ q_ato (W_rv ω) (b_pool j))).card : ℝ) ∂P =
      (n₁ : ℝ) + ((N₁ : ℝ) - (n₁ : ℝ)) *
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  let scoreVec : W → (Fin N₁ → ℝ) := fun w j ↦ q_ato w (b_pool j)
  have hscore : Measurable scoreVec := measurable_pi_iff.mpr hq
  let T_vec : Ω → (Fin N₁ → ℝ) := fun ω ↦ scoreVec (W_rv ω)
  have hT : Measurable T_vec := hscore.comp hW
  have hind_JT : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, T_vec ω)) :=
    hind_J.comp measurable_id (measurable_id.prodMap hscore)
  have hrec_int :
      (∫ ω, (((K₁ ω : Finset (Fin N₁)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P) /
        (n₁ : ℝ) = 1 := by
    rw [← factRecall_randomFact_eq_integral_card_inter hn₁ hnN.le hK₁ hT hJ₁ hK₁_law hJ₁_law
      hind_JT τ]
    exact hrec
  have hcard_eq := integral_card_acceptedSet_eq_of_perfect_recall hn₁ hK₁ hT τ hrec_int
  have hfpr_eq := falsePositiveRate_randomFact_eq_integral_card_sdiff hnN hK₁ hT hJ₁ hK₁_law
    hJ₁_law hind_JT τ
  have hdiff_pos : (0 : ℝ) < ((N₁ - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  rw [hcard_eq, show (∫ ω, ((acceptedSet τ (T_vec ω) \ (K₁ ω : Finset (Fin N₁))).card : ℝ) ∂P) =
    ((N₁ - n₁ : ℕ) : ℝ) * falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ T_vec ω (J₁ ω)) P τ by rw [hfpr_eq, mul_div_cancel₀ _ hdiff_pos.ne'],
    Nat.cast_sub hnN.le]

section SelectorCMIBounds

variable {Ω W Z_ato γ : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [StandardBorelSpace W]
  [Nonempty W] [MeasurableSpace γ] {N₁ n₁ : ℕ} [Nonempty (Selector N₁ n₁)]

/-- Combinatorial information lower bound under perfect atomic recall $\alpha_\tau = 1$:
$\mathbb E[\log(\binom{N_1}{n_1} / \binom{|\widehat K_1|}{n_1})] \le I_P(W; K_1 \mid \Theta)$. -/
theorem combinatorial_le_condMutualInfoRVReal (hn₁ : 1 ≤ n₁) (hnN : n₁ ≤ N₁)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ∫ ω, Real.log ((Nat.choose N₁ n₁ : ℝ) /
        (Nat.choose (acceptedSet τ (fun j ↦ q_ato (W_rv ω) (b_pool j))).card n₁ : ℝ)) ∂P ≤
      condMutualInfoRVReal W_rv K₁ Θ P := by
  let scoreVec : W → (Fin N₁ → ℝ) := fun w j ↦ q_ato w (b_pool j)
  have hscore : Measurable scoreVec := measurable_pi_iff.mpr hq
  let T_vec : Ω → (Fin N₁ → ℝ) := fun ω ↦ scoreVec (W_rv ω)
  have hT : Measurable T_vec := hscore.comp hW
  have hind_JT : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, T_vec ω)) :=
    hind_J.comp measurable_id (measurable_id.prodMap hscore)
  have hsub := subset_acceptedSet_ae_of_factRecall_eq_one hn₁ hnN hK₁ hT hJ₁ hK₁_law hJ₁_law
    hind_JT τ hrec
  exact (expect_log_choose_div_le_mutualInfoRV hnN hK₁ ((measurable_acceptedSet τ).comp hT)
    hK₁_law hsub).trans (toReal_mutualInfoRV_acceptedSet_le_condMutualInfoRVReal hW hK₁ hΘ hq
      hind_KΘ τ)

/-- Atomic-fact conditional mutual information lower bound under perfect atomic recall
$\alpha_\tau = 1$ (`1 ≤ n₁ < N₁`):
$n_1 \log(1 / (\rho_1 + (1 - \rho_1)\beta_\tau)) \le I_P(W; K_1 \mid \Theta)$. -/
theorem atomicFactInfo_lower_bound (hn₁ : 1 ≤ n₁) (hnN : n₁ < N₁)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    (n₁ : ℝ) * Real.log (1 / (selectorDensity N₁ n₁ + (1 - selectorDensity N₁ n₁) *
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ)) ≤
      condMutualInfoRVReal W_rv K₁ Θ P := by
  let scoreVec : W → (Fin N₁ → ℝ) := fun w j ↦ q_ato w (b_pool j)
  have hscore : Measurable scoreVec := measurable_pi_iff.mpr hq
  let K_hat : Ω → Finset (Fin N₁) := fun ω ↦ acceptedSet τ (scoreVec (W_rv ω))
  have hK_hat : Measurable K_hat := ((measurable_acceptedSet τ).comp hscore).comp hW
  have hind_JT : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, scoreVec (W_rv ω))) :=
    hind_J.comp measurable_id (measurable_id.prodMap hscore)
  have hsub := subset_acceptedSet_ae_of_factRecall_eq_one hn₁ hnN.le hK₁ (hscore.comp hW) hJ₁
    hK₁_law hJ₁_law hind_JT τ hrec
  set β_τ : ℝ := falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
    (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ
  set μ : ℝ := ∫ ω, ((K_hat ω).card : ℝ) ∂P
  have hμ_eq : μ = (n₁ : ℝ) + ((N₁ : ℝ) - (n₁ : ℝ)) * β_τ :=
    integral_card_acceptedSet_eq_add_falsePositiveRate hn₁ hnN hW hK₁ hJ₁ hq hK₁_law hJ₁_law
      hind_J τ hrec
  have hβ_nn : 0 ≤ β_τ := (falsePositiveRate_mem_Icc τ).1
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnN.le)) hβ_nn]
  have hratio_eq : (N₁ : ℝ) / μ =
      1 / (selectorDensity N₁ n₁ + (1 - selectorDensity N₁ n₁) * β_τ) := by
    have hm : selectorDensity N₁ n₁ + (1 - selectorDensity N₁ n₁) * β_τ = μ / (N₁ : ℝ) := by
      rw [selectorDensity_def, hμ_eq]; field_simp [hN₁_pos.ne']
    rw [hm, one_div_div]
  have hint_L : Integrable (fun ω ↦ ((K_hat ω).card : ℝ)) P :=
    integrable_comp_finset hK_hat fun A ↦ (A.card : ℝ)
  have hint_logL : Integrable (fun ω ↦ Real.log ((N₁ : ℝ) / ((K_hat ω).card : ℝ))) P :=
    integrable_comp_finset hK_hat fun A ↦ Real.log ((N₁ : ℝ) / (A.card : ℝ))
  have hint_choose : Integrable (fun ω ↦ Real.log ((Nat.choose N₁ n₁ : ℝ) /
      (Nat.choose (K_hat ω).card n₁ : ℝ))) P :=
    integrable_comp_finset hK_hat fun A ↦
      Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose A.card n₁ : ℝ))
  have hjensen : Real.log ((N₁ : ℝ) / μ) ≤
      ∫ ω, Real.log ((N₁ : ℝ) / ((K_hat ω).card : ℝ)) ∂P := by
    have hae_le : ∀ᵐ ω ∂P, (Real.log ((N₁ : ℝ) / μ) + 1) - ((K_hat ω).card : ℝ) / μ ≤
        Real.log ((N₁ : ℝ) / ((K_hat ω).card : ℝ)) := by
      filter_upwards [hsub] with ω hω
      have hn_card : n₁ ≤ (K_hat ω).card := (K₁ ω).card_val ▸ Finset.card_le_card hω
      have hL_pos : (0 : ℝ) < ((K_hat ω).card : ℝ) := Nat.cast_pos.mpr (hn₁.trans hn_card)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hL_pos hμ_pos)
      rw [Real.log_div hL_pos.ne' hμ_pos.ne'] at hlog
      rw [Real.log_div hN₁_pos.ne' hμ_pos.ne', Real.log_div hN₁_pos.ne' hL_pos.ne']
      linarith
    have hint_div : Integrable (fun ω ↦ ((K_hat ω).card : ℝ) / μ) P := hint_L.div_const μ
    have hint_lhs : Integrable (fun ω ↦ (Real.log ((N₁ : ℝ) / μ) + 1) -
        ((K_hat ω).card : ℝ) / μ) P :=
      (integrable_const (Real.log ((N₁ : ℝ) / μ) + 1)).sub hint_div
    have hint_le := integral_mono_ae hint_lhs hint_logL hae_le
    rw [integral_sub (integrable_const (Real.log ((N₁ : ℝ) / μ) + 1)) hint_div,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div,
      show (∫ ω, ((K_hat ω).card : ℝ) ∂P) = μ from rfl,
      div_self hμ_pos.ne', add_sub_cancel_right] at hint_le
    exact hint_le
  have hbinom :
      (n₁ : ℝ) * ∫ ω, Real.log ((N₁ : ℝ) / ((K_hat ω).card : ℝ)) ∂P ≤
        ∫ ω, Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose (K_hat ω).card n₁ : ℝ)) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_logL.const_mul (n₁ : ℝ)) hint_choose ?_
    filter_upwards [hsub] with ω hω
    exact mul_log_div_le_log_choose_div hn₁ ((K₁ ω).card_val ▸ Finset.card_le_card hω)
      ((K_hat ω).card_le_univ.trans_eq (Fintype.card_fin N₁))
  calc (n₁ : ℝ) * Real.log (1 / (selectorDensity N₁ n₁ + (1 - selectorDensity N₁ n₁) * β_τ))
      = (n₁ : ℝ) * Real.log ((N₁ : ℝ) / μ) := by rw [hratio_eq]
    _ ≤ (n₁ : ℝ) * ∫ ω, Real.log ((N₁ : ℝ) / ((K_hat ω).card : ℝ)) ∂P :=
          mul_le_mul_of_nonneg_left hjensen hn₁_pos.le
    _ ≤ ∫ ω, Real.log ((Nat.choose N₁ n₁ : ℝ) / (Nat.choose (K_hat ω).card n₁ : ℝ)) ∂P := hbinom
    _ ≤ condMutualInfoRVReal W_rv K₁ Θ P :=
          combinatorial_le_condMutualInfoRVReal hn₁ hnN.le hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law
            hind_KΘ hind_J τ hrec

/-- Finite-density atomic false-positive hallucination lower bound: if perfect atomic recall
$\alpha_\tau = 1$ holds (`1 ≤ n₁ < N₁`) and $I_P(W; K_1 \mid \Theta) \le B_{\mathrm{rem}}$, then
$\max\{0, (\exp(-B_{\mathrm{rem}} / n_1) - \rho_1) / (1 - \rho_1)\} \le \beta_\tau$. -/
theorem atomicFalsePositiveRate_ge_of_condMutualInfo_le (hn₁ : 1 ≤ n₁) (hnN : n₁ < N₁)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ B_rem : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1)
    (hbudget : condMutualInfoRVReal W_rv K₁ Θ P ≤ B_rem) :
    max 0 ((Real.exp (-B_rem / (n₁ : ℝ)) - selectorDensity N₁ n₁) /
        (1 - selectorDensity N₁ n₁)) ≤
      falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  set ρ₁ : ℝ := selectorDensity N₁ n₁
  set β_τ : ℝ := falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
    (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ
  have hβ_nn : 0 ≤ β_τ := (falsePositiveRate_mem_Icc τ).1
  refine max_le hβ_nn ?_
  have hρ_ioo : ρ₁ ∈ Set.Ioo (0 : ℝ) 1 := selectorDensity_mem_Ioo hn₁ hnN
  have h1ρ_pos : 0 < 1 - ρ₁ := sub_pos.mpr hρ_ioo.2
  have hm_pos : 0 < ρ₁ + (1 - ρ₁) * β_τ := by nlinarith [hρ_ioo.1, mul_nonneg h1ρ_pos.le hβ_nn]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hinfo : (n₁ : ℝ) * Real.log (1 / (ρ₁ + (1 - ρ₁) * β_τ)) ≤ B_rem :=
    (atomicFactInfo_lower_bound hn₁ hnN hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_KΘ
      hind_J τ hrec).trans hbudget
  rw [one_div, Real.log_inv] at hinfo
  have hlog_ge : -B_rem / (n₁ : ℝ) ≤ Real.log (ρ₁ + (1 - ρ₁) * β_τ) := by
    rw [div_le_iff₀ hn₁_pos]; linarith
  have hexp_le : Real.exp (-B_rem / (n₁ : ℝ)) ≤ ρ₁ + (1 - ρ₁) * β_τ := by
    simpa [Real.exp_log hm_pos] using Real.exp_le_exp.mpr hlog_ge
  rw [div_le_iff₀ h1ρ_pos]; linarith

end SelectorCMIBounds

section SubtupleCMIBounds

variable {Ω W Z_ato γ : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [StandardBorelSpace W]
  [Nonempty W] [MeasurableSpace Z_ato] [StandardBorelSpace Z_ato] [Nonempty Z_ato]
  [MeasurableSpace γ] {N₁ n₁ : ℕ} [Nonempty (Selector N₁ n₁)]

/-- Combinatorial information lower bound in terms of the extracted atomic claim tuple
$B = b_{\mathrm{pool}}(K_1)$ when `b_pool` is injective. -/
theorem combinatorial_le_condMutualInfoRVReal_selectSubtuple (hn₁ : 1 ≤ n₁) (hnN : n₁ ≤ N₁)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato} (hb_inj : Function.Injective b_pool)
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ∫ ω, Real.log ((Nat.choose N₁ n₁ : ℝ) /
        (Nat.choose (acceptedSet τ (fun j ↦ q_ato (W_rv ω) (b_pool j))).card n₁ : ℝ)) ∂P ≤
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P := by
  rw [condMutualInfoRVReal_selectSubtuple_eq hb_inj hW.aemeasurable hK₁.aemeasurable
    hΘ.aemeasurable]
  exact combinatorial_le_condMutualInfoRVReal hn₁ hnN hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_KΘ
    hind_J τ hrec

/-- Atomic-fact conditional mutual information lower bound in terms of $B = b_{\mathrm{pool}}(K_1)$
when `b_pool` is injective (`1 ≤ n₁ < N₁`). -/
theorem atomicFactInfo_lower_bound_selectSubtuple (hn₁ : 1 ≤ n₁) (hnN : n₁ < N₁)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato} (hb_inj : Function.Injective b_pool)
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    (n₁ : ℝ) * Real.log (1 / (selectorDensity N₁ n₁ + (1 - selectorDensity N₁ n₁) *
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ)) ≤
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P := by
  rw [condMutualInfoRVReal_selectSubtuple_eq hb_inj hW.aemeasurable hK₁.aemeasurable
    hΘ.aemeasurable]
  exact atomicFactInfo_lower_bound hn₁ hnN hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_KΘ hind_J τ hrec

/-- Finite-density atomic false-positive hallucination lower bound from a residual budget bound on
$I_P(W; B \mid \Theta)$ when $B = b_{\mathrm{pool}}(K_1)$ is extracted from an injective atomic
pool. -/
theorem atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le
    (hn₁ : 1 ≤ n₁) (hnN : n₁ < N₁) {P : Measure Ω} [IsProbabilityMeasure P]
    {W_rv : Ω → W} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → γ} {J₁ : Ω → Fin N₁}
    {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato} (hb_inj : Function.Injective b_pool)
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_KΘ : K₁ ⟂ᵢ[P] Θ) (hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ B_rem : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1)
    (hbudget : condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤ B_rem) :
    max 0 ((Real.exp (-B_rem / (n₁ : ℝ)) - selectorDensity N₁ n₁) /
        (1 - selectorDensity N₁ n₁)) ≤
      falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  rw [condMutualInfoRVReal_selectSubtuple_eq hb_inj hW.aemeasurable hK₁.aemeasurable
    hΘ.aemeasurable] at hbudget
  exact atomicFalsePositiveRate_ge_of_condMutualInfo_le hn₁ hnN hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law
    hind_KΘ hind_J τ B_rem hrec hbudget

end SubtupleCMIBounds

/-- Sparse-limit passage ($\rho_1(t) \to 0$) from the finite-density atomic hallucination bound: if
$\beta_t \in [0, 1]$, $\rho_t \to 0$, $R_t \to R$, and
$\max\{0, (\exp(-R_t) - \rho_t) / (1 - \rho_t)\} \le \beta_t$ eventually, then
$\exp(-R) \le \liminf_{t \to \infty} \beta_t$. -/
theorem liminf_ge_exp_of_finiteDensityFPR {βs ρs Rs : ℕ → ℝ} {R : ℝ}
    (hβ_mem : ∀ᶠ t in atTop, βs t ∈ Set.Icc (0 : ℝ) 1)
    (hρ_lim : Tendsto ρs atTop (𝓝 0))
    (hR_lim : Tendsto Rs atTop (𝓝 R))
    (hbound : ∀ᶠ t in atTop, max 0 ((Real.exp (-Rs t) - ρs t) / (1 - ρs t)) ≤ βs t) :
    Real.exp (-R) ≤ Filter.liminf βs atTop := by
  have h1ρ_lim : Tendsto (fun t ↦ 1 - ρs t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hρ_lim
  have hquot_lim :
      Tendsto (fun t ↦ (Real.exp (-Rs t) - ρs t) / (1 - ρs t)) atTop (𝓝 (Real.exp (-R))) := by
    have hnum : Tendsto (fun t ↦ Real.exp (-Rs t) - ρs t) atTop (𝓝 (Real.exp (-R))) := by
      simpa using (Real.continuous_exp.tendsto (-R) |>.comp hR_lim.neg).sub hρ_lim
    have hdiv := hnum.div h1ρ_lim one_ne_zero
    rw [div_one] at hdiv; exact hdiv
  have hcob_bdd : Filter.IsCoboundedUnder (· ≥ ·) atTop βs := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact hβ_mem.mono fun _ h ↦ h.2
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ Filter.le_liminf_of_le hcob_bdd ?_
  filter_upwards [hquot_lim.eventually (lt_mem_nhds hb), hbound] with t hlt hbt
  exact (hlt.le.trans (le_max_right 0 _)).trans hbt

end AtomicMemoryBounds

/-! ### 5. Non-degenerate interior joint witness -/

section Witness

/-- Concrete non-degenerate rules-and-facts atomic witness (`N₁ = 6`, `n₁ = 2`, distinct claims in
`ℕ`, rule parameter `Θ` on `Fin 2`, 1-bit coarse subset-indicator learner `W_rv : Ω → Bool`)
satisfying all hypotheses of `atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le` with
strictly positive sub-maximal atomic memory `0 < I_P(W; B | Θ) ≤ log 2`, perfect atomic recall
`α_τ = 1`, and strictly interior false-positive rate `0 < bound ≤ β_τ < 1`. -/
theorem exists_atomicMemoryBound_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (instP : IsProbabilityMeasure P)
      (K₁ : Ω → Selector 6 2) (Θ : Ω → Fin 2) (J₁ : Ω → Fin 6) (W_rv : Ω → Bool)
      (b_pool : Fin 6 → ℕ) (q_ato : Bool → ℕ → ℝ),
      Function.Injective b_pool ∧
      Measurable W_rv ∧ Measurable K₁ ∧ Measurable Θ ∧ Measurable J₁ ∧
      (∀ j : Fin 6, Measurable fun w ↦ q_ato w (b_pool j)) ∧
      P.map K₁ = uniformSelectorMeasure 6 2 ∧
      P.map J₁ = uniformOn (Set.univ : Set (Fin 6)) ∧
      K₁ ⟂ᵢ[P] Θ ∧
      J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω)) ∧
      factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 = 1 ∧
      0 < (have := instP; have := Selector.nonempty_of_le (m := 6) (n := 2) (by decide)
        condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P) ∧
      (have := instP; have := Selector.nonempty_of_le (m := 6) (n := 2) (by decide)
        condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P) ≤ Real.log 2 ∧
      0 < max 0 ((Real.exp (-Real.log 2 / (2 : ℝ)) - selectorDensity 6 2) /
        (1 - selectorDensity 6 2)) ∧
      max 0 ((Real.exp (-Real.log 2 / (2 : ℝ)) - selectorDensity 6 2) /
          (1 - selectorDensity 6 2)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 ∧
      falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 < 1 := by
  have : Nonempty (Selector 6 2) := Selector.nonempty_of_le (by decide)
  let μK : Measure (Selector 6 2) := uniformSelectorMeasure 6 2
  have : IsProbabilityMeasure μK := isProbabilityMeasure_uniformSelectorMeasure (by decide)
  let μΘ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  have : IsProbabilityMeasure μΘ := instIsProbabilityMeasure_uniformOn_univ
  let μJ : Measure (Fin 6) := uniformOn (Set.univ : Set (Fin 6))
  have : IsProbabilityMeasure μJ := instIsProbabilityMeasure_uniformOn_univ
  let Ω := (Selector 6 2 × Fin 2) × Fin 6
  let P : Measure Ω := (μK.prod μΘ).prod μJ
  let S₀ : Finset (Fin 6) := {0, 1, 2, 3}
  let K₁ : Ω → Selector 6 2 := fun ω ↦ ω.1.1
  let Θ : Ω → Fin 2 := fun ω ↦ ω.1.2
  let J₁ : Ω → Fin 6 := fun ω ↦ ω.2
  let gW : Selector 6 2 → Bool := fun u ↦ decide ((u : Finset (Fin 6)) ⊆ S₀)
  let W_rv : Ω → Bool := fun ω ↦ gW (K₁ ω)
  let b_pool : Fin 6 → ℕ := fun j ↦ j.val
  let q_ato : Bool → ℕ → ℝ := fun w b ↦ if !w || decide (b < 4) then 1 else -1
  have hK₁ : Measurable K₁ := measurable_fst.comp measurable_fst
  have hΘ : Measurable Θ := measurable_snd.comp measurable_fst
  have hJ₁ : Measurable J₁ := measurable_snd
  have hW : Measurable W_rv := (measurable_of_countable gW).comp hK₁
  have hb_inj : Function.Injective b_pool := Fin.val_injective
  have hq : ∀ j : Fin 6, Measurable fun w ↦ q_ato w (b_pool j) := fun _ ↦ measurable_of_countable _
  have hmap_fst : P.map Prod.fst = μK.prod μΘ := by simp [P, Measure.map_fst_prod]
  have hK₁_law : P.map K₁ = μK := by
    change P.map (Prod.fst ∘ Prod.fst) = μK
    rw [← Measure.map_map measurable_fst measurable_fst, hmap_fst]; simp [Measure.map_fst_prod]
  have hΘ_law : P.map Θ = μΘ := by
    change P.map (Prod.snd ∘ Prod.fst) = μΘ
    rw [← Measure.map_map measurable_snd measurable_fst, hmap_fst]; simp [Measure.map_snd_prod]
  have hJ₁_law : P.map J₁ = μJ := by
    change Measure.map Prod.snd ((μK.prod μΘ).prod μJ) = μJ; simp [Measure.map_snd_prod]
  have hind_KΘ : K₁ ⟂ᵢ[P] Θ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hK₁.aemeasurable hΘ.aemeasurable, hK₁_law, hΘ_law]
    exact hmap_fst
  have hind_J : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω)) := by
    have hprod_ind : (fun ω : Ω ↦ ω.1) ⟂ᵢ[P] (fun ω : Ω ↦ ω.2) :=
      indepFun_prod measurable_id measurable_id
    exact hprod_ind.symm.comp measurable_id
      (measurable_fst.prodMk ((measurable_of_countable gW).comp measurable_fst))
  let T_vec : Ω → (Fin 6 → ℝ) := fun ω j ↦ q_ato (W_rv ω) (b_pool j)
  have hT : Measurable T_vec := measurable_pi_iff.mpr fun j ↦ (hq j).comp hW
  have hind_JT : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, T_vec ω)) :=
    hind_J.comp measurable_id (measurable_id.prodMap (measurable_pi_iff.mpr hq))
  have hmem_S₀ (j : Fin 6) : j ∈ S₀ ↔ j.val < 4 := by
    fin_cases j <;> decide
  have hsub_all (ω : Ω) : (K₁ ω : Finset (Fin 6)) ⊆ acceptedSet 0 (T_vec ω) := by
    intro j hj
    rw [mem_acceptedSet]
    dsimp [T_vec, q_ato, W_rv, gW, b_pool]
    by_cases hsub : (K₁ ω : Finset (Fin 6)) ⊆ S₀
    · have hj4 : j.val < 4 := (hmem_S₀ j).mp (hsub hj)
      simp [hsub, hj4]
    · simp [hsub]
  have hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 = 1 := by
    change factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ T_vec ω (J₁ ω)) P 0 = 1
    rw [factRecall_randomFact_eq_integral_card_inter (by decide) (by decide) hK₁ hT hJ₁ hK₁_law
      hJ₁_law hind_JT 0]
    have hinter (ω : Ω) : ((K₁ ω : Finset (Fin 6)) ∩ acceptedSet 0 (T_vec ω)).card = 2 := by
      rw [Finset.inter_eq_left.mpr (hsub_all ω), (K₁ ω).card_val]
    simp [hinter]
  have hcmi_le : condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
      Real.log 2 := by
    have hB_meas : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
      ((measurable_selectSubtuple (Z := ℕ)).comp (measurable_const.prodMk measurable_id)).comp hK₁
    simpa using condMutualInfoRVReal_fintype_le_log_card hW.aemeasurable hB_meas.aemeasurable
      hΘ.aemeasurable
  have hbound_pos : 0 < max 0 ((Real.exp (-Real.log 2 / (2 : ℝ)) - selectorDensity 6 2) /
      (1 - selectorDensity 6 2)) := by
    refine lt_max_of_lt_right (div_pos ?_ ?_)
    · rw [selectorDensity_def, sub_pos]
      have hlt_log : Real.log ((2 : ℝ) / 6) < -Real.log 2 / 2 := by
        have hsq : Real.log (((1 : ℝ) / 3) ^ 2) < Real.log ((1 : ℝ) / 2) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        rw [Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv] at hsq
        push_cast at hsq
        have h26 : ((2 : ℝ) / 6) = (3 : ℝ)⁻¹ := by norm_num
        rw [h26, Real.log_inv]; linarith
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) / 6)] using Real.exp_lt_exp.mpr hlt_log
    · rw [selectorDensity_def]; norm_num
  have hfpr_ge : max 0 ((Real.exp (-Real.log 2 / (2 : ℝ)) - selectorDensity 6 2) /
      (1 - selectorDensity 6 2)) ≤ falsePositiveRate
        (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 := by
    simpa using atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le
      (by decide) (by decide) hb_inj hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_KΘ hind_J 0 (Real.log 2)
      hrec hcmi_le
  have hfpr_lt1 : falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 < 1 := by
    let u₀ : Selector 6 2 := ⟨{0, 1}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (by decide)⟩⟩
    have hu₀_sub : (u₀ : Finset (Fin 6)) ⊆ S₀ := by decide
    have hcard_u₀ {ω : Ω} (hω : K₁ ω = u₀) : (acceptedSet 0 (T_vec ω)).card = 4 := by
      have hacc : acceptedSet 0 (T_vec ω) = S₀ := by
        ext j; rw [mem_acceptedSet, hmem_S₀]
        have hw : W_rv ω = true := by simp [W_rv, gW, hω, hu₀_sub]
        simp only [T_vec, q_ato, hw, Bool.not_true, Bool.false_or, decide_eq_true_eq, b_pool]
        split_ifs with hj <;> norm_num [hj]
      rw [hacc]; decide
    have hpt (ω : Ω) : ((acceptedSet 0 (T_vec ω)).card : ℝ) ≤
        6 - (K₁ ⁻¹' {u₀}).indicator (fun _ ↦ (2 : ℝ)) ω := by
      by_cases hω : K₁ ω = u₀
      · have hmem : ω ∈ K₁ ⁻¹' {u₀} := hω
        rw [Set.indicator_of_mem hmem, hcard_u₀ hω]; norm_num
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, hω, not_false_eq_true,
          Set.indicator_of_notMem, sub_zero]
        exact_mod_cast (acceptedSet 0 (T_vec ω)).card_le_univ.trans_eq (Fintype.card_fin 6)
    have hmeas_ev : MeasurableSet (K₁ ⁻¹' {u₀}) := hK₁ (measurableSet_singleton u₀)
    have hint_card : Integrable (fun ω ↦ ((acceptedSet 0 (T_vec ω)).card : ℝ)) P :=
      integrable_comp_finset ((measurable_acceptedSet 0).comp hT) fun A ↦ (A.card : ℝ)
    have hint_ind : Integrable ((K₁ ⁻¹' {u₀}).indicator (fun _ ↦ (2 : ℝ))) P :=
      (integrable_const (2 : ℝ)).indicator hmeas_ev
    have hint_rhs : Integrable (fun ω ↦ (6 : ℝ) -
        (K₁ ⁻¹' {u₀}).indicator (fun _ ↦ (2 : ℝ)) ω) P :=
      (integrable_const (6 : ℝ)).sub hint_ind
    have hint_le := integral_mono hint_card hint_rhs hpt
    rw [integral_sub (integrable_const (6 : ℝ)) hint_ind, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_indicator_const _ hmeas_ev, smul_eq_mul] at hint_le
    have hprob_pos : 0 < P.real (K₁ ⁻¹' {u₀}) := by
      rw [← map_measureReal_apply hK₁ (measurableSet_singleton u₀), hK₁_law, Measure.real,
        uniformSelectorMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by decide)))
    have hmean_eq := integral_card_acceptedSet_eq_add_falsePositiveRate (by decide) (by decide)
      hW hK₁ hJ₁ hq hK₁_law hJ₁_law hind_J 0 hrec
    change ∫ ω, ((acceptedSet 0 (T_vec ω)).card : ℝ) ∂P = _ at hmean_eq
    push_cast at hmean_eq
    linarith
  have hcmi_pos : 0 < condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P := by
    refine lt_of_lt_of_le ?_ (atomicFactInfo_lower_bound_selectSubtuple (by decide) (by decide)
      hb_inj hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_KΘ hind_J 0 hrec)
    set β_τ := falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0
    have hβ_nn : 0 ≤ β_τ := (falsePositiveRate_mem_Icc 0).1
    have hm_pos : 0 < selectorDensity 6 2 + (1 - selectorDensity 6 2) * β_τ := by
      rw [selectorDensity_def]; linarith
    have hm_lt1 : selectorDensity 6 2 + (1 - selectorDensity 6 2) * β_τ < 1 := by
      rw [selectorDensity_def]; linarith
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hm_pos).mpr hm_lt1))
  exact ⟨Ω, inferInstance, P, inferInstance, K₁, Θ, J₁, W_rv, b_pool, q_ato,
    hb_inj, hW, hK₁, hΘ, hJ₁, hq, hK₁_law, hJ₁_law, hind_KΘ, hind_J, hrec,
    hcmi_pos, hcmi_le, hbound_pos, hfpr_ge, hfpr_lt1⟩

end Witness

end Papers.arxiv_2610_16233
