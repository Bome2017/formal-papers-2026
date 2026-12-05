module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Lapidoth, Baohua Ni, Ligong Wang, "The
   Equivalence of Causal and Noncausal State Information on Bipartite Networks With
   State-Cognizant Receivers", arXiv:2604.25504 (v1), https://arxiv.org/abs/2604.25504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25504.CausalScheme

import TauCeti.Probability.Process.MarkovChain

/-!
# Equivalence of Causal and Noncausal State Information on Bipartite Networks

Formalizes the proof completion and Theorem 1 (`causalCapacityRegion_eq_noncausalCapacityRegion`)
of Lapidoth, Ni, and Wang (`arXiv:2604.25504v1`), together with intended-domain non-vacuity and
benchmark witnesses on the Figure 1 multiterminal network for both IID and irreducible non-IID
Markov state processes under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_25504.exists_typical_state_seq_condErrorProb_le_two_mul`,
  `Papers.arxiv_2604_25504.exists_typical_state_seq_condErrorProb_lt`.
- `Papers.arxiv_2604_25504.baseBlocklength`,
  `Papers.arxiv_2604_25504.stronglyTypicalSet_subset_noFailEvent`.
- `Papers.arxiv_2604_25504.isAchievableCausalRate_div_of_isAchievableNoncausalRate`,
  `Papers.arxiv_2604_25504.isAchievableCausalRate_div_of_mem_interior_noncausalCapacityRegion`,
  `Papers.arxiv_2604_25504.achievableNoncausalRates_subset_causalCapacityRegion`,
  `Papers.arxiv_2604_25504.noncausalCapacityRegion_subset_causalCapacityRegion`,
  `Papers.arxiv_2604_25504.causalCapacityRegion_eq_noncausalCapacityRegion_of_wlln`,
  `Papers.arxiv_2604_25504.causalCapacityRegion_eq_noncausalCapacityRegion`.
- `Papers.arxiv_2604_25504.isAchievableCausalRate_zero`,
  `Papers.arxiv_2604_25504.causalCapacityRegion_nonempty`.
- `Papers.arxiv_2604_25504.fig1IIDNetwork`,
  `Papers.arxiv_2604_25504.fig1IIDNetwork_joint_nonvacuity`,
  `Papers.arxiv_2604_25504.fig1MarkovNetwork`,
  `Papers.arxiv_2604_25504.fig1MarkovNetwork_non_iid`,
  `Papers.arxiv_2604_25504.fig1MarkovNetwork_joint_nonvacuity`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 3, Equations (9)–(11b) (`\label{eq:PrS12}`, lines 429–463):
  `exists_typical_state_seq_condErrorProb_le_two_mul`,
  `exists_typical_state_seq_condErrorProb_lt`.
- Section 3, Equations (12) and (27)–(28), lines 472–475, 606–609: `baseBlocklength`,
  `stronglyTypicalSet_subset_noFailEvent`.
- Section 3, Theorem 1 (`\label{thm}`, lines 387–419, 624–637):
  `isAchievableCausalRate_div_of_isAchievableNoncausalRate`,
  `isAchievableCausalRate_div_of_mem_interior_noncausalCapacityRegion`,
  `achievableNoncausalRates_subset_causalCapacityRegion`,
  `noncausalCapacityRegion_subset_causalCapacityRegion`,
  `causalCapacityRegion_eq_noncausalCapacityRegion_of_wlln`,
  `causalCapacityRegion_eq_noncausalCapacityRegion`.
- Section 2, Figure 1 (`\label{fig:channel}`, lines 200–275): `fig1IIDNetwork`,
  `fig1IIDNetwork_joint_nonvacuity`, `fig1MarkovNetwork`, `fig1MarkovNetwork_non_iid`,
  `fig1MarkovNetwork_joint_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2604_25504

/-! ### Reference typical state sequence selection -/

/-- Whenever $\Pr\{S^n \in \mathcal{T}^{(n)}_\delta(P_S)\} > 1/2$, there exists a strongly typical
reference state sequence $\tilde{s}^n \in \mathcal{T}^{(n)}_\delta(P_S)$ with
$\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\} \le
2 \mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E}\}$. -/
theorem exists_typical_state_seq_condErrorProb_le_two_mul
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (P_S : PMF S) {δ : ℝ}
    (hTyp : (1 / 2 : ℝ) <
      ((net.stateLaw n).toOuterMeasure (InformationTheory.stronglyTypicalSet P_S n δ)).toReal) :
    ∃ sTilde ∈ InformationTheory.stronglyTypicalSet P_S n δ,
      noncausalCondErrorProb net n M C sTilde ≤ 2 * noncausalErrorProb net n M C := by
  classical
  let TSet := InformationTheory.stronglyTypicalSet P_S n δ
  let T : Finset (Fin n → S) := Finset.univ.filter fun sSeq ↦ sSeq ∈ TSet
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ((net.stateLaw n).toOuterMeasure TSet).toReal = 0 := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype]
      refine Finset.sum_eq_zero fun sSeq _ ↦ ?_
      have hs : sSeq ∉ TSet := fun hmem ↦ by
        have hin : sSeq ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        rw [hemp] at hin; exact Finset.notMem_empty sSeq hin
      simp [hs]
    linarith
  obtain ⟨sTilde, hsTilde, hmin⟩ := T.exists_min_image (noncausalCondErrorProb net n M C) hT_ne
  have hsTilde_mem : sTilde ∈ TSet := (Finset.mem_filter.mp hsTilde).2
  refine ⟨sTilde, hsTilde_mem, ?_⟩
  have hle_tot : noncausalCondErrorProb net n M C sTilde *
      ((net.stateLaw n).toOuterMeasure TSet).toReal ≤ noncausalErrorProb net n M C := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.mul_sum, noncausalErrorProb_def]
    refine Finset.sum_le_sum fun sSeq _ ↦ ?_
    by_cases hs : sSeq ∈ TSet
    · have hsT : sSeq ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      rw [Set.indicator_of_mem hs]
      exact mul_le_mul_of_nonneg_right (hmin sSeq hsT) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hs, mul_zero]
      exact mul_nonneg (noncausalCondErrorProb_nonneg net n M C sSeq) ENNReal.toReal_nonneg
  have hnonneg := noncausalCondErrorProb_nonneg net n M C sTilde
  nlinarith

/-- If $\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E}\} \le p$ with $p > 0$ and
$\Pr\{S^n \in \mathcal{T}^{(n)}_\delta(P_S)\} > 1/2$, then there exists
$\tilde{s}^n \in \mathcal{T}^{(n)}_\delta(P_S)$ with
$\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\} < 2p$. -/
theorem exists_typical_state_seq_condErrorProb_lt
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (P_S : PMF S) {δ p : ℝ}
    (hp : 0 < p) (hErr : noncausalErrorProb net n M C ≤ p)
    (hTyp : (1 / 2 : ℝ) <
      ((net.stateLaw n).toOuterMeasure (InformationTheory.stronglyTypicalSet P_S n δ)).toReal) :
    ∃ sTilde ∈ InformationTheory.stronglyTypicalSet P_S n δ,
      noncausalCondErrorProb net n M C sTilde < 2 * p := by
  by_contra hnot
  push Not at hnot
  let TSet := InformationTheory.stronglyTypicalSet P_S n δ
  have hle_tot : 2 * p * ((net.stateLaw n).toOuterMeasure TSet).toReal ≤
      noncausalErrorProb net n M C := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.mul_sum, noncausalErrorProb_def]
    refine Finset.sum_le_sum fun sSeq _ ↦ ?_
    by_cases hs : sSeq ∈ TSet
    · rw [Set.indicator_of_mem hs]
      exact mul_le_mul_of_nonneg_right (hnot sSeq hs) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hs, mul_zero]
      exact mul_nonneg (noncausalCondErrorProb_nonneg net n M C sSeq) ENNReal.toReal_nonneg
  nlinarith

/-! ### Base blocklength and WLLN dominance -/

/-- Base noncausal blocklength $n = \lceil m / (1 + 2\delta) \rceil$ corresponding to a target
causal blocklength `m` and rate-slack parameter `δ`. -/
def baseBlocklength (δ : ℝ) (m : ℕ) : ℕ := ⌈(m : ℝ) / (1 + 2 * δ)⌉₊

/-- Definitional unfolding of `baseBlocklength`. -/
lemma baseBlocklength_def (δ : ℝ) (m : ℕ) : baseBlocklength δ m = ⌈(m : ℝ) / (1 + 2 * δ)⌉₊ := rfl

/-- For `0 < δ`, `(m : ℝ) ≤ (1 + 2 * δ) * (baseBlocklength δ m : ℝ)`. -/
theorem le_one_add_two_mul_baseBlocklength {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    (m : ℝ) ≤ (1 + 2 * δ) * (baseBlocklength δ m : ℝ) := by
  have h12 : (0 : ℝ) < 1 + 2 * δ := by linarith
  exact (div_le_iff₀ h12).mp (Nat.le_ceil _) |>.trans_eq (mul_comm _ _)

/-- For `0 < δ`, `(baseBlocklength δ m : ℝ) < (m : ℝ) / (1 + 2 * δ) + 1`. -/
theorem baseBlocklength_lt_div_add_one {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    (baseBlocklength δ m : ℝ) < (m : ℝ) / (1 + 2 * δ) + 1 := by
  have h12 : (0 : ℝ) < 1 + 2 * δ := by linarith
  exact Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg m) h12.le)

/-- For `0 < δ`, `baseBlocklength δ m` tends to $\infty$ as $m \to \infty$. -/
theorem tendsto_baseBlocklength_atTop {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (baseBlocklength δ) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro N
  have h12 : (0 : ℝ) < 1 + 2 * δ := by linarith
  refine ⟨⌈(1 + 2 * δ) * (N : ℝ)⌉₊, fun m hm ↦ ?_⟩
  have hm_real : (1 + 2 * δ) * (N : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  exact Nat.cast_le.mp ((le_div_iff₀ h12 |>.mpr (by linarith)).trans (Nat.le_ceil _))

/-- If $\tilde{s}^n \in \mathcal{T}^{(n)}_\delta(P_S)$ at base blocklength
$n = \mathrm{baseBlocklength}\,\delta\,m$ with $\delta > 0$ and
$(1 + 2\delta)(2/\delta + 3) \le m$, then every $\epsilon$-strongly typical state sequence of
length `m` with $\epsilon = \delta / (2(1 + 2\delta))$ belongs to `noFailEvent sTilde m`:
$\mathcal{T}^{(m)}_\epsilon(P_S) \subseteq \mathcal{A}$. -/
theorem stronglyTypicalSet_subset_noFailEvent {S : Type*} (P_S : PMF S) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : (1 + 2 * δ) * (2 / δ + 3) ≤ (m : ℝ))
    {sTilde : Fin (baseBlocklength δ m) → S}
    (hsTilde : sTilde ∈ InformationTheory.stronglyTypicalSet P_S (baseBlocklength δ m) δ) :
    InformationTheory.stronglyTypicalSet P_S m (δ / (2 * (1 + 2 * δ))) ⊆ noFailEvent sTilde m := by
  intro sSeq hsSeq; rw [mem_noFailEvent, isNoFailStateSeq_iff]; intro s
  rw [← Nat.cast_le (α := ℝ)]
  let n := baseBlocklength δ m; let ε := δ / (2 * (1 + 2 * δ))
  have h1 := InformationTheory.occCount_le_of_mem_stronglyTypicalSet hsTilde s
  have h2 := InformationTheory.le_occCount_of_mem_stronglyTypicalSet hsSeq s
  have h12 : (0 : ℝ) < 1 + 2 * δ := by linarith
  let q : ℝ := (m : ℝ) / (1 + 2 * δ)
  have hmq : (m : ℝ) = (1 + 2 * δ) * q := (mul_div_cancel₀ (m : ℝ) h12.ne').symm
  have hnq : (n : ℝ) ≤ q + 1 := (baseBlocklength_lt_div_add_one hδ m).le
  have hq_ge : 2 / δ + 3 ≤ q := (le_div_iff₀ h12).mpr (by linarith)
  have hδq : 1 + δ ≤ (δ / 2) * q := by
    have hmul : (δ / 2) * (2 / δ + 3) ≤ (δ / 2) * q :=
      mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have hsimp : (δ / 2) * (2 / δ + 3) = 1 + (3 / 2) * δ := by field_simp [hδ.ne']
    linarith
  have hfactor : (1 + δ) * (n : ℝ) ≤ (1 - ε) * (m : ℝ) := by
    have h1ε : (1 - ε) * (m : ℝ) = (1 + δ + δ / 2) * q := by
      dsimp [ε]; rw [hmq]; field_simp [h12.ne']; ring
    calc (1 + δ) * (n : ℝ)
      _ ≤ (1 + δ) * (q + 1) := mul_le_mul_of_nonneg_left hnq (by linarith)
      _ = (1 + δ) * q + (1 + δ) := by ring
      _ ≤ (1 + δ) * q + (δ / 2) * q := by linarith
      _ = (1 - ε) * (m : ℝ) := by rw [h1ε]; ring
  exact h1.trans ((mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg).trans h2)

/-! ### Main theorem: equality of causal and noncausal capacity regions -/

/-- Rate-rescaling achievability theorem: if `R` is noncausally achievable, the state process
satisfies `SatisfiesStateWLLN net.stateLaw P_S`, and $\delta > 0$, then the rescaled rate vector
$(R_\sigma / (1 + 2\delta))_{\sigma \in [1:\Sigma]}$ is achievable with causal state information.
-/
theorem isAchievableCausalRate_div_of_isAchievableNoncausalRate
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {P_S : PMF S}
    (hWLLN : SatisfiesStateWLLN net.stateLaw P_S)
    {R : Fin numMsg → ℝ} (hAch : IsAchievableNoncausalRate net R) {δ : ℝ} (hδ : 0 < δ) :
    IsAchievableCausalRate net (fun σ ↦ R σ / (1 + 2 * δ)) := by
  rcases hAch with ⟨hR0, C_nc, hC_nc⟩
  let R' : Fin numMsg → ℝ := fun σ ↦ R σ / (1 + 2 * δ)
  have hR'0 : ∀ σ : Fin numMsg, 0 ≤ R' σ := fun σ ↦ div_nonneg (hR0 σ) (by linarith)
  let s₀ : S := (P_S.support_nonempty).some
  let defaultX : ∀ a : Fin k, X a := fun a ↦
    (C_nc 1).enc a (fun σ ↦ ⟨0, rateMsgCard_pos 1 R σ.1⟩) (fun _ ↦ s₀) 0
  choose C_sub hC_sub using fun m ↦
    exists_noncausalCodeFor_le_of_le net (baseBlocklength δ m)
      (rateMsgCard_div_le hδ (le_one_add_two_mul_baseBlocklength hδ m) R)
      (C_nc (baseBlocklength δ m))
  have hsTilde : ∀ m : ℕ, ∃ sTilde : Fin (baseBlocklength δ m) → S,
      ((1 / 2 : ℝ) < ((net.stateLaw (baseBlocklength δ m)).toOuterMeasure
          (InformationTheory.stronglyTypicalSet P_S (baseBlocklength δ m) δ)).toReal →
        sTilde ∈ InformationTheory.stronglyTypicalSet P_S (baseBlocklength δ m) δ ∧
          noncausalCondErrorProb net (baseBlocklength δ m) (rateMsgCard m R') (C_sub m) sTilde ≤
            2 * noncausalErrorProb net (baseBlocklength δ m) (rateMsgCard m R') (C_sub m)) :=
    fun m ↦ by
      by_cases hgt : (1 / 2 : ℝ) < ((net.stateLaw (baseBlocklength δ m)).toOuterMeasure
          (InformationTheory.stronglyTypicalSet P_S (baseBlocklength δ m) δ)).toReal
      · obtain ⟨sTilde, hs1, hs2⟩ := exists_typical_state_seq_condErrorProb_le_two_mul
          net (baseBlocklength δ m) (rateMsgCard m R') (C_sub m) P_S hgt
        exact ⟨sTilde, fun _ ↦ ⟨hs1, hs2⟩⟩
      · exact ⟨fun _ ↦ s₀, fun h ↦ (hgt h).elim⟩
  choose sTilde hsTilde using hsTilde
  let C_c : ∀ m : ℕ, CausalCode net m R' := fun m ↦
    constructedCausalCodeFor net (baseBlocklength δ m) m
      (rateMsgCard m R') (C_sub m) (sTilde m) defaultX
  refine ⟨hR'0, C_c, ?_⟩
  let ε : ℝ := δ / (2 * (1 + 2 * δ))
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hbound : ∀ᶠ m : ℕ in Filter.atTop, causalErrorProb net m (rateMsgCard m R') (C_c m) ≤
      2 * noncausalErrorProb net (baseBlocklength δ m)
        (rateMsgCard (baseBlocklength δ m) R) (C_nc (baseBlocklength δ m)) +
        ((net.stateLaw m).toOuterMeasure
          (InformationTheory.stronglyTypicalSet P_S m ε)ᶜ).toReal := by
    have hev_typ := (tendsto_baseBlocklength_atTop hδ).eventually
      (InformationTheory.eventually_toOuterMeasure_stronglyTypicalSet_gt_half hWLLN.1 hWLLN.2 hδ)
    have hev_m : ∀ᶠ m : ℕ in Filter.atTop, (1 + 2 * δ) * (2 / δ + 3) ≤ (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop ⌈(1 + 2 * δ) * (2 / δ + 3)⌉₊] with m hm
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    filter_upwards [hev_typ, hev_m] with m htyp hm
    obtain ⟨hs_mem, hs_err⟩ := hsTilde m htyp
    have hcompl_sub : (noFailEvent (sTilde m) m)ᶜ ⊆
        (InformationTheory.stronglyTypicalSet P_S m ε)ᶜ :=
      Set.compl_subset_compl.mpr (stronglyTypicalSet_subset_noFailEvent P_S hδ hm hs_mem)
    have hcompl_le :
        ((net.stateLaw m).toOuterMeasure (noFailEvent (sTilde m) m)ᶜ).toReal ≤
          ((net.stateLaw m).toOuterMeasure
            (InformationTheory.stronglyTypicalSet P_S m ε)ᶜ).toReal :=
      ENNReal.toReal_mono ((net.stateLaw m).toOuterMeasure_apply_ne_top _)
        ((net.stateLaw m).toOuterMeasure.mono hcompl_sub)
    have hle1 := causalErrorProb_constructedCausalCodeFor_le net (baseBlocklength δ m) m
      (rateMsgCard m R') (C_sub m) (sTilde m) defaultX
    have hle2 := hC_sub m
    linarith
  have htend_rhs : Filter.Tendsto (fun m : ℕ ↦ 2 * noncausalErrorProb net (baseBlocklength δ m)
      (rateMsgCard (baseBlocklength δ m) R) (C_nc (baseBlocklength δ m)) +
      ((net.stateLaw m).toOuterMeasure
        (InformationTheory.stronglyTypicalSet P_S m ε)ᶜ).toReal)
      Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ 2 * noncausalErrorProb net (baseBlocklength δ m)
        (rateMsgCard (baseBlocklength δ m) R) (C_nc (baseBlocklength δ m)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (hC_nc.comp (tendsto_baseBlocklength_atTop hδ))
    simpa using ht1.add
      (InformationTheory.tendsto_toOuterMeasure_compl_stronglyTypicalSet_zero hWLLN.1 hWLLN.2 hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun m ↦ causalErrorProb_nonneg net m _ (C_c m)) hbound

/-- For every rate vector `R` in the interior of $\mathcal{C}_{\mathrm{nc}}$ and every $\delta > 0$,
the rescaled rate vector $(R_\sigma / (1 + 2\delta))_{\sigma \in [1:\Sigma]}$ is achievable with
causal state information. -/
theorem isAchievableCausalRate_div_of_mem_interior_noncausalCapacityRegion
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {P_S : PMF S}
    (hWLLN : SatisfiesStateWLLN net.stateLaw P_S)
    {R : Fin numMsg → ℝ} (hR : R ∈ interior (noncausalCapacityRegion net))
    {δ : ℝ} (hδ : 0 < δ) : IsAchievableCausalRate net (fun σ ↦ R σ / (1 + 2 * δ)) :=
  isAchievableCausalRate_div_of_isAchievableNoncausalRate hWLLN
    (isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion hR) hδ

/-- Every rate vector achievable with noncausal state information belongs to the causal capacity
region $\mathcal{C}_{\mathrm{c}}$. -/
theorem achievableNoncausalRates_subset_causalCapacityRegion
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) {P_S : PMF S}
    (hWLLN : SatisfiesStateWLLN net.stateLaw P_S) :
    achievableNoncausalRates net ⊆ causalCapacityRegion net := by
  intro R hR
  let seq : ℕ → (Fin numMsg → ℝ) := fun n σ ↦ R σ / (1 + 2 * ((n : ℝ) + 1)⁻¹)
  have hmem : ∀ n : ℕ, seq n ∈ achievableCausalRates net := fun n ↦
    isAchievableCausalRate_div_of_isAchievableNoncausalRate hWLLN hR (by positivity)
  have htend : Filter.Tendsto seq Filter.atTop (nhds R) := by
    rw [tendsto_pi_nhds]; intro σ
    have hdenom : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + 2 * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 1) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
    have hdenom' : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + 2 * ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 1) := by
      simpa only [one_div] using hdenom
    rw [← div_one (R σ)]; exact (tendsto_const_nhds (x := R σ)).div hdenom' one_ne_zero
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- The noncausal capacity region is contained in the causal capacity region:
$\mathcal{C}_{\mathrm{nc}} \subseteq \mathcal{C}_{\mathrm{c}}$. -/
theorem noncausalCapacityRegion_subset_causalCapacityRegion
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) {P_S : PMF S}
    (hWLLN : SatisfiesStateWLLN net.stateLaw P_S) :
    noncausalCapacityRegion net ⊆ causalCapacityRegion net :=
  closure_minimal (achievableNoncausalRates_subset_causalCapacityRegion net hWLLN) isClosed_closure

/-- For a fixed full-support state marginal `P_S` satisfying `SatisfiesStateWLLN net.stateLaw P_S`,
the causal and noncausal capacity regions coincide: $\mathcal{C}_{\mathrm{c}} =
\mathcal{C}_{\mathrm{nc}}$. -/
theorem causalCapacityRegion_eq_noncausalCapacityRegion_of_wlln
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) {P_S : PMF S}
    (hWLLN : SatisfiesStateWLLN net.stateLaw P_S) :
    causalCapacityRegion net = noncausalCapacityRegion net :=
  Set.Subset.antisymm (causalCapacityRegion_subset_noncausalCapacityRegion net)
    (noncausalCapacityRegion_subset_causalCapacityRegion net hWLLN)

/-- The capacity region of a bipartite state-dependent network where all receivers are
state-cognizant and the state process satisfies the weak law of large numbers for some full-support
marginal $P_S$ is the same in the causal and noncausal settings:
$\mathcal{C}_{\mathrm{c}} = \mathcal{C}_{\mathrm{nc}}$. -/
theorem causalCapacityRegion_eq_noncausalCapacityRegion
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y)
    (hWLLN : ∃ P_S : PMF S, SatisfiesStateWLLN net.stateLaw P_S) :
    causalCapacityRegion net = noncausalCapacityRegion net :=
  let ⟨_, h⟩ := hWLLN
  causalCapacityRegion_eq_noncausalCapacityRegion_of_wlln net h

/-! ### Zero-rate achievability and intended-domain witnesses (IID and Markov) -/

/-- The zero rate vector `fun _ ↦ 0` is achievable with causal state information on every
bipartite state-dependent network with nonempty transmitter input alphabets. -/
theorem isAchievableCausalRate_zero {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} [∀ a, Nonempty (X a)] {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : IsAchievableCausalRate net (fun _ ↦ 0) := by
  have hcard : ∀ (n : ℕ) (σ : Fin numMsg), rateMsgCard n (fun _ ↦ 0) σ = 1 :=
    fun n σ ↦ by rw [rateMsgCard_apply, msgCard_def]; simp
  let C : ∀ n : ℕ, CausalCode net n (fun _ ↦ 0) := fun n ↦
    { enc := fun a _ _ _ ↦ Classical.arbitrary (X a)
      dec := fun _ _ _ σ ↦ ⟨0, rateMsgCard_pos n (fun _ ↦ 0) σ.1⟩ }
  refine ⟨fun _ ↦ le_rfl, C, ?_⟩
  have hzero : ∀ n : ℕ, causalErrorProb net n (rateMsgCard n (fun _ ↦ 0)) (C n) = 0 := fun n ↦ by
    have hcond : ∀ (m : MsgTuple (rateMsgCard n (fun _ ↦ 0))) (sSeq : Fin n → S),
        condErrorProbGivenMsgState net n (rateMsgCard n (fun _ ↦ 0))
          (C n).toNoncausalCodeFor m sSeq = 0 := fun m sSeq ↦ by
      rw [condErrorProbGivenMsgState_def]; refine Finset.sum_eq_zero fun ySeq _ ↦ ?_
      rw [ite_eq_right_iff]; rintro ⟨b, σ, hne⟩; exfalso; apply hne
      have hm : (m σ.1).1 < 1 := (m σ.1).2.trans_eq (hcard n σ.1)
      exact Fin.ext (Nat.lt_one_iff.mp hm).symm
    rw [causalErrorProb_def]; refine Finset.sum_eq_zero fun sSeq _ ↦ ?_
    rw [causalCondErrorProb_def, noncausalCondErrorProb_def]; simp [hcond]
  simp [hzero]

/-- The causal capacity region $\mathcal{C}_{\mathrm{c}}$ is always nonempty when transmitter input
alphabets are nonempty. -/
theorem causalCapacityRegion_nonempty {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} [∀ a, Nonempty (X a)] {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : (causalCapacityRegion net).Nonempty :=
  ⟨fun _ ↦ 0, subset_closure (isAchievableCausalRate_zero net)⟩

private def bitsToNat {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 2 ^ i.1 else 0

private lemma bitsToNat_lt {n : ℕ} (v : Fin n → Bool) : bitsToNat v < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, if v i.succ then 2 ^ i.succ.1 else 0) =
        2 * bitsToNat (fun i ↦ v i.succ) := by
      simp only [bitsToNat, Fin.val_succ, pow_succ', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [htail]
    have hlt := ih (fun i ↦ v i.succ)
    have hhead : (if v 0 then 2 ^ (0 : Fin (n + 1)).1 else 0) ≤ 1 := by split_ifs <;> simp
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma bitsToNat_testBit {n k : ℕ} (hk : k < 2 ^ n) :
    bitsToNat (fun i : Fin n ↦ Nat.testBit k i.1) = k := by
  induction n generalizing k with
  | zero => simp only [pow_zero] at hk; simp [bitsToNat]; omega
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, if Nat.testBit k i.succ.1 then 2 ^ i.succ.1 else 0) =
        2 * bitsToNat (fun i : Fin n ↦ Nat.testBit (k / 2) i.1) := by
      simp only [bitsToNat, Fin.val_succ, pow_succ', Finset.mul_sum, Nat.testBit_succ]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
    rw [htail, ih hk2]
    have h0 : (if Nat.testBit k (0 : Fin (n + 1)).1 then 2 ^ (0 : Fin (n + 1)).1 else 0) =
        k % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [Nat.testBit_zero, hm]
    rw [h0]; omega

private lemma fig1_xor_posRate_achievable {S : Type*} [Fintype S] (stateBit : S → Bool)
    (stateLaw : ∀ n : ℕ, PMF (Fin n → S)) :
    IsAchievableCausalRate
      ({ encoderMsgs := fig1EncoderMsgs
         decoderMsgs := fig1DecoderMsgs
         channelLaw := fun s x ↦
           PMF.pure (fun b : Fin 2 ↦ if b.1 = 0 then xor (x 0) (stateBit s) else
             xor (x 1) (stateBit s))
         stateLaw := stateLaw } :
        BipartiteStateNetwork 3 2 3 S (fun _ ↦ Bool) (fun _ ↦ Bool)) ![0, 1, 0] := by
  let net : BipartiteStateNetwork 3 2 3 S (fun _ ↦ Bool) (fun _ ↦ Bool) :=
    { encoderMsgs := fig1EncoderMsgs
      decoderMsgs := fig1DecoderMsgs
      channelLaw := fun s x ↦
        PMF.pure (fun b : Fin 2 ↦ if b.1 = 0 then xor (x 0) (stateBit s) else
          xor (x 1) (stateBit s))
      stateLaw := stateLaw }
  let R : Fin 3 → ℝ := ![0, 1, 0]
  have hR0 : ∀ σ : Fin 3, 0 ≤ R σ := fun σ ↦ by fin_cases σ <;> norm_num [R]
  have hcard1 : ∀ n : ℕ, rateMsgCard n R 1 = 2 ^ n := fun n ↦ by
    have hr1 : R 1 = 1 := rfl
    rw [rateMsgCard_apply, msgCard_def, hr1, mul_one, ← Nat.cast_ofNat (n := 2),
      Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  have hcardNe1 : ∀ (n : ℕ) {σ : Fin 3}, σ ≠ 1 → rateMsgCard n R σ = 1 := fun n σ hσ ↦ by
    have hrσ : R σ = 0 := by fin_cases σ <;> simp_all [R]
    rw [rateMsgCard_apply, msgCard_def, hrσ, mul_zero, Real.rpow_zero, Nat.ceil_one]
  let C : ∀ n : ℕ, CausalCode net n R := fun n ↦
    { enc := fun a i m _ ↦
        if h1 : (1 : Fin 3) ∈ fig1EncoderMsgs a then Nat.testBit (m ⟨1, h1⟩).1 i.1 else false
      dec := fun _ ySeq sSeq σ ↦
        if h1 : σ.1 = (1 : Fin 3) then
          ⟨bitsToNat (fun i ↦ xor (ySeq i) (stateBit (sSeq i))),
            (bitsToNat_lt _).trans_eq (h1 ▸ (hcard1 n).symm)⟩
        else ⟨0, rateMsgCard_pos n R σ.1⟩ }
  refine ⟨hR0, C, ?_⟩
  have hzero : ∀ n : ℕ, causalErrorProb net n (rateMsgCard n R) (C n) = 0 := fun n ↦ by
    have hcond : ∀ (m : MsgTuple (rateMsgCard n R)) (sSeq : Fin n → S),
        condErrorProbGivenMsgState net n (rateMsgCard n R) (C n).toNoncausalCodeFor m sSeq = 0 :=
      fun m sSeq ↦ by
        rw [condErrorProbGivenMsgState_def]
        refine Finset.sum_eq_zero fun ySeq _ ↦ ?_
        split_ifs with herr
        · rw [memorylessChannelLaw_apply, ENNReal.toReal_eq_zero_iff]; left
          by_contra hne
          rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
          have hy : ∀ (b : Fin 2) (i : Fin n),
              ySeq b i = xor (Nat.testBit (m 1).1 i.1) (stateBit (sSeq i)) := fun b i ↦ by
            have hwi := hne i (Finset.mem_univ i)
            dsimp [net] at hwi
            have heq : (fun b' : Fin 2 ↦ ySeq b' i) =
                (fun b' : Fin 2 ↦ if b'.1 = 0 then
                  xor ((C n).enc 0 i (projEncoderView fig1EncoderMsgs 0 m)
                    (statePrefix sSeq i)) (stateBit (sSeq i))
                  else xor ((C n).enc 1 i (projEncoderView fig1EncoderMsgs 1 m)
                    (statePrefix sSeq i)) (stateBit (sSeq i))) := by
              split_ifs at hwi with heq
              · exact heq
              · exact absurd rfl hwi
            have h01 : (1 : Fin 3) ∈ fig1EncoderMsgs 0 ∧ (1 : Fin 3) ∈ fig1EncoderMsgs 1 := by
              decide
            have hb := congrFun heq b
            fin_cases b
            · simp only [Fin.isValue, ↓reduceIte, C, h01.1, dite_true] at hb
              exact hb
            · simp only [Fin.isValue, Nat.one_ne_zero, ↓reduceIte, C, h01.2, dite_true] at hb
              exact hb
          rcases herr with ⟨b, σ, hdec⟩; exfalso; apply hdec
          dsimp [C]
          by_cases hs1 : σ.1 = (1 : Fin 3)
          · rw [dite_eq_left_of_eq_true (eq_true hs1)]
            apply Fin.ext
            dsimp only
            have hbits : (fun i : Fin n ↦ xor (ySeq b i) (stateBit (sSeq i))) =
                fun i : Fin n ↦ Nat.testBit (m 1).1 i.1 := by
              ext i; rw [hy b i, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            rw [hbits, bitsToNat_testBit ((m 1).2.trans_eq (hcard1 n))]
            exact congrArg (fun τ : Fin 3 ↦ (m τ).1) hs1.symm
          · rw [dite_eq_right_of_eq_false (eq_false hs1)]
            apply Fin.ext
            have hm1 : (m σ.1).1 < 1 := (m σ.1).2.trans_eq (hcardNe1 n hs1)
            exact (Nat.lt_one_iff.mp hm1).symm
        · rfl
    rw [causalErrorProb_def]; refine Finset.sum_eq_zero fun sSeq _ ↦ ?_
    rw [causalCondErrorProb_def, noncausalCondErrorProb_def]; simp [hcond]
  change Filter.Tendsto (fun n ↦ causalErrorProb net n (rateMsgCard n R) (C n))
    Filter.atTop (nhds 0)
  simp [hzero]

/-- Concrete Figure 1 multiterminal bipartite network with binary state alphabet `Bool`,
state-modulated transition law $W(y_1, y_2 \mid x_1, x_2, x_3, s) =
\delta_{(x_1 \oplus s,\, x_2 \oplus s)}$, and full-support IID uniform state process. -/
def fig1IIDNetwork : BipartiteStateNetwork 3 2 3 Bool (fun _ ↦ Bool) (fun _ ↦ Bool) where
  encoderMsgs := fig1EncoderMsgs
  decoderMsgs := fig1DecoderMsgs
  channelLaw s x := PMF.pure (fun b : Fin 2 ↦ if b.1 = 0 then xor (x 0) s else xor (x 1) s)
  stateLaw := iidStateLaw (PMF.uniformFintype Bool)

/-- Joint intended-domain non-vacuity and benchmark witness on `fig1IIDNetwork`: valid routing,
state-dependent channel, full-support IID WLLN, negative-rate exclusion, nontrivial positive
achievable rate `![0, 1, 0]`, and $\mathcal{C}_{\mathrm{c}} = \mathcal{C}_{\mathrm{nc}}$. -/
theorem fig1IIDNetwork_joint_nonvacuity :
    fig1IIDNetwork.IsValidMessageRouting ∧
      (∀ x : Fin 3 → Bool, fig1IIDNetwork.channelLaw true x ≠ fig1IIDNetwork.channelLaw false x) ∧
      SatisfiesStateWLLN fig1IIDNetwork.stateLaw (PMF.uniformFintype Bool) ∧
      (fun _ : Fin 3 ↦ (-1 : ℝ)) ∉ causalCapacityRegion fig1IIDNetwork ∧
      (![0, 1, 0] : Fin 3 → ℝ) ∈ causalCapacityRegion fig1IIDNetwork ∧
      causalCapacityRegion fig1IIDNetwork = noncausalCapacityRegion fig1IIDNetwork := by
  have hWLLN : SatisfiesStateWLLN fig1IIDNetwork.stateLaw (PMF.uniformFintype Bool) :=
    satisfiesStateWLLN_iidStateLaw (PMF.uniformFintype Bool) fun s ↦ by
      rw [← PMF.mem_support_iff, PMF.support_uniformFintype]; exact Set.mem_univ s
  have hchan : ∀ x : Fin 3 → Bool,
      fig1IIDNetwork.channelLaw true x ≠ fig1IIDNetwork.channelLaw false x := fun x heq ↦ by
    let yTrue : Fin 2 → Bool := fun b ↦ if b.1 = 0 then xor (x 0) true else xor (x 1) true
    have h1 := congrArg (fun P : PMF (Fin 2 → Bool) ↦ P yTrue) heq
    change (PMF.pure yTrue) yTrue =
      (PMF.pure (fun b : Fin 2 ↦ if b.1 = 0 then xor (x 0) false else xor (x 1) false)) yTrue at h1
    rw [PMF.pure_apply_self, PMF.pure_apply] at h1
    split_ifs at h1 with hfun
    · have h0 := congrFun hfun (0 : Fin 2); dsimp [yTrue] at h0; revert h0; cases x 0 <;> decide
    · exact one_ne_zero h1
  have hneg : (fun _ : Fin 3 ↦ (-1 : ℝ)) ∉ causalCapacityRegion fig1IIDNetwork := fun h ↦ by
    have h0 := causalCapacityRegion_subset_nonneg fig1IIDNetwork h 0; norm_num at h0
  have hpos : (![0, 1, 0] : Fin 3 → ℝ) ∈ causalCapacityRegion fig1IIDNetwork :=
    subset_closure (fig1_xor_posRate_achievable id (iidStateLaw (PMF.uniformFintype Bool)))
  exact ⟨isValidMessageRouting_fig1, hchan, hWLLN, hneg, hpos,
    causalCapacityRegion_eq_noncausalCapacityRegion fig1IIDNetwork ⟨_, hWLLN⟩⟩

/-- Concrete non-IID Figure 1 multiterminal bipartite network driven by the irreducible two-state
swap Markov chain `ProbabilityTheory.swapMatrixFinTwo` starting from state `0`. -/
def fig1MarkovNetwork : BipartiteStateNetwork 3 2 3 (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) where
  encoderMsgs := fig1EncoderMsgs
  decoderMsgs := fig1DecoderMsgs
  channelLaw s x :=
    PMF.pure (fun b : Fin 2 ↦
      if b.1 = 0 then xor (x 0) (decide (s = 1)) else xor (x 1) (decide (s = 1)))
  stateLaw := matrixMarkovStateLaw (PMF.pure (0 : Fin 2)) isStochasticMatrix_swapMatrixFinTwo

/-- The Markov state process of `fig1MarkovNetwork` is genuinely non-IID: at blocklength `2`, its
distribution differs from `iidStateLaw P_S 2` for every `P_S : PMF (Fin 2)`. -/
theorem fig1MarkovNetwork_non_iid (P_S : PMF (Fin 2)) :
    fig1MarkovNetwork.stateLaw 2 ≠ iidStateLaw P_S 2 := by
  classical
  let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 2) := ⟨fun _ ↦ trivial⟩
  let κ := Matrix.rowStochastic.toKernel isStochasticMatrix_swapMatrixFinTwo.toRowStochastic
  have hzero_diag : ∀ s : Fin 2, fig1MarkovNetwork.stateLaw 2 (fun _ ↦ s) = 0 := fun s ↦ by
    change markovStateLaw (PMF.pure (0 : Fin 2)).toMeasure κ 2 (fun _ ↦ s) = 0
    rw [markovStateLaw_def, Measure.toPMF_apply]
    have hm := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      (ν := (PMF.pure (0 : Fin 2)).toMeasure) (κ := κ) 1 (fun _ : Fin 2 ↦ s)
    simp only [Fin.prod_univ_one] at hm
    rw [hm]
    have hκ0 : κ s {s} = 0 := by
      dsimp [κ]
      rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
        isStochasticMatrix_swapMatrixFinTwo.coe_toRowStochastic_apply s s, swapMatrixFinTwo_apply]
      simp
    simp [hκ0]
  intro heq
  have h0 : P_S 0 = 0 := by
    have h := congrArg (fun Q : PMF (Fin 2 → Fin 2) ↦ Q (fun _ ↦ 0)) heq
    rw [hzero_diag 0, iidStateLaw_apply, Fin.prod_univ_two] at h
    exact eq_zero_of_mul_self_eq_zero h.symm
  have h1 : P_S 1 = 0 := by
    have h := congrArg (fun Q : PMF (Fin 2 → Fin 2) ↦ Q (fun _ ↦ 1)) heq
    rw [hzero_diag 1, iidStateLaw_apply, Fin.prod_univ_two] at h
    exact eq_zero_of_mul_self_eq_zero h.symm
  have hsum := P_S.tsum_coe
  rw [tsum_fintype, Fin.sum_univ_two, h0, h1, add_zero] at hsum
  exact zero_ne_one hsum

/-- Joint intended-domain non-vacuity witness on the non-IID irreducible Markov network
`fig1MarkovNetwork`: valid routing, state-dependent channel, ergodic Markov WLLN, genuine non-IID
state law, nontrivial positive achievable rate `![0, 1, 0]`, and
$\mathcal{C}_{\mathrm{c}} = \mathcal{C}_{\mathrm{nc}}$. -/
theorem fig1MarkovNetwork_joint_nonvacuity :
    fig1MarkovNetwork.IsValidMessageRouting ∧
      (∀ x : Fin 3 → Bool, fig1MarkovNetwork.channelLaw 1 x ≠ fig1MarkovNetwork.channelLaw 0 x) ∧
      (∃ P_S : PMF (Fin 2), SatisfiesStateWLLN fig1MarkovNetwork.stateLaw P_S) ∧
      (∀ P_S : PMF (Fin 2), fig1MarkovNetwork.stateLaw 2 ≠ iidStateLaw P_S 2) ∧
      (![0, 1, 0] : Fin 3 → ℝ) ∈ causalCapacityRegion fig1MarkovNetwork ∧
      causalCapacityRegion fig1MarkovNetwork = noncausalCapacityRegion fig1MarkovNetwork := by
  have hWLLN : ∃ P_S : PMF (Fin 2), SatisfiesStateWLLN fig1MarkovNetwork.stateLaw P_S :=
    ⟨_, satisfiesStateWLLN_matrixMarkov_of_isIrreducible (PMF.pure (0 : Fin 2))
      isStochasticMatrix_swapMatrixFinTwo Matrix.isIrreducible_swapMatrixFinTwo⟩
  have hchan : ∀ x : Fin 3 → Bool,
      fig1MarkovNetwork.channelLaw 1 x ≠ fig1MarkovNetwork.channelLaw 0 x := fun x heq ↦ by
    let y1 : Fin 2 → Bool := fun b ↦ if b.1 = 0 then xor (x 0) true else xor (x 1) true
    have h1 := congrArg (fun P : PMF (Fin 2 → Bool) ↦ P y1) heq
    change (PMF.pure y1) y1 =
      (PMF.pure (fun b : Fin 2 ↦ if b.1 = 0 then xor (x 0) false else xor (x 1) false)) y1 at h1
    rw [PMF.pure_apply_self, PMF.pure_apply] at h1
    split_ifs at h1 with hfun
    · have h0 := congrFun hfun (0 : Fin 2); dsimp [y1] at h0; revert h0; cases x 0 <;> decide
    · exact one_ne_zero h1
  have hpos : (![0, 1, 0] : Fin 3 → ℝ) ∈ causalCapacityRegion fig1MarkovNetwork :=
    subset_closure (fig1_xor_posRate_achievable (fun s : Fin 2 ↦ decide (s = 1))
      (matrixMarkovStateLaw (PMF.pure (0 : Fin 2)) isStochasticMatrix_swapMatrixFinTwo))
  exact ⟨isValidMessageRouting_fig1, hchan, hWLLN, fig1MarkovNetwork_non_iid, hpos,
    causalCapacityRegion_eq_noncausalCapacityRegion fig1MarkovNetwork hWLLN⟩

end Papers.arxiv_2604_25504
