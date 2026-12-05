module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2601_00151.POMDPFilterStability
public import Papers.arxiv_2601_00151.QLearningTabular
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Discretized Q-Learning for POMDPs and Bin-Averaged Channel (Section 4.5)

Formalizes finite-memory observation quantization (`quantizeFinMemHistory`), equivalence between
discretized linear Q-learning on indicator features and `pomdpQIter`, Assumption 9
(`IsPartialQAssump`), Theorem 4 Part 1 almost-sure convergence (`pomdp_tabularQ_ae_tendsto`), and
the bin-averaged observation channel `binAvgObsKernel` with its sharp total-variation error bound
(`tvDist_obsKernel_binAvgObsKernel_le`) from Section 4.5 of `arXiv:2601.00151v1`, under standard
Lean axioms. Channel perturbation and the repaired Theorem 4 Part 2 bounds live in
`POMDPDiscretizationPerturb`, and the Theorem 4 Part 2 counterexample lives in
`POMDPDiscretizationCounterexample`.

## Main declarations

- `Papers.arxiv_2601_00151.quantizeFinMemHistory`,
  `Papers.arxiv_2601_00151.measurable_quantizeIndex`,
  `Papers.arxiv_2601_00151.measurable_quantizeFinMemHistory`,
  `Papers.arxiv_2601_00151.pomdpQIter`,
  `Papers.arxiv_2601_00151.qLearningLinearIter_discBasis_visitStepSize_eq_pomdpQIter`:
  finite-memory quantization, measurability, and equivalence with indicator-basis linear Q-learning.
- `Papers.arxiv_2601_00151.IsPartialQAssump`,
  `Papers.arxiv_2601_00151.quantizedStatJointLaw`,
  `Papers.arxiv_2601_00151.pomdp_tabularQ_ae_tendsto`: Assumption 9 and Theorem 4 Part 1
  almost-sure convergence to the stationary quantized optimal Q-function.
- `Papers.arxiv_2601_00151.dist_le_of_diam_le`,
  `Papers.arxiv_2601_00151.binAvgDensity`,
  `Papers.arxiv_2601_00151.binAvgObsKernel`,
  `Papers.arxiv_2601_00151.isMarkovKernel_binAvgObsKernel`,
  `Papers.arxiv_2601_00151.binAvgObsKernel_apply_bin`,
  `Papers.arxiv_2601_00151.tvDist_obsKernel_binAvgObsKernel_le`: bin-averaged observation density
  and kernel with exact total-variation error bound.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5
  (`\label{opt_iter_pomdp}`, `\label{partial_q}`).

## Formalization notes

Theorem 4 Part 2 in `arXiv:2601.00151v1` omits the reference-measure total mass
$\lambda(\mathds{Y})$, omits the nonzero $t = 0$ initial-window channel perturbation term (replacing
$1/(1-\beta)^2$ by $\beta/(1-\beta)^2$ and omitting the $(N+1)$-step prefix window error), and
omits the $N \ge 1$ discrepancy between the stationary quantized MDP and the bin-averaged
approximate belief-MDP; see `POMDPDiscretizationCounterexample`, `POMDPDiscretizationPerturb`, and
`Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Section 4.5 (1): Observation Partition and Finite-Memory Quantization -/

section Quantization

/-- Quantize a finite-memory window `FinMemHistory Y U N` to `FinMemHistory (Fin M) U N` by
mapping each observation coordinate `h.1 i` to its bin index `quantizeIndex B hcov (h.1 i)`. -/
noncomputable def quantizeFinMemHistory {Y U : Type*} {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) {N : ℕ} (h : FinMemHistory Y U N) :
    FinMemHistory (Fin M) U N :=
  (fun i ↦ quantizeIndex B hcov (h.1 i), h.2)

theorem quantizeFinMemHistory_def {Y U : Type*} {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) {N : ℕ} (h : FinMemHistory Y U N) :
    quantizeFinMemHistory B hcov h = (fun i ↦ quantizeIndex B hcov (h.1 i), h.2) := by rfl

@[simp]
theorem quantizeFinMemHistory_apply_fst {Y U : Type*} {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) {N : ℕ} (h : FinMemHistory Y U N) (i : Fin (N + 1)) :
    (quantizeFinMemHistory B hcov h).1 i = quantizeIndex B hcov (h.1 i) := by rfl

@[simp]
theorem quantizeFinMemHistory_apply_snd {Y U : Type*} {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) {N : ℕ} (h : FinMemHistory Y U N) :
    (quantizeFinMemHistory B hcov h).2 = h.2 := by rfl

/-- Measurability of `quantizeIndex` under a measurable partition `IsMeasurablePartition B`. -/
theorem measurable_quantizeIndex {Y : Type*} [MeasurableSpace Y] {M : ℕ} {B : Fin M → Set Y}
    (hB : IsMeasurablePartition B) :
    Measurable (quantizeIndex B (isMeasurablePartition_iff.mp hB).2.2) := by
  intro A _
  obtain ⟨hm, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  have hpre : quantizeIndex B hcov ⁻¹' A = ⋃ i ∈ A, B i := by
    ext y; exact ⟨fun hy ↦ Set.mem_iUnion₂.mpr ⟨quantizeIndex B hcov y, hy,
      mem_quantizeIndex B hcov y⟩, fun hy ↦ by
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
      rw [Set.mem_preimage, (quantizeIndex_eq_iff hdisj hcov).mpr hyi]; exact hi⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable A) fun i _ ↦ hm i

/-- Measurability of `quantizeFinMemHistory` under `IsMeasurablePartition B`. -/
theorem measurable_quantizeFinMemHistory {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B) {N : ℕ} :
    Measurable
      (quantizeFinMemHistory B (isMeasurablePartition_iff.mp hB).2.2 (U := U) (N := N)) :=
  (measurable_pi_iff.mpr fun i ↦
    (measurable_quantizeIndex hB).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    measurable_snd

/-- Discretized POMDP tabular Q-learning iteration (`\label{opt_iter_pomdp}`) on quantized
finite-memory windows `FinMemHistory (Fin M) U N` and actions `U`. -/
noncomputable def pomdpQIter {Ω Y U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {M N : ℕ} (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ) (β : ℝ)
    (Q₀ : Ω → FinMemHistory (Fin M) U N → U → ℝ)
    (hProc : ℕ → Ω → FinMemHistory Y U N) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ) :
    ℕ → Ω → FinMemHistory (Fin M) U N → U → ℝ :=
  let hHat : ℕ → Ω → FinMemHistory (Fin M) U N :=
    fun t ω ↦ quantizeFinMemHistory B hcov (hProc t ω)
  tabularQIter (visitStepSize hHat uProc) β Q₀ hHat uProc cProc

theorem pomdpQIter_def {Ω Y U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {M N : ℕ} (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ) (β : ℝ)
    (Q₀ : Ω → FinMemHistory (Fin M) U N → U → ℝ)
    (hProc : ℕ → Ω → FinMemHistory Y U N) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ) :
    pomdpQIter B hcov β Q₀ hProc uProc cProc =
      let hHat : ℕ → Ω → FinMemHistory (Fin M) U N :=
        fun t ω ↦ quantizeFinMemHistory B hcov (hProc t ω)
      tabularQIter (visitStepSize hHat uProc) β Q₀ hHat uProc cProc := by rfl

private lemma tabularQIter_equiv_transport {Ω S₁ U₁ S₂ U₂ : Type*}
    [DecidableEq S₁] [Fintype U₁] [DecidableEq U₁] [Nonempty U₁]
    [DecidableEq S₂] [Fintype U₂] [DecidableEq U₂] [Nonempty U₂]
    (eS : S₁ ≃ S₂) (eU : U₁ ≃ U₂) (β : ℝ) (Q₀ : Ω → S₂ → U₂ → ℝ)
    (sProc : ℕ → Ω → S₁) (uProc : ℕ → Ω → U₁) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (i : S₂) (j : U₂) :
    let s2 : ℕ → Ω → S₂ := fun k ω' ↦ eS (sProc k ω')
    let u2 : ℕ → Ω → U₂ := fun k ω' ↦ eU (uProc k ω')
    let Q₀₁ : Ω → S₁ → U₁ → ℝ := fun ω' s u ↦ Q₀ ω' (eS s) (eU u)
    tabularQIter (visitStepSize s2 u2) β Q₀ s2 u2 cProc t ω i j =
      tabularQIter (visitStepSize sProc uProc) β Q₀₁ sProc uProc cProc t ω
        (eS.symm i) (eU.symm j) := by
  intro s2 u2 Q₀₁
  have hrate : ∀ k (s : S₁) (u : U₁),
      visitStepSize s2 u2 k (eS s, eU u) ω = visitStepSize sProc uProc k (s, u) ω := by
    intro k s u
    rw [visitStepSize_def, visitStepSize_def]
    have heq : ∀ m : ℕ, ((s2 m ω, u2 m ω) = (eS s, eU u)) ↔ (sProc m ω, uProc m ω) = (s, u) :=
      fun m ↦ by simp [s2, u2]
    simp_rw [heq]
  suffices hall : ∀ t' (s' : S₁) (u' : U₁),
      tabularQIter (visitStepSize s2 u2) β Q₀ s2 u2 cProc t' ω (eS s') (eU u') =
        tabularQIter (visitStepSize sProc uProc) β Q₀₁ sProc uProc cProc t' ω s' u' by
    simpa only [Equiv.apply_symm_apply] using hall t (eS.symm i) (eU.symm j)
  intro t'; induction t' with
  | zero => intro s' u'; rw [tabularQIter_zero, tabularQIter_zero]
  | succ t' ih =>
    intro s' u'
    rw [tabularQIter_succ, tabularQIter_succ]
    dsimp only
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun v : U₂ ↦
        tabularQIter (visitStepSize s2 u2) β Q₀ s2 u2 cProc t' ω (s2 (t' + 1) ω) v) =
        Finset.univ.inf' Finset.univ_nonempty fun v : U₁ ↦
          tabularQIter (visitStepSize sProc uProc) β Q₀₁ sProc uProc cProc t' ω
            (sProc (t' + 1) ω) v := by
      refine le_antisymm ?_ ?_
      · refine (Finset.le_inf'_iff _ _).mpr fun v _ ↦ ?_
        calc _ ≤ tabularQIter (visitStepSize s2 u2) β Q₀ s2 u2 cProc t' ω
              (eS (sProc (t' + 1) ω)) (eU v) := Finset.inf'_le _ (Finset.mem_univ _)
          _ = _ := ih (sProc (t' + 1) ω) v
      · refine (Finset.le_inf'_iff _ _).mpr fun v _ ↦ ?_
        have hih := ih (sProc (t' + 1) ω) (eU.symm v)
        rw [Equiv.apply_symm_apply] at hih
        change _ ≤ tabularQIter (visitStepSize s2 u2) β Q₀ s2 u2 cProc t' ω
          (eS (sProc (t' + 1) ω)) v
        rw [hih]
        exact Finset.inf'_le _ (Finset.mem_univ _)
    rw [hinf, ih s' u', hrate t' s' u', ih (sProc t' ω) (uProc t' ω)]

/-- Coordinatewise equivalence between `qLearningLinearIter` on the indicator features
`discBasis A` induced by observation partition `B` and `pomdpQIter`. -/
theorem qLearningLinearIter_discBasis_visitStepSize_eq_pomdpQIter {Ω Y U : Type*}
    [MeasurableSpace Y] [MeasurableSpace U] [Fintype U] [DecidableEq U] [Nonempty U]
    [MeasurableSingletonClass U] {M N M_h M_u : ℕ} [NeZero M_u]
    {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (eH : FinMemHistory (Fin M) U N ≃ Fin M_h) (eU : U ≃ Fin M_u) (β : ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin (M_h * M_u)))
    (hProc : ℕ → Ω → FinMemHistory Y U N) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (h_q : FinMemHistory (Fin M) U N) (u : U) :
    let hcov := (isMeasurablePartition_iff.mp hB).2.2
    let Bs : Fin M_h → Set (FinMemHistory Y U N) :=
      fun i ↦ quantizeFinMemHistory B hcov ⁻¹' {eH.symm i}
    let Bu : Fin M_u → Set U := fun j ↦ {eU.symm j}
    let A : Fin (M_h * M_u) → Set (FinMemHistory Y U N × U) :=
      fun k ↦ Bs (finProdFinEquiv.symm k).1 ×ˢ Bu (finProdFinEquiv.symm k).2
    let hHat : ℕ → Ω → FinMemHistory (Fin M) U N :=
      fun k ω' ↦ quantizeFinMemHistory B hcov (hProc k ω')
    let αSeq_ω : ℕ → ℝ := fun k ↦ visitStepSize hHat uProc k (hHat k ω, uProc k ω) ω
    let Q₀ : Ω → FinMemHistory (Fin M) U N → U → ℝ :=
      fun ω' h' u' ↦ (θ₀ ω').ofLp (finProdFinEquiv (eH h', eU u'))
    (qLearningLinearIter (discBasis A) β αSeq_ω θ₀ hProc uProc cProc t ω).ofLp
        (finProdFinEquiv (eH h_q, eU u)) =
      pomdpQIter B hcov β Q₀ hProc uProc cProc t ω h_q u := by
  intro hcov Bs Bu A hHat αSeq_ω Q₀
  have hBs : IsMeasurablePartition Bs := isMeasurablePartition_iff.mpr <| by
    refine ⟨fun i ↦ (measurableSet_singleton _).preimage (measurable_quantizeFinMemHistory hB),
      fun i j hij ↦ Set.disjoint_left.mpr fun h h1 h2 ↦ hij ?_, ?_⟩
    · exact eH.symm.injective ((Set.mem_preimage.mp h1).symm.trans (Set.mem_preimage.mp h2))
    · ext h; rw [Set.mem_iUnion]; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      exact ⟨eH (quantizeFinMemHistory B hcov h), by simp [Bs]⟩
  have hBu : IsMeasurablePartition Bu := isMeasurablePartition_iff.mpr <| by
    refine ⟨fun j ↦ measurableSet_singleton _,
      fun i j hij ↦ Set.disjoint_left.mpr fun u' h1 h2 ↦ hij ?_, ?_⟩
    · exact eU.symm.injective ((Set.mem_singleton_iff.mp h1).symm.trans
        (Set.mem_singleton_iff.mp h2))
    · ext u'; rw [Set.mem_iUnion]; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      exact ⟨eU u', by simp [Bu]⟩
  have hBu_ne : ∀ j : Fin M_u, (Bu j).Nonempty := fun j ↦ ⟨eU.symm j, rfl⟩
  have hA : ∀ i j, A (finProdFinEquiv (i, j)) = Bs i ×ˢ Bu j := fun i j ↦ by
    dsimp only [A]; rw [finProdFinEquiv.symm_apply_apply]
  have hdisjBs := (isMeasurablePartition_iff.mp hBs).2.1
  have hcovBs := (isMeasurablePartition_iff.mp hBs).2.2
  have hdisjBu := (isMeasurablePartition_iff.mp hBu).2.1
  have hcovBu := (isMeasurablePartition_iff.mp hBu).2.2
  have hs_eq : ∀ k ω', quantizeIndex Bs hcovBs (hProc k ω') = eH (hHat k ω') := fun k ω' ↦
    (quantizeIndex_eq_iff hdisjBs hcovBs).mpr (by simp [Bs, hHat])
  have hu_eq : ∀ k ω', quantizeIndex Bu hcovBu (uProc k ω') = eU (uProc k ω') := fun k ω' ↦
    (quantizeIndex_eq_iff hdisjBu hcovBu).mpr (by simp [Bu])
  have hα_eq : αSeq_ω = fun k ↦ visitStepSize (fun k' ω' ↦ quantizeIndex Bs hcovBs (hProc k' ω'))
      (fun k' ω' ↦ quantizeIndex Bu hcovBu (uProc k' ω')) k
      (quantizeIndex Bs hcovBs (hProc k ω), quantizeIndex Bu hcovBu (uProc k ω)) ω := by
    ext k
    have heq1 : ∀ m : ℕ,
        ((quantizeIndex Bs hcovBs (hProc m ω), quantizeIndex Bu hcovBu (uProc m ω)) =
          (quantizeIndex Bs hcovBs (hProc k ω), quantizeIndex Bu hcovBu (uProc k ω))) ↔
        ((hHat m ω, uProc m ω) = (hHat k ω, uProc k ω)) := fun m ↦ by
      simp [hs_eq, hu_eq]
    dsimp only [αSeq_ω]
    rw [visitStepSize_def, visitStepSize_def]
    simp_rw [heq1]
  rw [hα_eq, qLearningLinearIter_discBasis_visitStepSize_eq_tabularQIter hBs hBu hBu_ne hA
    β θ₀ hProc uProc cProc t ω (eH h_q) (eU u)]
  have hs_fun : (fun k ω' ↦ quantizeIndex Bs hcovBs (hProc k ω')) = fun k ω' ↦ eH (hHat k ω') :=
    funext fun k ↦ funext (hs_eq k)
  have hu_fun : (fun k ω' ↦ quantizeIndex Bu hcovBu (uProc k ω')) = fun k ω' ↦ eU (uProc k ω') :=
    funext fun k ↦ funext (hu_eq k)
  simp_rw [hs_fun, hu_fun]
  have htr := tabularQIter_equiv_transport eH eU β
    (fun ω' i' j' ↦ (θ₀ ω').ofLp (finProdFinEquiv (i', j'))) hHat uProc cProc t ω (eH h_q) (eU u)
  simpa only [Equiv.symm_apply_apply, pomdpQIter_def, Q₀] using htr

end Quantization

/-! ### Section 4.5 (2): Assumption 9 and Theorem 4 Part 1 Convergence -/

section Assumption9AndPart1

/-- Assumption 9 (`\label{partial_q}`): uniform boundedness of stage costs, positive Harris
recurrence of the augmented finite-memory Markov chain $(H_t, X_t, U_t)$ under exploration
policy $\gamma_{\mathrm{exp}}$, and positive probability of visiting every quantized pair
$(h_q, u)$ infinitely often. Under finite-memory exploration, the state $\{X_t\}$ alone need not
be Markov, whereas $(H_t, X_t, U_t)$ with kernel `augFinMemKernel` is Markov. -/
structure IsPartialQAssump {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) (N : ℕ)
    (γExp : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γExp]
    (μ_init π_aug : Measure (FinMemHistory Y U N × X × U)) (M_c : ℝ) : Prop where
  /-- Uniform bound $|c(x, u)| \le M_c$ on stage costs. -/
  hc_bdd : ∀ x u, |P.c x u| ≤ M_c
  /-- Invariance of $\pi_{\mathrm{aug}}$ under `augFinMemKernel P N γExp`. -/
  hinv : (augFinMemKernel P N γExp).Invariant π_aug
  /-- Positive Harris recurrence of `augFinMemKernel P N γExp` wrt $\pi_{\mathrm{aug}}$. -/
  hharris : (augFinMemKernel P N γExp).IsHarrisRecurrent π_aug
  /-- Every quantized window-action pair $(h_q, u)$ is visited infinitely often with positive
  probability under `markovChainLaw μ_init (augFinMemKernel P N γExp)`. -/
  hio : ∀ (h_q : FinMemHistory (Fin M) U N) (u : U),
    0 < markovChainLaw μ_init (augFinMemKernel P N γExp)
      {ω | ∃ᶠ t in atTop, (quantizeFinMemHistory B hcov (ω t).1, (ω t).2.2) = (h_q, u)}

/-- Stationary joint distribution of $(q(H_{t+1}), q(H_t), U_t, C_t)$ induced by invariant
measure $\pi_{\mathrm{aug}}$ and `augFinMemKernel P N γExp`. -/
noncomputable def quantizedStatJointLaw {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) (N : ℕ) (γExp : Kernel (FinMemHistory Y U N) U)
    (π_aug : Measure (FinMemHistory Y U N × X × U)) :
    Measure (FinMemHistory (Fin M) U N × FinMemHistory (Fin M) U N × U × ℝ) :=
  let q := quantizeFinMemHistory B hcov (U := U) (N := N)
  (π_aug ⊗ₘ augFinMemKernel P N γExp).map
    fun p ↦ (q p.2.1, q p.1.1, p.1.2.2, P.c p.1.2.1 p.1.2.2)

theorem quantizedStatJointLaw_def {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) (N : ℕ) (γExp : Kernel (FinMemHistory Y U N) U)
    (π_aug : Measure (FinMemHistory Y U N × X × U)) :
    quantizedStatJointLaw P B hcov N γExp π_aug =
      let q := quantizeFinMemHistory B hcov (U := U) (N := N)
      (π_aug ⊗ₘ augFinMemKernel P N γExp).map
        fun p ↦ (q p.2.1, q p.1.1, p.1.2.2, P.c p.1.2.1 p.1.2.2) := by rfl

instance instIsFiniteMeasure_quantizedStatJointLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) {M : ℕ} (B : Fin M → Set Y)
    (hcov : (⋃ i, B i) = Set.univ) (N : ℕ) (γExp : Kernel (FinMemHistory Y U N) U)
    [IsMarkovKernel γExp] (π_aug : Measure (FinMemHistory Y U N × X × U))
    [IsFiniteMeasure π_aug] :
    IsFiniteMeasure (quantizedStatJointLaw P B hcov N γExp π_aug) := by
  rw [quantizedStatJointLaw_def]; infer_instance

theorem isProbabilityMeasure_quantizedStatJointLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) {M : ℕ} {B : Fin M → Set Y}
    (hB : IsMeasurablePartition B) (N : ℕ) (γExp : Kernel (FinMemHistory Y U N) U)
    [IsMarkovKernel γExp] (π_aug : Measure (FinMemHistory Y U N × X × U))
    [IsProbabilityMeasure π_aug] :
    IsProbabilityMeasure
      (quantizedStatJointLaw P B (isMeasurablePartition_iff.mp hB).2.2 N γExp π_aug) := by
  have hm : Measurable (fun p : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U) ↦
      (quantizeFinMemHistory B (isMeasurablePartition_iff.mp hB).2.2 p.2.1,
        quantizeFinMemHistory B (isMeasurablePartition_iff.mp hB).2.2 p.1.1, p.1.2.2,
        P.c p.1.2.1 p.1.2.2)) :=
    ((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (P.measurable_c.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  rw [quantizedStatJointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma shift_preimage_frequently {E : Type*} (A : Set E) :
    shift E ⁻¹' {ω : ℕ → E | ∃ᶠ t in atTop, ω t ∈ A} = {ω : ℕ → E | ∃ᶠ t in atTop, ω t ∈ A} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Filter.frequently_atTop, shift_apply]
  exact ⟨fun h m ↦ let ⟨n, _, hn⟩ := h m; ⟨n + 1, by omega, hn⟩,
    fun h m ↦ let ⟨n, _, hnA⟩ := h (m + 1);
      ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩⟩

private lemma pi_aug_pos_of_isPartialQAssump {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : POMDP X Y U} {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B) {N : ℕ}
    {γExp : Kernel (FinMemHistory Y U N) U} [IsMarkovKernel γExp]
    {μ_init π_aug : Measure (FinMemHistory Y U N × X × U)}
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure π_aug] {M_c : ℝ}
    (h_assump : IsPartialQAssump P B (isMeasurablePartition_iff.mp hB).2.2 N γExp
      μ_init π_aug M_c) (h_q : FinMemHistory (Fin M) U N) (u : U) :
    0 < π_aug {e |
      (quantizeFinMemHistory B (isMeasurablePartition_iff.mp hB).2.2 e.1, e.2.2) = (h_q, u)} := by
  let E := FinMemHistory Y U N × X × U
  let κ := augFinMemKernel P N γExp
  let q := quantizeFinMemHistory B (isMeasurablePartition_iff.mp hB).2.2 (U := U) (N := N)
  let A : Set E := {e | (q e.1, e.2.2) = (h_q, u)}
  have hA_meas : MeasurableSet A := (measurableSet_singleton (h_q, u)).preimage
    (((measurable_quantizeFinMemHistory hB).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  by_contra hle; rw [not_lt, nonpos_iff_eq_zero] at hle
  let S_io : Set (ℕ → E) := {ω | ∃ᶠ t in atTop, ω t ∈ A}
  have hS_io_meas : MeasurableSet S_io := by
    rw [show S_io = ⋂ m : ℕ, ⋃ n ≥ m, (fun ω : ℕ → E ↦ ω n) ⁻¹' A by
      ext ω; simp [S_io, Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA_meas.preimage (measurable_pi_apply n)
  have hS_not_meas : MeasurableSet S_ioᶜ := hS_io_meas.compl
  have hshift : shift E ⁻¹' S_ioᶜ = S_ioᶜ := by
    rw [Set.preimage_compl, shift_preimage_frequently]
  have hnull : markovChainLaw π_aug κ S_io = 0 := by
    refine le_antisymm ?_ bot_le
    calc markovChainLaw π_aug κ S_io
        ≤ markovChainLaw π_aug κ (⋃ n : ℕ, (fun ω : ℕ → E ↦ ω n) ⁻¹' A) :=
          measure_mono fun ω hω ↦ by
            obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hω 0
            exact Set.mem_iUnion.mpr ⟨n, hn⟩
      _ ≤ ∑' n : ℕ, markovChainLaw π_aug κ ((fun ω : ℕ → E ↦ ω n) ⁻¹' A) :=
          measure_iUnion_le _
      _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := tsum_congr fun n ↦ by
          rw [← Measure.map_apply (measurable_pi_apply n) hA_meas,
            Measure.markovChainLaw_map_eval, h_assump.hinv.pow_comp n, hle]
      _ = 0 := by simp
  have hpi1 : markovChainLaw π_aug κ S_ioᶜ = 1 :=
    (prob_compl_eq_one_iff hS_io_meas).mpr hnull
  have hmu1 : markovChainLaw μ_init κ S_ioᶜ = 1 :=
    h_assump.hharris.markovChainLaw_eq_one_of_shift_invariant hS_not_meas hshift hpi1 μ_init
  have hmu0 : markovChainLaw μ_init κ S_io = 0 :=
    (prob_compl_eq_one_iff hS_io_meas).mp hmu1
  exact (h_assump.hio h_q u).ne' hmu0

private lemma ae_tendsto_cesaro_pair_succ_markovChain {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {μ π : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hinv : κ.Invariant π)
    {F : E × E → ℝ} (hF_meas : Measurable F) {M_f : ℝ} (hF_bdd : ∀ p, |F p| ≤ M_f) :
    ∀ᵐ ω ∂(markovChainLaw μ κ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (ω t, ω (t + 1)))
        atTop (𝓝 (∫ p, F p ∂(π ⊗ₘ κ))) := by
  let Q := markovChainLaw μ κ
  let g : E → ℝ := fun e₀ ↦ ∫ e₁, F (e₀, e₁) ∂(κ e₀)
  have hg_sm : StronglyMeasurable (Function.uncurry fun e₀ e₁ ↦ F (e₀, e₁)) :=
    hF_meas.stronglyMeasurable
  have hg_meas : Measurable g := (hg_sm.integral_kernel_prod_right (κ := κ)).measurable
  have hg_bdd : ∀ e₀, |g e₀| ≤ M_f := fun e₀ ↦
    abs_integral_le_of_ae_le (ae_of_all _ fun e₁ ↦ hF_bdd (e₀, e₁))
  have hg_int : Integrable g π :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M_f (ae_of_all _ hg_bdd)
  have hF_int_cp : Integrable F (π ⊗ₘ κ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M_f (ae_of_all _ hF_bdd)
  have hint_eq : ∫ e₀, g e₀ ∂π = ∫ p, F p ∂(π ⊗ₘ κ) :=
    (Measure.integral_compProd hF_int_cp).symm
  have hcesaro_g := hharris.ae_tendsto_cesaro hinv hg_int μ
  let d : ℕ → (ℕ → E) → ℝ := fun t ω ↦ F (ω t, ω (t + 1)) - g (ω t)
  have hM0 : 0 ≤ max M_f 0 := le_max_right M_f 0
  have hd_bdd : ∀ t ω, |d t ω| ≤ 2 * max M_f 0 := fun t ω ↦ (abs_sub _ _).trans <| by
    linarith [(hF_bdd (ω t, ω (t + 1))).trans (le_max_left M_f 0),
      (hg_bdd (ω t)).trans (le_max_left M_f 0)]
  have hd_meas : ∀ t, StronglyMeasurable[Filtration.piLE (X := fun _ ↦ E) (t + 1)] (d t) :=
    fun t ↦ by
      have ht : Measurable[Filtration.piLE (X := fun _ ↦ E) (t + 1)] fun ω : ℕ → E ↦ ω t :=
        (Filtration.adapted_piLE (X := fun _ ↦ E) t).mono
          (Filtration.piLE.mono (Nat.le_succ t)) le_rfl
      have ht1 : Measurable[Filtration.piLE (X := fun _ ↦ E) (t + 1)] fun ω : ℕ → E ↦ ω (t + 1) :=
        Filtration.adapted_piLE (X := fun _ ↦ E) (t + 1)
      exact ((hF_meas.comp (ht.prodMk ht1)).sub (hg_meas.comp ht)).stronglyMeasurable
  have hd_L2 : ∀ t, MemLp (d t) 2 Q := fun t ↦
    MemLp.of_bound ((hd_meas t).mono (Filtration.piLE.le (t + 1))).aestronglyMeasurable
      (2 * max M_f 0) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t ω)
  have hd_md : IsMartingaleDifference d Filtration.piLE Q := isMartingaleDifference_iff.mpr <| by
    refine ⟨hd_meas, fun t ↦ (hd_L2 t).integrable one_le_two, fun t ↦ ?_⟩
    let Ψ : (ℕ → E) → ℝ := fun y ↦ F (y 0, y 1)
    have hΨ_meas : Measurable Ψ :=
      hF_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    have hΨ_int : Integrable Ψ (markovChainLaw ((κ ^ t : Kernel E E) ∘ₘ μ) κ) :=
      Integrable.of_bound hΨ_meas.aestronglyMeasurable M_f (ae_of_all _ fun y ↦ hF_bdd _)
    have hcond_F := Measure.condExp_shift_iterate_markovChainLaw μ κ t hΨ_int
    have hpair_eq : ∀ x : E, ∫ y, Ψ y ∂(markovChainLaw (Measure.dirac x) κ) = g x := fun x ↦ by
      have hpair : (markovChainLaw (Measure.dirac x) κ).map (fun y ↦ (y 0, y 1)) =
          (Measure.dirac x) ⊗ₘ κ := by
        rw [markovChainLaw_map_pair_succ, markovChainLaw_map_eval_zero]
      have hF_dirac : Integrable F ((Measure.dirac x) ⊗ₘ κ) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable M_f (ae_of_all _ hF_bdd)
      rw [show ∫ y, Ψ y ∂(markovChainLaw (Measure.dirac x) κ) =
          ∫ p, F p ∂((markovChainLaw (Measure.dirac x) κ).map (fun y ↦ (y 0, y 1))) from
          (integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
            hF_meas.aestronglyMeasurable).symm,
        hpair, Measure.integral_compProd hF_dirac,
        integral_dirac' _ x hg_meas.stronglyMeasurable]
    have ht_meas : Measurable[Filtration.piLE (X := fun _ ↦ E) t] fun ω : ℕ → E ↦ ω t :=
      Filtration.adapted_piLE t
    have hg_sm : StronglyMeasurable[Filtration.piLE (X := fun _ ↦ E) t] fun ω : ℕ → E ↦
        g (ω t) :=
      (hg_meas.comp ht_meas).stronglyMeasurable
    have hg_Q_int : Integrable (fun ω : ℕ → E ↦ g (ω t)) Q :=
      Integrable.of_bound (hg_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable M_f
        (ae_of_all _ fun ω ↦ hg_bdd (ω t))
    have hF_Q_int : Integrable (fun ω : ℕ → E ↦ F (ω t, ω (t + 1))) Q := by
      have hm : Measurable fun ω : ℕ → E ↦ F (ω t, ω (t + 1)) :=
        hF_meas.comp ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      exact Integrable.of_bound hm.aestronglyMeasurable M_f (ae_of_all _ fun ω ↦ hF_bdd _)
    have hcond_g := condExp_of_stronglyMeasurable (Filtration.piLE.le t) hg_sm hg_Q_int
    have hF_shift : (fun ω : ℕ → E ↦ Ψ ((shift E)^[t] ω)) = fun ω ↦ F (ω t, ω (t + 1)) := by
      ext ω; simp [Ψ, shift_iterate_apply, Nat.add_comm 1 t]
    rw [hF_shift] at hcond_F
    filter_upwards [condExp_sub hF_Q_int hg_Q_int (Filtration.piLE t), hcond_F] with ω hsub hF
    change Q[(fun ω' ↦ F (ω' t, ω' (t + 1))) - (fun ω' ↦ g (ω' t)) | Filtration.piLE t] ω = 0
    rw [hsub, Pi.sub_apply, hF, hpair_eq (ω t), congrFun hcond_g ω, sub_self]
  have hslln := hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2
    ⟨(2 * max M_f 0) ^ 2, fun t ↦
      (integral_mono ((hd_L2 t).integrable_norm_pow (by norm_num))
        (integrable_const ((2 * max M_f 0) ^ 2)) fun ω ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd t ω) 2).trans_eq
        (by simp)⟩
  filter_upwards [hcesaro_g, hslln] with ω hω_g hω_d
  have hrat : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℕ ↦ (1 : ℝ) + (T : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hT0]
  have hd_zero : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t ω) atTop (𝓝 0) := by
    have hmul := hrat.mul hω_d; rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT1 : ((T : ℝ) + 1) ≠ 0 := by positivity
    rw [martingaleSum_def, smul_eq_mul]
    field_simp [hT0, hT1]
  rw [← hint_eq]
  refine (hd_zero.add hω_g).congr (fun T ↦ ?_) |>.trans_eq (by rw [zero_add])
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by dsimp [d]; ring

/-- **Theorem 4, Part 1 (`linear_pomdp_arxiv.tex`, Section 4.5)**: under Assumption 9
(`IsPartialQAssump`), the discretized POMDP tabular Q-learning iterates `pomdpQIter` converge
almost surely to `optQValue` of the induced quantized stationary-regime MDP. -/
theorem pomdp_tabularQ_ae_tendsto {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [Fintype U] [DecidableEq U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M N : ℕ} [NeZero M] {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (γExp : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γExp]
    (μ_init π_aug : Measure (FinMemHistory Y U N × X × U))
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure π_aug] {M_c : ℝ}
    (h_assump : IsPartialQAssump P B (isMeasurablePartition_iff.mp hB).2.2 N γExp μ_init π_aug M_c)
    (Q₀ : (ℕ → FinMemHistory Y U N × X × U) → FinMemHistory (Fin M) U N → U → ℝ) :
    let hcov := (isMeasurablePartition_iff.mp hB).2.2
    let uProc : ℕ → (ℕ → FinMemHistory Y U N × X × U) → U := fun t ω ↦ (ω t).2.2
    let cProc : ℕ → (ℕ → FinMemHistory Y U N × X × U) → ℝ := fun t ω ↦ P.c (ω t).2.1 (ω t).2.2
    let π_stat' := (quantizedStatJointLaw P B hcov N γExp π_aug).map discJointSwap
    ∀ᵐ ω ∂(markovChainLaw μ_init (augFinMemKernel P N γExp)),
      ∀ (h_q : FinMemHistory (Fin M) U N) (u : U),
        Tendsto (fun t ↦ pomdpQIter B hcov P.β Q₀ (fun t ω ↦ (ω t).1) uProc cProc t ω h_q u)
          atTop (𝓝 (optQValue (statStageCost π_stat') (statTransKernel π_stat')
            P.hβ_nonneg P.hβ_lt_one h_q u)) := by
  intro hcov uProc cProc π_stat'
  let hHat : ℕ → (ℕ → FinMemHistory Y U N × X × U) → FinMemHistory (Fin M) U N :=
    fun t ω ↦ quantizeFinMemHistory B hcov (ω t).1
  have hprob_stat : IsProbabilityMeasure (quantizedStatJointLaw P B hcov N γExp π_aug) :=
    isProbabilityMeasure_quantizedStatJointLaw P hB N γExp π_aug
  have : IsProbabilityMeasure π_stat' :=
    (Measure.isProbabilityMeasure_map_iff measurable_discJointSwap.aemeasurable).mpr inferInstance
  let q := quantizeFinMemHistory B hcov (U := U) (N := N)
  let κ := augFinMemKernel P N γExp
  have hπ_pos : ∀ (h_q : FinMemHistory (Fin M) U N) (u : U),
      0 < (quantizedStatJointLaw P B hcov N γExp π_aug)
        (Set.univ ×ˢ ({h_q} : Set _) ×ˢ ({u} : Set U) ×ˢ Set.univ) := by
    intro h_q u
    have hpre : (fun p : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U) ↦
        (q p.2.1, q p.1.1, p.1.2.2, P.c p.1.2.1 p.1.2.2)) ⁻¹'
        (Set.univ ×ˢ ({h_q} : Set _) ×ˢ ({u} : Set U) ×ˢ Set.univ) =
        {e | (q e.1, e.2.2) = (h_q, u)} ×ˢ Set.univ := by
      ext ⟨e₀, e₁⟩; simp [Set.mem_prod, q]
    have hmap : Measurable (fun p : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U) ↦
        (q p.2.1, q p.1.1, p.1.2.2, P.c p.1.2.1 p.1.2.2)) :=
      ((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (P.measurable_c.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
    have hA_meas : MeasurableSet {e : FinMemHistory Y U N × X × U | (q e.1, e.2.2) = (h_q, u)} :=
      (measurableSet_singleton (h_q, u)).preimage
        (((measurable_quantizeFinMemHistory hB).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))
    rw [quantizedStatJointLaw_def, Measure.map_apply hmap (by measurability), hpre,
      Measure.compProd_apply_prod hA_meas MeasurableSet.univ]
    simp_rw [measure_univ, lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact pi_aug_pos_of_isPartialQAssump hB h_assump h_q u
  have hcesaro : ∀ f : FinMemHistory (Fin M) U N × FinMemHistory (Fin M) U N × U × ℝ → ℝ,
      Measurable f → (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
      ∀ᵐ ω ∂(markovChainLaw μ_init κ), Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        f (hHat (t + 1) ω, hHat t ω, uProc t ω, cProc t ω)) atTop
          (𝓝 (∫ z, f z ∂(quantizedStatJointLaw P B hcov N γExp π_aug))) := by
    intro f hf_meas ⟨M_f, hM_f⟩
    let Φ : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U) →
        FinMemHistory (Fin M) U N × FinMemHistory (Fin M) U N × U × ℝ :=
      fun p ↦ (q p.2.1, q p.1.1, p.1.2.2, P.c p.1.2.1 p.1.2.2)
    have hΦ_meas : Measurable Φ :=
      ((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_quantizeFinMemHistory hB).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (P.measurable_c.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
    have hint : ∫ z, f z ∂(quantizedStatJointLaw P B hcov N γExp π_aug) =
        ∫ p, (f ∘ Φ) p ∂(π_aug ⊗ₘ κ) := by
      rw [quantizedStatJointLaw_def]
      exact integral_map hΦ_meas.aemeasurable hf_meas.aestronglyMeasurable
    rw [hint]
    exact ae_tendsto_cesaro_pair_succ_markovChain κ h_assump.hharris h_assump.hinv
      (hf_meas.comp hΦ_meas) fun p ↦ hM_f (Φ p)
  exact tabularQIter_ae_tendsto P.hβ_nonneg P.hβ_lt_one Q₀ hHat uProc cProc
    (fun t ω ↦ h_assump.hc_bdd _ _) hπ_pos hcesaro

end Assumption9AndPart1

/-! ### Section 4.5 (3): Bin-Averaged Observation Channel and Total Variation Bound -/

section BinAveragedChannel

/-- On a compact pseudometric space, every pair of points in a set `s` has distance at most
`Metric.diam s` (and hence at most any upper bound `L` on `Metric.diam s`). -/
theorem dist_le_of_diam_le {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {s : Set Y} {L : ℝ} (hL : Metric.diam s ≤ L) {y y' : Y} (hy : y ∈ s) (hy' : y' ∈ s) :
    dist y y' ≤ L :=
  (Metric.dist_le_diam_of_mem
    (Bornology.IsBounded.subset isCompact_univ.isBounded (Set.subset_univ s)) hy hy').trans hL

/-- Bin-averaged observation density $\tilde{g}(x, y)$ replacing $g(x, \cdot)$ on each
positive-measure partition cell $B_i$ by its $\nu_Y$-average
$\nu_Y(B_i)^{-1} \int_{B_i} g(x, y')\,\nu_Y(dy')$. -/
noncomputable def binAvgDensity {X Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ) (ν_Y : Measure Y)
    (g : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  let i := quantizeIndex B hcov y
  if 0 < ν_Y (B i) then (∫ y' in B i, g x y' ∂ν_Y) / ν_Y.real (B i) else g x y

theorem binAvgDensity_def {X Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ) (ν_Y : Measure Y)
    (g : X → Y → ℝ) (x : X) (y : Y) :
    binAvgDensity B hcov ν_Y g x y =
      let i := quantizeIndex B hcov y
      if 0 < ν_Y (B i) then (∫ y' in B i, g x y' ∂ν_Y) / ν_Y.real (B i) else g x y := by rfl

private lemma binAvgDensity_eq_sum {X Y : Type*} [MeasurableSpace Y] {M : ℕ}
    {B : Fin M → Set Y} (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hcov : (⋃ i, B i) = Set.univ) (ν_Y : Measure Y) (g : X → Y → ℝ) (x : X) (y : Y) :
    binAvgDensity B hcov ν_Y g x y =
      ∑ i : Fin M, (B i).indicator
        (fun y' ↦ if 0 < ν_Y (B i) then (∫ z in B i, g x z ∂ν_Y) / ν_Y.real (B i) else g x y')
        y := by
  let i₀ := quantizeIndex B hcov y
  have hy₀ : y ∈ B i₀ := mem_quantizeIndex B hcov y
  rw [binAvgDensity_def, Finset.sum_eq_single i₀]
  · rw [Set.indicator_of_mem hy₀]
  · intro j _ hj
    have hnj : y ∉ B j := fun hmem ↦ (hdisj hj.symm).le_bot ⟨hy₀, hmem⟩
    rw [Set.indicator_of_notMem hnj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i₀))

private lemma measurable_binAvgDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry
      (binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g)) := by
  classical
  obtain ⟨hm, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  have hsum : Function.uncurry (binAvgDensity B hcov ν_Y g) = fun p : X × Y ↦
      ∑ i : Fin M, if p.2 ∈ B i then
        (if 0 < ν_Y (B i) then (∫ z in B i, g p.1 z ∂ν_Y) / ν_Y.real (B i) else g p.1 p.2)
      else 0 := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, binAvgDensity_eq_sum hdisj hcov]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_apply]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hint_m : Measurable fun x : X ↦ ∫ z in B i, g x z ∂ν_Y := by
    have : IsFiniteMeasure (ν_Y.restrict (B i)) := inferInstance
    let κ : Kernel X Y := Kernel.const X (ν_Y.restrict (B i))
    have hsm : StronglyMeasurable (Function.uncurry fun x y ↦ g x y) := hg_meas.stronglyMeasurable
    exact (hsm.integral_kernel_prod_right (κ := κ)).measurable
  refine Measurable.ite ((hm i).preimage measurable_snd) ?_ measurable_const
  by_cases hpos : 0 < ν_Y (B i)
  · simp only [hpos, ↓reduceIte]
    exact (hint_m.comp measurable_fst).div_const _
  · simp only [hpos, ↓reduceIte]; exact hg_meas

private lemma binAvgDensity_nonneg {X Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ) (ν_Y : Measure Y)
    {g : X → Y → ℝ} (hg_nn : ∀ x y, 0 ≤ g x y) (x : X) (y : Y) :
    0 ≤ binAvgDensity B hcov ν_Y g x y := by
  rw [binAvgDensity_def]; dsimp only
  split_ifs
  · exact div_nonneg (integral_nonneg fun z ↦ hg_nn x z) measureReal_nonneg
  · exact hg_nn x y

private lemma binAvgDensity_integrable {X Y : Type*} [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_int : ∀ x, Integrable (g x) ν_Y) (x : X) :
    Integrable (binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x) ν_Y := by
  obtain ⟨hm, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  have heq : binAvgDensity B hcov ν_Y g x = fun y ↦
      ∑ i : Fin M, (B i).indicator
        (fun y' ↦ if 0 < ν_Y (B i) then (∫ z in B i, g x z ∂ν_Y) / ν_Y.real (B i) else g x y')
        y :=
    funext fun y ↦ binAvgDensity_eq_sum hdisj hcov ν_Y g x y
  rw [heq]
  have hterm : ∀ i : Fin M, Integrable ((B i).indicator
      (fun y' ↦ if 0 < ν_Y (B i) then (∫ z in B i, g x z ∂ν_Y) / ν_Y.real (B i) else g x y'))
      ν_Y := fun i ↦ by
    by_cases hpos : 0 < ν_Y (B i)
    · simp only [hpos, ↓reduceIte]; exact (integrable_const _).indicator (hm i)
    · simp only [hpos, ↓reduceIte]; exact (hg_int x).indicator (hm i)
  refine Finset.induction_on (Finset.univ : Finset (Fin M)) (by simp)
    fun a s ha ih ↦ ((hterm a).add ih).congr
      (.of_forall fun y ↦ by dsimp only; rw [Finset.sum_insert ha, Pi.add_apply])

private lemma setIntegral_binAvgDensity {X Y : Type*} [MeasurableSpace Y] {M : ℕ}
    {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (x : X) (i : Fin M) :
    ∫ y in B i, binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x y ∂ν_Y =
      ∫ y in B i, g x y ∂ν_Y := by
  obtain ⟨_, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  by_cases hpos : 0 < ν_Y (B i)
  · have hcon : ∀ᵐ y ∂(ν_Y.restrict (B i)),
        binAvgDensity B hcov ν_Y g x y = (∫ z in B i, g x z ∂ν_Y) / ν_Y.real (B i) := by
      refine ae_restrict_of_forall_mem ((isMeasurablePartition_iff.mp hB).1 i) fun y hy ↦ ?_
      have hqi : quantizeIndex B hcov y = i := (quantizeIndex_eq_iff hdisj hcov).mpr hy
      rw [binAvgDensity_def]; dsimp only; rw [hqi]; exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    rw [integral_congr_ae hcon, setIntegral_const, smul_eq_mul]
    have hreal : ν_Y.real (B i) ≠ 0 :=
      (ENNReal.toReal_pos hpos.ne' (measure_ne_top ν_Y _)).ne'
    rw [mul_div_cancel₀ _ hreal]
  · have hzero : ν_Y (B i) = 0 := le_antisymm (not_lt.mp hpos) bot_le
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, integral_zero_measure]

private lemma integral_binAvgDensity {X Y : Type*} [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_int : ∀ x, Integrable (g x) ν_Y) (x : X) :
    ∫ y, binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x y ∂ν_Y =
      ∫ y, g x y ∂ν_Y := by
  obtain ⟨hm, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  have hint_gt := binAvgDensity_integrable hB ν_Y hg_int x
  have hpart : ∀ {f : Y → ℝ}, Integrable f ν_Y →
      ∫ y, f y ∂ν_Y = ∑ i : Fin M, ∫ y in B i, f y ∂ν_Y := fun {f} hf ↦ by
    rw [← setIntegral_univ, ← hcov, integral_iUnion hm hdisj hf.integrableOn, tsum_fintype]
  rw [hpart hint_gt, hpart (hg_int x)]
  exact Finset.sum_congr rfl fun i _ ↦ setIntegral_binAvgDensity hB ν_Y x i

/-- Bin-averaged observation Markov kernel $\widetilde{O}(dy \mid x) := \tilde{g}(x, y)\,
\nu_Y(dy)$ induced by measurable partition `B` and reference measure `ν_Y`. -/
noncomputable def binAvgObsKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (g : X → Y → ℝ) : Kernel X Y :=
  let : IsFiniteKernel (Kernel.const X ν_Y) :=
    ⟨⟨ν_Y Set.univ, measure_lt_top ν_Y _, fun _ ↦ le_rfl⟩⟩
  Kernel.withDensity (Kernel.const X ν_Y)
    (fun x y ↦ ENNReal.ofReal (binAvgDensity B hcov ν_Y g x y))

theorem binAvgObsKernel_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} (B : Fin M → Set Y) (hcov : (⋃ i, B i) = Set.univ)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] (g : X → Y → ℝ) :
    binAvgObsKernel B hcov ν_Y g =
      let : IsFiniteKernel (Kernel.const X ν_Y) :=
        ⟨⟨ν_Y Set.univ, measure_lt_top ν_Y _, fun _ ↦ le_rfl⟩⟩
      Kernel.withDensity (Kernel.const X ν_Y)
        (fun x y ↦ ENNReal.ofReal (binAvgDensity B hcov ν_Y g x y)) := by rfl

theorem binAvgObsKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (x : X) :
    binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x =
      ν_Y.withDensity (fun y ↦
        ENNReal.ofReal (binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x y)) := by
  have hm : Measurable (Function.uncurry fun x' y' ↦
      ENNReal.ofReal (binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x' y')) :=
    ENNReal.measurable_ofReal.comp (measurable_binAvgDensity hB ν_Y hg_meas)
  let : IsFiniteKernel (Kernel.const X ν_Y) :=
    ⟨⟨ν_Y Set.univ, measure_lt_top ν_Y _, fun _ ↦ le_rfl⟩⟩
  rw [binAvgObsKernel_def, Kernel.withDensity_apply _ hm, Kernel.const_apply]

theorem isMarkovKernel_binAvgObsKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hg_int1 : ∀ x, ∫ y, g x y ∂ν_Y = 1) (hg_int : ∀ x, Integrable (g x) ν_Y) :
    IsMarkovKernel (binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [binAvgObsKernel_apply hB ν_Y hg_meas x, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hm_gt : Measurable (binAvgDensity B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x) :=
    (measurable_binAvgDensity hB ν_Y hg_meas).comp measurable_prodMk_left
  have hint_gt := binAvgDensity_integrable hB ν_Y hg_int x
  rw [← ofReal_integral_eq_lintegral_ofReal hint_gt (ae_of_all _ fun y ↦
    binAvgDensity_nonneg _ _ ν_Y hg_nn x y),
    integral_binAvgDensity hB ν_Y hg_int x, hg_int1 x, ENNReal.ofReal_one]

theorem binAvgObsKernel_apply_bin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} {B : Fin M → Set Y} (hB : IsMeasurablePartition B)
    (ν_Y : Measure Y) [IsFiniteMeasure ν_Y] {g : X → Y → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y)
    (hg_int : ∀ x, Integrable (g x) ν_Y)
    {O : Kernel X Y} (hO_eq : ∀ x, O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y)))
    (x : X) (i : Fin M) :
    binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x (B i) = O x (B i) := by
  have hm := (isMeasurablePartition_iff.mp hB).1 i
  rw [binAvgObsKernel_apply hB ν_Y hg_meas x, hO_eq x, withDensity_apply _ hm,
    withDensity_apply _ hm]
  have hint_gt := (binAvgDensity_integrable hB ν_Y hg_int x).integrableOn (s := B i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_gt (ae_of_all _ fun y ↦
      binAvgDensity_nonneg _ _ ν_Y hg_nn x y),
    ← ofReal_integral_eq_lintegral_ofReal ((hg_int x).integrableOn (s := B i))
      (ae_of_all _ fun y ↦ hg_nn x y),
    setIntegral_binAvgDensity hB ν_Y x i]

/-- Sharp total-variation error bound between the observation kernel `P.O` with Lipschitz
density `g` (`|g x y - g x y'| ≤ α_Y * dist y y'`) and its bin-averaged channel
`binAvgObsKernel`: `tvDist (P.O x) (binAvgObsKernel ... x) ≤ α_Y * L_Y * ν_Y.real Set.univ`. -/
theorem tvDist_obsKernel_binAvgObsKernel_le {X Y U : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [MeasurableSpace U] {M : ℕ} {B : Fin M → Set Y}
    (hB : IsMeasurablePartition B) (ν_Y : Measure Y) [IsFiniteMeasure ν_Y]
    (P : POMDP X Y U) {g : X → Y → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ x y, 0 ≤ g x y)
    (hO_eq : ∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y)))
    {α_Y L_Y : ℝ} (hα_nn : 0 ≤ α_Y)
    (hg_lip : ∀ x y y', |g x y - g x y'| ≤ α_Y * dist y y')
    (hdiam : ∀ i, ∀ y ∈ B i, ∀ y' ∈ B i, dist y y' ≤ L_Y) (x : X) :
    tvDist (P.O x)
        (binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g x) ≤
      α_Y * L_Y * ν_Y.real Set.univ := by
  obtain ⟨hm, hdisj, hcov⟩ := isMeasurablePartition_iff.mp hB
  let g_tilde := binAvgDensity B hcov ν_Y g
  let O_tilde := binAvgObsKernel B hcov ν_Y g
  have hg_int : ∀ x', Integrable (g x') ν_Y := fun x' ↦
    TauCeti.Probability.integrable_of_eq_withDensity (hO_eq x')
      (hg_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hg_nn x'))
  have hg_int1 : ∀ x', ∫ y, g x' y ∂ν_Y = 1 := fun x' ↦ by
    have hreal : (P.O x').real Set.univ = 1 := probReal_univ
    rw [Measure.real, hO_eq x', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int x') (ae_of_all _ (hg_nn x')),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hg_nn x' y)] at hreal
    exact hreal
  have hM_O : IsMarkovKernel O_tilde :=
    isMarkovKernel_binAvgObsKernel hB ν_Y hg_meas hg_nn hg_int1 hg_int
  have hgt_int := binAvgDensity_integrable hB ν_Y hg_int x
  have hL_nn : 0 ≤ α_Y * L_Y := by
    by_cases hne : ∃ i, (B i).Nonempty
    · obtain ⟨i, y, hy⟩ := hne
      have h0 : 0 ≤ L_Y := (dist_nonneg : 0 ≤ dist y y).trans (hdiam i y hy y hy)
      exact mul_nonneg hα_nn h0
    · have hY_empty : IsEmpty Y := ⟨fun y ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ y)
        exact hne ⟨i, y, hi⟩⟩
      exfalso; have h1 := measure_univ (μ := P.O x)
      rw [Set.univ_eq_empty_iff.mpr hY_empty, measure_empty] at h1; exact zero_ne_one h1
  have hdiff_le : ∀ y : Y, 0 < ν_Y (B (quantizeIndex B hcov y)) →
      |g x y - g_tilde x y| ≤ α_Y * L_Y := fun y hpos ↦ by
    let i := quantizeIndex B hcov y
    have hyi : y ∈ B i := mem_quantizeIndex B hcov y
    have hreal_pos : 0 < ν_Y.real (B i) :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top ν_Y _)
    have hEq : g x y - g_tilde x y =
        (∫ z in B i, (g x y - g x z) ∂ν_Y) / ν_Y.real (B i) := by
      rw [integral_sub (integrable_const _) (hg_int x).integrableOn, setIntegral_const,
        smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hreal_pos.ne']
      simp [g_tilde, binAvgDensity_def, i, hpos]
    rw [hEq, abs_div, abs_of_pos hreal_pos, div_le_iff₀ hreal_pos]
    have hnorm := norm_setIntegral_le_of_norm_le_const (measure_lt_top ν_Y (B i))
      (fun z hz ↦ show ‖g x y - g x z‖ ≤ α_Y * L_Y by
        rw [Real.norm_eq_abs]
        exact (hg_lip x y z).trans (mul_le_mul_of_nonneg_left (hdiam i y hyi z hz) hα_nn))
    simpa [Real.norm_eq_abs] using hnorm
  have hae_diff : ∀ᵐ y ∂ν_Y, |g x y - g_tilde x y| ≤ α_Y * L_Y := by
    classical
    let S0 : Finset (Fin M) := Finset.univ.filter fun i ↦ ¬ 0 < ν_Y (B i)
    have hnull : ν_Y (⋃ i ∈ S0, B i) = 0 := by
      refine le_antisymm ((measure_biUnion_finset_le S0 B).trans ?_) bot_le
      exact (Finset.sum_eq_zero fun i hi ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) bot_le).le
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hnull
    rw [Set.mem_ofPred_eq, not_le] at hy
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpos ↦ ?_⟩)
      (mem_quantizeIndex B hcov y)
    exact absurd (hdiff_le y hpos) (not_le.mpr hy)
  have hint_abs : ∫ y, |g x y - g_tilde x y| ∂ν_Y ≤ α_Y * L_Y * ν_Y.real Set.univ := by
    have h1 := integral_mono_ae ((hg_int x).sub hgt_int).abs (integrable_const (α_Y * L_Y))
      hae_diff
    simpa [integral_const, smul_eq_mul, mul_comm] using h1
  have hetv : etvDist (P.O x) (O_tilde x) ≤
      2 * ENNReal.ofReal ((1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ)) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    have hO_A : P.O x A = ENNReal.ofReal (∫ y in A, g x y ∂ν_Y) := by
      rw [hO_eq x, withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal (hg_int x).integrableOn
          (ae_of_all _ fun y ↦ hg_nn x y)]
    have hOt_A : O_tilde x A = ENNReal.ofReal (∫ y in A, g_tilde x y ∂ν_Y) := by
      rw [show O_tilde = binAvgObsKernel B hcov ν_Y g from rfl,
        binAvgObsKernel_apply hB ν_Y hg_meas x, withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal hgt_int.integrableOn
          (ae_of_all _ fun y ↦ binAvgDensity_nonneg _ _ ν_Y hg_nn x y)]
    have hO_Ac : (P.O x).real A + (P.O x).real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
    have hOt_Ac : (O_tilde x).real A + (O_tilde x).real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
    have hbal : (P.O x).real A - (O_tilde x).real A =
        (O_tilde x).real Aᶜ - (P.O x).real Aᶜ := by linarith
    have hO_rA : (P.O x).real A = ∫ y in A, g x y ∂ν_Y := by
      rw [Measure.real, hO_A, ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hg_nn x y)]
    have hOt_rA : (O_tilde x).real A = ∫ y in A, g_tilde x y ∂ν_Y := by
      rw [Measure.real, hOt_A, ENNReal.toReal_ofReal
        (integral_nonneg fun y ↦ binAvgDensity_nonneg _ _ ν_Y hg_nn x y)]
    have hO_rAc : (P.O x).real Aᶜ = ∫ y in Aᶜ, g x y ∂ν_Y := by
      rw [Measure.real, hO_eq x, withDensity_apply _ hA.compl,
        ← ofReal_integral_eq_lintegral_ofReal (hg_int x).integrableOn
          (ae_of_all _ fun y ↦ hg_nn x y),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hg_nn x y)]
    have hOt_rAc : (O_tilde x).real Aᶜ = ∫ y in Aᶜ, g_tilde x y ∂ν_Y := by
      rw [Measure.real, show O_tilde = binAvgObsKernel B hcov ν_Y g from rfl,
        binAvgObsKernel_apply hB ν_Y hg_meas x, withDensity_apply _ hA.compl,
        ← ofReal_integral_eq_lintegral_ofReal hgt_int.integrableOn
          (ae_of_all _ fun y ↦ binAvgDensity_nonneg _ _ ν_Y hg_nn x y),
        ENNReal.toReal_ofReal
          (integral_nonneg fun y ↦ binAvgDensity_nonneg _ _ ν_Y hg_nn x y)]
    have hle_A : (P.O x).real A - (O_tilde x).real A ≤
        ∫ y in A, |g x y - g_tilde x y| ∂ν_Y := by
      rw [hO_rA, hOt_rA, ← integral_sub (hg_int x).integrableOn hgt_int.integrableOn]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    have hle_Ac : (O_tilde x).real Aᶜ - (P.O x).real Aᶜ ≤
        ∫ y in Aᶜ, |g x y - g_tilde x y| ∂ν_Y := by
      rw [hOt_rAc, hO_rAc, ← integral_sub hgt_int.integrableOn (hg_int x).integrableOn]
      refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_)
      exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
    have hsplit : ∫ y in A, |g x y - g_tilde x y| ∂ν_Y +
        ∫ y in Aᶜ, |g x y - g_tilde x y| ∂ν_Y = ∫ y, |g x y - g_tilde x y| ∂ν_Y := by
      simpa only [abs_sub_comm, Pi.sub_apply] using
        integral_add_compl hA ((hg_int x).sub hgt_int).abs
    have hle_half : (P.O x).real A - (O_tilde x).real A ≤
        (1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ) := by linarith
    have hle_real : (P.O x).real A ≤
        (O_tilde x).real A + (1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ) := by linarith
    calc P.O x A = ENNReal.ofReal ((P.O x).real A) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((O_tilde x).real A + (1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ)) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal ((O_tilde x).real A) +
            ENNReal.ofReal ((1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ)) :=
          ENNReal.ofReal_add measureReal_nonneg (by positivity)
      _ = O_tilde x A + ENNReal.ofReal ((1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ)) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2_eq : 2 * ENNReal.ofReal ((1 / 2) * (α_Y * L_Y * ν_Y.real Set.univ)) =
      ENNReal.ofReal (α_Y * L_Y * ν_Y.real Set.univ) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h2_eq] at hetv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hL_nn measureReal_nonneg))

end BinAveragedChannel

end Papers.arxiv_2601_00151
