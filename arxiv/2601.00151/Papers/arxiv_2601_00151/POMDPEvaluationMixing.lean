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

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Papers.arxiv_2601_00151.POMDPFilterStability
public import Papers.arxiv_2601_00151.PolicyEvaluation
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.PseudoMinorization
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2601_00151.StochasticApproxMatrix
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Finite-Memory POMDP Mixing, Minorization, and TD(0) Convergence (Section 4.4)

Formalizes the ergodic and TD(0) convergence components of Section 4.4 of `arXiv:2601.00151v1`
under standard Lean axioms:
1. **Doeblin–Poisson ergodicity bridge** (`isPoissonErgodic_of_pow_isDoeblinMinorized`,
   `isStationaryPolicyConsistent_augFinMem`): multi-step Doeblin minorization of
   `augFinMemKernel P N γN` implies discrete Poisson-equation solvability, almost-sure Cesàro
   averaging, uniform $L^2$ Gordin bounds, and stationary consistency of `augFinMemStatZLaw`.
2. **Assumption 7 & Lemma 6** (`IsMinorizedPOMDPPolicy`, `isDoeblinMinorized_augFinMemKernel_pow`,
   `lemma6_isPoissonErgodic_of_minor`): state-transition and policy minorization implies
   $(N + 1)$-step global Doeblin minorization of `augFinMemKernel P N γN` with weight
   $\varepsilon_x \varepsilon_u^{N+1}$ for arbitrary $N \in \mathbb{N}$ (fixing the residual
   $y_1$ lag in the paper's $N = 2$ sketch), yielding exponential TV mixing and
   `IsPoissonErgodic`.
3. **Remark 4** (`perturbedFinMemPolicy`): convex policy perturbation preserves Markovity and
   minorization.
4. **Corollary 1** (`pomdp_tdZero_ae_tendsto`, `pomdp_tdZero_ae_tendsto_of_minor`): almost-sure
   TD(0) convergence for finite-memory POMDP policy evaluation.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.4
  (`\label{fin_mem_pol}`, `\label{minor}`).
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. Augmented Joint Process, Stationary Consistency, and Doeblin–Poisson Bridge -/

section DoeblinPoissonBridge

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- Pair-to-joint transition projection mapping `((h, x, u), (h', x', u'))` to
`(h', h, P.c x u, u)`. -/
def augFinMemPairMap {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (q : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U)) :
    FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U :=
  (q.2.1, q.1.1, P.c q.1.2.1 q.1.2.2, q.1.2.2)

@[simp]
theorem augFinMemPairMap_apply {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (q : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X × U)) :
    augFinMemPairMap P N q = (q.2.1, q.1.1, P.c q.1.2.1 q.1.2.2, q.1.2.2) := by rfl

theorem measurable_augFinMemPairMap {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) :
    Measurable (augFinMemPairMap P N) :=
  (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp measurable_fst).prodMk
      ((P.measurable_c.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))

/-- Canonical joint process `(H_{t+1}, H_t, P.c X_t U_t, U_t)` on augmented paths
`ℕ → FinMemHistory Y U N × X × U`. -/
def augFinMemJointProcess {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {N : ℕ} (P : POMDP X Y U) :
    ℕ → (ℕ → FinMemHistory Y U N × X × U) →
      FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U :=
  jointProcess (fun t ω ↦ (ω t).1) (fun t ω ↦ P.c (ω t).2.1 (ω t).2.2) (fun t ω ↦ (ω t).2.2)

@[simp]
theorem augFinMemJointProcess_apply {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {N : ℕ} (P : POMDP X Y U) (t : ℕ)
    (ω : ℕ → FinMemHistory Y U N × X × U) :
    augFinMemJointProcess P t ω =
      ((ω (t + 1)).1, (ω t).1, P.c (ω t).2.1 (ω t).2.2, (ω t).2.2) := by
  simp [augFinMemJointProcess, jointProcess_apply]

/-- Stationary joint distribution `π_Z` of `(H_{t+1}, H_t, c(X_t, U_t), U_t)` induced by an
invariant distribution `π_aug` of `augFinMemKernel P N γN`. -/
noncomputable def augFinMemStatZLaw {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U)
    (π_aug : Measure (FinMemHistory Y U N × X × U)) :
    Measure (FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U) :=
  (π_aug ⊗ₘ augFinMemKernel P N γN).map (augFinMemPairMap P N)

theorem augFinMemStatZLaw_def {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U)
    (π_aug : Measure (FinMemHistory Y U N × X × U)) :
    augFinMemStatZLaw P N γN π_aug =
      (π_aug ⊗ₘ augFinMemKernel P N γN).map (augFinMemPairMap P N) := by rfl

instance instIsProbabilityMeasure_augFinMemStatZLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    (π_aug : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure π_aug] :
    IsProbabilityMeasure (augFinMemStatZLaw P N γN π_aug) := by
  rw [augFinMemStatZLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_augFinMemPairMap P N).aemeasurable).mpr
    inferInstance

theorem statStateMarginal_augFinMemStatZLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    (π_aug : Measure (FinMemHistory Y U N × X × U)) [IsFiniteMeasure π_aug] :
    statStateMarginal (augFinMemStatZLaw P N γN π_aug) = π_aug.map Prod.fst := by
  rw [statStateMarginal_def, augFinMemStatZLaw_def,
    Measure.map_map (by fun_prop) (measurable_augFinMemPairMap P N)]
  change ((π_aug ⊗ₘ augFinMemKernel P N γN).map (Prod.fst ∘ Prod.fst)) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  change (Measure.fst (π_aug ⊗ₘ augFinMemKernel P N γN)).map Prod.fst = _
  rw [Measure.fst_compProd]

theorem statStateActionMarginal_augFinMemStatZLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    (π_aug : Measure (FinMemHistory Y U N × X × U)) [IsFiniteMeasure π_aug] :
    statStateActionMarginal (augFinMemStatZLaw P N γN π_aug) =
      π_aug.map (fun e ↦ (e.1, e.2.2)) := by
  rw [statStateActionMarginal_def, augFinMemStatZLaw_def,
    Measure.map_map (by fun_prop) (measurable_augFinMemPairMap P N)]
  have hm : Measurable (fun e : FinMemHistory Y U N × X × U ↦ (e.1, e.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  change ((π_aug ⊗ₘ augFinMemKernel P N γN).map ((fun e ↦ (e.1, e.2.2)) ∘ Prod.fst)) = _
  rw [← Measure.map_map hm measurable_fst]
  change (Measure.fst (π_aug ⊗ₘ augFinMemKernel P N γN)).map (fun e ↦ (e.1, e.2.2)) = _
  rw [Measure.fst_compProd]

theorem ae_abs_cost_le_augFinMemStatZLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) (π_aug : Measure (FinMemHistory Y U N × X × U))
    {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M) :
    ∀ᵐ z ∂(augFinMemStatZLaw P N γN π_aug), |z.2.2.1| ≤ M := by
  rw [augFinMemStatZLaw_def]
  have hs : MeasurableSet {z : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U |
      |z.2.2.1| ≤ M} :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
  rw [ae_map_iff (measurable_augFinMemPairMap P N).aemeasurable hs]
  exact ae_of_all _ fun q ↦ hM q.1.2.1 q.1.2.2

/-- Direct kernel marginalization proving `IsStationaryPolicyConsistent` for `augFinMemStatZLaw`. -/
theorem isStationaryPolicyConsistent_augFinMem {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {π_aug : Measure (FinMemHistory Y U N × X × U)} [IsProbabilityMeasure π_aug]
    (hinv : (augFinMemKernel P N γN).Invariant π_aug) :
    IsStationaryPolicyConsistent (augFinMemStatZLaw P N γN π_aug) γN := by
  let κ := augFinMemKernel P N γN
  let π_Z := augFinMemStatZLaw P N γN π_aug
  let projHU : FinMemHistory Y U N × X × U → FinMemHistory Y U N × U := fun e ↦ (e.1, e.2.2)
  have hprojHU : Measurable projHU := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hS := statStateMarginal_augFinMemStatZLaw P N γN π_aug
  have hSA := statStateActionMarginal_augFinMemStatZLaw P N γN π_aug
  have hS_next : statNextStateMarginal π_Z = statStateMarginal π_Z := by
    dsimp only [π_Z]
    rw [statNextStateMarginal_def, augFinMemStatZLaw_def,
      Measure.map_map measurable_fst (measurable_augFinMemPairMap P N)]
    change ((π_aug ⊗ₘ κ).map (Prod.fst ∘ Prod.snd)) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    change (Measure.snd (π_aug ⊗ₘ κ)).map Prod.fst = _
    rw [Measure.snd_compProd, hinv.def, ← hS, augFinMemStatZLaw_def]
  have hker_hu : ∀ e : FinMemHistory Y U N × X × U,
      (κ e).map projHU = ((κ e).map Prod.fst) ⊗ₘ γN := fun e ↦ by
    let nextHXY : Kernel (FinMemHistory Y U N × X × U) (FinMemHistory Y U N × X) :=
      ((Kernel.id ×ₖ (stateObsStepKernel P).comap
        (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
        fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))
    have hm_n : Measurable fun q : (FinMemHistory Y U N × X × U) × (X × Y) ↦
        (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1) :=
      (measurable_shiftHistory.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd)))).prodMk (measurable_fst.comp measurable_snd)
    have : IsMarkovKernel nextHXY := Kernel.IsMarkovKernel.map _ hm_n
    have hm_p : Measurable fun q : (FinMemHistory Y U N × X) × U ↦ (q.1.1, (q.1.2, q.2)) := by
      fun_prop
    have hκ_eq : κ e = ((nextHXY e) ⊗ₘ (γN.comap Prod.fst measurable_fst)).map
        fun q ↦ (q.1.1, (q.1.2, q.2)) := by
      dsimp only [κ]
      ext A hA
      rw [augFinMemKernel_def, Kernel.map_apply _ hm_p, Measure.map_apply hm_p hA,
        Measure.map_apply hm_p hA, Kernel.compProd_apply (hm_p hA),
        Measure.compProd_apply (hm_p hA)]
      refine lintegral_congr_ae (.of_forall fun hx ↦ ?_)
      dsimp only; rw [Kernel.comap_apply]; rfl
    have hfst : (κ e).map Prod.fst = (nextHXY e).map Prod.fst := by
      rw [hκ_eq, Measure.map_map measurable_fst hm_p]
      change ((nextHXY e ⊗ₘ γN.comap Prod.fst measurable_fst).map (Prod.fst ∘ Prod.fst)) = _
      rw [← Measure.map_map measurable_fst measurable_fst]
      change (Measure.fst (nextHXY e ⊗ₘ γN.comap Prod.fst measurable_fst)).map Prod.fst = _
      rw [Measure.fst_compProd]
    rw [hfst, hκ_eq, Measure.map_map hprojHU hm_p]
    ext B hB
    rw [Measure.map_apply (hprojHU.comp hm_p) hB, Measure.compProd_apply ((hprojHU.comp hm_p) hB),
      Measure.compProd_apply hB, lintegral_map (Kernel.measurable_kernel_prodMk_left hB)
      measurable_fst]
    refine lintegral_congr_ae (.of_forall fun hx ↦ ?_)
    dsimp only; rw [Kernel.comap_apply]; rfl
  refine isStationaryPolicyConsistent_iff.mpr ⟨?_, hS_next⟩
  rw [hSA, hS]
  ext B hB
  have h1 : (π_aug.map projHU) B = ((κ ∘ₘ π_aug).map projHU) B := by rw [hinv.def]
  have h2 : ((π_aug.map Prod.fst) ⊗ₘ γN) B = (((κ ∘ₘ π_aug).map Prod.fst) ⊗ₘ γN) B := by
    rw [hinv.def]
  have hm_kB : Measurable fun e : FinMemHistory Y U N × X × U ↦ γN e.1 (Prod.mk e.1 ⁻¹' B) :=
    (Kernel.measurable_kernel_prodMk_left hB).comp measurable_fst
  rw [h1, h2, Measure.map_apply hprojHU hB, Measure.bind_apply (hprojHU hB) κ.aemeasurable,
    Measure.compProd_apply hB, lintegral_map (Kernel.measurable_kernel_prodMk_left hB)
    measurable_fst]
  dsimp only [κ]
  rw [Measure.lintegral_bind (augFinMemKernel P N γN).aemeasurable hm_kB.aemeasurable]
  refine lintegral_congr_ae (.of_forall fun e ↦ ?_)
  dsimp only
  change _ = ∫⁻ e', γN e'.1 (Prod.mk e'.1 ⁻¹' B) ∂(κ e)
  rw [← Measure.map_apply hprojHU hB, hker_hu e, Measure.compProd_apply hB,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) measurable_fst]

private lemma abs_integral_sub_tvDist {E : Type*} [MeasurableSpace E] {α β : Measure E}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |(∫ x, f x ∂α) - ∫ x, f x ∂β| ≤ C * tvDist α β := by
  have : IsFiniteMeasure (α ⊓ β) := isFiniteMeasure_of_le α inf_le_left
  have hbd : ∀ (m : Measure E) [IsFiniteMeasure m], |∫ x, f x ∂m| ≤ C * m.real Set.univ :=
    fun m _ ↦ by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := m) (f := f)
        (C := C) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hdec : ∀ {a b : Measure E} [IsFiniteMeasure a] [IsFiniteMeasure b], b ≤ a →
      ∫ x, f x ∂a = (∫ x, f x ∂(a - b)) + ∫ x, f x ∂b := fun {a b} _ _ hle ↦ by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (int_abs hf hC) (int_abs hf hC)
  rw [hdec (inf_le_left (a := α) (b := β)), hdec (inf_le_right (a := α) (b := β)),
    add_sub_add_right_eq_sub, tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hbd _) (hbd _))

private lemma exists_exp_tvDist_pow_apply_invariant_le {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π : Measure E}
    [IsProbabilityMeasure π] (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀)
    (hε : 0 < ε) (hπ : κ.Invariant π) :
    ∃ β₀ > 0, ∃ β₁ > 0, ∀ (n : ℕ) (x : E),
      tvDist ((κ ^ n) x) π ≤ β₀ * Real.exp (-β₁ * n) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure π
  have hcomp : ∃ β₀ > 0, ∃ β₁ > 0, ∀ (n : ℕ) (μ₀ : Measure E) [IsProbabilityMeasure μ₀],
      tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ β₀ * Real.exp (-β₁ * n) := by
    rcases eq_or_lt_of_le hD.eps_le_one with rfl | hε_lt
    · refine ⟨2 * Real.exp (n₀ : ℝ), by positivity, 1, zero_lt_one, fun n μ₀ _ ↦ ?_⟩
      have htv := hD.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := μ₀) hπ n
      rw [sub_self] at htv
      by_cases hn : n₀ ≤ n
      · rw [zero_pow (Nat.div_pos hn hn₀).ne'] at htv
        exact (show tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ 0 by linarith).trans (by positivity)
      · have hlt : (n : ℝ) < (n₀ : ℝ) := by exact_mod_cast not_le.mp hn
        rw [Nat.div_eq_of_lt (not_le.mp hn), pow_zero] at htv
        have hexp : (1 : ℝ) ≤ Real.exp (n₀ : ℝ) * Real.exp (-1 * (n : ℝ)) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith
    · have hr_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
      have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg hr_pos (sub_lt_self 1 hε)
      have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
      refine ⟨2 / (1 - ε), by positivity, -Real.log (1 - ε) / (n₀ : ℝ),
        div_pos (neg_pos.mpr hlog_neg) hn₀_pos, fun n μ₀ _ ↦ ?_⟩
      have htv := hD.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := μ₀) hπ n
      have hdiv_ge : (n : ℝ) / (n₀ : ℝ) - 1 ≤ (n / n₀ : ℕ) := by
        have hreal : (n : ℝ) < (n₀ : ℝ) * ((n / n₀ : ℕ) + 1) := by
          exact_mod_cast (show n < n₀ * (n / n₀ + 1) by
            have := Nat.mod_lt n hn₀; have := Nat.div_add_mod n n₀; linarith)
        rw [sub_le_iff_le_add, div_le_iff₀ hn₀_pos]; linarith
      have hexp_le : (1 - ε) ^ (n / n₀) ≤
          (1 - ε)⁻¹ * Real.exp (-(-Real.log (1 - ε) / n₀) * n) := by
        rw [← Real.rpow_natCast (1 - ε) (n / n₀), Real.rpow_def_of_pos hr_pos,
          show (1 - ε)⁻¹ = Real.exp (-Real.log (1 - ε)) by rw [Real.exp_neg, Real.exp_log hr_pos],
          ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonpos_left hdiv_ge hlog_neg.le
        nlinarith [show -Real.log (1 - ε) + -(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ) =
          Real.log (1 - ε) * ((n : ℝ) / (n₀ : ℝ) - 1) by ring]
      calc tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ 2 * (1 - ε) ^ (n / n₀) := by linarith
        _ ≤ 2 * ((1 - ε)⁻¹ * Real.exp (-(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le zero_le_two
        _ = 2 / (1 - ε) * Real.exp (-(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ)) := by ring
  obtain ⟨β₀, hβ₀, β₁, hβ₁, hbound⟩ := hcomp
  exact ⟨β₀, hβ₀, β₁, hβ₁, fun n x ↦ by
    simpa only [Measure.dirac_bind (κ ^ n).measurable] using hbound n (Measure.dirac x)⟩

private lemma exists_poisson_solution_of_pow_doeblin {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π : Measure E}
    [IsProbabilityMeasure π] (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀)
    (hε : 0 < ε) (hπ : κ.Invariant π) {F : E → ℝ} {M : ℝ} (hF_m : Measurable F)
    (hF_bdd : ∀ e, |F e| ≤ M) :
    ∃ g_P : E → ℝ, Measurable g_P ∧ (∃ B ≥ 0, ∀ e, |g_P e| ≤ B) ∧
      ∀ e, g_P e - ∫ e', g_P e' ∂(κ e) = F e - ∫ y, F y ∂π := by
  obtain ⟨β₀, hβ₀, β₁, hβ₁, htv⟩ :=
    exists_exp_tvDist_pow_apply_invariant_le hD hn₀ hε hπ
  let C : ℝ := max M 0 * β₀
  let r : ℝ := Real.exp (-β₁)
  have hC0 : 0 ≤ C := by positivity
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₁)
  let F₀ : E → ℝ := fun y ↦ F y - ∫ z, F z ∂π
  have hF₀_m : Measurable F₀ := hF_m.sub measurable_const
  have hF₀_bdd : ∀ y, |F₀ y| ≤ max M 0 + |∫ z, F z ∂π| := fun y ↦
    (abs_sub _ _).trans (add_le_add ((hF_bdd y).trans (le_max_left M 0)) le_rfl)
  let u : ℕ → E → ℝ := fun n e ↦ ∫ y, F₀ y ∂((κ ^ n) e)
  have hu_m : ∀ n, Measurable (u n) := fun n ↦
    hF₀_m.stronglyMeasurable.integral_kernel.measurable
  have hu_bdd : ∀ n e, |u n e| ≤ C * r ^ n := fun n e ↦ by
    have hsub : u n e = ∫ y, F y ∂((κ ^ n) e) - ∫ z, F z ∂π := by
      dsimp only [u, F₀]
      rw [integral_sub (int_abs hF_m hF_bdd) (integrable_const _)]
      simp [probReal_univ]
    rw [hsub, show r ^ n = Real.exp (-β₁ * n) by rw [← Real.exp_nat_mul]; ring_nf]
    exact (abs_integral_sub_tvDist hF_m fun y ↦ (hF_bdd y).trans (le_max_left M 0)).trans
      (by simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left (htv n e) (le_max_right M 0))
  have hu_sum : ∀ e, Summable fun n : ℕ ↦ u n e := fun e ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
      fun n ↦ by simpa only [Real.norm_eq_abs] using hu_bdd n e
  let g_P : E → ℝ := fun e ↦ ∑' n : ℕ, u n e
  have hg_m : Measurable g_P :=
    measurable_of_tendsto_metrizable (f := fun N e ↦ ∑ n ∈ Finset.range N, u n e)
      (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hu_m n)
      (tendsto_pi_nhds.mpr fun e ↦ (hu_sum e).hasSum.tendsto_sum_nat)
  have hg_bdd : ∀ e, |g_P e| ≤ C / (1 - r) := fun e ↦ by
    have hn := (hu_sum e).norm
    calc |g_P e| = ‖∑' n : ℕ, u n e‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∑' n : ℕ, ‖u n e‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n : ℕ, C * r ^ n := hn.tsum_le_tsum
          (fun n ↦ by simpa only [Real.norm_eq_abs] using hu_bdd n e)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
      _ = C / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  refine ⟨g_P, hg_m, ⟨C / (1 - r), div_nonneg hC0 (sub_pos.mpr hr1).le, hg_bdd⟩, fun e ↦ ?_⟩
  have hint_n (n : ℕ) : Integrable (u n) (κ e) := int_abs (hu_m n) (hu_bdd n)
  have hsum_int : Summable fun n : ℕ ↦ ∫ e', ‖u n e'‖ ∂(κ e) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (integral_mono (hint_n n).norm (integrable_const _) fun e' ↦ by
        simpa only [Real.norm_eq_abs] using hu_bdd n e').trans_eq (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  have hPg : ∫ e', g_P e' ∂(κ e) = ∑' n : ℕ, u (n + 1) e := by
    have hints : ∫ e', g_P e' ∂(κ e) = ∑' n : ℕ, ∫ e', u n e' ∂(κ e) :=
      integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) (by
        simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_n _)]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          hsum_int]
        exact ENNReal.ofReal_ne_top)
    rw [hints]
    refine tsum_congr fun n ↦ ?_
    have hcomp : u (n + 1) e = ∫ e', u n e' ∂(κ e) := by
      dsimp only [u]
      rw [show (κ ^ (n + 1) : Kernel E E) = (κ ^ n) ∘ₖ κ by rw [Kernel.pow_add, pow_one]]
      exact Kernel.integral_comp (int_abs hF₀_m hF₀_bdd)
    exact hcomp.symm
  have hu0 : u 0 e = F₀ e := by
    dsimp only [u]
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac' F₀ e hF₀_m.stronglyMeasurable]
  rw [show g_P e = ∑' n : ℕ, u n e from rfl, (hu_sum e).tsum_eq_zero_add, hPg, hu0]
  dsimp only [F₀]; ring

private lemma ae_cesaro_augFinMem_of_pow_doeblin {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {n₀ : ℕ} {ε : ℝ} {ν π_aug : Measure (FinMemHistory Y U N × X × U)}
    [IsProbabilityMeasure π_aug] (hinv : (augFinMemKernel P N γN).Invariant π_aug)
    (hD : IsDoeblinMinorized ((augFinMemKernel P N γN) ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε)
    (μ₀ : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure μ₀]
    (f : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → ℝ) (hf : Measurable f)
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ∀ᵐ ω ∂(markovChainLaw μ₀ (augFinMemKernel P N γN)),
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        f (augFinMemJointProcess P (t + 1) ω))
        atTop (𝓝 (∫ z, f z ∂(augFinMemStatZLaw P N γN π_aug))) := by
  let E := FinMemHistory Y U N × X × U
  let κ := augFinMemKernel P N γN
  let P_mc := markovChainLaw μ₀ κ
  let π_Z := augFinMemStatZLaw P N γN π_aug
  let zMap := augFinMemPairMap P N
  let F_z : E × E → ℝ := fun q ↦ f (zMap q)
  have hFz_m : Measurable F_z := hf.comp (measurable_augFinMemPairMap P N)
  let F : E → ℝ := fun e ↦ ∫ e', F_z (e, e') ∂(κ e)
  have hF_m : Measurable F :=
    (hFz_m.stronglyMeasurable.integral_kernel_prod_right
      (f := fun e e' ↦ F_z (e, e')) (κ := κ)).measurable
  have hF_bdd : ∀ e, |F e| ≤ M := fun e ↦ abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hM _)
  have hF_int : ∫ e, F e ∂π_aug = ∫ z, f z ∂π_Z := by
    dsimp only [π_Z]; rw [augFinMemStatZLaw_def,
      integral_map (measurable_augFinMemPairMap P N).aemeasurable hf.aestronglyMeasurable]
    exact (Measure.integral_compProd (int_abs hFz_m (fun _ ↦ hM _))).symm
  obtain ⟨g_P, hgP_m, ⟨B, hB_nn, hgP_bdd⟩, hgP_eq⟩ :=
    exists_poisson_solution_of_pow_doeblin hD hn₀ hε hinv hF_m hF_bdd
  let Kg_P : E → ℝ := fun e ↦ ∫ e', g_P e' ∂(κ e)
  have hKgP_m : Measurable Kg_P := hgP_m.stronglyMeasurable.integral_kernel.measurable
  have hKgP_bdd : ∀ e, |Kg_P e| ≤ B := fun e ↦
    abs_integral_le_of_ae_le (ae_of_all _ hgP_bdd)
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) :=
    { seq := fun t ↦ Filtration.piLE (t + 1)
      mono' := fun _ _ hij ↦ Filtration.piLE.mono (Nat.add_le_add_right hij 1)
      le' := fun t ↦ Filtration.piLE.le (t + 1) }
  let d : ℕ → (ℕ → E) → ℝ := fun t ω ↦
    f (augFinMemJointProcess P (t + 1) ω) - F (ω (t + 1)) + g_P (ω (t + 2)) - Kg_P (ω (t + 1))
  let C : ℝ := 2 * M + 2 * B
  have hd_bdd : ∀ t ω, |d t ω| ≤ C := fun t ω ↦ by
    have h1 : |f (augFinMemJointProcess P (t + 1) ω) - F (ω (t + 1))| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM (augFinMemJointProcess P (t + 1) ω), hF_bdd (ω (t + 1))])
    have h2 : |g_P (ω (t + 2)) - Kg_P (ω (t + 1))| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hgP_bdd (ω (t + 2)), hKgP_bdd (ω (t + 1))])
    calc |d t ω|
        = |(f (augFinMemJointProcess P (t + 1) ω) - F (ω (t + 1))) +
            (g_P (ω (t + 2)) - Kg_P (ω (t + 1)))| := by dsimp [d]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hd_sm : ∀ t, StronglyMeasurable[𝒢 (t + 1)] (d t) := fun t ↦ by
    have h1 : Measurable[Filtration.piLE (t + 2)] (fun ω : ℕ → E ↦ ω (t + 1)) :=
      (Filtration.adapted_piLE (X := fun _ ↦ E) (t + 1)).mono
        (Filtration.piLE.mono (Nat.le_succ (t + 1))) le_rfl
    have h2 : Measurable[Filtration.piLE (t + 2)] (fun ω : ℕ → E ↦ ω (t + 2)) :=
      Filtration.adapted_piLE (X := fun _ ↦ E) (t + 2)
    have hZ : Measurable[Filtration.piLE (t + 2)] (augFinMemJointProcess (N := N) P (t + 1)) := by
      rw [show augFinMemJointProcess (N := N) P (t + 1) = fun ω ↦ zMap (ω (t + 1), ω (t + 2)) from
        funext fun ω ↦ by simp [zMap, augFinMemJointProcess_apply, augFinMemPairMap_apply]]
      exact (measurable_augFinMemPairMap P N).comp (h1.prodMk h2)
    exact ((((hf.comp hZ).sub (hF_m.comp h1)).add (hgP_m.comp h2)).sub
      (hKgP_m.comp h1)).stronglyMeasurable
  let g : (ℕ → E) → ℝ := fun y ↦ F_z (y 0, y 1) - F (y 0) + g_P (y 1) - Kg_P (y 0)
  have hg_m : Measurable g :=
    (((hFz_m.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).sub
      (hF_m.comp (measurable_pi_apply 0))).add (hgP_m.comp (measurable_pi_apply 1))).sub
      (hKgP_m.comp (measurable_pi_apply 0))
  have hg_bdd : ∀ y, |g y| ≤ C := fun y ↦ by
    have h1 : |F_z (y 0, y 1) - F (y 0)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM (zMap (y 0, y 1)), hF_bdd (y 0)])
    have h2 : |g_P (y 1) - Kg_P (y 0)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hgP_bdd (y 1), hKgP_bdd (y 0)])
    calc |g y|
        = |(F_z (y 0, y 1) - F (y 0)) + (g_P (y 1) - Kg_P (y 0))| := by
          dsimp [g]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hd_md : IsMartingaleDifference d 𝒢 P_mc := isMartingaleDifference_iff.mpr ⟨hd_sm,
    fun t ↦ int_abs ((hd_sm t).measurable.mono (𝒢.le (t + 1)) le_rfl) (hd_bdd t), fun t ↦ by
      have hg_int : Integrable g (markovChainLaw ((κ ^ (t + 1) : Kernel E E) ∘ₘ μ₀) κ) :=
        int_abs hg_m hg_bdd
      have hd_eq : d t = fun ω ↦ g ((shift E)^[t + 1] ω) := by
        ext ω
        simp only [d, g, F_z, augFinMemJointProcess_apply, zMap, augFinMemPairMap_apply,
          shift_iterate_apply, zero_add, show 1 + (t + 1) = t + 2 by omega]
      rw [hd_eq]
      refine (Measure.condExp_shift_iterate_markovChainLaw μ₀ κ (t + 1) hg_int).trans ?_
      refine .of_forall fun ω ↦ ?_
      let e := ω (t + 1)
      let Pe := markovChainLaw (Measure.dirac e) κ
      have hi1 : Integrable (fun y : ℕ → E ↦ F_z (y 0, y 1)) Pe :=
        int_abs (hFz_m.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))) fun _ ↦ hM _
      have hi2 : Integrable (fun y : ℕ → E ↦ F (y 0)) Pe :=
        int_abs (hF_m.comp (measurable_pi_apply 0)) fun _ ↦ hF_bdd _
      have hi3 : Integrable (fun y : ℕ → E ↦ g_P (y 1)) Pe :=
        int_abs (hgP_m.comp (measurable_pi_apply 1)) fun _ ↦ hgP_bdd _
      have hi4 : Integrable (fun y : ℕ → E ↦ Kg_P (y 0)) Pe :=
        int_abs (hKgP_m.comp (measurable_pi_apply 0)) fun _ ↦ hKgP_bdd _
      have hI1 : ∫ y, F_z (y 0, y 1) ∂Pe = F e := by
        have hp : Pe.map (fun y ↦ (y 0, y 1)) = (Measure.dirac e) ⊗ₘ κ := by
          rw [markovChainLaw_map_pair_succ, markovChainLaw_map_eval_zero]
        rw [show ∫ y, F_z (y 0, y 1) ∂Pe = ∫ q, F_z q ∂(Pe.map fun y ↦ (y 0, y 1)) from
            (integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
              hFz_m.aestronglyMeasurable).symm,
          hp, Measure.integral_compProd (int_abs hFz_m fun _ ↦ hM _),
          integral_dirac' F e hF_m.stronglyMeasurable]
      have hI2 : ∫ y, F (y 0) ∂Pe = F e := by
        rw [← integral_map (measurable_pi_apply 0).aemeasurable hF_m.aestronglyMeasurable,
          markovChainLaw_map_eval_zero, integral_dirac' F e hF_m.stronglyMeasurable]
      have hI3 : ∫ y, g_P (y 1) ∂Pe = Kg_P e := by
        rw [← integral_map (measurable_pi_apply 1).aemeasurable hgP_m.aestronglyMeasurable,
          Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ 1).measurable, pow_one]
      have hI4 : ∫ y, Kg_P (y 0) ∂Pe = Kg_P e := by
        rw [← integral_map (measurable_pi_apply 0).aemeasurable hKgP_m.aestronglyMeasurable,
          markovChainLaw_map_eval_zero, integral_dirac' _ e hKgP_m.stronglyMeasurable]
      have hi12 : Integrable (fun y : ℕ → E ↦ F_z (y 0, y 1) - F (y 0)) Pe := hi1.sub hi2
      have hi123 : Integrable (fun y : ℕ → E ↦ F_z (y 0, y 1) - F (y 0) + g_P (y 1)) Pe :=
        hi12.add hi3
      change ∫ y, (F_z (y 0, y 1) - F (y 0) + g_P (y 1) - Kg_P (y 0)) ∂Pe = (0 : ℝ)
      rw [integral_sub hi123 hi4, integral_add hi12 hi3,
        integral_sub hi1 hi2, hI1, hI2, hI3, hI4]
      ring⟩
  have hd_L2 : ∀ t, MemLp (d t) 2 P_mc := fun t ↦
    MemLp.of_bound ((hd_sm t).mono (𝒢.le (t + 1))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t ω)
  have hm_zero := hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 ⟨C ^ 2, fun t ↦ by
    refine (integral_mono ((hd_L2 t).integrable_norm_pow (by norm_num))
      (integrable_const (C ^ 2)) fun ω ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd t ω) 2⟩
  have htel : ∀ ω : ℕ → E, Tendsto (fun K : ℕ ↦
      (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, (g_P (ω (t + 1)) - g_P (ω (t + 2)))) atTop (𝓝 0) :=
    fun ω ↦ by
      have heq : ∀ K : ℕ, (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          (g_P (ω (t + 1)) - g_P (ω (t + 2))) =
          (K : ℝ)⁻¹ * (g_P (ω 1) - g_P (ω (K + 1))) := fun K ↦ by
        congr 1
        simpa only [zero_add, add_assoc] using Finset.sum_range_sub' (fun t ↦ g_P (ω (t + 1))) K
      simp_rw [heq]
      have hzero : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * (2 * B)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * B)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun K ↦ ?_) hzero)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg K))
      exact (abs_sub _ _).trans (by linarith [hgP_bdd (ω 1), hgP_bdd (ω (K + 1))])
  have hm_const : Tendsto (fun K : ℕ ↦
      (K : ℝ)⁻¹ * ∑ _t ∈ Finset.range K, ∫ z, f z ∂π_Z) atTop (𝓝 (∫ z, f z ∂π_Z)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hK0]
  filter_upwards [hm_zero] with ω hm_lim
  have hrat : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1) / (K : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℕ ↦ 1 + (K : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hK0]
  have hd_lim : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, d t ω) atTop (𝓝 0) := by
    have hmul := hrat.mul hm_lim
    rw [one_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
    simp only [smul_eq_mul, martingaleSum_def]
    field_simp [hK0, hK1]
  have hsum := (hd_lim.add (htel ω)).add hm_const
  rw [zero_add, zero_add] at hsum
  refine hsum.congr fun K ↦ ?_
  simp only [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hp := hgP_eq (ω (t + 1))
  rw [hF_int] at hp
  dsimp [d]
  linarith

private lemma ae_abs_condExp_sub_integral_le_of_pow_doeblin {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {π_aug : Measure (FinMemHistory Y U N × X × U)} [IsProbabilityMeasure π_aug]
    {β₀ β₁ : ℝ} (htv : ∀ (n : ℕ) (e : FinMemHistory Y U N × X × U),
      tvDist (((augFinMemKernel P N γN) ^ n) e) π_aug ≤ β₀ * Real.exp (-β₁ * n))
    (μ₀ : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure μ₀]
    (g : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → ℝ) (hg_m : Measurable g)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hg_bdd : ∀ z, |g z| ≤ K₀) (t k : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw μ₀ (augFinMemKernel P N γN)),
      |(markovChainLaw μ₀ (augFinMemKernel P N γN))[
        fun ω' ↦ g (augFinMemJointProcess P (t + k) ω') | Filtration.piLE t] ω -
        ∫ z, g z ∂(augFinMemStatZLaw P N γN π_aug)| ≤
        if k = 0 then 2 * K₀ else K₀ * (β₀ * Real.exp (-β₁ * k)) := by
  let E := FinMemHistory Y U N × X × U
  let κ := augFinMemKernel P N γN
  let P_mc := markovChainLaw μ₀ κ
  let π_Z := augFinMemStatZLaw P N γN π_aug
  let zMap := augFinMemPairMap P N
  let Z := augFinMemJointProcess (N := N) P
  have hZ_eq : ∀ m, Z m = fun ω ↦ zMap (ω m, ω (m + 1)) := fun m ↦ funext fun ω ↦ by
    simp [Z, zMap]
  have hG_abs : |∫ z, g z ∂π_Z| ≤ K₀ := abs_integral_le_of_ae_le (ae_of_all _ hg_bdd)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [↓reduceIte, add_zero]
    have hZ_m : Measurable (fun ω' ↦ g (Z t ω')) := by
      rw [hZ_eq t]
      exact hg_m.comp ((measurable_augFinMemPairMap P N).comp
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))))
    have hZ_int : Integrable (fun ω' ↦ g (Z t ω')) P_mc := int_abs hZ_m (fun _ ↦ hg_bdd _)
    have hle := condExp_mono (m := Filtration.piLE t) hZ_int (integrable_const K₀)
      (ae_of_all _ fun ω' ↦ (abs_le.mp (hg_bdd (Z t ω'))).2)
    have hge := condExp_mono (m := Filtration.piLE t) (integrable_const (-K₀)) hZ_int
      (ae_of_all _ fun ω' ↦ (abs_le.mp (hg_bdd (Z t ω'))).1)
    have hc1 := condExp_const (μ := P_mc) (Filtration.piLE.le t) K₀
    have hc2 := condExp_const (μ := P_mc) (Filtration.piLE.le t) (-K₀)
    filter_upwards [hle, hge] with ω h1 h2
    rw [congrFun hc1 ω] at h1; rw [congrFun hc2 ω] at h2
    have hcond : |P_mc[fun ω' ↦ g (Z t ω') | Filtration.piLE t] ω| ≤ K₀ := abs_le.mpr ⟨h2, h1⟩
    exact (abs_sub _ _).trans (by linarith)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let G_z : E × E → ℝ := fun q ↦ g (zMap q)
    have hGz_m : Measurable G_z := hg_m.comp (measurable_augFinMemPairMap P N)
    let G : E → ℝ := fun e ↦ ∫ e', G_z (e, e') ∂(κ e)
    have hG_m : Measurable G :=
      (hGz_m.stronglyMeasurable.integral_kernel_prod_right
        (f := fun e e' ↦ G_z (e, e')) (κ := κ)).measurable
    have hG_bdd : ∀ e, |G e| ≤ K₀ := fun e ↦ abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hg_bdd _)
    have hG_int : ∫ z, g z ∂π_Z = ∫ e, G e ∂π_aug := by
      dsimp only [π_Z]; rw [augFinMemStatZLaw_def,
        integral_map (measurable_augFinMemPairMap P N).aemeasurable hg_m.aestronglyMeasurable]
      exact Measure.integral_compProd (int_abs hGz_m (fun _ ↦ hg_bdd _))
    let hy : (ℕ → E) → ℝ := fun y ↦ G_z (y (m + 1), y (m + 2))
    have hhy_m : Measurable hy :=
      hGz_m.comp ((measurable_pi_apply (m + 1)).prodMk (measurable_pi_apply (m + 2)))
    have hhy_int : Integrable hy (markovChainLaw ((κ ^ t : Kernel E E) ∘ₘ μ₀) κ) :=
      int_abs hhy_m (fun _ ↦ hg_bdd _)
    have hshift_eq : (fun ω' ↦ g (Z (t + (m + 1)) ω')) = fun ω' ↦ hy ((shift E)^[t] ω') := by
      ext ω'; simp [hy, G_z, Z, augFinMemJointProcess_apply, zMap, shift_iterate_apply]; ring_nf
    rw [hshift_eq]
    refine (Measure.condExp_shift_iterate_markovChainLaw μ₀ κ t hhy_int).mono fun ω hω ↦ ?_
    rw [hω, hG_int]
    let e := ω t
    let Pe := markovChainLaw (Measure.dirac e) κ
    have hpair : Pe.map (fun y ↦ (y (m + 1), y (m + 2))) = ((κ ^ (m + 1)) e) ⊗ₘ κ := by
      rw [markovChainLaw_map_pair_succ, Measure.markovChainLaw_map_eval,
        Measure.dirac_bind (κ ^ (m + 1)).measurable]
    have hI : ∫ y, hy y ∂Pe = ∫ e', G e' ∂((κ ^ (m + 1)) e) := by
      have hm12 : Measurable (fun y : ℕ → E ↦ (y (m + 1), y (m + 2))) :=
        (measurable_pi_apply (m + 1)).prodMk (measurable_pi_apply (m + 2))
      rw [show ∫ y, hy y ∂Pe = ∫ q, G_z q ∂(Pe.map fun y ↦ (y (m + 1), y (m + 2))) from
          (integral_map hm12.aemeasurable hGz_m.aestronglyMeasurable).symm,
        hpair, Measure.integral_compProd (int_abs hGz_m (fun _ ↦ hg_bdd _))]
    have : IsProbabilityMeasure ((κ ^ (m + 1)) e) := inferInstance
    change |∫ y, hy y ∂Pe - ∫ e', G e' ∂π_aug| ≤ _
    rw [hI]
    exact (abs_integral_sub_tvDist hG_m hG_bdd).trans
      (mul_le_mul_of_nonneg_left (htv (m + 1) e) hK₀)

/-- General Doeblin-to-`IsPoissonErgodic` bridge: if `(augFinMemKernel P N γN) ^ n₀` satisfies
global Doeblin minorization (`0 < n₀`, `0 < ε`), then from any initial probability measure `μ₀`,
the Markov chain `markovChainLaw μ₀ (augFinMemKernel P N γN)` satisfies `IsPoissonErgodic`
for `augFinMemStatZLaw P N γN π_aug` and any uniformly bounded measurable `A_fn, b_fn`. -/
theorem isPoissonErgodic_of_pow_isDoeblinMinorized {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {d : ℕ} (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {n₀ : ℕ} {ε : ℝ} {ν π_aug : Measure (FinMemHistory Y U N × X × U)}
    [IsProbabilityMeasure π_aug] (hinv : (augFinMemKernel P N γN).Invariant π_aug)
    (hD : IsDoeblinMinorized ((augFinMemKernel P N γN) ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε)
    (μ₀ : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure μ₀]
    {A_fn : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → EuclideanSpace ℝ (Fin d)}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {K : ℝ} (hK : 0 ≤ K) (hAK : ∀ z, spectralNorm (A_fn z) ≤ K)
    (hbK : ∀ z, ‖b_fn z‖ ≤ K) :
    IsPoissonErgodic (markovChainLaw μ₀ (augFinMemKernel P N γN)) Filtration.piLE
      (augFinMemStatZLaw P N γN π_aug) A_fn b_fn (augFinMemJointProcess P) := by
  let E := FinMemHistory Y U N × X × U
  let κ := augFinMemKernel P N γN
  let P_mc := markovChainLaw μ₀ κ
  let π_Z := augFinMemStatZLaw P N γN π_aug
  let Z := augFinMemJointProcess (N := N) P
  obtain ⟨β₀, hβ₀, β₁, hβ₁, htv⟩ :=
    exists_exp_tvDist_pow_apply_invariant_le hD hn₀ hε hinv
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 2 * K else K * (β₀ * Real.exp (-β₁ * k))
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    by_cases hk : k = 0 <;> simp only [r, hk, ↓reduceIte] <;> positivity
  have hr_sum : Summable r := by
    have hgeom : Summable fun m : ℕ ↦ K * (β₀ * (Real.exp (-β₁)) ^ (m + 1)) := by
      have hlt : Real.exp (-β₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₁)
      exact (((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).comp_injective
        Nat.succ_injective).mul_left β₀).mul_left K
    rw [← summable_nat_add_iff 1]
    refine hgeom.congr fun m ↦ ?_
    simp only [r, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]; ring_nf
  let C : ℝ := ∑' k : ℕ, r k
  have hC_nn : 0 ≤ C := tsum_nonneg hr_nn
  have hb_int : Integrable b_fn π_Z := Integrable.of_bound
    (stronglyMeasurable_euclidean_of_coord hb_meas).aestronglyMeasurable K (ae_of_all _ hbK)
  have hZ_meas : ∀ m : ℕ, Measurable (Z m) := fun m ↦ by
    rw [show Z m = fun ω ↦ augFinMemPairMap P N (ω m, ω (m + 1)) from
      funext fun ω ↦ by simp [Z]]
    exact (measurable_augFinMemPairMap P N).comp
      ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1)))
  refine ⟨fun f hf ⟨_, hM⟩ ↦ ae_cesaro_augFinMem_of_pow_doeblin P N γN hinv hD hn₀ hε μ₀ f hf hM,
    ⟨(d : ℝ) * C, mul_nonneg (Nat.cast_nonneg d) hC_nn, fun t ↦ ?_⟩,
    ⟨√(d : ℝ) * C, mul_nonneg (Real.sqrt_nonneg d) hC_nn, fun t ↦ ?_⟩,
    hA_meas, hb_meas, ⟨K, hK, hAK, hbK⟩⟩
  · have hae_k : ∀ (k : ℕ) (i j : Fin d), ∀ᵐ ω ∂P_mc,
        |P_mc[fun ω' ↦ A_fn (Z (t + k) ω') i j | Filtration.piLE t] ω -
          statMeanMatrix π_Z A_fn i j| ≤ r k := fun k i j ↦ by
      simpa only [statMeanMatrix_apply, r] using
        ae_abs_condExp_sub_integral_le_of_pow_doeblin P N γN htv μ₀
          (fun z ↦ A_fn z i j) (hA_meas i j) hK
          (fun z ↦ (abs_apply_le_spectralNorm (A_fn z) i j).trans (hAK z)) t k
    have hae := ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hae_k k i j
    have hpt : ∀ᵐ ω ∂P_mc,
        ennrealGordinMatrixSum P_mc Filtration.piLE π_Z A_fn Z t ω ≤
          ENNReal.ofReal ((d : ℝ) * C) := by
      filter_upwards [hae] with ω hω
      rw [ennrealGordinMatrixSum_def]
      refine le_trans (tsum_le_tsum (g := fun k ↦ ENNReal.ofReal ((d : ℝ) * r k))
        fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · refine (spectralNorm_le_frobeniusNorm _).trans ?_
        rw [frobeniusNorm_def]
        calc √(∑ i : Fin d, ∑ j : Fin d, ((condExpMatrix P_mc (Filtration.piLE t)
              (fun ω' ↦ A_fn (Z (t + k) ω')) ω - statMeanMatrix π_Z A_fn) i j) ^ 2)
            ≤ √(∑ _i : Fin d, ∑ _j : Fin d, (r k) ^ 2) := Real.sqrt_le_sqrt <|
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                simpa only [Matrix.sub_apply, condExpMatrix_apply, sq_abs] using
                  pow_le_pow_left₀ (abs_nonneg _) (hω k i j) 2
          _ = (d : ℝ) * r k := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (Nat.cast_nonneg d), Real.sqrt_sq (hr_nn k)]
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Nat.cast_nonneg d) (hr_nn k))
          (hr_sum.mul_left (d : ℝ)), tsum_mul_left]
    refine (lintegral_mono_ae (hpt.mono fun _ hω ↦ pow_le_pow_left' hω 2)).trans_eq ?_
    simp [ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg d) hC_nn)]
  · have hae_k : ∀ (k : ℕ) (i : Fin d), ∀ᵐ ω ∂P_mc,
        |(P_mc[fun ω' ↦ b_fn (Z (t + k) ω') | Filtration.piLE t] ω -
          statMeanVec π_Z b_fn).ofLp i| ≤ r k := fun k i ↦ by
      have hb_int_tk : Integrable (fun ω' ↦ b_fn (Z (t + k) ω')) P_mc :=
        Integrable.of_bound ((stronglyMeasurable_euclidean_of_coord hb_meas).comp_measurable
          (hZ_meas (t + k))).aestronglyMeasurable K (ae_of_all _ fun ω' ↦ hbK _)
      have hcomm := (EuclideanSpace.proj i).comp_condExp_comm (m := Filtration.piLE t) hb_int_tk
      have hicomm := (EuclideanSpace.proj i).integral_comp_comm hb_int
      have hsc := ae_abs_condExp_sub_integral_le_of_pow_doeblin P N γN htv μ₀
        (fun z ↦ (b_fn z).ofLp i) (hb_meas i) hK
        (fun z ↦ (PiLp.norm_apply_le (b_fn z) i).trans (hbK z)) t k
      filter_upwards [hcomm, hsc] with ω hcm hs
      simp only [Function.comp_apply] at hcm
      have h1 : (P_mc[fun ω' ↦ b_fn (Z (t + k) ω') | Filtration.piLE t] ω -
          statMeanVec π_Z b_fn).ofLp i =
          (EuclideanSpace.proj i) (P_mc[fun ω' ↦ b_fn (Z (t + k) ω') | Filtration.piLE t] ω -
            statMeanVec π_Z b_fn) := rfl
      rw [h1, map_sub, hcm, statMeanVec_def, ← hicomm]
      exact hs
    have hae := ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hae_k k i
    have hpt : ∀ᵐ ω ∂P_mc,
        ennrealGordinVecSum P_mc Filtration.piLE π_Z b_fn Z t ω ≤
          ENNReal.ofReal (√(d : ℝ) * C) := by
      filter_upwards [hae] with ω hω
      rw [ennrealGordinVecSum_def]
      refine le_trans (tsum_le_tsum (g := fun k ↦ ENNReal.ofReal (√(d : ℝ) * r k))
        fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [EuclideanSpace.norm_eq]
        calc √(∑ i : Fin d, ‖(P_mc[fun ω' ↦ b_fn (Z (t + k) ω') | Filtration.piLE t] ω -
              statMeanVec π_Z b_fn).ofLp i‖ ^ 2)
            ≤ √(∑ _i : Fin d, (r k) ^ 2) := Real.sqrt_le_sqrt <|
              Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hω k i) 2
          _ = √(d : ℝ) * r k := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (hr_nn k)]
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.sqrt_nonneg d) (hr_nn k))
          (hr_sum.mul_left (√(d : ℝ))), tsum_mul_left]
    refine (lintegral_mono_ae (hpt.mono fun _ hω ↦ pow_le_pow_left' hω 2)).trans_eq ?_
    simp [ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg d) hC_nn)]

end DoeblinPoissonBridge

/-! ### 2. Assumption 7, Lemma 6 ($N + 1$-Step Minorization), and Remark 4 -/

section MinorizationAndLemma6

/-- **Assumption 7 (`\label{minor}`)**: uniform minorization of both the state transition kernel
`P.T` by a nontrivial finite measure `lamX` and the finite-memory policy `γN` by a nontrivial
finite measure `lamU`. -/
def IsMinorizedPOMDPPolicy {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U)
    (lamX : Measure X) (lamU : Measure U) : Prop :=
  lamX ≠ 0 ∧ lamU ≠ 0 ∧ IsFiniteMeasure lamX ∧ IsFiniteMeasure lamU ∧
    (∀ x u, lamX ≤ P.T (x, u)) ∧ ∀ h, lamU ≤ γN h

theorem isMinorizedPOMDPPolicy_def {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U)
    (lamX : Measure X) (lamU : Measure U) :
    IsMinorizedPOMDPPolicy P N γN lamX lamU =
      (lamX ≠ 0 ∧ lamU ≠ 0 ∧ IsFiniteMeasure lamX ∧ IsFiniteMeasure lamU ∧
        (∀ x u, lamX ≤ P.T (x, u)) ∧ ∀ h, lamU ≤ γN h) := by rfl

@[simp]
theorem isMinorizedPOMDPPolicy_iff {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {P : POMDP X Y U} {N : ℕ} {γN : Kernel (FinMemHistory Y U N) U}
    {lamX : Measure X} {lamU : Measure U} :
    IsMinorizedPOMDPPolicy P N γN lamX lamU ↔
      lamX ≠ 0 ∧ lamU ≠ 0 ∧ IsFiniteMeasure lamX ∧ IsFiniteMeasure lamU ∧
        (∀ x u, lamX ≤ P.T (x, u)) ∧ ∀ h, lamU ≤ γN h := by rfl

private def shiftVec {α : Type*} {n : ℕ} (f : Fin n → α) : (m : ℕ) → (Fin m → α) → (Fin n → α)
  | 0, _ => f
  | m + 1, g =>
      Fin.tail (Fin.snoc (α := fun _ ↦ α) (shiftVec f m (Fin.init g)) (g (Fin.last m)))

private lemma shiftVec_apply {α : Type*} {n : ℕ} (f : Fin n → α) (m : ℕ) (g : Fin m → α)
    (i : Fin n) :
    shiftVec f m g i =
      if h : i.1 + m < n then f ⟨i.1 + m, h⟩ else g ⟨i.1 + m - n, by omega⟩ := by
  induction m generalizing i with
  | zero => simp [shiftVec, i.isLt]
  | succ m ih =>
    simp only [shiftVec]
    by_cases h1 : i.1 + 1 < n
    · have hi : Fin.tail (Fin.snoc (α := fun _ ↦ α) (shiftVec f m (Fin.init g)) (g (Fin.last m)))
          i = Fin.snoc (α := fun _ ↦ α) (shiftVec f m (Fin.init g)) (g (Fin.last m))
          (Fin.castSucc ⟨i.1 + 1, h1⟩) := rfl
      rw [hi, Fin.snoc_castSucc, ih (Fin.init g) ⟨i.1 + 1, h1⟩]
      by_cases hm : i.1 + 1 + m < n
      · have hm' : i.1 + (m + 1) < n := by omega
        simp only [hm, hm', ↓reduceDIte]
        exact congrArg f (Fin.ext (by dsimp; omega))
      · have hm' : ¬ (i.1 + (m + 1) < n) := by omega
        simp only [hm, hm', ↓reduceDIte]
        exact congrArg g (Fin.ext (by dsimp [Fin.init]; omega))
    · have hm' : ¬ (i.1 + (m + 1) < n) := by omega
      have hi : Fin.tail (Fin.snoc (α := fun _ ↦ α) (shiftVec f m (Fin.init g)) (g (Fin.last m)))
          i = Fin.snoc (α := fun _ ↦ α) (shiftVec f m (Fin.init g)) (g (Fin.last m))
          (Fin.last n) := by
        dsimp [Fin.tail]
        exact congrArg _ (Fin.ext (by have := i.isLt; dsimp; omega))
      rw [hi, Fin.snoc_last]; simp only [hm', ↓reduceDIte]
      exact congrArg g (Fin.ext (by simp; omega))

private lemma shiftVec_self {α : Type*} {n : ℕ} (f g : Fin n → α) :
    shiftVec f n g = g := by
  funext i; rw [shiftVec_apply]
  have hm : ¬ (i.1 + n < n) := by omega
  simp only [hm, ↓reduceDIte]
  exact congrArg g (Fin.ext (by simp))

private noncomputable def augFinMemGenKernel {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (κT : Kernel (X × U) X) (κγ : Kernel (FinMemHistory Y U N) U) :
    Kernel (FinMemHistory Y U N × X × U) (FinMemHistory Y U N × X × U) :=
  let nextHXY := ((Kernel.id ×ₖ ((Kernel.id ×ₖ P.O) ∘ₖ κT).comap
      (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))
  let nextU := κγ.comap (fun q : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X) ↦ q.2.1)
    (measurable_fst.comp measurable_snd)
  (nextHXY ⊗ₖ nextU).map fun q ↦ (q.1.1, (q.1.2, q.2))

private lemma augFinMemKernel_eq_gen {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γ : Kernel (FinMemHistory Y U N) U) :
    augFinMemKernel P N γ = augFinMemGenKernel P N P.T γ := by
  rw [augFinMemKernel_def, augFinMemGenKernel, stateObsStepKernel_def]

private lemma augFinMemGenKernel_isMarkov {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (κT : Kernel (X × U) X) [IsMarkovKernel κT]
    (κγ : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel κγ] :
    IsMarkovKernel (augFinMemGenKernel P N κT κγ) := by
  rw [augFinMemGenKernel]
  have hm1 : Measurable fun q : (FinMemHistory Y U N × X × U) × (X × Y) ↦
      (q.1.1, (q.1.2.2, q.2.2)) := by fun_prop
  have : IsMarkovKernel (((Kernel.id ×ₖ ((Kernel.id ×ₖ P.O) ∘ₖ κT).comap
      (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))) :=
    Kernel.IsMarkovKernel.map _ ((measurable_shiftHistory.comp hm1).prodMk
      (measurable_fst.comp measurable_snd))
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma augFinMemGenKernel_apply {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (κT : Kernel (X × U) X) [IsMarkovKernel κT]
    (κγ : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel κγ]
    (e : FinMemHistory Y U N × X × U) {B : Set (FinMemHistory Y U N × X × U)}
    (hB : MeasurableSet B) :
    augFinMemGenKernel P N κT κγ e B =
      ∫⁻ x', ∫⁻ y', ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
        ∂(κγ (shiftHistory e.1 e.2.2 y')) ∂(P.O x') ∂(κT (e.2.1, e.2.2)) := by
  let f1 : (FinMemHistory Y U N × X × U) × (X × Y) → FinMemHistory Y U N × X :=
    fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1)
  let f2 : (FinMemHistory Y U N × X) × U → FinMemHistory Y U N × X × U :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hm1 : Measurable f1 :=
    (measurable_shiftHistory.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).prodMk (measurable_fst.comp measurable_snd)
  have hm2 : Measurable f2 := by fun_prop
  let kU : Kernel (FinMemHistory Y U N × X) U := κγ.comap Prod.fst measurable_fst
  have hm_u : Measurable fun b : FinMemHistory Y U N × X ↦ kU b (Prod.mk b ⁻¹' (f2 ⁻¹' B)) :=
    Kernel.measurable_kernel_prodMk_left (hm2 hB)
  rw [augFinMemGenKernel, Kernel.map_apply _ hm2, Measure.map_apply hm2 hB,
    Kernel.compProd_apply (hm2 hB), Kernel.map_apply _ hm1]
  have hprod : ((Kernel.id ×ₖ ((Kernel.id ×ₖ P.O) ∘ₖ κT).comap
      (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)) e) =
      (((Kernel.id ×ₖ P.O) ∘ₖ κT) (e.2.1, e.2.2)).map (Prod.mk e) := by
    ext A hA
    rw [Kernel.id_prod_apply' _ e hA, Kernel.comap_apply,
      Measure.map_apply measurable_prodMk_left hA]
  simp_rw [Kernel.comap_apply]
  change ∫⁻ b, kU b (Prod.mk b ⁻¹' (f2 ⁻¹' B)) ∂_ = _
  rw [lintegral_map hm_u hm1, hprod]
  have hlm1 := lintegral_map (hm_u.comp hm1) (measurable_prodMk_left (x := e))
    (μ := ((Kernel.id ×ₖ P.O) ∘ₖ κT) (e.2.1, e.2.2))
  have hkc := Kernel.lintegral_comp (Kernel.id ×ₖ P.O) κT (e.2.1, e.2.2)
    ((hm_u.comp hm1).comp (measurable_prodMk_left (x := e)))
  simp only [Function.comp_apply] at hlm1 hkc
  rw [hlm1, hkc]
  refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
  have hprod2 : (Kernel.id ×ₖ P.O) x' = (P.O x').map (Prod.mk x') := by
    ext A hA; rw [Kernel.id_prod_apply' P.O x' hA, Measure.map_apply measurable_prodMk_left hA]
  have hlm2 := lintegral_map ((hm_u.comp hm1).comp (measurable_prodMk_left (x := e)))
    (measurable_prodMk_left (x := x')) (μ := P.O x')
  simp only [Function.comp_apply] at hlm2
  dsimp only
  rw [hprod2, hlm2]
  refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
  dsimp only [kU, f1, f2]
  rw [Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left (hm2 hB))]; rfl

private lemma augFinMemGenKernel_mono {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    {κT₁ κT₂ : Kernel (X × U) X} [IsMarkovKernel κT₁] [IsMarkovKernel κT₂]
    {κγ₁ κγ₂ : Kernel (FinMemHistory Y U N) U} [IsMarkovKernel κγ₁] [IsMarkovKernel κγ₂]
    {c₁ c₂ : ℝ≥0∞} (hT : ∀ xu, c₁ • κT₁ xu ≤ κT₂ xu) (hγ : ∀ h, c₂ • κγ₁ h ≤ κγ₂ h)
    (e : FinMemHistory Y U N × X × U) {B : Set (FinMemHistory Y U N × X × U)}
    (hB : MeasurableSet B) :
    (c₁ * c₂) * augFinMemGenKernel P N κT₁ κγ₁ e B ≤
      augFinMemGenKernel P N κT₂ κγ₂ e B := by
  rw [augFinMemGenKernel_apply P N κT₁ κγ₁ e hB, augFinMemGenKernel_apply P N κT₂ κγ₂ e hB]
  have hm_u : Measurable (fun p : (X × Y) × U ↦
      B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
        (shiftHistory e.1 e.2.2 p.1.2, p.1.1, p.2)) :=
    (measurable_const.indicator hB).comp ((measurable_shiftHistory.comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_snd.comp measurable_fst)))).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hm_sh : Measurable (fun p : X × Y ↦ shiftHistory e.1 e.2.2 p.2) :=
    measurable_shiftHistory.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_snd))
  have hm_k : Measurable (fun p : X × Y ↦
      ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 p.2, p.1, u')
        ∂(κγ₁ (shiftHistory e.1 e.2.2 p.2))) :=
    hm_u.lintegral_kernel_prod_right' (κ := κγ₁.comap _ hm_sh)
  have hm_oy : Measurable (fun x' : X ↦ ∫⁻ y', ∫⁻ u',
      B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
        ∂(κγ₁ (shiftHistory e.1 e.2.2 y')) ∂(P.O x')) :=
    hm_k.lintegral_kernel_prod_right'
  have h1 : ∀ x' y', c₂ * ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
      ∂(κγ₁ (shiftHistory e.1 e.2.2 y')) ≤
      ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
        ∂(κγ₂ (shiftHistory e.1 e.2.2 y')) := fun x' y' ↦ by
    rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' (hγ _) le_rfl
  have h2 : ∀ x', c₂ * ∫⁻ y', ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
      ∂(κγ₁ (shiftHistory e.1 e.2.2 y')) ∂(P.O x') ≤
      ∫⁻ y', ∫⁻ u', B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
        ∂(κγ₂ (shiftHistory e.1 e.2.2 y')) ∂(P.O x') := fun x' ↦ by
    have hmul := lintegral_const_mul (μ := P.O x') c₂ (hm_k.comp (measurable_prodMk_left (x := x')))
    simp only [Function.comp_apply] at hmul
    rw [← hmul]; exact lintegral_mono fun y' ↦ h1 x' y'
  rw [mul_assoc, ← lintegral_const_mul c₂ hm_oy, ← lintegral_const_mul c₁ (hm_oy.const_mul c₂)]
  refine (lintegral_mono fun x' ↦ mul_le_mul_of_nonneg_left (h2 x') zero_le).trans ?_
  have hm_oy2 : Measurable (fun x' : X ↦ ∫⁻ y', ∫⁻ u',
      B.indicator 1 (shiftHistory e.1 e.2.2 y', x', u')
        ∂(κγ₂ (shiftHistory e.1 e.2.2 y')) ∂(P.O x')) :=
    (hm_u.lintegral_kernel_prod_right'
      (κ := κγ₂.comap _ hm_sh)).lintegral_kernel_prod_right'
  rw [lintegral_const_mul c₁ hm_oy2, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' (hT (e.2.1, e.2.2)) le_rfl

private def shiftFrom {Y U : Type*} {N : ℕ} (h₀ : FinMemHistory Y U N) (u₀ : U) :
    (k : ℕ) → (Fin (k + 1) → Y) → (Fin (k + 1) → U) → FinMemHistory Y U N
  | 0, ys, _ => shiftHistory h₀ u₀ (ys 0)
  | k + 1, ys, us =>
      shiftHistory (shiftFrom h₀ u₀ k (Fin.init ys) (Fin.init us))
        (us (Fin.last k).castSucc) (ys (Fin.last (k + 1)))

private lemma shiftFrom_self {Y U : Type*} {N : ℕ} (h₀ : FinMemHistory Y U N) (u₀ : U)
    (ys : Fin (N + 1) → Y) (us : Fin (N + 1) → U) :
    shiftFrom h₀ u₀ N ys us = (ys, Fin.init us) := by
  have hvec : ∀ (k : ℕ) (y : Fin (k + 1) → Y) (u : Fin (k + 1) → U),
      shiftFrom h₀ u₀ k y u =
        (shiftVec h₀.1 (k + 1) y,
          shiftVec (Fin.tail (Fin.snoc (α := fun _ ↦ U) h₀.2 u₀)) k (Fin.init u)) := by
    intro k; induction k with
    | zero => intro y u; apply Prod.ext <;> simp only [shiftFrom, shiftHistory_def, shiftVec]; rfl
    | succ k ih =>
      intro y u; have ih' := ih (Fin.init y) (Fin.init u)
      apply Prod.ext <;> simp only [shiftFrom, shiftHistory_def, ih', shiftVec, Fin.init]
  rw [hvec, shiftVec_self, shiftVec_self]

private def minorSnoc {X Y U : Type*} (k : ℕ)
    (q : ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) × ((X × Y) × U)) :
    (Fin (k + 2) → Y) × (Fin (k + 2) → U) × X :=
  (Fin.snoc (α := fun _ ↦ Y) q.1.1 q.2.1.2,
    (Fin.snoc (α := fun _ ↦ U) q.1.2.1 q.2.2, q.2.1.1))

private lemma measurable_minorSnoc {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (k : ℕ) : Measurable (minorSnoc (X := X) (Y := Y) (U := U) k) :=
  (measurable_fin_snoc (measurable_fst.comp measurable_fst)
    (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_fin_snoc (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))

private noncomputable def minorStepLaw {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (ν_x : Measure X) (ν_u : Measure U) :
    (k : ℕ) → Measure ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X)
  | 0 => ((ν_x ⊗ₘ P.O).prod ν_u).map fun q ↦
      (fun _ : Fin 1 ↦ q.1.2, (fun _ : Fin 1 ↦ q.2, q.1.1))
  | k + 1 =>
      let xyKer : Kernel ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) (X × Y) :=
        (Kernel.id ×ₖ P.O) ∘ₖ (P.T.comap
          (fun s : (Fin (k + 1) → Y) × (Fin (k + 1) → U) × X ↦ (s.2.2, s.2.1 (Fin.last k)))
          (by fun_prop))
      (minorStepLaw P ν_x ν_u k ⊗ₘ (xyKer ⊗ₖ Kernel.const _ ν_u)).map (minorSnoc k)

private lemma isProbabilityMeasure_minorStepLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U)
    (ν_x : Measure X) [IsProbabilityMeasure ν_x]
    (ν_u : Measure U) [IsProbabilityMeasure ν_u] (k : ℕ) :
    IsProbabilityMeasure (minorStepLaw P ν_x ν_u k) := by
  induction k with
  | zero =>
    rw [minorStepLaw]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  | succ k ih =>
    rw [minorStepLaw]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_minorSnoc k).aemeasurable).mpr
      inferInstance

private def applyMinorHistory {X Y U : Type*} {N : ℕ} (h₀ : FinMemHistory Y U N) (u₀ : U)
    (k : ℕ) (s : (Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) :
    FinMemHistory Y U N × X × U :=
  (shiftFrom h₀ u₀ k s.1 s.2.1, (s.2.2, s.2.1 (Fin.last k)))

private lemma measurable_applyMinorHistory {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {N : ℕ} (h₀ : FinMemHistory Y U N) (u₀ : U) (k : ℕ) :
    Measurable (applyMinorHistory (X := X) h₀ u₀ k) := by
  have hsf : ∀ m, Measurable (fun p : (Fin (m + 1) → Y) × (Fin (m + 1) → U) ↦
      shiftFrom h₀ u₀ m p.1 p.2) := by
    intro m; induction m with
    | zero =>
      exact measurable_shiftHistory.comp (measurable_const.prodMk
        (measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_fst)))
    | succ m ih =>
      have hinit : Measurable (fun p : (Fin (m + 2) → Y) × (Fin (m + 2) → U) ↦
          (Fin.init p.1, Fin.init p.2)) :=
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)
      exact measurable_shiftHistory.comp ((ih.comp hinit).prodMk
        (((measurable_pi_apply (Fin.last m).castSucc).comp measurable_snd).prodMk
          ((measurable_pi_apply (Fin.last (m + 1))).comp measurable_fst)))
  exact ((hsf k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_snd).prodMk
      ((measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_snd)))

private lemma pow_subKernel_eq_map_minorStepLaw {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (ν_x : Measure X) [IsProbabilityMeasure ν_x]
    (ν_u : Measure U) [IsProbabilityMeasure ν_u]
    (k : ℕ) (h₀ : FinMemHistory Y U N) (x₀ : X) (u₀ : U) :
    let sub0 := augFinMemGenKernel P N (Kernel.const (X × U) ν_x)
      (Kernel.const (FinMemHistory Y U N) ν_u)
    let sub1 := augFinMemGenKernel P N P.T (Kernel.const (FinMemHistory Y U N) ν_u)
    (((sub1 ^ k) ∘ₖ sub0) (h₀, x₀, u₀)) =
      (minorStepLaw P ν_x ν_u k).map (applyMinorHistory h₀ u₀ k) := by
  classical
  intro sub0 sub1
  have := augFinMemGenKernel_isMarkov P N (Kernel.const (X × U) ν_x)
    (Kernel.const (FinMemHistory Y U N) ν_u)
  have := augFinMemGenKernel_isMarkov P N P.T (Kernel.const (FinMemHistory Y U N) ν_u)
  induction k with
  | zero =>
    rw [pow_zero]; change (Kernel.id ∘ₖ sub0) (h₀, x₀, u₀) = _; rw [Kernel.id_comp]
    ext B hB
    let m0 : (X × Y) × U → (Fin 1 → Y) × (Fin 1 → U) × X :=
      fun q ↦ (fun _ : Fin 1 ↦ q.1.2, (fun _ : Fin 1 ↦ q.2, q.1.1))
    have hm0 : Measurable m0 := by fun_prop
    have hmA := measurable_applyMinorHistory (X := X) h₀ u₀ 0
    rw [augFinMemGenKernel_apply P N _ _ (h₀, x₀, u₀) hB, Measure.map_apply hmA hB, minorStepLaw,
      Measure.map_apply hm0 (hmA hB), ← lintegral_indicator_one (hm0 (hmA hB))]
    have hcomp_eq : ∀ q : (X × Y) × U,
        (m0 ⁻¹' (applyMinorHistory h₀ u₀ 0 ⁻¹' B)).indicator (1 : (X × Y) × U → ℝ≥0∞) q =
          B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
            (shiftHistory h₀ u₀ q.1.2, q.1.1, q.2) := fun q ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]
      simp [m0, applyMinorHistory, shiftFrom]
    simp_rw [hcomp_eq]
    have hm_ind : Measurable fun q : (X × Y) × U ↦
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (shiftHistory h₀ u₀ q.1.2, q.1.1, q.2) :=
      (measurable_const.indicator hB).comp ((measurable_shiftHistory.comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    rw [lintegral_prod _ hm_ind.aemeasurable,
      Measure.lintegral_compProd hm_ind.lintegral_prod_right']
    simp only [Kernel.const_apply]
  | succ k ih =>
    ext B hB
    have hpow : (sub1 ^ (k + 1) : Kernel _ _) = sub1 ∘ₖ (sub1 ^ k) := by
      rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_assoc, Kernel.comp_apply, ih,
      Measure.bind_apply hB sub1.aemeasurable,
      lintegral_map (sub1.measurable_coe hB) (measurable_applyMinorHistory h₀ u₀ k)]
    have hm_snoc := measurable_minorSnoc (X := X) (Y := Y) (U := U) k
    have hmA := measurable_applyMinorHistory (X := X) h₀ u₀ (k + 1)
    rw [Measure.map_apply hmA hB, minorStepLaw, Measure.map_apply hm_snoc (hmA hB),
      ← lintegral_indicator_one (hm_snoc (hmA hB))]
    let xyKer : Kernel ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) (X × Y) :=
      (Kernel.id ×ₖ P.O) ∘ₖ (P.T.comap
        (fun s : (Fin (k + 1) → Y) × (Fin (k + 1) → U) × X ↦ (s.2.2, s.2.1 (Fin.last k)))
        (by fun_prop))
    let xyuKer : Kernel ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) ((X × Y) × U) :=
      xyKer ⊗ₖ Kernel.const _ ν_u
    have hm_full : Measurable (fun q :
        ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) × ((X × Y) × U) ↦
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (applyMinorHistory h₀ u₀ (k + 1) (minorSnoc k q))) :=
      (measurable_const.indicator hB).comp (hmA.comp hm_snoc)
    have hcomp_eq : ∀ q,
        (minorSnoc k ⁻¹' (applyMinorHistory h₀ u₀ (k + 1) ⁻¹' B)).indicator
          (1 : ((Fin (k + 1) → Y) × (Fin (k + 1) → U) × X) × ((X × Y) × U) → ℝ≥0∞) q =
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (applyMinorHistory h₀ u₀ (k + 1) (minorSnoc k q)) := fun q ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]; rfl
    simp_rw [hcomp_eq]
    have := isProbabilityMeasure_minorStepLaw P ν_x ν_u k
    rw [Measure.lintegral_compProd hm_full]
    refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [augFinMemGenKernel_apply P N P.T (Kernel.const _ ν_u) (applyMinorHistory h₀ u₀ k s) hB]
    have hpt_eq : ∀ (x' : X) (y' : Y) (u' : U),
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (applyMinorHistory h₀ u₀ (k + 1) (minorSnoc k (s, ((x', y'), u')))) =
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (shiftHistory (applyMinorHistory h₀ u₀ k s).1 (applyMinorHistory h₀ u₀ k s).2.2 y',
            x', u') := fun x' y' u' ↦ by
      dsimp only [minorSnoc, applyMinorHistory]
      rw [shiftFrom, Fin.init_snoc, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    have hm_s : Measurable fun p : (X × Y) × U ↦
        B.indicator (1 : FinMemHistory Y U N × X × U → ℝ≥0∞)
          (shiftHistory (applyMinorHistory h₀ u₀ k s).1
            (applyMinorHistory h₀ u₀ k s).2.2 p.1.2, p.1.1, p.2) :=
      (measurable_const.indicator hB).comp ((measurable_shiftHistory.comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hx_eq : xyuKer s = (xyKer s).prod ν_u := by
      ext A hA; rw [Kernel.compProd_apply hA, Measure.prod_apply hA]; rfl
    have hlp := lintegral_prod (fun b : (X × Y) × U ↦
        B.indicator 1 (applyMinorHistory h₀ u₀ (k + 1) (minorSnoc k (s, b))))
      ((hm_full.comp measurable_prodMk_left).aemeasurable) (μ := xyKer s) (ν := ν_u)
    rw [hx_eq, hlp]
    simp_rw [hpt_eq]
    rw [Kernel.lintegral_comp _ _ _ hm_s.lintegral_prod_right']
    simp only [Kernel.comap_apply, applyMinorHistory]
    refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    have hprod2 : (Kernel.id ×ₖ P.O) x' = (P.O x').map (Prod.mk x') := by
      ext A hA; rw [Kernel.id_prod_apply' P.O x' hA, Measure.map_apply measurable_prodMk_left hA]
    have hlm2 := lintegral_map (hm_s.lintegral_prod_right' (ν := ν_u))
      (measurable_prodMk_left (x := x')) (μ := P.O x')
    simp only [applyMinorHistory] at hlm2
    rw [hprod2, hlm2]; rfl

/-- **Lemma 6 (Minorization step, arbitrary $N \in \mathbb{N}$)**: Under Assumption 7
(`IsMinorizedPOMDPPolicy`), `(augFinMemKernel P N γN) ^ (N + 1)` satisfies global Doeblin
minorization with positive constant `ε_x * ε_u ^ (N + 1)`. (Note: the paper's `N = 2` sketch
overlooks a residual `y_1` lag after `2` steps; `N + 1` steps clears the entire `Y^{N+1} × U^N`
window for every `N : ℕ`.) -/
theorem isDoeblinMinorized_augFinMemKernel_pow {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {lamX : Measure X} {lamU : Measure U}
    (hminor : IsMinorizedPOMDPPolicy P N γN lamX lamU) :
    ∃ ν_aug : Measure (FinMemHistory Y U N × X × U),
      0 < (lamX Set.univ).toReal * (lamU Set.univ).toReal ^ (N + 1) ∧
      IsDoeblinMinorized ((augFinMemKernel P N γN) ^ (N + 1))
        ((lamX Set.univ).toReal * (lamU Set.univ).toReal ^ (N + 1)) ν_aug := by
  obtain ⟨hx0, hu0, hxf, huf, hT, hγ⟩ := hminor
  have hx_ne : lamX Set.univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
  have hu_ne : lamU Set.univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
  have hx_top : lamX Set.univ ≠ ∞ := measure_ne_top lamX Set.univ
  have hu_top : lamU Set.univ ≠ ∞ := measure_ne_top lamU Set.univ
  let ε_x : ℝ := (lamX Set.univ).toReal
  let ε_u : ℝ := (lamU Set.univ).toReal
  have hε_x_pos : 0 < ε_x := ENNReal.toReal_pos hx_ne hx_top
  have hε_u_pos : 0 < ε_u := ENNReal.toReal_pos hu_ne hu_top
  let ν_x : Measure X := (lamX Set.univ)⁻¹ • lamX
  let ν_u : Measure U := (lamU Set.univ)⁻¹ • lamU
  have hν_x_prob : IsProbabilityMeasure ν_x :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hx_ne hx_top]⟩
  have hν_u_prob : IsProbabilityMeasure ν_u :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu_ne hu_top]⟩
  have hsm_x : ∀ xu, ENNReal.ofReal ε_x • ν_x ≤ P.T xu := fun xu ↦ by
    rw [ENNReal.ofReal_toReal hx_top, smul_smul, ENNReal.mul_inv_cancel hx_ne hx_top, one_smul]
    exact hT xu.1 xu.2
  have hsm_u : ∀ h, ENNReal.ofReal ε_u • ν_u ≤ γN h := fun h ↦ by
    rw [ENNReal.ofReal_toReal hu_top, smul_smul, ENNReal.mul_inv_cancel hu_ne hu_top, one_smul]
    exact hγ h
  let κ := augFinMemKernel P N γN
  let sub0 := augFinMemGenKernel P N (Kernel.const (X × U) ν_x)
    (Kernel.const (FinMemHistory Y U N) ν_u)
  let sub1 := augFinMemGenKernel P N P.T (Kernel.const (FinMemHistory Y U N) ν_u)
  have := augFinMemGenKernel_isMarkov P N (Kernel.const (X × U) ν_x)
    (Kernel.const (FinMemHistory Y U N) ν_u)
  have := augFinMemGenKernel_isMarkov P N P.T (Kernel.const (FinMemHistory Y U N) ν_u)
  have hκ_eq : κ = augFinMemGenKernel P N P.T γN := augFinMemKernel_eq_gen P N γN
  have hsub0 : ∀ e {B}, MeasurableSet B →
      ENNReal.ofReal (ε_x * ε_u) * sub0 e B ≤ κ e B := fun e B hB ↦ by
    rw [hκ_eq, ENNReal.ofReal_mul hε_x_pos.le]; exact augFinMemGenKernel_mono P N hsm_x hsm_u e hB
  have hsub1 : ∀ e {B}, MeasurableSet B →
      ENNReal.ofReal ε_u * sub1 e B ≤ κ e B := fun e B hB ↦ by
    rw [hκ_eq, ← one_mul (ENNReal.ofReal ε_u)]
    exact augFinMemGenKernel_mono P N (fun xu ↦ by rw [one_smul]) hsm_u e hB
  have hpow_le : ∀ (k : ℕ) (e : FinMemHistory Y U N × X × U)
      {B : Set (FinMemHistory Y U N × X × U)}, MeasurableSet B →
      ENNReal.ofReal (ε_x * ε_u ^ (k + 1)) * ((sub1 ^ k) ∘ₖ sub0) e B ≤
        (κ ^ (k + 1)) e B := by
    intro k; induction k with
    | zero =>
      intro e B hB
      rw [pow_zero, zero_add, pow_one, pow_one]
      change ENNReal.ofReal (ε_x * ε_u) * ((Kernel.id ∘ₖ sub0) e) B ≤ _
      rw [Kernel.id_comp]; exact hsub0 e hB
    | succ k ih =>
      intro e B hB
      have hpow_s : (sub1 ^ (k + 1) : Kernel _ _) = sub1 ∘ₖ (sub1 ^ k) := by
        rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
      have hpow_k : (κ ^ (k + 2) : Kernel _ _) = κ ∘ₖ (κ ^ (k + 1)) := by
        rw [show k + 2 = 1 + (k + 1) by omega, Kernel.pow_add, pow_one]
      rw [hpow_s, Kernel.comp_assoc, hpow_k, Kernel.comp_apply' _ _ _ hB,
        Kernel.comp_apply' _ _ _ hB,
        show ε_x * ε_u ^ (k + 1 + 1) = ε_u * (ε_x * ε_u ^ (k + 1)) by ring,
        ENNReal.ofReal_mul hε_u_pos.le]
      calc ENNReal.ofReal ε_u * ENNReal.ofReal (ε_x * ε_u ^ (k + 1)) *
            ∫⁻ e', sub1 e' B ∂(((sub1 ^ k) ∘ₖ sub0) e)
          = ENNReal.ofReal (ε_x * ε_u ^ (k + 1)) *
              ∫⁻ e', (ENNReal.ofReal ε_u * sub1 e' B) ∂(((sub1 ^ k) ∘ₖ sub0) e) := by
            rw [mul_comm (ENNReal.ofReal ε_u), mul_assoc,
              ← lintegral_const_mul _ (sub1.measurable_coe hB)]
        _ ≤ ENNReal.ofReal (ε_x * ε_u ^ (k + 1)) *
              ∫⁻ e', κ e' B ∂(((sub1 ^ k) ∘ₖ sub0) e) :=
            mul_le_mul_of_nonneg_left (lintegral_mono fun e' ↦ hsub1 e' hB) zero_le
        _ = ∫⁻ e', κ e' B ∂(ENNReal.ofReal (ε_x * ε_u ^ (k + 1)) • (((sub1 ^ k) ∘ₖ sub0) e)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ e', κ e' B ∂((κ ^ (k + 1)) e) :=
            lintegral_mono' (Measure.le_iff.mpr fun A hA ↦ by
              simpa only [_root_.smul_apply, smul_eq_mul] using ih e hA) le_rfl
  let proj : (Fin (N + 1) → Y) × (Fin (N + 1) → U) × X →
      FinMemHistory Y U N × X × U := fun s ↦ ((s.1, Fin.init s.2.1), (s.2.2, s.2.1 (Fin.last N)))
  have hproj : Measurable proj :=
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_pi_apply (Fin.last N)).comp (measurable_fst.comp measurable_snd)))
  let ν_aug := (minorStepLaw P ν_x ν_u N).map proj
  have := isProbabilityMeasure_minorStepLaw P ν_x ν_u N
  have hν_prob : IsProbabilityMeasure ν_aug :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  refine ⟨ν_aug, mul_pos hε_x_pos (pow_pos hε_u_pos (N + 1)),
    isDoeblinMinorized_iff.mpr ⟨(mul_pos hε_x_pos (pow_pos hε_u_pos (N + 1))).le, hν_prob, ?_⟩⟩
  intro ⟨h₀, x₀, u₀⟩ B hB
  have hmap_eq : ((sub1 ^ N) ∘ₖ sub0) (h₀, x₀, u₀) = ν_aug := by
    rw [pow_subKernel_eq_map_minorStepLaw]
    congr 1; funext s; simp only [applyMinorHistory, shiftFrom_self, proj]
  simpa only [hmap_eq] using hpow_le N (h₀, x₀, u₀) hB

/-- **Lemma 6**: Under Assumption 7 (`IsMinorizedPOMDPPolicy`), `augFinMemKernel P N γN` admits a
unique invariant probability measure `π_aug`, `augFinMemStatZLaw P N γN π_aug` satisfies
`IsStationaryPolicyConsistent`, and from any initial probability law `μ₀`, the chain satisfies
`IsPoissonErgodic` for all uniformly bounded measurable matrix/vector observables. -/
theorem lemma6_isPoissonErgodic_of_minor {X Y U : Type*} [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace U] [Nonempty U] {d : ℕ}
    (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {lamX : Measure X} {lamU : Measure U} (hminor : IsMinorizedPOMDPPolicy P N γN lamX lamU)
    (μ₀ : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure μ₀]
    {A_fn : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U → EuclideanSpace ℝ (Fin d)}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {K : ℝ} (hK : 0 ≤ K) (hAK : ∀ z, spectralNorm (A_fn z) ≤ K)
    (hbK : ∀ z, ‖b_fn z‖ ≤ K) :
    ∃! π_aug : Measure (FinMemHistory Y U N × X × U),
      IsProbabilityMeasure π_aug ∧ (augFinMemKernel P N γN).Invariant π_aug ∧
      IsStationaryPolicyConsistent (augFinMemStatZLaw P N γN π_aug) γN ∧
      IsPoissonErgodic (markovChainLaw μ₀ (augFinMemKernel P N γN)) Filtration.piLE
        (augFinMemStatZLaw P N γN π_aug) A_fn b_fn (augFinMemJointProcess P) := by
  obtain ⟨ν_aug, hε_pos, hD⟩ := isDoeblinMinorized_augFinMemKernel_pow P N γN hminor
  obtain ⟨π_aug, ⟨hπ_prob, hπ_inv⟩, huniq⟩ :=
    hD.existsUnique_invariant_pow (Nat.succ_pos N) hε_pos
  refine ⟨π_aug, ⟨hπ_prob, hπ_inv, isStationaryPolicyConsistent_augFinMem P N γN hπ_inv,
    isPoissonErgodic_of_pow_isDoeblinMinorized P N γN hπ_inv hD (Nat.succ_pos N) hε_pos μ₀
      hA_meas hb_meas hK hAK hbK⟩, ?_⟩
  rintro π' ⟨hπ'_prob, hπ'_inv, _, _⟩
  exact huniq π' ⟨hπ'_prob, hπ'_inv⟩

/-- **Remark 4**: $\epsilon$-perturbed finite-memory policy
$\hat{\gamma}(du \mid h) = (1 - \epsilon)\gamma(du \mid h) + \epsilon\gamma'(du \mid h)$. -/
noncomputable def perturbedFinMemPolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} (ε : ℝ) (γ γ' : Kernel (FinMemHistory Y U N) U) :
    Kernel (FinMemHistory Y U N) U where
  toFun h := ENNReal.ofReal (1 - ε) • γ h + ENNReal.ofReal ε • γ' h
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact ((γ.measurable_coe hB).const_mul _).add ((γ'.measurable_coe hB).const_mul _)

theorem perturbedFinMemPolicy_def {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} (ε : ℝ) (γ γ' : Kernel (FinMemHistory Y U N) U) :
    (perturbedFinMemPolicy ε γ γ' : FinMemHistory Y U N → Measure U) =
      fun h ↦ ENNReal.ofReal (1 - ε) • γ h + ENNReal.ofReal ε • γ' h := by rfl

@[simp]
theorem perturbedFinMemPolicy_apply {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} (ε : ℝ) (γ γ' : Kernel (FinMemHistory Y U N) U) (h : FinMemHistory Y U N) :
    perturbedFinMemPolicy ε γ γ' h =
      ENNReal.ofReal (1 - ε) • γ h + ENNReal.ofReal ε • γ' h := by rfl

theorem isMarkovKernel_perturbedFinMemPolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (γ γ' : Kernel (FinMemHistory Y U N) U)
    [IsMarkovKernel γ] [IsMarkovKernel γ'] :
    IsMarkovKernel (perturbedFinMemPolicy ε γ γ') := by
  refine ⟨fun h ↦ ⟨?_⟩⟩
  simp only [perturbedFinMemPolicy_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]

theorem isMinorizedPOMDPPolicy_perturbedFinMemPolicy {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (γ γ' : Kernel (FinMemHistory Y U N) U)
    {lamX : Measure X} {lamU : Measure U} (hminor : IsMinorizedPOMDPPolicy P N γ' lamX lamU) :
    IsMinorizedPOMDPPolicy P N (perturbedFinMemPolicy ε γ γ') lamX (ENNReal.ofReal ε • lamU) := by
  obtain ⟨hx0, hu0, hxf, huf, hT, hγ⟩ := hminor
  have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε0).ne'
  have hfin : IsFiniteMeasure (ENNReal.ofReal ε • lamU) := by
    refine ⟨?_⟩; rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top lamU Set.univ)
  refine ⟨hx0, ?_, hxf, hfin, hT, fun h ↦ ?_⟩
  · intro hzero; apply hu0; ext B _
    have hB0 : (ENNReal.ofReal ε • lamU) B = 0 := by rw [hzero]; simp
    rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at hB0
    rcases hB0 with h | h
    · exact absurd h hε_ne
    · simpa using h
  · refine Measure.le_iff.mpr fun B _ ↦ ?_
    rw [perturbedFinMemPolicy_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact le_add_of_nonneg_of_le (zero_le) (mul_le_mul_of_nonneg_left (hγ h B) zero_le)

end MinorizationAndLemma6

/-! ### 3. Corollary 1: Finite-Memory POMDP TD(0) Convergence -/

section Corollary1

/-- **Corollary 1 (`\label{fin_mem_pol}` to Theorem 1 `main_thm`)**: almost-sure TD(0) convergence
for finite-memory policy evaluation on `S := FinMemHistory Y U N`. -/
theorem pomdp_tdZero_ae_tendsto {Ω X Y U : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] {d : ℕ}
    (P : POMDP X Y U) (N : ℕ) {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {ℱ : Filtration ℕ mΩ}
    {π : Measure (FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U)} [IsProbabilityMeasure π]
    {γN : Kernel (FinMemHistory Y U N) U} [IsMarkovKernel γN]
    {φ : Fin d → FinMemHistory Y U N → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γN) {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    {αSeq : ℕ → ℝ} (hα : IsDecreasingRobbinsMonro αSeq)
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    {hProc : ℕ → Ω → FinMemHistory Y U N} {xProc : ℕ → Ω → X} {uProc : ℕ → Ω → U}
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)]
      (jointProcess hProc (fun t ω ↦ P.c (xProc t ω) (uProc t ω)) uProc t))
    (hErg : IsPoissonErgodic PMeas ℱ π (tdMatrixFn φ P.β) (tdClippedVecFn φ M)
      (jointProcess hProc (fun t ω ↦ P.c (xProc t ω) (uProc t ω)) uProc)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      projectedPolicyBellmanLp hφ hcons
        ⟨M, ae_abs_cost_le_of_cesaro hErg fun t ω ↦ hM (xProc t ω) (uProc t ω)⟩ P.β
        (featureToLp (statStateMarginal π) hφ θStar) =
          featureToLp (statStateMarginal π) hφ θStar ∧
      ∀ᵐ ω ∂PMeas, Tendsto (fun t : ℕ ↦
        tdZeroIter φ P.β αSeq θ₀ hProc (fun t ω ↦ P.c (xProc t ω) (uProc t ω)) t ω)
        atTop (𝓝 θStar) :=
  main_thm hφ hind hcons P.hβ_nonneg P.hβ_lt_one hα hθ₀_meas
    (fun t ω ↦ hM (xProc t ω) (uProc t ω)) hZ_meas hErg

/-- Direct combination of Corollary 1 with Lemma 6: under minorization `IsMinorizedPOMDPPolicy`,
the augmented Markov chain `markovChainLaw μ₀ (augFinMemKernel P N γN)` converges almost surely
under TD(0) to the unique projected Bellman fixed point `θStar`. -/
theorem pomdp_tdZero_ae_tendsto_of_minor {X Y U : Type*} [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] {d : ℕ}
    (P : POMDP X Y U) (N : ℕ) (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {lamX : Measure X} {lamU : Measure U} (hminor : IsMinorizedPOMDPPolicy P N γN lamX lamU)
    {π_aug : Measure (FinMemHistory Y U N × X × U)} [IsProbabilityMeasure π_aug]
    (hinv : (augFinMemKernel P N γN).Invariant π_aug)
    (μ₀ : Measure (FinMemHistory Y U N × X × U)) [IsProbabilityMeasure μ₀]
    {φ : Fin d → FinMemHistory Y U N → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal (augFinMemStatZLaw P N γN π_aug)) φ)
    {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    {αSeq : ℕ → ℝ} (hα : IsDecreasingRobbinsMonro αSeq)
    {θ₀ : (ℕ → FinMemHistory Y U N × X × U) → EuclideanSpace ℝ (Fin d)}
    (hθ₀_meas : StronglyMeasurable[Filtration.piLE 0] θ₀) :
    let π_Z := augFinMemStatZLaw P N γN π_aug
    let hcons := isStationaryPolicyConsistent_augFinMem P N γN hinv
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      projectedPolicyBellmanLp hφ hcons ⟨M, ae_abs_cost_le_augFinMemStatZLaw P N γN π_aug hM⟩ P.β
        (featureToLp (statStateMarginal π_Z) hφ θStar) =
          featureToLp (statStateMarginal π_Z) hφ θStar ∧
      ∀ᵐ ω ∂(markovChainLaw μ₀ (augFinMemKernel P N γN)),
        Tendsto (fun t : ℕ ↦ tdZeroIter φ P.β αSeq θ₀ (fun k ω' ↦ (ω' k).1)
          (fun k ω' ↦ P.c (ω' k).2.1 (ω' k).2.2) t ω) atTop (𝓝 θStar) := by
  intro π_Z hcons
  have hM_nn : 0 ≤ M := (abs_nonneg (P.c (Classical.arbitrary X) (Classical.arbitrary U))).trans
    (hM _ _)
  let K : ℝ := max ((1 + |P.β|) * (d : ℝ)) (M * √(d : ℝ))
  have hK : 0 ≤ K := le_max_of_le_right (mul_nonneg hM_nn (Real.sqrt_nonneg d))
  have hφ_m := (isUnitBoundedBasis_iff.mp hφ).1
  let ZSpace := FinMemHistory Y U N × FinMemHistory Y U N × ℝ × U
  have hA_m : ∀ i j : Fin d, Measurable fun z : ZSpace ↦ tdMatrixFn φ P.β z i j := fun i j ↦ by
    simp only [tdMatrixFn_apply, Matrix.sub_apply, Matrix.smul_apply, outerProd_apply,
      featureVec_ofLp, smul_eq_mul]
    exact (((hφ_m i).comp (measurable_fst.comp measurable_snd)).mul
      ((hφ_m j).comp (measurable_fst.comp measurable_snd))).sub (measurable_const.mul
        (((hφ_m i).comp (measurable_fst.comp measurable_snd)).mul
          ((hφ_m j).comp measurable_fst)))
  have hb_m : ∀ i : Fin d, Measurable fun z : ZSpace ↦ (tdClippedVecFn φ M z).ofLp i := fun i ↦ by
    simp only [tdClippedVecFn_apply, PiLp.smul_apply, featureVec_ofLp, smul_eq_mul]
    exact (measurable_const.max (measurable_const.min
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
      ((hφ_m i).comp (measurable_fst.comp measurable_snd))
  have hAK : ∀ z : ZSpace, spectralNorm (tdMatrixFn φ P.β z) ≤ K := fun z ↦
    (spectralNorm_tdMatrixFn_le hφ P.β z).trans (le_max_left _ _)
  have hbK : ∀ z : ZSpace, ‖tdClippedVecFn φ M z‖ ≤ K := fun z ↦
    (norm_tdClippedVecFn_le hφ hM_nn z).trans (le_max_right _ _)
  obtain ⟨_, hε_pos, hD⟩ := isDoeblinMinorized_augFinMemKernel_pow P N γN hminor
  have hErg := isPoissonErgodic_of_pow_isDoeblinMinorized P N γN hinv hD (Nat.succ_pos N)
    hε_pos μ₀ hA_m hb_m hK hAK hbK
  have hZ_meas : ∀ t : ℕ, Measurable[Filtration.piLE (t + 1)]
      (augFinMemJointProcess (N := N) P t) := fun t ↦ by
    rw [show augFinMemJointProcess (N := N) P t =
      fun ω ↦ augFinMemPairMap P N (ω t, ω (t + 1)) from funext fun ω ↦ by simp]
    exact (measurable_augFinMemPairMap P N).comp
      (((Filtration.adapted_piLE (X := fun _ ↦ FinMemHistory Y U N × X × U) t).mono
        (Filtration.piLE.mono (Nat.le_succ t)) le_rfl).prodMk
        (Filtration.adapted_piLE (X := fun _ ↦ FinMemHistory Y U N × X × U) (t + 1)))
  exact pomdp_tdZero_ae_tendsto P N hφ hind hcons hM hα hθ₀_meas hZ_meas hErg

end Corollary1

end Papers.arxiv_2601_00151
