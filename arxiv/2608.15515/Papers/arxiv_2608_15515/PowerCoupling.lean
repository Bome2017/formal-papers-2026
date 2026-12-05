module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.StoppingTimeScoreEnergy
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Power-Coupled Jump Process and Switched Power Supermartingale

Construction of the power-coupled jump pair $(V_t, W_t)$ on `CubePoissonSpace n`, its stopped
Dynkin and localized Duhamel formulas, and the switched power supermartingale comparison
(`arXiv:2608.15515`, Sections 4, 4.2, and 5.1), formalized in Lean with standard Lean axioms:

1. **Power-coupled jump process**: `coupledStep`, `coupledPairStep`, `coupledPairProcess`,
   `coupledPairProcessPre`, `coupledProcess`, `coupledProcessPre`, initial freeze
   `coupledPairProcess_theta`, and first-coordinate marginal equality
   `coupledPairProcess_fst` / `coupledPairProcessPre_fst`.
2. **Stopped Dynkin & localized Duhamel formulas**: `dynkin_coupledPairProcess` and
   `dynkin_coupledPairProcess_duhamel`.
3. **Switched power supermartingale (`prop:power-supermartingale`)**:
   `stoppedPowerMultiplier`, `stoppedPowerMultiplierAt`,
   `supermartingale_stoppedPowerMultiplier_mul_revTransitionOp` ($M_t H_t(W_t)$ is a nonnegative
   supermartingale on $[\theta, T_{\mathrm{o}}]$), `stoppedPowerMultiplier_condTerminal_le`,
   `stoppedPowerMultiplier_integral_le`, and `stoppedPowerMultiplier_weighted_comparison`
   ($\mathbb{E}[\mathbf{1}_A M_{T_{\mathrm{o}}} h(W_{T_{\mathrm{o}}})]
   \le \mathbb{E}[\mathbf{1}_A h(V_{T_{\mathrm{o}}})]$).

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 4, 4.2, and 5.1, Proposition `prop:power-supermartingale`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section PowerCoupling

/-- Single-coordinate jump step for the coupled process $W_t$ given unperturbed state $x$. -/
def coupledStep {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool)
    (_ω : CubePoissonSpace n) (i : Fin n) (s z : ℝ) (x y : Fin n → Bool) : Fin n → Bool :=
  if z ≤ coupledJumpRate T s f δbar active i x then flipCoord y i else y

/-- Definitional unfolding of `coupledStep`. -/
lemma coupledStep_def {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool)
    (ω : CubePoissonSpace n) (i : Fin n) (s z : ℝ) (x y : Fin n → Bool) :
    coupledStep T f δbar active ω i s z x y =
      if z ≤ coupledJumpRate T s f δbar active i x then flipCoord y i else y := rfl

/-- Coupled pair step for $(V_t, W_t)$ on $[\theta, T_{\mathrm{o}}]$, frozen for $s \le \theta$
and switching from active power-coupling to synchronous coupling after $\tau(\omega)$. -/
def coupledPairStep {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (ω : CubePoissonSpace n) (i : Fin n) (s z : ℝ)
    (state : (Fin n → Bool) × (Fin n → Bool)) : (Fin n → Bool) × (Fin n → Bool) :=
  if s ≤ θ then state
  else (revStep T f ω i s z state.1,
    coupledStep T f δbar (decide (s ≤ revStoppingTime T M f θ To ℓ ω)) ω i s z state.1 state.2)

/-- Definitional unfolding of `coupledPairStep`. -/
lemma coupledPairStep_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (ω : CubePoissonSpace n) (i : Fin n) (s z : ℝ)
    (state : (Fin n → Bool) × (Fin n → Bool)) :
    coupledPairStep T M f θ To ℓ δbar ω i s z state =
      if s ≤ θ then state
      else
        let act := decide (s ≤ revStoppingTime T M f θ To ℓ ω)
        (revStep T f ω i s z state.1, coupledStep T f δbar act ω i s z state.1 state.2) :=
  rfl

/-- Right-continuous coupled pair process $(V_t, W_t)$ on $[\theta, T_{\mathrm{o}}]$. -/
def coupledPairProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) :
    (Fin n → Bool) × (Fin n → Bool) :=
  jumpFoldLe T M (fun ω ↦ (reverseProcess T M f θ ω, xθ ω))
    (coupledPairStep T M f θ To ℓ δbar) t ω

/-- Definitional unfolding of `coupledPairProcess`. -/
lemma coupledPairProcess_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) :
    coupledPairProcess T M f θ To ℓ δbar xθ t ω =
      jumpFoldLe T M (fun ω ↦ (reverseProcess T M f θ ω, xθ ω))
        (coupledPairStep T M f θ To ℓ δbar) t ω := rfl

/-- Pre-jump left limit $(V_{t-}, W_{t-})$ of the coupled pair process. -/
def coupledPairProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) :
    (Fin n → Bool) × (Fin n → Bool) :=
  jumpFoldLt T M (fun ω ↦ (reverseProcess T M f θ ω, xθ ω))
    (coupledPairStep T M f θ To ℓ δbar) t ω

/-- Definitional unfolding of `coupledPairProcessPre`. -/
lemma coupledPairProcessPre_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) :
    coupledPairProcessPre T M f θ To ℓ δbar xθ t ω =
      jumpFoldLt T M (fun ω ↦ (reverseProcess T M f θ ω, xθ ω))
        (coupledPairStep T M f θ To ℓ δbar) t ω := rfl

/-- Right-continuous power-coupled process $W_t$. -/
abbrev coupledProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  (coupledPairProcess T M f θ To ℓ δbar xθ t ω).2

/-- Pre-jump left limit $W_{t-}$ of the power-coupled process. -/
abbrev coupledProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω).2

lemma coupledPairProcess_theta {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool) (ω : CubePoissonSpace n) :
    coupledPairProcess T M f θ To ℓ δbar xθ θ ω = (reverseProcess T M f θ ω, xθ ω) :=
  jumpFoldLe_eq_init_of_forall_le T M _ _ θ ω fun p _ hp ↦ by
    rw [coupledPairStep_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]

lemma coupledPairProcess_fst {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t : ℝ} (hθt : θ ≤ t) (To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (ω : CubePoissonSpace n) :
    (coupledPairProcess T M f θ To ℓ δbar xθ t ω).1 = reverseProcess T M f t ω := by
  rw [coupledPairProcess_def, reverseProcess_def]
  exact jumpFoldLe_map T M _ _ _ _ Prod.fst hθt ω
    (congrArg Prod.fst (coupledPairProcess_theta T M f θ To ℓ δbar xθ ω))
    (fun j s z st hs _ ↦ by
      rw [coupledPairStep_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hs (not_lt.mpr hle))])

lemma coupledPairProcessPre_fst {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t : ℝ} (hθt : θ < t) (To ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool) (ω : CubePoissonSpace n) :
    (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω).1 = reverseProcessPre T M f t ω := by
  rw [coupledPairProcessPre_def, reverseProcessPre_def]
  exact jumpFoldLt_map T M _ _ _ _ Prod.fst hθt ω
    (congrArg Prod.fst (coupledPairProcess_theta T M f θ To ℓ δbar xθ ω))
    (fun j s z st hs _ ↦ by
      rw [coupledPairStep_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hs (not_lt.mpr hle))])

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sum_boolCube_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, g x) =
      @Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
  congr 1; exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

private lemma measurable_powerSplitRatio (δbar : ℝ) : Measurable (powerSplitRatio δbar) := by
  have h1 : Measurable (fun y : ℝ ↦ (1 - y ^ δbar) / (1 - y)) :=
    (measurable_const.sub (measurable_id.pow_const δbar)).div (measurable_const.sub measurable_id)
  have h2 : Measurable (fun y : ℝ ↦ (y - y ^ (1 - δbar)) / (y - 1)) :=
    (measurable_id.sub (measurable_id.pow_const (1 - δbar))).div
      (measurable_id.sub measurable_const)
  rw [show powerSplitRatio δbar = fun y ↦ if y < 1 then (1 - y ^ δbar) / (1 - y)
      else if y = 1 then δbar else (y - y ^ (1 - δbar)) / (y - 1) from
    funext fun y ↦ powerSplitRatio_def δbar y]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) h1
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const h2)

private lemma measurable_coupledJumpRate_time {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ)
    (δbar : ℝ) (active : Bool) (i : Fin n) (x : Fin n → Bool) :
    Measurable (fun t : ℝ ↦ coupledJumpRate T t f δbar active i x) := by
  have her : Measurable (fun t : ℝ ↦ heatFlow (T - t) f (flipCoord x i) / heatFlow (T - t) f x) :=
    (continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
      (continuous_heatFlow_sub T f x).measurable
  have hm : Measurable (fun t : ℝ ↦ edgeRatio T t f i x / 2 +
      if active then powerSplitRatio δbar (edgeRatio T t f i x) *
        ((1 - edgeRatio T t f i x) / 2) else 0) := by
    refine (her.div_const 2).add ?_
    cases active
    · simp [measurable_const]
    · exact ((measurable_powerSplitRatio δbar).comp her).mul
        ((measurable_const.sub her).div_const 2)
  rw [show (fun t : ℝ ↦ coupledJumpRate T t f δbar active i x) = fun t ↦
      edgeRatio T t f i x / 2 +
        if active then powerSplitRatio δbar (edgeRatio T t f i x) *
          ((1 - edgeRatio T t f i x) / 2) else 0 from funext fun t ↦ by
    simp [coupledJumpRate_def, edgeRatio_def, powerSplitCoeff_def, scoreCoord_def]]
  exact hm

private lemma measurable_coupledStep_branch {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ)
    (δbar : ℝ) (active : Bool) :
    Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ ×
        ((Fin n → Bool) × (Fin n → Bool)) ↦
      coupledStep T f δbar active q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  classical
  let P := CubePoissonSpace n × Fin n × ℝ × ℝ × ((Fin n → Bool) × (Fin n → Bool))
  have hm_z : Measurable (fun q : P ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_v : Measurable (fun q : P ↦ q.2.2.2.2.2) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm_i : Measurable (fun q : P ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hm_s : Measurable (fun q : P ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_u : Measurable (fun q : P ↦ q.2.2.2.2.1) := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hr : Measurable (fun q : P ↦
      coupledJumpRate T q.2.2.1 f δbar active q.2.1 q.2.2.2.2.1) := by
    rw [show (fun q : P ↦ coupledJumpRate T q.2.2.1 f δbar active q.2.1 q.2.2.2.2.1) =
        fun q ↦ ∑ i : Fin n, ∑ x : Fin n → Bool,
          if q.2.1 = i ∧ q.2.2.2.2.1 = x then
            coupledJumpRate T q.2.2.1 f δbar active i x else 0 from funext fun q ↦ by
      rw [Finset.sum_eq_single q.2.1 (fun i _ hi ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single q.2.2.2.2.1 (fun x _ hx ↦ by simp [hx.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
        ((measurableSet_eq_fun hm_i measurable_const).inter
          (measurableSet_eq_fun hm_u measurable_const))
        ((measurable_coupledJumpRate_time T f δbar active i x).comp hm_s) measurable_const
  exact Measurable.ite (measurableSet_le hm_z hr)
    ((Measurable.of_discrete (f := Function.uncurry (flipCoord (n := n)))).comp
      (hm_v.prodMk hm_i)) hm_v

private lemma measurable_coupledPairStep {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ) :
    Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ ×
        ((Fin n → Bool) × (Fin n → Bool)) ↦
      coupledPairStep T M f θ To ℓ δbar q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let P := CubePoissonSpace n × Fin n × ℝ × ℝ × ((Fin n → Bool) × (Fin n → Bool))
  have hτ := measurable_revStoppingTime T M f hθTo ℓ
  have hm_ω : Measurable (fun q : P ↦ q.1) := measurable_fst
  have hm_i : Measurable (fun q : P ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hm_s : Measurable (fun q : P ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_z : Measurable (fun q : P ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_u : Measurable (fun q : P ↦ q.2.2.2.2.1) := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm_v : Measurable (fun q : P ↦ q.2.2.2.2.2) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have h1 := (measurable_revStep T f).comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk
    (hm_z.prodMk hm_u))))
  change Measurable (fun q : P ↦ if q.2.2.1 ≤ θ then q.2.2.2.2
    else (revStep T f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      coupledStep T f δbar (decide (q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1))
        q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
  have heq : (fun q : P ↦
      coupledStep T f δbar (decide (q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1))
        q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) =
      fun q ↦ if q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 then
        coupledStep T f δbar true q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
      else
        coupledStep T f δbar false q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
    ext q; by_cases hτs : q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 <;> simp [hτs]
  refine Measurable.ite (measurableSet_le hm_s measurable_const) (hm_u.prodMk hm_v)
    (h1.prodMk (heq ▸ Measurable.ite (measurableSet_le hm_s (hτ.comp hm_ω))
      (measurable_coupledStep_branch T f δbar true)
      (measurable_coupledStep_branch T f δbar false)))

private lemma restrictToTime_idem {n : ℕ} (t M : ℝ) (ω : CubePoissonSpace n) :
    restrictToTime t M (restrictToTime t M ω) = restrictToTime t M ω := by
  ext1
  · rfl
  · funext j; ext p; simp only [restrictToTime_def, PointConfig.pts_window, Set.mem_inter_iff]
    tauto

private lemma eq_restrictToTime_of_measurable_revFiltration {n : ℕ} {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {M t : ℝ} {g : CubePoissonSpace n → α}
    (hg : @Measurable (CubePoissonSpace n) α (revFiltration n M t) _ g) (ω : CubePoissonSpace n) :
    g (restrictToTime t M ω) = g ω := by
  have hA : MeasurableSet[revFiltration n M t] (g ⁻¹' {g ω}) :=
    hg (measurableSet_singleton (g ω))
  have hle : revFiltration n M t ≤ MeasurableSpace.comap (restrictToTime t M) inferInstance := by
    rw [revFiltration_apply, revSigma_def]
    refine sup_le ((measurable_fst.comp (comap_measurable (restrictToTime t M))).comap_le)
      (iSup_le fun i ↦ (((measurable_pi_apply i).comp measurable_snd).comp
        (comap_measurable (restrictToTime t M))).comap_le)
  obtain ⟨B, _, hBeq⟩ := hle _ hA
  have hmem : ω ∈ restrictToTime t M ⁻¹' B := hBeq.symm ▸ (rfl : g ω = g ω)
  have hmem2 : restrictToTime t M ω ∈ restrictToTime t M ⁻¹' B := by
    change restrictToTime t M (restrictToTime t M ω) ∈ B; rw [restrictToTime_idem]; exact hmem
  rw [hBeq] at hmem2; exact hmem2

lemma measurable_coupledPairProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      coupledPairProcess T M f θ To ℓ δbar xθ p.1 p.2) :=
  measurable_jumpFoldLe T M _ _
    (((measurable_reverseProcess_revFiltration T M f θ).mono (revSigma_le n M θ) le_rfl).prodMk
      (hxθ_meas.mono (revSigma_le n M θ) le_rfl))
    (measurable_coupledPairStep T M f hθTo ℓ δbar)

/-- Filtration adaptedness of $(V_t, W_t)$ at $t \in [\theta, T_{\mathrm{o}}]$. -/
lemma measurable_coupledPairProcess_revFiltration {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ) :
    @Measurable (CubePoissonSpace n) ((Fin n → Bool) × (Fin n → Bool)) (revFiltration n M t) _
      (coupledPairProcess T M f θ To ℓ δbar xθ t) := by
  have hθTo : θ ≤ To := hθt.trans htTo
  have hx₀_meas : Measurable (fun ω ↦ (reverseProcess T M f θ ω, xθ ω)) :=
    ((measurable_reverseProcess_revFiltration T M f θ).mono (revSigma_le n M θ) le_rfl).prodMk
      (hxθ_meas.mono (revSigma_le n M θ) le_rfl)
  refine measurable_jumpFoldLe_revFiltration T M _ _ hx₀_meas
    (measurable_coupledPairStep T M f hθTo ℓ δbar) (fun ω ↦ ?_) (fun ω j s' z' y hs' ↦ ?_)
  · ext1
    · rw [reverseProcess_def]
      exact jumpFoldLe_restrictToTime_eq T M (fun ω ↦ ω.1) (revStep T f) hθt ω rfl
        (fun _ _ _ _ _ ↦ rfl)
    · exact eq_restrictToTime_of_measurable_revFiltration
        (hxθ_meas.mono ((revFiltration n M).mono hθt) le_rfl) ω
  · dsimp only [coupledPairStep]
    by_cases hs'θ : s' ≤ θ
    · simp [hs'θ]
    · simp only [hs'θ, ↓reduceIte]
      have hiff : s' ≤ revStoppingTime T M f θ To ℓ (restrictToTime t M ω) ↔
          s' ≤ revStoppingTime T M f θ To ℓ ω := by
        conv_lhs => rw [← le_min_iff.trans (and_iff_left hs'),
          min_revStoppingTime_restrictToTime_eq T M f hθt htTo ℓ, restrictToTime_idem]
        conv_rhs => rw [← le_min_iff.trans (and_iff_left hs'),
          min_revStoppingTime_restrictToTime_eq T M f hθt htTo ℓ]
      simp only [hiff, revStep_def, coupledStep_def]

/-- Stopped Dynkin identity for the coupled pair process $(V_t, W_t)$ on
$[\theta, T_{\mathrm{o}}]$. -/
theorem dynkin_coupledPairProcess {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ_bounds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ To)
    (hτ₁_meas : Measurable τ₁) (hτ₂_meas : Measurable τ₂)
    (hτ_past : ∀ i s z ω, s ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M →
      (s ≤ τ₁ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔ s ≤ τ₁ ω) ∧
      (s ≤ τ₂ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔ s ≤ τ₂ ω))
    (w : CubePoissonSpace n → ℝ) (hw_meas : Measurable w) (hw_bdd : ∃ C_w, ∀ ω, |w ω| ≤ C_w)
    (hw_past : ∀ i s z ω, s ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M → τ₁ ω < s → s ≤ τ₂ ω →
      w (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = w ω)
    (h h' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh : ∀ y, ∀ t ∈ Set.Icc θ To, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y, ContinuousOn (fun t ↦ h' t y) (Set.Icc θ To)) :
    ∫ ω, w ω * (h (τ₂ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₂ ω) ω) -
        h (τ₁ ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τ₁ ω) ω))
        ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc θ To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (h' t (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω) +
          jointGen T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω))
            (fun u v ↦ h t (u, v)) (reverseProcessPre T M f t ω)
            (coupledProcessPre T M f θ To ℓ δbar xθ t ω)) else 0)
        ∂(cubePoissonMeasure μ₀ T M) := by
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have hToT : To ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hx₀_meas : Measurable (fun ω ↦ (reverseProcess T M f θ ω, xθ ω)) :=
    ((measurable_reverseProcess_revFiltration T M f θ).mono (revSigma_le n M θ) le_rfl).prodMk
      (hxθ_meas.mono (revSigma_le n M θ) le_rfl)
  have hx₀_past : ∀ i s z ω, s ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M →
      (reverseProcess T M f θ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))),
        xθ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))) =
      (reverseProcess T M f θ ω, xθ ω) := fun i s z ω hs _ ↦ by
    ext1
    · exact reverseProcess_eq_of_insertPt_gt T M f hs.1 i z ω
    · exact (mem_of_revFiltration_insertPt hs.1
        (hxθ_meas (measurableSet_singleton (xθ ω))) i z ω).mpr rfl
  have hstep_past : ∀ i s z ω j s' z' y, s ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M → s' ≤ s →
      coupledPairStep T M f θ To ℓ δbar
        (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) j s' z' y =
      coupledPairStep T M f θ To ℓ δbar ω j s' z' y := by
    intro i s z ω j s' z' y hs hz hs's; dsimp only [coupledPairStep]
    by_cases hs'θ : s' ≤ θ
    · simp [hs'θ]
    · simp only [hs'θ, ↓reduceIte]
      have hs'Ioc : s' ∈ Set.Ioc θ To := ⟨lt_of_not_ge hs'θ, hs's.trans hs.2⟩
      have hiff : s' ≤ revStoppingTime T M f θ To ℓ
          (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔
          s' ≤ revStoppingTime T M f θ To ℓ ω := by
        rcases eq_or_lt_of_le hs's with rfl | hs's_lt
        · exact revStoppingTime_past_iff T M f hθTo hs z i ℓ ω
        · rw [← not_lt, ← not_lt]; refine not_congr ?_
          rw [revStoppingTime_lt_iff T M f hθTo hs'Ioc.2,
            revStoppingTime_lt_iff T M f hθTo hs'Ioc.2]
          exact exists_congr fun r ↦ and_congr_right fun hr ↦ by
            rw [reverseProcess_eq_of_insertPt_gt T M f (hr.2.trans hs's_lt)]
      simp only [hiff, revStep_def, coupledStep_def]
  have hdyn := dynkin_jumpFold_between μ₀ hθ0 hToT hMpos
    (fun ω ↦ (reverseProcess T M f θ ω, xθ ω)) (coupledPairStep T M f θ To ℓ δbar) hx₀_meas
    (measurable_coupledPairStep T M f hθTo ℓ δbar) hx₀_past hstep_past τ₁ τ₂ hτ_bounds
    hτ₁_meas hτ₂_meas hτ_past w hw_meas hw_bdd hw_past h h' hh hh'_cont
  refine hdyn.trans (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
    integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  by_cases hcond : τ₁ ω < t ∧ t ≤ τ₂ ω
  · simp only [eq_true hcond, ite_true]; congr 2
    have hfst := coupledPairProcessPre_fst T M f ht.1 To ℓ δbar xθ ω
    have hMv : ∀ i, revJumpRate T t f i (reverseProcessPre T M f t ω) ≤ M := fun i ↦
      (revJumpRate_le ha0 ha1 hT ht.2 hf i _).trans
        ((half_le_self (zero_lt_one.trans hk1).le).trans hM)
    have hMw : ∀ i, coupledJumpRate T t f δbar (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) i
        (reverseProcessPre T M f t ω) ≤ M :=
      fun i ↦ (coupledJumpRate_le ha0 ha1 hT ht.2 hf hδ0 _ i _).trans hM
    refine Eq.trans ?_ (integral_Ioc_jump_eq_jointGen hf (ht.2.trans hToT) hδ0 hδ1
      (decide (t ≤ revStoppingTime T M f θ To ℓ ω)) (fun u v ↦ h t (u, v))
      (reverseProcessPre T M f t ω) (coupledProcessPre T M f θ To ℓ δbar xθ t ω) hMv hMw)
    refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    dsimp only [coupledPairStep, coupledStep]
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd ht.1 (not_lt.mpr hle)), revStep_def,
      ← coupledPairProcessPre_def T M f θ To ℓ δbar xθ t ω,
      ← Prod.eta (coupledPairProcessPre T M f θ To ℓ δbar xθ t ω), hfst]
  · simp [hcond]

/-- Stopped Duhamel discrepancy identity on $[\theta, T_{\mathrm{o}}]$. -/
theorem dynkin_coupledPairProcess_duhamel {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    (φ : (Fin n → Bool) → ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    ∫ ω in A, (φ (coupledProcess T M f θ To ℓ δbar xθ To ω) -
        duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (xθ ω))
        ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc θ To, ∫ ω in A,
        (if t ≤ revStoppingTime T M f θ To ℓ ω then
          perturbGen T t f δbar (duhamelVal a To T t f φ)
            (reverseProcessPre T M f t ω) (coupledProcessPre T M f θ To ℓ δbar xθ t ω)
        else 0) ∂(cubePoissonMeasure μ₀ T M) := by
  have hAm := revSigma_le n M θ A hA
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hcont_sync : ∀ u v, ContinuousOn
      (fun s ↦ -(syncJointGen T s f (duhamelVal a To T s f φ) u v)) (Set.Icc θ To) :=
    fun u v ↦ ContinuousOn.neg (continuousOn_iff_continuous_domRestrict.mpr (by
      simp only [syncJointGen_def]
      have hcont_du : ∀ x y, Continuous (fun s : Set.Icc θ To ↦ duhamelVal a To T s.1 f φ x y) :=
        fun x y ↦ continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
          (hasDerivAt_duhamelVal ha0 ha1 hT hs.2 hf φ x y).continuousAt.comp_of_eq
            continuousAt_subtype_val rfl
      refine continuous_const.mul (continuous_sum_univ Finset.univ _ fun i _ ↦
        (continuous_edgeRatio_subtype hToT.le hf i u).mul
          ((hcont_du (flipCoord u i) (flipCoord v i)).sub (hcont_du u v)))))
  have hdyn := dynkin_coupledPairProcess μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hδ0 hδ1 xθ hxθ_meas
    (fun _ ↦ θ) (fun _ ↦ To) (fun _ ↦ ⟨le_rfl, hθTo, le_rfl⟩)
    measurable_const measurable_const (fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    (A.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hAm)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
    (fun i s z ω hs _ _ _ ↦ by
      by_cases hω : ω ∈ A
      · simp [hω, (mem_of_revFiltration_insertPt hs.1 hA i z ω).mpr hω]
      · have hω' : (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ∉ A :=
          fun h ↦ hω ((mem_of_revFiltration_insertPt hs.1 hA i z ω).mp h)
        simp [hω, hω'])
    (fun s p ↦ duhamelVal a To T s f φ p.1 p.2)
    (fun s p ↦ -(syncJointGen T s f (duhamelVal a To T s f φ) p.1 p.2))
    (fun ⟨u, v⟩ t ht ↦ hasDerivAt_duhamelVal ha0 ha1 hT ht.2 hf φ u v)
    (fun ⟨u, v⟩ ↦ hcont_sync u v)
  rw [← show (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω *
      (duhamelVal a To T To f φ (coupledPairProcess T M f θ To ℓ δbar xθ To ω).1
        (coupledProcess T M f θ To ℓ δbar xθ To ω) -
       duhamelVal a To T θ f φ (coupledPairProcess T M f θ To ℓ δbar xθ θ ω).1
        (coupledProcess T M f θ To ℓ δbar xθ θ ω)) ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, (φ (coupledProcess T M f θ To ℓ δbar xθ To ω) -
        duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (xθ ω))
        ∂(cubePoissonMeasure μ₀ T M) from by
      rw [← integral_indicator hAm]; congr 1; ext ω
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, one_mul, duhamelVal_To ha0 ha1 hT hf,
          coupledProcess, coupledPairProcess_theta]
      · simp [hω], hdyn]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [← integral_indicator hAm]; congr 1; ext ω
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, ht.1, ht.2, and_self, ↓reduceIte, one_mul]
    rw [jointGen_def, coupledPairProcessPre_fst T M f ht.1 To ℓ δbar xθ ω,
      show (fun u v ↦ duhamelVal a To T t f φ (u, v).1 (u, v).2) =
        duhamelVal a To T t f φ from rfl]
    by_cases hτ : t ≤ revStoppingTime T M f θ To ℓ ω
    · simp only [hτ, decide_true, ↓reduceIte]; ring
    · simp only [hτ, decide_false, Bool.false_eq_true, ↓reduceIte]; ring
  · simp [hω]

/-- Stopped power-coupling exponential multiplier at time $t \in [\theta, T_{\mathrm{o}}]$. -/
def stoppedPowerMultiplierAt {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (ω : CubePoissonSpace n) : ℝ :=
  let τ := revStoppingTime T M f θ To ℓ ω
  powerMultiplier T θ t f δbar (revLogDensity T τ f (reverseProcess T M f τ ω))
    (decide (t ≤ τ)) (xθ ω) (reverseProcess T M f t ω)
    (coupledProcess T M f θ To ℓ δbar xθ t ω)

/-- Definitional unfolding of `stoppedPowerMultiplierAt`. -/
lemma stoppedPowerMultiplierAt_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (ω : CubePoissonSpace n) :
    stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω =
      let τ := revStoppingTime T M f θ To ℓ ω
      powerMultiplier T θ t f δbar (revLogDensity T τ f (reverseProcess T M f τ ω))
        (decide (t ≤ τ)) (xθ ω) (reverseProcess T M f t ω)
        (coupledProcess T M f θ To ℓ δbar xθ t ω) := rfl

/-- Stopped power-coupling exponential multiplier at terminal time $T_{\mathrm{o}}$. -/
def stoppedPowerMultiplier {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (ω : CubePoissonSpace n) : ℝ :=
  stoppedPowerMultiplierAt T M f θ To To ℓ δbar xθ ω

/-- Definitional unfolding of `stoppedPowerMultiplier`. -/
lemma stoppedPowerMultiplier_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (ω : CubePoissonSpace n) :
    stoppedPowerMultiplier T M f θ To ℓ δbar xθ ω =
      let τ := revStoppingTime T M f θ To ℓ ω
      powerMultiplier T θ To f δbar (revLogDensity T τ f (reverseProcess T M f τ ω))
        (decide (To ≤ τ)) (xθ ω) (reverseProcess T M f To ω)
        (coupledProcess T M f θ To ℓ δbar xθ To ω) := rfl

lemma stoppedPowerMultiplierAt_nonneg {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ t To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool) (ω : CubePoissonSpace n) :
    0 ≤ stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω :=
  (powerMultiplier_pos _ _ _ _ _ _ _ _ _ _).le

lemma stoppedPowerMultiplierAt_theta {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (ω : CubePoissonSpace n) :
    stoppedPowerMultiplierAt T M f θ θ To ℓ δbar xθ ω =
      powerMultiplier T θ θ f δbar 0 true (xθ ω) (reverseProcess T M f θ ω) (xθ ω) := by
  have hθτ : θ ≤ revStoppingTime T M f θ To ℓ ω := (revStoppingTime_bounds T M f hθTo ℓ ω).1
  dsimp only [stoppedPowerMultiplierAt_def]
  rw [decide_eq_true hθτ, coupledProcess, coupledPairProcess_theta,
    powerMultiplier_def, powerGap_def, powerMultiplier_def, powerGap_def]
  simp only [↓reduceIte]

private lemma measurable_stopped_eval {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {θ To : ℝ} (τ : Ω → ℝ)
    (hτ_meas : Measurable τ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To) (Z : ℝ → Ω → α)
    (hZ_meas : Measurable (fun p : ℝ × Ω ↦ Z p.1 p.2)) (g : ℝ → α → ℝ)
    (hg_cont : ∀ y : α, ContinuousOn (fun s ↦ g s y) (Set.Icc θ To)) :
    Measurable (fun ω ↦ g (τ ω) (Z (τ ω) ω)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hZτ : Measurable (fun ω ↦ Z (τ ω) ω) := hZ_meas.comp (hτ_meas.prodMk measurable_id)
  rw [show (fun ω ↦ g (τ ω) (Z (τ ω) ω)) = fun ω ↦ ∑ y : α,
      if Z (τ ω) ω = y then (if τ ω ∈ Set.Icc θ To then g (τ ω) y else 0) else 0 from
    funext fun ω ↦ by simp [hτ_bds ω]]
  exact Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
    (measurableSet_eq_fun hZτ measurable_const)
    ((measurable_clamp_Icc θ To g hg_cont).comp (hτ_meas.prodMk measurable_const)) measurable_const

private lemma integrable_stopped_eval {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {θ To : ℝ} (τ : Ω → ℝ) (hτ_meas : Measurable τ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To)
    (Z : ℝ → Ω → α) (hZ_meas : Measurable (fun p : ℝ × Ω ↦ Z p.1 p.2))
    (g : ℝ → α → ℝ) (hg_cont : ∀ y : α, ContinuousOn (fun s ↦ g s y) (Set.Icc θ To)) :
    Integrable (fun ω ↦ g (τ ω) (Z (τ ω) ω)) μ := by
  obtain ⟨C, hC⟩ := exists_bound_clamp_Icc θ To g hg_cont
  exact Integrable.of_bound
    (measurable_stopped_eval τ hτ_meas hτ_bds Z hZ_meas g hg_cont).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, hτ_bds ω] using hC (τ ω) (Z (τ ω) ω))

private lemma integral_indicator_one_mul_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Set Ω} (hAm : MeasurableSet A) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * (f ω - g ω) ∂μ) =
      (∫ ω in A, f ω ∂μ) - ∫ ω in A, g ω ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← integral_indicator hAm]
  congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]

private lemma continuous_powerCoordDefect_subtype {n : ℕ} {T θ To : ℝ} (hToT : To ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (δbar : ℝ) (i : Fin n) (u : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ To ↦ powerCoordDefect δbar (edgeRatio T s.1 f i u)) := by
  have her := continuous_edgeRatio_subtype (a := θ) hToT hf i u
  have hY : ∀ s : Set.Icc θ To, 0 < edgeRatio T s.1 f i u :=
    fun s ↦ edgeRatio_pos hf (s.2.2.trans hToT) i u
  simp only [powerCoordDefect_def]
  exact continuous_const.mul ((continuous_const.add (continuous_const.mul her)).sub
    (her.rpow_const fun s ↦ Or.inl (hY s).ne'))

private lemma continuousOn_powerSplitRatio {δbar : ℝ} (hδ0 : 0 ≤ δbar) :
    ContinuousOn (powerSplitRatio δbar) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hp
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ ?_
    simp only [powerSplitRatio_def, Real.rpow_zero, sub_self, zero_div, sub_zero, Real.rpow_one]
    split_ifs <;> rfl
  · intro y hy
    rcases lt_trichotomy y 1 with hlt | rfl | hgt
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun z : ℝ ↦ (1 - z ^ δbar) / (1 - z)) y :=
        ((continuousAt_const.sub (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hlt.ne'))
      exact h1.congr (eventually_of_mem (Iio_mem_nhds hlt) fun z (hz : z < 1) ↦ by simp [hz])
    · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      have hdL : HasDerivAt (fun x : ℝ ↦ x ^ δbar) δbar 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := δbar) (x := (1 : ℝ)) (Or.inl one_ne_zero)
      have hL : Tendsto (powerSplitRatio δbar) (nhdsWithin 1 (Set.Iio 1)) (nhds δbar) :=
        ((hasDerivAt_iff_tendsto_slope.mp hdL).mono_left
          (nhdsWithin_mono 1 (s := Set.Iio 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne)).congr'
            (eventually_nhdsWithin_of_forall fun z (hz : z < 1) ↦ by
              simp only [slope_def_field, Real.one_rpow, powerSplitRatio_def, hz, ↓reduceIte]
              rw [← neg_div_neg_eq (1 - z ^ δbar) (1 - z)]; ring_nf)
      have hdR : HasDerivAt (fun x : ℝ ↦ x - x ^ (1 - δbar)) δbar 1 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 (1 : ℝ) := hasDerivAt_id (1 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (1 - δbar)) (1 - δbar) (1 : ℝ) := by
          simpa using Real.hasDerivAt_rpow_const (p := 1 - δbar) (x := (1 : ℝ)) (Or.inl one_ne_zero)
        convert h1.sub h2 using 1; ring
      have hR : Tendsto (powerSplitRatio δbar) (nhdsWithin 1 (Set.Ioi 1)) (nhds δbar) :=
        ((hasDerivAt_iff_tendsto_slope.mp hdR).mono_left
          (nhdsWithin_mono 1 (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne')).congr'
            (eventually_nhdsWithin_of_forall fun z (hz : 1 < z) ↦ by
              simp only [slope_def_field, sub_self, sub_zero, Real.one_rpow, powerSplitRatio_def,
                lt_asymm hz, ne_of_gt hz, ↓reduceIte])
      obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
      obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
      simp only [powerSplitRatio_def, lt_irrefl, ↓reduceIte]
      rcases lt_trichotomy z 1 with hlt | rfl | hgt
      · exact hB₁ hlt (lt_of_lt_of_le hz (min_le_left _ _))
      · simpa using hε
      · exact hB₂ hgt (lt_of_lt_of_le hz (min_le_right _ _))
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun z : ℝ ↦ (z - z ^ (1 - δbar)) / (z - 1)) y :=
        ((continuousAt_id.sub (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hgt.ne'))
      refine h1.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : 1 < z) ↦ ?_)
      simp only [powerSplitRatio_def, lt_asymm hz, ne_of_gt hz, ↓reduceIte]

private lemma continuous_powerSplitCoeff_subtype {n : ℕ} {T θ To : ℝ} (hToT : To ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0 ≤ δbar)
    (i : Fin n) (u : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ To ↦ powerSplitCoeff T s.1 f δbar i u) := by
  have hpr : Continuous (fun s : Set.Icc θ To ↦ powerSplitRatio δbar (edgeRatio T s.1 f i u)) :=
    (continuousOn_powerSplitRatio hδ0).comp_continuous
      (continuous_edgeRatio_subtype (a := θ) hToT hf i u)
      (fun s ↦ edgeRatio_pos hf (s.2.2.trans hToT) i u)
  rw [show (fun s : Set.Icc θ To ↦ powerSplitCoeff T s.1 f δbar i u) =
      fun s : Set.Icc θ To ↦ powerSplitRatio δbar (edgeRatio T s.1 f i u) from
    funext fun _ ↦ powerSplitCoeff_def _ _ _ _ _ _]
  exact hpr

private lemma continuousOn_powerMul_joint {n : ℕ} {T θ To : ℝ} (hToT : To < T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0 ≤ δbar)
    (active : Bool) (xθ_val : Fin n → Bool) (H : ℝ → (Fin n → Bool) → ℝ)
    (hH_cont : ∀ v, Continuous (fun s : Set.Icc θ To ↦ H s.1 v))
    (extra : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hextra : ∀ p, ContinuousOn (fun s ↦ extra s p) (Set.Icc θ To)) :
    ∀ p : (Fin n → Bool) × (Fin n → Bool), ContinuousOn (fun s ↦
      powerMultiplier T θ s f δbar 0 active xθ_val p.1 p.2 * extra s p -
      jointGen T s f δbar active (fun u v ↦
        powerMultiplier T θ s f δbar 0 active xθ_val u v * H s v) p.1 p.2) (Set.Icc θ To) := by
  intro ⟨u, v⟩
  have hpm : ∀ a b, Continuous (fun s : Set.Icc θ To ↦
      powerMultiplier T θ s.1 f δbar 0 active xθ_val a b) := fun a b ↦
    continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
      (hasDerivAt_powerMultiplier hf (hs.2.trans hToT.le) δbar 0 active xθ_val a
        b).continuousAt.comp_of_eq continuousAt_subtype_val rfl
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  dsimp only [jointGen_def, syncJointGen_def, perturbGen_def, diffXY_def, diffY_def]
  refine ((hpm u v).mul (continuousOn_iff_continuous_domRestrict.mp (hextra (u, v)))).sub
    ((continuous_const.mul (continuous_sum_univ Finset.univ _ fun i _ ↦
      (continuous_edgeRatio_subtype hToT.le hf i u).mul
        (((hpm (flipCoord u i) (flipCoord v i)).mul (hH_cont (flipCoord v i))).sub
          ((hpm u v).mul (hH_cont v))))).add ?_)
  cases active
  · simp [continuous_const]
  · simp only [↓reduceIte]
    refine continuous_sum_univ Finset.univ _ fun i _ ↦ ?_
    have hsc : Continuous (fun s : Set.Icc θ To ↦ scoreCoord T s.1 f i u) := by
      simp only [scoreCoord_def]
      exact (continuous_const.sub (continuous_edgeRatio_subtype hToT.le hf i u)).div_const 2
    have hA : Continuous (fun s : Set.Icc θ To ↦
        powerMultiplier T θ s.1 f δbar 0 true xθ_val u (flipCoord v i) * H s.1 (flipCoord v i) -
          powerMultiplier T θ s.1 f δbar 0 true xθ_val u v * H s.1 v) :=
      ((hpm u (flipCoord v i)).mul (hH_cont (flipCoord v i))).sub ((hpm u v).mul (hH_cont v))
    have hB : Continuous (fun s : Set.Icc θ To ↦
        powerMultiplier T θ s.1 f δbar 0 true xθ_val (flipCoord u i) (flipCoord v i) *
            H s.1 (flipCoord v i) -
          powerMultiplier T θ s.1 f δbar 0 true xθ_val (flipCoord u i) v * H s.1 v) :=
      ((hpm (flipCoord u i) (flipCoord v i)).mul (hH_cont (flipCoord v i))).sub
        ((hpm (flipCoord u i) v).mul (hH_cont v))
    have hbr : Continuous (fun s : Set.Icc θ To ↦
        scoreCoord T s.1 f i u *
          if 0 < scoreCoord T s.1 f i u then
            powerMultiplier T θ s.1 f δbar 0 true xθ_val u (flipCoord v i) * H s.1 (flipCoord v i) -
              powerMultiplier T θ s.1 f δbar 0 true xθ_val u v * H s.1 v
          else
            powerMultiplier T θ s.1 f δbar 0 true xθ_val (flipCoord u i) (flipCoord v i) *
                H s.1 (flipCoord v i) -
              powerMultiplier T θ s.1 f δbar 0 true xθ_val (flipCoord u i) v * H s.1 v) := by
      simp_rw [mul_ite]
      refine Continuous.if (fun s hs ↦ ?_) (hsc.mul hA) (hsc.mul hB)
      simp [(frontier_lt_subset_eq continuous_const hsc hs).symm]
    exact ((continuous_powerSplitCoeff_subtype hToT.le hf hδ0 i u).mul hbr).congr fun s ↦ by
      dsimp only [Pi.mul_apply]; ring

lemma measurable_stoppedPowerMultiplierAt_revFiltration {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (hToT : To ≤ T)
    (hf : ∀ z, 0 < f z) (ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ) :
    @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ) := by
  have hθTo : θ ≤ To := hθt.trans htTo
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
  have hτ_min : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) := by
    rw [show (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) =
        (revStoppingTime T M f θ t ℓ) ∘ restrictToTime t M from
      funext fun ω ↦ min_revStoppingTime_restrictToTime_eq T M f hθt htTo ℓ ω]
    exact (measurable_revStoppingTime T M f hθt ℓ).comp
      (measurable_restrictToTime_revFiltration n M t)
  have ht_le_iff : ∀ ω, t ≤ revStoppingTime T M f θ To ℓ ω ↔
      t ≤ min (revStoppingTime T M f θ To ℓ ω) t := fun ω ↦
    ⟨fun h ↦ le_min h le_rfl, fun h ↦ (le_min_iff.mp h).1⟩
  have hdec : @Measurable (CubePoissonSpace n) Bool (revFiltration n M t) _
      (fun ω ↦ decide (t ≤ revStoppingTime T M f θ To ℓ ω)) := by
    rw [show (fun ω ↦ decide (t ≤ revStoppingTime T M f θ To ℓ ω)) =
        fun ω ↦ if t ≤ min (revStoppingTime T M f θ To ℓ ω) t then true else false from
      funext fun ω ↦ by
        by_cases h : t ≤ revStoppingTime T M f θ To ℓ ω
        · simp [h]
        · simp [h, mt (ht_le_iff ω).mpr h]]
    exact Measurable.ite (measurableSet_le measurable_const hτ_min)
      measurable_const measurable_const
  have hV_τ_min : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _
      (fun ω ↦ reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t) ω) := by
    rw [show (fun ω ↦ reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t) ω) =
        fun ω ↦ reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t)
          (restrictToTime t M ω) from funext fun ω ↦
      (jumpFoldLe_restrictToTime_eq T M (fun ω ↦ ω.1) (revStep T f)
        (min_le_right _ _) ω rfl (fun _ _ _ _ _ ↦ rfl)).symm]
    exact (measurable_reverseProcess T M f).comp
      (hτ_min.prodMk (measurable_restrictToTime_revFiltration n M t))
  have hFτ : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (fun ω ↦ if t ≤ min (revStoppingTime T M f θ To ℓ ω) t then 0 else
        revLogDensity T (min (revStoppingTime T M f θ To ℓ ω) t) f
          (reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t) ω)) := by
    refine Measurable.ite (measurableSet_le measurable_const hτ_min) measurable_const ?_
    rw [show (fun ω ↦ revLogDensity T (min (revStoppingTime T M f θ To ℓ ω) t) f
          (reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t) ω)) =
        fun ω ↦ revLogDensity T (min (revStoppingTime T M f θ To ℓ ω) t) f
          (reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t)
            (restrictToTime t M ω)) from funext fun ω ↦ by
      rw [reverseProcess_def, reverseProcess_def, jumpFoldLe_restrictToTime_eq T M
        (fun ω ↦ ω.1) (revStep T f) (min_le_right _ _) ω rfl (fun _ _ _ _ _ ↦ rfl)]]
    refine measurable_stopped_eval (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) hτ_min
      (fun ω ↦ ⟨le_min (revStoppingTime_bounds T M f hθTo ℓ ω).1 hθt, min_le_right _ _⟩)
      (fun r ω ↦ reverseProcess T M f r (restrictToTime t M ω))
      ((measurable_reverseProcess T M f).comp (measurable_fst.prodMk
        ((measurable_restrictToTime_revFiltration n M t).comp measurable_snd)))
      (fun s y ↦ revLogDensity T s f y) (fun y ↦ continuousOn_iff_continuous_domRestrict.mpr
        (((continuous_heatFlow_sub T f y).comp continuous_subtype_val).log fun s ↦
          (heatFlow_pos hf (sub_nonneg.mpr ((s.2.2.trans htTo).trans hToT)) y).ne'))
  have hxθ_t : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _ xθ :=
    hxθ_meas.mono ((revFiltration n M).mono hθt) le_rfl
  have hVt := measurable_reverseProcess_revFiltration T M f t
  have hWt : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _
      (coupledProcess T M f θ To ℓ δbar xθ t) :=
    measurable_snd.comp (measurable_coupledPairProcess_revFiltration T M f hθt htTo ℓ δbar xθ
      hxθ_meas)
  have hpm_cont : ∀ (act : Bool) (x₀ u v : Fin n → Bool),
      Continuous (fun Fstar : ℝ ↦ powerMultiplier T θ t f δbar Fstar act x₀ u v) := by
    intro act x₀ u v; simp only [powerMultiplier_def, powerGap_def]; cases act
    · exact Real.continuous_exp.comp (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const)))
    · exact Real.continuous_exp.comp continuous_const
  rw [show stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ = fun ω ↦
      ∑ act : Bool, ∑ x₀ : Fin n → Bool, ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
        if decide (t ≤ revStoppingTime T M f θ To ℓ ω) = act then if xθ ω = x₀ then
          if reverseProcess T M f t ω = u then
            if coupledProcess T M f θ To ℓ δbar xθ t ω = v then
              powerMultiplier T θ t f δbar
                (if t ≤ min (revStoppingTime T M f θ To ℓ ω) t then 0 else
                  revLogDensity T (min (revStoppingTime T M f θ To ℓ ω) t) f
                    (reverseProcess T M f (min (revStoppingTime T M f θ To ℓ ω) t) ω))
                act x₀ u v else 0 else 0 else 0 else 0 from funext fun ω ↦ by
      rw [Finset.sum_eq_single (decide (t ≤ revStoppingTime T M f θ To ℓ ω))
          (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (xθ ω) (fun b _ hb ↦ by simp [hb.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (reverseProcess T M f t ω) (fun b _ hb ↦ by simp [hb.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (coupledProcess T M f θ To ℓ δbar xθ t ω)
          (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, stoppedPowerMultiplierAt_def]
      by_cases htτ : t ≤ revStoppingTime T M f θ To ℓ ω
      · simp [htτ, powerMultiplier_def, powerGap_def]
      · simp [htτ, min_eq_left (lt_of_not_ge htτ).le]]
  exact Finset.measurable_sum Finset.univ fun act _ ↦ Finset.measurable_sum Finset.univ fun x₀ _ ↦
    Finset.measurable_sum Finset.univ fun u _ ↦ Finset.measurable_sum Finset.univ fun v _ ↦
      Measurable.ite (measurableSet_eq_fun hdec measurable_const)
        (Measurable.ite (measurableSet_eq_fun hxθ_t measurable_const)
          (Measurable.ite (measurableSet_eq_fun hVt measurable_const)
            (Measurable.ite (measurableSet_eq_fun hWt measurable_const)
              ((hpm_cont act x₀ u v).measurable.comp hFτ) measurable_const)
            measurable_const) measurable_const) measurable_const

lemma integrable_stoppedPowerMultiplierAt {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M : ℝ} {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To)
    (hToT : To ≤ T) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) {δbar : ℝ}
    (hδ0 : 0 ≤ δbar) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ) :
    Integrable (stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ)
      (cubePoissonMeasure μ₀ T M) := by
  have hθTo : θ ≤ To := hθt.trans htTo
  set fmin := Finset.univ.inf' Finset.univ_nonempty f
  set fmax := Finset.univ.sup' Finset.univ_nonempty f
  have hfmin_pos : 0 < fmin := (Finset.lt_inf'_iff _).mpr fun x _ ↦ hf x
  have hfmax_pos : 0 < fmax := hfmin_pos.trans_le ((Finset.inf'_le f
    (Finset.mem_univ default)).trans (Finset.le_sup' f (Finset.mem_univ default)))
  have hF_bdd : ∀ r ∈ Set.Icc θ To, ∀ z,
      |revLogDensity T r f z| ≤ max (|Real.log fmin|) (|Real.log fmax|) := by
    intro r hr z
    have hρ : |Real.exp (-(T - r))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hr.2.trans hToT)))
    have hsum1 : ∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-(T - r))) z y = 1 := by
      convert BooleanFunction.sum_noiseKernel_right (Real.exp (-(T - r))) z
    have hlo : fmin ≤ heatFlow (T - r) f z := by
      rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← one_mul fmin, ← hsum1,
        Finset.sum_mul, ← sum_boolCube_eq]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le f (Finset.mem_univ y)) (BooleanFunction.noiseKernel_nonneg hρ z y)
    have hhi : heatFlow (T - r) f z ≤ fmax := by
      rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← one_mul fmax, ← hsum1,
        Finset.sum_mul, ← sum_boolCube_eq]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' f (Finset.mem_univ y)) (BooleanFunction.noiseKernel_nonneg hρ z y)
    rw [revLogDensity_def, abs_le]
    refine ⟨?_, (Real.log_le_log (heatFlow_pos hf (sub_nonneg.mpr (hr.2.trans hToT)) z) hhi).trans
      ((le_abs_self _).trans (le_max_right _ _))⟩
    exact (neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (Real.log_le_log hfmin_pos hlo))
  set B := max (|Real.log fmin|) (|Real.log fmax|)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmeas : Measurable (stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ) :=
    (measurable_stoppedPowerMultiplierAt_revFiltration T M f hθt htTo hToT hf ℓ δbar xθ
      hxθ_meas).mono (revSigma_le n M t) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (2 * (1 + δbar) * B))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stoppedPowerMultiplierAt_nonneg _ _ _ _ _ _ _ _ _ _)]
  simp only [stoppedPowerMultiplierAt_def, powerMultiplier_def, powerGap_def]
  refine Real.exp_le_exp.mpr ?_
  have ht_bds : t ∈ Set.Icc θ To := ⟨hθt, htTo⟩
  have hθ_bds : θ ∈ Set.Icc θ To := ⟨le_rfl, hθTo⟩
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ ω
  have h1 : revLogDensity T t f (coupledProcess T M f θ To ℓ δbar xθ t ω) -
      revLogDensity T t f (reverseProcess T M f t ω) ≤ 2 * B := by
    linarith [(abs_le.mp (hF_bdd t ht_bds (coupledProcess T M f θ To ℓ δbar xθ t ω))).2,
      (abs_le.mp (hF_bdd t ht_bds (reverseProcess T M f t ω))).1]
  by_cases htτ : t ≤ revStoppingTime T M f θ To ℓ ω
  · simp only [htτ, decide_true, ↓reduceIte]
    have h2 : revLogDensity T t f (reverseProcess T M f t ω) -
        revLogDensity T θ f (xθ ω) ≤ 2 * B := by
      linarith [(abs_le.mp (hF_bdd t ht_bds (reverseProcess T M f t ω))).2,
        (abs_le.mp (hF_bdd θ hθ_bds (xθ ω))).1]
    nlinarith
  · simp only [htτ, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h2 : revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
        (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) -
        revLogDensity T θ f (xθ ω) ≤ 2 * B := by
      linarith [(abs_le.mp (hF_bdd _ hτ_bds
          (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω))).2,
        (abs_le.mp (hF_bdd θ hθ_bds (xθ ω))).1]
    nlinarith

private lemma setIntegral_stoppedPowerMultiplierAt_mul_H_le {n : ℕ}
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ s t : ℝ} (hθ0 : 0 ≤ θ) (hθs : θ ≤ s) (hst : s ≤ t) (htTo : t ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M s] A)
    (H : ℝ → (Fin n → Bool) → ℝ)
    (hH_deriv : ∀ v, ∀ r ∈ Set.Icc θ To, HasDerivAt (fun u ↦ H u v) (-(revGen T r f (H r) v)) r)
    (hH_cont : ∀ v, Continuous (fun r : Set.Icc θ To ↦ H r.1 v))
    (hH_nonneg : ∀ r ∈ Set.Icc θ To, ∀ v, 0 ≤ H r v) :
    ∫ ω in A, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
        H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂(cubePoissonMeasure μ₀ T M) ≤
      ∫ ω in A, stoppedPowerMultiplierAt T M f θ s To ℓ δbar xθ ω *
        H s (coupledProcess T M f θ To ℓ δbar xθ s ω) ∂(cubePoissonMeasure μ₀ T M) := by
  let μ := cubePoissonMeasure μ₀ T M
  have hθt : θ ≤ t := hθs.trans hst
  have hθTo : θ ≤ To := hθt.trans htTo
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hAm : MeasurableSet A := revSigma_le n M s A hA
  let τ := revStoppingTime T M f θ To ℓ
  have hτ_meas : Measurable τ := measurable_revStoppingTime T M f hθTo ℓ
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ
  have hV_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ reverseProcess T M f p.1 p.2) :=
    measurable_jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) measurable_fst (measurable_revStep T f)
  have hZ_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      coupledPairProcess T M f θ To ℓ δbar xθ p.1 p.2) :=
    measurable_coupledPairProcess T M f hθTo ℓ δbar xθ hxθ_meas
  have hcont_rg : ∀ v, Continuous (fun r : Set.Icc θ To ↦ revGen T r.1 f (H r.1) v) := fun v ↦ by
    simp only [revGen_def]
    exact continuous_const.mul (continuous_sum_univ Finset.univ _ fun i _ ↦
      (continuous_edgeRatio_subtype (a := θ) hToT.le hf i v).mul
        ((hH_cont (flipCoord v i)).sub (hH_cont v)))
  obtain ⟨CH, hCH⟩ := exists_bound_clamp_Icc θ To H fun v ↦
    continuousOn_iff_continuous_domRestrict.mpr (hH_cont v)
  have hint_prod : ∀ r ∈ Set.Icc θ To, Integrable
      (fun ω ↦ stoppedPowerMultiplierAt T M f θ r To ℓ δbar xθ ω *
        H r (coupledProcess T M f θ To ℓ δbar xθ r ω)) μ := fun r hr ↦ by
    have hWr_meas : Measurable (coupledProcess T M f θ To ℓ δbar xθ r) :=
      (measurable_snd.comp (measurable_coupledPairProcess_revFiltration T M f hr.1 hr.2 ℓ δbar
        xθ hxθ_meas)).mono (revSigma_le n M r) le_rfl
    have hHr_meas : Measurable (fun ω ↦ H r (coupledProcess T M f θ To ℓ δbar xθ r ω)) :=
      Measurable.of_discrete.comp hWr_meas
    simpa only [mul_comm] using (integrable_stoppedPowerMultiplierAt μ₀ hr.1 hr.2 hToT.le hf ℓ hδ0
      xθ hxθ_meas).bdd_mul hHr_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs, hr] using hCH r (coupledProcess T M f θ To ℓ δbar xθ r ω))
  classical
  let Ax : (Fin n → Bool) → Set (CubePoissonSpace n) := fun x ↦ A ∩ {ω | xθ ω = x}
  have hAx_meas : ∀ x, MeasurableSet[revFiltration n M s] (Ax x) := fun x ↦
    hA.inter ((hxθ_meas.mono ((revFiltration n M).mono hθs) le_rfl) (measurableSet_singleton x))
  have hAx_m : ∀ x, MeasurableSet (Ax x) := fun x ↦ revSigma_le n M s _ (hAx_meas x)
  have hpart : ∀ (g : CubePoissonSpace n → ℝ), Integrable g μ →
      (∫ ω in A, g ω ∂μ) = ∑ x : Fin n → Bool, ∫ ω in Ax x, g ω ∂μ := by
    intro g hg
    rw [← integral_indicator hAm]; simp_rw [← integral_indicator (hAx_m _)]
    rw [← integral_finsetSum Finset.univ fun x _ ↦ hg.indicator (hAx_m x)]
    congr 1; ext ω; by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (xθ ω)
          (fun x _ hx ↦ Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hx h.2.symm) _)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem (show ω ∈ Ax (xθ ω) from ⟨hω, rfl⟩)]
    · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
      intro x _; exact Set.indicator_of_notMem (fun (h : ω ∈ Ax x) ↦ hω h.1) _
  rw [hpart _ (hint_prod t ⟨hθt, htTo⟩), hpart _ (hint_prod s ⟨hθs, hst.trans htTo⟩)]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let τmid : CubePoissonSpace n → ℝ := fun ω ↦ max s (min (τ ω) t)
  have hτmid_meas : Measurable τmid := measurable_const.max (hτ_meas.min measurable_const)
  have hτmid_bds : ∀ ω, θ ≤ τmid ω ∧ τmid ω ≤ To := fun ω ↦
    ⟨hθs.trans (le_max_left _ _), max_le (hst.trans htTo) ((min_le_right _ _).trans htTo)⟩
  have hτmid_past : ∀ i r z ω, r ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M →
      (r ≤ τmid (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (r, z))) ↔ r ≤ τmid ω) := by
    intro i r z ω hr _; dsimp only [τmid]
    by_cases hrs : r ≤ s
    · simp [le_max_of_le_left hrs]
    · simp only [hrs, false_or, le_max_iff, le_min_iff]
      exact and_congr_left fun _ ↦ revStoppingTime_past_iff T M f hθTo hr z i ℓ ω
  -- Step 1: Active interval [s, τmid ω] on Ax x ∩ {s ≤ τ}
  let hA_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun r p ↦
    powerMultiplier T θ r f δbar 0 true x p.1 p.2 * H r p.2
  let hA'_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun r p ↦
    powerMultiplier T θ r f δbar 0 true x p.1 p.2 *
      (-(revGen T r f (H r) p.2) + revGen T r f (H r) p.2 +
        H r p.2 * ∑ i : Fin n, powerCoordDefect δbar (edgeRatio T r f i p.1)) -
      jointGen T r f δbar true (fun u v ↦ hA_fn r (u, v)) p.1 p.2
  let w₁ : CubePoissonSpace n → ℝ := fun ω ↦ if ω ∈ Ax x ∧ s ≤ τ ω then 1 else 0
  have hw₁_set : MeasurableSet (Ax x ∩ {ω | s ≤ τ ω}) :=
    (hAx_m x).inter (measurableSet_le measurable_const hτ_meas)
  have hw₁_meas : Measurable w₁ := Measurable.ite hw₁_set measurable_const measurable_const
  have hw₁_bdd : ∃ C_w, ∀ ω, |w₁ ω| ≤ C_w := ⟨1, fun ω ↦ by dsimp [w₁]; split_ifs <;> simp⟩
  have hw₁_past : ∀ i r z ω, r ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M → s < r → r ≤ τmid ω →
      w₁ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (r, z))) = w₁ ω := by
    intro i r z ω hr _ hsr _; dsimp only [w₁]
    simp only [mem_of_revFiltration_insertPt hsr (hAx_meas x) i z ω]
    have hiff : s ≤ τ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (r, z))) ↔ s ≤ τ ω := by
      rw [← not_lt, ← not_lt]; refine not_congr ?_
      rw [revStoppingTime_lt_iff T M f hθTo (hsr.le.trans hr.2) ℓ _,
        revStoppingTime_lt_iff T M f hθTo (hsr.le.trans hr.2) ℓ _]
      exact exists_congr fun u ↦ and_congr_right fun hu ↦ by
        rw [reverseProcess_eq_of_insertPt_gt T M f (hu.2.trans hsr)]
    simp [hiff]
  have h1 := dynkin_coupledPairProcess μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hδ0 hδ1 xθ hxθ_meas
    (fun _ ↦ s) τmid (fun ω ↦ ⟨hθs, le_max_left _ _, (hτmid_bds ω).2⟩)
    measurable_const hτmid_meas (fun i r z ω hr hz ↦ ⟨Iff.rfl, hτmid_past i r z ω hr hz⟩)
    w₁ hw₁_meas hw₁_bdd hw₁_past hA_fn hA'_fn
    (fun ⟨u, v⟩ r hr ↦ powerMultiplier_product_drift_active hf (hr.2.trans hToT.le) hδ0 hδ1 0 x u v
      H _ (hH_deriv v r hr))
    (continuousOn_powerMul_joint hToT hf hδ0 true x H hH_cont _ fun ⟨u, v⟩ ↦
      continuousOn_iff_continuous_domRestrict.mpr (((hcont_rg v).neg.add (hcont_rg v)).add
        ((hH_cont v).mul (continuous_sum_univ Finset.univ _ fun i _ ↦
          continuous_powerCoordDefect_subtype hToT.le hf δbar i u))))
  have hint_A_mid : Integrable (fun ω ↦
      hA_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω)) μ :=
    integrable_stopped_eval μ τmid hτmid_meas hτmid_bds
      (coupledPairProcess T M f θ To ℓ δbar xθ) hZ_meas hA_fn
      (fun ⟨u, v⟩ ↦ continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦
          (hasDerivAt_powerMultiplier hf (hr.2.trans hToT.le) δbar 0 true x u
            v).continuousAt.comp_of_eq continuousAt_subtype_val rfl).mul (hH_cont v)))
  have hint_A_s : Integrable (fun ω ↦ hA_fn s (coupledPairProcess T M f θ To ℓ δbar xθ s ω)) μ :=
    integrable_comp_finite μ ((measurable_coupledPairProcess T M f hθTo ℓ δbar xθ hxθ_meas).comp
      ((measurable_const (a := s)).prodMk measurable_id)) (hA_fn s)
  have hstep1 : ∫ ω in Ax x ∩ {ω | s ≤ τ ω},
      hA_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ ≤
      ∫ ω in Ax x ∩ {ω | s ≤ τ ω}, hA_fn s (coupledPairProcess T M f θ To ℓ δbar xθ s ω) ∂μ := by
    have hle0 : ∫ ω, (Ax x ∩ {ω | s ≤ τ ω}).indicator (fun _ ↦ (1 : ℝ)) ω *
        (hA_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω) -
         hA_fn s (coupledPairProcess T M f θ To ℓ δbar xθ s ω)) ∂μ ≤ 0 := by
      have hw_eq : (Ax x ∩ {ω | s ≤ τ ω}).indicator (fun _ ↦ (1 : ℝ)) = w₁ := by
        ext ω; dsimp only [w₁, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq]
        split_ifs <;> simp_all
      rw [hw_eq, h1]
      refine setIntegral_nonpos measurableSet_Ioc fun r hr ↦ integral_nonpos fun ω ↦ ?_
      by_cases hcond : (s < r ∧ r ≤ τmid ω) ∧ (ω ∈ Ax x ∧ s ≤ τ ω)
      · have hrτ : r ≤ τ ω := by
          rcases le_max_iff.mp hcond.1.2 with hrs | hmin
          · exact absurd hrs hcond.1.1.not_ge
          · exact (le_min_iff.mp hmin).1
        have hfst := coupledPairProcessPre_fst T M f (hθs.trans_lt hcond.1.1) To ℓ δbar xθ ω
        simp only [hcond.1, ↓reduceIte, w₁, hcond.2, and_self, one_mul, hA'_fn]
        rw [decide_eq_true hrτ]
        have hj_eq : jointGen T r f δbar true (fun u v ↦ hA_fn r (u, v))
            (reverseProcessPre T M f r ω) (coupledProcessPre T M f θ To ℓ δbar xθ r ω) =
            jointGen T r f δbar true (fun u v ↦ hA_fn r (u, v))
              (coupledPairProcessPre T M f θ To ℓ δbar xθ r ω).1
              (coupledPairProcessPre T M f θ To ℓ δbar xθ r ω).2 := by rw [hfst]
        rw [hj_eq]; ring_nf
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (powerMultiplier_pos _ _ _ _ _ _ _ _ _ _).le
            (hH_nonneg r (Set.Ioc_subset_Icc_self hr) _))
          (Finset.sum_nonpos fun i _ ↦ powerCoordDefect_nonpos hδ0 hδ1.le
            (edgeRatio_pos hf (hr.2.trans hToT.le) i _))
      · by_cases h1c : s < r ∧ r ≤ τmid ω
        · have hnot : ¬ (ω ∈ Ax x ∧ s ≤ τ ω) := fun h ↦ hcond ⟨h1c, h⟩
          simp [h1c, w₁, hnot]
        · simp [h1c]
    rw [integral_indicator_one_mul_sub μ hw₁_set hint_A_mid hint_A_s] at hle0; linarith
  -- Step 2: Stopped interval [τmid ω, t] on Ax x ∩ {τ < t}
  let hB_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun r p ↦
    powerMultiplier T θ r f δbar 0 false x p.1 p.2 * H r p.2
  let hB'_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun r p ↦
    powerMultiplier T θ r f δbar 0 false x p.1 p.2 *
      (-(revGen T r f (H r) p.2) + revGen T r f (H r) p.2) -
      jointGen T r f δbar false (fun u v ↦ hB_fn r (u, v)) p.1 p.2
  let CtSet : Set (CubePoissonSpace n) := Ax x ∩ {ω | τ ω < t}
  have hCt_m : MeasurableSet CtSet := (hAx_m x).inter (measurableSet_lt hτ_meas measurable_const)
  let w₂ : CubePoissonSpace n → ℝ := fun ω ↦
    if ω ∈ CtSet then
      Real.exp (δbar * revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω)) else 0
  have hFτ_cont : ∀ y, ContinuousOn (fun r ↦ revLogDensity T r f y) (Set.Icc θ To) := fun y ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦
      (hasDerivAt_revLogDensity hf (hr.2.trans hToT.le) y).continuousAt.comp_of_eq
        continuousAt_subtype_val rfl)
  have hw₂_meas : Measurable w₂ := Measurable.ite hCt_m (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_stopped_eval τ hτ_meas hτ_bds (reverseProcess T M f) hV_meas
      (fun r y ↦ revLogDensity T r f y) hFτ_cont))) measurable_const
  obtain ⟨Cw₂, hCw₂⟩ := exists_bound_clamp_Icc θ To
    (fun r y ↦ Real.exp (δbar * revLogDensity T r f y))
    (fun y ↦ Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hFτ_cont y)))
  have hw₂_bdd : ∃ C_w, ∀ ω, |w₂ ω| ≤ C_w := ⟨max Cw₂ 0, fun ω ↦ by
    dsimp only [w₂]; split_ifs
    · have h1 := hCw₂ (τ ω) (reverseProcess T M f (τ ω) ω)
      have hmem : τ ω ∈ Set.Icc θ To := hτ_bds ω
      simp only [hmem, ↓reduceIte] at h1; exact h1.trans (le_max_left _ _)
    · simp⟩
  have hw₂_past : ∀ i r z ω, r ∈ Set.Ioc θ To → z ∈ Set.Ioc 0 M → τmid ω < r → r ≤ t →
      w₂ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (r, z))) = w₂ ω := by
    intro i r z ω hr _ hmidr hrt
    have hsr : s < r := (le_max_left _ _).trans_lt hmidr
    have hτr : τ ω < r :=
      (min_lt_iff.mp ((le_max_right _ _).trans_lt hmidr)).resolve_right hrt.not_gt
    let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (r, z)))
    have hτ_lt_iff : ∀ u ≤ r, τ ω' < u ↔ τ ω < u := fun u hur ↦ by
      rw [revStoppingTime_lt_iff T M f hθTo (hur.trans hr.2) ℓ ω',
        revStoppingTime_lt_iff T M f hθTo (hur.trans hr.2) ℓ ω]
      exact exists_congr fun q ↦ and_congr_right fun hq ↦ by
        rw [reverseProcess_eq_of_insertPt_gt T M f (hq.2.trans_le hur)]
    have hτ_le_le : τ ω' ≤ τ ω := by
      rcases eq_or_lt_of_le (hτ_bds ω).2 with hTo | hτTo
      · exact (hτ_bds ω').2.trans_eq hTo.symm
      · have hF_att := revStoppingTime_attained hf hθTo hToT.le ℓ ω hτTo
        have hV_eq := reverseProcess_eq_of_insertPt_gt T M f hτr i z ω
        exact csInf_le ⟨θ, fun q hq ↦ by rcases hq with ⟨hqIcc, _⟩ | rfl <;>
          [exact hqIcc.1; exact hθTo]⟩ (Or.inl ⟨hτ_bds ω, hV_eq ▸ hF_att⟩)
    have hτ_ge_le : τ ω ≤ τ ω' := by
      by_contra hlt; exact lt_irrefl _ ((hτ_lt_iff (τ ω) hτr.le).mp (not_le.mp hlt))
    have hτ_eq : τ ω' = τ ω := le_antisymm hτ_le_le hτ_ge_le
    have hV_eq := reverseProcess_eq_of_insertPt_gt T M f hτr i z ω
    have hmem_iff : ω' ∈ CtSet ↔ ω ∈ CtSet := by
      change (ω' ∈ Ax x ∧ τ ω' < t) ↔ (ω ∈ Ax x ∧ τ ω < t)
      rw [mem_of_revFiltration_insertPt hsr (hAx_meas x) i z ω, hτ_eq]
    change (if ω' ∈ CtSet then Real.exp (δbar * revLogDensity T (τ ω') f
        (reverseProcess T M f (τ ω') ω')) else 0) =
      if ω ∈ CtSet then Real.exp (δbar * revLogDensity T (τ ω) f
        (reverseProcess T M f (τ ω) ω)) else 0
    by_cases hω : ω ∈ CtSet
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mpr hω) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hω h, hτ_eq, hV_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.mp h) hω,
        ite_eq_right_iff.mpr fun h ↦ absurd h hω]
  have h2 := dynkin_coupledPairProcess μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hδ0 hδ1 xθ hxθ_meas
    τmid (fun _ ↦ t) (fun ω ↦ ⟨(hτmid_bds ω).1, max_le hst (min_le_right _ _), htTo⟩)
    hτmid_meas measurable_const (fun i r z ω hr hz ↦ ⟨hτmid_past i r z ω hr hz, Iff.rfl⟩)
    w₂ hw₂_meas hw₂_bdd hw₂_past hB_fn hB'_fn
    (fun ⟨u, v⟩ r hr ↦ powerMultiplier_product_drift_stopped hf (hr.2.trans hToT.le) δbar 0 x u v
      H _ (hH_deriv v r hr))
    (continuousOn_powerMul_joint hToT hf hδ0 false x H hH_cont _ fun ⟨u, v⟩ ↦
      continuousOn_iff_continuous_domRestrict.mpr ((hcont_rg v).neg.add (hcont_rg v)))
  have hint_B_t : Integrable (fun ω ↦ w₂ ω *
      hB_fn t (coupledPairProcess T M f θ To ℓ δbar xθ t ω)) μ :=
    (integrable_comp_finite μ ((measurable_coupledPairProcess T M f hθTo ℓ δbar xθ hxθ_meas).comp
      ((measurable_const (a := t)).prodMk measurable_id)) (hB_fn t)).bdd_mul
      hw₂_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hw₂_bdd.choose_spec ω)
  have hint_B_mid : Integrable (fun ω ↦ w₂ ω *
      hB_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω)) μ :=
    (integrable_stopped_eval μ τmid hτmid_meas hτmid_bds (coupledPairProcess T M f θ To ℓ δbar xθ)
      hZ_meas hB_fn (fun ⟨u, v⟩ ↦ continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦
          (hasDerivAt_powerMultiplier hf (hr.2.trans hToT.le) δbar 0 false x u
            v).continuousAt.comp_of_eq continuousAt_subtype_val rfl).mul (hH_cont v)))).bdd_mul
      hw₂_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hw₂_bdd.choose_spec ω)
  have hstep2 : (∫ ω, w₂ ω * hB_fn t (coupledPairProcess T M f θ To ℓ δbar xθ t ω) ∂μ) =
      ∫ ω, w₂ ω * hB_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ := by
    rw [← sub_eq_zero, ← integral_sub hint_B_t hint_B_mid]
    simp_rw [← mul_sub]; rw [h2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦
      integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    change (if τmid ω < r ∧ r ≤ t then _ else 0) = (0 : ℝ)
    by_cases hcond : τmid ω < r ∧ r ≤ t
    · have hτr : τ ω < r :=
        (min_lt_iff.mp ((le_max_right _ _).trans_lt hcond.1)).resolve_right hcond.2.not_gt
      have hfst := coupledPairProcessPre_fst T M f (hθs.trans_lt
        ((le_max_left _ _).trans_lt hcond.1)) To ℓ δbar xθ ω
      simp only [hcond, and_self, ↓reduceIte, hB'_fn]
      rw [decide_eq_false hτr.not_ge]
      have hj_eq : jointGen T r f δbar false (fun u v ↦ hB_fn r (u, v))
          (reverseProcessPre T M f r ω) (coupledProcessPre T M f θ To ℓ δbar xθ r ω) =
          jointGen T r f δbar false (fun u v ↦ hB_fn r (u, v))
            (coupledPairProcessPre T M f θ To ℓ δbar xθ r ω).1
            (coupledPairProcessPre T M f θ To ℓ δbar xθ r ω).2 := by rw [hfst]
      rw [hj_eq, neg_add_cancel, mul_zero, zero_sub, neg_add_cancel, mul_zero]
    · simp only [hcond, ↓reduceIte]
  have hmatch : ∀ (r : ℝ) (ω : CubePoissonSpace n), θ ≤ r → ω ∈ CtSet → (r ≤ τ ω → r = τ ω) →
      w₂ ω * hB_fn r (coupledPairProcess T M f θ To ℓ δbar xθ r ω) =
      stoppedPowerMultiplierAt T M f θ r To ℓ δbar xθ ω *
        H r (coupledProcess T M f θ To ℓ δbar xθ r ω) := fun r ω hθr hω hr_eq ↦ by
    simp only [w₂, hB_fn, stoppedPowerMultiplierAt_def, powerMultiplier_def, powerGap_def,
      coupledPairProcess_fst T M f hθr, hω, ↓reduceIte]
    rw [hω.1.2]
    by_cases hrτ : r ≤ τ ω
    · rw [decide_eq_true hrτ, hr_eq hrτ]
      simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
      rw [mul_comm (Real.exp _) (Real.exp _), ← Real.exp_add]; congr 2; ring
    · rw [decide_eq_false hrτ]
      simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
      rw [mul_comm (Real.exp _) (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hmatch_t : ∀ ω ∈ CtSet, w₂ ω * hB_fn t (coupledPairProcess T M f θ To ℓ δbar xθ t ω) =
      stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
        H t (coupledProcess T M f θ To ℓ δbar xθ t ω) := fun ω hω ↦
    hmatch t ω hθt hω fun h ↦ absurd h (not_le_of_gt hω.2)
  have hmatch_mid : ∀ ω ∈ CtSet,
      w₂ ω * hB_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω) =
      stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) := fun ω hω ↦
    hmatch (τmid ω) ω (hτmid_bds ω).1 hω fun h ↦ le_antisymm h (le_max_of_le_right
      (le_min le_rfl (not_lt.mp fun hlt ↦ hlt.not_ge hω.2.le)))
  have hbridge_ct : (∫ ω in CtSet, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
      H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂μ) =
      ∫ ω in CtSet, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ := by
    rw [← integral_indicator hCt_m, ← integral_indicator hCt_m]
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).symm.trans (hstep2.trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
    · by_cases hω : ω ∈ CtSet
      · rw [Set.indicator_of_mem hω, hmatch_t ω hω]
      · rw [Set.indicator_of_notMem hω]; simp [w₂, hω]
    · by_cases hω : ω ∈ CtSet
      · rw [Set.indicator_of_mem hω, ← hmatch_mid ω hω]
      · rw [Set.indicator_of_notMem hω]; simp [w₂, hω]
  have h_on_mid : IntegrableOn (fun ω ↦ stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
      H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω)) (Ax x) μ := by
    let Tlt : Set (CubePoissonSpace n) := {ω | τ ω < t}
    have hTlt_m : MeasurableSet Tlt := measurableSet_lt hτ_meas measurable_const
    have h_int_ite : Integrable (fun ω ↦ if τ ω < t then
        w₂ ω * hB_fn (τmid ω) (coupledPairProcess T M f θ To ℓ δbar xθ (τmid ω) ω)
        else stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
          H t (coupledProcess T M f θ To ℓ δbar xθ t ω)) μ :=
      ((hint_B_mid.indicator hTlt_m).add
        ((hint_prod t ⟨hθt, htTo⟩).indicator hTlt_m.compl)).congr (ae_of_all _ fun ω ↦ by
        by_cases h : τ ω < t
        · have hm : ω ∈ Tlt := h; have hn : ω ∉ Tltᶜ := fun hc ↦ hc hm
          simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hn, h]
        · have hm : ω ∈ Tltᶜ := h; have hn : ω ∉ Tlt := h
          simp [Set.indicator_of_notMem hn, Set.indicator_of_mem hm, h])
    refine h_int_ite.integrableOn.congr_fun (fun ω hω ↦ ?_) (hAx_m x)
    by_cases hτt : τ ω < t
    · simp only [hτt, ↓reduceIte]; exact hmatch_mid ω ⟨hω, hτt⟩
    · have hmid_t : τmid ω = t := by
        dsimp only [τmid]; rw [min_eq_right (not_lt.mp hτt), max_eq_right hst]
      simp only [hτt, ↓reduceIte, hmid_t]
  have hbridge : (∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
      H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂μ) =
      ∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ := by
    have h_on_t : IntegrableOn (fun ω ↦ stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
        H t (coupledProcess T M f θ To ℓ δbar xθ t ω)) (Ax x) μ :=
      (hint_prod t ⟨hθt, htTo⟩).integrableOn
    have hm_t : MeasurableSet {ω : CubePoissonSpace n | τ ω < t} :=
      measurableSet_lt hτ_meas measurable_const
    have hsplit_t : (∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
        H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂μ) =
        (∫ ω in CtSet, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
          H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂μ) +
        ∫ ω in Ax x \ {ω | τ ω < t}, stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω *
          H t (coupledProcess T M f θ To ℓ δbar xθ t ω) ∂μ := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
          ((hAx_m x).diff hm_t) (h_on_t.mono_set Set.inter_subset_left)
          (h_on_t.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
    have hsplit_m : (∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ) =
        (∫ ω in CtSet, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
          H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ) +
        ∫ ω in Ax x \ {ω | τ ω < t}, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
          H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
          ((hAx_m x).diff hm_t) (h_on_mid.mono_set Set.inter_subset_left)
          (h_on_mid.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
    rw [hsplit_t, hsplit_m, hbridge_ct]; congr 1
    refine setIntegral_congr_fun ((hAx_m x).diff hm_t) fun ω hω ↦ ?_
    have hmid_t : τmid ω = t := by
      dsimp only [τmid]; rw [min_eq_right (not_lt.mp hω.2), max_eq_right hst]
    rw [hmid_t]
  rw [hbridge]
  let Bset : Set (CubePoissonSpace n) := {ω | s ≤ τ ω}
  have hBm : MeasurableSet Bset := measurableSet_le measurable_const hτ_meas
  have hsplit1 : (∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
      H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ) =
      (∫ ω in Ax x ∩ Bset, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ) +
      ∫ ω in Ax x \ Bset, stoppedPowerMultiplierAt T M f θ (τmid ω) To ℓ δbar xθ ω *
        H (τmid ω) (coupledProcess T M f θ To ℓ δbar xθ (τmid ω) ω) ∂μ := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        ((hAx_m x).diff hBm) (h_on_mid.mono_set Set.inter_subset_left)
        (h_on_mid.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  have hsplit2 : (∫ ω in Ax x, stoppedPowerMultiplierAt T M f θ s To ℓ δbar xθ ω *
      H s (coupledProcess T M f θ To ℓ δbar xθ s ω) ∂μ) =
      (∫ ω in Ax x ∩ Bset, stoppedPowerMultiplierAt T M f θ s To ℓ δbar xθ ω *
        H s (coupledProcess T M f θ To ℓ δbar xθ s ω) ∂μ) +
      ∫ ω in Ax x \ Bset, stoppedPowerMultiplierAt T M f θ s To ℓ δbar xθ ω *
        H s (coupledProcess T M f θ To ℓ δbar xθ s ω) ∂μ := by
    have hs_on : IntegrableOn (fun ω ↦ stoppedPowerMultiplierAt T M f θ s To ℓ δbar xθ ω *
        H s (coupledProcess T M f θ To ℓ δbar xθ s ω)) (Ax x) μ :=
      (hint_prod s ⟨hθs, hst.trans htTo⟩).integrableOn
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        ((hAx_m x).diff hBm) (hs_on.mono_set Set.inter_subset_left)
        (hs_on.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  rw [hsplit1, hsplit2]
  refine add_le_add ?_ (le_of_eq (setIntegral_congr_fun ((hAx_m x).diff hBm) fun ω hω ↦ ?_))
  · refine (setIntegral_congr_fun ((hAx_m x).inter hBm)
      fun ω hω ↦ ?_).le.trans (hstep1.trans (setIntegral_congr_fun
      ((hAx_m x).inter hBm) fun ω hω ↦ ?_).le)
    · have hmidτ : τmid ω ≤ τ ω := max_le hω.2 (min_le_left _ _)
      simp only [hA_fn, stoppedPowerMultiplierAt_def, coupledProcess,
        coupledPairProcess_fst T M f (hτmid_bds ω).1]
      rw [hω.1.2, decide_eq_true hmidτ]; simp only [↓reduceIte, powerMultiplier_def, powerGap_def]
    · have hsτ : s ≤ τ ω := hω.2
      simp only [hA_fn, stoppedPowerMultiplierAt_def, coupledProcess,
        coupledPairProcess_fst T M f hθs]
      rw [hω.1.2, decide_eq_true hsτ]; simp only [↓reduceIte, powerMultiplier_def, powerGap_def]
  · have hτs : τ ω < s := lt_of_not_ge hω.2
    have hmid_eq : τmid ω = s := max_eq_left ((min_le_left _ _).trans hτs.le)
    simp [hmid_eq]

/-- **Proposition `prop:power-supermartingale`**: For any nonnegative terminal test
$h : \{0, 1\}^n \to \mathbb{R}_{\ge 0}$, the switched product process
$M_t (P_{t, T_{\mathrm{o}}}^{\mathrm{rev}} h)(W_t)$ is a supermartingale on
$[\theta, T_{\mathrm{o}}]$ with respect to $(\mathcal{G}_t)_{t \in [\theta, T_{\mathrm{o}}]}$. -/
theorem supermartingale_stoppedPowerMultiplier_mul_revTransitionOp {n : ℕ}
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    (h : (Fin n → Bool) → ℝ) (hh : ∀ z, 0 ≤ h z) :
    let ℱ : Filtration (Set.Icc θ To) (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
      { seq := fun t ↦ revFiltration n M t.1
        mono' := fun _ _ hst ↦ (revFiltration n M).mono hst
        le' := fun t ↦ revSigma_le n M t.1 }
    Supermartingale
      (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
        stoppedPowerMultiplierAt T M f θ t.1 To ℓ δbar xθ ω *
          revTransitionOp T t.1 To f h (coupledProcess T M f θ To ℓ δbar xθ t.1 ω))
      ℱ (cubePoissonMeasure μ₀ T M) := by
  intro ℱ
  let μ := cubePoissonMeasure μ₀ T M
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hH_cont : ∀ v, Continuous (fun r : Set.Icc θ To ↦ revTransitionOp T r.1 To f h v) :=
    fun v ↦ continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦
      (hasDerivAt_revTransitionOp hf hToT.le hr.2 h v).continuousAt.comp_of_eq
        continuousAt_subtype_val rfl
  obtain ⟨CH, hCH⟩ := exists_bound_clamp_Icc θ To (fun r v ↦ revTransitionOp T r To f h v) fun v ↦
    continuousOn_iff_continuous_domRestrict.mpr (hH_cont v)
  have hadp : StronglyAdapted ℱ (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
      stoppedPowerMultiplierAt T M f θ t.1 To ℓ δbar xθ ω *
        revTransitionOp T t.1 To f h (coupledProcess T M f θ To ℓ δbar xθ t.1 ω)) := by
    intro ⟨t, ht⟩
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
    have hM_meas := measurable_stoppedPowerMultiplierAt_revFiltration T M f ht.1 ht.2 hToT.le hf ℓ
      δbar xθ hxθ_meas
    have hW_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _
        (coupledProcess T M f θ To ℓ δbar xθ t) :=
      measurable_snd.comp (measurable_coupledPairProcess_revFiltration T M f ht.1 ht.2 ℓ δbar xθ
        hxθ_meas)
    have hH_meas : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
        (fun ω ↦ revTransitionOp T t To f h (coupledProcess T M f θ To ℓ δbar xθ t ω)) :=
      (Measurable.of_discrete (α := Fin n → Bool) (f := revTransitionOp T t To f h)).comp hW_meas
    exact StronglyMeasurable.mul
      (f := fun ω ↦ stoppedPowerMultiplierAt T M f θ t To ℓ δbar xθ ω)
      (g := fun ω ↦ revTransitionOp T t To f h (coupledProcess T M f θ To ℓ δbar xθ t ω))
      hM_meas.stronglyMeasurable hH_meas.stronglyMeasurable
  have hint : ∀ t : Set.Icc θ To, Integrable (fun ω ↦
      stoppedPowerMultiplierAt T M f θ t.1 To ℓ δbar xθ ω *
        revTransitionOp T t.1 To f h (coupledProcess T M f θ To ℓ δbar xθ t.1 ω)) μ := by
    intro ⟨t, ht⟩
    have hW_meas : Measurable (coupledProcess T M f θ To ℓ δbar xθ t) :=
      (measurable_snd.comp (measurable_coupledPairProcess_revFiltration T M f ht.1 ht.2 ℓ δbar xθ
        hxθ_meas)).mono (revSigma_le n M t) le_rfl
    have h1 := (integrable_stoppedPowerMultiplierAt μ₀ ht.1 ht.2 hToT.le hf ℓ hδ0
      xθ hxθ_meas).bdd_mul
      ((Measurable.of_discrete (α := Fin n → Bool)).comp hW_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have hb := hCH t (coupledProcess T M f θ To ℓ δbar xθ t ω)
        simpa [Real.norm_eq_abs, ht] using hb)
    simpa only [Function.comp_apply, mul_comm] using h1
  rw [← neg_neg (fun (t : Set.Icc θ To) (ω : CubePoissonSpace n) ↦
    stoppedPowerMultiplierAt T M f θ t.1 To ℓ δbar xθ ω *
      revTransitionOp T t.1 To f h (coupledProcess T M f θ To ℓ δbar xθ t.1 ω))]
  refine (submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg) ?_).neg
  intro ⟨s, hs⟩ ⟨t, ht⟩ hst A hA
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  exact setIntegral_stoppedPowerMultiplierAt_mul_H_le μ₀ ha0 ha1 hT hθ0 hs.1 hst ht.2 hM hf ℓ
    hδ0 hδ1 xθ hxθ_meas hA (fun r v ↦ revTransitionOp T r To f h v)
    (fun v r hr ↦ hasDerivAt_revTransitionOp hf hToT.le hr.2 h v) hH_cont
    (fun r hr v ↦ revTransitionOp_nonneg hr.2 hToT.le hf hh v)

/-- **Proposition `prop:power-supermartingale` (weighted comparison, Eq.
`eq:power-weighted-comparison`)**: For every nonnegative test
$h : \{0, 1\}^n \to \mathbb{R}_{\ge 0}$, initial state $x_\theta = V_\theta$, and event
$A \in \mathcal{G}_\theta$, $\mathbb{E}[\mathbf{1}_A M_{T_{\mathrm{o}}} h(W_{T_{\mathrm{o}}})]
\le \mathbb{E}[\mathbf{1}_A h(V_{T_{\mathrm{o}}})]$. -/
theorem stoppedPowerMultiplier_weighted_comparison {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (h : (Fin n → Bool) → ℝ) (hh : ∀ z, 0 ≤ h z) :
    ∫ ω in A, stoppedPowerMultiplier T M f θ To ℓ δbar (reverseProcess T M f θ) ω *
        h (coupledProcess T M f θ To ℓ δbar (reverseProcess T M f θ) To ω)
        ∂(cubePoissonMeasure μ₀ T M) ≤
      ∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M) := by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have hM_rate : ∀ t ∈ Set.Icc θ To, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    (revJumpRate_le ha0 ha1 hT ht.2 hf i x).trans
      ((half_le_self (zero_lt_one.trans hk1).le).trans hM)
  have hxθ := measurable_reverseProcess_revFiltration T M f θ
  have hsup := (supermartingale_stoppedPowerMultiplier_mul_revTransitionOp μ₀ ha0 ha1 hT hθ0
    hM hf ℓ hδ0 hδ1 (reverseProcess T M f θ) hxθ h hh).setIntegral_le
    (i := ⟨θ, le_rfl, hθTo⟩) (j := ⟨To, hθTo, le_rfl⟩) hθTo hA
  have hrTo : ∀ v, revTransitionOp T To To f h v = h v := fun v ↦ by
    rw [revTransitionOp_def, sub_self, heatFlow_zero, mul_div_cancel_right₀ _
      (heatFlow_pos hf (sub_nonneg.mpr hToT.le) v).ne']
  have hMθ : ∀ ω, stoppedPowerMultiplierAt T M f θ θ To ℓ δbar (reverseProcess T M f θ) ω = 1 :=
    fun ω ↦ by
      rw [stoppedPowerMultiplierAt_theta T M f hθTo, powerMultiplier_def, powerGap_def]
      simp only [↓reduceIte]
      have h0 : revLogDensity T θ f (reverseProcess T M f θ ω) -
          (1 - δbar) * revLogDensity T θ f (reverseProcess T M f θ ω) -
          δbar * revLogDensity T θ f (reverseProcess T M f θ ω) = 0 := by ring
      rw [h0, Real.exp_zero]
  have hWθ : ∀ ω, coupledProcess T M f θ To ℓ δbar (reverseProcess T M f θ) θ ω =
      reverseProcess T M f θ ω := fun ω ↦ by
    rw [coupledProcess, coupledPairProcess_theta]
  simp only [stoppedPowerMultiplier] at ⊢
  have hLHS : (∫ ω in A, stoppedPowerMultiplierAt T M f θ To To ℓ δbar (reverseProcess T M f θ) ω *
      h (coupledProcess T M f θ To ℓ δbar (reverseProcess T M f θ) To ω)
      ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, stoppedPowerMultiplierAt T M f θ To To ℓ δbar (reverseProcess T M f θ) ω *
        revTransitionOp T To To f h
          (coupledProcess T M f θ To ℓ δbar (reverseProcess T M f θ) To ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
    refine setIntegral_congr_fun (revSigma_le n M θ A hA) fun ω _ ↦ ?_
    rw [hrTo]
  have hRHS_eq : (∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, stoppedPowerMultiplierAt T M f θ θ To ℓ δbar (reverseProcess T M f θ) ω *
        revTransitionOp T θ To f h
          (coupledProcess T M f θ To ℓ δbar (reverseProcess T M f θ) θ ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
    have hce := condExp_reverseProcess_eq μ₀ hθ0 hθTo hToT.le hMpos hf hM_rate h
    have hint_h : Integrable (fun ω ↦ h (reverseProcess T M f To ω))
        (cubePoissonMeasure μ₀ T M) :=
      integrable_comp_finite _ ((measurable_reverseProcess_revFiltration T M f To).mono
        (revSigma_le n M To) le_rfl) h
    have hset : (∫ ω in A, h (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M)) =
        ∫ ω in A, (cubePoissonMeasure μ₀ T M)[fun ω ↦ h (reverseProcess T M f To ω) |
          revFiltration n M θ] ω ∂(cubePoissonMeasure μ₀ T M) :=
      (setIntegral_condExp (revSigma_le n M θ) hint_h hA).symm
    rw [hset]
    refine setIntegral_congr_ae (revSigma_le n M θ A hA) ?_
    filter_upwards [hce] with ω hω _
    rw [hMθ ω, one_mul, hWθ ω, ← hω]
  rw [hLHS, hRHS_eq]
  exact hsup

/-- Stopped power-coupling conditional terminal likelihood bound for any
$\mathcal{G}_\theta$-measurable initial state $x_\theta$. -/
theorem stoppedPowerMultiplier_condTerminal_le {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (zeta : Fin n → Bool) :
    ∫ ω in A, stoppedPowerMultiplier T M f θ To ℓ δbar xθ ω *
        terminalLikelihood T To f zeta (coupledProcess T M f θ To ℓ δbar xθ To ω)
        ∂(cubePoissonMeasure μ₀ T M) ≤
      ∫ ω in A,
        powerMultiplier T θ θ f δbar 0 true (xθ ω) (reverseProcess T M f θ ω) (xθ ω) *
          terminalLikelihood T θ f zeta (xθ ω) ∂(cubePoissonMeasure μ₀ T M) := by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have htl_deriv : ∀ v, ∀ r ∈ Set.Icc θ To,
      HasDerivAt (fun u ↦ terminalLikelihood T u f zeta v)
        (-(revGen T r f (terminalLikelihood T r f zeta) v)) r :=
    fun v r hr ↦ hasDerivAt_terminalLikelihood_add_revGen hf (hr.2.trans hToT.le) zeta v
  have hle := setIntegral_stoppedPowerMultiplierAt_mul_H_le μ₀ ha0 ha1 hT hθ0 le_rfl hθTo le_rfl
    hM hf ℓ hδ0 hδ1 xθ hxθ_meas hA (fun r v ↦ terminalLikelihood T r f zeta v) htl_deriv
    (fun v ↦ continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦
      (htl_deriv v r hr).continuousAt.comp_of_eq continuousAt_subtype_val rfl)
    (fun r hr v ↦ terminalLikelihood_nonneg (fun z ↦ (hf z).le) (hr.2.trans hToT.le)
      (heatFlow_pos hf (sub_nonneg.mpr (hr.2.trans hToT.le)) v) zeta)
  refine hle.trans (le_of_eq (setIntegral_congr_fun (revSigma_le n M θ A hA) fun ω _ ↦ ?_))
  rw [stoppedPowerMultiplierAt_theta T M f hθTo ℓ δbar xθ ω, coupledProcess,
    coupledPairProcess_theta]

/-- Unconditioned stopped power-multiplier supermartingale bound on any event
$A \in \mathcal{G}_\theta$. -/
theorem stoppedPowerMultiplier_integral_le {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    ∫ ω in A, stoppedPowerMultiplier T M f θ To ℓ δbar xθ ω ∂(cubePoissonMeasure μ₀ T M) ≤
      ∫ ω in A, powerMultiplier T θ θ f δbar 0 true (xθ ω) (reverseProcess T M f θ ω) (xθ ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
  have hToT : To ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hsup := (supermartingale_stoppedPowerMultiplier_mul_revTransitionOp μ₀ ha0 ha1 hT hθ0
    hM hf ℓ hδ0 hδ1 xθ hxθ_meas (fun _ ↦ 1) (fun _ ↦ zero_le_one)).setIntegral_le
    (i := ⟨θ, le_rfl, hθTo⟩) (j := ⟨To, hθTo, le_rfl⟩) hθTo hA
  have hr1 : ∀ r ≤ To, ∀ v, revTransitionOp T r To f (fun _ ↦ 1) v = 1 := fun r hr v ↦ by
    rw [revTransitionOp_def]
    simp only [one_mul]
    rw [← heatFlow_add (To - r) (T - To) f, show To - r + (T - To) = T - r by ring,
      div_self (heatFlow_pos hf (sub_nonneg.mpr (hr.trans hToT)) v).ne']
  simpa [stoppedPowerMultiplier, stoppedPowerMultiplierAt_theta T M f hθTo ℓ δbar xθ,
    hr1 To le_rfl, hr1 θ hθTo] using hsup
end PowerCoupling

end Papers.arxiv_2608_15515
