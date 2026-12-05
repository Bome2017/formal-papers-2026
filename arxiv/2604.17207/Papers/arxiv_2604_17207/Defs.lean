module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.InformationTheory.Divergence.MultinomialLogit
public import PaperLib.MeasureTheory.Measure.SupportContinuity

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup and Definitions for Greedy Online Alignment (`arXiv:2604.17207`)

This module formalizes the core mathematical setup, reward function spaces, multinomial logit
(MNL) preference models, KL-tilted greedy policies, temperature-zero regret, population loss,
regularity conditions `(C1)`–`(C2)`, and exact online DPO objects from Sections 2–4 and
Appendix D of Enoch Hyunwook Kang, *Demystifying the Unreasonable Effectiveness of Greedy
Alignment Methods* (`arXiv:2604.17207`).

## Main definitions

* `supportAt`, `supportGraph`: topological support `S_x = supp(π₀(· | x))` and support graph
  `S_{π₀}`.
* `BoundedReward`: measurable reward functions `X × A → ℝ` bounded on `S_{π₀}`, endowed with
  the `PseudoMetricSpace` induced by the canonical restriction to `ℓ∞(S_{π₀})`.
* `essOsc`, `IsOscBounded`: `π₀`-essential reward oscillation in `EReal` (guarding unbounded
  totalization) and `B`-oscillation-boundedness (Appendix D Definition, `main.tex:1253-1269`).
* `argMaxSet`, `IsSupportArgMaxSelector`: temperature-zero measurable argmax selector on `S_x`
  with support-extensional tie-breaking.
* `centerReward`, `IsCentered`, `klTiltPolicy`: `π₀`-centering and KL-tilted policies via
  Mathlib's `Measure.tilted`.
* `slateMeasure`, `slateKernel`, `expectedMnlLoss`, `populationLoss`, `oneStepRegret`,
  `cumulativeRegret`: slate distribution `π^{\otimes K}`, population MNL loss `L_p(R)`,
  one-step temperature-zero regret `G_p(R)`, and cumulative regret `Regret_{0,p}^A(T)`.
* `CompactContinuousRewardClass`, `HasRewardGap`: Conditions `(C1)` (`as:NP1`) and `(C2)`
  (`as:NP2`), together with `uniformEnvelope` `B_P`, `maxRewardGap` `Δ_max^P`, and
  `tiltRatioBound` `β`.
* `dpoPolicyClass`, `dpoPolicyClassZero`, `dpoEmpiricalRisk`, `dpoOneStepRegret`: exact online
  DPO policy-space quantities (`main.tex:433-515, 803-833`).
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set TopologicalSpace
open PaperLib.InformationTheory
open scoped ENNReal NNReal Topology

section BasicObjects

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]

/-- Topological support `S_x := supp(π₀(· | x))` of the reference policy at context `x`. -/
def supportAt (π₀ : Kernel X A) (x : X) : Set A :=
  (π₀ x).support

/-- Support graph `S_{π₀} := {(x, a) ∈ X × A : a ∈ supp(π₀(· | x))}`. -/
def supportGraph (π₀ : Kernel X A) : Set (X × A) :=
  {p | p.2 ∈ supportAt π₀ p.1}

/-- The set of maximizers of `f : A → ℝ` over a subset `S : Set A`. -/
def argMaxSet (S : Set A) (f : A → ℝ) : Set A :=
  {a ∈ S | ∀ b ∈ S, f b ≤ f a}

/-- The `π₀`-centered version `R̄(x, a) := R(x, a) - E_{a' ∼ π₀(·|x)}[R(x, a')]`. -/
noncomputable def centerReward (π₀ : Kernel X A) (R : X × A → ℝ) (p : X × A) : ℝ :=
  R p - ∫ a', R (p.1, a') ∂(π₀ p.1)

/-- A reward function `R` is `π₀`-centered if `∫ a, R(x, a) dπ₀(·|x) = 0` for every context `x`. -/
def IsCentered (π₀ : Kernel X A) (R : X × A → ℝ) : Prop :=
  ∀ x : X, ∫ a, R (x, a) ∂(π₀ x) = 0

/-- The `π₀`-essential reward oscillation at context `x`, valued in `EReal` so that unbounded
rewards have infinite oscillation rather than totalizing to `0`. -/
noncomputable def essOsc (π₀ : Kernel X A) (R : X × A → ℝ) (x : X) : EReal :=
  essSup (fun a ↦ (R (x, a) : EReal)) (π₀ x) - essInf (fun a ↦ (R (x, a) : EReal)) (π₀ x)

/-- A reward `R` is `B`-oscillation-bounded w.r.t. `π₀` if `osc_{π₀}(R)(x) ≤ 2 B` for all `x`. -/
def IsOscBounded (π₀ : Kernel X A) (R : X × A → ℝ) (B : ℝ) : Prop :=
  ∀ x : X, essOsc π₀ R x ≤ ((2 * B : ℝ) : EReal)

/-- KL-tilted policy `π_R(· | x) ∝ π₀(· | x) exp(η R(x, ·))` via Mathlib's `Measure.tilted`. -/
noncomputable def klTiltPolicy (π₀ : Kernel X A) (η : ℝ) (R : X × A → ℝ) (x : X) : Measure A :=
  (π₀ x).tilted (fun a ↦ η * R (x, a))

/-- Reward vector `v_R(x, a) := (R(x, a_1), ..., R(x, a_K)) ∈ ℝ^K` for a slate `a`. -/
def mnlVec {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) : Fin K → ℝ :=
  fun k ↦ R (x, a k)

/-- Multinomial logit choice probability `P_R(y = k | x, a)`. -/
noncomputable def mnlChoiceProb {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) (k : Fin K) : ℝ :=
  mnlProb (mnlVec R x a) k

/-- Multinomial logit choice measure `P_R(· | x, a)` on `Fin K`. -/
noncomputable def mnlChoiceMeasure {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) :
    Measure (Fin K) :=
  mnlMeasure (mnlVec R x a)

/-- Empirical MNL preference risk `L̂_t(R) = (1/t) ∑_{s < t} ℓ(v_R(x_s, a_s), y_s)`. -/
noncomputable def empiricalRisk {K : ℕ} (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin K → A) (ys : ℕ → Fin K) (R : X × A → ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, mnlLoss (mnlVec R (xs s) (as s)) (ys s)

/-- `Rhat` is an exact ERM minimizer of `L̂_t` over reward class `F`. -/
def IsERMMinimizer {K : ℕ} {ρ : Type*} [FunLike ρ (X × A) ℝ] (F : Set ρ) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin K → A) (ys : ℕ → Fin K) (Rhat : ρ) : Prop :=
  Rhat ∈ F ∧ ∀ R ∈ F, empiricalRisk t xs as ys Rhat ≤ empiricalRisk t xs as ys R

/-- `K`-fold i.i.d. slate measure `μ^{\otimes K}` on `Fin K → A`. -/
noncomputable def slateMeasure (K : ℕ) (μ : Measure A) : Measure (Fin K → A) :=
  Measure.pi (fun _ : Fin K ↦ μ)

/-- Expected MNL log-loss `E_{Y ∼ P_{Rstar}(·|x,a)}[ℓ(v_R(x, a), Y)]`. -/
noncomputable def expectedMnlLoss {K : ℕ} (Rstar R : X × A → ℝ) (x : X) (a : Fin K → A) : ℝ :=
  ∑ k : Fin K, mnlProb (mnlVec Rstar x a) k * mnlLoss (mnlVec R x a) k

/-- Truth-centered population MNL loss `L_{Rstar}(R)`. -/
noncomputable def populationLoss (K : ℕ) (d₀ : Measure X) (π₀ : Kernel X A)
    (Rstar R : X × A → ℝ) : ℝ :=
  ∫ x, (∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))) ∂d₀

/-- Truth-centered expected one-step temperature-zero regret `G_{Rstar}(R)`. -/
noncomputable def oneStepRegret (d₀ : Measure X) (sel : (X × A → ℝ) → X → A)
    (Rstar R : X × A → ℝ) : ℝ :=
  ∫ x, (Rstar (x, sel Rstar x) - Rstar (x, sel R x)) ∂d₀

/-- Expected cumulative temperature-zero regret up to horizon `T`. -/
noncomputable def cumulativeRegret {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d₀ : Measure X) (sel : (X × A → ℝ) → X → A)
    (Rstar : X × A → ℝ) (Rhat : ℕ → Ω → (X × A → ℝ)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ ω, oneStepRegret d₀ sel Rstar (Rhat t ω) ∂P

/-- Pairwise logistic sigmoid `σ(u) = (1 + exp(-u))⁻¹`. -/
noncomputable def sigmoid (u : ℝ) : ℝ :=
  (1 + Real.exp (-u))⁻¹

/-- Canonical KL-tilt density `exp(η R(x, a)) / ∫ exp(η R(x, a')) dπ₀(·|x)` on `X × A`. -/
noncomputable def klTiltDensity (π₀ : Kernel X A) (η : ℝ) (R : X × A → ℝ) (x : X) (a : A) : ℝ :=
  Real.exp (η * R (x, a)) / ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x)

end BasicObjects

section BoundedRewardSpace

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]

/-- Measurable reward functions `X × A → ℝ` that are bounded on the reference support graph
`S_{π₀}`. Endowed with the pseudometric induced by the canonical restriction to `ℓ∞(S_{π₀})`,
so `dist R₁ R₂ = ‖R₁ - R₂‖_{∞, supp(π₀)}`. -/
@[ext]
structure BoundedReward (π₀ : Kernel X A) where
  /-- Underlying reward function `X × A → ℝ`. -/
  toFun : X × A → ℝ
  /-- Measurability of the reward function. -/
  measurable_toFun : Measurable toFun
  /-- Boundedness of the reward function on `supportGraph π₀`. -/
  memℓp_support : Memℓp (fun p : supportGraph π₀ ↦ toFun p.1) ∞

instance instFunLikeBoundedReward (π₀ : Kernel X A) :
    FunLike (BoundedReward π₀) (X × A) ℝ where
  coe R := R.toFun
  coe_injective _ _ h := BoundedReward.ext h

/-- The zero reward function `0 : BoundedReward π₀`. -/
def zeroBoundedReward (π₀ : Kernel X A) : BoundedReward π₀ where
  toFun _ := 0
  measurable_toFun := measurable_const
  memℓp_support := zero_memℓp

/-- Canonical restriction of a `BoundedReward π₀` to `ℓ∞(S_{π₀})`. -/
noncomputable def BoundedReward.toLpInfty {π₀ : Kernel X A} (R : BoundedReward π₀) :
    lp (fun _ : supportGraph π₀ ↦ ℝ) ∞ :=
  ⟨fun p ↦ R p.1, R.memℓp_support⟩

/-- Supportwise supremum norm `‖R‖_{∞, supp(π₀)} := sup_{(x, a) ∈ S_{π₀}} |R(x, a)|`. -/
noncomputable def suppNorm {π₀ : Kernel X A} (R : BoundedReward π₀) : ℝ :=
  ‖R.toLpInfty‖

/-- `BoundedReward π₀` carries the pseudometric induced by `‖·‖_{∞, supp(π₀)}`. -/
noncomputable instance instPseudoMetricSpaceBoundedReward (π₀ : Kernel X A) :
    PseudoMetricSpace (BoundedReward π₀) :=
  PseudoMetricSpace.induced BoundedReward.toLpInfty inferInstance

theorem BoundedReward.dist_eq {π₀ : Kernel X A} (R₁ R₂ : BoundedReward π₀) :
    dist R₁ R₂ = ‖R₁.toLpInfty - R₂.toLpInfty‖ := by
  exact dist_eq_norm R₁.toLpInfty R₂.toLpInfty

theorem suppNorm_nonneg {π₀ : Kernel X A} (R : BoundedReward π₀) : 0 ≤ suppNorm R :=
  norm_nonneg _

theorem abs_apply_le_suppNorm {π₀ : Kernel X A} (R : BoundedReward π₀)
    {x : X} {a : A} (ha : a ∈ supportAt π₀ x) :
    |R (x, a)| ≤ suppNorm R := by
  have h := lp.norm_apply_le_norm (p := ∞) (by simp) R.toLpInfty ⟨(x, a), ha⟩
  simpa [suppNorm, BoundedReward.toLpInfty, Real.norm_eq_abs] using h

theorem abs_sub_le_dist {π₀ : Kernel X A} (R₁ R₂ : BoundedReward π₀)
    {x : X} {a : A} (ha : a ∈ supportAt π₀ x) :
    |R₁ (x, a) - R₂ (x, a)| ≤ dist R₁ R₂ := by
  have h := lp.norm_apply_le_norm (p := ∞) (by simp) (R₁.toLpInfty - R₂.toLpInfty) ⟨(x, a), ha⟩
  rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] at h
  rw [BoundedReward.dist_eq]
  exact h

theorem suppNorm_le_iff {π₀ : Kernel X A} (R : BoundedReward π₀) {B : ℝ} (hB : 0 ≤ B) :
    suppNorm R ≤ B ↔ ∀ x : X, ∀ a ∈ supportAt π₀ x, |R (x, a)| ≤ B := by
  constructor
  · intro h x a ha
    exact (abs_apply_le_suppNorm R ha).trans h
  · intro h
    refine lp.norm_le_of_forall_le hB fun ⟨⟨x, a⟩, ha⟩ ↦ ?_
    simpa [BoundedReward.toLpInfty, Real.norm_eq_abs] using h x a ha

theorem dist_le_iff {π₀ : Kernel X A} (R₁ R₂ : BoundedReward π₀) {ε : ℝ} (hε : 0 ≤ ε) :
    dist R₁ R₂ ≤ ε ↔ ∀ x : X, ∀ a ∈ supportAt π₀ x, |R₁ (x, a) - R₂ (x, a)| ≤ ε := by
  constructor
  · intro h x a ha
    exact (abs_sub_le_dist R₁ R₂ ha).trans h
  · intro h
    rw [BoundedReward.dist_eq]
    refine lp.norm_le_of_forall_le hε fun ⟨⟨x, a⟩, ha⟩ ↦ ?_
    rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply]
    exact h x a ha

theorem suppNorm_zeroBoundedReward (π₀ : Kernel X A) :
    suppNorm (zeroBoundedReward π₀) = 0 := by
  have h : (zeroBoundedReward π₀).toLpInfty = 0 := by
    ext ⟨p, hp⟩; rfl
  simp [suppNorm, h]

theorem dist_zeroBoundedReward {π₀ : Kernel X A} (R : BoundedReward π₀) :
    dist R (zeroBoundedReward π₀) = suppNorm R := by
  have h : (zeroBoundedReward π₀).toLpInfty = 0 := by
    ext ⟨p, hp⟩; rfl
  simp [BoundedReward.dist_eq, suppNorm, h]

theorem continuous_toLpInfty (π₀ : Kernel X A) :
    Continuous (BoundedReward.toLpInfty (π₀ := π₀)) := by
  exact continuous_induced_dom

end BoundedRewardSpace

section SlateKernelAndMeasurability

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

/-- `K`-fold i.i.d. product kernel `π^{\otimes K}` from `X` to `Fin K → A`, constructed by
iterating `Kernel.prod` so that `(slateKernel K π) x = slateMeasure K (π x)`. -/
noncomputable def slateKernel : (K : ℕ) → Kernel X A → Kernel X (Fin K → A)
  | 0, _ => Kernel.const X (Measure.dirac Fin.elim0)
  | K + 1, π =>
      (π ×ₖ slateKernel K π).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ A) 0).symm

instance instIsMarkovKernelSlateKernel (K : ℕ) (π : Kernel X A) [IsMarkovKernel π] :
    IsMarkovKernel (slateKernel K π) := by
  induction K with
  | zero =>
    change IsMarkovKernel (Kernel.const X (Measure.dirac Fin.elim0))
    infer_instance
  | succ K ih =>
    dsimp only [slateKernel]
    exact Kernel.IsMarkovKernel.map (π ×ₖ slateKernel K π) (by fun_prop)

/-- `(slateKernel K π) x` coincides with `slateMeasure K (π x)` for every Markov kernel `π`. -/
theorem slateKernel_apply (K : ℕ) (π : Kernel X A) [IsMarkovKernel π] (x : X) :
    slateKernel K π x = slateMeasure K (π x) := by
  induction K with
  | zero =>
    rw [slateKernel, Kernel.const_apply, slateMeasure]
    symm
    refine Measure.pi_eq fun s _ ↦ ?_
    have hfin : (Set.univ.pi s) = Set.univ := by
      ext f
      simp only [Set.mem_univ_pi, Set.mem_univ, iff_true]
      intro i; exact Fin.elim0 i
    rw [hfin]
    simp
  | succ K ih =>
    rw [slateKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, ih, slateMeasure]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ A) 0).symm ⁻¹'
        Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun i : Fin K ↦ s i.succ) := by
      ext ⟨a, f⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ]
      rfl
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

theorem slateMeasure_eq_pi (K : ℕ) (μ : Measure A) :
    slateMeasure K μ = Measure.pi (fun _ : Fin K ↦ μ) := by
  rfl

instance instIsProbabilityMeasureSlateMeasure (K : ℕ) (μ : Measure A)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (slateMeasure K μ) := by
  rw [slateMeasure_eq_pi]
  infer_instance

theorem slateMeasure_succ_eq_map_prod (K : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    slateMeasure (K + 1) μ =
      (μ.prod (slateMeasure K μ)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ A) 0).symm := by
  have h := slateKernel_apply (K + 1) (Kernel.const Unit μ) ()
  rw [slateKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply,
    slateKernel_apply, Kernel.const_apply] at h
  exact h.symm

end SlateKernelAndMeasurability

section RegularityConditions

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- A measurable temperature-zero argmax selector on `S_x` for a reward class `F` (and `0`),
satisfying the common support-extensional tie-breaking convention (`main.tex:541-545`). -/
structure IsSupportArgMaxSelector (π₀ : Kernel X A) (F : Set (BoundedReward π₀))
    (sel : (X × A → ℝ) → X → A) : Prop where
  /-- Measurability of `a_R` for every `R ∈ F`. -/
  measurable_mem : ∀ R ∈ F, Measurable (sel R)
  /-- Measurability of `a_0`. -/
  measurable_zero : Measurable (sel (zeroBoundedReward π₀))
  /-- Optimality: `a_R(x) ∈ argmax_{a ∈ S_x} R(x, a)` for every `R ∈ F` and `x ∈ X`. -/
  mem_argMax : ∀ R ∈ F, ∀ x : X, sel R x ∈ argMaxSet (supportAt π₀ x) (fun a ↦ R (x, a))
  /-- Support membership for the zero initialization `a_0(x) ∈ S_x`. -/
  zero_mem_support : ∀ x : X, sel (zeroBoundedReward π₀) x ∈ supportAt π₀ x
  /-- Common tie-breaking convention: `a_R(x)` depends only on `R(x, ·)` restricted to `S_x`. -/
  support_ext : ∀ (R₁ R₂ : X × A → ℝ) (x : X),
    (∀ a ∈ supportAt π₀ x, R₁ (x, a) = R₂ (x, a)) → sel R₁ x = sel R₂ x

/-- Condition `(C1)` (`as:NP1`, `main.tex:613-620`): the induced reward class `F_P` of centered
measurable rewards is compact under `‖·‖_{∞, supp(π₀)}`, and for every `R ∈ F_P`, `a ↦ R(x, a)`
is continuous on `S_x` for `d₀`-a.e. `x`. -/
structure CompactContinuousRewardClass (d₀ : Measure X) (π₀ : Kernel X A)
    (F : Set (BoundedReward π₀)) : Prop where
  /-- Compactness of `F` under `‖·‖_{∞, supp(π₀)}`. -/
  isCompact : IsCompact F
  /-- Supportwise continuity of `a ↦ R(x, a)` for `d₀`-a.e. `x`. -/
  continuousOn_support : ∀ R ∈ F, ∀ᵐ x ∂d₀, ContinuousOn (fun a ↦ R (x, a)) (supportAt π₀ x)
  /-- `π₀`-centering of every reward in `F`. -/
  centered : ∀ R ∈ F, IsCentered π₀ R

/-- Condition `(C2)` (`as:NP2`, `main.tex:622-634`): uniform positive reward gap `Δmin > 0`
separating the unique optimal action `a_p(X)` from every other action in `S_X` `d₀`-a.s. -/
structure HasRewardGap {P_idx : Type*} (d₀ : Measure X) (π₀ : Kernel X A)
    (sel : (X × A → ℝ) → X → A) (P : Set P_idx) (R : P_idx → BoundedReward π₀)
    (Δmin : ℝ) : Prop where
  /-- Strict positivity of the gap constant `Δmin`. -/
  gap_pos : 0 < Δmin
  /-- Almost-sure margin `R_p(X, a_p(X)) - R_p(X, a) ≥ Δmin` for all `a ∈ S_X \ {a_p(X)}`. -/
  gap_ae : ∀ p ∈ P, ∀ᵐ x ∂d₀,
    ∀ a ∈ supportAt π₀ x, a ≠ sel (R p) x → Δmin ≤ R p (x, sel (R p) x) - R p (x, a)

/-- Uniform supportwise reward envelope `B_P := sup_{R ∈ F_P} ‖R‖_{∞, supp(π₀)}`. -/
noncomputable def uniformEnvelope {π₀ : Kernel X A} (F : Set (BoundedReward π₀)) : ℝ :=
  sSup (suppNorm '' F)

/-- Maximum one-step reward gap
`Δ_max^P := sup_{p ∈ P, x ∈ X, a ∈ S_x} (R_p(x, a_p(x)) - R_p(x, a))`. -/
noncomputable def maxRewardGap {P_idx : Type*} {π₀ : Kernel X A}
    (sel : (X × A → ℝ) → X → A) (P : Set P_idx) (R : P_idx → BoundedReward π₀) : ℝ :=
  sSup {d : ℝ | ∃ p ∈ P, ∃ x : X, ∃ a ∈ supportAt π₀ x,
    d = R p (x, sel (R p) x) - R p (x, a)}

/-- Uniform likelihood-ratio bound `β := exp(2 η B_P)` of KL-tilted policies. -/
noncomputable def tiltRatioBound {π₀ : Kernel X A} (η : ℝ) (F : Set (BoundedReward π₀)) : ℝ :=
  Real.exp (2 * η * uniformEnvelope F)

end RegularityConditions

section DPOObjects

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]

/-- Induced DPO policy class `Π_F^{DPO} := {π_R : R ∈ F}` (`main.tex:440-443`). -/
noncomputable def dpoPolicyClass (π₀ : Kernel X A) (η : ℝ) (F : Set (BoundedReward π₀)) :
    Set (X → Measure A) :=
  (fun R : BoundedReward π₀ ↦ klTiltPolicy π₀ η R) '' F

/-- Extended DPO policy class `Π_P^{DPO,0} := Π_P^{DPO} ∪ {π₀}` (`main.tex:808-811`). -/
noncomputable def dpoPolicyClassZero (π₀ : Kernel X A) (η : ℝ) (F : Set (BoundedReward π₀)) :
    Set (X → Measure A) :=
  dpoPolicyClass π₀ η F ∪ {fun x ↦ π₀ x}

/-- Exact online DPO empirical loss for `K = 2` using the intrinsic density ratio
`ρ_π(x, a)` (`main.tex:454-466`). -/
noncomputable def dpoEmpiricalRisk (η : ℝ) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin 2 → A) (ys : ℕ → Fin 2)
    (density : X → A → ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
    -Real.log (sigmoid (η⁻¹ *
      (Real.log (density (xs s) (as s (ys s))) -
       Real.log (density (xs s) (as s (1 - ys s))))))

/-- Temperature-zero regret `G_p^{DPO}(π)` of a policy `π` with temperature-zero selector
`a_π : X → A` (`main.tex:826-831`). -/
noncomputable def dpoOneStepRegret (d₀ : Measure X) (sel : (X × A → ℝ) → X → A)
    (Rstar : X × A → ℝ) (aPi : X → A) : ℝ :=
  ∫ x, (Rstar (x, sel Rstar x) - Rstar (x, aPi x)) ∂d₀

end DPOObjects

section SemanticAPI

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

omit [BorelSpace A] in
/-- For a Markov kernel `π₀` on a separable metric space, `supportAt π₀ x` is nonempty. -/
theorem supportAt_nonempty (π₀ : Kernel X A) [IsMarkovKernel π₀] (x : X) :
    (supportAt π₀ x).Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero (π₀ x))

omit [BorelSpace A] in
/-- For a Markov kernel `π₀` on a separable metric space, `a ∈ supportAt π₀ x` holds
`π₀(· | x)`-almost surely. -/
theorem supportAt_mem_ae (π₀ : Kernel X A) (x : X) :
    ∀ᵐ a ∂(π₀ x), a ∈ supportAt π₀ x :=
  Measure.support_mem_ae

/-- The support graph `S_{π₀} = {(x, a) | a ∈ supp(π₀(· | x))}` is measurable in `X × A`
whenever `A` is a separable metric space (via a countable basis of open sets). -/
theorem measurableSet_supportGraph (π₀ : Kernel X A) :
    MeasurableSet (supportGraph π₀) := by
  have hcompl : (supportGraph π₀)ᶜ =
      ⋃ B ∈ TopologicalSpace.countableBasis A, {x : X | π₀ x B = 0} ×ˢ B := by
    ext ⟨x, a⟩
    simp only [Set.mem_compl_iff, supportGraph, supportAt, Set.mem_ofPred_eq,
      Measure.notMem_support_iff_exists, Set.mem_iUnion, Set.mem_prod, exists_prop]
    constructor
    · rintro ⟨U, hU, hU0⟩
      obtain ⟨B, hB_mem, haB, hBU⟩ :=
        (TopologicalSpace.isBasis_countableBasis A).mem_nhds_iff.mp hU
      exact ⟨B, hB_mem, le_antisymm ((measure_mono hBU).trans hU0.le) zero_le, haB⟩
    · rintro ⟨B, hB_mem, hB0, haB⟩
      have hB_open : IsOpen B := TopologicalSpace.isOpen_of_mem_countableBasis hB_mem
      exact ⟨B, hB_open.mem_nhds haB, hB0⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  refine MeasurableSet.biUnion (TopologicalSpace.countable_countableBasis A) fun B hB ↦ ?_
  have hB_open : IsOpen B := TopologicalSpace.isOpen_of_mem_countableBasis hB
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hx_meas : MeasurableSet {x : X | π₀ x B = 0} :=
    (π₀.measurable_coe hB_meas) (MeasurableSet.singleton 0)
  exact hx_meas.prod hB_meas

omit [BorelSpace A] in
/-- Every `BoundedReward` is integrable with respect to `π₀ x` for every context `x`. -/
theorem BoundedReward.integrable_slice {π₀ : Kernel X A} [IsMarkovKernel π₀]
    (R : BoundedReward π₀) (x : X) :
    Integrable (fun a ↦ R (x, a)) (π₀ x) := by
  refine Integrable.of_bound
    (R.measurable_toFun.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (suppNorm R) ?_
  filter_upwards [supportAt_mem_ae π₀ x] with a ha
  simpa [Real.norm_eq_abs] using abs_apply_le_suppNorm R ha

omit [BorelSpace A] in
/-- For any `BoundedReward`, `a ↦ exp(η * R(x, a))` is integrable with respect to `π₀ x`. -/
theorem BoundedReward.integrable_exp_slice {π₀ : Kernel X A} [IsMarkovKernel π₀]
    (R : BoundedReward π₀) (η : ℝ) (x : X) :
    Integrable (fun a ↦ Real.exp (η * R (x, a))) (π₀ x) := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (R.measurable_toFun.comp (measurable_const.prodMk measurable_id)))
    ).aestronglyMeasurable
    (Real.exp (|η| * suppNorm R)) ?_
  filter_upwards [supportAt_mem_ae π₀ x] with a ha
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc η * R (x, a) ≤ |η * R (x, a)| := le_abs_self _
    _ = |η| * |R (x, a)| := abs_mul _ _
    _ ≤ |η| * suppNorm R := mul_le_mul_of_nonneg_left (abs_apply_le_suppNorm R ha) (abs_nonneg η)

omit [BorelSpace A] in
/-- For a bounded reward, `klTiltPolicy π₀ η R x` is a probability measure. -/
theorem isProbabilityMeasure_klTiltPolicy {π₀ : Kernel X A} [IsMarkovKernel π₀]
    (R : BoundedReward π₀) (η : ℝ) (x : X) :
    IsProbabilityMeasure (klTiltPolicy π₀ η R x) :=
  isProbabilityMeasure_tilted (R.integrable_exp_slice η x)

omit [SeparableSpace A] [BorelSpace A] in
/-- Under `(C1)`, the uniform envelope `B_P` is finite (every `R ∈ F` satisfies `suppNorm R ≤ B_P`)
and nonnegative whenever `F` is nonempty. -/
theorem CompactContinuousRewardClass.bddAbove_suppNorm {d₀ : Measure X} {π₀ : Kernel X A}
    {F : Set (BoundedReward π₀)} (hC1 : CompactContinuousRewardClass d₀ π₀ F) :
    BddAbove (suppNorm '' F) := by
  have hcont : Continuous (suppNorm (π₀ := π₀)) :=
    continuous_norm.comp (continuous_toLpInfty π₀)
  exact (hC1.isCompact.image hcont).bddAbove

omit [SeparableSpace A] [BorelSpace A] in
theorem CompactContinuousRewardClass.suppNorm_le_uniformEnvelope {d₀ : Measure X}
    {π₀ : Kernel X A} {F : Set (BoundedReward π₀)}
    (hC1 : CompactContinuousRewardClass d₀ π₀ F) {R : BoundedReward π₀} (hR : R ∈ F) :
    suppNorm R ≤ uniformEnvelope F :=
  le_csSup hC1.bddAbove_suppNorm ⟨R, hR, rfl⟩

omit [SeparableSpace A] [BorelSpace A] in
theorem CompactContinuousRewardClass.uniformEnvelope_nonneg {d₀ : Measure X}
    {π₀ : Kernel X A} {F : Set (BoundedReward π₀)}
    (hC1 : CompactContinuousRewardClass d₀ π₀ F) (hF : F.Nonempty) :
    0 ≤ uniformEnvelope F := by
  obtain ⟨R, hR⟩ := hF
  exact (suppNorm_nonneg R).trans (hC1.suppNorm_le_uniformEnvelope hR)

omit [SeparableSpace A] [BorelSpace A] in
/-- Under `(C1)`, `Δ_max^P ≤ 2 B_P` (`main.tex:693`). -/
theorem maxRewardGap_le_two_mul_uniformEnvelope {P_idx : Type*} {d₀ : Measure X}
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    (hP : P.Nonempty) (hX : Nonempty X) :
    maxRewardGap sel P R ≤ 2 * uniformEnvelope (R '' P) := by
  refine csSup_le ?_ ?_
  · obtain ⟨p, hp⟩ := hP
    obtain ⟨x⟩ := hX
    have hmem : sel (R p) x ∈ supportAt π₀ x := (hsel.mem_argMax (R p) ⟨p, hp, rfl⟩ x).1
    exact ⟨0, p, hp, x, sel (R p) x, hmem, (sub_self _).symm⟩
  · rintro d ⟨p, hp, x, a, ha, rfl⟩
    have hsel_mem : sel (R p) x ∈ supportAt π₀ x := (hsel.mem_argMax (R p) ⟨p, hp, rfl⟩ x).1
    have h1 : |R p (x, sel (R p) x)| ≤ uniformEnvelope (R '' P) :=
      (abs_apply_le_suppNorm (R p) hsel_mem).trans
        (hC1.suppNorm_le_uniformEnvelope ⟨p, hp, rfl⟩)
    have h2 : |R p (x, a)| ≤ uniformEnvelope (R '' P) :=
      (abs_apply_le_suppNorm (R p) ha).trans (hC1.suppNorm_le_uniformEnvelope ⟨p, hp, rfl⟩)
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

omit [SeparableSpace A] [BorelSpace A] in
theorem maxRewardGap_nonneg {P_idx : Type*} {π₀ : Kernel X A}
    {sel : (X × A → ℝ) → X → A} {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1_bdd : BddAbove {d : ℝ | ∃ p ∈ P, ∃ x : X, ∃ a ∈ supportAt π₀ x,
      d = R p (x, sel (R p) x) - R p (x, a)})
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    (hP : P.Nonempty) (hX : Nonempty X) :
    0 ≤ maxRewardGap sel P R := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨x⟩ := hX
  have hmem : sel (R p) x ∈ supportAt π₀ x := (hsel.mem_argMax (R p) ⟨p, hp, rfl⟩ x).1
  exact le_csSup hC1_bdd ⟨p, hp, x, sel (R p) x, hmem, (sub_self _).symm⟩

omit [SeparableSpace A] [BorelSpace A] in
/-- Every gap `R_p(x, a_p(x)) - R_p(x, a)` for `a ∈ S_x` is bounded above by `Δ_max^P`. -/
theorem sub_le_maxRewardGap {P_idx : Type*} {d₀ : Measure X}
    {π₀ : Kernel X A} {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {p : P_idx} (hp : p ∈ P) (x : X) {a : A} (ha : a ∈ supportAt π₀ x) :
    R p (x, sel (R p) x) - R p (x, a) ≤ maxRewardGap sel P R := by
  refine le_csSup ?_ ⟨p, hp, x, a, ha, rfl⟩
  refine ⟨2 * uniformEnvelope (R '' P), ?_⟩
  rintro d ⟨q, hq, y, b, hb, rfl⟩
  have hsel_mem : sel (R q) y ∈ supportAt π₀ y := (hsel.mem_argMax (R q) ⟨q, hq, rfl⟩ y).1
  have h1 : |R q (y, sel (R q) y)| ≤ uniformEnvelope (R '' P) :=
    (abs_apply_le_suppNorm (R q) hsel_mem).trans (hC1.suppNorm_le_uniformEnvelope ⟨q, hq, rfl⟩)
  have h2 : |R q (y, b)| ≤ uniformEnvelope (R '' P) :=
    (abs_apply_le_suppNorm (R q) hb).trans (hC1.suppNorm_le_uniformEnvelope ⟨q, hq, rfl⟩)
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

omit [SeparableSpace A] [BorelSpace A] in
/-- For a bounded reward `R`, `expectedMnlLoss` is bounded in `[0, log K + 2 B]` on `S_x^K`. -/
theorem expectedMnlLoss_bounds {K : ℕ} [NeZero K] {π₀ : Kernel X A}
    (Rstar R : BoundedReward π₀) {B : ℝ} (hRB : suppNorm R ≤ B)
    (x : X) {a : Fin K → A} (ha : ∀ k, a k ∈ supportAt π₀ x) :
    0 ≤ expectedMnlLoss (K := K) Rstar R x a ∧
      expectedMnlLoss (K := K) Rstar R x a ≤ Real.log K + 2 * B := by
  have h0 : ∀ k : Fin K, 0 ≤ mnlLoss (mnlVec R x a) k := fun k ↦ mnlLoss_nonneg _ k
  have hup : ∀ k : Fin K, mnlLoss (mnlVec R x a) k ≤ Real.log K + 2 * B := by
    intro k
    refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) k
    dsimp only [mnlVec]
    have hj := abs_apply_le_suppNorm R (ha j)
    have hl := abs_apply_le_suppNorm R (ha l)
    linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (mnlProb_pos _ k).le (h0 k), ?_⟩
  calc expectedMnlLoss (K := K) Rstar R x a
      ≤ ∑ k : Fin K, mnlProb (mnlVec Rstar x a) k * (Real.log K + 2 * B) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hup k) (mnlProb_pos _ k).le
    _ = (∑ k : Fin K, mnlProb (mnlVec Rstar x a) k) * (Real.log K + 2 * B) := by
        rw [← Finset.sum_mul]
    _ = Real.log K + 2 * B := by rw [sum_mnlProb, one_mul]

omit [BorelSpace A] in
/-- The `K`-fold slate measure puts full mass on `S_x^K`. -/
theorem slate_mem_supportAt_ae (K : ℕ) (π₀ : Kernel X A) [IsMarkovKernel π₀] (x : X) :
    ∀ᵐ a ∂(slateMeasure K (π₀ x)), ∀ k : Fin K, a k ∈ supportAt π₀ x := by
  rw [ae_all_iff]
  intro k
  have heval : MeasurePreserving (Function.eval k) (slateMeasure K (π₀ x)) (π₀ x) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ π₀ x) k
  exact heval.quasiMeasurePreserving.ae (supportAt_mem_ae π₀ x)

end SemanticAPI

section BasicAPILemmas

variable {X A : Type*}

theorem supportAt_eq_support [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    (π₀ : Kernel X A) (x : X) :
    supportAt π₀ x = (π₀ x).support := by
  rfl

theorem mem_supportAt_iff [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    (π₀ : Kernel X A) (x : X) (a : A) :
    a ∈ supportAt π₀ x ↔ a ∈ (π₀ x).support := by
  rfl

theorem mem_supportGraph_iff [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    (π₀ : Kernel X A) (p : X × A) :
    p ∈ supportGraph π₀ ↔ p.2 ∈ supportAt π₀ p.1 := by
  rfl

theorem mem_argMaxSet_iff (S : Set A) (f : A → ℝ) (a : A) :
    a ∈ argMaxSet S f ↔ a ∈ S ∧ ∀ b ∈ S, f b ≤ f a := by
  rfl

theorem argMaxSet_sub_const (S : Set A) (f : A → ℝ) (c : ℝ) :
    argMaxSet S (fun b ↦ f b - c) = argMaxSet S f := by
  ext b
  simp only [argMaxSet, Set.mem_ofPred_eq, sub_le_sub_iff_right]

theorem centerReward_apply [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (R : X × A → ℝ) (x : X) (a : A) :
    centerReward π₀ R (x, a) = R (x, a) - ∫ a', R (x, a') ∂(π₀ x) := by
  rfl

theorem essOsc_eq_sub [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (R : X × A → ℝ) (x : X) :
    essOsc π₀ R x =
      essSup (fun a ↦ (R (x, a) : EReal)) (π₀ x) -
        essInf (fun a ↦ (R (x, a) : EReal)) (π₀ x) := by
  rfl

theorem isOscBounded_iff [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (R : X × A → ℝ) (B : ℝ) :
    IsOscBounded π₀ R B ↔ ∀ x : X, essOsc π₀ R x ≤ ((2 * B : ℝ) : EReal) := by
  rfl

theorem isCentered_iff [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (R : X × A → ℝ) :
    IsCentered π₀ R ↔ ∀ x : X, ∫ a, R (x, a) ∂(π₀ x) = 0 := by
  rfl

theorem klTiltPolicy_eq_tilted [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (η : ℝ) (R : X × A → ℝ) (x : X) :
    klTiltPolicy π₀ η R x = (π₀ x).tilted (fun a ↦ η * R (x, a)) := by
  rfl

theorem klTiltPolicy_zero [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    (π₀ : Kernel X A) [IsMarkovKernel π₀] (η : ℝ) (x : X) :
    klTiltPolicy π₀ η (zeroBoundedReward π₀) x = π₀ x := by
  change (π₀ x).tilted (fun _ ↦ η * 0) = π₀ x
  simp [mul_zero]

theorem klTiltDensity_eq_div [MeasurableSpace X] [MeasurableSpace A]
    (π₀ : Kernel X A) (η : ℝ) (R : X × A → ℝ) (x : X) (a : A) :
    klTiltDensity π₀ η R x a =
      Real.exp (η * R (x, a)) / ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) := by
  rfl

theorem mnlVec_apply {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) (k : Fin K) :
    mnlVec R x a k = R (x, a k) := by
  rfl

@[fun_prop]
theorem measurable_mnlVec [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    {K : ℕ} {π₀ : Kernel X A} (R : BoundedReward π₀) :
    Measurable (fun p : X × (Fin K → A) ↦ mnlVec R p.1 p.2) :=
  Measurable.of_eval fun k ↦
    R.measurable_toFun.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

theorem mnlChoiceProb_apply {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) (k : Fin K) :
    mnlChoiceProb R x a k = mnlProb (mnlVec R x a) k := by
  rfl

theorem mnlChoiceMeasure_eq {K : ℕ} (R : X × A → ℝ) (x : X) (a : Fin K → A) :
    mnlChoiceMeasure R x a = mnlMeasure (mnlVec R x a) := by
  rfl

theorem expectedMnlLoss_eq_sum {K : ℕ} (Rstar R : X × A → ℝ) (x : X) (a : Fin K → A) :
    expectedMnlLoss (K := K) Rstar R x a =
      ∑ k : Fin K, mnlProb (mnlVec Rstar x a) k * mnlLoss (mnlVec R x a) k := by
  rfl

theorem expectedMnlLoss_sub_eq_sum {K : ℕ} (Rstar R₁ R₂ : X × A → ℝ) (x : X) (a : Fin K → A) :
    expectedMnlLoss (K := K) Rstar R₁ x a - expectedMnlLoss (K := K) Rstar R₂ x a =
      ∑ k : Fin K, mnlProb (mnlVec Rstar x a) k *
        (mnlLoss (mnlVec R₁ x a) k - mnlLoss (mnlVec R₂ x a) k) := by
  simp only [expectedMnlLoss, ← Finset.sum_sub_distrib, ← mul_sub]

theorem expectedMnlLoss_sub_left_eq_sum {K : ℕ} (R₁ R₂ R : X × A → ℝ) (x : X) (a : Fin K → A) :
    expectedMnlLoss (K := K) R₁ R x a - expectedMnlLoss (K := K) R₂ R x a =
      ∑ k : Fin K, (mnlProb (mnlVec R₁ x a) k - mnlProb (mnlVec R₂ x a) k) *
        mnlLoss (mnlVec R x a) k := by
  simp only [expectedMnlLoss, ← Finset.sum_sub_distrib, ← sub_mul]

theorem populationLoss_eq_integral [MeasurableSpace X] [MeasurableSpace A]
    (K : ℕ) (d₀ : Measure X) (π₀ : Kernel X A) (Rstar R : X × A → ℝ) :
    populationLoss K d₀ π₀ Rstar R =
      ∫ x, (∫ a, expectedMnlLoss (K := K) Rstar R x a ∂(slateMeasure K (π₀ x))) ∂d₀ := by
  rfl

theorem oneStepRegret_eq_integral [MeasurableSpace X]
    (d₀ : Measure X) (sel : (X × A → ℝ) → X → A) (Rstar R : X × A → ℝ) :
    oneStepRegret d₀ sel Rstar R =
      ∫ x, (Rstar (x, sel Rstar x) - Rstar (x, sel R x)) ∂d₀ := by
  rfl

theorem cumulativeRegret_eq_sum {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (d₀ : Measure X) (sel : (X × A → ℝ) → X → A)
    (Rstar : X × A → ℝ) (Rhat : ℕ → Ω → (X × A → ℝ)) (T : ℕ) :
    cumulativeRegret P d₀ sel Rstar Rhat T =
      ∑ t ∈ Finset.range T, ∫ ω, oneStepRegret d₀ sel Rstar (Rhat t ω) ∂P := by
  rfl

theorem empiricalRisk_eq_avg {K : ℕ} (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin K → A) (ys : ℕ → Fin K) (R : X × A → ℝ) :
    empiricalRisk t xs as ys R =
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, mnlLoss (mnlVec R (xs s) (as s)) (ys s) := by
  rfl

theorem empiricalRisk_congr {K : ℕ} (t : ℕ)
    {xs₁ xs₂ : ℕ → X} {as₁ as₂ : ℕ → Fin K → A} {ys₁ ys₂ : ℕ → Fin K} (R : X × A → ℝ)
    (hx : ∀ s ∈ Finset.range t, xs₁ s = xs₂ s)
    (ha : ∀ s ∈ Finset.range t, as₁ s = as₂ s)
    (hy : ∀ s ∈ Finset.range t, ys₁ s = ys₂ s) :
    empiricalRisk t xs₁ as₁ ys₁ R = empiricalRisk t xs₂ as₂ ys₂ R := by
  simp only [empiricalRisk]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hx s hs, ha s hs, hy s hs]

theorem dpoEmpiricalRisk_eq_avg (η : ℝ) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin 2 → A) (ys : ℕ → Fin 2) (density : X → A → ℝ) :
    dpoEmpiricalRisk η t xs as ys density =
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
        -Real.log (sigmoid (η⁻¹ *
          (Real.log (density (xs s) (as s (ys s))) -
           Real.log (density (xs s) (as s (1 - ys s)))))) := by
  rfl

theorem isERMMinimizer_iff {K : ℕ} {ρ : Type*} [FunLike ρ (X × A) ℝ] (F : Set ρ) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin K → A) (ys : ℕ → Fin K) (Rhat : ρ) :
    IsERMMinimizer F t xs as ys Rhat ↔
      Rhat ∈ F ∧ ∀ R ∈ F, empiricalRisk t xs as ys Rhat ≤ empiricalRisk t xs as ys R := by
  rfl

theorem tiltRatioBound_eq_exp [MeasurableSpace X] [MetricSpace A] [MeasurableSpace A]
    {π₀ : Kernel X A} (η : ℝ) (F : Set (BoundedReward π₀)) :
    tiltRatioBound η F = Real.exp (2 * η * uniformEnvelope F) := by
  rfl

theorem tiltRatioBound_inv_eq_exp [MeasurableSpace X] [MetricSpace A] [MeasurableSpace A]
    {π₀ : Kernel X A} (η : ℝ) (F : Set (BoundedReward π₀)) :
    (tiltRatioBound η F)⁻¹ = Real.exp (-2 * η * uniformEnvelope F) := by
  rw [tiltRatioBound, ← Real.exp_neg]
  congr 1; ring

theorem sigmoid_eq_inv (u : ℝ) : sigmoid u = (1 + Real.exp (-u))⁻¹ := by
  rfl

theorem mem_dpoPolicyClass_iff [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
    (π₀ : Kernel X A) (η : ℝ) (F : Set (BoundedReward π₀)) (π : X → Measure A) :
    π ∈ dpoPolicyClass π₀ η F ↔ ∃ R ∈ F, klTiltPolicy π₀ η R = π := by
  rfl

theorem dpoOneStepRegret_eq_integral [MeasurableSpace X]
    (d₀ : Measure X) (sel : (X × A → ℝ) → X → A) (Rstar : X × A → ℝ) (aPi : X → A) :
    dpoOneStepRegret d₀ sel Rstar aPi = ∫ x, (Rstar (x, sel Rstar x) - Rstar (x, aPi x)) ∂d₀ := by
  rfl

theorem dpoOneStepRegret_eq_oneStepRegret [MeasurableSpace X]
    (d₀ : Measure X) (sel : (X × A → ℝ) → X → A) (Rstar R : X × A → ℝ) :
    dpoOneStepRegret d₀ sel Rstar (sel R) = oneStepRegret d₀ sel Rstar R := by
  rfl

end BasicAPILemmas

end Papers.arxiv_2604_17207
