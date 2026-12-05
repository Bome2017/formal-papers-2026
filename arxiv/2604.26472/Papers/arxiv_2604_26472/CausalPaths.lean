module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.Causal

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Path Prefix Laws, Trajectory Disintegration, and Unsupported Non-Identifiability

Formalizes trajectory prefix laws, cumulative propensity weights, and non-identifiability of
unsupported local order effects (`\label{prop:nonid-main}`) from Section 6 (`\label{sec:causal}`)
and Appendix D (`\label{app:causal}`) of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential
Interventions on Ideal Lattices* (`arXiv:2604.26472`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `pathPrefixTrajSet`, `pathPrefixEvent`: trajectory and sample-space prefix events matching `γ`.
- `pathInducedTrajKernel`, `pathInducedTrajLaw`: path-induced Markov kernel and trajectory law on
  `Traj S 𝒳 b`, with endpoint marginal identities `map_trajHeadLast_pathInducedTrajKernel`,
  `map_trajHeadLast_pathInducedTrajLaw`, `map_trajLast_pathInducedTrajKernel`, and
  `map_trajLast_pathInducedTrajLaw`.
- `prefixWeight`, `map_traj_restrict_pathPrefixEvent`, `map_trajLast_withDensity_prefixWeight`,
  `prob_pathEvent_eq_lintegral_pathCondStateSubLaw`: cumulative propensity disintegration lemmas.
- `non_identifiability_unsupported_order`, `non_identifiability_unsupported_order_of_pathCondProb`:
  non-identifiability of unsupported local order effects (`\label{prop:nonid-main}`).

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:causal}` (`\label{prop:nonid-main}`).
  - Appendix `\label{app:causal}` (constructive perturbation `\label{eq:nonid-perturbation}` proving
    `\label{prop:nonid-main}`).

-/

public section

namespace Papers.arxiv_2604_26472

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Path Prefix Events and Intervention-Induced Trajectory Kernels -/

section PrefixLaws

section TrajKernels

variable {S 𝒳 : Type*} [PartialOrder S] [MeasurableSpace S] [MeasurableSpace 𝒳]

/-- Measurable set of `Traj S 𝒳 b` trajectories starting in `U` and matching `γ`'s prefix. -/
@[expose]
def pathPrefixTrajSet {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (U : Set (LowerSet S × 𝒳)) (b : ℕ) (hb : b ≤ γ.length) : Set (Traj S 𝒳 b) :=
  {t | trajHead t ∈ U ∧
    ∀ k : Fin b,
      trajActions t k = some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb))}

/-- Sample-space event where `Z 0 ∈ U` and observed actions match `γ` through stage `b - 1`. -/
@[expose]
def pathPrefixEvent [Fintype S] [DiscreteMeasurableSpace S] (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (U : Set (LowerSet S × 𝒳)) (b : ℕ)
    (hb : b ≤ γ.length) : Set M.Ω :=
  {ω | M.Z 0 ω ∈ U ∧
    ∀ k : Fin b,
      M.A k.1 ω = some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb))}

lemma pathPrefixEvent_eq_preimage [Fintype S] [DiscreteMeasurableSpace S]
    (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (U : Set (LowerSet S × 𝒳)) (b : ℕ) (hb : b ≤ γ.length) :
    pathPrefixEvent M γ U b hb = M.traj b ⁻¹' pathPrefixTrajSet γ U b hb := by
  ext ω; simp [pathPrefixEvent, pathPrefixTrajSet]

lemma measurableSet_pathPrefixTrajSet [DiscreteMeasurableSpace S] {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U) (b : ℕ)
    (hb : b ≤ γ.length) : MeasurableSet (pathPrefixTrajSet γ U b hb) := by
  have hset : pathPrefixTrajSet γ U b hb = trajHead ⁻¹' U ∩ ⋂ k : Fin b,
      (fun t ↦ trajActions t k) ⁻¹'
        {some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb))} := by
    ext t; simp [pathPrefixTrajSet]
  rw [hset]
  refine (measurable_trajHead hU).inter (MeasurableSet.iInter fun k ↦ ?_)
  exact ((measurable_pi_apply k).comp measurable_trajActions) (measurableSet_singleton _)

lemma measurableSet_pathPrefixEvent [Fintype S] [DiscreteMeasurableSpace S]
    (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U) (b : ℕ) (hb : b ≤ γ.length) :
    MeasurableSet (pathPrefixEvent M γ U b hb) := by
  rw [pathPrefixEvent_eq_preimage]
  exact (measurableSet_pathPrefixTrajSet γ hU b hb).preimage (M.measurable_traj b)

/-- Intervention-induced trajectory Markov kernel `LowerSet S × 𝒳 → Traj S 𝒳 b`. -/
@[expose]
noncomputable def pathInducedTrajKernel
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    (b : ℕ) → Kernel (LowerSet S × 𝒳) (Traj S 𝒳 b)
  | 0 => Kernel.id
  | b + 1 => if hb : b < γ.length then
        (Kernel.deterministic
          (fun t : Traj S 𝒳 b ↦ (t, some (γ.actions[b]'(γ.length_def ▸ hb))))
          (measurable_id.prodMk measurable_const) ∘ₖ pathInducedTrajKernel transKernel γ b) ⊗ₖ
          ((sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb))).comap
            (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
            (measurable_trajLast.comp measurable_fst)).prodMkLeft (LowerSet S × 𝒳)
      else
        (Kernel.deterministic (fun t : Traj S 𝒳 b ↦ (t, none))
          (measurable_id.prodMk measurable_const) ∘ₖ pathInducedTrajKernel transKernel γ b) ⊗ₖ
          (Kernel.id.comap (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
            (measurable_trajLast.comp measurable_fst)).prodMkLeft (LowerSet S × 𝒳)

lemma pathInducedTrajKernel_zero
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    pathInducedTrajKernel transKernel γ 0 = Kernel.id := rfl

lemma pathInducedTrajKernel_succ_of_lt
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) :
    pathInducedTrajKernel transKernel γ (b + 1) =
      (Kernel.deterministic (fun t : Traj S 𝒳 b ↦ (t, some (γ.actions[b]'(γ.length_def ▸ hb))))
        (measurable_id.prodMk measurable_const) ∘ₖ pathInducedTrajKernel transKernel γ b) ⊗ₖ
        ((sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb))).comap
          (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
          (measurable_trajLast.comp measurable_fst)).prodMkLeft (LowerSet S × 𝒳) := by
  dsimp [pathInducedTrajKernel]; rw [dite_eq_left hb]

instance isMarkovKernel_pathInducedTrajKernel
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ∀ b : ℕ, IsMarkovKernel (pathInducedTrajKernel transKernel γ b)
  | 0 => by rw [pathInducedTrajKernel_zero]; infer_instance
  | b + 1 => by
      have := isMarkovKernel_pathInducedTrajKernel transKernel γ b
      by_cases hb : b < γ.length
      · rw [pathInducedTrajKernel_succ_of_lt transKernel γ hb]; infer_instance
      · dsimp [pathInducedTrajKernel]; rw [dite_eq_right hb]; infer_instance

/-- Intervention-induced trajectory law on `Traj S 𝒳 b` starting from base measure `ν₀`. -/
@[expose]
noncomputable def pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (ν₀ : Measure (LowerSet S × 𝒳)) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (b : ℕ) : Measure (Traj S 𝒳 b) :=
  pathInducedTrajKernel transKernel γ b ∘ₘ ν₀

lemma pathInducedTrajLaw_def
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (ν₀ : Measure (LowerSet S × 𝒳)) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (b : ℕ) :
    pathInducedTrajLaw transKernel ν₀ γ b = pathInducedTrajKernel transKernel γ b ∘ₘ ν₀ := rfl

instance isFiniteMeasure_pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳)) [IsFiniteMeasure ν₀]
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (b : ℕ) :
    IsFiniteMeasure (pathInducedTrajLaw transKernel ν₀ γ b) := by
  dsimp [pathInducedTrajLaw]; infer_instance

private lemma comp_compProd_prodMkLeft {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] (ν : Measure α) [SFinite ν]
    (η : Kernel α β) [IsSFiniteKernel η] (κ : Kernel β δ) [IsSFiniteKernel κ] :
    (η ⊗ₖ κ.prodMkLeft α) ∘ₘ ν = (η ∘ₘ ν) ⊗ₘ κ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.compProd_apply hs]
  simp_rw [Kernel.compProd_apply hs, Kernel.prodMkLeft_apply]
  exact (Measure.lintegral_bind (Kernel.aemeasurable _)
    (Kernel.measurable_kernel_prodMk_left hs).aemeasurable).symm

private lemma map_snd_compProd_comap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure α) [SFinite ν] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {f : α → β} (hf : Measurable f) :
    (ν ⊗ₘ κ.comap f hf).map Prod.snd = κ ∘ₘ (ν.map f) := by
  ext s hs
  have hpre : (Prod.snd : α × γ → γ) ⁻¹' s = Set.univ ×ˢ s := by ext ⟨a, c⟩; simp
  rw [Measure.map_apply measurable_snd hs, hpre,
    Measure.compProd_apply (MeasurableSet.univ.prod hs),
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_map (κ.measurable_coe hs) hf]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.comap_apply, Set.mk_preimage_prod_right]
  simp

lemma pathInducedTrajLaw_zero
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    (ν₀ : Measure (LowerSet S × 𝒳)) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    pathInducedTrajLaw transKernel ν₀ γ 0 = ν₀ := by
  ext s hs
  rw [pathInducedTrajLaw_def, pathInducedTrajKernel_zero,
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
  rw [lintegral_indicator_one hs]

lemma pathInducedTrajLaw_succ_of_lt
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳)) [SFinite ν₀]
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) :
    pathInducedTrajLaw transKernel ν₀ γ (b + 1) =
      ((pathInducedTrajLaw transKernel ν₀ γ b).map
          (fun t ↦ (t, some (γ.actions[b]'(γ.length_def ▸ hb))))) ⊗ₘ
        ((sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb))).comap
          (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
          (measurable_trajLast.comp measurable_fst)) := by
  let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S :=
    fun t ↦ (t, some (γ.actions[b]'(γ.length_def ▸ hb)))
  have hf : Measurable f := measurable_id.prodMk measurable_const
  rw [pathInducedTrajLaw_def, pathInducedTrajKernel_succ_of_lt transKernel γ hb,
    comp_compProd_prodMkLeft,
    ← Measure.comp_assoc (μ := ν₀) (κ := pathInducedTrajKernel transKernel γ b)
      (η := Kernel.deterministic f hf),
    Measure.deterministic_comp_eq_map hf]
  rfl

/-- Joint endpoint distribution of `(trajHead t, trajLast t)` under `pathInducedTrajKernel`:
it equals `(Measure.dirac z₀).prod (pathInducedStateLaw transKernel γ z₀ b)` for any `𝒳`. -/
lemma map_trajHeadLast_pathInducedTrajKernel
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ∀ (b : ℕ), b ≤ γ.length → ∀ (z₀ : LowerSet S × 𝒳),
      (pathInducedTrajKernel transKernel γ b z₀).map (fun t ↦ (trajHead t, trajLast t)) =
        (Measure.dirac z₀).prod (pathInducedStateLaw transKernel γ z₀ b)
  | 0, _, z₀ => by
      ext W hW
      have hm : Measurable (fun t : Traj S 𝒳 0 ↦ (trajHead t, trajLast t)) :=
        measurable_trajHead.prodMk measurable_trajLast
      rw [pathInducedTrajKernel_zero, Kernel.id_apply, Measure.map_apply hm hW,
        Measure.dirac_apply' _ (hm hW), Measure.prod_apply hW, pathInducedStateLaw_zero]
      have hmF : Measurable fun x : LowerSet S × 𝒳 ↦
          (Measure.dirac z₀) (Prod.mk x ⁻¹' W) :=
        Kernel.measurable_kernel_prodMk_left
          (κ := Kernel.const (LowerSet S × 𝒳) (Measure.dirac z₀)) hW
      rw [lintegral_dirac' _ hmF, Measure.dirac_apply' _ (measurable_prodMk_left hW)]
      rfl
  | b + 1, hb, z₀ => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S := fun t ↦ (t, some a)
      have hf : Measurable f := measurable_id.prodMk measurable_const
      let hl : Traj S 𝒳 (b + 1) → (LowerSet S × 𝒳) × (LowerSet S × 𝒳) :=
        fun t ↦ (trajHead t, trajLast t)
      have hm_hl : Measurable hl := measurable_trajHead.prodMk measurable_trajLast
      have hm_hl₀ : Measurable fun t : Traj S 𝒳 b ↦ (trajHead t, trajLast t) :=
        measurable_trajHead.prodMk measurable_trajLast
      have hlaw : pathInducedTrajKernel transKernel γ (b + 1) z₀ =
          pathInducedTrajLaw transKernel (Measure.dirac z₀) γ (b + 1) := by
        rw [pathInducedTrajLaw_def]; exact (Measure.dirac_bind (Kernel.measurable _) z₀).symm
      have hlaw_b : pathInducedTrajLaw transKernel (Measure.dirac z₀) γ b =
          pathInducedTrajKernel transKernel γ b z₀ := by
        rw [pathInducedTrajLaw_def]; exact Measure.dirac_bind (Kernel.measurable _) z₀
      ext W hW
      rw [hlaw, pathInducedTrajLaw_succ_of_lt transKernel (Measure.dirac z₀) γ hb_lt, hlaw_b,
        Measure.map_apply hm_hl hW, Measure.compProd_apply (hm_hl hW),
        lintegral_map _ hf]
      swap
      · exact Kernel.measurable_kernel_prodMk_left (hm_hl hW)
      let F : (LowerSet S × 𝒳) × (LowerSet S × 𝒳) → ℝ≥0∞ :=
        fun q ↦ sliceActionKernel (transKernel b) a q.2 (Prod.mk q.1 ⁻¹' W)
      have hW' : MeasurableSet
          ((fun p : ((LowerSet S × 𝒳) × (LowerSet S × 𝒳)) × (LowerSet S × 𝒳) ↦ (p.1.1, p.2)) ⁻¹'
            W) :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hW
      have hF : Measurable F :=
        Kernel.measurable_kernel_prodMk_left
          (κ := (sliceActionKernel (transKernel b) a).prodMkLeft (LowerSet S × 𝒳)) hW'
      have hih := map_trajHeadLast_pathInducedTrajKernel transKernel γ b (Nat.le_of_lt hb_lt) z₀
      have hlhs : ∫⁻ t : Traj S 𝒳 b, F (trajHead t, trajLast t)
          ∂(pathInducedTrajKernel transKernel γ b z₀) =
          ∫⁻ y : LowerSet S × 𝒳,
            sliceActionKernel (transKernel b) a y (Prod.mk z₀ ⁻¹' W)
              ∂(pathInducedStateLaw transKernel γ z₀ b) := by
        rw [← lintegral_map hF hm_hl₀, hih, MeasureTheory.lintegral_prod F hF.aemeasurable]
        have hmG : Measurable fun x : LowerSet S × 𝒳 ↦
            ∫⁻ y, F (x, y) ∂(pathInducedStateLaw transKernel γ z₀ b) :=
          Measurable.lintegral_kernel_prod_right' hF
            (κ := Kernel.const (LowerSet S × 𝒳) (pathInducedStateLaw transKernel γ z₀ b))
        rw [lintegral_dirac' _ hmG]
      change ∫⁻ t : Traj S 𝒳 b, F (trajHead t, trajLast t)
        ∂(pathInducedTrajKernel transKernel γ b z₀) = _
      rw [hlhs, Measure.prod_apply hW]
      have hmR : Measurable fun x : LowerSet S × 𝒳 ↦
          pathInducedStateLaw transKernel γ z₀ (b + 1) (Prod.mk x ⁻¹' W) :=
        Kernel.measurable_kernel_prodMk_left
          (κ := Kernel.const (LowerSet S × 𝒳) (pathInducedStateLaw transKernel γ z₀ (b + 1))) hW
      rw [lintegral_dirac' _ hmR, pathInducedStateLaw_succ_of_lt transKernel γ z₀ hb_lt,
        Measure.bind_apply (measurable_prodMk_left hW) (Kernel.aemeasurable _)]

/-- Joint endpoint distribution of `(trajHead t, trajLast t)` under `pathInducedTrajLaw`:
it equals `ν₀ ⊗ₘ pathInducedStateKernel transKernel γ b`. -/
lemma map_trajHeadLast_pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳)) [SFinite ν₀]
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b ≤ γ.length) :
    (pathInducedTrajLaw transKernel ν₀ γ b).map (fun t ↦ (trajHead t, trajLast t)) =
      ν₀ ⊗ₘ pathInducedStateKernel transKernel γ b := by
  have hm_hl : Measurable fun t : Traj S 𝒳 b ↦ (trajHead t, trajLast t) :=
    measurable_trajHead.prodMk measurable_trajLast
  ext W hW
  rw [Measure.map_apply hm_hl hW, pathInducedTrajLaw_def,
    Measure.bind_apply (hm_hl hW) (Kernel.aemeasurable _), Measure.compProd_apply hW]
  refine lintegral_congr fun z₀ ↦ ?_
  have h1 := congrArg (fun m : Measure ((LowerSet S × 𝒳) × (LowerSet S × 𝒳)) ↦ m W)
    (map_trajHeadLast_pathInducedTrajKernel transKernel γ b hb z₀)
  rw [Measure.map_apply hm_hl hW, Measure.prod_apply hW] at h1
  have hmR : Measurable fun x : LowerSet S × 𝒳 ↦
      pathInducedStateLaw transKernel γ z₀ b (Prod.mk x ⁻¹' W) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.const (LowerSet S × 𝒳) (pathInducedStateLaw transKernel γ z₀ b)) hW
  rw [lintegral_dirac' _ hmR] at h1
  exact h1

lemma map_trajLast_pathInducedTrajKernel
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ∀ (b : ℕ), b ≤ γ.length →
      (pathInducedTrajKernel transKernel γ b).map (trajLast (b := b)) =
        pathInducedStateKernel transKernel γ b
  | 0, _ => by
      ext z₀ s hs
      rw [Kernel.map_apply' _ (measurable_trajLast (b := 0)) z₀ hs,
        pathInducedTrajKernel_zero, pathInducedStateKernel_zero, Kernel.id_apply,
        Measure.dirac_apply' _ ((measurable_trajLast (b := 0)) hs), Measure.dirac_apply' _ hs]
      rfl
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      ext z₀ s hs
      rw [Kernel.map_apply' _ (measurable_trajLast (b := b + 1)) z₀ hs,
        ← Measure.map_apply (measurable_trajLast (b := b + 1)) hs]
      have hlaw : pathInducedTrajKernel transKernel γ (b + 1) z₀ =
          pathInducedTrajLaw transKernel (Measure.dirac z₀) γ (b + 1) := by
        rw [pathInducedTrajLaw_def]; exact (Measure.dirac_bind (Kernel.measurable _) z₀).symm
      have hlast_succ : (trajLast (S := S) (𝒳 := 𝒳) (b := b + 1)) = Prod.snd := rfl
      have hfst : Measurable fun t : Traj S 𝒳 b ↦
          (t, some (γ.actions[b]'(γ.length_def ▸ hb_lt))) := measurable_id.prodMk measurable_const
      rw [hlaw, pathInducedTrajLaw_succ_of_lt transKernel (Measure.dirac z₀) γ hb_lt,
        hlast_succ, map_snd_compProd_comap,
        show (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1) = trajLast (b := b) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_trajLast (b := b)) measurable_fst,
        Measure.map_map measurable_fst hfst,
        show Prod.fst ∘ (fun t : Traj S 𝒳 b ↦ (t, some (γ.actions[b]'(γ.length_def ▸ hb_lt)))) =
          id from rfl,
        Measure.map_id]
      have hih : (pathInducedTrajLaw transKernel (Measure.dirac z₀) γ b).map (trajLast (b := b)) =
          pathInducedStateLaw transKernel γ z₀ b := by
        ext t ht
        rw [Measure.map_apply (measurable_trajLast (b := b)) ht, pathInducedTrajLaw_def,
          Measure.dirac_bind (Kernel.measurable _)]
        simpa [pathInducedStateLaw_def, Kernel.map_apply' _ (measurable_trajLast (b := b)) _ ht]
          using congrArg (fun k : Kernel (LowerSet S × 𝒳) (LowerSet S × 𝒳) ↦ k z₀ t)
            (map_trajLast_pathInducedTrajKernel transKernel γ b (Nat.le_of_lt hb_lt))
      change (sliceActionKernel (transKernel b) (γ.actions[b]'(γ.length_def ▸ hb_lt)) ∘ₘ
        (pathInducedTrajLaw transKernel (Measure.dirac z₀) γ b).map (trajLast (b := b))) s = _
      rw [hih, ← pathInducedStateLaw_succ_of_lt transKernel γ z₀ hb_lt]; rfl

lemma map_trajLast_pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b ≤ γ.length) :
    (pathInducedTrajLaw transKernel ν₀ γ b).map (trajLast (b := b)) =
      pathInducedStateKernel transKernel γ b ∘ₘ ν₀ := by
  rw [pathInducedTrajLaw_def, ← Measure.deterministic_comp_eq_map (measurable_trajLast (b := b)),
    Measure.comp_assoc (μ := ν₀) (κ := pathInducedTrajKernel transKernel γ b),
    Kernel.deterministic_comp_eq_map, map_trajLast_pathInducedTrajKernel transKernel γ b hb]

end TrajKernels

section PrefixWeights

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

/-- Cumulative propensity weight along a trajectory `t : Traj S 𝒳 b` matching `γ`. -/
@[expose]
noncomputable def prefixWeight (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) : (b : ℕ) → Traj S 𝒳 b → ℝ≥0∞
  | 0, _ => 1
  | b + 1, t => if hb : b < γ.length then
        prefixWeight M γ b t.1.1 *
          M.propensity b (trajLast t.1.1) {some (γ.actions[b]'(γ.length_def ▸ hb))}
      else prefixWeight M γ b t.1.1

lemma prefixWeight_zero (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) (t : Traj S 𝒳 0) :
    prefixWeight M γ 0 t = 1 := rfl

lemma prefixWeight_succ_of_lt (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) (t : Traj S 𝒳 (b + 1)) :
    prefixWeight M γ (b + 1) t =
      prefixWeight M γ b t.1.1 *
        M.propensity b (trajLast t.1.1) {some (γ.actions[b]'(γ.length_def ▸ hb))} := by
  dsimp [prefixWeight]; rw [dite_eq_left hb]

lemma measurable_prefixWeight (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) : ∀ b : ℕ, Measurable (prefixWeight M γ b)
  | 0 => measurable_const
  | b + 1 => by
      dsimp [prefixWeight]; split_ifs with hb
      · exact ((measurable_prefixWeight M γ b).comp (measurable_fst.comp measurable_fst)).mul
          (((M.propensity b).measurable_coe (measurableSet_singleton _)).comp
            (measurable_trajLast.comp (measurable_fst.comp measurable_fst)))
      · exact (measurable_prefixWeight M γ b).comp (measurable_fst.comp measurable_fst)

lemma prefixWeight_le_one (M : LongitudinalCausalModel S 𝒳) {I₀ J : LowerSet S}
    (γ : AdmissiblePath I₀ J) : ∀ (b : ℕ) (t : Traj S 𝒳 b), prefixWeight M γ b t ≤ 1
  | 0, _ => le_rfl
  | b + 1, t => by
      dsimp [prefixWeight]; split_ifs with hb
      · exact mul_le_one' (prefixWeight_le_one M γ b t.1.1) prob_le_one
      · exact prefixWeight_le_one M γ b t.1.1

private lemma compProd_restrict_univ_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β} (ha : MeasurableSet ({a} : Set β)) :
    (μ ⊗ₘ κ).restrict (Set.univ ×ˢ {a}) =
      (μ.withDensity (fun x ↦ κ x {a})).map (fun x ↦ (x, a)) := by
  ext W hW
  have hmp : Measurable fun x : α ↦ (x, a) := measurable_id.prodMk measurable_const
  rw [Measure.restrict_apply hW, Measure.compProd_apply (hW.inter (MeasurableSet.univ.prod ha)),
    Measure.map_apply hmp hW, withDensity_apply _ (hmp hW), ← lintegral_indicator (hmp hW)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxa : (x, a) ∈ W
  · have hsec : Prod.mk x ⁻¹' (W ∩ Set.univ ×ˢ {a}) = {a} := by ext y; simp [hxa, eq_comm]
    simp [hxa, hsec]
  · have hsec : Prod.mk x ⁻¹' (W ∩ Set.univ ×ˢ {a}) = ∅ := by ext y; simp [hxa]
    simp [hxa, hsec]

private lemma map_prodMk_const_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (a : β) :
    (μ.withDensity f).map (fun x ↦ (x, a)) =
      (μ.map (fun x ↦ (x, a))).withDensity (fun p ↦ f p.1) := by
  ext W hW
  have hmp : Measurable fun x : α ↦ (x, a) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hmp hW, withDensity_apply _ (hmp hW), withDensity_apply _ hW,
    ← lintegral_indicator hW, ← lintegral_indicator (hmp hW)]
  have hind : W.indicator (fun x : α × β ↦ f x.1) = W.indicator (f ∘ Prod.fst) := rfl
  rw [hind, lintegral_map ((hf.comp measurable_fst).indicator hW) hmp]
  refine lintegral_congr fun x ↦ ?_; by_cases hxa : (x, a) ∈ W <;> simp [hxa]

lemma map_traj_restrict_pathPrefixEvent (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) :
    ∀ (b : ℕ) (hb : b ≤ γ.length),
      (M.P.restrict (pathPrefixEvent M γ U b hb)).map (M.traj b) =
        (pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b).withDensity
          (prefixWeight M γ b)
  | 0, _ => by
      have hev : pathPrefixEvent M γ U 0 (Nat.zero_le _) = M.Z 0 ⁻¹' U := by
        ext ω; simp [pathPrefixEvent]
      change (M.P.restrict (pathPrefixEvent M γ U 0 (Nat.zero_le _))).map (M.Z 0) = _
      rw [hev, Measure.restrict_map (M.measurable_Z 0) hU, pathInducedTrajLaw_zero]
      have hw0 : prefixWeight M γ 0 = (fun _ ↦ 1) := rfl
      ext s hs
      rw [hw0, withDensity_apply _ hs, setLIntegral_one]
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hb_le : b ≤ γ.length := Nat.le_of_lt hb_lt
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let ν₀ := (M.P.map (M.Z 0)).restrict U
      have ih := map_traj_restrict_pathPrefixEvent M γ hU b hb_le
      have hTb := measurableSet_pathPrefixTrajSet γ hU b hb_le
      have hm_tA : Measurable fun ω ↦ (M.traj b ω, M.A b ω) :=
        (M.measurable_traj b).prodMk (M.measurable_A b)
      have hev_succ : pathPrefixEvent M γ U (b + 1) hb =
          (fun ω ↦ (M.traj b ω, M.A b ω)) ⁻¹' (pathPrefixTrajSet γ U b hb_le ×ˢ {some a}) := by
        ext ω; simp only [pathPrefixEvent, pathPrefixTrajSet, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_ofPred_eq, LongitudinalCausalModel.trajHead_traj,
          LongitudinalCausalModel.trajActions_traj]
        exact ⟨fun ⟨h0, hk⟩ ↦ ⟨⟨h0, fun k ↦ hk (Fin.castSucc k)⟩, hk (Fin.last b)⟩,
          fun ⟨⟨h0, hk⟩, hlast⟩ ↦ ⟨h0, fun k ↦ Fin.lastCases hlast hk k⟩⟩
      let π_t : Traj S 𝒳 b → ℝ≥0∞ :=
        fun t ↦ prefixWeight M γ b t * M.propensity b (trajLast t) {some a}
      have hm_π : Measurable π_t := (measurable_prefixWeight M γ b).mul
        (((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)
      have h_tA :
          (M.P.restrict (pathPrefixEvent M γ U (b + 1) hb)).map (fun ω ↦ (M.traj b ω, M.A b ω)) =
            ((pathInducedTrajLaw M.transKernel ν₀ γ b).withDensity π_t).map
              (fun t ↦ (t, some a)) := by
        have hres : pathPrefixEvent M γ U (b + 1) hb =
            (fun ω ↦ (M.traj b ω, M.A b ω)) ⁻¹' (Set.univ ×ˢ {some a}) ∩
              pathPrefixEvent M γ U b hb_le := by
          rw [hev_succ, pathPrefixEvent_eq_preimage]; ext ω; simp [and_comm]
        have h1 : (M.P.restrict (pathPrefixEvent M γ U b hb_le)).map
              (fun ω ↦ (M.traj b ω, M.A b ω)) =
            (M.P.map (fun ω ↦ (M.traj b ω, M.A b ω))).restrict
              (pathPrefixTrajSet γ U b hb_le ×ˢ Set.univ) := by
          rw [pathPrefixEvent_eq_preimage,
            show M.traj b ⁻¹' pathPrefixTrajSet γ U b hb_le =
              (fun ω ↦ (M.traj b ω, M.A b ω)) ⁻¹' (pathPrefixTrajSet γ U b hb_le ×ˢ Set.univ) by
                ext ω; simp,
            Measure.restrict_map hm_tA (hTb.prod MeasurableSet.univ)]
        have hdis : M.P.map (fun ω ↦ (M.traj b ω, M.A b ω)) =
            M.P.map (M.traj b) ⊗ₘ (M.propensity b).comap trajLast measurable_trajLast :=
          M.propensity_disintegration b
        rw [hres, ← Measure.restrict_restrict
            (hm_tA (MeasurableSet.univ.prod (measurableSet_singleton _))),
          ← Measure.restrict_map hm_tA (MeasurableSet.univ.prod (measurableSet_singleton _)), h1,
          hdis, ← Measure.compProd_restrict_left _ _ hTb,
          Measure.restrict_map (M.measurable_traj b) hTb, ← pathPrefixEvent_eq_preimage, ih,
          compProd_restrict_univ_singleton _ _ (measurableSet_singleton _)]
        have hcomap : (fun x : Traj S 𝒳 b ↦
            ((M.propensity b).comap (trajLast (b := b)) measurable_trajLast) x {some a}) =
            (fun z ↦ M.propensity b z {some a}) ∘ trajLast := by
          ext t; rw [Kernel.comap_apply]; rfl
        rw [hcomap, ← withDensity_mul _ (measurable_prefixWeight M γ b)
          (((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)]
        rfl
      have hT_sub := hTb.prod (measurableSet_singleton (some a))
      have hm_traj_prod : Measurable fun ω ↦ ((M.traj b ω, M.A b ω), M.Z (b + 1) ω) :=
        hm_tA.prodMk (M.measurable_Z (b + 1))
      have hpre :
          (fun ω ↦ (M.traj b ω, M.A b ω)) ⁻¹' (pathPrefixTrajSet γ U b hb_le ×ˢ {some a}) =
            (fun ω ↦ ((M.traj b ω, M.A b ω), M.Z (b + 1) ω)) ⁻¹'
              ((pathPrefixTrajSet γ U b hb_le ×ˢ {some a}) ×ˢ Set.univ) := by ext ω; simp
      have htr : M.P.map (fun ω ↦ ((M.traj b ω, M.A b ω), M.Z (b + 1) ω)) =
          M.P.map (fun ω ↦ (M.traj b ω, M.A b ω)) ⊗ₘ
            (stepKernel (M.transKernel b) (M.idleKernel b)).comap
              (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id) :=
        M.trans_disintegration b
      have h_traj :
          (M.P.restrict (pathPrefixEvent M γ U (b + 1) hb)).map (M.traj (b + 1)) =
            ((M.P.restrict (pathPrefixEvent M γ U (b + 1) hb)).map
              (fun ω ↦ (M.traj b ω, M.A b ω))) ⊗ₘ
              (stepKernel (M.transKernel b) (M.idleKernel b)).comap
                (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id) := by
        change (M.P.restrict (pathPrefixEvent M γ U (b + 1) hb)).map
            (fun ω ↦ ((M.traj b ω, M.A b ω), M.Z (b + 1) ω)) = _
        rw [hev_succ, hpre, ← Measure.restrict_map hm_traj_prod (hT_sub.prod MeasurableSet.univ),
          htr, ← Measure.compProd_restrict_left _ _ hT_sub,
          Measure.restrict_map hm_tA hT_sub, ← hpre, ← hev_succ]
      rw [h_traj, h_tA]
      have h_κ :
          (((pathInducedTrajLaw M.transKernel ν₀ γ b).withDensity π_t).map
              (fun t ↦ (t, some a))) ⊗ₘ
            ((stepKernel (M.transKernel b) (M.idleKernel b)).comap
              (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id)) =
          (((pathInducedTrajLaw M.transKernel ν₀ γ b).withDensity π_t).map
              (fun t ↦ (t, some a))) ⊗ₘ
            ((sliceActionKernel (M.transKernel b) a).comap
              (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
              (measurable_trajLast.comp measurable_fst)) := by
        refine Measure.compProd_congr ?_
        have hmp : Measurable fun t : Traj S 𝒳 b ↦ (t, some a) :=
          measurable_id.prodMk measurable_const
        have hnull : (((pathInducedTrajLaw M.transKernel ν₀ γ b).withDensity π_t).map
            (fun t ↦ (t, some a))) (Set.univ ×ˢ {some a})ᶜ = 0 := by
          rw [Measure.map_apply hmp (MeasurableSet.univ.prod (measurableSet_singleton _)).compl]
          simp
        filter_upwards [ae_iff.mpr hnull] with p hp
        rcases p with ⟨t, oa⟩; obtain rfl : oa = some a := hp.2; rfl
      rw [h_κ, map_prodMk_const_withDensity _ hm_π]
      have hsucc := pathInducedTrajLaw_succ_of_lt M.transKernel ν₀ γ hb_lt
      have hm_π_fst : Measurable fun p : Traj S 𝒳 b × Option S ↦ π_t p.1 :=
        hm_π.comp measurable_fst
      rw [hsucc, Measure.withDensity_compProd hm_π_fst]
      refine withDensity_congr_ae (ae_of_all _ fun s ↦ ?_)
      exact (prefixWeight_succ_of_lt M γ hb_lt s).symm

lemma map_trajLast_withDensity_prefixWeight (M : LongitudinalCausalModel S 𝒳)
    (z₀ : LowerSet S × 𝒳) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ∀ (b : ℕ), b ≤ γ.length →
      ((pathInducedTrajLaw M.transKernel (Measure.dirac z₀) γ b).withDensity
          (prefixWeight M γ b)).map (trajLast (b := b)) = pathCondStateSubLaw M z₀ γ b
  | 0, _ => by
      rw [pathInducedTrajLaw_zero, pathCondStateSubLaw_zero]
      have hw0 : prefixWeight M γ 0 = (fun _ ↦ 1) := rfl
      ext s hs
      rw [Measure.map_apply (measurable_trajLast (b := 0)) hs, hw0,
        withDensity_apply _ ((measurable_trajLast (b := 0)) hs), setLIntegral_one,
        Measure.dirac_apply' _ ((measurable_trajLast (b := 0)) hs), Measure.dirac_apply' _ hs]
      rfl
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let μ := pathInducedTrajLaw M.transKernel (Measure.dirac z₀) γ b
      let π_t : Traj S 𝒳 b → ℝ≥0∞ :=
        fun t ↦ prefixWeight M γ b t * M.propensity b (trajLast t) {some a}
      have hw : prefixWeight M γ (b + 1) = fun s : Traj S 𝒳 (b + 1) ↦ π_t s.1.1 := by
        ext s; exact prefixWeight_succ_of_lt M γ hb_lt s
      have hm_π : Measurable π_t := (measurable_prefixWeight M γ b).mul
        (((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)
      have hm_π_fst : Measurable fun p : Traj S 𝒳 b × Option S ↦ π_t p.1 :=
        hm_π.comp measurable_fst
      have hlast : (trajLast (S := S) (𝒳 := 𝒳) (b := b + 1)) = Prod.snd := rfl
      have hfst : Measurable fun t : Traj S 𝒳 b ↦ (t, some a) :=
        measurable_id.prodMk measurable_const
      rw [hw, pathInducedTrajLaw_succ_of_lt M.transKernel (Measure.dirac z₀) γ hb_lt,
        ← Measure.withDensity_compProd hm_π_fst,
        ← map_prodMk_const_withDensity _ hm_π, hlast, map_snd_compProd_comap,
        Measure.map_map
          (show Measurable fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1 from
            measurable_trajLast.comp measurable_fst) hfst]
      have hmap_wd : (μ.withDensity π_t).map (trajLast (b := b)) =
          ((μ.withDensity (prefixWeight M γ b)).map (trajLast (b := b))).withDensity
            (fun z ↦ M.propensity b z {some a}) := by
        have hπ_eq : π_t = prefixWeight M γ b *
            ((fun z ↦ M.propensity b z {some a}) ∘ trajLast (b := b)) := rfl
        rw [hπ_eq, withDensity_mul _ (measurable_prefixWeight M γ b)
          (((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)]
        ext s hs
        rw [Measure.map_apply (measurable_trajLast (b := b)) hs, withDensity_apply _ hs,
          withDensity_apply _ (measurable_trajLast (b := b) hs),
          ← lintegral_indicator (measurable_trajLast (b := b) hs), ← lintegral_indicator hs,
          lintegral_map (((M.propensity b).measurable_coe (measurableSet_singleton _)).indicator hs)
            (measurable_trajLast (b := b))]
        refine lintegral_congr fun t ↦ ?_; by_cases ht : trajLast t ∈ s <;> simp [ht]
      change sliceActionKernel (M.transKernel b) a ∘ₘ _ = pathCondStateSubLaw M z₀ γ (b + 1)
      rw [show (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1) ∘ (fun t ↦ (t, some a)) =
          trajLast (b := b) from rfl, hmap_wd,
        map_trajLast_withDensity_prefixWeight M z₀ γ b (Nat.le_of_lt hb_lt),
        pathCondStateSubLaw_succ_of_lt M z₀ γ hb_lt]

/-- Total probability of a full path event equals the `P.map (Z 0)`-integral of
`pathCondStateSubLaw`. -/
theorem prob_pathEvent_eq_lintegral_pathCondStateSubLaw (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) :
    M.P {ω | M.Z 0 ω ∈ U ∧
        ∀ k : Fin γ.length, M.A k.1 ω = some (γ.actions[k.1]'(γ.length_def ▸ k.2))} =
      ∫⁻ z₀ in U, pathCondStateSubLaw M z₀ γ γ.length Set.univ ∂(M.P.map (M.Z 0)) := by
  have hev : {ω | M.Z 0 ω ∈ U ∧
      ∀ k : Fin γ.length, M.A k.1 ω = some (γ.actions[k.1]'(γ.length_def ▸ k.2))} =
      pathPrefixEvent M γ U γ.length le_rfl := rfl
  have h1 : M.P (pathPrefixEvent M γ U γ.length le_rfl) =
      ((M.P.restrict (pathPrefixEvent M γ U γ.length le_rfl)).map (M.traj γ.length)) Set.univ := by
    rw [Measure.map_apply (M.measurable_traj γ.length) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hev, h1, map_traj_restrict_pathPrefixEvent M γ hU γ.length le_rfl,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    pathInducedTrajLaw, Measure.lintegral_bind (Kernel.aemeasurable _)
      (measurable_prefixWeight M γ γ.length).aemeasurable]
  refine lintegral_congr fun z₀ ↦ ?_
  have h2 := congrArg (fun m : Measure (LowerSet S × 𝒳) ↦ m Set.univ)
    (map_trajLast_withDensity_prefixWeight M z₀ γ γ.length le_rfl)
  rw [Measure.map_apply (measurable_trajLast (b := γ.length)) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    pathInducedTrajLaw, Measure.dirac_bind (Kernel.measurable _)] at h2
  exact h2

end PrefixWeights

end PrefixLaws

/-! ### Non-Identifiability of Unsupported Local Order Effects -/

section NonIdentifiability

universe u_1 u_2 u_3
variable {S : Type u_1} {𝒳 : Type u_2} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

/-- **Non-identifiability of unsupported local order effects:** if `d.snd` followed by `d.fst`
has zero probability on `{d.base} ×ˢ B`, then two models can share identical observational laws
and satisfy **C1** and `IsMarkovReducedState` while differing by `+ 1` in `localOrderEffect · d`
on `{d.base} ×ˢ B`. -/
theorem non_identifiability_unsupported_order (M₁ : LongitudinalCausalModel.{u_1, u_2, u_3} S 𝒳)
    {τ : LinearExt S} (d : Diamond τ) {B : Set 𝒳} (hB : MeasurableSet B)
    (hpos : 0 < M₁.P {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B})
    (hzero : M₁.P {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B ∧
      M₁.A 0 ω = some d.snd ∧ M₁.A 1 ω = some d.fst} = 0)
    (hC1 : IsConsistent M₁) (hMarkov : IsMarkovReducedState M₁) :
    ∃ M₂ : LongitudinalCausalModel.{u_1, u_2, u_3} S 𝒳,
      IsConsistent M₂ ∧ HasReducedStateIgnorability M₂ ∧ IsMarkovReducedState M₂ ∧
      obsLaw M₂ = obsLaw M₁ ∧
      (∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict (({d.base} : Set (LowerSet S)) ×ˢ B)),
        localOrderEffect M₂ z d = localOrderEffect M₁ z d + 1) ∧
      0 < M₁.P.map (M₁.Z 0) {z ∈ ({d.base} : Set (LowerSet S)) ×ˢ B |
        localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d} := by
  classical
  let E_B : Set (LowerSet S × 𝒳) := ({d.base} : Set (LowerSet S)) ×ˢ B
  have hE_B : MeasurableSet E_B := (measurableSet_singleton d.base).prod hB
  let shiftPot : M₁.Ω → ℝ := fun ω ↦ E_B.indicator (fun _ ↦ (1 : ℝ)) (M₁.Z 0 ω)
  have hm_shiftPot : Measurable shiftPot :=
    (measurable_const.indicator hE_B).comp (M₁.measurable_Z 0)
  have hi_shiftPot : Integrable shiftPot M₁.P :=
    Integrable.indicator (integrable_const 1) ((M₁.measurable_Z 0) hE_B)
  let E_obs : Set M₁.Ω :=
    {ω | M₁.Z 0 ω ∈ E_B ∧ M₁.A 0 ω = some d.snd ∧ M₁.A 1 ω = some d.fst}
  have hE_obs : MeasurableSet E_obs := ((M₁.measurable_Z 0) hE_B).inter
    (((M₁.measurable_A 0) (measurableSet_singleton _)).inter
      ((M₁.measurable_A 1) (measurableSet_singleton _)))
  let shiftObs : M₁.Ω → ℝ := E_obs.indicator (fun _ ↦ (1 : ℝ))
  have hm_shiftObs : Measurable shiftObs := measurable_const.indicator hE_obs
  have hi_shiftObs : Integrable shiftObs M₁.P := Integrable.indicator (integrable_const 1) hE_obs
  let IsUp {I J : LowerSet S} (γ : AdmissiblePath I J) : Prop :=
    I = d.base ∧ J = d.top ∧ HEq γ d.upperPath
  let M₂ : LongitudinalCausalModel.{u_1, u_2, u_3} S 𝒳 :=
    { Ω := M₁.Ω, P := M₁.P, Z := M₁.Z, measurable_Z := M₁.measurable_Z,
      A := M₁.A, measurable_A := M₁.measurable_A,
      R_obs := fun L ω ↦ if L = 2 then M₁.R_obs 2 ω + shiftObs ω else M₁.R_obs L ω,
      measurable_R_obs := fun L ↦ by
        split_ifs <;> [exact (M₁.measurable_R_obs 2).add hm_shiftObs; exact M₁.measurable_R_obs L],
      integrable_R_obs := fun L ↦ by
        split_ifs <;> [exact (M₁.integrable_R_obs 2).add hi_shiftObs; exact M₁.integrable_R_obs L],
      R_pot := fun {I J} γ ω ↦ if IsUp γ then M₁.R_pot γ ω + shiftPot ω else M₁.R_pot γ ω,
      measurable_R_pot := fun {I J} γ ↦ by
        split_ifs <;> [exact (M₁.measurable_R_pot γ).add hm_shiftPot; exact M₁.measurable_R_pot γ],
      integrable_R_pot := fun {I J} γ ↦ by
        split_ifs <;> [exact (M₁.integrable_R_pot γ).add hi_shiftPot; exact M₁.integrable_R_pot γ],
      propensity := M₁.propensity, isMarkov_propensity := M₁.isMarkov_propensity,
      transKernel := M₁.transKernel, isMarkov_transKernel := M₁.isMarkov_transKernel,
      idleKernel := M₁.idleKernel, isMarkov_idleKernel := M₁.isMarkov_idleKernel,
      propensity_disintegration := M₁.propensity_disintegration,
      trans_disintegration := M₁.trans_disintegration }
  have hshift_ae : shiftObs =ᵐ[M₁.P] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null
      (fun ω hω ↦ by by_contra hn; exact hω (Set.indicator_of_notMem hn _)) hzero
  have hR_obs_ae : ∀ L, M₂.R_obs L =ᵐ[M₁.P] M₁.R_obs L := fun L ↦ by
    by_cases hL : L = 2
    · subst hL; filter_upwards [hshift_ae] with ω hω; simp [M₂, hω]
    · exact ae_of_all _ fun ω ↦ by simp [M₂, hL]
  have hobs : obsLaw M₂ = obsLaw M₁ := by
    refine Measure.map_congr ?_; filter_upwards [ae_all_iff.mpr hR_obs_ae] with ω hω
    ext1 <;> simp [M₂, funext hω]
  have hC1₂ : IsConsistent M₂ := by
    intro I J γ ω hI hA; dsimp [M₂]
    by_cases hσ : IsUp γ
    · rcases hσ with ⟨rfl, rfl, hγ⟩; obtain rfl := eq_of_heq hγ
      have hlen : d.upperPath.length = 2 := rfl
      have hA0 : M₁.A 0 ω = some d.snd := hA ⟨0, by omega⟩
      have hA1 : M₁.A 1 ω = some d.fst := hA ⟨1, by omega⟩
      have hsh : shiftObs ω = shiftPot ω := by
        by_cases hZ : M₁.Z 0 ω ∈ E_B <;> simp [shiftObs, shiftPot, E_obs, hZ, hA0, hA1]
      have hC := hC1 d.upperPath ω hI hA; rw [hlen] at hC
      simp [IsUp, hlen, hsh, hC]
    · rw [ite_eq_right hσ]; split_ifs with hlen
      · have hnot : ω ∉ E_obs := by
          rintro ⟨hZB, hA0, hA1⟩; apply hσ
          have hId : I = d.base := by rw [← hI]; exact hZB.1
          subst hId
          have hacts : γ.actions = [d.snd, d.fst] := by
            have h0 := hA ⟨0, by omega⟩; have h1 := hA ⟨1, by omega⟩
            rw [hA0] at h0; rw [hA1] at h1
            cases γ with | mk acts _ =>
            match acts with | [a0, a1] => simp only [Option.some.injEq] at h0 h1; simp [h0, h1]
          have hJ : J = d.top := by rw [← γ.end_eq, hacts]; exact d.upperPath.end_eq
          subst hJ; exact ⟨rfl, rfl, heq_of_eq (AdmissiblePath.ext hacts)⟩
        have hC := hC1 γ ω hI hA; rw [hlen] at hC; simp [shiftObs, hnot, hC]
      · exact hC1 γ ω hI hA
  have hMarkov₂ : IsMarkovReducedState M₂ := by
    refine ⟨fun b I J γ ↦ ?_, fun L ↦ ?_⟩
    · by_cases hσ : IsUp γ
      · let f : Traj S 𝒳 b × ℝ → Traj S 𝒳 b × ℝ :=
          fun p ↦ (p.1, p.2 + E_B.indicator (fun _ ↦ (1 : ℝ)) (trajHead p.1))
        have hf : Measurable f := measurable_fst.prodMk
          (measurable_snd.add ((measurable_const.indicator hE_B).comp
            (measurable_trajHead.comp measurable_fst)))
        have hcomp : (fun ω ↦ (M₂.traj b ω, M₂.R_pot γ ω)) =
            f ∘ (fun ω ↦ (M₁.traj b ω, M₁.R_pot γ ω)) := by
          ext ω <;> simp [M₂, f, hσ, shiftPot, LongitudinalCausalModel.traj_def]
        rw [hcomp]; exact (hMarkov.condIndep_traj b γ).comp measurable_id hf
      · change M₁.A b ⟂ᵢ[M₁.Z b, M₁.measurable_Z b; M₁.P] (fun ω ↦ (M₁.traj b ω, M₂.R_pot γ ω))
        have hR : M₂.R_pot γ = M₁.R_pot γ := by ext ω; simp [M₂, hσ]
        rw [hR]; exact hMarkov.condIndep_traj b γ
    · exact (condExp_congr_ae (hR_obs_ae L)).trans
        ((hMarkov.condExp_R_obs_eq L).trans (condExp_congr_ae (hR_obs_ae L)).symm)
  have hlow_ae : M₂.QValue d.lowerPath =ᵐ[M₁.P.map (M₁.Z 0)] M₁.QValue d.lowerPath := by
    have hne : ¬ IsUp d.lowerPath := by
      rintro ⟨_, _, hγ⟩
      have hf := congrArg AdmissiblePath.actions (eq_of_heq hγ)
      rw [Diamond.lowerPath_actions, Diamond.upperPath_actions] at hf
      have h1 : d.fst = d.snd := (List.cons.inj hf).1
      exact d.incomp.1 (h1 ▸ le_rfl)
    have hR : M₂.R_pot d.lowerPath = M₁.R_pot d.lowerPath := by ext ω; simp [M₂, hne]
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (M₂.QValue_integrable_map d.lowerPath) (M₁.QValue_integrable_map d.lowerPath)
      fun U hU _ ↦ ?_
    rw [M₂.setIntegral_QValue_eq d.lowerPath hU, M₁.setIntegral_QValue_eq d.lowerPath hU, hR]
  have hup_ae : M₂.QValue d.upperPath =ᵐ[M₁.P.map (M₁.Z 0)]
      fun z ↦ M₁.QValue d.upperPath z + E_B.indicator (fun _ ↦ (1 : ℝ)) z := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (M₂.QValue_integrable_map d.upperPath)
      ((M₁.QValue_integrable_map d.upperPath).add
        (Integrable.indicator (integrable_const 1) hE_B)) fun U hU _ ↦ ?_
    rw [M₂.setIntegral_QValue_eq d.upperPath hU,
      integral_add (M₁.QValue_integrable_map d.upperPath).integrableOn
        (Integrable.indicator (integrable_const 1) hE_B).integrableOn,
      M₁.setIntegral_QValue_eq d.upperPath hU,
      setIntegral_map hU (measurable_const.indicator hE_B).aestronglyMeasurable
        (M₁.measurable_Z 0).aemeasurable,
      ← integral_add (M₁.integrable_R_pot d.upperPath).integrableOn hi_shiftPot.integrableOn]
    refine setIntegral_congr_fun ((M₁.measurable_Z 0) hU) fun ω _ ↦ ?_
    have hup : IsUp d.upperPath := ⟨rfl, rfl, HEq.rfl⟩
    simp [M₂, hup, shiftPot]
  have hloc_ae : ∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict E_B),
      localOrderEffect M₂ z d = localOrderEffect M₁ z d + 1 := by
    rw [ae_restrict_iff' hE_B]
    filter_upwards [hup_ae, hlow_ae] with z hz hlow hEB
    rw [localOrderEffect_def, localOrderEffect_def, hz, hlow, Set.indicator_of_mem hEB]; ring
  refine ⟨M₂, hC1₂, hMarkov₂.hasReducedStateIgnorability, hMarkov₂, hobs, hloc_ae, ?_⟩
  have hsub_meas : M₁.P.map (M₁.Z 0) E_B = M₁.P {ω | M₁.Z 0 ω ∈ E_B} := by
    rw [Measure.map_apply (M₁.measurable_Z 0) hE_B]; rfl
  have hdiff : E_B ⊆ {z ∈ E_B | localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d} ∪
      {z ∈ E_B | localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d + 1} := fun z hz ↦ by
    by_cases h1 : localOrderEffect M₂ z d = localOrderEffect M₁ z d + 1
    · left; exact ⟨hz, by linarith⟩
    · right; exact ⟨hz, h1⟩
  have hnull : (M₁.P.map (M₁.Z 0))
      {z ∈ E_B | localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d + 1} = 0 := by
    have hset : {z ∈ E_B | localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d + 1} =
        {z | localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d + 1} ∩ E_B := by
      ext z; simp [and_comm]
    rw [hset, ← Measure.restrict_apply' hE_B]; exact ae_iff.mp hloc_ae
  have hle := (measure_mono (μ := M₁.P.map (M₁.Z 0)) hdiff).trans (measure_union_le _ _)
  rw [hnull, add_zero, hsub_meas] at hle
  change 0 < (M₁.P.map (M₁.Z 0)) {z | z ∈ ({d.base} : Set (LowerSet S)) ×ˢ B ∧
    localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d}
  exact lt_of_lt_of_le (show 0 < M₁.P {ω | M₁.Z 0 ω ∈ E_B} from hpos) hle

/-- Corollary deriving the zero-probability continuation event from
`∀ x ∈ B, pathCondProb M₁ (d.base, x) d.upperPath = 0`. -/
theorem non_identifiability_unsupported_order_of_pathCondProb
    (M₁ : LongitudinalCausalModel.{u_1, u_2, u_3} S 𝒳)
    {τ : LinearExt S} (d : Diamond τ) {B : Set 𝒳} (hB : MeasurableSet B)
    (hpos : 0 < M₁.P {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B})
    (hcond : ∀ x ∈ B, pathCondProb M₁ (d.base, x) d.upperPath = 0)
    (hC1 : IsConsistent M₁) (hMarkov : IsMarkovReducedState M₁) :
    ∃ M₂ : LongitudinalCausalModel.{u_1, u_2, u_3} S 𝒳,
      IsConsistent M₂ ∧ HasReducedStateIgnorability M₂ ∧ IsMarkovReducedState M₂ ∧
      obsLaw M₂ = obsLaw M₁ ∧
      (∀ᵐ z ∂((M₁.P.map (M₁.Z 0)).restrict (({d.base} : Set (LowerSet S)) ×ˢ B)),
        localOrderEffect M₂ z d = localOrderEffect M₁ z d + 1) ∧
      0 < M₁.P.map (M₁.Z 0) {z ∈ ({d.base} : Set (LowerSet S)) ×ˢ B |
        localOrderEffect M₂ z d ≠ localOrderEffect M₁ z d} := by
  have hE_B : MeasurableSet (({d.base} : Set (LowerSet S)) ×ˢ B) :=
    (measurableSet_singleton d.base).prod hB
  have hzero_ev : M₁.P {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B ∧
      M₁.A 0 ω = some d.snd ∧ M₁.A 1 ω = some d.fst} = 0 := by
    have hprob := prob_pathEvent_eq_lintegral_pathCondStateSubLaw M₁ d.upperPath hE_B
    have hlen : d.upperPath.length = 2 := rfl
    have heq_set : {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B ∧
        M₁.A 0 ω = some d.snd ∧ M₁.A 1 ω = some d.fst} =
        {ω | M₁.Z 0 ω ∈ ({d.base} : Set (LowerSet S)) ×ˢ B ∧
          ∀ k : Fin d.upperPath.length,
            M₁.A k.1 ω = some (d.upperPath.actions[k.1]'(d.upperPath.length_def ▸ k.2))} := by
      ext ω; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
      refine ⟨fun ⟨h0, h1⟩ k ↦ ?_, fun hk ↦
        ⟨hk ⟨0, by rw [hlen]; decide⟩, hk ⟨1, by rw [hlen]; decide⟩⟩⟩
      rcases k with ⟨k, hk⟩; rw [hlen] at hk; interval_cases k <;> assumption
    rw [heq_set, hprob]; refine setLIntegral_eq_zero hE_B fun z hz ↦ ?_
    rcases z with ⟨I, x⟩; obtain rfl : I = d.base := hz.1
    have hcx := hcond x hz.2; rw [pathCondProb_def] at hcx
    have hne : pathCondStateSubLaw M₁ (d.base, x) d.upperPath d.upperPath.length Set.univ ≠ ⊤ := by
      have h2 := congrArg (fun m : Measure (LowerSet S × 𝒳) ↦ m Set.univ)
        (map_trajLast_withDensity_prefixWeight M₁ (d.base, x) d.upperPath d.upperPath.length le_rfl)
      rw [Measure.map_apply (measurable_trajLast (b := d.upperPath.length)) MeasurableSet.univ,
        Set.preimage_univ] at h2
      rw [← h2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ne_of_lt (lt_of_le_of_lt (lintegral_mono fun t ↦
        prefixWeight_le_one M₁ d.upperPath d.upperPath.length t) (by
          rw [lintegral_const, one_mul]; exact measure_lt_top _ _))
    by_contra h0; exact ENNReal.toReal_ne_zero.mpr ⟨h0, hne⟩ hcx
  exact non_identifiability_unsupported_order M₁ d hB hpos hzero_ev hC1 hMarkov

end NonIdentifiability

end Papers.arxiv_2604_26472
