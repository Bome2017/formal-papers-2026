module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "Learning-Based Stochastic Optimal Control with Infinite-Horizon Probabilistic
   Constraints", arXiv:2608.01151v1, https://arxiv.org/abs/2608.01151v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_01151.Duality

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Sequential Compactness, Lower Semicontinuity, and Strong Duality

Lower semicontinuity of the extended-real perturbation function $P_{s_0}(\eta)$ via Prokhorov
sequential compactness and regular conditional disintegration, strong duality $D^\star(s_0) =
V^\star(s_0)$ (`\label{prop:strong_duality}`, `\eqref{cc_ocp_dual}`) via Fenchel–Moreau
biconjugation, and counterexample behavior of the interior-domain argument at $\varepsilon = 0$.

## Main declarations

- **Trajectory projection & lifting**: `augToOrigTraj`, `OrigPolicy.toAugPolicy`.
- **Lower semicontinuity & strong duality**: `lowerSemicontinuous_perturbFnₑ`,
  `fenchelConjugate_perturbFnₑ_neg`, `strong_dualityₑ`, `slater_holds_at_eps_zero`.

## Source correspondence

`root.tex`: `\label{sec:duality}`, `\label{prop:strong_duality}`,
`\label{cc_ocp_dual}`.

## Source notes

In `root.tex` (proof of Proposition 1, lines 277–287), the proof
claims that Slater's condition (`∃ η > 0, P_{s_0}(η) < ∞`) implies `P_{s_0}` is finite on a
two-sided neighborhood `[-η̄, η̄]` around `η = 0`. When `ε = 0`, `P_{s_0}(η) = +∞` for every
`η < 0`, so `0` is a boundary point rather than an interior point of the effective domain.
Theorem `slater_holds_at_eps_zero` formalizes this boundary phenomenon, while `strong_dualityₑ`
establishes strong duality for all `s₀` and all `ε ∈ [0, 1)` via global lower semicontinuity
and Fenchel–Moreau biconjugation.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 3. Sequential Compactness of Induced Trajectory Laws and Lower Semicontinuity -/

section LowerSemicontinuity
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

/-- Project an infinite augmented trajectory to its physical state-action trajectory. -/
def augToOrigTraj (ω : AugTraj n m) : OrigTraj n m :=
  fun t ↦ ((ω t).1.x, (ω t).2)

lemma augToOrigTraj_def (ω : AugTraj n m) :
    augToOrigTraj ω = fun t ↦ ((ω t).1.x, (ω t).2) := by
  unfold augToOrigTraj; rfl

@[continuity, fun_prop] lemma continuous_augToOrigTraj :
    Continuous (augToOrigTraj (n := n) (m := m)) := by
  unfold augToOrigTraj; fun_prop

@[fun_prop] lemma measurable_augToOrigTraj :
    Measurable (augToOrigTraj (n := n) (m := m)) :=
  continuous_augToOrigTraj.measurable

private def augHistToOrigHist (t : ℕ) (h : AugHist n m t) : OrigHist n m t :=
  (fun i : Fin t ↦ ((h.1 i).1.x, (h.1 i).2), h.2.x)

@[fun_prop] private lemma measurable_augHistToOrigHist (t : ℕ) :
    Measurable (augHistToOrigHist (n := n) (m := m) t) := by
  unfold augHistToOrigHist; fun_prop

/-- Lift an original-space policy to an augmented policy depending only on physical states and
controls. -/
noncomputable def OrigPolicy.toAugPolicy {U : Set (EuclideanSpace ℝ (Fin m))}
    (π : OrigPolicy n m U) : AugPolicy n m U where
  kernel t := (π.kernel t).comap (augHistToOrigHist t) (measurable_augHistToOrigHist t)
  isMarkovKernel t := Kernel.IsMarkovKernel.comap _ _
  supported_on_inputSet t h := by
    rw [Kernel.comap_apply]; exact π.supported_on_inputSet t _

private def origHistOfOrigTraj (t : ℕ) (η : OrigTraj n m) : OrigHist n m t :=
  (fun i : Fin t ↦ η i.1, (η t).1)

@[fun_prop] private lemma measurable_origHistOfOrigTraj (t : ℕ) :
    Measurable (origHistOfOrigTraj (n := n) (m := m) t) := by
  unfold origHistOfOrigTraj; fun_prop

private def origPrefixEquivHist (t : ℕ) :
    (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ᵐ
      OrigHist n m t × EuclideanSpace ℝ (Fin m) where
  toFun ηPre :=
    ((fun i : Fin t ↦ ηPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt i.2)⟩,
      (ηPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1),
      (ηPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2)
  invFun p i := if h : i.1 < t then p.1.1 ⟨i.1, h⟩ else (p.1.2, p.2)
  left_inv ηPre := by
    funext i
    by_cases h : i.1 < t
    · simp [h]
    · have hi : i.1 = t := Nat.le_antisymm (Finset.mem_Iic.1 i.2) (Nat.not_lt.1 h)
      have hsub : i = ⟨t, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext hi
      rw [hsub]; simp
  right_inv p := by rcases p with ⟨⟨h, x⟩, u⟩; ext i <;> simp
  measurable_toFun := by dsimp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    split_ifs <;> fun_prop

private lemma origPrefixEquivHist_frestrictLe (t : ℕ) (η : OrigTraj n m) :
    origPrefixEquivHist t (frestrictLe t η) = (origHistOfOrigTraj t η, (η t).2) := by
  ext <;> rfl

private lemma probabilityMeasure_eq_of_forall_integral_eq {Ω : Type*} [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ ν : ProbabilityMeasure Ω) (h : ∀ f : Ω →ᵇ ℝ, ∫ ω, f ω ∂μ = ∫ ω, f ω ∂ν) :
    μ = ν :=
  tendsto_const_nhds_iff.mp <|
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
      (F := (Filter.atTop : Filter ℕ))).mpr fun f ↦ by
      simp only [h f]; exact tendsto_const_nhds

section LscProof
variable [IsDiscountedRiskOCP ocp]

private noncomputable def origStateStepKernel (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) :=
  ((Kernel.id ×ₖ Kernel.const _ (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
    (fun p ↦ ocp.dynamics (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
      (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2))

private instance (t : ℕ) : IsMarkovKernel (origStateStepKernel ocp t) :=
  Kernel.IsMarkovKernel.map _ ((IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)).comp
    (by fun_prop : Measurable (fun p : (Π _ : Finset.Iic t,
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
      ((p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1,
        ((p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2, p.2)))))

private lemma trajMeasure_controlled_map_proj_step {S : Type*} [MeasurableSpace S]
    (step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S)
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2))
    (proj : S → EuclideanSpace ℝ (Fin n)) (hproj : Measurable proj)
    (hcomm : ∀ s u d, proj (step s u d) = ocp.dynamics (proj s) u d)
    (κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m)))
    [∀ t, IsMarkovKernel (κ t)] (s₀ : S) (t : ℕ) :
    have : ∀ t, IsMarkovKernel (controlledStepKernel step ocp.distLaw κ t) :=
      fun t ↦ isMarkovKernel_controlledStepKernel hstep t
    let P := Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
      ((Measure.dirac s₀).prod (κ 0 (Fin.elim0, s₀))) (controlledStepKernel step ocp.distLaw κ)
    let projTraj : (ℕ → S × EuclideanSpace ℝ (Fin m)) → OrigTraj n m :=
      fun ω k ↦ (proj (ω k).1, (ω k).2)
    (P.map projTraj).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1)) =
      ((P.map projTraj).map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t := by
  have : ∀ t, IsMarkovKernel (controlledStepKernel step ocp.distLaw κ t) :=
    fun t ↦ isMarkovKernel_controlledStepKernel hstep t
  intro _ P projTraj
  have hm_projTraj : Measurable projTraj := by
    dsimp only [projTraj]
    exact Measurable.of_eval fun k ↦
      (hproj.comp (measurable_fst.comp (measurable_pi_apply k))).prodMk
        (measurable_snd.comp (measurable_pi_apply k))
  have hm1 : Measurable (fun η : OrigTraj n m ↦ (frestrictLe t η, (η (t + 1)).1)) :=
    (measurable_frestrictLe t).prodMk (measurable_fst.comp (measurable_pi_apply (t + 1)))
  have hm_succ : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦
      (frestrictLe t ω, ω (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  let qMap : (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) ×
      (S × EuclideanSpace ℝ (Fin m)) →
      (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (fun i : Finset.Iic t ↦ (proj (q.1 i).1, (q.1 i).2), proj q.2.1)
  have hq : Measurable qMap :=
    (Measurable.of_eval fun i ↦
      (hproj.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
      (hproj.comp (measurable_fst.comp measurable_snd))
  have hcomp1 : (fun η : OrigTraj n m ↦ (frestrictLe t η, (η (t + 1)).1)) ∘ projTraj =
      qMap ∘ (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (frestrictLe t ω, ω (t + 1))) := by
    dsimp only [projTraj, qMap]
    funext ω; rfl
  let preProj : (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) →
      (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun ωPre i ↦ (proj (ωPre i).1, (ωPre i).2)
  have hm_preProj : Measurable preProj :=
    Measurable.of_eval fun i ↦
      (hproj.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
        (measurable_snd.comp (measurable_pi_apply i))
  have hcomp_pre : (frestrictLe t) ∘ projTraj = preProj ∘ (frestrictLe t) := by
    funext ω; rfl
  ext s hs
  dsimp only [P]
  rw [Measure.map_map hm1 hm_projTraj, hcomp1, ← Measure.map_map hq hm_succ,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.map_apply hq hs, Measure.compProd_apply (hs.preimage hq), Measure.compProd_apply hs,
    Measure.map_map (measurable_frestrictLe t) hm_projTraj, hcomp_pre,
    ← Measure.map_map hm_preProj (measurable_frestrictLe t),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hm_preProj]
  refine lintegral_congr fun ωPre ↦ ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left (hs.preimage hq)),
    lintegral_controlledStepKernel hstep t ωPre
      (measurable_one.indicator (measurable_prodMk_left (hs.preimage hq)))]
  have hinner : ∀ d, ∫⁻ u', (Prod.mk ωPre ⁻¹' (qMap ⁻¹' s)).indicator (1 : S × _ → ℝ≥0∞)
      (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
      ∂(κ (t + 1) (controlledHist t ωPre (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d))) =
      (Prod.mk (preProj ωPre) ⁻¹' s).indicator 1
        (ocp.dynamics (proj (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1)
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d) := by
    intro d
    by_cases hm : (preProj ωPre, ocp.dynamics (proj (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1)
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d) ∈ s
    · have heq : ∀ u', (Prod.mk ωPre ⁻¹' (qMap ⁻¹' s)).indicator (1 : S × _ → ℝ≥0∞)
          (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u') = 1 := fun _ ↦
        Set.indicator_of_mem
          (by change (preProj ωPre, proj (step _ _ d)) ∈ s; rwa [hcomm]) (1 : S × _ → ℝ≥0∞)
      simp_rw [heq]
      rw [lintegral_const, measure_univ, one_mul,
        Set.indicator_of_mem (show _ ∈ Prod.mk (preProj ωPre) ⁻¹' s from hm)]
      dsimp only [Pi.one_apply]
    · have heq : ∀ u', (Prod.mk ωPre ⁻¹' (qMap ⁻¹' s)).indicator (1 : S × _ → ℝ≥0∞)
          (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u') = 0 := fun _ ↦
        Set.indicator_of_notMem (fun hn ↦ hm (by
          change (preProj ωPre, proj (step _ _ d)) ∈ s at hn; rwa [hcomm] at hn))
          (1 : S × _ → ℝ≥0∞)
      simp_rw [heq]
      rw [lintegral_zero,
        Set.indicator_of_notMem (show _ ∉ Prod.mk (preProj ωPre) ⁻¹' s from hm)]
  simp_rw [hinner]
  dsimp [origStateStepKernel, preProj]
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  exact lintegral_indicator_one ((measurable_prodMk_left hs).preimage (by fun_prop))

private lemma augTrajLaw_map_augToOrigTraj_step (s₀ : AugState n)
    (π : AugPolicy n m ocp.inputSet) (t : ℕ) :
    (((augTrajLaw ocp s₀ π).toMeasure).map augToOrigTraj).map
        (fun η ↦ (frestrictLe t η, (η (t + 1)).1)) =
      ((((augTrajLaw ocp s₀ π).toMeasure).map augToOrigTraj).map (frestrictLe t)) ⊗ₘ
        origStateStepKernel ocp t := by
  have hker : augStepKernel ocp π =
      controlledStepKernel (augStep ocp) ocp.distLaw π.kernel := by
    funext k
    have hhist : Function.uncurry (augHistOfPrefix (n := n) (m := m) k) =
        Function.uncurry (controlledHist k) := by
      funext ⟨ωPre, sNext⟩
      exact (augHistOfPrefix_def k ωPre sNext).trans (controlledHist_def k ωPre sNext).symm
    rw [augStepKernel_def, controlledStepKernel_def]
    simp_rw [hhist]
  have : ∀ k, IsMarkovKernel (controlledStepKernel (augStep ocp) ocp.distLaw π.kernel k) :=
    fun k ↦ isMarkovKernel_controlledStepKernel (measurable_augStep ocp) k
  rw [augTrajLaw_def, augInitMeasure_def]
  simp_rw [hker]
  exact trajMeasure_controlled_map_proj_step ocp (augStep ocp) (measurable_augStep ocp)
    AugState.x (measurable_augState_x n) (fun _ _ _ ↦ augStep_x ocp _ _ _) π.kernel s₀ t

omit [IsDiscountedRiskOCP ocp] in
private lemma origStepKernel_eq_controlledStepKernel (π : OrigPolicy n m ocp.inputSet) :
    origStepKernel ocp π = controlledStepKernel ocp.dynamics ocp.distLaw π.kernel := by
  funext k
  have hhist : Function.uncurry (origHistOfPrefix (n := n) (m := m) k) =
      Function.uncurry (controlledHist k) := by
    funext ⟨ωPre, xNext⟩
    exact (origHistOfPrefix_def k ωPre xNext).trans (controlledHist_def k ωPre xNext).symm
  rw [origStepKernel_def, controlledStepKernel_def]
  simp_rw [hhist]

private lemma origTrajLaw_map_step (x₀ : EuclideanSpace ℝ (Fin n))
    (π : OrigPolicy n m ocp.inputSet) (t : ℕ) :
    ((origTrajLaw ocp x₀ π).toMeasure).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1)) =
      (((origTrajLaw ocp x₀ π).toMeasure).map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t := by
  have : ∀ k, IsMarkovKernel (controlledStepKernel ocp.dynamics ocp.distLaw π.kernel k) :=
    fun k ↦ isMarkovKernel_controlledStepKernel
      (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) k
  have h := trajMeasure_controlled_map_proj_step ocp ocp.dynamics
    (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) id measurable_id
    (fun _ _ _ ↦ rfl) π.kernel x₀ t
  have hid : (fun (ω : OrigTraj n m) (k : ℕ) ↦ ((ω k).1, (ω k).2)) = id := by funext ω k; rfl
  dsimp only [id_eq] at h
  rw [hid, Measure.map_id] at h
  rw [origTrajLaw_def, origInitMeasure_def]
  simp_rw [origStepKernel_eq_controlledStepKernel ocp π]
  exact h

private lemma map_compProd_comp_comap {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] (μ : Measure X) [IsProbabilityMeasure μ]
    (K₁ : Kernel X Y) [IsMarkovKernel K₁] (K₂ : Kernel Z W) [IsMarkovKernel K₂]
    {g : X × Y → Z} (hg : Measurable g) :
    ((μ ⊗ₘ (K₁ ⊗ₖ (K₂.comap g hg))).map (fun q : X × (Y × W) ↦ (g (q.1, q.2.1), q.2.2))) =
      ((μ ⊗ₘ K₁).map g) ⊗ₘ K₂ := by
  ext s hs
  have hm : Measurable (fun q : X × (Y × W) ↦ (g (q.1, q.2.1), q.2.2)) :=
    (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hf_comp : Measurable (fun a : X × Y ↦ (K₂ (g a)) (Prod.mk (g a) ⁻¹' s)) :=
    (Kernel.measurable_kernel_prodMk_left hs).comp hg
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg,
    Measure.lintegral_compProd (f := fun a : X × Y ↦ (K₂ (g a)) (Prod.mk (g a) ⁻¹' s)) hf_comp]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.compProd_apply (measurable_prodMk_left (hs.preimage hm))]
  refine lintegral_congr fun y ↦ ?_
  simp [Kernel.comap_apply, Set.preimage]

private def ctrlHistOfTraj {S : Type*} (t : ℕ) (ω : ℕ → S × EuclideanSpace ℝ (Fin m)) :
    (Fin t → S × EuclideanSpace ℝ (Fin m)) × S :=
  (fun i : Fin t ↦ ω i.1, (ω t).1)

@[fun_prop] private lemma measurable_ctrlHistOfTraj {S : Type*} [MeasurableSpace S] (t : ℕ) :
    Measurable (ctrlHistOfTraj (S := S) (m := m) t) :=
  Measurable.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (measurable_fst.comp (measurable_pi_apply t))

private lemma trajMeasure_controlled_map_hist_action {S : Type*} [MeasurableSpace S]
    (step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S)
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2))
    (distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q)))
    (κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m)))
    [∀ t, IsMarkovKernel (κ t)] (s₀ : S) (t : ℕ) :
    let P := @Kernel.trajMeasure (fun _ ↦ S × EuclideanSpace ℝ (Fin m)) _
      ((Measure.dirac s₀).prod (κ 0 (Fin.elim0, s₀))) (controlledStepKernel step distLaw κ)
      (fun t ↦ isMarkovKernel_controlledStepKernel hstep t)
    P.map (fun ω ↦ (ctrlHistOfTraj t ω, (ω t).2)) = (P.map (ctrlHistOfTraj t)) ⊗ₘ κ t := by
  have : ∀ t, IsMarkovKernel (controlledStepKernel step distLaw κ t) :=
    fun t ↦ isMarkovKernel_controlledStepKernel hstep t
  intro P
  have hm_pair : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦
      (ctrlHistOfTraj t ω, (ω t).2)) :=
    (measurable_ctrlHistOfTraj t).prodMk (measurable_snd.comp (measurable_pi_apply t))
  have hfst : P.map (ctrlHistOfTraj t) =
      (P.map (fun ω ↦ (ctrlHistOfTraj t ω, (ω t).2))).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hm_pair]
    rfl
  cases t with
  | zero =>
    have hm0 : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) ↦
        (((Fin.elim0, p.1) : (Fin 0 → S × EuclideanSpace ℝ (Fin m)) × S), p.2)) := by fun_prop
    have h0 : P.map (fun ω ↦ (ctrlHistOfTraj 0 ω, (ω 0).2)) =
        (Measure.dirac (Fin.elim0, s₀)) ⊗ₘ κ 0 := by
      have hcomp : (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (ctrlHistOfTraj 0 ω, (ω 0).2)) =
          (fun p : S × EuclideanSpace ℝ (Fin m) ↦
            (((Fin.elim0, p.1) : (Fin 0 → S × EuclideanSpace ℝ (Fin m)) × S), p.2)) ∘
            (fun ω ↦ ω 0) := by
        funext ω
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext i; exact Fin.elim0 i
      dsimp only [P]
      rw [hcomp, ← Measure.map_map hm0 (measurable_pi_apply 0), trajMeasure_map_zero]
      ext s hs
      rw [Measure.map_apply hm0 hs, Measure.compProd_apply hs,
        lintegral_dirac' (Fin.elim0, s₀) (Kernel.measurable_kernel_prodMk_left hs),
        Measure.prod_apply (hs.preimage hm0)]
      change ∫⁻ x, (Kernel.const S ((κ 0) (Fin.elim0, s₀)) x)
        (Prod.mk x ⁻¹' ((fun p : S × EuclideanSpace ℝ (Fin m) ↦
          (((Fin.elim0, p.1) : (Fin 0 → S × EuclideanSpace ℝ (Fin m)) × S), p.2)) ⁻¹' s))
        ∂Measure.dirac s₀ = _
      rw [lintegral_dirac' s₀ (Kernel.measurable_kernel_prodMk_left (hs.preimage hm0))]
      rfl
    rw [hfst, h0, Measure.fst_compProd]
  | succ k =>
    let stepDyn : Kernel (Π _ : Finset.Iic k, S × EuclideanSpace ℝ (Fin m)) S :=
      ((Kernel.id ×ₖ Kernel.const _ (distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
        (fun p ↦ step (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
          (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 p.2))
    have : IsMarkovKernel stepDyn :=
      Kernel.IsMarkovKernel.map _ (hstep.comp
        (by fun_prop : Measurable (fun p : (Π _ : Finset.Iic k,
          S × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
          ((p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).1,
            ((p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).2, p.2)))))
    have hm_succ : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦
        (frestrictLe k ω, ω (k + 1))) :=
      (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
    have hmq : Measurable (fun q : (Π _ : Finset.Iic k, S × EuclideanSpace ℝ (Fin m)) ×
        (S × EuclideanSpace ℝ (Fin m)) ↦ (controlledHist k q.1 q.2.1, q.2.2)) :=
      ((measurable_controlledHist k).comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
    have hcomp : (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦
        (ctrlHistOfTraj (k + 1) ω, (ω (k + 1)).2)) =
        (fun q : (Π _ : Finset.Iic k, S × EuclideanSpace ℝ (Fin m)) ×
            (S × EuclideanSpace ℝ (Fin m)) ↦ (controlledHist k q.1 q.2.1, q.2.2)) ∘
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) := by
      funext ω
      simp only [Function.comp_apply, ctrlHistOfTraj, controlledHist_def]
      rfl
    have hsucc : P.map (fun ω ↦ (ctrlHistOfTraj (k + 1) ω, (ω (k + 1)).2)) =
        ((P.map (frestrictLe k) ⊗ₘ stepDyn).map (Function.uncurry (controlledHist k))) ⊗ₘ
          κ (k + 1) := by
      dsimp only [P]
      rw [hcomp, ← Measure.map_map hmq hm_succ,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, controlledStepKernel_def]
      exact map_compProd_comp_comap (P.map (frestrictLe k)) stepDyn (κ (k + 1))
        (measurable_controlledHist k)
    rw [hfst, hsucc, Measure.fst_compProd]

private lemma origTrajLaw_map_hist_action (x₀ : EuclideanSpace ℝ (Fin n))
    (π : OrigPolicy n m ocp.inputSet) (t : ℕ) :
    ((origTrajLaw ocp x₀ π).toMeasure).map (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) =
      (((origTrajLaw ocp x₀ π).toMeasure).map (origHistOfOrigTraj t)) ⊗ₘ π.kernel t := by
  have : ∀ k, IsMarkovKernel (controlledStepKernel ocp.dynamics ocp.distLaw π.kernel k) :=
    fun k ↦ isMarkovKernel_controlledStepKernel
      (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) k
  rw [origTrajLaw_def, origInitMeasure_def]
  simp_rw [origStepKernel_eq_controlledStepKernel ocp π]
  exact trajMeasure_controlled_map_hist_action ocp.dynamics
    (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) ocp.distLaw π.kernel x₀ t

private lemma origTrajLaw_eq_of_condDistrib_eq (x₀ : EuclideanSpace ℝ (Fin n))
    (π : OrigPolicy n m ocp.inputSet) (ν : Measure (OrigTraj n m)) [IsProbabilityMeasure ν]
    (h0 : ν.map (fun η ↦ (η 0).1) = Measure.dirac x₀)
    (hstep : ∀ t : ℕ, ν.map (fun η ↦ (frestrictLe t η, (η (t + 1)).1)) =
      (ν.map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t)
    (hpol : ∀ t : ℕ, ν.map (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) =
      (ν.map (origHistOfOrigTraj t)) ⊗ₘ π.kernel t) :
    (origTrajLaw ocp x₀ π).toMeasure = ν := by
  let Porig := (origTrajLaw ocp x₀ π).toMeasure
  have hfromHist : ∀ t : ℕ, Porig.map (origHistOfOrigTraj t) = ν.map (origHistOfOrigTraj t) →
      Porig.map (frestrictLe t) = ν.map (frestrictLe t) := by
    intro t hHist
    have hJoint2 : Porig.map (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) =
        (Porig.map (origHistOfOrigTraj t)) ⊗ₘ π.kernel t := by
      dsimp only [Porig]
      exact origTrajLaw_map_hist_action ocp x₀ π t
    have hinv : frestrictLe (π := fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) t =
        (origPrefixEquivHist t).symm ∘ (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) := by
      funext η
      rw [Function.comp_apply, ← origPrefixEquivHist_frestrictLe,
        MeasurableEquiv.symm_apply_apply]
    have hm1 : Measurable (fun η : OrigTraj n m ↦ (origHistOfOrigTraj t η, (η t).2)) :=
      (measurable_origHistOfOrigTraj t).prodMk (measurable_snd.comp (measurable_pi_apply t))
    have hmap_inv : ∀ μ₀ : Measure (OrigTraj n m),
        μ₀.map (frestrictLe t) =
          (μ₀.map (fun η ↦ (origHistOfOrigTraj t η, (η t).2))).map
            (origPrefixEquivHist t).symm := fun μ₀ ↦ by
      rw [hinv, ← Measure.map_map (origPrefixEquivHist t).symm.measurable hm1]
    rw [hmap_inv Porig, hmap_inv ν, hJoint2, hHist, ← hpol t]
  have hHistAll : ∀ t : ℕ, Porig.map (origHistOfOrigTraj t) = ν.map (origHistOfOrigTraj t) := by
    intro t; induction t with
    | zero =>
      have hcomp : origHistOfOrigTraj (n := n) (m := m) 0 =
          (fun x : EuclideanSpace ℝ (Fin n) ↦ ((Fin.elim0, x) : OrigHist n m 0)) ∘
            (fun η ↦ (η 0).1) := by
        funext η
        refine Prod.ext ?_ rfl
        funext i; exact Fin.elim0 i
      have hmx : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((Fin.elim0, x) : OrigHist n m 0)) := by fun_prop
      have hm0 : Measurable (fun η : OrigTraj n m ↦ (η 0).1) :=
        measurable_fst.comp (measurable_pi_apply 0)
      have hmap0 : ∀ μ₀ : Measure (OrigTraj n m),
          μ₀.map (origHistOfOrigTraj 0) =
            (μ₀.map (fun η ↦ (η 0).1)).map (fun x ↦ (Fin.elim0, x)) := fun μ₀ ↦ by
        rw [hcomp, ← Measure.map_map hmx hm0]
      rw [hmap0 Porig, hmap0 ν, origTrajLaw_map_zero_fst, h0]
    | succ k ih =>
      have hproj2 : origHistOfOrigTraj (n := n) (m := m) (k + 1) =
          (fun q : (Π _ : Finset.Iic k, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
              EuclideanSpace ℝ (Fin n) ↦ origHistOfPrefix k q.1 q.2) ∘
          (fun η ↦ (frestrictLe k η, (η (k + 1)).1)) := by
        funext η
        simp only [Function.comp_apply, origHistOfOrigTraj, origHistOfPrefix_def]
        rfl
      have hmq : Measurable (fun q : (Π _ : Finset.Iic k,
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin n) ↦ origHistOfPrefix k q.1 q.2) :=
        (measurable_origHistOfPrefix k).comp (measurable_fst.prodMk measurable_snd)
      have hms : Measurable (fun η : OrigTraj n m ↦ (frestrictLe k η, (η (k + 1)).1)) :=
        (measurable_frestrictLe k).prodMk (measurable_fst.comp (measurable_pi_apply (k + 1)))
      have hmapk : ∀ μ₀ : Measure (OrigTraj n m),
          μ₀.map (origHistOfOrigTraj (k + 1)) =
            (μ₀.map (fun η ↦ (frestrictLe k η, (η (k + 1)).1))).map
              (fun q ↦ origHistOfPrefix k q.1 q.2) := fun μ₀ ↦ by
        rw [hproj2, ← Measure.map_map hmq hms]
      rw [hmapk Porig, hmapk ν, origTrajLaw_map_step ocp x₀ π k, hstep k, hfromHist k ih]
  have hPrefix : ∀ t : ℕ, Porig.map (frestrictLe t) = ν.map (frestrictLe t) :=
    fun t ↦ hfromHist t (hHistAll t)
  let X₀ : ℕ → Type _ := fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let Pν : ∀ t : ℕ, Measure (Π i : Finset.Iic t, X₀ i.1) := fun t ↦ ν.map (frestrictLe t)
  have : ∀ t : ℕ, IsFiniteMeasure (Pν t) := fun _ ↦ inferInstance
  have hfam : IsProjectiveMeasureFamily (α := X₀) (inducedFamily Pν) :=
    isProjectiveMeasureFamily_inducedFamily Pν fun a b hab ↦ by
      dsimp only [Pν]
      rw [Measure.map_map (measurable_frestrictLe₂ hab) (measurable_frestrictLe b),
        frestrictLe₂_comp_frestrictLe]
  have hlim1 : IsProjectiveLimit (α := X₀) Porig (inducedFamily Pν) :=
    (isProjectiveLimit_nat_iff hfam Porig).mpr fun t ↦ by rw [inducedFamily_Iic, hPrefix t]
  have hlim2 : IsProjectiveLimit (α := X₀) ν (inducedFamily Pν) :=
    (isProjectiveLimit_nat_iff hfam ν).mpr fun t ↦ by rw [inducedFamily_Iic]
  have : ∀ I : Finset ℕ, IsFiniteMeasure (inducedFamily Pν I) := fun _ ↦ inferInstance
  exact hlim1.unique hlim2

private lemma augTrajLaw_map_augToOrigTraj_of_toAugPolicy (s₀ : AugState n)
    (π : OrigPolicy n m ocp.inputSet) :
    ((augTrajLaw ocp s₀ π.toAugPolicy).toMeasure).map augToOrigTraj =
      (origTrajLaw ocp s₀.x π).toMeasure := by
  let Paug := ((augTrajLaw ocp s₀ π.toAugPolicy).toMeasure).map augToOrigTraj
  have hprob : IsProbabilityMeasure Paug :=
    (Measure.isProbabilityMeasure_map_iff measurable_augToOrigTraj.aemeasurable).mpr inferInstance
  refine (origTrajLaw_eq_of_condDistrib_eq ocp s₀.x π Paug ?_
    (augTrajLaw_map_augToOrigTraj_step ocp s₀ π.toAugPolicy) ?_).symm
  · dsimp [Paug]
    have hm_x : Measurable (fun η : OrigTraj n m ↦ (η 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hm_ax : Measurable (fun ω : AugTraj n m ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    rw [Measure.map_map hm_x measurable_augToOrigTraj]
    have h0c : (fun η : OrigTraj n m ↦ (η 0).1) ∘ augToOrigTraj =
        (fun s : AugState n ↦ s.x) ∘ (fun ω ↦ (ω 0).1) := rfl
    rw [h0c, ← Measure.map_map (measurable_augState_x n) hm_ax,
      augTrajLaw_map_zero_fst, Measure.map_dirac]
  · intro t
    have hcomp : (fun η : OrigTraj n m ↦ (origHistOfOrigTraj t η, (η t).2)) ∘ augToOrigTraj =
        (fun p : AugHist n m t × EuclideanSpace ℝ (Fin m) ↦ (augHistToOrigHist t p.1, p.2)) ∘
        (fun ω : AugTraj n m ↦ (augHistOfTraj t ω, (ω t).2)) := by
      funext ω
      simp only [Function.comp_apply, origHistOfOrigTraj, augToOrigTraj, augHistToOrigHist,
        augHistOfTraj_def]
    have hcomp_hist : (origHistOfOrigTraj (n := n) (m := m) t) ∘ augToOrigTraj =
        (augHistToOrigHist t) ∘ (augHistOfTraj t) := by
      funext ω
      simp only [Function.comp_apply, origHistOfOrigTraj, augToOrigTraj, augHistToOrigHist,
        augHistOfTraj_def]
    have hm1 : Measurable (fun η : OrigTraj n m ↦ (origHistOfOrigTraj t η, (η t).2)) :=
      (measurable_origHistOfOrigTraj t).prodMk (measurable_snd.comp (measurable_pi_apply t))
    have hm2 : Measurable (fun p : AugHist n m t × EuclideanSpace ℝ (Fin m) ↦
        (augHistToOrigHist t p.1, p.2)) :=
      (measurable_augHistToOrigHist t).comp measurable_fst |>.prodMk measurable_snd
    have hm3 : Measurable (fun ω : AugTraj n m ↦ (augHistOfTraj t ω, (ω t).2)) :=
      (measurable_augHistOfTraj t).prodMk (measurable_snd.comp (measurable_pi_apply t))
    dsimp [Paug]
    rw [Measure.map_map hm1 measurable_augToOrigTraj, hcomp, ← Measure.map_map hm2 hm3,
      augTrajLaw_map_hist_action ocp s₀ π.toAugPolicy t,
      Measure.map_map (measurable_origHistOfOrigTraj t) measurable_augToOrigTraj,
      hcomp_hist, ← Measure.map_map (measurable_augHistToOrigHist t) (measurable_augHistOfTraj t)]
    ext s hs
    rw [Measure.map_apply hm2 hs, Measure.compProd_apply (hs.preimage hm2),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_augHistToOrigHist t)]
    refine lintegral_congr fun h ↦ ?_
    simp [OrigPolicy.toAugPolicy, Kernel.comap_apply, Set.preimage]

private lemma augCostₑ_eq_lintegral_map_augToOrigTraj (s₀ : AugState n)
    (π : AugPolicy n m ocp.inputSet) :
    augCostₑ ocp s₀ π =
      ((∫⁻ η : OrigTraj n m, ∑' t : ℕ,
        ENNReal.ofReal ((ocp.gamma ^ t * s₀.phi.1) * ocp.stageCost (η t).1 (η t).2)
        ∂(((augTrajLaw ocp s₀ π).toMeasure).map augToOrigTraj) : ℝ≥0∞) : EReal) := by
  rw [augCostₑ_def]
  congr 1
  have hm_fn : Measurable (fun η : OrigTraj n m ↦ ∑' t : ℕ,
      ENNReal.ofReal ((ocp.gamma ^ t * s₀.phi.1) * ocp.stageCost (η t).1 (η t).2)) := by
    refine Measurable.tsum fun t ↦ ENNReal.measurable_ofReal.comp ?_
    exact measurable_const.mul ((IsDiscountedRiskOCP.measurable_stageCost (ocp := ocp)).comp
      ((measurable_fst.comp (measurable_pi_apply t)).prodMk
        (measurable_snd.comp (measurable_pi_apply t))))
  have hae : (fun ω : AugTraj n m ↦
      ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) =ᵐ[
      (augTrajLaw ocp s₀ π).toMeasure]
      fun ω ↦ ∑' t : ℕ, ENNReal.ofReal
        ((ocp.gamma ^ t * s₀.phi.1) *
          ocp.stageCost (augToOrigTraj ω t).1 (augToOrigTraj ω t).2) := by
    filter_upwards [augTrajLaw_ae_phi] with ω hphi
    congr 1; funext t
    rw [hphi t]; rfl
  rw [lintegral_congr_ae hae]
  exact (lintegral_map hm_fn measurable_augToOrigTraj).symm

private def origViolationEvent : Set (OrigTraj n m) :=
  {η | ∃ t : ℕ, (η (t + 1)).1 ∉ ocp.safeSet}

omit [IsDiscountedRiskOCP ocp] in
private lemma isOpen_origViolationEvent [IsContinuousOCP ocp] :
    IsOpen (origViolationEvent ocp) := by
  have heq : origViolationEvent ocp =
      ⋃ t : ℕ, (fun η : OrigTraj n m ↦ (η (t + 1)).1) ⁻¹' ocp.safeSetᶜ := by
    ext η; simp [origViolationEvent]
  rw [heq]
  exact isOpen_iUnion fun t ↦ (IsContinuousOCP.isClosed_safeSet (ocp := ocp)).isOpen_compl.preimage
    (continuous_fst.comp (continuous_apply (t + 1)))

private lemma measurableSet_origViolationEvent :
    MeasurableSet (origViolationEvent ocp) := by
  have heq : origViolationEvent ocp =
      ⋃ t : ℕ, (fun η : OrigTraj n m ↦ (η (t + 1)).1) ⁻¹' ocp.safeSetᶜ := by
    ext η; simp [origViolationEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).compl.preimage
      (measurable_fst.comp (measurable_pi_apply (t + 1)))

private lemma augRiskENN_eq_map_augToOrigTraj (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) :
    augRiskENN ocp s₀ π =
      (if s₀.psi then 1 else 0) +
        (if s₀.xi then ((augTrajLaw ocp s₀ π).toMeasure).map augToOrigTraj
          (origViolationEvent ocp) else 0) := by
  rw [augRiskENN_def]
  have hae : (fun ω : AugTraj n m ↦ ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
      (augTrajLaw ocp s₀ π).toMeasure]
      fun ω ↦ (if s₀.psi then 1 else 0) +
        (if s₀.xi then (origViolationEvent ocp).indicator 1 (augToOrigTraj ω) else 0) := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff] with ω h0 hstep
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0psi : (if (ω 0).1.psi then (1 : ℝ≥0∞) else 0) = if s₀.psi then 1 else 0 := by simp [h0]
    rw [h0psi]; congr 1
    by_cases hxi0 : s₀.xi = true
    · simp only [hxi0, ↓reduceIte]
      have hxi_all : ∀ k : ℕ, (∀ j ≤ k, (ω (j + 1)).1.x ∈ ocp.safeSet) →
          (ω (k + 1)).1.xi = true := by
        intro k; induction k with
        | zero => intro hsafe; exact ((hstep 0).1).mpr ⟨h0 ▸ hxi0, hsafe 0 le_rfl⟩
        | succ m ih =>
          intro hsafe
          exact ((hstep (m + 1)).1).mpr
            ⟨ih fun j hj ↦ hsafe j (Nat.le_succ_of_le hj), hsafe (m + 1) le_rfl⟩
      by_cases hex : ∃ t : ℕ, (ω (t + 1)).1.x ∉ ocp.safeSet
      · classical
        let k := Nat.find hex
        have hk_not : (ω (k + 1)).1.x ∉ ocp.safeSet := Nat.find_spec hex
        have hk_lt : ∀ j < k, (ω (j + 1)).1.x ∈ ocp.safeSet := fun j hj ↦ by
          by_contra hn; exact Nat.find_min hex hj hn
        have hk_xi : (ω k).1.xi = true := by
          cases hk : k with
          | zero => exact h0 ▸ hxi0
          | succ m => exact hxi_all m fun j hj ↦ hk_lt j (hk ▸ Nat.lt_succ_of_le hj)
        have hk_psi : (ω (k + 1)).1.psi = true := ((hstep k).2.1).mpr ⟨hk_xi, hk_not⟩
        have hk_xi_false : (ω (k + 1)).1.xi = false := Bool.eq_false_iff.mpr fun hT ↦
          hk_not (((hstep k).1).mp hT).2
        have hzero : ∀ j ≠ k, (if (ω (j + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := by
          intro j hjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have : (ω (j + 1)).1.psi = false := Bool.eq_false_iff.mpr fun hT ↦
              (((hstep j).2.1).mp hT).2 (hk_lt j hlt)
            simp [this]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
            have hinv : ∀ r : ℕ, (ω (k + 1 + r)).1.xi = false := by
              intro r; induction r with
              | zero => exact hk_xi_false
              | succ r ihr =>
                exact Bool.eq_false_iff.mpr fun hT ↦ by
                  have := (((hstep (k + 1 + r)).1).mp hT).1
                  rw [ihr] at this; exact Bool.false_ne_true this
            have hps : (ω (k + d + 1 + 1)).1.psi = false := Bool.eq_false_iff.mpr fun hT ↦ by
              have h1 := (((hstep (k + d + 1)).2.1).mp hT).1
              have heq : k + d + 1 = k + 1 + d := by omega
              rw [heq, hinv d] at h1; exact Bool.false_ne_true h1
            simp [hps]
        rw [tsum_eq_single k hzero, Set.indicator_of_mem hex]; simp [hk_psi]
      · have hall : ∀ t : ℕ, (ω (t + 1)).1.x ∈ ocp.safeSet := fun t ↦
          by_contra fun hn ↦ hex ⟨t, hn⟩
        have hzero : ∀ t : ℕ, (if (ω (t + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun t ↦ by
          have : (ω (t + 1)).1.psi = false := Bool.eq_false_iff.mpr fun hT ↦
            (((hstep t).2.1).mp hT).2 (hall t)
          simp [this]
        rw [Set.indicator_of_notMem hex]; simp [hzero]
    · have hxiF : s₀.xi = false := Bool.eq_false_iff.mpr hxi0
      simp only [hxiF, Bool.false_eq_true, ↓reduceIte]
      have hxi_all : ∀ t : ℕ, (ω t).1.xi = false := by
        intro t; induction t with
        | zero => exact h0 ▸ hxiF
        | succ k ih =>
          exact Bool.eq_false_iff.mpr fun hT ↦ by
            have := (((hstep k).1).mp hT).1
            rw [ih] at this; exact Bool.false_ne_true this
      have hzero : ∀ t : ℕ, (if (ω (t + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun t ↦ by
        have : (ω (t + 1)).1.psi = false := Bool.eq_false_iff.mpr fun hT ↦ by
          have := (((hstep t).2.1).mp hT).1
          rw [hxi_all t] at this; exact Bool.false_ne_true this
        simp [this]
      simp [hzero]
  rw [lintegral_congr_ae hae, lintegral_add_left (by fun_prop), lintegral_const, measure_univ,
    mul_one]
  congr 1
  by_cases hxi0 : s₀.xi = true
  · simp only [hxi0, ↓reduceIte]
    rw [← lintegral_map (measurable_one.indicator (measurableSet_origViolationEvent ocp))
      measurable_augToOrigTraj, lintegral_indicator_one (measurableSet_origViolationEvent ocp)]
  · simp [hxi0]

private lemma isTightMeasureSet_pi_nat {X : ℕ → Type*} [∀ t, TopologicalSpace (X t)]
    [∀ t, T2Space (X t)] [∀ t, MeasurableSpace (X t)] [∀ t, OpensMeasurableSpace (X t)]
    {S : Set (Measure (Π t, X t))}
    (hcoord : ∀ t : ℕ,
      IsTightMeasureSet ((fun μ : Measure (Π t, X t) ↦ μ.map (fun ω ↦ ω t)) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hterm : ∀ t : ℕ, ∃ K : Set (X t), IsCompact K ∧
      ∀ μ ∈ S, μ.map (fun ω ↦ ω t) Kᶜ ≤ ε / 2 ^ (t + 1) := by
    intro t
    have hpos : (0 : ℝ≥0∞) < ε / 2 ^ (t + 1) :=
      ENNReal.div_pos hε.ne' (ENNReal.pow_ne_top (by norm_num))
    obtain ⟨K, hKc, hKμ⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hcoord t) _ hpos
    exact ⟨K, hKc, fun μ hμ ↦ hKμ _ ⟨μ, hμ, rfl⟩⟩
  choose K hKc hKμ using hterm
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hKc, fun μ hμ ↦ ?_⟩
  have hsub : (Set.pi Set.univ K)ᶜ ⊆ ⋃ t : ℕ, (fun ω : Π t, X t ↦ ω t) ⁻¹' (K t)ᶜ := by
    intro ω hω
    rw [mem_compl_iff, Set.mem_pi] at hω
    push Not at hω
    obtain ⟨t, _, ht⟩ := hω
    exact mem_iUnion.mpr ⟨t, ht⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hle : ∑' t : ℕ, μ ((fun ω : Π t, X t ↦ ω t) ⁻¹' (K t)ᶜ) ≤
      ∑' t : ℕ, ε / 2 ^ (t + 1) :=
    tsum_le_tsum fun t ↦ by
      rw [← Measure.map_apply (measurable_pi_apply t) (hKc t).isClosed.measurableSet.compl]
      exact hKμ t μ hμ
  refine hle.trans_eq ?_
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_left]
  have hsum2 : ∑' t : ℕ, ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ = 1 := by
    have : ∀ t : ℕ, ((2 : ℝ≥0∞) ^ (t + 1))⁻¹ = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := fun t ↦ by
      rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.inv_pow]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h1sub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_sub 1 (by norm_num)]
      norm_num
    rw [h1sub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hsum2, mul_one]

private lemma isTightMeasureSet_induced_origTrajLaw [IsContinuousOCP ocp] (s₀ : AugState n) :
    IsTightMeasureSet
      {((augTrajLaw ocp s₀ π).toMeasure).map augToOrigTraj | π : AugPolicy n m ocp.inputSet} := by
  classical
  refine isTightMeasureSet_pi_nat fun t ↦ ?_
  induction t with
  | zero =>
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨{s₀.x} ×ˢ ocp.inputSet,
      isCompact_singleton.prod (IsContinuousOCP.isCompact_inputSet (ocp := ocp)), ?_⟩
    rintro _ ⟨μ, ⟨π, rfl⟩, rfl⟩
    dsimp only
    rw [Measure.map_map (measurable_pi_apply 0) measurable_augToOrigTraj]
    have hcomp : (fun η : OrigTraj n m ↦ η 0) ∘ augToOrigTraj =
        fun ω : AugTraj n m ↦ ((ω 0).1.x, (ω 0).2) := rfl
    rw [hcomp]
    have hae : ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure,
        ((ω 0).1.x, (ω 0).2) ∈ ({s₀.x} ×ˢ ocp.inputSet) := by
      filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_inputSet] with ω h0 hu
      exact ⟨by simp [h0], hu 0⟩
    have hm : Measurable (fun ω : AugTraj n m ↦ ((ω 0).1.x, (ω 0).2)) := by fun_prop
    have hc : MeasurableSet ({s₀.x} ×ˢ ocp.inputSet :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
      (isCompact_singleton.prod
        (IsContinuousOCP.isCompact_inputSet (ocp := ocp))).isClosed.measurableSet
    rw [Measure.map_apply hm hc.compl]
    exact (ae_iff.mp hae).trans_le zero_le
  | succ k ih =>
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨Kt, hKt, hKtμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ih _ hε2
    obtain ⟨Kd, hKd, hKdμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))))
      _ hε2
    let fDyn : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) →
        EuclideanSpace ℝ (Fin n) := fun p ↦ ocp.dynamics p.1.1 p.1.2 p.2
    have hfDyn : Continuous fDyn :=
      (IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    let Kx' := fDyn '' (Kt ×ˢ Kd)
    have hKx' : IsCompact Kx' := (hKt.prod hKd).image hfDyn
    refine ⟨Kx' ×ˢ ocp.inputSet, hKx'.prod (IsContinuousOCP.isCompact_inputSet (ocp := ocp)), ?_⟩
    rintro _ ⟨μ, ⟨π, rfl⟩, rfl⟩
    dsimp only
    rw [Measure.map_map (measurable_pi_apply (k + 1)) measurable_augToOrigTraj]
    have hcomp : (fun η : OrigTraj n m ↦ η (k + 1)) ∘ augToOrigTraj =
        fun ω : AugTraj n m ↦ ((ω (k + 1)).1.x, (ω (k + 1)).2) := rfl
    rw [hcomp]
    have hm1 : Measurable (fun ω : AugTraj n m ↦ ((ω (k + 1)).1.x, (ω (k + 1)).2)) := by fun_prop
    have hc1 : MeasurableSet (Kx' ×ˢ ocp.inputSet) :=
      (hKx'.prod (IsContinuousOCP.isCompact_inputSet (ocp := ocp))).isClosed.measurableSet
    rw [Measure.map_apply hm1 hc1.compl]
    have hsub1 : (fun ω : AugTraj n m ↦ ((ω (k + 1)).1.x, (ω (k + 1)).2)) ⁻¹'
        (Kx' ×ˢ ocp.inputSet)ᶜ ⊆
        {ω | (ω (k + 1)).1.x ∉ Kx'} ∪ {ω | (ω (k + 1)).2 ∉ ocp.inputSet} := by
      intro ω hω
      simp only [mem_preimage, mem_compl_iff, mem_prod, not_and_or] at hω
      exact hω
    have hu0 : (augTrajLaw ocp s₀ π).toMeasure {ω | (ω (k + 1)).2 ∉ ocp.inputSet} = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [augTrajLaw_ae_inputSet] with ω hu
      exact hu (k + 1)
    refine (measure_mono hsub1).trans ((measure_union_le _ _).trans ?_)
    rw [hu0, add_zero]
    have hm_pair : Measurable (fun ω : AugTraj n m ↦ (frestrictLe k ω, ω (k + 1))) :=
      (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
    have hpre_x : {ω : AugTraj n m | (ω (k + 1)).1.x ∉ Kx'} =
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹'
          {q : (Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
            (AugState n × EuclideanSpace ℝ (Fin m)) | q.2.1.x ∉ Kx'} := rfl
    have hcx' : MeasurableSet {q : (Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
        (AugState n × EuclideanSpace ℝ (Fin m)) | q.2.1.x ∉ Kx'} :=
      hKx'.isClosed.measurableSet.compl.preimage (by fun_prop)
    rw [hpre_x, ← Measure.map_apply hm_pair hcx', augTrajLaw_map_frestrictLe_succ k,
      Measure.compProd_apply hcx']
    have hker_le : ∀ ωPre : Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m),
        augStepKernel ocp π k ωPre (Prod.mk ωPre ⁻¹' {q | q.2.1.x ∉ Kx'}) ≤
          (if ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
              (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∈ Kt then 0 else 1) +
            (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) Kdᶜ := by
      intro ωPre
      rw [← lintegral_indicator_one (measurable_prodMk_left hcx'),
        lintegral_augStepKernel ocp π k ωPre
          (measurable_one.indicator (measurable_prodMk_left hcx'))]
      by_cases hmemKt : ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∈ Kt
      · simp only [hmemKt, ↓reduceIte, zero_add]
        have hle_d : ∀ d, ∫⁻ u', (Prod.mk ωPre ⁻¹' {q | q.2.1.x ∉ Kx'}).indicator
            (1 : AugState n × _ → ℝ≥0∞)
            (augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
              (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
            ∂(π.kernel (k + 1) (augHistOfPrefix k ωPre
              (augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
                (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d))) ≤ Kdᶜ.indicator 1 d := by
          intro d
          have hmk2 : IsMarkovKernel (π.kernel (k + 1)) := π.isMarkovKernel (k + 1)
          by_cases hd : d ∈ Kd
          · have hin : (augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
                (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d).x ∈ Kx' :=
              ⟨(((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
                (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2), d), ⟨hmemKt, hd⟩,
                (augStep_x ocp _ _ _).symm⟩
            have hz : ∀ u', (Prod.mk ωPre ⁻¹' {q | q.2.1.x ∉ Kx'}).indicator
                (1 : AugState n × _ → ℝ≥0∞)
                (augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
                  (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, u') = 0 :=
              fun u' ↦ Set.indicator_of_notMem
                (fun hn : _ ∈ Prod.mk ωPre ⁻¹' {q : (Π _ : Finset.Iic k,
                  AugState n × EuclideanSpace ℝ (Fin m)) ×
                  (AugState n × EuclideanSpace ℝ (Fin m)) | q.2.1.x ∉ Kx'} ↦ hn hin) 1
            simp_rw [hz, lintegral_zero]; exact zero_le
          · rw [Set.indicator_of_mem hd]
            refine (lintegral_mono fun u' ↦ Set.indicator_le_self
              (Prod.mk ωPre ⁻¹' {q | q.2.1.x ∉ Kx'})
              (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) _).trans_eq ?_
            dsimp only [Pi.one_apply]
            rw [lintegral_const, measure_univ, mul_one]
        exact (lintegral_mono hle_d).trans_eq
          (lintegral_indicator_one hKd.isClosed.measurableSet.compl)
      · simp only [hmemKt, ↓reduceIte]
        have h1 : augStepKernel ocp π k ωPre (Prod.mk ωPre ⁻¹' {q | q.2.1.x ∉ Kx'}) ≤ 1 :=
          (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        rw [← lintegral_indicator_one (measurable_prodMk_left hcx'),
          lintegral_augStepKernel ocp π k ωPre
            (measurable_one.indicator (measurable_prodMk_left hcx'))] at h1
        exact h1.trans (le_self_add)
    refine (lintegral_mono hker_le).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hKt_meas : MeasurableSet {ωPre : Π _ : Finset.Iic k,
        AugState n × EuclideanSpace ℝ (Fin m) |
        ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∉ Kt} :=
      hKt.isClosed.measurableSet.compl.preimage (by fun_prop)
    have hite_eq : (fun ωPre : Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m) ↦
        if ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
            (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∈ Kt then (0 : ℝ≥0∞) else 1) =
        {ωPre | ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∉ Kt}.indicator 1 := by
      funext ωPre
      by_cases hm : ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∈ Kt
      · simp [hm, Set.indicator_of_notMem]
      · simp [hm, Set.indicator_of_mem]
    rw [hite_eq, lintegral_indicator_one hKt_meas,
      Measure.map_apply (measurable_frestrictLe k) hKt_meas]
    have hKt_bound : ((augTrajLaw ocp s₀ π).toMeasure)
        (frestrictLe k ⁻¹' {ωPre | ((ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x,
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2) ∉ Kt}) ≤ ε / 2 := by
      have h := hKtμ _ ⟨_, ⟨π, rfl⟩, rfl⟩
      dsimp only at h
      rw [Measure.map_map (measurable_pi_apply k) measurable_augToOrigTraj,
        Measure.map_apply (by fun_prop) hKt.isClosed.measurableSet.compl] at h
      exact h
    exact (add_le_add hKt_bound (hKdμ _ rfl)).trans_eq (ENNReal.add_halves ε)

/-- Lower semicontinuity of the perturbation function $P_{s_0}$ on $\mathbb{R}$ under
`IsContinuousOCP` (`\label{prop:strong_duality}`). -/
theorem lowerSemicontinuous_perturbFnₑ [IsContinuousOCP ocp] (s₀ : AugState n) :
    LowerSemicontinuous (perturbFnₑ ocp s₀) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed fun eta eta₀ heta hlim ↦ ?_
  rcases eq_top_or_lt_top (y : EReal) with hy_top_eq | hy_top
  · simp [hy_top_eq]
  have hy_nonneg : 0 ≤ (y : EReal) := (perturbFnₑ_nonneg ocp s₀ (eta 0)).trans (heta 0)
  have hy_ne_bot : (y : EReal) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by norm_num) hy_nonneg)
  let r := (y : EReal).toReal
  have hr_eq : (r : EReal) = y := EReal.coe_toReal hy_top.ne hy_ne_bot
  have hpol : ∀ k : ℕ, ∃ π : AugPolicy n m ocp.inputSet,
      augRisk ocp s₀ π ≤ ocp.eps + eta k ∧
      augCostₑ ocp s₀ π ≤ ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
    intro k
    have hk_lt : perturbFnₑ ocp s₀ (eta k) < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      refine (heta k).trans_lt ?_
      rw [← hr_eq]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (by positivity))
    rw [perturbFnₑ_apply, iInf_lt_iff] at hk_lt
    obtain ⟨π, hk_lt⟩ := hk_lt
    rw [iInf_lt_iff] at hk_lt
    obtain ⟨hpr, hpc⟩ := hk_lt
    exact ⟨π, hpr, hpc.le⟩
  choose π hπ_risk hπ_cost using hpol
  let ν : ℕ → ProbabilityMeasure (OrigTraj n m) := fun k ↦
    ⟨((augTrajLaw ocp s₀ (π k)).toMeasure).map augToOrigTraj,
      (Measure.isProbabilityMeasure_map_iff measurable_augToOrigTraj.aemeasurable).mpr
        inferInstance⟩
  have htight : IsTightMeasureSet {(μ : Measure (OrigTraj n m)) | μ ∈ range ν} := by
    refine (isTightMeasureSet_induced_origTrajLaw ocp s₀).subset ?_
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    exact ⟨π k, rfl⟩
  have hcomp : IsCompact (closure (range ν)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨nuLim, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  have h0_fst : (nuLim.toMeasure).map (fun η : OrigTraj n m ↦ (η 0).1) = Measure.dirac s₀.x := by
    refine congrArg ProbabilityMeasure.toMeasure
      (probabilityMeasure_eq_of_forall_integral_eq
        ⟨(nuLim.toMeasure).map (fun η ↦ (η 0).1),
          (Measure.isProbabilityMeasure_map_iff
            (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable).mpr inferInstance⟩
        ⟨Measure.dirac s₀.x, inferInstance⟩ fun g ↦ ?_)
    let gLift : OrigTraj n m →ᵇ ℝ :=
      g.compContinuous ⟨fun η ↦ (η 0).1, continuous_fst.comp (continuous_apply 0)⟩
    have ht1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) gLift
    have hconst : ∀ k : ℕ, ∫ η, gLift η ∂(ν (φ k)) = g s₀.x := by
      intro k
      change ∫ η, gLift η ∂((augTrajLaw ocp s₀ (π (φ k))).toMeasure.map augToOrigTraj) = g s₀.x
      dsimp only [gLift]
      simp_rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      have hmg : Continuous (fun η : OrigTraj n m ↦ g (η 0).1) :=
        g.continuous.comp (continuous_fst.comp (continuous_apply 0))
      rw [integral_map measurable_augToOrigTraj.aemeasurable hmg.aestronglyMeasurable]
      have hae : (fun ω : AugTraj n m ↦ g (augToOrigTraj ω 0).1) =ᵐ[
          (augTrajLaw ocp s₀ (π (φ k))).toMeasure] fun _ ↦ g s₀.x := by
        filter_upwards [augTrajLaw_ae_first_state] with ω h0
        simp [augToOrigTraj, h0]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    simp_rw [Function.comp_apply, hconst] at ht1
    have hlim_eq : ∫ η, gLift η ∂nuLim = g s₀.x := tendsto_nhds_unique ht1 tendsto_const_nhds
    change ∫ x, g x ∂((nuLim.toMeasure).map (fun η ↦ (η 0).1)) = ∫ x, g x ∂Measure.dirac s₀.x
    have hm0 : Measurable (fun η : OrigTraj n m ↦ (η 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    rw [integral_map hm0.aemeasurable g.continuous.aestronglyMeasurable, integral_dirac]
    exact hlim_eq
  have hstep_lim : ∀ t : ℕ,
      (nuLim.toMeasure).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1)) =
        ((nuLim.toMeasure).map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t := by
    intro t
    refine congrArg ProbabilityMeasure.toMeasure
      (probabilityMeasure_eq_of_forall_integral_eq
        ⟨(nuLim.toMeasure).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1)),
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
        ⟨((nuLim.toMeasure).map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t, inferInstance⟩
        fun g ↦ ?_)
    have hcont_fres : Continuous
        (frestrictLe (π := fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) t) :=
      continuous_pi fun i ↦ continuous_apply i.1
    let g1 : OrigTraj n m →ᵇ ℝ := g.compContinuous
      ⟨fun η ↦ (frestrictLe t η, (η (t + 1)).1),
        hcont_fres.prodMk (continuous_fst.comp (continuous_apply (t + 1)))⟩
    let idx : Finset.Iic t := ⟨t, Finset.mem_Iic.2 le_rfl⟩
    have hcont_inner : Continuous (fun ηPre : Π _ : Finset.Iic t,
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ∫ d, g (ηPre, ocp.dynamics (ηPre idx).1 (ηPre idx).2 d)
          ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))) := by
      refine continuous_of_dominated (bound := fun _ ↦ ‖g‖)
        (fun ηPre ↦ (g.continuous.comp (continuous_const.prodMk
          ((IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
            (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ g.norm_coe_le_norm _) (integrable_const _)
        (ae_of_all _ fun d ↦ g.continuous.comp (continuous_id.prodMk
          ((IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
            ((continuous_fst.comp (continuous_apply idx)).prodMk
              ((continuous_snd.comp (continuous_apply idx)).prodMk
                continuous_const)))))
    let g2 : OrigTraj n m →ᵇ ℝ :=
      (BoundedContinuousFunction.mkOfBound ⟨_, hcont_inner⟩ (‖g‖ + ‖g‖) fun ηPre z ↦ by
        dsimp only [ContinuousMap.coe_mk]
        have hbound1 : ∀ w : Π _ : Finset.Iic t,
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
            ‖∫ d, g (w, ocp.dynamics (w idx).1 (w idx).2 d)
              ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))‖ ≤ ‖g‖ := fun w ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_integral_le_integral_abs).trans ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun d ↦ g.norm_coe_le_norm _)).trans_eq ?_
          rw [integral_const, probReal_univ, one_smul]
        exact (dist_triangle _ 0 _).trans (by
          rw [dist_zero_right, dist_zero_left]
          exact add_le_add (hbound1 ηPre) (hbound1 z))).compContinuous
      ⟨frestrictLe t, hcont_fres⟩
    have hker_int : ∀ (μ : Measure (OrigTraj n m)) [IsProbabilityMeasure μ],
        ∫ p, g p ∂((μ.map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t) =
          ∫ η, g2 η ∂μ := by
      intro μ _
      have hint_cp : Integrable g ((μ.map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t) :=
        g.integrable _
      have hm_step : Measurable (fun p : (Π _ : Finset.Iic t,
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
          ocp.dynamics (p.1 idx).1 (p.1 idx).2 p.2) := by fun_prop
      have hker_fn :
          (fun ηPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
            ∫ b, g (ηPre, b) ∂(origStateStepKernel ocp t ηPre)) =
          fun ηPre ↦ ∫ d, g (ηPre, ocp.dynamics (ηPre idx).1 (ηPre idx).2 d)
            ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) := by
        funext ηPre
        dsimp [origStateStepKernel]
        have hgb : Continuous (fun b : EuclideanSpace ℝ (Fin n) ↦ g (ηPre, b)) :=
          g.continuous.comp (continuous_const.prodMk continuous_id)
        have h1 : Continuous (fun p : (Π _ : Finset.Iic t,
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
            p.1 idx) := (continuous_apply idx).comp continuous_fst
        have hgp : Continuous (fun p : (Π _ : Finset.Iic t,
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
            g (ηPre, ocp.dynamics (p.1 idx).1 (p.1 idx).2 p.2)) :=
          g.continuous.comp (continuous_const.prodMk
            ((IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
              ((continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).prodMk continuous_snd))))
        rw [Kernel.map_apply _ hm_step,
          integral_map hm_step.aemeasurable hgb.aestronglyMeasurable,
          Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
          integral_map measurable_prodMk_left.aemeasurable hgp.aestronglyMeasurable]
      rw [Measure.integral_compProd hint_cp, hker_fn,
        integral_map (measurable_frestrictLe t).aemeasurable hcont_inner.aestronglyMeasurable]
      rfl
    have heq_seq : ∀ k : ℕ, ∫ η, g1 η ∂(ν (φ k)) = ∫ η, g2 η ∂(ν (φ k)) := by
      intro k
      have h1 : ∫ η, g1 η ∂(ν (φ k)) =
          ∫ p, g p ∂(((ν (φ k)).toMeasure).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1))) := by
        dsimp only [g1]
        simp_rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        exact (integral_map (by fun_prop) g.continuous.aestronglyMeasurable).symm
      rw [h1]
      change ∫ p, g p ∂(((augTrajLaw ocp s₀ (π (φ k))).toMeasure.map augToOrigTraj).map
          (fun η ↦ (frestrictLe t η, (η (t + 1)).1))) =
        ∫ η, g2 η ∂((augTrajLaw ocp s₀ (π (φ k))).toMeasure.map augToOrigTraj)
      rw [augTrajLaw_map_augToOrigTraj_step ocp s₀ (π (φ k)) t, hker_int]
    have ht1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) g1
    have ht2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) g2
    simp_rw [Function.comp_apply, heq_seq] at ht1
    have hlim_eq : ∫ η, g1 η ∂nuLim = ∫ η, g2 η ∂nuLim := tendsto_nhds_unique ht1 ht2
    change ∫ p, g p ∂((nuLim.toMeasure).map (fun η ↦ (frestrictLe t η, (η (t + 1)).1))) =
      ∫ p, g p ∂(((nuLim.toMeasure).map (frestrictLe t)) ⊗ₘ origStateStepKernel ocp t)
    rw [integral_map (by fun_prop) g.continuous.aestronglyMeasurable, hker_int]
    exact hlim_eq
  have hae_input : ∀ᵐ η ∂nuLim.toMeasure, ∀ t : ℕ, (η t).2 ∈ ocp.inputSet := by
    rw [ae_all_iff]; intro t
    let Ft : Set (OrigTraj n m) := (fun η : OrigTraj n m ↦ (η t).2) ⁻¹' ocp.inputSet
    have hFt_closed : IsClosed Ft :=
      (IsContinuousOCP.isClosed_inputSet (ocp := ocp)).preimage
        (continuous_snd.comp (continuous_apply t))
    have hFt_one : ∀ k : ℕ, ((ν (φ k) : Measure (OrigTraj n m)) Ft) = 1 := by
      intro k
      change ((augTrajLaw ocp s₀ (π (φ k))).toMeasure).map augToOrigTraj Ft = 1
      rw [Measure.map_apply measurable_augToOrigTraj hFt_closed.measurableSet]
      have hcompl : (augToOrigTraj ⁻¹' Ft)ᶜ = {ω : AugTraj n m | (ω t).2 ∉ ocp.inputSet} := rfl
      have hsum : (augTrajLaw ocp s₀ (π (φ k))).toMeasure (augToOrigTraj ⁻¹' Ft) +
          (augTrajLaw ocp s₀ (π (φ k))).toMeasure (augToOrigTraj ⁻¹' Ft)ᶜ = 1 := by
        rw [measure_add_measure_compl
          (hFt_closed.measurableSet.preimage measurable_augToOrigTraj), measure_univ]
      have hz : (augTrajLaw ocp s₀ (π (φ k))).toMeasure (augToOrigTraj ⁻¹' Ft)ᶜ = 0 := by
        rw [hcompl]; refine ae_iff.mp ?_
        filter_upwards [augTrajLaw_ae_inputSet] with ω hu; exact hu t
      rw [hz, add_zero] at hsum; exact hsum
    have hlim_le := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_lim hFt_closed
    rw [show (fun i ↦ (((ν ∘ φ) i : Measure (OrigTraj n m)) Ft)) =
      fun _ ↦ (1 : ℝ≥0∞) from funext hFt_one, limsup_const] at hlim_le
    refine ae_iff.mpr ?_
    have hsum : nuLim.toMeasure Ft + nuLim.toMeasure Ftᶜ = 1 := by
      rw [measure_add_measure_compl hFt_closed.measurableSet, measure_univ]
    have hle1 : nuLim.toMeasure Ft ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have heq1 : nuLim.toMeasure Ft = 1 := le_antisymm hle1 hlim_le
    rw [heq1] at hsum
    exact WithTop.add_left_cancel (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (hsum.trans (add_zero 1).symm)
  obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
  let rawκ : ∀ t : ℕ, Kernel (OrigHist n m t) (EuclideanSpace ℝ (Fin m)) := fun t ↦
    ProbabilityTheory.condDistrib (fun η : OrigTraj n m ↦ (η t).2)
      (origHistOfOrigTraj t) nuLim.toMeasure
  have hraw_ae : ∀ t : ℕ, ∀ᵐ h ∂(nuLim.toMeasure.map (origHistOfOrigTraj t)),
      rawκ t h ocp.inputSetᶜ = 0 := by
    intro t
    refine (lintegral_eq_zero_iff
      (Kernel.measurable_coe (rawκ t)
        (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)).compl)).mp ?_
    rw [lintegral_map (Kernel.measurable_coe (rawκ t)
        (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)).compl)
      (measurable_origHistOfOrigTraj t)]
    have hpre := ProbabilityTheory.setLIntegral_preimage_condDistrib
      (μ := nuLim.toMeasure) (X := origHistOfOrigTraj t) (Y := fun η : OrigTraj n m ↦ (η t).2)
      (measurable_origHistOfOrigTraj t)
      (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
      (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)).compl MeasurableSet.univ
    simp only [Set.preimage_univ, Set.univ_inter] at hpre
    rw [← setLIntegral_univ, hpre]
    refine ae_iff.mp ?_
    filter_upwards [hae_input] with η hη
    exact hη t
  let piOrigLim : OrigPolicy n m ocp.inputSet :=
    { kernel := fun t ↦
        { toFun := fun h ↦ if rawκ t h ocp.inputSetᶜ = 0 then rawκ t h else Measure.dirac u₀
          measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
            simp_rw [apply_ite (fun m : Measure (EuclideanSpace ℝ (Fin m)) ↦ m s)]
            refine Measurable.ite ?_ (Kernel.measurable_coe (rawκ t) hs) measurable_const
            exact measurableSet_eq_fun (Kernel.measurable_coe (rawκ t)
              (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)).compl) measurable_const }
      isMarkovKernel := fun t ↦ ⟨fun h ↦ ⟨by
        simp only [Kernel.coe_mk]
        split_ifs <;> exact measure_univ⟩⟩
      supported_on_inputSet := fun t h ↦ by
        simp only [Kernel.coe_mk]
        split_ifs with h0
        · exact h0
        · rw [Measure.dirac_apply]
          exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu₀) 1 }
  have hpol_eq : ∀ t : ℕ,
      nuLim.toMeasure.map (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) =
        (nuLim.toMeasure.map (origHistOfOrigTraj t)) ⊗ₘ piOrigLim.kernel t := by
    intro t
    have : IsMarkovKernel (piOrigLim.kernel t) := piOrigLim.isMarkovKernel t
    have hcomp : (nuLim.toMeasure.map (origHistOfOrigTraj t)) ⊗ₘ rawκ t =
        nuLim.toMeasure.map (fun η ↦ (origHistOfOrigTraj t η, (η t).2)) :=
      ProbabilityTheory.compProd_map_condDistrib
        (measurable_origHistOfOrigTraj t).aemeasurable
        (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
    rw [← hcomp]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
    refine lintegral_congr_ae ?_
    filter_upwards [hraw_ae t] with h hh
    simp [piOrigLim, hh]
  let piAugLim : AugPolicy n m ocp.inputSet := piOrigLim.toAugPolicy
  have hlaw_eq : ((augTrajLaw ocp s₀ piAugLim).toMeasure).map augToOrigTraj = nuLim.toMeasure := by
    rw [augTrajLaw_map_augToOrigTraj_of_toAugPolicy ocp s₀ piOrigLim]
    exact origTrajLaw_eq_of_condDistrib_eq ocp s₀.x piOrigLim nuLim.toMeasure
      h0_fst hstep_lim hpol_eq
  have hrisk_lim : augRisk ocp s₀ piAugLim ≤ ocp.eps + eta₀ := by
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_lim
      (isOpen_origViolationEvent ocp)
    have henn_le : augRiskENN ocp s₀ piAugLim ≤
        Filter.liminf (fun k ↦ augRiskENN ocp s₀ (π (φ k))) atTop := by
      rw [augRiskENN_eq_map_augToOrigTraj ocp s₀ piAugLim, hlaw_eq]
      simp_rw [augRiskENN_eq_map_augToOrigTraj ocp s₀ (π (φ _))]
      by_cases hxi0 : s₀.xi = true
      · simp only [hxi0, ↓reduceIte]
        by_cases hpsi0 : s₀.psi = true
        · simp only [hpsi0, ↓reduceIte]
          dsimp only [ν] at hopen ⊢
          let u : ℕ → ℝ≥0∞ := fun k ↦
            ((augTrajLaw ocp s₀ (π (φ k))).toMeasure.map augToOrigTraj) (origViolationEvent ocp)
          have h1_le_lim : (1 : ℝ≥0∞) ≤ Filter.liminf (fun k ↦ (1 : ℝ≥0∞) + u k) atTop :=
            le_sSup (Eventually.of_forall fun _ ↦ show (1 : ℝ≥0∞) ≤ 1 + u _ from le_self_add)
          have h1le : (1 : ℝ≥0∞) + Filter.liminf u atTop ≤
              Filter.liminf (fun k ↦ (1 : ℝ≥0∞) + u k) atTop :=
            (ENNReal.le_sub_iff_add_le_left ENNReal.one_ne_top h1_le_lim).mp (sSup_le fun b hb ↦
              (ENNReal.le_sub_iff_add_le_left ENNReal.one_ne_top h1_le_lim).mpr
                (le_sSup (Eventually.mono hb fun _ h ↦
                  show (1 : ℝ≥0∞) + b ≤ 1 + u _ from add_le_add_right h 1)))
          exact (add_le_add_right hopen 1).trans h1le
        · have hpsiF : s₀.psi = false := Bool.eq_false_iff.mpr hpsi0
          simp only [hpsiF, Bool.false_eq_true, ↓reduceIte, zero_add]; exact hopen
      · have hxiF : s₀.xi = false := Bool.eq_false_iff.mpr hxi0; simp [hxiF]
    have hrhs_lim : Tendsto (fun k ↦ ocp.eps + eta (φ k)) atTop (𝓝 (ocp.eps + eta₀)) :=
      tendsto_const_nhds.add (hlim.comp hφ_mono.tendsto_atTop)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop,
        augRiskENN ocp s₀ (π (φ k)) ≤ ENNReal.ofReal (ocp.eps + eta₀ + ε) := by
      filter_upwards [hrhs_lim.eventually_le_const (lt_add_of_pos_right _ hε)] with k hk
      rw [← ENNReal.ofReal_toReal (augRiskENN_ne_top ocp s₀ (π (φ k))), ← augRisk_def]
      exact ENNReal.ofReal_le_ofReal ((hπ_risk (φ k)).trans hk)
    have hlim_le : Filter.liminf (fun k ↦ augRiskENN ocp s₀ (π (φ k))) atTop ≤
        ENNReal.ofReal (ocp.eps + eta₀ + ε) :=
      sSup_le fun b hb ↦ by obtain ⟨k, hbk, hka⟩ := (hb.and hev).exists; exact hbk.trans hka
    have hpos : 0 ≤ ocp.eps + eta₀ + ε := by
      obtain ⟨k, hk⟩ := (hrhs_lim.eventually_le_const (lt_add_of_pos_right _ hε)).exists
      linarith [augRisk_nonneg ocp s₀ (π (φ k)), hπ_risk (φ k)]
    rw [augRisk_def]; exact ENNReal.toReal_le_of_le_ofReal hpos (henn_le.trans hlim_le)
  have hcost_lim : augCostₑ ocp s₀ piAugLim ≤ y := by
    have hr_nn : 0 ≤ r := EReal.toReal_nonneg hy_nonneg
    rw [augCostₑ_eq_lintegral_map_augToOrigTraj ocp s₀ piAugLim, hlaw_eq, ← hr_eq,
      ← max_eq_left hr_nn, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
    let term : ℕ → OrigTraj n m → ℝ := fun t η ↦
      (ocp.gamma ^ t * s₀.phi.1) * ocp.stageCost (η t).1 (η t).2
    have hterm_nn : ∀ t η, 0 ≤ term t η := fun t η ↦
      mul_nonneg (mul_nonneg (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) t) s₀.phi.2.1)
        (IsDiscountedRiskOCP.stageCost_nonneg _ _)
    have hterm_cont : ∀ t, Continuous (term t) := fun t ↦
      continuous_const.mul ((IsContinuousOCP.continuous_stageCost (ocp := ocp)).comp
        ((continuous_fst.comp (continuous_apply t)).prodMk
          (continuous_snd.comp (continuous_apply t))))
    have hpartial : ∀ N M : ℕ,
        ∫⁻ η, ENNReal.ofReal (min (M : ℝ) (∑ t ∈ Finset.range N, term t η)) ∂nuLim.toMeasure ≤
          ENNReal.ofReal r := by
      intro N M
      have hnn : ∀ η, 0 ≤ min (M : ℝ) (∑ t ∈ Finset.range N, term t η) := fun η ↦
        le_min (Nat.cast_nonneg M) (Finset.sum_nonneg fun t _ ↦ hterm_nn t η)
      let fNM : OrigTraj n m →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun η ↦ min (M : ℝ) (∑ t ∈ Finset.range N, term t η),
            continuous_const.min (by fun_prop)⟩
          (M : ℝ) fun η z ↦ by
            dsimp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq, abs_le]
            constructor <;>
              linarith [hnn η, hnn z, min_le_left (M : ℝ) (∑ t ∈ Finset.range N, term t η),
                min_le_left (M : ℝ) (∑ t ∈ Finset.range N, term t z)]
      have hf_nn : ∀ η, 0 ≤ fNM η := hnn
      have hseq_int : ∀ k : ℕ, ∫ η, fNM η ∂(ν (φ k)) ≤ r + 1 / ((φ k : ℝ) + 1) := by
        intro k
        have h1 : ENNReal.ofReal (∫ η, fNM η ∂(ν (φ k))) ≤
            ∫⁻ η, ∑' t : ℕ, ENNReal.ofReal (term t η) ∂(ν (φ k)).toMeasure := by
          rw [ofReal_integral_eq_lintegral_ofReal (fNM.integrable _) (ae_of_all _ hf_nn)]
          refine lintegral_mono fun η ↦ ?_
          have hle1 : fNM η ≤ ∑ t ∈ Finset.range N, term t η := min_le_right _ _
          refine (ENNReal.ofReal_le_ofReal hle1).trans ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hterm_nn t η]
          exact sum_le_tsum (Finset.range N)
        have h2 : ((ENNReal.ofReal (∫ η, fNM η ∂(ν (φ k))) : ℝ≥0∞) : EReal) ≤
            ((r + 1 / ((φ k : ℝ) + 1) : ℝ) : EReal) := by
          have hc := hπ_cost (φ k)
          rw [augCostₑ_eq_lintegral_map_augToOrigTraj ocp s₀ (π (φ k))] at hc
          exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1).trans hc
        rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (integral_nonneg hf_nn)] at h2
        exact EReal.coe_le_coe_iff.mp h2
      have hlim_rhs : Tendsto (fun k ↦ r + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 r) := by
        have h1 : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h1)
      have hlim_lhs := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) fNM
      have hint_le : ∫ η, fNM η ∂nuLim ≤ r := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hseq_int
      have hfnm_apply : ∀ η, fNM η = min (M : ℝ) (∑ t ∈ Finset.range N, term t η) := fun _ ↦ rfl
      simp_rw [← hfnm_apply]
      rw [← ofReal_integral_eq_lintegral_ofReal (fNM.integrable _) (ae_of_all _ hf_nn)]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hsum_N : ∀ N : ℕ,
        ∫⁻ η, ENNReal.ofReal (∑ t ∈ Finset.range N, term t η) ∂nuLim.toMeasure ≤
          ENNReal.ofReal r := by
      intro N
      have hmono : Monotone (fun M : ℕ ↦ fun η : OrigTraj n m ↦
          ENNReal.ofReal (min (M : ℝ) (∑ t ∈ Finset.range N, term t η))) := fun _ _ hM η ↦
        ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hM))
      have hsup : (fun η : OrigTraj n m ↦ ENNReal.ofReal (∑ t ∈ Finset.range N, term t η)) =
          fun η ↦ ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (∑ t ∈ Finset.range N, term t η)) := by
        funext η
        refine le_antisymm ?_ (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
        obtain ⟨M, hM⟩ := exists_nat_ge (∑ t ∈ Finset.range N, term t η)
        exact (ENNReal.ofReal_le_ofReal (le_min hM le_rfl)).trans
          (le_iSup (fun M : ℕ ↦ ENNReal.ofReal (min (M : ℝ) (∑ t ∈ Finset.range N, term t η))) M)
      simp_rw [hsup]
      rw [lintegral_iSup (fun M ↦ by fun_prop) hmono]
      exact iSup_le fun M ↦ hpartial N M
    have htsum_eq : (fun η : OrigTraj n m ↦ ∑' t : ℕ, ENNReal.ofReal (term t η)) =
        fun η ↦ ⨆ N : ℕ, ENNReal.ofReal (∑ t ∈ Finset.range N, term t η) := by
      funext η
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_congr fun N ↦ (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hterm_nn t η).symm
    have hmono_N : Monotone (fun N : ℕ ↦ fun η : OrigTraj n m ↦
        ENNReal.ofReal (∑ t ∈ Finset.range N, term t η)) := fun _ _ hN η ↦
      ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun t _ _ ↦ hterm_nn t η)
    have htsum_int : ∫⁻ η, ∑' t : ℕ, ENNReal.ofReal (term t η) ∂nuLim.toMeasure =
        ∫⁻ η, ⨆ N : ℕ, ENNReal.ofReal (∑ t ∈ Finset.range N, term t η) ∂nuLim.toMeasure :=
      lintegral_congr fun η ↦ congrFun htsum_eq η
    rw [htsum_int, lintegral_iSup (fun N ↦ by fun_prop) hmono_N]
    exact iSup_le hsum_N
  rw [Set.mem_preimage, Set.mem_Iic, perturbFnₑ_apply]
  exact (iInf₂_le piAugLim hrisk_lim).trans hcost_lim

end LscProof
end LowerSemicontinuity

/-! ### 4. Strong Duality via Fenchel–Moreau and Perturbation Domain Note -/

section StrongDuality
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

private lemma ereal_zero_sub_coe_sub (r : ℝ) {c : EReal} (hc : 0 ≤ c) :
    (0 : EReal) - (((-r : ℝ) : EReal) - c) = c + (r : EReal) := by
  rcases eq_top_or_lt_top c with rfl | hc_top
  · simp
  have hc_ne_bot : c ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by norm_num) hc)
  let x := c.toReal
  have hx : (x : EReal) = c := EReal.coe_toReal hc_top.ne hc_ne_bot
  rw [← hx, ← EReal.coe_sub, ← EReal.coe_zero, ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.coe_eq_coe_iff.mpr (by ring)

private lemma ereal_le_of_forall_le_coe {x y : EReal}
    (h : ∀ b : ℝ, y ≤ (b : EReal) → x ≤ (b : EReal)) : x ≤ y := by
  rcases eq_top_or_lt_top y with rfl | hy_top
  · exact le_top
  rcases eq_bot_or_bot_lt y with rfl | hy_bot
  · rcases eq_bot_or_bot_lt x with rfl | hx_bot
    · exact le_rfl
    rcases eq_top_or_lt_top x with rfl | hx_top
    · have h0 := h 0 bot_le; simp at h0
    · let r := x.toReal
      have hr : (r : EReal) = x := EReal.coe_toReal hx_top.ne hx_bot.ne'
      have h1 := h (r - 1) bot_le
      rw [← hr, EReal.coe_le_coe_iff] at h1
      linarith
  · let r := y.toReal
    have hr : (r : EReal) = y := EReal.coe_toReal hy_top.ne hy_bot.ne'
    have h1 := h r (by rw [hr])
    rwa [hr] at h1

private lemma ereal_eq_of_forall_le_coe {x y : EReal}
    (h : ∀ b : ℝ, x ≤ (b : EReal) ↔ y ≤ (b : EReal)) : x = y :=
  le_antisymm (ereal_le_of_forall_le_coe fun b hb ↦ (h b).mpr hb)
    (ereal_le_of_forall_le_coe fun b hb ↦ (h b).mp hb)

private lemma ereal_coe_sub_iInf {ι : Type*} (a : ℝ) (f : ι → EReal) :
    (a : EReal) - (⨅ i, f i) = ⨆ i, ((a : EReal) - f i) := by
  refine ereal_eq_of_forall_le_coe fun b : ℝ ↦ ?_
  rw [EReal.coe_sub_le_comm, le_iInf_iff, iSup_le_iff]
  exact forall_congr' fun i ↦ EReal.coe_sub_le_comm

private lemma ereal_zero_sub_iSup {ι : Type*} (f : ι → EReal) :
    (0 : EReal) - (⨆ i, f i) = ⨅ i, ((0 : EReal) - f i) := by
  simp_rw [zero_sub]; exact OrderIso.map_iSup EReal.negOrderIso f

/-- Relation between the Fenchel conjugate of the perturbation function at $-\lambda$ ($\lambda \ge
0$) and the extended-real dual function $D_{s_0}(\lambda)$. -/
theorem fenchelConjugate_perturbFnₑ_neg (s₀ : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : EReal) - TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) (-lam) =
      dualFnₑ ocp s₀ lam := by
  rw [TauCeti.fenchelConjugate_apply]
  have hterm : ∀ eta : ℝ,
      ((innerₗ ℝ eta (-lam) : ℝ) : EReal) - perturbFnₑ ocp s₀ eta =
        ⨆ (π : AugPolicy n m ocp.inputSet) (_ : augRisk ocp s₀ π ≤ ocp.eps + eta),
          ((((-lam) * eta : ℝ) : EReal) - augCostₑ ocp s₀ π) := by
    intro eta
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, perturbFnₑ_apply, ereal_coe_sub_iInf]
    refine iSup_congr fun π ↦ ?_
    by_cases hπ : augRisk ocp s₀ π ≤ ocp.eps + eta <;> simp [hπ]
  simp_rw [hterm]
  rw [iSup_comm]
  have hpi : ∀ π : AugPolicy n m ocp.inputSet,
      (⨆ (eta : ℝ) (_ : augRisk ocp s₀ π ≤ ocp.eps + eta),
        ((((-lam) * eta : ℝ) : EReal) - augCostₑ ocp s₀ π)) =
        (((-(lam * (augRisk ocp s₀ π - ocp.eps)) : ℝ) : EReal) - augCostₑ ocp s₀ π) := by
    intro π
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun eta heta ↦
        EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (by nlinarith)) le_rfl
    · refine (le_iSup₂ (augRisk ocp s₀ π - ocp.eps) (by linarith)).trans_eq' ?_
      congr 2; ring
  simp_rw [hpi]
  rw [ereal_zero_sub_iSup, dualFnₑ_apply]
  refine iInf_congr fun π ↦ ?_
  rw [ereal_zero_sub_coe_sub _ (augCostₑ_nonneg ocp s₀ π), lagrangianₑ_apply]

/-- **Strong duality (`\label{prop:strong_duality}`, `\eqref{cc_ocp_dual}`)**: for every augmented
initial state $s_0 \in \mathcal{S}$ and every risk level $\varepsilon \in [0, 1)$,
$D^\star(s_0) = V^\star(s_0)$. -/
theorem strong_dualityₑ [IsContinuousOCP ocp] (s₀ : AugState n) :
    dualValₑ ocp s₀ = augValₑ ocp s₀ := by
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_perturbFnₑ ocp s₀) (lowerSemicontinuous_perturbFnₑ ocp s₀)
    (perturbFnₑ_ne_bot ocp s₀)
  have h0 : TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀)) 0 = augValₑ ocp s₀ := by
    rw [hfm, perturbFnₑ_zero]
  rw [← h0, TauCeti.fenchelConjugate_apply, dualValₑ_apply]
  simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero]
  by_cases hex : ∃ π₀ : AugPolicy n m ocp.inputSet, augCostₑ ocp s₀ π₀ < ⊤
  · obtain ⟨π₀, hπ₀⟩ := hex
    have hπ₀_ne_bot : augCostₑ ocp s₀ π₀ ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) (augCostₑ_nonneg ocp s₀ π₀))
    let c₀ := (augCostₑ ocp s₀ π₀).toReal
    have hc₀ : (c₀ : EReal) = augCostₑ ocp s₀ π₀ := EReal.coe_toReal hπ₀.ne hπ₀_ne_bot
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun lam hlam ↦ ?_
      rw [← fenchelConjugate_perturbFnₑ_neg ocp s₀ hlam]
      exact le_iSup (fun y : ℝ ↦ (0 : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) y) (-lam)
    · refine iSup_le fun y ↦ ?_
      by_cases hy : y ≤ 0
      · have hlam : 0 ≤ -y := neg_nonneg.mpr hy
        have hy_eq : -(-y) = y := neg_neg y
        rw [← hy_eq, fenchelConjugate_perturbFnₑ_neg ocp s₀ hlam]
        exact (le_iSup (fun _ : 0 ≤ -y ↦ dualFnₑ ocp s₀ (-y)) hlam).trans
          (le_iSup (fun lam : ℝ ↦ ⨆ (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam) (-y))
      · push Not at hy
        have hfc_top : TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) y = ⊤ := by
          rw [TauCeti.fenchelConjugate_apply]
          let S := ⨆ x : ℝ, ((innerₗ ℝ x y : ℝ) : EReal) - perturbFnₑ ocp s₀ x
          have hall_lt : ∀ b : ℝ, (b : EReal) < S := by
            intro b
            let eta := max 2 ((b + c₀ + 2) / y)
            have heta2 : 2 ≤ eta := le_max_left _ _
            have hrisk : augRisk ocp s₀ π₀ ≤ ocp.eps + eta := by
              have hr2 := augRisk_le_two ocp s₀ π₀
              have heps := IsDiscountedRiskOCP.eps_nonneg (ocp := ocp)
              linarith
            have hp_le : perturbFnₑ ocp s₀ eta ≤ (c₀ : EReal) := by
              rw [perturbFnₑ_apply, hc₀]; exact iInf₂_le π₀ hrisk
            have hsub : ((y * eta - c₀ : ℝ) : EReal) ≤
                ((innerₗ ℝ eta y : ℝ) : EReal) - perturbFnₑ ocp s₀ eta := by
              rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, EReal.coe_sub]
              exact EReal.sub_le_sub le_rfl hp_le
            have hb_lt : (b : EReal) < ((y * eta - c₀ : ℝ) : EReal) := by
              refine EReal.coe_lt_coe_iff.mpr ?_
              have heta_ge : (b + c₀ + 2) / y ≤ eta := le_max_right _ _
              linarith [(div_le_iff₀ hy).mp heta_ge]
            exact hb_lt.trans_le (hsub.trans
              (le_iSup (fun x : ℝ ↦ ((innerₗ ℝ x y : ℝ) : EReal) - perturbFnₑ ocp s₀ x) eta))
          rcases eq_top_or_lt_top S with htop | hlt
          · exact htop
          · rcases eq_bot_or_bot_lt S with hbot | hgt
            · have h0 := hall_lt 0; rw [hbot] at h0; exact False.elim (not_lt_bot h0)
            · have hv := EReal.coe_toReal hlt.ne hgt.ne'
              have hv_lt := hall_lt S.toReal; rw [hv] at hv_lt; exact False.elim (lt_irrefl _ hv_lt)
        rw [hfc_top]; simp
  · push Not at hex
    have hall_top : ∀ π : AugPolicy n m ocp.inputSet, augCostₑ ocp s₀ π = ⊤ :=
      fun π ↦ top_le_iff.mp (hex π)
    have hp_top : ∀ eta : ℝ, perturbFnₑ ocp s₀ eta = ⊤ := fun eta ↦ by
      rw [perturbFnₑ_apply, eq_top_iff]; exact le_iInf₂ fun π _ ↦ (hall_top π).ge
    have hdual_top : (⨆ (lam : ℝ) (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam) = ⊤ := by
      rw [eq_top_iff]
      refine le_trans ?_
        ((le_iSup (fun _ : (0 : ℝ) ≤ 0 ↦ dualFnₑ ocp s₀ 0) le_rfl).trans
          (le_iSup (fun lam : ℝ ↦ ⨆ (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam) (0 : ℝ)))
      rw [dualFnₑ_apply]
      exact le_iInf fun π ↦ by rw [lagrangianₑ_apply, hall_top π]; simp
    have hrhs_top : (⨆ y : ℝ, (0 : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) y) = ⊤ := by
      rw [eq_top_iff]
      refine (le_iSup (fun y : ℝ ↦ (0 : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) y) 0).trans' ?_
      have hfc_bot : TauCeti.fenchelConjugate (innerₗ ℝ) (perturbFnₑ ocp s₀) 0 = ⊥ := by
        rw [TauCeti.fenchelConjugate_apply, eq_bot_iff]
        exact iSup_le fun eta ↦ by rw [hp_top eta]; simp
      rw [hfc_bot]; simp
    rw [hdual_top, hrhs_top]

/-- **Perturbation domain boundary witness (`root.tex:277` at $\varepsilon = 0$)**: when
$\varepsilon = 0$ and $s_0 \in \mathcal{S}_{\mathrm{feas}}$, Slater's condition holds ($\exists \eta
> 0, P_{s_0}(\eta) < \top$), yet $P_{s_0}(\eta) = \top$ for every $\eta < 0$, so $0$ lies on the
boundary rather than in the interior of $\{ \eta \in \mathbb{R} \mid P_{s_0}(\eta) < \top \}$. -/
theorem slater_holds_at_eps_zero [IsBoundedStageCost ocp] (heps : ocp.eps = 0)
    {s₀ : AugState n} (hs₀ : s₀ ∈ augFeasibleSet ocp) :
    (∃ eta > 0, perturbFnₑ ocp s₀ eta < ⊤) ∧
      0 ∉ interior {eta : ℝ | perturbFnₑ ocp s₀ eta < ⊤} := by
  refine ⟨⟨1, zero_lt_one, perturbFnₑ_lt_top_of_nonneg ocp hs₀ zero_le_one⟩, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rintro ⟨δ, hδ, hball⟩
  have hmem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hlt : perturbFnₑ ocp s₀ (-(δ / 2)) < ⊤ := hball hmem
  have heq : perturbFnₑ ocp s₀ (-(δ / 2)) = ⊤ :=
    perturbFnₑ_eq_top_of_lt_neg_eps ocp (by rw [heps, neg_zero]; linarith [half_pos hδ])
  rw [heq] at hlt; exact lt_irrefl _ hlt

end StrongDuality
end Papers.arxiv_2608_01151
