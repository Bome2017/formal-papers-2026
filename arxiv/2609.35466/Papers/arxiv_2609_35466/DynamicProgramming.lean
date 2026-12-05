module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.BellmanAndOccupancy

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Dynamic Programming Principle for Entropy-Regularized MDPs

Complete proof of Theorem 4 connecting the infinite-horizon
Ionescu–Tulcea trajectory value function (`extValueFn`, `extExpectedValue`, `optExtExpectedValue`,
`valueFn`, `expectedValue`) to the bounded-entropy policy Bellman equation and optimal
Boltzmann–Gibbs
policy `optPolicy`:

* Trajectory coordinate marginal `(mdpTrajMeasure mdp π s).map (fun ω ↦ ω n) =
  (iterStateKernel mdp π n s) ⊗ₘ π`.
* `HasBoundedActionEntropy π` ($\mathrm{H}(\pi(\cdot \mid \cdot)) \in B_b(S)$), policy evaluation
  Bellman contraction `policyBellmanOp`, and unique fixed point `valueFnBorelMap` matching
  `extValueFn` and `valueFn`.
* Universal lower bound `(optBellmanValue mdp s : EReal) ≤ extValueFn mdp π s` for every Markov
  policy $\pi$, `HasBoundedActionEntropy (optPolicy mdp)`, and full trajectory optimality of
  `optPolicy mdp`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Trajectory coordinate marginals and discounted series (`eq:value_function`) -/

/-- Marginal distribution of the trajectory coordinate $\omega_n = (s_n, a_n)$ under
`mdpTrajMeasure`: $(s_n, a_n) \sim P_\pi^n(\cdot \mid s) \otimes \pi$. -/
theorem mdpTrajMeasure_map_eval {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (s : S) (n : ℕ) :
    (mdpTrajMeasure mdp π s).map (fun ω ↦ ω n) = (iterStateKernel mdp π n s) ⊗ₘ π := by
  let κ : (k : ℕ) → Kernel (Π _ : Finset.Iic k, S × ActionSpace M) (S × ActionSpace M) :=
    fun k ↦ (stateActionKernel mdp π).comap
      (fun h : Π _ : Finset.Iic k, S × ActionSpace M ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
  rw [mdpTrajMeasure_def]
  change (Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M) (Measure.dirac s ⊗ₘ π) κ).map
      (fun ω ↦ ω n) = (iterStateKernel mdp π n s) ⊗ₘ π
  induction n with
  | zero =>
      have heval : (fun ω : ℕ → S × ActionSpace M ↦ ω 0) =
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)) ∘
            Preorder.frestrictLe 0 := by
        funext ω
        change ω 0 = (Preorder.frestrictLe 0 ω) default
        have hdef : (default : Finset.Iic 0) = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
          Subsingleton.elim _ _
        rw [hdef, Preorder.frestrictLe_apply]
      rw [heval]
      have hmap0 :
          (Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M) (Measure.dirac s ⊗ₘ π) κ).map
              ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)) ∘
                Preorder.frestrictLe 0) =
            ((Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M) (Measure.dirac s ⊗ₘ π) κ).map
              (Preorder.frestrictLe 0)).map
              (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)) :=
        (Measure.map_map (MeasurableEquiv.measurable _) (Preorder.measurable_frestrictLe 0)).symm
      rw [hmap0]
      rw [Kernel.trajMeasure]
      change ((Kernel.traj (X := fun _ ↦ S × ActionSpace M) κ 0 ∘ₘ
          (Measure.dirac s ⊗ₘ π).map (MeasurableEquiv.piUnique
            (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)).symm).map
          (Preorder.frestrictLe 0)).map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)) =
        (iterStateKernel mdp π 0 s) ⊗ₘ π
      rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.symm _).measurable]
      have hid :
          ((MeasurableEquiv.piUnique
                (fun _ : Finset.Iic 0 ↦ S × ActionSpace M) :
              (Finset.Iic 0 → S × ActionSpace M) → S × ActionSpace M) ∘
            (MeasurableEquiv.piUnique
              (fun _ : Finset.Iic 0 ↦ S × ActionSpace M)).symm) = id :=
        funext fun _ ↦ (MeasurableEquiv.piUnique _).apply_symm_apply _
      rw [hid, Measure.map_id, iterStateKernel_zero, Kernel.id_apply]
  | succ n ih =>
      have hstep := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ ↦ S × ActionSpace M) (μ₀ := Measure.dirac s ⊗ₘ π) (κ := κ) (a := n)
      have hsnd := congrArg Measure.snd hstep
      rw [Measure.snd_compProd,
        Measure.snd_map_prodMk (Preorder.measurable_frestrictLe n) (measurable_pi_apply (n + 1))]
        at hsnd
      rw [← hsnd]
      have hcomap : κ n ∘ₘ
          (Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M)
            (Measure.dirac s ⊗ₘ π) κ).map (Preorder.frestrictLe n) =
          stateActionKernel mdp π ∘ₘ
            (Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M)
              (Measure.dirac s ⊗ₘ π) κ).map (fun ω ↦ ω n) := by
        ext B hB
        rw [Measure.bind_apply hB (Kernel.aemeasurable _),
          Measure.bind_apply hB (Kernel.aemeasurable _),
          lintegral_map (Kernel.measurable_coe _ hB) (Preorder.measurable_frestrictLe n),
          lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
        rfl
      rw [hcomap, ih, stateActionKernel_def, Measure.compProd_eq_comp_prod,
        Measure.compProd_eq_comp_prod, Measure.comp_assoc]
      rw [Kernel.comp_assoc, ← Measure.comp_assoc (κ := mdp.P ∘ₖ (Kernel.id ×ₖ π))
        (η := Kernel.id ×ₖ π), ← stateKernel_def, iterStateKernel_succ, Kernel.comp_apply]

theorem lintegral_mdpTrajMeasure_tsum {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
        ∂mdpTrajMeasure mdp π s) =
      ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) *
        ∫⁻ s', ((∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M))
          ∂(iterStateKernel mdp π n s) := by
  have hkl_meas : Measurable fun s' : S ↦ klDiv (π s') (actionLebesgue M) :=
    Kernel.measurable_klDiv π (Kernel.const S (actionLebesgue M))
  have hstep_meas : Measurable fun sa : S × ActionSpace M ↦
      ENNReal.ofReal (mdp.cost sa + ‖mdp.cost‖) +
        ENNReal.ofReal mdp.tau * klDiv (π sa.1) (actionLebesgue M) :=
    (ENNReal.measurable_ofReal.comp ((mdp.cost.measurable).add measurable_const)).add
      ((hkl_meas.comp measurable_fst).const_mul _)
  have htraj_eq : (fun n ω ↦ ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n) =
      fun n ω ↦ ENNReal.ofReal (mdp.discount ^ n) *
        (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
          ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M)) := by
    ext n ω; rw [trajShiftedStepCost_def]
  have hlint :
      (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
          ∂mdpTrajMeasure mdp π s) =
        ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (mdp.discount ^ n) *
          (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
            ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M))
            ∂mdpTrajMeasure mdp π s := by
    rw [show (fun ω ↦ ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n) =
        fun ω ↦ ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) *
          (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
            ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M)) from
      funext fun ω ↦ tsum_congr fun n ↦ congrFun (congrFun htraj_eq n) ω]
    exact lintegral_tsum fun n ↦
      ((hstep_meas.comp (measurable_pi_apply n)).const_mul _).aemeasurable
  rw [hlint]
  refine tsum_congr fun n ↦ ?_
  have hcm :
      (∫⁻ ω : ℕ → S × ActionSpace M,
          ENNReal.ofReal (mdp.discount ^ n) *
            (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
              ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M))
            ∂mdpTrajMeasure mdp π s) =
        ENNReal.ofReal (mdp.discount ^ n) *
          ∫⁻ ω : ℕ → S × ActionSpace M,
            (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
              ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M))
              ∂mdpTrajMeasure mdp π s :=
    lintegral_const_mul (ENNReal.ofReal (mdp.discount ^ n))
      (hstep_meas.comp (measurable_pi_apply n))
  rw [hcm]
  congr 1
  have hmap := mdpTrajMeasure_map_eval mdp π s n
  calc ∫⁻ ω, (ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
          ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M))
          ∂mdpTrajMeasure mdp π s
      = ∫⁻ sa, (ENNReal.ofReal (mdp.cost sa + ‖mdp.cost‖) +
          ENNReal.ofReal mdp.tau * klDiv (π sa.1) (actionLebesgue M))
          ∂(mdpTrajMeasure mdp π s).map (fun ω ↦ ω n) :=
        (lintegral_map hstep_meas (measurable_pi_apply n)).symm
    _ = ∫⁻ sa, (ENNReal.ofReal (mdp.cost sa + ‖mdp.cost‖) +
          ENNReal.ofReal mdp.tau * klDiv (π sa.1) (actionLebesgue M))
          ∂((iterStateKernel mdp π n s) ⊗ₘ π) := by rw [hmap]
    _ = ∫⁻ s', ∫⁻ a, (ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M)) ∂(π s')
          ∂(iterStateKernel mdp π n s) := Measure.lintegral_compProd hstep_meas
    _ = ∫⁻ s', ((∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M))
          ∂(iterStateKernel mdp π n s) := by
        refine lintegral_congr fun s' ↦ ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-! ### Bounded action entropy and policy evaluation Bellman operator -/

/-- Bounded statewise entropy predicate $\mathrm{H}(\pi(\cdot \mid \cdot)) \in B_b(S)$, guarding
against infinite
$\mathrm{KL}(\pi(\cdot \mid s) \mid \Lambda)$. -/
def HasBoundedActionEntropy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (π : Kernel S (ActionSpace M)) : Prop :=
  (∀ s : S, klDiv (π s) (actionLebesgue M) ≠ ∞) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : S, |actionEntropy (π s)| ≤ C

theorem hasBoundedActionEntropy_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    {π : Kernel S (ActionSpace M)} :
    HasBoundedActionEntropy π ↔
      (∀ s : S, klDiv (π s) (actionLebesgue M) ≠ ∞) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s : S, |actionEntropy (π s)| ≤ C := by rfl

/-- Bounded Borel map $s \mapsto \mathrm{H}(\pi(\cdot \mid s))$ constructed from
`HasBoundedActionEntropy π` via measurability of kernel relative entropy. -/
def actionEntropyBorelMap {S : Type*} [MeasurableSpace S] {M : ℕ}
    (π : Kernel S (ActionSpace M)) [IsFiniteKernel π]
    (hπ : HasBoundedActionEntropy π) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (fun s ↦ actionEntropy (π s))
    (by
      have heq : (fun s ↦ actionEntropy (π s)) =
          fun s ↦ -(klDiv (π s) (actionLebesgue M)).toReal := by
        ext s; exact actionEntropy_def (π s)
      rw [heq]
      exact (Kernel.measurable_klDiv π (Kernel.const S (actionLebesgue M))).ennreal_toReal.neg)
    ⟨hπ.2.choose, hπ.2.choose_spec.1, fun s ↦ by
      simpa [Real.norm_eq_abs] using hπ.2.choose_spec.2 s⟩

@[simp]
theorem actionEntropyBorelMap_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (π : Kernel S (ActionSpace M)) [IsFiniteKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    actionEntropyBorelMap π hπ s = actionEntropy (π s) :=
  BoundedBorelMap.ofFunction_apply _ _ _ s

/-- Equivalence between `HasBoundedActionEntropy π` and existence of $H \in B_b(S)$ representing
the extended-real entropy `extActionEntropy (π s)` everywhere. -/
theorem hasBoundedActionEntropy_iff_exists_boundedBorelMap {S : Type*} [MeasurableSpace S]
    {M : ℕ} (π : Kernel S (ActionSpace M)) [IsFiniteKernel π] :
    HasBoundedActionEntropy π ↔
      ∃ H : BoundedBorelMap S ℝ, ∀ s : S, extActionEntropy (π s) = (H s : EReal) := by
  refine ⟨fun hπ ↦ ⟨actionEntropyBorelMap π hπ, fun s ↦ ?_⟩, ?_⟩
  · rw [actionEntropyBorelMap_apply]
    exact extActionEntropy_eq_coe (hπ.1 s)
  rintro ⟨H, hH⟩
  refine ⟨fun s ↦ ?_, ‖H‖, norm_nonneg H, fun s ↦ ?_⟩
  · intro htop
    have hs := hH s
    rw [extActionEntropy_def, htop] at hs
    exact EReal.coe_ne_bot (H s) hs.symm
  · have htop : klDiv (π s) (actionLebesgue M) ≠ ∞ := by
      intro ht
      have hs := hH s
      rw [extActionEntropy_def, ht] at hs
      exact EReal.coe_ne_bot (H s) hs.symm
    have heq : actionEntropy (π s) = H s :=
      EReal.coe_injective ((extActionEntropy_eq_coe htop).symm.trans (hH s))
    simpa [heq, Real.norm_eq_abs] using H.norm_coe_le_norm s

/-- Policy-evaluation Bellman operator
$(\mathcal{B}_\tau^\pi V)(s) = \int_A Q_V(s, a) \pi(da \mid s) - \tau \mathrm{H}(\pi(\cdot \mid s))$
on $B_b(S)$ under `HasBoundedActionEntropy π`. -/
def policyBellmanOp {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (hπ : HasBoundedActionEntropy π)
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (fun s ↦ ∫ a, bellmanQMap mdp V (s, a) ∂(π s))
    ((bellmanQMap mdp V).measurable.stronglyMeasurable.integral_kernel_prod_right'.measurable)
    ⟨‖bellmanQMap mdp V‖, norm_nonneg _, fun s ↦ by
      simpa [mul_one] using norm_integral_le_of_norm_le_const (μ := π s) (C := ‖bellmanQMap mdp V‖)
        (Eventually.of_forall fun a ↦ (bellmanQMap mdp V).norm_coe_le_norm (s, a))⟩ -
    mdp.tau • actionEntropyBorelMap π hπ

@[simp]
theorem policyBellmanOp_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (hπ : HasBoundedActionEntropy π)
    (V : BoundedBorelMap S ℝ) (s : S) :
    policyBellmanOp mdp π hπ V s =
      (∫ a, bellmanQMap mdp V (s, a) ∂(π s)) - mdp.tau * actionEntropy (π s) := by
  simp [policyBellmanOp, smul_eq_mul]

/-- `policyBellmanOp` is a $\gamma$-contraction on $B_b(S)$. -/
theorem contractingWith_policyBellmanOp {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) :
    ContractingWith (⟨mdp.discount, mdp.discount_pos.le⟩ : ℝ≥0) (policyBellmanOp mdp π hπ) := by
  refine ⟨by exact_mod_cast mdp.discount_lt_one, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedBorelMap.norm_le (mul_nonneg mdp.discount_pos.le (norm_nonneg _))).mpr fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, policyBellmanOp_apply, policyBellmanOp_apply,
    sub_sub_sub_cancel_right]
  have hi1 : Integrable (fun a ↦ bellmanQMap mdp V₁ (s, a)) (π s) :=
    ((bellmanQMap mdp V₁).compL (Prod.mk s)
      (measurable_const.prodMk measurable_id)).integrable (π s) |>.congr
      (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s) _
        (bellmanQMap mdp V₁) a)
  have hi2 : Integrable (fun a ↦ bellmanQMap mdp V₂ (s, a)) (π s) :=
    ((bellmanQMap mdp V₂).compL (Prod.mk s)
      (measurable_const.prodMk measurable_id)).integrable (π s) |>.congr
      (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s) _
        (bellmanQMap mdp V₂) a)
  rw [← integral_sub hi1 hi2]
  calc ‖∫ a, (bellmanQMap mdp V₁ (s, a) - bellmanQMap mdp V₂ (s, a)) ∂(π s)‖
      ≤ ‖bellmanQMap mdp V₁ - bellmanQMap mdp V₂‖ * (π s).real univ :=
        norm_integral_le_of_norm_le_const (μ := π s) (Eventually.of_forall fun a ↦
          (bellmanQMap mdp V₁ - bellmanQMap mdp V₂).norm_coe_le_norm (s, a))
    _ = ‖bellmanQMap mdp V₁ - bellmanQMap mdp V₂‖ := by simp
    _ ≤ mdp.discount * ‖V₁ - V₂‖ := norm_bellmanQMap_sub_le mdp V₁ V₂

/-- Expectation against `stateKernel mdp π s` unfolds to nested integration over $\pi(\cdot \mid s)$
and $P(\cdot \mid s, a)$. -/
theorem integral_stateKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (f : BoundedBorelMap S ℝ) (s : S) :
    ∫ s', f s' ∂(stateKernel mdp π s) = ∫ a, (∫ s', f s' ∂(mdp.P (s, a))) ∂(π s) := by
  rw [stateKernel_def, Kernel.integral_comp (f.integrable _)]
  have hprod : (Kernel.id ×ₖ π) s = (Measure.dirac s).prod (π s) := by
    rw [Kernel.prod_apply, Kernel.id_apply]
  rw [hprod]
  let gfn : S × ActionSpace M → ℝ := fun sa ↦ ∫ s', f s' ∂(mdp.P sa)
  let hg : BoundedBorelMap (S × ActionSpace M) ℝ :=
    BoundedBorelMap.ofFunction gfn
      (f.measurable.stronglyMeasurable.integral_kernel.measurable)
      ⟨‖f‖, norm_nonneg f, fun sa ↦ by
        simpa [gfn, mul_one] using norm_integral_le_of_norm_le_const (μ := mdp.P sa) (C := ‖f‖)
          (Eventually.of_forall fun s' ↦ f.norm_coe_le_norm s')⟩
  have heq1 : (fun x : S × ActionSpace M ↦ ∫ y : S, f y ∂mdp.P x) = hg :=
    funext fun sa ↦ (BoundedBorelMap.ofFunction_apply gfn _ _ sa).symm
  have heq2 : (fun a : ActionSpace M ↦ ∫ s' : S, f s' ∂mdp.P (s, a)) = fun a ↦ hg (s, a) :=
    funext fun a ↦ (BoundedBorelMap.ofFunction_apply gfn _ _ (s, a)).symm
  rw [heq1, heq2, integral_prod _ (hg.integrable _),
    integral_dirac' _ _ hg.measurable.stronglyMeasurable.integral_prod_right']

/-- Bounded Borel representation of `valueFn mdp π` when `HasBoundedActionEntropy π`. -/
def valueFnBorelMap {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (hπ : HasBoundedActionEntropy π) :
    BoundedBorelMap S ℝ :=
  (contractingWith_policyBellmanOp mdp π hπ).fixedPoint (policyBellmanOp mdp π hπ)

private lemma valueFnBorelMap_eq_tsum {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    valueFnBorelMap mdp π hπ s =
      ∑' n : ℕ, mdp.discount ^ n *
        ∫ s', ((∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s'))
          ∂(iterStateKernel mdp π n s) := by
  let V := valueFnBorelMap mdp π hπ
  have hfix : policyBellmanOp mdp π hπ V = V :=
    (contractingWith_policyBellmanOp mdp π hπ).fixedPoint_isFixedPt
  let r : BoundedBorelMap S ℝ :=
    BoundedBorelMap.ofFunction (fun s' ↦ ∫ a, mdp.cost (s', a) ∂(π s'))
      (mdp.cost.measurable.stronglyMeasurable.integral_kernel_prod_right'.measurable)
      ⟨‖mdp.cost‖, norm_nonneg _, fun s' ↦ by
        simpa [mul_one] using norm_integral_le_of_norm_le_const (μ := π s') (C := ‖mdp.cost‖)
          (Eventually.of_forall fun a ↦ mdp.cost.norm_coe_le_norm (s', a))⟩ -
      mdp.tau • actionEntropyBorelMap π hπ
  have hr_apply : ∀ s' : S,
      r s' = (∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s') := fun s' ↦ by
    simp [r, smul_eq_mul]
  have hstep : ∀ s' : S, V s' = r s' + mdp.discount * ∫ s'', V s'' ∂(stateKernel mdp π s') := by
    intro s'
    have hs' := congrArg (fun f : BoundedBorelMap S ℝ ↦ f s') hfix
    rw [policyBellmanOp_apply] at hs'
    have hcost_int : Integrable (fun a ↦ mdp.cost (s', a)) (π s') :=
      ((mdp.cost.compL (Prod.mk s')
        (measurable_const.prodMk measurable_id)).integrable (π s')).congr
        (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s') _ mdp.cost a)
    let hnfn : S × ActionSpace M → ℝ := fun sa ↦ ∫ s'', V s'' ∂(mdp.P sa)
    let hnext : BoundedBorelMap (S × ActionSpace M) ℝ :=
      BoundedBorelMap.ofFunction hnfn
        (V.measurable.stronglyMeasurable.integral_kernel.measurable)
        ⟨‖V‖, norm_nonneg V, fun sa ↦ by
          simpa [hnfn, mul_one] using norm_integral_le_of_norm_le_const (μ := mdp.P sa) (C := ‖V‖)
            (Eventually.of_forall fun s'' ↦ V.norm_coe_le_norm s'')⟩
    have hnext_int : Integrable (fun a ↦ mdp.discount * hnext (s', a)) (π s') := by
      have hi : Integrable (fun a ↦ hnext (s', a)) (π s') :=
        ((hnext.compL (Prod.mk s')
          (measurable_const.prodMk measurable_id)).integrable (π s')).congr
          (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s') _ hnext a)
      exact hi.const_mul mdp.discount
    have hQ_eq : ∫ a, bellmanQMap mdp V (s', a) ∂(π s') =
        (∫ a, mdp.cost (s', a) ∂(π s')) + mdp.discount * ∫ s'', V s'' ∂(stateKernel mdp π s') := by
      simp_rw [bellmanQMap_apply]
      have hfn : (fun a ↦ mdp.cost (s', a) + mdp.discount * ∫ s'', V s'' ∂mdp.P (s', a)) =
          fun a ↦ mdp.cost (s', a) + mdp.discount * hnext (s', a) := by
        ext a
        congr 2
        exact (BoundedBorelMap.ofFunction_apply hnfn _ _ (s', a)).symm
      have hint_eq : (∫ a, hnext (s', a) ∂(π s')) = ∫ s'', V s'' ∂(stateKernel mdp π s') := by
        rw [integral_stateKernel]
        refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
        exact BoundedBorelMap.ofFunction_apply hnfn _ _ (s', a)
      rw [hfn, integral_add hcost_int hnext_int, integral_const_mul, hint_eq]
    rw [hQ_eq] at hs'
    rw [hr_apply]
    linarith
  have hiter : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, mdp.discount ^ n * ∫ s', r s' ∂(iterStateKernel mdp π n s)) =
        V s - mdp.discount ^ N * ∫ s', V s' ∂(iterStateKernel mdp π N s) := by
    intro N
    induction N with
    | zero =>
        simp [iterStateKernel_zero, Kernel.id_apply,
          integral_dirac' _ _ V.measurable.stronglyMeasurable]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, iterStateKernel_succ,
          Kernel.integral_comp (V.integrable _)]
        have hdecomp : ∫ s', r s' ∂(iterStateKernel mdp π N s) =
            (∫ s', V s' ∂(iterStateKernel mdp π N s)) -
              mdp.discount *
                ∫ s', (∫ s'', V s'' ∂(stateKernel mdp π s')) ∂(iterStateKernel mdp π N s) := by
          have hsub : (fun s' ↦ V s' - mdp.discount * ∫ s'', V s'' ∂(stateKernel mdp π s')) =
              r := by
            ext s'; linarith [hstep s']
          let hgfn : S → ℝ := fun s' ↦ ∫ s'', V s'' ∂(stateKernel mdp π s')
          let hg : BoundedBorelMap S ℝ :=
            BoundedBorelMap.ofFunction hgfn
              (V.measurable.stronglyMeasurable.integral_kernel.measurable)
              ⟨‖V‖, norm_nonneg V, fun s' ↦ by
                simpa [hgfn, mul_one] using
                  norm_integral_le_of_norm_le_const (μ := stateKernel mdp π s') (C := ‖V‖)
                    (Eventually.of_forall fun s'' ↦ V.norm_coe_le_norm s'')⟩
          have hg_int : Integrable
              (fun s' ↦ mdp.discount * ∫ s'', V s'' ∂(stateKernel mdp π s'))
              (iterStateKernel mdp π N s) := by
            have hi : Integrable hg (iterStateKernel mdp π N s) := hg.integrable _
            exact (hi.congr (Eventually.of_forall fun s' ↦
              BoundedBorelMap.ofFunction_apply hgfn _ _ s')).const_mul mdp.discount
          rw [← hsub, integral_sub (V.integrable _) hg_int, integral_const_mul]
        rw [hdecomp]
        ring
  have htend : Tendsto
      (fun N : ℕ ↦ V s - mdp.discount ^ N * ∫ s', V s' ∂(iterStateKernel mdp π N s))
      atTop (𝓝 (V s)) := by
    suffices h0 : Tendsto (fun N : ℕ ↦ mdp.discount ^ N * ∫ s', V s' ∂(iterStateKernel mdp π N s))
        atTop (𝓝 0) by
      simpa using tendsto_const_nhds.sub h0
    refine squeeze_zero_norm (fun N ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_const
        ‖V‖ |>.trans (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.discount_pos.le N)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg mdp.discount_pos.le N)
    have hV_int : |∫ s', V s' ∂(iterStateKernel mdp π N s)| ≤
        ‖V‖ * (iterStateKernel mdp π N s).real univ :=
      norm_integral_le_of_norm_le_const (μ := iterStateKernel mdp π N s) (C := ‖V‖)
        (Eventually.of_forall fun s' ↦ V.norm_coe_le_norm s')
    simpa [probReal_univ, mul_one] using hV_int
  have hhas : HasSum (fun n : ℕ ↦ mdp.discount ^ n * ∫ s', r s' ∂(iterStateKernel mdp π n s))
      (V s) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simpa only [hiter] using htend
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (?_: ‖mdp.discount ^ n * ∫ s', r s' ∂(iterStateKernel mdp π n s)‖ ≤
          ‖r‖ * mdp.discount ^ n))
        ((summable_geometric_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_left ‖r‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.discount_pos.le n), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg mdp.discount_pos.le n)
      have hr_int : |∫ s', r s' ∂(iterStateKernel mdp π n s)| ≤
          ‖r‖ * (iterStateKernel mdp π n s).real univ :=
        norm_integral_le_of_norm_le_const (μ := iterStateKernel mdp π n s) (C := ‖r‖)
          (Eventually.of_forall fun s' ↦ r.norm_coe_le_norm s')
      simpa [probReal_univ, mul_one] using hr_int
  change V s = _
  rw [← hhas.tsum_eq]
  exact tsum_congr fun n ↦ by simp_rw [hr_apply]

private lemma lintegral_traj_eq_ofReal_valueFnBorelMap {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
        ∂mdpTrajMeasure mdp π s) =
      ENNReal.ofReal (valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount)) ∧
      0 ≤ valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount) := by
  rw [lintegral_mdpTrajMeasure_tsum]
  let rShift : BoundedBorelMap S ℝ :=
    BoundedBorelMap.ofFunction (fun s' ↦ ∫ a, (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s'))
      ((mdp.cost.measurable.add measurable_const).stronglyMeasurable.integral_kernel_prod_right'
        |>.measurable)
      ⟨2 * ‖mdp.cost‖, by positivity, fun s' ↦ by
        have hle := norm_integral_le_of_norm_le_const (μ := π s') (C := 2 * ‖mdp.cost‖)
          (Eventually.of_forall fun a ↦ by
            rw [Real.norm_eq_abs]
            have hc := mdp.cost.norm_coe_le_norm (s', a)
            rw [Real.norm_eq_abs] at hc
            have hc_abs : |mdp.cost (s', a)| ≤ ‖mdp.cost‖ := hc
            calc |mdp.cost (s', a) + ‖mdp.cost‖|
                ≤ |mdp.cost (s', a)| + |‖mdp.cost‖| := abs_add_le _ _
              _ = |mdp.cost (s', a)| + ‖mdp.cost‖ := by rw [abs_of_nonneg (norm_nonneg _)]
              _ ≤ ‖mdp.cost‖ + ‖mdp.cost‖ := by linarith
              _ = 2 * ‖mdp.cost‖ := by ring)
        simpa [probReal_univ, mul_one] using hle⟩ -
      mdp.tau • actionEntropyBorelMap π hπ
  have hrShift_nn : ∀ s' : S, 0 ≤ rShift s' := by
    intro s'
    simp only [rShift, BoundedBorelMap.sub_apply, BoundedBorelMap.ofFunction_apply,
      BoundedBorelMap.smul_apply, actionEntropyBorelMap_apply, smul_eq_mul]
    have h1 : 0 ≤ ∫ a, (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s') :=
      integral_nonneg fun a ↦ by
        change (0 : ℝ) ≤ mdp.cost (s', a) + ‖mdp.cost‖
        have hc := mdp.cost.norm_coe_le_norm (s', a)
        rw [Real.norm_eq_abs] at hc
        linarith [(abs_le.mp hc).1]
    have h2 : actionEntropy (π s') ≤ 0 := actionEntropy_nonpos (π s')
    nlinarith [mdp.tau_pos]
  have hinner : ∀ n : ℕ,
      (∫⁻ s', ((∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M))
          ∂(iterStateKernel mdp π n s)) =
        ENNReal.ofReal (∫ s', rShift s' ∂(iterStateKernel mdp π n s)) := by
    intro n
    rw [show (ENNReal.ofReal (∫ s', rShift s' ∂(iterStateKernel mdp π n s))) =
        ∫⁻ s', ENNReal.ofReal (rShift s') ∂(iterStateKernel mdp π n s) from
      ofReal_integral_eq_lintegral_ofReal (rShift.integrable _) (Eventually.of_forall hrShift_nn)]
    refine lintegral_congr fun s' ↦ ?_
    have hc_int : Integrable (fun a ↦ mdp.cost (s', a) + ‖mdp.cost‖) (π s') := by
      have hi : Integrable (fun a ↦ mdp.cost (s', a)) (π s') :=
        ((mdp.cost.compL (Prod.mk s')
          (measurable_const.prodMk measurable_id)).integrable (π s')).congr
          (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s') _ mdp.cost a)
      exact hi.add (integrable_const _)
    have hc_nn : ∀ a : ActionSpace M, 0 ≤ mdp.cost (s', a) + ‖mdp.cost‖ := fun a ↦ by
      have hc := mdp.cost.norm_coe_le_norm (s', a)
      rw [Real.norm_eq_abs] at hc
      linarith [(abs_le.mp hc).1]
    have hkl_nn : 0 ≤ mdp.tau * (klDiv (π s') (actionLebesgue M)).toReal :=
      mul_nonneg mdp.tau_pos.le ENNReal.toReal_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hc_int (Eventually.of_forall hc_nn),
      ← ENNReal.ofReal_toReal (hπ.1 s'), ← ENNReal.ofReal_mul mdp.tau_pos.le,
      ← ENNReal.ofReal_add (integral_nonneg hc_nn) hkl_nn]
    congr 1
    simp [rShift, actionEntropy_def, smul_eq_mul, sub_eq_add_neg]
  simp_rw [hinner, ← ENNReal.ofReal_mul (pow_nonneg mdp.discount_pos.le _)]
  have hsum_shift : Summable fun n : ℕ ↦
      mdp.discount ^ n * ∫ s', rShift s' ∂(iterStateKernel mdp π n s) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg mdp.discount_pos.le n) (integral_nonneg hrShift_nn))
      (fun n ↦ ?_)
      ((summable_geometric_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_left ‖rShift‖)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg mdp.discount_pos.le n)
    have h := norm_integral_le_of_norm_le_const (μ := iterStateKernel mdp π n s) (C := ‖rShift‖)
      (Eventually.of_forall fun s' ↦ rShift.norm_coe_le_norm s')
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact le_of_abs_le h
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (pow_nonneg mdp.discount_pos.le n) (integral_nonneg hrShift_nn))
    hsum_shift]
  have hsplit : ∀ n : ℕ,
      mdp.discount ^ n * ∫ s', rShift s' ∂(iterStateKernel mdp π n s) =
        mdp.discount ^ n *
          (∫ s', ((∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s'))
            ∂(iterStateKernel mdp π n s)) +
          ‖mdp.cost‖ * mdp.discount ^ n := by
    intro n
    have hr_eq : ∀ s' : S,
        rShift s' = ((∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s')) +
          ‖mdp.cost‖ := by
      intro s'
      have hc_int : Integrable (fun a ↦ mdp.cost (s', a)) (π s') :=
        ((mdp.cost.compL (Prod.mk s')
          (measurable_const.prodMk measurable_id)).integrable (π s')).congr
          (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s') _ mdp.cost a)
      simp only [rShift, BoundedBorelMap.sub_apply, BoundedBorelMap.ofFunction_apply,
        BoundedBorelMap.smul_apply, actionEntropyBorelMap_apply, smul_eq_mul]
      rw [integral_add hc_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      ring
    have hr0_int : Integrable
        (fun s' ↦ (∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s'))
        (iterStateKernel mdp π n s) := by
      have hi : Integrable (fun s' ↦ rShift s' - ‖mdp.cost‖) (iterStateKernel mdp π n s) :=
        (rShift.integrable _).sub (integrable_const _)
      exact hi.congr (Eventually.of_forall fun s' ↦ by linarith [hr_eq s'])
    simp_rw [hr_eq]
    rw [integral_add hr0_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  have hgeom : HasSum (fun n : ℕ ↦ ‖mdp.cost‖ * mdp.discount ^ n)
      (‖mdp.cost‖ / (1 - mdp.discount)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_left ‖mdp.cost‖
  have htsum_eq : (∑' n : ℕ, mdp.discount ^ n * ∫ s', rShift s' ∂(iterStateKernel mdp π n s)) =
      valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount) := by
    have hsum₀ : Summable fun n : ℕ ↦ mdp.discount ^ n *
        ∫ s', ((∫ a, mdp.cost (s', a) ∂(π s')) - mdp.tau * actionEntropy (π s'))
          ∂(iterStateKernel mdp π n s) := by
      have h := hsum_shift.sub hgeom.summable
      refine h.congr fun n ↦ ?_
      linarith [hsplit n]
    simp_rw [hsplit]
    rw [hsum₀.tsum_add hgeom.summable, ← valueFnBorelMap_eq_tsum mdp π hπ s, hgeom.tsum_eq]
  rw [← htsum_eq]
  exact ⟨rfl, tsum_nonneg fun n ↦
    mul_nonneg (pow_nonneg mdp.discount_pos.le n) (integral_nonneg hrShift_nn)⟩

/-- Under `HasBoundedActionEntropy π`, the trajectory value function `extValueFn mdp π s` is finite
and coincides with `valueFnBorelMap mdp π hπ s`. -/
theorem extValueFn_eq_coe_valueFnBorelMap {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    extValueFn mdp π s = (valueFnBorelMap mdp π hπ s : EReal) := by
  obtain ⟨hlint, hnn⟩ := lintegral_traj_eq_ofReal_valueFnBorelMap mdp π hπ s
  rw [extValueFn_def, hlint, EReal.coe_ennreal_ofReal, max_eq_left hnn,
    ← EReal.coe_sub, add_sub_cancel_right]

/-- Under `HasBoundedActionEntropy π`, `valueFn mdp π` coincides everywhere with the bounded Borel
map `valueFnBorelMap mdp π hπ`. -/
@[simp]
theorem valueFnBorelMap_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    valueFnBorelMap mdp π hπ s = valueFn mdp π s := by
  rw [valueFn_def, extValueFn_eq_coe_valueFnBorelMap mdp π hπ s, EReal.toReal_coe]

/-- Under `HasBoundedActionEntropy π`, `extValueFn mdp π s = (valueFn mdp π s : EReal)`. -/
theorem extValueFn_eq_coe_valueFn {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    extValueFn mdp π s = (valueFn mdp π s : EReal) := by
  rw [extValueFn_eq_coe_valueFnBorelMap mdp π hπ s, valueFnBorelMap_apply]

/-- Under `HasBoundedActionEntropy π` and finite initial measure $\rho$, `extExpectedValue` equals
`(expectedValue mdp π ρ : EReal)`. -/
theorem extExpectedValue_eq_coe_expectedValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (ρ : Measure S) [IsFiniteMeasure ρ] :
    extExpectedValue mdp π ρ = (expectedValue mdp π ρ : EReal) := by
  rw [extExpectedValue_def, expectedValue_def]
  have hcongr : (∫⁻ s, ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) *
        trajShiftedStepCost mdp π ω n ∂mdpTrajMeasure mdp π s ∂ρ) =
      ENNReal.ofReal (∫ s, (valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount)) ∂ρ) := by
    have hint : Integrable (fun s ↦ valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount))
        ρ := (valueFnBorelMap mdp π hπ).integrable ρ |>.add (integrable_const _)
    have hnn : ∀ s, 0 ≤ valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount) :=
      fun s ↦ (lintegral_traj_eq_ofReal_valueFnBorelMap mdp π hπ s).2
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact lintegral_congr fun s ↦ (lintegral_traj_eq_ofReal_valueFnBorelMap mdp π hπ s).1
  have hnn_int : 0 ≤ ∫ s, (valueFnBorelMap mdp π hπ s + ‖mdp.cost‖ / (1 - mdp.discount)) ∂ρ :=
    integral_nonneg fun s ↦ (lintegral_traj_eq_ofReal_valueFnBorelMap mdp π hπ s).2
  rw [hcongr, EReal.coe_ennreal_ofReal, max_eq_left hnn_int, ← EReal.coe_sub]
  congr 1
  rw [integral_add ((valueFnBorelMap mdp π hπ).integrable ρ) (integrable_const _),
    integral_const, smul_eq_mul, add_sub_cancel_right]
  simp_rw [valueFnBorelMap_apply]

/-- **Theorem 4, policy Bellman equation**:
for every Markov policy $\pi$ with $\mathrm{H}(\pi(\cdot \mid \cdot)) \in B_b(S)$,
$V_\tau^\pi(s) = \int_A Q_\tau^\pi(s, a) \pi(da \mid s) - \tau \mathrm{H}(\pi(\cdot \mid s))
= \int_A (Q_\tau^\pi(s, a) + \tau \log \frac{d\pi}{d\Lambda}(s, a)) \pi(da \mid s)$. -/
theorem valueFn_policy_bellman {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    valueFn mdp π s = (∫ a, qValueFn mdp π (s, a) ∂(π s)) - mdp.tau * actionEntropy (π s) ∧
      valueFn mdp π s =
        ∫ a, (qValueFn mdp π (s, a) + mdp.tau * llr (π s) (actionLebesgue M) a) ∂(π s) := by
  have hfix := congrArg (fun f : BoundedBorelMap S ℝ ↦ f s)
    (contractingWith_policyBellmanOp mdp π hπ).fixedPoint_isFixedPt
  rw [policyBellmanOp_apply] at hfix
  have hQ : ∀ a : ActionSpace M, bellmanQMap mdp (valueFnBorelMap mdp π hπ) (s, a) =
      qValueFn mdp π (s, a) := by
    intro a
    rw [bellmanQMap_apply, qValueFn_def]
    simp_rw [valueFnBorelMap_apply]
  have hQ_fun : (fun a ↦ bellmanQMap mdp (valueFnBorelMap mdp π hπ) (s, a)) =
      fun a ↦ qValueFn mdp π (s, a) := funext hQ
  change (∫ a, bellmanQMap mdp (valueFnBorelMap mdp π hπ) (s, a) ∂(π s)) -
      mdp.tau * actionEntropy (π s) = valueFnBorelMap mdp π hπ s at hfix
  rw [hQ_fun, valueFnBorelMap_apply] at hfix
  refine ⟨hfix.symm, ?_⟩
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp (hπ.1 s)
  have hQ_int : Integrable (fun a ↦ qValueFn mdp π (s, a)) (π s) :=
    (((bellmanQMap mdp (valueFnBorelMap mdp π hπ)).compL (Prod.mk s)
      (measurable_const.prodMk measurable_id)).integrable (π s)).congr
      (Eventually.of_forall fun a ↦
        (BoundedBorelMap.compL_apply (Prod.mk s) _
          (bellmanQMap mdp (valueFnBorelMap mdp π hπ)) a).trans (hQ a))
  rw [integral_add hQ_int (hllr_int.const_mul mdp.tau), integral_const_mul,
    actionEntropy_eq_neg_integral_llr (π s) hac] at *
  linarith

/-- **Theorem 4, policy Bellman uniqueness**:
$V_\tau^\pi$ is the unique bounded Borel function solving the policy Bellman equation. -/
theorem eq_valueFnBorelMap_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) {V : BoundedBorelMap S ℝ} :
    (∀ s : S, V s = (∫ a, bellmanQMap mdp V (s, a) ∂(π s)) - mdp.tau * actionEntropy (π s)) ↔
      V = valueFnBorelMap mdp π hπ := by
  have hiff : policyBellmanOp mdp π hπ V = V ↔
      (∀ s : S, V s = (∫ a, bellmanQMap mdp V (s, a) ∂(π s)) - mdp.tau * actionEntropy (π s)) := by
    rw [BoundedBorelMap.ext_iff]
    exact forall_congr' fun s ↦ by rw [policyBellmanOp_apply, eq_comm]
  rw [← hiff]
  exact ⟨(contractingWith_policyBellmanOp mdp π hπ).fixedPoint_unique,
    fun h ↦ h ▸ (contractingWith_policyBellmanOp mdp π hπ).fixedPoint_isFixedPt⟩

end Papers.arxiv_2609_35466
