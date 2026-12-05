module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Alexey Piunovskiy,
   Yi Zhang, "Threshold Structure of Optimal Policies in Restart POMDPs", arXiv:2608.10936 (v1),
   https://arxiv.org/abs/2608.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10936.Defs

/-!
# Bellman Dynamic Programming Operator and Value Iteration for the Belief MDP

This module establishes the one-step trajectory conditioning equations for general history-dependent
and stationary MDP policies, defines the $\gamma$-discounted Bellman optimality operator $T_\gamma$
for the reduced Belief MDP, proves value iteration convergence $V^{(m)} := T_\gamma^m(0) \uparrow
V_\gamma$, the Bellman optimality equation $T_\gamma V_\gamma = V_\gamma$, and optimality of
measurable Bellman-minimizing stationary policies for all $\gamma \in (0, 1]$, and derives exact
cycle formulas for the always-$n$ and periodic $m$-restart policies.

## Main declarations

* `Papers.arxiv_2608_10936.strategicMeasure_lintegral_step`: one-step trajectory conditioning
  formula for the Ionescu–Tulcea strategic measure $\mathbb{P}_{s_0}^\pi$.
* `Papers.arxiv_2608_10936.discountedPolicyCost_step`,
  `Papers.arxiv_2608_10936.finiteHorizonPolicyCost_succ`,
  `Papers.arxiv_2608_10936.discountedPolicyCost_detStationary`,
  `Papers.arxiv_2608_10936.finiteHorizonPolicyCost_detStationary_succ`: recursive cost
  decompositions for arbitrary and deterministic stationary policies.
* `Papers.arxiv_2608_10936.bellmanOp`, `Papers.arxiv_2608_10936.valueIter`,
  `Papers.arxiv_2608_10936.restartValue0`, `Papers.arxiv_2608_10936.restartDiscountedCost`,
  `Papers.arxiv_2608_10936.bellmanSelector`: Belief MDP Bellman operator $T_\gamma$, value
  iteration sequence $V^{(m)}$, restart continuation value $A(\gamma)$, and measurable greedy
  selector.
* `Papers.arxiv_2608_10936.optimalDiscountedValue_eq_iSup_valueIter`,
  `Papers.arxiv_2608_10936.bellman_eq_optimalDiscountedValue`,
  `Papers.arxiv_2608_10936.isDiscountedOptimal_of_attains_bellmanMin`: value iteration
  convergence, Bellman equation, and verification of stationary optimal policies.
* `Papers.arxiv_2608_10936.discountedPolicyCost_alwaysNoIntervention`,
  `Papers.arxiv_2608_10936.periodicCycleCost`,
  `Papers.arxiv_2608_10936.lintegral_nu_periodicRestart_mul_eq`: closed-form discounted costs
  of the always-$n$ policy $\varphi^n$ and periodic $m$-step restart policy $\varphi^{(m)}$.

## Source correspondence

* `main.tex` (Subsection 4.1 & Subsection 4.2):
  * , , :
    `bellmanOp`, `restartValue0`, `restartDiscountedCost`,
    `bellman_eq_optimalDiscountedValue`.
  * Subsection 4.1 (lines 281–283) & :
    `valueIter`, `optimalDiscountedValue_eq_iSup_valueIter`,
    `isDiscountedOptimal_of_attains_bellmanMin`.
  * : `discountedPolicyCost_alwaysNoIntervention`.
  * : `periodicCycleCost`, `lintegral_nu_periodicRestart_mul_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_10936

section TrajectoryStep

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Prepend an initial state-action pair `y₀` to an infinite trajectory `ω : ℕ → S × A`. -/
def consTraj (y₀ : S × A) (ω : ℕ → S × A) : ℕ → S × A
  | 0 => y₀
  | n + 1 => ω n

omit [MeasurableSpace S] [MeasurableSpace A] in
@[simp]
lemma consTraj_zero (y₀ : S × A) (ω : ℕ → S × A) : consTraj y₀ ω 0 = y₀ := rfl

omit [MeasurableSpace S] [MeasurableSpace A] in
@[simp]
lemma consTraj_succ (y₀ : S × A) (ω : ℕ → S × A) (n : ℕ) : consTraj y₀ ω (n + 1) = ω n := rfl

lemma measurable_consTraj (y₀ : S × A) : Measurable (consTraj y₀) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

/-- Tail shift `ω ↦ (t ↦ ω (t + 1))` on infinite trajectories. -/
def tailTraj (ω : ℕ → S × A) : ℕ → S × A :=
  fun t ↦ ω (t + 1)

lemma measurable_tailTraj : Measurable (tailTraj (S := S) (A := A)) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1)

private def shiftPrefix {b : ℕ} (p : Π _ : Finset.Iic (b + 1), S × A) :
    Π _ : Finset.Iic b, S × A :=
  fun i ↦ p ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.2) 1)⟩

private def prependPrefix (y₀ : S × A) {b : ℕ} (q : Π _ : Finset.Iic b, S × A) :
    Π _ : Finset.Iic (b + 1), S × A :=
  fun i ↦ Fin.cases y₀
    (fun j : Fin (b + 1) ↦ q ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩)
    ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩

private lemma measurable_shiftPrefix {b : ℕ} :
    Measurable (shiftPrefix (S := S) (A := A) (b := b)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma measurable_prependPrefix (y₀ : S × A) {b : ℕ} :
    Measurable (prependPrefix y₀ (b := b)) :=
  measurable_pi_iff.mpr fun i ↦ by
    rcases i with ⟨_ | k, hk⟩
    · exact measurable_const
    · exact measurable_pi_apply _

omit [MeasurableSpace S] [MeasurableSpace A] in
private lemma shiftPrefix_prependPrefix (y₀ : S × A) {b : ℕ} (q : Π _ : Finset.Iic b, S × A) :
    shiftPrefix (prependPrefix y₀ q) = q := by
  ext ⟨i, hi⟩ : 1
  rfl

private lemma stepTrajKernel_shift_eq (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (s₀ : S) (a₀ : A) (n : ℕ) (y : Π _ : Finset.Iic n, S × A) :
    stepTrajKernel Q (π.shift s₀ a₀) n y =
      stepTrajKernel Q π (n + 1) (prependPrefix (s₀, a₀) y) := by
  ext U hU : 1
  simp only [stepTrajKernel_def, Kernel.compProd_apply hU, Kernel.comap_apply, Policy.shift_def]
  congr 1 with s'

private lemma measurable_iicProdIoc (b : ℕ) :
    Measurable (IicProdIoc (X := fun _ : ℕ ↦ S × A) b (b + 1)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [IicProdIoc]
  split_ifs <;> fun_prop

private lemma measurable_iicProdIoc_right (b : ℕ) (q : Π _ : Finset.Iic b, S × A) :
    Measurable (fun sa : S × A ↦
      IicProdIoc (X := fun _ : ℕ ↦ S × A) b (b + 1) (q, fun _ ↦ sa)) :=
  (measurable_iicProdIoc b).comp
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id))

private lemma partialTraj_succ_self_eq_map
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S × A) (S × A))
    [∀ n, IsMarkovKernel (κ n)] (b : ℕ) (q : Π _ : Finset.Iic b, S × A) :
    Kernel.partialTraj (X := fun _ : ℕ ↦ S × A) κ b (b + 1) q =
      (κ b q).map (fun sa : S × A ↦
        IicProdIoc (X := fun _ : ℕ ↦ S × A) b (b + 1) (q, fun _ ↦ sa)) := by
  rw [Kernel.partialTraj_succ_self]
  have hprod :
      ((Kernel.id ×ₖ
        ((κ b).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S × A) b))) q) =
      (Measure.dirac q).prod
        ((κ b q).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S × A) b)) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.map_apply _ (by fun_prop)]
  have hm : Measurable (IicProdIoc (X := fun _ : ℕ ↦ S × A) b (b + 1) ∘ Prod.mk q) :=
    (measurable_iicProdIoc b).comp (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _ (measurable_iicProdIoc b), hprod, Measure.dirac_prod,
    Measure.map_map (measurable_iicProdIoc b) (by fun_prop),
    Measure.map_map hm (by fun_prop)]
  congr 1
  ext sa : 1
  simp [MeasurableEquiv.piSingleton]

private lemma partialTraj_prepend (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (y₀ y₁ : S × A) (b : ℕ) :
    Kernel.partialTraj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1 (b + 1)
        (fun i : Finset.Iic 1 ↦ if i.1 = 0 then y₀ else y₁) =
      (Kernel.partialTraj (X := fun _ : ℕ ↦ S × A)
        (stepTrajKernel Q (π.shift y₀.1 y₀.2)) 0 b (fun _ ↦ y₁)).map
        (prependPrefix y₀) := by
  induction b with
  | zero =>
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' (measurable_prependPrefix y₀)]
    congr 1
    ext ⟨_ | _ | k, hk⟩ : 1
    · rfl
    · rfl
    · simp at hk
  | succ b ih =>
    rw [← Kernel.partialTraj_comp_partialTraj (X := fun _ : ℕ ↦ S × A)
        (by omega : 1 ≤ b + 1) (Nat.le_succ (b + 1)),
      ← Kernel.partialTraj_comp_partialTraj (X := fun _ : ℕ ↦ S × A)
        (Nat.zero_le b) (Nat.le_succ b),
      Kernel.comp_apply, Kernel.comp_apply, ih]
    ext U hU : 1
    rw [Measure.map_apply (measurable_prependPrefix y₀) hU,
      Measure.bind_apply (hU.preimage (measurable_prependPrefix y₀)) (Kernel.aemeasurable _),
      Measure.bind_apply hU (Kernel.aemeasurable _),
      MeasureTheory.lintegral_map
        (f := fun x : Π _ : Finset.Iic (b + 1), S × A ↦
          (Kernel.partialTraj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) (b + 1) (b + 2) x) U)
        (Kernel.measurable_coe _ hU) (measurable_prependPrefix y₀)]
    refine lintegral_congr fun q ↦ ?_
    rw [partialTraj_succ_self_eq_map, partialTraj_succ_self_eq_map, ← stepTrajKernel_shift_eq,
      Measure.map_apply (measurable_iicProdIoc_right _ _)
        (hU.preimage (measurable_prependPrefix y₀)),
      Measure.map_apply (measurable_iicProdIoc_right _ _) hU]
    congr 1
    ext sa
    simp only [Set.mem_preimage]
    have hfin : prependPrefix y₀
        (IicProdIoc (X := fun _ : ℕ ↦ S × A) b (b + 1) (q, fun _ ↦ sa)) =
        IicProdIoc (X := fun _ : ℕ ↦ S × A) (b + 1) (b + 2) (prependPrefix y₀ q, fun _ ↦ sa) := by
      ext ⟨i, hi⟩ : 1
      rw [Finset.mem_Iic] at hi
      by_cases hib : i ≤ b + 1
      · simp only [IicProdIoc, prependPrefix, hib, ↓reduceDIte]
        cases i with
        | zero => rfl
        | succ n => simp [show n ≤ b by omega]
      · have hieq : i = b + 2 := by omega
        subst hieq
        simp [IicProdIoc, prependPrefix]
    rw [hfin]

private lemma isProjectiveLimit_traj_of_frestrictLe
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, Y i.1) (Y (n + 1)))
    [∀ n, IsMarkovKernel (κ' n)] (x₀' : Π i : Finset.Iic 0, Y i.1)
    (μ : Measure (∀ n, Y n))
    (hind : ∀ b : ℕ, μ.map (frestrictLe (π := Y) b) = Kernel.partialTraj (X := Y) κ' 0 b x₀') :
    μ = Kernel.traj (X := Y) κ' 0 x₀' := by
  have hlim :=
    (isProjectiveLimit_nat_iff
      (Kernel.isProjectiveMeasureFamily_partialTraj (X := Y) κ' x₀') _).mpr
      fun b ↦ by
        rw [inducedFamily_Iic]
        exact hind b
  exact ((Kernel.isProjectiveLimit_trajFun (X := Y) κ' 0 x₀').unique hlim).symm

private lemma traj_shift_eq (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (y₀ y₁ : S × A) :
    (Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
        (fun i : Finset.Iic 1 ↦ if i.1 = 0 then y₀ else y₁)).map tailTraj =
      Kernel.traj (X := fun _ : ℕ ↦ S × A)
        (stepTrajKernel Q (π.shift y₀.1 y₀.2)) 0 (fun _ ↦ y₁) := by
  let x₁ : Π _ : Finset.Iic 1, S × A := fun i ↦ if i.1 = 0 then y₀ else y₁
  let x₀' : Π _ : Finset.Iic 0, S × A := fun _ ↦ y₁
  refine @isProjectiveLimit_traj_of_frestrictLe (fun _ : ℕ ↦ S × A) _
    (stepTrajKernel Q (π.shift y₀.1 y₀.2))
    (fun n ↦ isMarkovKernel_stepTrajKernel Q (π.shift y₀.1 y₀.2) n) x₀' _ fun b ↦ ?_
  rw [Measure.map_map (measurable_frestrictLe b) measurable_tailTraj]
  have hcomp : (frestrictLe (π := fun _ : ℕ ↦ S × A) b ∘ tailTraj :
      (ℕ → S × A) → Π _ : Finset.Iic b, S × A) =
      shiftPrefix ∘ frestrictLe (π := fun _ : ℕ ↦ S × A) (b + 1) := by
    ext ω x : 2
    rfl
  rw [hcomp, ← Measure.map_map measurable_shiftPrefix (measurable_frestrictLe (b + 1)),
    Kernel.traj_map_frestrictLe_apply, partialTraj_prepend,
    Measure.map_map measurable_shiftPrefix (measurable_prependPrefix y₀)]
  have hid : (shiftPrefix ∘ prependPrefix y₀ :
      (Π _ : Finset.Iic b, S × A) → Π _ : Finset.Iic b, S × A) = id := by
    ext q : 1
    exact shiftPrefix_prependPrefix y₀ q
  rw [hid, Measure.map_id]

/-- Measurability of the initial state-action distribution $s_0 \mapsto \delta_{s_0} \otimes
\pi_0(s_0)$. -/
lemma measurable_initStateActionMeasure (π : Policy S A) :
    Measurable (initStateActionMeasure π) := by
  let k0 : Kernel S A := (π.kernel 0).comap initHistory measurable_initHistory
  have heq : initStateActionMeasure π = (Kernel.id ×ₖ k0) := by
    ext s₀ : 1
    rw [initStateActionMeasure_def, Kernel.prod_apply, Kernel.id_apply]
    rfl
  rw [heq]
  exact Kernel.measurable _

/-- Measurability of the strategic trajectory measure $s_0 \mapsto \mathbb{P}_{s_0}^\pi$. -/
lemma measurable_strategicMeasure (Q : Kernel (S × A) S) [IsMarkovKernel Q] (π : Policy S A) :
    Measurable (strategicMeasure Q π) := by
  let e : (S × A) ≃ᵐ (Π _ : Finset.Iic 0, S × A) :=
    (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × A)).symm
  have h1 : Measurable (fun s₀ : S ↦ (initStateActionMeasure π s₀).map e) :=
    (Measure.measurable_map _ e.measurable).comp (measurable_initStateActionMeasure π)
  exact (Measure.measurable_bind' (Kernel.measurable _)).comp h1

/-- One-step trajectory conditioning identity for the Ionescu–Tulcea strategic measure
$\mathbb{P}_{s_0}^\pi$. -/
lemma strategicMeasure_lintegral_step (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (π : Policy S A) (s₀ : S) {f : (ℕ → S × A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(strategicMeasure Q π s₀) =
      ∫⁻ a₀, ∫⁻ s₁, ∫⁻ ω', f (consTraj (s₀, a₀) ω')
        ∂(strategicMeasure Q (π.shift s₀ a₀) s₁) ∂(Q (s₀, a₀)) ∂(π.kernel 0 (initHistory s₀)) := by
  have h1 : ∫⁻ ω, f ω ∂(((Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1) ∘ₖ
      Kernel.partialTraj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 0 1) ∘ₘ
      ((initStateActionMeasure π s₀).map (MeasurableEquiv.piUnique _).symm)) =
      ∫⁻ y₀ : S × A, ∫⁻ y₁ : S × A, ∫⁻ ω, f ω
        ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
          (fun i : Finset.Iic 1 ↦ if i.1 = 0 then y₀ else y₁))
        ∂(stepTrajKernel Q π 0 (fun _ ↦ y₀)) ∂(initStateActionMeasure π s₀) := by
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      MeasureTheory.lintegral_map
        (hf.lintegral_kernel) (MeasurableEquiv.piUnique _).symm.measurable]
    refine lintegral_congr fun y₀ ↦ ?_
    rw [Kernel.lintegral_comp _ _ _ hf, partialTraj_succ_self_eq_map,
      MeasureTheory.lintegral_map (hf.lintegral_kernel) (measurable_iicProdIoc_right _ _)]
    refine lintegral_congr fun y₁ ↦ ?_
    congr 2
    ext ⟨_ | _ | k, hk⟩ : 1
    · rfl
    · rfl
    · simp at hk
  let fn0 : S × A → ℝ≥0∞ := fun y₀ ↦
    ∫⁻ y₁ : S × A, ∫⁻ ω, f ω
      ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
        (fun i : Finset.Iic 1 ↦ if i.1 = 0 then y₀ else y₁))
      ∂(stepTrajKernel Q π 0 (fun _ ↦ y₀))
  have hmeas_inner : Measurable fn0 := by
    let g : (S × A) × (S × A) → ℝ≥0∞ := fun p ↦
      ∫⁻ ω, f ω ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
        (fun i : Finset.Iic 1 ↦ if i.1 = 0 then p.1 else p.2))
    have hg : Measurable g := by
      refine (hf.lintegral_kernel).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]
        exact measurable_fst
      · simp only [hi, ↓reduceIte]
        exact measurable_snd
    let κ0 : Kernel (S × A) (S × A) :=
      (stepTrajKernel Q π 0).comap (fun y₀ ↦ fun _ ↦ y₀)
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hmeas_prod : Measurable (fun y₀ : S × A ↦ ∫⁻ p, g p ∂((Kernel.id ×ₖ κ0) y₀)) :=
      (Measure.measurable_lintegral hg).comp (Kernel.measurable (Kernel.id ×ₖ κ0))
    have heq_prod : (fun y₀ : S × A ↦ ∫⁻ p, g p ∂((Kernel.id ×ₖ κ0) y₀)) = fn0 := by
      ext y₀
      let κconst : Kernel (S × A) (S × A) := Kernel.const (S × A) (κ0 y₀)
      rw [Kernel.prod_apply, Kernel.id_apply, MeasureTheory.lintegral_prod _ hg.aemeasurable]
      exact lintegral_dirac' y₀
        (hf := Measurable.lintegral_kernel_prod_right (f := fun x y ↦ g (x, y)) hg
          (κ := κconst))
    rwa [← heq_prod]
  calc
    ∫⁻ ω, f ω ∂(strategicMeasure Q π s₀)
      = ∫⁻ ω, f ω ∂(((Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1) ∘ₖ
          Kernel.partialTraj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 0 1) ∘ₘ
          ((initStateActionMeasure π s₀).map (MeasurableEquiv.piUnique _).symm)) := by
        rw [strategicMeasure_def, Kernel.trajMeasure, Kernel.traj_comp_partialTraj zero_le]
    _ = ∫⁻ y₀ : S × A, fn0 y₀ ∂(initStateActionMeasure π s₀) := h1
    _ = ∫⁻ a₀, ∫⁻ s₁, ∫⁻ ω', f (consTraj (s₀, a₀) ω')
          ∂(strategicMeasure Q (π.shift s₀ a₀) s₁) ∂(Q (s₀, a₀))
          ∂(π.kernel 0 (initHistory s₀)) := by
        let κπ0 : Kernel S A := Kernel.const S (π.kernel 0 (initHistory s₀))
        rw [initStateActionMeasure_def, MeasureTheory.lintegral_prod _ hmeas_inner.aemeasurable]
        have hdir0 : (∫⁻ x, ∫⁻ y, fn0 (x, y) ∂(π.kernel 0 (initHistory s₀))
            ∂Measure.dirac s₀) =
            ∫⁻ y, fn0 (s₀, y) ∂(π.kernel 0 (initHistory s₀)) :=
          lintegral_dirac' s₀
            (hf := Measurable.lintegral_kernel_prod_right
              (f := fun x y ↦ fn0 (x, y)) hmeas_inner (κ := κπ0))
        rw [hdir0]
        refine lintegral_congr fun a₀ ↦ ?_
        have hstep0 : ∀ g : S × A → ℝ≥0∞, Measurable g →
            ∫⁻ y₁, g y₁ ∂(stepTrajKernel Q π 0 (fun _ ↦ (s₀, a₀))) =
              ∫⁻ s₁, ∫⁻ a₁, g (s₁, a₁) ∂(π.kernel 1 (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁)))
                ∂(Q (s₀, a₀)) := by
          intro g hg
          simp only [stepTrajKernel_def, Kernel.lintegral_compProd _ _ _ hg, Kernel.comap_apply]
        have hg1 : Measurable (fun y₁ : S × A ↦
            ∫⁻ ω, f ω ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
              (fun i : Finset.Iic 1 ↦ if i.1 = 0 then (s₀, a₀) else y₁))) := by
          refine (hf.lintegral_kernel).comp (measurable_pi_iff.mpr fun i ↦ ?_)
          by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceIte]
            exact measurable_const
          · simp only [hi, ↓reduceIte]
            exact measurable_id
        dsimp only [fn0]
        rw [hstep0 _ hg1]
        refine lintegral_congr fun s₁ ↦ ?_
        have hinner : ∀ a₁ : A,
            ∫⁻ ω, f ω ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A) (stepTrajKernel Q π) 1
              (fun i : Finset.Iic 1 ↦ if i.1 = 0 then (s₀, a₀) else (s₁, a₁))) =
            ∫⁻ ω', f (consTraj (s₀, a₀) ω')
              ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A)
                (stepTrajKernel Q (π.shift s₀ a₀)) 0 (fun _ ↦ (s₁, a₁))) := by
          intro a₁
          rw [← traj_shift_eq Q π (s₀, a₀) (s₁, a₁),
            MeasureTheory.lintegral_map (f := fun ω' ↦ f (consTraj (s₀, a₀) ω'))
              (hf.comp (measurable_consTraj _)) measurable_tailTraj,
            Kernel.lintegral_traj _ hf,
            Kernel.lintegral_traj
              (f := fun a ↦ f (consTraj (s₀, a₀) (tailTraj a))) _
              (hf.comp ((measurable_consTraj _).comp measurable_tailTraj))]
          refine lintegral_congr fun ω ↦ ?_
          congr 1
          ext n : 1
          cases n with
          | zero => simp [consTraj, Function.updateFinset]
          | succ k =>
            cases k with
            | zero => simp [consTraj, tailTraj, Function.updateFinset]
            | succ m => simp [consTraj, tailTraj, Function.updateFinset]
        simp_rw [hinner]
        have hcons_meas : Measurable (fun ω' : ℕ → S × A ↦ f (consTraj (s₀, a₀) ω')) :=
          hf.comp (measurable_consTraj _)
        let f1 : S × A → ℝ≥0∞ := fun p ↦
          ∫⁻ ω', f (consTraj (s₀, a₀) ω')
            ∂(Kernel.traj (X := fun _ : ℕ ↦ S × A)
              (stepTrajKernel Q (π.shift s₀ a₀)) 0 (fun _ ↦ p))
        have hf1 : Measurable f1 :=
          (hcons_meas.lintegral_kernel).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
        let κπ1 : Kernel S A :=
          Kernel.const S (π.kernel 1 (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁)))
        rw [strategicMeasure_def, Kernel.trajMeasure, initStateActionMeasure_def,
          Measure.lintegral_bind (Kernel.aemeasurable _) hcons_meas.aemeasurable,
          MeasureTheory.lintegral_map
            (hcons_meas.lintegral_kernel) (MeasurableEquiv.piUnique _).symm.measurable]
        have hprod1 : (∫⁻ z : S × A, f1 z
            ∂(Measure.dirac s₁).prod (((π.shift s₀ a₀).kernel 0) (initHistory s₁))) =
            ∫⁻ x, ∫⁻ y, f1 (x, y) ∂(((π.shift s₀ a₀).kernel 0) (initHistory s₁))
              ∂Measure.dirac s₁ :=
          MeasureTheory.lintegral_prod f1 hf1.aemeasurable
        have hdir1 : (∫⁻ x, ∫⁻ y, f1 (x, y) ∂(π.kernel 1 (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁)))
            ∂Measure.dirac s₁) =
            ∫⁻ y, f1 (s₁, y) ∂(π.kernel 1 (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁))) :=
          lintegral_dirac' s₁
            (hf := Measurable.lintegral_kernel_prod_right (f := fun x y ↦ f1 (x, y)) hf1
              (κ := κπ1))
        have hpi1 : ((π.shift s₀ a₀).kernel 0) (initHistory s₁) =
            (π.kernel 1) (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁)) := by
          rw [Policy.shift_def, Kernel.comap_apply]
          congr 2
          ext i : 1
          fin_cases i
          rfl
        have hpiUnique : ∀ z : S × A,
            ((MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ S × A).symm z) =
              fun _ ↦ z := by
          intro z
          ext i : 1
          fin_cases i
          rfl
        simp_rw [hpiUnique]
        change (∫⁻ a₁, f1 (s₁, a₁) ∂(π.kernel 1 (prefixToHistory ((fun _ ↦ (s₀, a₀)), s₁)))) =
          ∫⁻ z : S × A, f1 z
            ∂(Measure.dirac s₁).prod (((π.shift s₀ a₀).kernel 0) (initHistory s₁))
        rw [hprod1, hpi1, hdir1]

end TrajectoryStep

section CostRecursion

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [tsum_eq_add_tsum_ite 0]
  congr 1
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_)
  · refine le_trans ?_ (le_iSup _ ((s.erase 0).image Nat.pred))
    have hsub : ∀ x ∈ s, (if x = 0 then (0 : ℝ≥0∞) else f x) ≤
        ∑ n ∈ (s.erase 0).image Nat.pred, if n + 1 = x then f (n + 1) else 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        have hmem : x - 1 ∈ (s.erase 0).image Nat.pred :=
          Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩, rfl⟩
        have h1 : x - 1 + 1 = x := by omega
        calc
          f x = if (x - 1) + 1 = x then f ((x - 1) + 1) else 0 := by simp [h1]
          _ ≤ ∑ n ∈ (s.erase 0).image Nat.pred, if n + 1 = x then f (n + 1) else 0 :=
            Finset.single_le_sum (f := fun n ↦ if n + 1 = x then f (n + 1) else 0)
              (fun _ _ ↦ zero_le) hmem
    have hsum1 : (∑ x ∈ s, if x = 0 then (0 : ℝ≥0∞) else f x) ≤
        ∑ x ∈ s, ∑ n ∈ (s.erase 0).image Nat.pred, if n + 1 = x then f (n + 1) else 0 :=
      Finset.sum_le_sum hsub
    refine le_trans (by convert hsum1) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hite : ∀ x : ℕ, (if n + 1 = x then f (n + 1) else 0) =
        if x = n + 1 then f (n + 1) else 0 := fun x ↦ by
      by_cases h : x = n + 1 <;> simp [h, eq_comm]
    simp_rw [hite, Finset.sum_ite_eq']
    split_ifs <;> simp
  · refine le_trans ?_ (le_iSup _ (s.image Nat.succ))
    rw [Finset.sum_image Nat.succ_injective.injOn]
    simp

lemma measurable_discountedPolicyCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c)) (γ : ℝ≥0) (π : Policy S A) :
    Measurable (discountedPolicyCost Q c γ π) := by
  have hmeas : Measurable (fun ω : ℕ → S × A ↦
      ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω t).1 (ω t).2) :=
    Measurable.tsum fun t ↦ measurable_const.mul (hc.comp (measurable_pi_apply t))
  exact (Measure.measurable_lintegral hmeas).comp (measurable_strategicMeasure Q π)

lemma measurable_finiteHorizonPolicyCost (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c)) (π : Policy S A) (N : ℕ) :
    Measurable (fun s ↦ finiteHorizonPolicyCost Q c π s N) := by
  have hmeas : Measurable (fun ω : ℕ → S × A ↦
      ∑ t ∈ Finset.range N, c (ω t).1 (ω t).2) :=
    Finset.measurable_sum _ fun t _ ↦ hc.comp (measurable_pi_apply t)
  exact (Measure.measurable_lintegral hmeas).comp (measurable_strategicMeasure Q π)

/-- One-step Bellman decomposition of the $\gamma$-discounted policy cost $V_\gamma^\pi(s_0)$. -/
theorem discountedPolicyCost_step (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c)) (γ : ℝ≥0)
    (π : Policy S A) (s₀ : S) :
    discountedPolicyCost Q c γ π s₀ =
      ∫⁻ a₀, (c s₀ a₀ + (γ : ℝ≥0∞) *
        ∫⁻ s₁, discountedPolicyCost Q c γ (π.shift s₀ a₀) s₁ ∂(Q (s₀, a₀)))
        ∂(π.kernel 0 (initHistory s₀)) := by
  have hmeas : Measurable (fun ω : ℕ → S × A ↦
      ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω t).1 (ω t).2) :=
    Measurable.tsum fun t ↦ measurable_const.mul (hc.comp (measurable_pi_apply t))
  rw [discountedPolicyCost_def, strategicMeasure_lintegral_step Q π s₀ hmeas]
  refine lintegral_congr fun a₀ ↦ ?_
  have htsum : ∀ ω' : ℕ → S × A,
      (∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (consTraj (s₀, a₀) ω' t).1 (consTraj (s₀, a₀) ω' t).2) =
        c s₀ a₀ + (γ : ℝ≥0∞) * ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω' t).1 (ω' t).2 := by
    intro ω'
    rw [ennreal_tsum_eq_zero_add]
    simp only [pow_zero, one_mul, consTraj_zero, consTraj_succ]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ', mul_assoc]
  have hinner_meas : Measurable (fun s₁ : S ↦
      ∫⁻ ω', ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * c (ω' t).1 (ω' t).2
        ∂(strategicMeasure Q (π.shift s₀ a₀) s₁)) :=
    measurable_discountedPolicyCost Q hc γ (π.shift s₀ a₀)
  simp_rw [htsum, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmeas]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hinner_meas]
  rfl

@[simp]
lemma finiteHorizonPolicyCost_zero (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    (c : S → A → ℝ≥0∞) (π : Policy S A) (s₀ : S) :
    finiteHorizonPolicyCost Q c π s₀ 0 = 0 := by
  simp [finiteHorizonPolicyCost_def]

/-- One-step decomposition of the $N+1$-horizon cumulative policy cost. -/
theorem finiteHorizonPolicyCost_succ (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
    (π : Policy S A) (s₀ : S) (N : ℕ) :
    finiteHorizonPolicyCost Q c π s₀ (N + 1) =
      ∫⁻ a₀, (c s₀ a₀ +
        ∫⁻ s₁, finiteHorizonPolicyCost Q c (π.shift s₀ a₀) s₁ N ∂(Q (s₀, a₀)))
        ∂(π.kernel 0 (initHistory s₀)) := by
  have hmeas : Measurable (fun ω : ℕ → S × A ↦
      ∑ t ∈ Finset.range (N + 1), c (ω t).1 (ω t).2) :=
    Finset.measurable_sum _ fun t _ ↦ hc.comp (measurable_pi_apply t)
  rw [finiteHorizonPolicyCost_def, strategicMeasure_lintegral_step Q π s₀ hmeas]
  refine lintegral_congr fun a₀ ↦ ?_
  have hsum : ∀ ω' : ℕ → S × A,
      (∑ t ∈ Finset.range (N + 1), c (consTraj (s₀, a₀) ω' t).1 (consTraj (s₀, a₀) ω' t).2) =
        c s₀ a₀ + ∑ t ∈ Finset.range N, c (ω' t).1 (ω' t).2 := by
    intro ω'
    rw [Finset.sum_range_succ']
    simp [add_comm]
  simp_rw [hsum, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

@[simp]
lemma DetStationaryPolicy.toPolicy_shift (φ : DetStationaryPolicy S A) (s₀ : S) (a₀ : A) :
    φ.toPolicy.shift s₀ a₀ = φ.toPolicy := by
  cases φ
  congr 1

/-- One-step Bellman equation for a deterministic stationary policy $\varphi$. -/
theorem discountedPolicyCost_detStationary (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c)) (γ : ℝ≥0)
    (φ : DetStationaryPolicy S A) (s₀ : S) :
    discountedPolicyCost Q c γ φ.toPolicy s₀ =
      c s₀ (φ.act s₀) + (γ : ℝ≥0∞) *
        ∫⁻ s₁, discountedPolicyCost Q c γ φ.toPolicy s₁ ∂(Q (s₀, φ.act s₀)) := by
  rw [discountedPolicyCost_step Q hc γ φ.toPolicy s₀]
  have h0 : φ.toPolicy.kernel 0 (initHistory s₀) = Measure.dirac (φ.act s₀) :=
    Kernel.deterministic_apply (φ.measurable_act.comp measurable_snd) (initHistory s₀)
  have hm : Measurable (fun a₀ : A ↦ c s₀ a₀ + (γ : ℝ≥0∞) *
      ∫⁻ s₁, discountedPolicyCost Q c γ (φ.toPolicy.shift s₀ a₀) s₁ ∂(Q (s₀, a₀))) := by
    simp only [DetStationaryPolicy.toPolicy_shift]
    exact (hc.comp (measurable_const.prodMk measurable_id)).add
      ((measurable_const : Measurable fun _ : A ↦ (γ : ℝ≥0∞)).mul
        ((measurable_discountedPolicyCost Q hc γ φ.toPolicy).lintegral_kernel.comp
          (measurable_const.prodMk measurable_id)))
  rw [h0, lintegral_dirac' _ hm]
  simp

/-- One-step finite-horizon recursion for a deterministic stationary policy $\varphi$. -/
theorem finiteHorizonPolicyCost_detStationary_succ (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
    (φ : DetStationaryPolicy S A) (s₀ : S) (N : ℕ) :
    finiteHorizonPolicyCost Q c φ.toPolicy s₀ (N + 1) =
      c s₀ (φ.act s₀) +
        ∫⁻ s₁, finiteHorizonPolicyCost Q c φ.toPolicy s₁ N ∂(Q (s₀, φ.act s₀)) := by
  rw [finiteHorizonPolicyCost_succ Q hc φ.toPolicy s₀ N]
  have h0 : φ.toPolicy.kernel 0 (initHistory s₀) = Measure.dirac (φ.act s₀) :=
    Kernel.deterministic_apply (φ.measurable_act.comp measurable_snd) (initHistory s₀)
  have hm : Measurable (fun a₀ : A ↦ c s₀ a₀ +
      ∫⁻ s₁, finiteHorizonPolicyCost Q c (φ.toPolicy.shift s₀ a₀) s₁ N ∂(Q (s₀, a₀))) := by
    simp only [DetStationaryPolicy.toPolicy_shift]
    exact (hc.comp (measurable_const.prodMk measurable_id)).add
      ((measurable_finiteHorizonPolicyCost Q hc φ.toPolicy N).lintegral_kernel.comp
        (measurable_const.prodMk measurable_id))
  rw [h0, lintegral_dirac' _ hm]
  simp

end CostRecursion

section BellmanOperator

variable {X : Type*} [MeasurableSpace X]

/-- $\gamma$-discounted Bellman optimality operator $T_\gamma$ on $[0, \infty]$-valued functions
over the reduced Belief MDP state space $\mathbf{S} = \mathbf{X} \times \mathbb{N}_0$. -/
noncomputable def bellmanOp (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (v : BeliefState X → ℝ≥0∞)
    (s : BeliefState X) : ℝ≥0∞ :=
  iterKernelCost P s.2 F s.1 +
    min ((G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (s.1, s.2 + 1))
        ((G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, v (z, 0) ∂ν)

/-- Definitional formula for `bellmanOp`. -/
lemma bellmanOp_def (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (v : BeliefState X → ℝ≥0∞) :
    bellmanOp P ν F G γ v = fun s ↦
      iterKernelCost P s.2 F s.1 +
        min ((G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (s.1, s.2 + 1))
            ((G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, v (z, 0) ∂ν) := rfl

@[simp]
lemma bellmanOp_apply (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (v : BeliefState X → ℝ≥0∞) (x : X) (k : ℕ) :
    bellmanOp P ν F G γ v (x, k) =
      iterKernelCost P k F x +
        min ((G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (x, k + 1))
            ((G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, v (z, 0) ∂ν) := rfl

lemma bellmanOp_eq_inf_actions (P : Kernel X X) (ν : Measure X)
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) {v : BeliefState X → ℝ≥0∞}
    (hv : Measurable v) (x : X) (k : ℕ) :
    bellmanOp P ν F G γ v (x, k) =
      min (beliefStepCost P F G (x, k) .noIntervention +
            (γ : ℝ≥0∞) * ∫⁻ s', v s' ∂(beliefKernel ν ((x, k), .noIntervention)))
          (beliefStepCost P F G (x, k) .restart +
            (γ : ℝ≥0∞) * ∫⁻ s', v s' ∂(beliefKernel ν ((x, k), .restart))) := by
  rw [bellmanOp_apply, beliefStepCost_apply, beliefStepCost_apply,
    lintegral_beliefKernel_noIntervention ν hv x k,
    lintegral_beliefKernel_restart ν hv x k,
    add_min, add_assoc, add_assoc]

lemma measurable_bellmanOp (P : Kernel X X) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) {v : BeliefState X → ℝ≥0∞} (hv : Measurable v) :
    Measurable (bellmanOp P ν F G γ v) := by
  have h1 : Measurable (fun s : BeliefState X ↦ iterKernelCost P s.2 F s.1) := by
    have h0 : Measurable (fun p : ℕ × X ↦ iterKernelCost P p.1 F p.2) :=
      measurable_from_prod_countable_right fun k ↦ measurable_iterKernelCost P k hF
    exact h0.comp (measurable_snd.prodMk measurable_fst)
  have h2 : Measurable (fun s : BeliefState X ↦
      (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (s.1, s.2 + 1)) :=
    measurable_const.add
      (measurable_const.mul (hv.comp (measurable_fst.prodMk (measurable_snd.add_const 1))))
  have h3 : Measurable (fun _ : BeliefState X ↦
      (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, v (z, 0) ∂ν) :=
    measurable_const
  exact h1.add (h2.min h3)

lemma monotone_bellmanOp (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    Monotone (bellmanOp P ν F G γ) := by
  intro u v huv ⟨x, k⟩
  simp only [bellmanOp_apply]
  gcongr
  · exact huv (x, k + 1)
  · exact huv _

/-- Value iteration sequence $V^{(m)} := T_\gamma^m(0)$ initialized at $V^{(0)} \equiv 0$. -/
noncomputable def valueIter (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) : BeliefState X → ℝ≥0∞ :=
  (bellmanOp P ν F G γ)^[m] 0

@[simp]
lemma valueIter_zero (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    valueIter P ν F G γ 0 = 0 := rfl

@[simp]
lemma valueIter_succ (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) :
    valueIter P ν F G γ (m + 1) = bellmanOp P ν F G γ (valueIter P ν F G γ m) :=
  Function.iterate_succ_apply' _ m 0

lemma measurable_valueIter (P : Kernel X X) (ν : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) :
    Measurable (valueIter P ν F G γ m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    rw [valueIter_succ]
    exact measurable_bellmanOp P ν hF G γ ih

lemma monotone_valueIter (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    Monotone (valueIter P ν F G γ) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m with
  | zero => intro s; exact bot_le
  | succ m ih =>
    rw [valueIter_succ, valueIter_succ]
    exact monotone_bellmanOp P ν F G γ ih

/-- Every value-iteration iterate $V^{(m)}$ is a lower bound on $V_\gamma^\pi$ for all policies
$\pi$. -/
theorem valueIter_le_discountedPolicyCost (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0)
    (m : ℕ) (π : Policy (BeliefState X) RestartAction) (s : BeliefState X) :
    valueIter P ν F G γ m s ≤
      discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ π s := by
  induction m generalizing π s with
  | zero => exact bot_le
  | succ m ih =>
    rcases s with ⟨x, k⟩
    rw [valueIter_succ, bellmanOp_eq_inf_actions P ν F G γ (measurable_valueIter P ν hF G γ m) x k,
      discountedPolicyCost_step (beliefKernel ν) (measurable_beliefStepCost P hF G) γ π (x, k)]
    have hpt : ∀ a : RestartAction,
        min (beliefStepCost P F G (x, k) .noIntervention +
              (γ : ℝ≥0∞) * ∫⁻ s', valueIter P ν F G γ m s'
                ∂(beliefKernel ν ((x, k), .noIntervention)))
            (beliefStepCost P F G (x, k) .restart +
              (γ : ℝ≥0∞) * ∫⁻ s', valueIter P ν F G γ m s'
                ∂(beliefKernel ν ((x, k), .restart))) ≤
          beliefStepCost P F G (x, k) a + (γ : ℝ≥0∞) *
            ∫⁻ s₁, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
              (π.shift (x, k) a) s₁ ∂(beliefKernel ν ((x, k), a)) := by
      intro a
      have hsub : beliefStepCost P F G (x, k) a + (γ : ℝ≥0∞) *
            ∫⁻ s', valueIter P ν F G γ m s' ∂(beliefKernel ν ((x, k), a)) ≤
          beliefStepCost P F G (x, k) a + (γ : ℝ≥0∞) *
            ∫⁻ s₁, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
              (π.shift (x, k) a) s₁ ∂(beliefKernel ν ((x, k), a)) := by
        gcongr with s₁
        exact ih (π.shift (x, k) a) s₁
      cases a
      · exact (min_le_left _ _).trans hsub
      · exact (min_le_right _ _).trans hsub
    calc
      min _ _ = ∫⁻ _, min _ _ ∂(π.kernel 0 (initHistory (x, k))) := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ a₀, _ ∂(π.kernel 0 (initHistory (x, k))) := lintegral_mono hpt

/-- Continuity of $T_\gamma$ along the monotone value-iteration sequence $V^{(m)}$:
$T_\gamma(\sup_m V^{(m)}) = \sup_m V^{(m)}$. -/
theorem bellmanOp_iSup_valueIter (P : Kernel X X) (ν : Measure X)
    {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    bellmanOp P ν F G γ (⨆ m : ℕ, valueIter P ν F G γ m) = ⨆ m : ℕ, valueIter P ν F G γ m := by
  ext ⟨x, k⟩
  have hmono : Monotone (valueIter P ν F G γ) := monotone_valueIter P ν F G γ
  have hmeas : ∀ m, Measurable (valueIter P ν F G γ m) := measurable_valueIter P ν hF G γ
  simp only [bellmanOp_apply, iSup_apply]
  have hlint : (∫⁻ z, (⨆ m : ℕ, valueIter P ν F G γ m (z, 0)) ∂ν) =
      ⨆ m : ℕ, ∫⁻ z, valueIter P ν F G γ m (z, 0) ∂ν :=
    lintegral_iSup (f := fun m z ↦ valueIter P ν F G γ m (z, 0))
      (fun m ↦ (hmeas m).comp (measurable_id.prodMk measurable_const))
      (fun m n hmn z ↦ hmono hmn (z, 0))
  rw [hlint]
  let f : ℕ → ℝ≥0∞ := fun m ↦
    (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * valueIter P ν F G γ m (x, k + 1)
  let g : ℕ → ℝ≥0∞ := fun m ↦
    (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, valueIter P ν F G γ m (z, 0) ∂ν
  have hf_mono : Monotone f := fun m n hmn ↦ by
    dsimp only [f]; gcongr; exact hmono hmn _
  have hg_mono : Monotone g := fun m n hmn ↦ by
    dsimp only [g]; gcongr with z; exact hmono hmn _
  have hf_sup : (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * (⨆ m, valueIter P ν F G γ m (x, k + 1)) =
      ⨆ m, f m := by
    rw [ENNReal.mul_iSup, ENNReal.add_iSup]
  have hg_sup : (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * (⨆ m, ∫⁻ z, valueIter P ν F G γ m (z, 0) ∂ν) =
      ⨆ m, g m := by
    rw [ENNReal.mul_iSup, ENNReal.add_iSup]
  have hmin_sup : min (⨆ m, f m) (⨆ m, g m) = ⨆ m, min (f m) (g m) := by
    change (⨆ m, f m) ⊓ (⨆ n, g n) = ⨆ m, f m ⊓ g m
    rw [iSup_inf_eq]
    refine le_antisymm ?_ (iSup_le fun m ↦ le_iSup_of_le m (inf_le_inf_left (f m) (le_iSup g m)))
    refine iSup_le fun m ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun n ↦ ?_
    exact le_iSup_of_le (max m n)
      (inf_le_inf (hf_mono (le_max_left m n)) (hg_mono (le_max_right m n)))
  rw [hf_sup, hg_sup, hmin_sup, ENNReal.add_iSup]
  refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
  · refine iSup_le fun m ↦ ?_
    have hm : iterKernelCost P k F x + min (f m) (g m) = valueIter P ν F G γ (m + 1) (x, k) := by
      rw [valueIter_succ, bellmanOp_apply]
    rw [hm]
    exact le_iSup (fun n ↦ valueIter P ν F G γ n (x, k)) (m + 1)
  · cases m with
    | zero => exact bot_le
    | succ m =>
      have hm : valueIter P ν F G γ (m + 1) (x, k) =
          iterKernelCost P k F x + min (f m) (g m) := by
        rw [valueIter_succ, bellmanOp_apply]
      rw [hm]
      exact le_iSup (fun n ↦ iterKernelCost P k F x + min (f n) (g n)) m

/-- Canonical measurable greedy deterministic stationary policy selecting $r$ whenever
$G(r) + \gamma \int v(z, 0)\,\nu(dz) \le G(n) + \gamma v(x, k + 1)$ and $n$ otherwise. -/
noncomputable def bellmanSelector (ν : Measure X)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) {v : BeliefState X → ℝ≥0∞} (hv : Measurable v) :
    DetStationaryPolicy (BeliefState X) RestartAction where
  act s := if (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * ∫⁻ z, v (z, 0) ∂ν ≤
      (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (s.1, s.2 + 1)
    then .restart else .noIntervention
  measurable_act := by
    have hR : Measurable (fun s : BeliefState X ↦
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) * v (s.1, s.2 + 1)) :=
      measurable_const.add
        (measurable_const.mul (hv.comp (measurable_fst.prodMk (measurable_snd.add_const 1))))
    exact Measurable.ite (measurableSet_le measurable_const hR) measurable_const measurable_const

lemma bellmanSelector_attains (P : Kernel X X) (ν : Measure X)
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) {v : BeliefState X → ℝ≥0∞}
    (hv : Measurable v) (s : BeliefState X) :
    beliefStepCost P F G s ((bellmanSelector ν G γ hv).act s) +
      (γ : ℝ≥0∞) * ∫⁻ s', v s' ∂(beliefKernel ν (s, (bellmanSelector ν G γ hv).act s)) =
    bellmanOp P ν F G γ v s := by
  rcases s with ⟨x, k⟩
  dsimp only [bellmanSelector]
  split_ifs with h
  · rw [beliefStepCost_apply, lintegral_beliefKernel_restart ν hv x k, bellmanOp_apply,
      min_eq_right h, add_assoc]
  · rw [beliefStepCost_apply, lintegral_beliefKernel_noIntervention ν hv x k, bellmanOp_apply,
      min_eq_left (le_of_not_ge h), add_assoc]

/-- Any measurable stationary policy $\varphi$ satisfying $c(s, \varphi(s)) + \gamma \int v(s')
Q(ds' \mid s, \varphi(s)) \le v(s)$ for all $s$ has discounted cost $V_\gamma^\varphi(s) \le v(s)$.
-/
theorem discountedPolicyCost_le_of_superharmonic (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) (φ : DetStationaryPolicy (BeliefState X) RestartAction)
    {v : BeliefState X → ℝ≥0∞}
    (hsuper : ∀ s : BeliefState X,
      beliefStepCost P F G s (φ.act s) +
        (γ : ℝ≥0∞) * ∫⁻ s', v s' ∂(beliefKernel ν (s, φ.act s)) ≤ v s)
    (s : BeliefState X) :
    discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ φ.toPolicy s ≤ v s := by
  have hfin : ∀ N : ℕ, ∀ s₀ : BeliefState X,
      (∫⁻ ω, ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
        beliefStepCost P F G (ω t).1 (ω t).2
        ∂(strategicMeasure (beliefKernel ν) φ.toPolicy s₀)) ≤ v s₀ := by
    intro N
    induction N with
    | zero => intro s₀; simp
    | succ N ih =>
      intro s₀
      have hmeasN : Measurable (fun ω : ℕ → BeliefState X × RestartAction ↦
          ∑ t ∈ Finset.range (N + 1), (γ : ℝ≥0∞) ^ t *
            beliefStepCost P F G (ω t).1 (ω t).2) :=
        Finset.measurable_sum _ fun t _ ↦
          measurable_const.mul ((measurable_beliefStepCost P hF G).comp (measurable_pi_apply t))
      rw [strategicMeasure_lintegral_step (beliefKernel ν) φ.toPolicy s₀ hmeasN]
      have h0 : φ.toPolicy.kernel 0 (initHistory s₀) = Measure.dirac (φ.act s₀) :=
        Kernel.deterministic_apply (φ.measurable_act.comp measurable_snd) (initHistory s₀)
      have hsum : ∀ ω' : ℕ → BeliefState X × RestartAction,
          (∑ t ∈ Finset.range (N + 1), (γ : ℝ≥0∞) ^ t *
            beliefStepCost P F G (consTraj (s₀, φ.act s₀) ω' t).1
              (consTraj (s₀, φ.act s₀) ω' t).2) =
            beliefStepCost P F G s₀ (φ.act s₀) + (γ : ℝ≥0∞) *
              ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
                beliefStepCost P F G (ω' t).1 (ω' t).2 := by
        intro ω'
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, consTraj_zero, consTraj_succ, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ', mul_assoc]
      have ht : Measurable (fun ω' : ℕ → BeliefState X × RestartAction ↦
          ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
            beliefStepCost P F G (ω' t).1 (ω' t).2) :=
        Finset.measurable_sum _ fun t _ ↦
          measurable_const.mul ((measurable_beliefStepCost P hF G).comp (measurable_pi_apply t))
      have hmeas_tail : Measurable (fun s₁ : BeliefState X ↦
          ∫⁻ ω', ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
            beliefStepCost P F G (ω' t).1 (ω' t).2
            ∂(strategicMeasure (beliefKernel ν) φ.toPolicy s₁)) :=
        (Measure.measurable_lintegral ht).comp
          (measurable_strategicMeasure (beliefKernel ν) φ.toPolicy)
      have hdirac_meas : Measurable (fun a₀ : RestartAction ↦
          ∫⁻ s₁, ∫⁻ ω', ∑ t ∈ Finset.range (N + 1), (γ : ℝ≥0∞) ^ t *
            beliefStepCost P F G (consTraj (s₀, a₀) ω' t).1
              (consTraj (s₀, a₀) ω' t).2
            ∂(strategicMeasure (beliefKernel ν) (φ.toPolicy.shift s₀ a₀) s₁)
            ∂(beliefKernel ν (s₀, a₀))) :=
        measurable_of_countable _
      rw [h0, lintegral_dirac' _ hdirac_meas]
      simp only [DetStationaryPolicy.toPolicy_shift]
      simp_rw [hsum, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ ht]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hmeas_tail]
      calc
        beliefStepCost P F G s₀ (φ.act s₀) + (γ : ℝ≥0∞) *
            ∫⁻ s₁, _ ∂(beliefKernel ν (s₀, φ.act s₀))
          ≤ beliefStepCost P F G s₀ (φ.act s₀) + (γ : ℝ≥0∞) *
              ∫⁻ s₁, v s₁ ∂(beliefKernel ν (s₀, φ.act s₀)) := by
            gcongr with s₁
            exact ih s₁
        _ ≤ v s₀ := hsuper s₀
  rw [discountedPolicyCost_def]
  have htsum : (fun ω : ℕ → BeliefState X × RestartAction ↦
      ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * beliefStepCost P F G (ω t).1 (ω t).2) =
      fun ω : ℕ → BeliefState X × RestartAction ↦
        ⨆ N : ℕ, ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t * beliefStepCost P F G (ω t).1 (ω t).2 := by
    ext ω
    exact ENNReal.tsum_eq_iSup_nat
  rw [htsum]
  refine (lintegral_iSup
      (f := fun N (ω : ℕ → BeliefState X × RestartAction) ↦
        ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t * beliefStepCost P F G (ω t).1 (ω t).2)
      ?_ ?_).trans_le (iSup_le fun N ↦ hfin N s)
  · intro N
    exact Finset.measurable_sum _ fun t _ ↦
      measurable_const.mul ((measurable_beliefStepCost P hF G).comp (measurable_pi_apply t))
  · intro m n hmn ω
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- Value iteration convergence (`FeinbergORL:2021`, Theorem 3.1): for every $\gamma \in (0, 1]$ and
$(x, k) \in \mathbf{S}$, $V_\gamma(x, k) = \sup_{m \ge 0} V^{(m)}(x, k)$. -/
theorem optimalDiscountedValue_eq_iSup_valueIter (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) (s : BeliefState X) :
    optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ s =
      ⨆ m : ℕ, valueIter P ν F G γ m s := by
  refine le_antisymm ?_ (le_iInf fun π ↦ iSup_le fun m ↦
    valueIter_le_discountedPolicyCost P ν hF G γ m π s)
  let vStar : BeliefState X → ℝ≥0∞ := fun s₀ ↦ ⨆ m : ℕ, valueIter P ν F G γ m s₀
  have hvStar : Measurable vStar :=
    Measurable.iSup (ι := ℕ) fun m ↦ measurable_valueIter P ν hF G γ m
  have hvStar_eq : vStar = ⨆ m : ℕ, valueIter P ν F G γ m := by
    ext s₀
    exact iSup_apply.symm
  let φStar := bellmanSelector ν G γ hvStar
  have hfix : bellmanOp P ν F G γ vStar = vStar := by
    rw [hvStar_eq]
    exact bellmanOp_iSup_valueIter P ν hF G γ
  have hle : discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ φStar.toPolicy s ≤
      vStar s := by
    refine discountedPolicyCost_le_of_superharmonic P ν hF G γ φStar (fun s₀ ↦ ?_) s
    rw [bellmanSelector_attains, hfix]
  exact (iInf_le _ φStar.toPolicy).trans hle

lemma measurable_optimalDiscountedValue (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) :
    Measurable (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ) := by
  have heq : optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ =
      fun s ↦ ⨆ m : ℕ, valueIter P ν F G γ m s := by
    ext s
    exact optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ s
  rw [heq]
  exact Measurable.iSup (ι := ℕ) fun m ↦ measurable_valueIter P ν hF G γ m

/-- Bellman optimality equation (`eq:Bellman_xk`):
$V_\gamma = T_\gamma V_\gamma$ for all $\gamma \in (0, 1]$. -/
theorem bellman_eq_optimalDiscountedValue (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) :
    bellmanOp P ν F G γ (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ) =
      optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ := by
  have heq : optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ =
      ⨆ m : ℕ, valueIter P ν F G γ m := by
    ext s
    rw [optimalDiscountedValue_eq_iSup_valueIter P ν hF G γ s, iSup_apply]
  rw [heq]
  exact bellmanOp_iSup_valueIter P ν hF G γ

/-- Expected post-restart optimal discounted value $V_{0,\gamma} := \int_{\mathbf{X}}
V_\gamma(z, 0)\,\nu(dz)$. -/
noncomputable def restartValue0 (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (z, 0) ∂ν

/-- Definitional formula for `restartValue0`. -/
lemma restartValue0_def (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    restartValue0 P ν F G γ =
      ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (z, 0) ∂ν := rfl

/-- Restart continuation threshold value $A(\gamma) := G(r) + \gamma V_{0,\gamma}$ (`eq:A_def`).
-/
noncomputable def restartDiscountedCost (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) : ℝ≥0∞ :=
  (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * restartValue0 P ν F G γ

/-- Definitional formula for `restartDiscountedCost`. -/
lemma restartDiscountedCost_def (P : Kernel X X) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0) (γ : ℝ≥0) :
    restartDiscountedCost P ν F G γ =
      (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) * restartValue0 P ν F G γ := rfl

/-- Simplified Bellman equation (`eq:Bellman_xk_simplified`):
$V_\gamma(x, k) = (P^k F)(x) + \min\{G(n) + \gamma V_\gamma(x, k+1), A(\gamma)\}$. -/
theorem optimalDiscountedValue_bellman_apply (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) (x : X) (k : ℕ) :
    optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k) =
      iterKernelCost P k F x +
        min ((G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
              optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1))
            (restartDiscountedCost P ν F G γ) := by
  have hb := congrFun (bellman_eq_optimalDiscountedValue P ν hF G γ) (x, k)
  simpa only [bellmanOp_apply, restartDiscountedCost_def, restartValue0_def] using hb.symm

/-- Verification theorem: any deterministic stationary policy $\varphi$ that selects a Bellman
minimizer at every state $(x, k) \in \mathbf{S}$ is $\gamma$-discounted optimal. -/
theorem isDiscountedOptimal_of_attains_bellmanMin (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) (φ : DetStationaryPolicy (BeliefState X) RestartAction)
    (hatt : ∀ (x : X) (k : ℕ),
      (φ.act (x, k) = .noIntervention →
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1) ≤
        restartDiscountedCost P ν F G γ) ∧
      (φ.act (x, k) = .restart →
        restartDiscountedCost P ν F G γ ≤
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, k + 1))) :
    IsDiscountedOptimal (beliefKernel ν) (beliefStepCost P F G) γ φ.toPolicy := by
  intro s
  have hv := measurable_optimalDiscountedValue P ν hF G γ
  refine le_antisymm ?_ (iInf_le _ φ.toPolicy)
  refine discountedPolicyCost_le_of_superharmonic P ν hF G γ φ (fun ⟨x, k⟩ ↦ ?_) s
  rw [optimalDiscountedValue_bellman_apply P ν hF G γ x k]
  cases ha : φ.act (x, k)
  · rw [beliefStepCost_apply, lintegral_beliefKernel_noIntervention ν hv x k, add_assoc,
      min_eq_left ((hatt x k).1 ha)]
  · rw [beliefStepCost_apply, lintegral_beliefKernel_restart ν hv x k, add_assoc,
      min_eq_right ((hatt x k).2 ha), restartDiscountedCost_def, restartValue0_def]

end BellmanOperator

section PolicyEvaluation

variable {X : Type*} [MeasurableSpace X]

/-- Closed-form $\gamma$-discounted cost of the always-$n$ policy $\varphi^n$ (`Kostia2026Eqn01`):
$V_\gamma^{\varphi^n}(x, k) = \sum_{t=0}^\infty \gamma^t ((P^{k+t} F)(x) + G(n))$. -/
theorem discountedPolicyCost_alwaysNoIntervention (P : Kernel X X) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) (G : RestartAction → ℝ≥0)
    (γ : ℝ≥0) (x : X) (k : ℕ) :
    discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
        alwaysNoInterventionPolicy.toPolicy (x, k) =
      ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (iterKernelCost P (k + t) F x + (G .noIntervention : ℝ≥0∞)) := by
  have hv := measurable_discountedPolicyCost (beliefKernel ν)
    (measurable_beliefStepCost P hF G) γ alwaysNoInterventionPolicy.toPolicy
  have hstep : ∀ n : ℕ, ∀ j : ℕ,
      discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
        alwaysNoInterventionPolicy.toPolicy (x, j) =
      (∑ t ∈ Finset.range n, (γ : ℝ≥0∞) ^ t *
        (iterKernelCost P (j + t) F x + (G .noIntervention : ℝ≥0∞))) +
      (γ : ℝ≥0∞) ^ n * discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
        alwaysNoInterventionPolicy.toPolicy (x, j + n) := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [ih j, discountedPolicyCost_detStationary (beliefKernel ν)
        (measurable_beliefStepCost P hF G) γ alwaysNoInterventionPolicy (x, j + n)]
      have hact : alwaysNoInterventionPolicy.act (x, j + n) = .noIntervention := rfl
      rw [hact, beliefStepCost_apply, lintegral_beliefKernel_noIntervention ν hv x (j + n),
        mul_add, ← add_assoc, Finset.sum_range_succ, pow_succ', Nat.add_assoc]
      ring
  by_cases hγ0 : γ = 0
  · subst hγ0
    have h0 := hstep 1 k
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      ENNReal.coe_zero, pow_one, zero_mul, add_zero] at h0
    rw [h0, ennreal_tsum_eq_zero_add]
    simp
  · refine le_antisymm ?_ ?_
    · let w : BeliefState X → ℝ≥0∞ := fun s ↦
        ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (iterKernelCost P (s.2 + t) F s.1 + (G .noIntervention : ℝ≥0∞))
      have hw_meas : Measurable w := by
        refine Measurable.tsum fun t ↦ measurable_const.mul ?_
        have h0 : Measurable (fun p : ℕ × X ↦ iterKernelCost P p.1 F p.2) :=
          measurable_from_prod_countable_right fun m ↦ measurable_iterKernelCost P m hF
        exact (h0.comp ((measurable_snd.add_const t).prodMk measurable_fst)).add measurable_const
      have hw_super : ∀ s : BeliefState X,
          beliefStepCost P F G s (alwaysNoInterventionPolicy.act s) +
            (γ : ℝ≥0∞) * ∫⁻ s', w s' ∂(beliefKernel ν (s, alwaysNoInterventionPolicy.act s)) ≤
          w s := by
        intro ⟨y, j⟩
        have hact : alwaysNoInterventionPolicy.act (y, j) = .noIntervention := rfl
        rw [hact, beliefStepCost_apply, lintegral_beliefKernel_noIntervention ν hw_meas y j]
        simp only [w]
        rw [ennreal_tsum_eq_zero_add
          (fun t : ℕ ↦ (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (j + t) F y + (G .noIntervention : ℝ≥0∞)))]
        simp only [pow_zero, one_mul, Nat.add_zero]
        gcongr
        calc
          (γ : ℝ≥0∞) * ∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (j + 1 + t) F y + (G .noIntervention : ℝ≥0∞))
            = ∑' t : ℕ, (γ : ℝ≥0∞) * ((γ : ℝ≥0∞) ^ t *
                (iterKernelCost P (j + 1 + t) F y + (G .noIntervention : ℝ≥0∞))) :=
              ENNReal.tsum_mul_left.symm
          _ ≤ ∑' t : ℕ, (γ : ℝ≥0∞) ^ (t + 1) *
                (iterKernelCost P (j + (t + 1)) F y + (G .noIntervention : ℝ≥0∞)) := by
              refine le_of_eq (tsum_congr fun t ↦ ?_)
              rw [pow_succ', mul_assoc, show j + 1 + t = j + (t + 1) by omega]
      exact discountedPolicyCost_le_of_superharmonic P ν hF G γ alwaysNoInterventionPolicy
        hw_super (x, k)
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun sFin ↦ ?_
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range sFin
      calc
        ∑ t ∈ sFin, (γ : ℝ≥0∞) ^ t * (iterKernelCost P (k + t) F x + (G .noIntervention : ℝ≥0∞))
          ≤ ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (k + t) F x + (G .noIntervention : ℝ≥0∞)) :=
            Finset.sum_le_sum_of_subset hN
        _ ≤ (∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (k + t) F x + (G .noIntervention : ℝ≥0∞))) +
            (γ : ℝ≥0∞) ^ N * discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
              alwaysNoInterventionPolicy.toPolicy (x, k + N) := le_self_add
        _ = discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
              alwaysNoInterventionPolicy.toPolicy (x, k) := (hstep N k).symm

/-- One-cycle expected $\gamma$-discounted cost $B_m(\gamma)$ under the periodic $m$-step
restart policy $\varphi^{(m)}$ starting from initial distribution $\nu$. -/
noncomputable def periodicCycleCost (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (m + 1), (γ : ℝ≥0∞) ^ j * ∫⁻ z, iterKernelCost P j F z ∂ν) +
    (∑ j ∈ Finset.range m, (γ : ℝ≥0∞) ^ j * (G .noIntervention : ℝ≥0∞)) +
    (γ : ℝ≥0∞) ^ m * (G .restart : ℝ≥0∞)

/-- Definitional formula for `periodicCycleCost`. -/
lemma periodicCycleCost_def (P : Kernel X X) (ν : Measure X) (F : X → ℝ≥0∞)
    (G : RestartAction → ℝ≥0) (γ : ℝ≥0) (m : ℕ) :
    periodicCycleCost P ν F G γ m =
      (∑ j ∈ Finset.range (m + 1), (γ : ℝ≥0∞) ^ j * ∫⁻ z, iterKernelCost P j F z ∂ν) +
        (∑ j ∈ Finset.range m, (γ : ℝ≥0∞) ^ j * (G .noIntervention : ℝ≥0∞)) +
        (γ : ℝ≥0∞) ^ m * (G .restart : ℝ≥0∞) := rfl

/-- Cycle renewal identity (`eq:Jm_def`): for $\gamma \in [0, 1)$ and bounded $F$,
$(1 - \gamma^{m+1}) \int_{\mathbf{X}} V_\gamma^{\varphi^{(m)}}(x, 0)\,\nu(dx) = B_m(\gamma)$. -/
theorem lintegral_nu_periodicRestart_mul_eq (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F)
    {M : ℝ≥0} (hFM : ∀ x : X, F x ≤ M) (G : RestartAction → ℝ≥0)
    {γ : ℝ≥0} (hγ : γ < 1) (m : ℕ) :
    (1 - (γ : ℝ≥0∞) ^ (m + 1)) *
      (∫⁻ x, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
        (periodicRestartPolicy m).toPolicy (x, 0) ∂ν) =
      periodicCycleCost P ν F G γ m := by
  have hPj : ∀ j : ℕ, IsMarkovKernel (P ^ j) := fun j ↦ by
    induction j with
    | zero =>
      rw [pow_zero]
      change IsMarkovKernel Kernel.id
      infer_instance
    | succ j ih =>
      rw [pow_succ]
      exact Kernel.IsMarkovKernel.comp (P ^ j) P
  let φm : DetStationaryPolicy (BeliefState X) RestartAction := periodicRestartPolicy m
  let Vm := discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ φm.toPolicy
  have hVm : Measurable Vm :=
    measurable_discountedPolicyCost (beliefKernel ν)
      (measurable_beliefStepCost P hF G) γ φm.toPolicy
  have hunroll : ∀ j : ℕ, j ≤ m → ∀ x : X,
      Vm (x, 0) =
        (∑ i ∈ Finset.range j, (γ : ℝ≥0∞) ^ i *
          (iterKernelCost P i F x + (G .noIntervention : ℝ≥0∞))) +
        (γ : ℝ≥0∞) ^ j * Vm (x, j) := by
    intro j
    induction j with
    | zero => intro _ x; simp
    | succ j ih =>
      intro hjm x
      rw [ih (Nat.le_of_succ_le hjm) x]
      dsimp only [Vm]
      rw [discountedPolicyCost_detStationary (beliefKernel ν)
        (measurable_beliefStepCost P hF G) γ φm (x, j)]
      have hact : φm.act (x, j) = .noIntervention :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hact, beliefStepCost_apply, lintegral_beliefKernel_noIntervention ν hVm x j,
        mul_add, ← add_assoc, Finset.sum_range_succ, pow_succ']
      ring
  have hrestart : ∀ x : X,
      Vm (x, m) = iterKernelCost P m F x + (G .restart : ℝ≥0∞) +
        (γ : ℝ≥0∞) * ∫⁻ z, Vm (z, 0) ∂ν := by
    intro x
    dsimp only [Vm]
    rw [discountedPolicyCost_detStationary (beliefKernel ν)
      (measurable_beliefStepCost P hF G) γ φm (x, m)]
    have hact : φm.act (x, m) = .restart :=
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    rw [hact, beliefStepCost_apply, lintegral_beliefKernel_restart ν hVm x m, add_assoc]
  have hpoint : ∀ x : X,
      Vm (x, 0) =
        ((∑ j ∈ Finset.range (m + 1), (γ : ℝ≥0∞) ^ j * iterKernelCost P j F x) +
         (∑ j ∈ Finset.range m, (γ : ℝ≥0∞) ^ j * (G .noIntervention : ℝ≥0∞)) +
         (γ : ℝ≥0∞) ^ m * (G .restart : ℝ≥0∞)) +
        (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ z, Vm (z, 0) ∂ν := by
    intro x
    rw [hunroll m le_rfl x, hrestart x, Finset.sum_range_succ]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [pow_succ']
    ring
  have hsum_int : ∀ n : ℕ,
      (∫⁻ x, ∑ j ∈ Finset.range n, (γ : ℝ≥0∞) ^ j * iterKernelCost P j F x ∂ν) =
        ∑ j ∈ Finset.range n, (γ : ℝ≥0∞) ^ j * ∫⁻ z, iterKernelCost P j F z ∂ν := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [lintegral_add_right
            (f := fun y ↦ ∑ j ∈ Finset.range n, (γ : ℝ≥0∞) ^ j * iterKernelCost P j F y)
            (g := fun y ↦ (γ : ℝ≥0∞) ^ n * iterKernelCost P n F y)
            (measurable_const.mul (measurable_iterKernelCost P n hF)),
        lintegral_const_mul _ (measurable_iterKernelCost P n hF), ih]
  have hint : ∫⁻ x, Vm (x, 0) ∂ν =
      periodicCycleCost P ν F G γ m + (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ z, Vm (z, 0) ∂ν := by
    calc
      ∫⁻ x, Vm (x, 0) ∂ν = ∫⁻ x, _ ∂ν := lintegral_congr hpoint
      _ = (∫⁻ x, ((∑ j ∈ Finset.range (m + 1), (γ : ℝ≥0∞) ^ j * iterKernelCost P j F x) +
            (∑ j ∈ Finset.range m, (γ : ℝ≥0∞) ^ j * (G .noIntervention : ℝ≥0∞)) +
            (γ : ℝ≥0∞) ^ m * (G .restart : ℝ≥0∞)) ∂ν) +
          (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ z, Vm (z, 0) ∂ν := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = periodicCycleCost P ν F G γ m + (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ z, Vm (z, 0) ∂ν := by
        congr 1
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
          lintegral_const, lintegral_const, measure_univ, mul_one, mul_one, hsum_int]
        rfl
  have hB_lt_top : periodicCycleCost P ν F G γ m < ⊤ := by
    have hiter_le : ∀ j : ℕ, ∫⁻ z, iterKernelCost P j F z ∂ν ≤ M := by
      intro j
      have : IsMarkovKernel (P ^ j) := hPj j
      calc
        ∫⁻ z, iterKernelCost P j F z ∂ν ≤ ∫⁻ _, (M : ℝ≥0∞) ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          calc
            iterKernelCost P j F z ≤ ∫⁻ _, (M : ℝ≥0∞) ∂((P ^ j) z) := lintegral_mono hFM
            _ = M := by rw [lintegral_const, measure_univ, mul_one]
        _ = M := by rw [lintegral_const, measure_univ, mul_one]
    dsimp only [periodicCycleCost]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
    · refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
        ((hiter_le j).trans_lt ENNReal.coe_lt_top)
    · refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.coe_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.coe_lt_top
  have hJ_lt_top : ∫⁻ x, Vm (x, 0) ∂ν < ⊤ := by
    let cbar : ℝ≥0 := M + max (G .noIntervention) (G .restart)
    have hc_le : ∀ s a, beliefStepCost P F G s a ≤ cbar := by
      intro ⟨y, j⟩ a
      have : IsMarkovKernel (P ^ j) := hPj j
      rw [beliefStepCost_apply]
      have hy : iterKernelCost P j F y ≤ M := by
        calc
          iterKernelCost P j F y ≤ ∫⁻ _, (M : ℝ≥0∞) ∂((P ^ j) y) := lintegral_mono hFM
          _ = M := by rw [lintegral_const, measure_univ, mul_one]
      have ha : (G a : ℝ≥0∞) ≤ (max (G .noIntervention) (G .restart) : ℝ≥0) := by
        cases a <;> exact ENNReal.coe_le_coe.mpr (by simp)
      calc
        iterKernelCost P j F y + G a ≤ (M : ℝ≥0∞) + (max (G .noIntervention) (G .restart) : ℝ≥0) :=
          add_le_add hy ha
        _ = cbar := by simp [cbar]
    have hVm_le : ∀ s, Vm s ≤ (cbar : ℝ≥0∞) * (1 - (γ : ℝ≥0∞))⁻¹ := by
      intro s
      calc
        Vm s ≤ ∫⁻ _, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (cbar : ℝ≥0∞)
            ∂(strategicMeasure (beliefKernel ν) φm.toPolicy s) :=
          lintegral_mono fun ω ↦ tsum_le_tsum fun t ↦ mul_le_mul_right (hc_le _ _) _
        _ = ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (cbar : ℝ≥0∞) := by
          rw [lintegral_const, measure_univ, mul_one]
        _ = (cbar : ℝ≥0∞) * ∑' t : ℕ, (γ : ℝ≥0∞) ^ t := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun t ↦ mul_comm _ _
        _ = (cbar : ℝ≥0∞) * (1 - (γ : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.tsum_geometric]
    calc
      ∫⁻ x, Vm (x, 0) ∂ν ≤ ∫⁻ _, (cbar : ℝ≥0∞) * (1 - (γ : ℝ≥0∞))⁻¹ ∂ν :=
        lintegral_mono fun x ↦ hVm_le (x, 0)
      _ = (cbar : ℝ≥0∞) * (1 - (γ : ℝ≥0∞))⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.coe_lt_one_iff.mpr hγ)))
  have hpow_le_one : (γ : ℝ≥0∞) ^ (m + 1) ≤ 1 :=
    pow_le_one₀ zero_le (ENNReal.coe_le_one_iff.mpr (le_of_lt hγ))
  have h1sub : (1 - (γ : ℝ≥0∞) ^ (m + 1)) + (γ : ℝ≥0∞) ^ (m + 1) = 1 :=
    tsub_add_cancel_of_le hpow_le_one
  have hsplit : ∫⁻ x, Vm (x, 0) ∂ν =
      (1 - (γ : ℝ≥0∞) ^ (m + 1)) * ∫⁻ x, Vm (x, 0) ∂ν +
      (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ x, Vm (x, 0) ∂ν := by
    rw [← add_mul, h1sub, one_mul]
  have hcancel : (1 - (γ : ℝ≥0∞) ^ (m + 1)) * ∫⁻ x, Vm (x, 0) ∂ν +
      (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ x, Vm (x, 0) ∂ν =
      periodicCycleCost P ν F G γ m + (γ : ℝ≥0∞) ^ (m + 1) * ∫⁻ x, Vm (x, 0) ∂ν :=
    hsplit.symm.trans hint
  change (1 - (γ : ℝ≥0∞) ^ (m + 1)) * ∫⁻ x, Vm (x, 0) ∂ν = periodicCycleCost P ν F G γ m
  exact (ENNReal.add_left_inj
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hJ_lt_top.ne)).mp hcancel

end PolicyEvaluation

end Papers.arxiv_2608_10936
