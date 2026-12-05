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

public import «Papers».arxiv_2608_01151.AugDefs

/-!
# Weak Duality and Convexity of the Perturbation Function

Weak duality $D^\star(s_0) \le V^\star(s_0)$, basic properties of the extended-real perturbation
function $P_{s_0}(\eta)$, and convexity of the epigraph of $P_{s_0}$ via Bayes-weighted
trajectory mixtures.

## Main declarations

- **Weak duality & perturbation properties**: `weak_dualityₑ`, `perturbFnₑ_nonneg`,
  `perturbFnₑ_ne_bot`, `perturbFnₑ_antitone`, `perturbFnₑ_eq_top_of_lt_neg_eps`,
  `augValₑ_lt_top`, `perturbFnₑ_lt_top_of_nonneg`, `notMem_augFeasibleSet_of_dualValₑ_eq_top`.
- **Policy mixtures & convexity**: `mixAugPolicy`, `augTrajLaw_mixAugPolicy`,
  `augCostₑ_mixAugPolicy`, `augRisk_mixAugPolicy`, `convex_epigraph_perturbFnₑ`.

## Source correspondence

`root.tex`: `\label{sec:duality}`, `\label{cc_ocp_aug}`,
`\label{eq:lagrangian}`, `\label{dual}`, `\label{perturbed}`, `\label{prop:strong_duality}`,
`\label{eq:convergence1}`–`\label{eq:convergence4}`.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Weak Duality and Perturbation Function Properties -/

section WeakDualityAndPerturb
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Weak duality $D^\star(s_0) \le V^\star(s_0)$ for all augmented states $s_0$. -/
theorem weak_dualityₑ (s₀ : AugState n) : dualValₑ ocp s₀ ≤ augValₑ ocp s₀ := by
  rw [dualValₑ_apply, augValₑ_def]
  refine iSup₂_le fun lam hlam ↦ le_iInf₂ fun π hπ ↦ ?_
  rw [dualFnₑ_apply]
  refine (iInf_le _ π).trans ?_
  rw [lagrangianₑ_apply]
  have hmul : ((lam * (augRisk ocp s₀ π - ocp.eps) : ℝ) : EReal) ≤ 0 :=
    EReal.coe_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hπ))
  exact (add_le_add_right hmul _).trans_eq (add_zero _)

/-- Nonnegativity $0 \le P_{s_0}(\eta)$ of the perturbation function. -/
lemma perturbFnₑ_nonneg (s₀ : AugState n) (eta : ℝ) : 0 ≤ perturbFnₑ ocp s₀ eta := by
  rw [perturbFnₑ_apply]
  exact le_iInf₂ fun π _ ↦ augCostₑ_nonneg ocp s₀ π

/-- The perturbation function never takes the value $\bot$. -/
lemma perturbFnₑ_ne_bot (s₀ : AugState n) (eta : ℝ) : perturbFnₑ ocp s₀ eta ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (perturbFnₑ_nonneg ocp s₀ eta))

/-- Antitonicity of the perturbation function $\eta \mapsto P_{s_0}(\eta)$. -/
theorem perturbFnₑ_antitone (s₀ : AugState n) : Antitone (perturbFnₑ ocp s₀) := by
  intro eta₁ eta₂ heta
  simp only [perturbFnₑ_apply]
  exact le_iInf₂ fun π hπ ↦ iInf₂_le π (hπ.trans (add_le_add_right heta _))

/-- For $\eta < -\varepsilon$, no policy satisfies $V^\pi_{\mathrm{risk}}(s_0) \le \varepsilon +
\eta$, so $P_{s_0}(\eta) = \top$. -/
theorem perturbFnₑ_eq_top_of_lt_neg_eps {s₀ : AugState n} {eta : ℝ} (heta : eta < -ocp.eps) :
    perturbFnₑ ocp s₀ eta = ⊤ := by
  rw [perturbFnₑ_apply, eq_top_iff]
  refine le_iInf₂ fun π hπ ↦ False.elim ?_
  have hr := augRisk_nonneg ocp s₀ π
  linarith

/-- Finiteness of the primal optimal value $V^\star(s_0) < \top$ on feasible states under
bounded stage cost. -/
theorem augValₑ_lt_top [IsBoundedStageCost ocp] {s₀ : AugState n} (hs₀ : s₀ ∈ augFeasibleSet ocp) :
    augValₑ ocp s₀ < ⊤ := by
  obtain ⟨π, hπ⟩ := (mem_augFeasibleSet_iff ocp s₀).mp hs₀
  rw [augValₑ_def]
  exact (iInf₂_le π ((mem_augFeasiblePolicies_iff ocp s₀ π).mp hπ)).trans_lt
    (augCostₑ_lt_top ocp s₀ π)

/-- Finiteness $P_{s_0}(\eta) < \top$ for all $\eta \ge 0$ whenever $s_0 \in
\mathcal{S}_{\mathrm{feas}}$ and stage cost is bounded. -/
theorem perturbFnₑ_lt_top_of_nonneg [IsBoundedStageCost ocp] {s₀ : AugState n}
    (hs₀ : s₀ ∈ augFeasibleSet ocp) {eta : ℝ} (heta : 0 ≤ eta) : perturbFnₑ ocp s₀ eta < ⊤ :=
  (perturbFnₑ_antitone ocp s₀ heta).trans_lt
    ((perturbFnₑ_zero ocp s₀).symm ▸ augValₑ_lt_top ocp hs₀)

/-- Unboundedness from above of the dual value certifies primal infeasibility. -/
theorem notMem_augFeasibleSet_of_dualValₑ_eq_top [IsBoundedStageCost ocp] {s₀ : AugState n}
    (htop : dualValₑ ocp s₀ = ⊤) : s₀ ∉ augFeasibleSet ocp := by
  intro hs₀
  have hle := weak_dualityₑ ocp s₀
  rw [htop] at hle
  exact not_lt_of_ge hle (augValₑ_lt_top ocp hs₀)

end WeakDualityAndPerturb

/-! ### 2. Policy Mixtures and Convexity of the Perturbation Function -/

section PolicyMixtures
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

/-- Extract the augmented history $h_t = ((s_0, u_0), \dots, (s_{t-1}, u_{t-1}), s_t)$ from an
infinite augmented trajectory. -/
def augHistOfTraj (t : ℕ) (ω : AugTraj n m) : AugHist n m t :=
  (fun i : Fin t ↦ ω i.1, (ω t).1)

lemma augHistOfTraj_def (t : ℕ) (ω : AugTraj n m) :
    augHistOfTraj t ω = (fun i : Fin t ↦ ω i.1, (ω t).1) := by
  unfold augHistOfTraj; rfl

@[fun_prop] lemma measurable_augHistOfTraj (t : ℕ) :
    Measurable (augHistOfTraj (n := n) (m := m) t) := by
  unfold augHistOfTraj; fun_prop

/-- Measurable equivalence between trajectory prefixes on `Finset.Iic t` and `(h_t, u_t)`. -/
def prefixEquivHist (t : ℕ) :
    (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) ≃ᵐ
      AugHist n m t × EuclideanSpace ℝ (Fin m) where
  toFun ωPre :=
    ((fun i : Fin t ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt i.2)⟩,
      (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1),
      (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2)
  invFun p i := if h : i.1 < t then p.1.1 ⟨i.1, h⟩ else (p.1.2, p.2)
  left_inv ωPre := by
    funext i
    by_cases h : i.1 < t
    · simp [h]
    · have hi : i.1 = t := Nat.le_antisymm (Finset.mem_Iic.1 i.2) (Nat.not_lt.1 h)
      have hsub : i = ⟨t, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext hi
      rw [hsub]; simp
  right_inv p := by
    rcases p with ⟨⟨h, s⟩, u⟩
    ext i <;> simp
  measurable_toFun := by dsimp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    split_ifs <;> fun_prop

lemma prefixEquivHist_frestrictLe (t : ℕ) (ω : AugTraj n m) :
    prefixEquivHist t (frestrictLe t ω) = (augHistOfTraj t ω, (ω t).2) := by
  ext <;> rfl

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

variable [IsDiscountedRiskOCP ocp]

/-- At every time step $t$, the joint law of $(h_t, u_t)$ under `augTrajLaw` disintegrates as the
marginal law of $h_t$ composed with the policy kernel $\mu_t(\cdot \mid h_t)$. -/
theorem augTrajLaw_map_hist_action (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) (t : ℕ) :
    ((augTrajLaw ocp s₀ π).toMeasure).map (fun ω ↦ (augHistOfTraj t ω, (ω t).2)) =
      (((augTrajLaw ocp s₀ π).toMeasure).map (augHistOfTraj t)) ⊗ₘ π.kernel t := by
  rw [augTrajLaw_def, augInitMeasure_def]
  have hker : augStepKernel ocp π = controlledStepKernel (augStep ocp) ocp.distLaw π.kernel := by
    funext k
    have hhist : Function.uncurry (augHistOfPrefix (n := n) (m := m) k) =
        Function.uncurry (controlledHist k) := by
      funext ⟨ωPre, sNext⟩
      exact (augHistOfPrefix_def k ωPre sNext).trans (controlledHist_def k ωPre sNext).symm
    rw [augStepKernel_def, controlledStepKernel_def]
    simp_rw [hhist]
  have : ∀ k, IsMarkovKernel (controlledStepKernel (augStep ocp) ocp.distLaw π.kernel k) :=
    fun k ↦ isMarkovKernel_controlledStepKernel (measurable_augStep ocp) k
  simp_rw [hker]
  exact trajMeasure_controlled_map_hist_action (augStep ocp) (measurable_augStep ocp)
    ocp.distLaw π.kernel s₀ t

section MixDef
variable (s₀ : AugState n) (κ : ℝ) (π₁ π₂ : AugPolicy n m ocp.inputSet)

private def clampUnit (κ : ℝ) : ℝ := max 0 (min 1 κ)

private lemma clampUnit_nonneg (κ : ℝ) : 0 ≤ clampUnit κ := le_max_left _ _

private lemma clampUnit_le_one (κ : ℝ) : clampUnit κ ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma clampUnit_eq_self {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : clampUnit κ = κ := by
  rw [clampUnit, min_eq_right h1, max_eq_right h0]

private noncomputable def mixWeight₁ (t : ℕ) (h : AugHist n m t) : ℝ≥0∞ :=
  let a₁ := ENNReal.ofReal (clampUnit κ)
  let a₂ := ENNReal.ofReal (1 - clampUnit κ)
  let Q₁ := ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  let Q₂ := ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  let Qm := a₁ • Q₁ + a₂ • Q₂
  let w₁ := (a₁ • Q₁).rnDeriv Qm h
  let w₂ := (a₂ • Q₂).rnDeriv Qm h
  let s := w₁ + w₂
  if s = 0 ∨ s = ⊤ then a₁ else w₁ / s

private noncomputable def mixWeight₂ (t : ℕ) (h : AugHist n m t) : ℝ≥0∞ :=
  let a₁ := ENNReal.ofReal (clampUnit κ)
  let a₂ := ENNReal.ofReal (1 - clampUnit κ)
  let Q₁ := ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  let Q₂ := ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  let Qm := a₁ • Q₁ + a₂ • Q₂
  let w₁ := (a₁ • Q₁).rnDeriv Qm h
  let w₂ := (a₂ • Q₂).rnDeriv Qm h
  let s := w₁ + w₂
  if s = 0 ∨ s = ⊤ then a₂ else w₂ / s

private lemma measurable_mixWeight₁ (t : ℕ) : Measurable (mixWeight₁ ocp s₀ κ π₁ π₂ t) := by
  unfold mixWeight₁; dsimp only
  set Q₁ := ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  set Q₂ := ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  set Qm := ENNReal.ofReal (clampUnit κ) • Q₁ + ENNReal.ofReal (1 - clampUnit κ) • Q₂
  have hm1 : Measurable ((ENNReal.ofReal (clampUnit κ) • Q₁).rnDeriv Qm) :=
    Measure.measurable_rnDeriv _ _
  have hm2 : Measurable ((ENNReal.ofReal (1 - clampUnit κ) • Q₂).rnDeriv Qm) :=
    Measure.measurable_rnDeriv _ _
  have hms := hm1.add hm2
  have hdiv : Measurable (fun h ↦
      (ENNReal.ofReal (clampUnit κ) • Q₁).rnDeriv Qm h /
        ((ENNReal.ofReal (clampUnit κ) • Q₁).rnDeriv Qm h +
         (ENNReal.ofReal (1 - clampUnit κ) • Q₂).rnDeriv Qm h)) := by
    simp_rw [ENNReal.div_eq_inv_mul]
    exact hms.inv.mul hm1
  refine Measurable.ite ?_ measurable_const hdiv
  exact (measurableSet_eq_fun hms measurable_const).union
    (measurableSet_eq_fun hms measurable_const)

private lemma measurable_mixWeight₂ (t : ℕ) : Measurable (mixWeight₂ ocp s₀ κ π₁ π₂ t) := by
  unfold mixWeight₂; dsimp only
  set Q₁ := ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  set Q₂ := ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  set Qm := ENNReal.ofReal (clampUnit κ) • Q₁ + ENNReal.ofReal (1 - clampUnit κ) • Q₂
  have hm1 : Measurable ((ENNReal.ofReal (clampUnit κ) • Q₁).rnDeriv Qm) :=
    Measure.measurable_rnDeriv _ _
  have hm2 : Measurable ((ENNReal.ofReal (1 - clampUnit κ) • Q₂).rnDeriv Qm) :=
    Measure.measurable_rnDeriv _ _
  have hms := hm1.add hm2
  have hdiv : Measurable (fun h ↦
      (ENNReal.ofReal (1 - clampUnit κ) • Q₂).rnDeriv Qm h /
        ((ENNReal.ofReal (clampUnit κ) • Q₁).rnDeriv Qm h +
         (ENNReal.ofReal (1 - clampUnit κ) • Q₂).rnDeriv Qm h)) := by
    simp_rw [ENNReal.div_eq_inv_mul]
    exact hms.inv.mul hm2
  refine Measurable.ite ?_ measurable_const hdiv
  exact (measurableSet_eq_fun hms measurable_const).union
    (measurableSet_eq_fun hms measurable_const)

private lemma mixWeight_add_eq_one (t : ℕ) (h : AugHist n m t) :
    mixWeight₁ ocp s₀ κ π₁ π₂ t h + mixWeight₂ ocp s₀ κ π₁ π₂ t h = 1 := by
  unfold mixWeight₁ mixWeight₂; dsimp only
  split_ifs with hs
  · rw [← ENNReal.ofReal_add (clampUnit_nonneg κ) (sub_nonneg.mpr (clampUnit_le_one κ)),
      add_sub_cancel, ENNReal.ofReal_one]
  · push Not at hs
    rw [← ENNReal.add_div, ENNReal.div_self hs.1 hs.2]

private lemma mixWeight₁_ae_eq (t : ℕ) :
    mixWeight₁ ocp s₀ κ π₁ π₂ t =ᵐ[
      ENNReal.ofReal (clampUnit κ) • ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t) +
      ENNReal.ofReal (1 - clampUnit κ) •
        ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)]
    (ENNReal.ofReal (clampUnit κ) •
      ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)).rnDeriv
      (ENNReal.ofReal (clampUnit κ) • ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t) +
       ENNReal.ofReal (1 - clampUnit κ) •
        ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)) := by
  let _ : Fact (ENNReal.ofReal (clampUnit κ) < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
  let _ : Fact (ENNReal.ofReal (1 - clampUnit κ) < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
  let _ : IsProbabilityMeasure
      (((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)) :=
    ⟨by rw [Measure.map_apply (measurable_augHistOfTraj t) MeasurableSet.univ]; simp⟩
  let _ : IsProbabilityMeasure
      (((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)) :=
    ⟨by rw [Measure.map_apply (measurable_augHistOfTraj t) MeasurableSet.univ]; simp⟩
  set M₁ := ENNReal.ofReal (clampUnit κ) •
    ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  set M₂ := ENNReal.ofReal (1 - clampUnit κ) •
    ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  set Qm := M₁ + M₂
  have : IsFiniteMeasure M₁ := ⟨by dsimp only [M₁]; simp⟩
  have : IsFiniteMeasure M₂ := ⟨by dsimp only [M₂]; simp⟩
  have : IsFiniteMeasure Qm := ⟨by dsimp only [Qm]; simp⟩
  have hsum := Measure.rnDeriv_add M₁ M₂ Qm
  have hself := Measure.rnDeriv_self Qm
  filter_upwards [hsum, hself] with h h1 h2
  have hs1 : M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = 1 := by
    have : (M₁ + M₂).rnDeriv Qm h = 1 := by rw [h2]
    rwa [h1, Pi.add_apply] at this
  unfold mixWeight₁; dsimp only
  have hnot : ¬ (M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = 0 ∨
      M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = ⊤) := by rw [hs1]; simp
  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnot h')), hs1, div_one]

private lemma mixWeight₂_ae_eq (t : ℕ) :
    mixWeight₂ ocp s₀ κ π₁ π₂ t =ᵐ[
      ENNReal.ofReal (clampUnit κ) • ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t) +
      ENNReal.ofReal (1 - clampUnit κ) •
        ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)]
    (ENNReal.ofReal (1 - clampUnit κ) •
      ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)).rnDeriv
      (ENNReal.ofReal (clampUnit κ) • ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t) +
       ENNReal.ofReal (1 - clampUnit κ) •
        ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)) := by
  let _ : Fact (ENNReal.ofReal (clampUnit κ) < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
  let _ : Fact (ENNReal.ofReal (1 - clampUnit κ) < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
  let _ : IsProbabilityMeasure
      (((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)) :=
    ⟨by rw [Measure.map_apply (measurable_augHistOfTraj t) MeasurableSet.univ]; simp⟩
  let _ : IsProbabilityMeasure
      (((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)) :=
    ⟨by rw [Measure.map_apply (measurable_augHistOfTraj t) MeasurableSet.univ]; simp⟩
  set M₁ := ENNReal.ofReal (clampUnit κ) •
    ((augTrajLaw ocp s₀ π₁).toMeasure).map (augHistOfTraj t)
  set M₂ := ENNReal.ofReal (1 - clampUnit κ) •
    ((augTrajLaw ocp s₀ π₂).toMeasure).map (augHistOfTraj t)
  set Qm := M₁ + M₂
  have : IsFiniteMeasure M₁ := ⟨by dsimp only [M₁]; simp⟩
  have : IsFiniteMeasure M₂ := ⟨by dsimp only [M₂]; simp⟩
  have : IsFiniteMeasure Qm := ⟨by dsimp only [Qm]; simp⟩
  have hsum := Measure.rnDeriv_add M₁ M₂ Qm
  have hself := Measure.rnDeriv_self Qm
  filter_upwards [hsum, hself] with h h1 h2
  have hs1 : M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = 1 := by
    have : (M₁ + M₂).rnDeriv Qm h = 1 := by rw [h2]
    rwa [h1, Pi.add_apply] at this
  unfold mixWeight₂; dsimp only
  have hnot : ¬ (M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = 0 ∨
      M₁.rnDeriv Qm h + M₂.rnDeriv Qm h = ⊤) := by rw [hs1]; simp
  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnot h')), hs1, div_one]

/-- Bayes-weighted policy mixture $\bar{\pi}$ realizing the $\kappa$-convex combination of the
trajectory laws of $\pi_1$ and $\pi_2$ starting from $s_0$. -/
noncomputable def mixAugPolicy : AugPolicy n m ocp.inputSet where
  kernel t :=
    { toFun := fun h ↦ mixWeight₁ ocp s₀ κ π₁ π₂ t h • π₁.kernel t h +
        mixWeight₂ ocp s₀ κ π₁ π₂ t h • π₂.kernel t h
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact ((measurable_mixWeight₁ ocp s₀ κ π₁ π₂ t).mul
          (Kernel.measurable_coe (π₁.kernel t) hs)).add
          ((measurable_mixWeight₂ ocp s₀ κ π₁ π₂ t).mul
          (Kernel.measurable_coe (π₂.kernel t) hs)) }
  isMarkovKernel t := ⟨fun h ↦ ⟨by
    change (mixWeight₁ ocp s₀ κ π₁ π₂ t h • π₁.kernel t h +
      mixWeight₂ ocp s₀ κ π₁ π₂ t h • π₂.kernel t h) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact mixWeight_add_eq_one ocp s₀ κ π₁ π₂ t h⟩⟩
  supported_on_inputSet t h := by
    simp [π₁.supported_on_inputSet, π₂.supported_on_inputSet]

/-- Exact trajectory law of the Bayes-weighted mixed policy $\bar{\pi}$. -/
theorem augTrajLaw_mixAugPolicy {hκ0 : 0 ≤ κ} {hκ1 : κ ≤ 1} :
    (augTrajLaw ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂)).toMeasure =
      ENNReal.ofReal κ • (augTrajLaw ocp s₀ π₁).toMeasure +
        ENNReal.ofReal (1 - κ) • (augTrajLaw ocp s₀ π₂).toMeasure := by
  have hclamp : clampUnit κ = κ := clampUnit_eq_self hκ0 hκ1
  let a₁ := ENNReal.ofReal κ
  let a₂ := ENNReal.ofReal (1 - κ)
  let P₁ := (augTrajLaw ocp s₀ π₁).toMeasure
  let P₂ := (augTrajLaw ocp s₀ π₂).toMeasure
  let Pmix := a₁ • P₁ + a₂ • P₂
  let Plaw := (augTrajLaw ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂)).toMeasure
  have ha12 : a₁ + a₂ = 1 := by
    rw [← ENNReal.ofReal_add hκ0 (sub_nonneg.mpr hκ1), add_sub_cancel, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure Pmix := ⟨by
    simp only [Pmix, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ha12]⟩
  have hPrefix : ∀ t : ℕ, Plaw.map (frestrictLe t) = Pmix.map (frestrictLe t) := by
    have hstep : ∀ s_t : ℕ, Plaw.map (augHistOfTraj s_t) = Pmix.map (augHistOfTraj s_t) →
        Plaw.map (frestrictLe s_t) = Pmix.map (frestrictLe s_t) := by
      intro s_t hHist
      let Q₁ := P₁.map (augHistOfTraj s_t)
      let Q₂ := P₂.map (augHistOfTraj s_t)
      let Qm := a₁ • Q₁ + a₂ • Q₂
      have hQm : Pmix.map (augHistOfTraj s_t) = Qm := by
        ext s hs
        simp [Pmix, Qm, Q₁, Q₂, Measure.map_apply (measurable_augHistOfTraj s_t) hs]
      let _ : Fact (a₁ < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
      let _ : Fact (a₂ < ⊤) := ⟨ENNReal.ofReal_lt_top⟩
      let _ : IsProbabilityMeasure Q₁ :=
        ⟨by simp [Q₁, Measure.map_apply (measurable_augHistOfTraj s_t) MeasurableSet.univ]⟩
      let _ : IsProbabilityMeasure Q₂ :=
        ⟨by simp [Q₂, Measure.map_apply (measurable_augHistOfTraj s_t) MeasurableSet.univ]⟩
      have : IsFiniteMeasure (a₁ • Q₁) := ⟨by simp [a₁, ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure (a₂ • Q₂) := ⟨by simp [a₂, ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure Qm := ⟨by dsimp only [Qm]; simp [a₁, a₂, ENNReal.ofReal_lt_top]⟩
      have hac1 : a₁ • Q₁ ≪ Qm :=
        (Measure.AbsolutelyContinuous.rfl : a₁ • Q₁ ≪ a₁ • Q₁).add_right (a₂ • Q₂)
      have hac2 : a₂ • Q₂ ≪ Qm :=
        Measure.AbsolutelyContinuous.mk fun s' _ h0 ↦ by
          simp only [Qm, add_apply, add_eq_zero] at h0
          exact h0.2
      have hcomp : Qm ⊗ₘ (mixAugPolicy ocp s₀ κ π₁ π₂).kernel s_t =
          a₁ • (Q₁ ⊗ₘ π₁.kernel s_t) + a₂ • (Q₂ ⊗ₘ π₂.kernel s_t) := by
        ext s hs
        rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply,
          Measure.compProd_apply hs, Measure.compProd_apply hs, smul_eq_mul, smul_eq_mul]
        have hw1 := mixWeight₁_ae_eq ocp s₀ κ π₁ π₂ s_t
        have hw2 := mixWeight₂_ae_eq ocp s₀ κ π₁ π₂ s_t
        simp only [hclamp] at hw1 hw2
        have hae : (fun h ↦ ((mixAugPolicy ocp s₀ κ π₁ π₂).kernel s_t h) (Prod.mk h ⁻¹' s)) =ᵐ[Qm]
            fun h ↦ (a₁ • Q₁).rnDeriv Qm h * π₁.kernel s_t h (Prod.mk h ⁻¹' s) +
              (a₂ • Q₂).rnDeriv Qm h * π₂.kernel s_t h (Prod.mk h ⁻¹' s) := by
          filter_upwards [hw1, hw2] with h h1 h2
          change (mixWeight₁ ocp s₀ κ π₁ π₂ s_t h • π₁.kernel s_t h +
            mixWeight₂ ocp s₀ κ π₁ π₂ s_t h • π₂.kernel s_t h) (Prod.mk h ⁻¹' s) = _
          rw [h1, h2]
          simp [a₁, a₂, P₁, P₂, Q₁, Q₂, Qm]
        rw [lintegral_congr_ae hae,
          lintegral_add_left
            (f := fun a ↦ (a₁ • Q₁).rnDeriv Qm a * π₁.kernel s_t a (Prod.mk a ⁻¹' s))
            (g := fun a ↦ (a₂ • Q₂).rnDeriv Qm a * π₂.kernel s_t a (Prod.mk a ⁻¹' s))
            ((Measure.measurable_rnDeriv (a₁ • Q₁) Qm).mul
              (Kernel.measurable_kernel_prodMk_left hs))]
        have hwd1 : ∫⁻ a, (a₁ • Q₁).rnDeriv Qm a * π₁.kernel s_t a (Prod.mk a ⁻¹' s) ∂Qm =
            a₁ * ∫⁻ a, π₁.kernel s_t a (Prod.mk a ⁻¹' s) ∂Q₁ := by
          have := lintegral_withDensity_eq_lintegral_mul Qm
            (Measure.measurable_rnDeriv (a₁ • Q₁) Qm)
            (Kernel.measurable_kernel_prodMk_left (κ := π₁.kernel s_t) hs)
          rw [Measure.withDensity_rnDeriv_eq (a₁ • Q₁) Qm hac1,
            lintegral_smul_measure] at this
          simpa only [Pi.mul_apply, smul_eq_mul] using this.symm
        have hwd2 : ∫⁻ a, (a₂ • Q₂).rnDeriv Qm a * π₂.kernel s_t a (Prod.mk a ⁻¹' s) ∂Qm =
            a₂ * ∫⁻ a, π₂.kernel s_t a (Prod.mk a ⁻¹' s) ∂Q₂ := by
          have := lintegral_withDensity_eq_lintegral_mul Qm
            (Measure.measurable_rnDeriv (a₂ • Q₂) Qm)
            (Kernel.measurable_kernel_prodMk_left (κ := π₂.kernel s_t) hs)
          rw [Measure.withDensity_rnDeriv_eq (a₂ • Q₂) Qm hac2,
            lintegral_smul_measure] at this
          simpa only [Pi.mul_apply, smul_eq_mul] using this.symm
        rw [hwd1, hwd2]
      have hm_pair : Measurable (fun ω : AugTraj n m ↦ (augHistOfTraj s_t ω, (ω s_t).2)) :=
        (measurable_augHistOfTraj s_t).prodMk (measurable_snd.comp (measurable_pi_apply s_t))
      have hJoint : Plaw.map (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) =
          Pmix.map (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) := by
        rw [augTrajLaw_map_hist_action ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂) s_t,
          hHist, hQm, hcomp]
        have hmap : Pmix.map (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) =
            a₁ • P₁.map (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) +
              a₂ • P₂.map (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) := by
          ext s hs
          simp [Pmix, Measure.map_apply hm_pair hs]
        rw [hmap, augTrajLaw_map_hist_action ocp s₀ π₁ s_t,
          augTrajLaw_map_hist_action ocp s₀ π₂ s_t]
      have hinv : frestrictLe (π := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) s_t =
          (prefixEquivHist s_t).symm ∘ (fun ω ↦ (augHistOfTraj s_t ω, (ω s_t).2)) := by
        funext ω
        rw [Function.comp_apply, ← prefixEquivHist_frestrictLe, MeasurableEquiv.symm_apply_apply]
      rw [hinv, ← Measure.map_map (prefixEquivHist s_t).symm.measurable hm_pair,
        hJoint, Measure.map_map (prefixEquivHist s_t).symm.measurable hm_pair]
    suffices hall : ∀ t : ℕ,
        Plaw.map (augHistOfTraj t) = Pmix.map (augHistOfTraj t) ∧
          Plaw.map (frestrictLe t) = Pmix.map (frestrictLe t) from fun t ↦ (hall t).2
    intro t
    induction t with
    | zero =>
      have hmx : Measurable (fun x : AugState n ↦ ((Fin.elim0, x) : AugHist n m 0)) := by fun_prop
      have hm0 : Measurable (fun ω : AugTraj n m ↦ (ω 0).1) :=
        measurable_fst.comp (measurable_pi_apply 0)
      have h0 : ∀ π : AugPolicy n m ocp.inputSet,
          ((augTrajLaw ocp s₀ π).toMeasure).map (augHistOfTraj 0) =
            Measure.dirac (Fin.elim0, s₀) := by
        intro π
        have hcomp : (augHistOfTraj (n := n) (m := m) 0) =
            (fun x : AugState n ↦ ((Fin.elim0, x) : AugHist n m 0)) ∘ (fun ω ↦ (ω 0).1) := by
          funext ω
          refine Prod.ext ?_ rfl
          funext i; exact Fin.elim0 i
        rw [hcomp, ← Measure.map_map hmx hm0, augTrajLaw_map_zero_fst, Measure.map_dirac s₀]
      have hHist0 : Plaw.map (augHistOfTraj 0) = Pmix.map (augHistOfTraj 0) := by
        ext s hs
        simp only [Pmix, add_apply, smul_apply, smul_eq_mul,
          Measure.map_apply (measurable_augHistOfTraj 0) hs]
        rw [← Measure.map_apply (measurable_augHistOfTraj 0) hs,
          ← Measure.map_apply (measurable_augHistOfTraj 0) hs,
          ← Measure.map_apply (measurable_augHistOfTraj 0) hs,
          h0 _, h0 π₁, h0 π₂, ← add_mul, ha12, one_mul]
      exact ⟨hHist0, hstep 0 hHist0⟩
    | succ k ih =>
      have hm_succ : Measurable (fun ω : AugTraj n m ↦ (frestrictLe k ω, ω (k + 1))) :=
        (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      let proj : (Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
          (AugState n × EuclideanSpace ℝ (Fin m)) → AugHist n m (k + 1) :=
        fun p ↦ augHistOfPrefix k p.1 p.2.1
      have hm_proj : Measurable proj :=
        (measurable_augHistOfPrefix k).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hproj : (augHistOfTraj (n := n) (m := m) (k + 1)) =
          proj ∘ (fun ω ↦ (frestrictLe k ω, ω (k + 1))) := by
        funext ω
        simp only [Function.comp_apply, proj, augHistOfTraj, augHistOfPrefix_def]
        rfl
      have hStepIndep : ∀ π : AugPolicy n m ocp.inputSet,
          ((augTrajLaw ocp s₀ π).toMeasure).map (augHistOfTraj (k + 1)) =
            (((augTrajLaw ocp s₀ π).toMeasure).map (frestrictLe k) ⊗ₘ
              ((Kernel.id ×ₖ Kernel.const _ (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
                (fun p ↦ augStep ocp (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
                  (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 p.2))).map
              (Function.uncurry (augHistOfPrefix k)) := by
        intro π
        rw [hproj, ← Measure.map_map hm_proj hm_succ,
          augTrajLaw_map_frestrictLe_succ k, augStepKernel_def]
        ext s hs
        rw [Measure.map_apply hm_proj hs,
          Measure.map_apply (measurable_augHistOfPrefix k) hs,
          Measure.compProd_apply (hs.preimage hm_proj),
          Measure.compProd_apply (hs.preimage (measurable_augHistOfPrefix k))]
        refine lintegral_congr fun ωPre ↦ ?_
        rw [Kernel.compProd_apply _ _ ωPre (hs := measurable_prodMk_left (hs.preimage hm_proj)),
          ← lintegral_indicator_one
            (measurable_prodMk_left (hs.preimage (measurable_augHistOfPrefix k)))]
        refine lintegral_congr fun s' ↦ ?_
        have hmk1 : IsMarkovKernel (π.kernel (k + 1)) := π.isMarkovKernel (k + 1)
        have hprob1 : IsProbabilityMeasure
            (((π.kernel (k + 1)).comap (Function.uncurry (augHistOfPrefix k))
              (measurable_augHistOfPrefix k)) (ωPre, s')) := by
          rw [Kernel.comap_apply]; infer_instance
        by_cases hmem : augHistOfPrefix k ωPre s' ∈ s
        · have hsub : Prod.mk s' ⁻¹' (Prod.mk ωPre ⁻¹' (proj ⁻¹' s)) = Set.univ := by
            ext u; exact iff_of_true hmem trivial
          have hmem' : s' ∈ Prod.mk ωPre ⁻¹' Function.uncurry (augHistOfPrefix k) ⁻¹' s := hmem
          rw [hsub, measure_univ, Set.indicator_of_mem hmem']; rfl
        · have hsub : Prod.mk s' ⁻¹' (Prod.mk ωPre ⁻¹' (proj ⁻¹' s)) = ∅ := by
            ext u; exact iff_of_false hmem id
          have hmem' : s' ∉ Prod.mk ωPre ⁻¹' Function.uncurry (augHistOfPrefix k) ⁻¹' s := hmem
          rw [hsub, measure_empty, Set.indicator_of_notMem hmem']
      have hmap : Pmix.map (augHistOfTraj (k + 1)) =
          a₁ • P₁.map (augHistOfTraj (k + 1)) + a₂ • P₂.map (augHistOfTraj (k + 1)) := by
        ext s hs
        simp [Pmix, Measure.map_apply (measurable_augHistOfTraj (k + 1)) hs]
      have hmap_le :
          Pmix.map (frestrictLe (π := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) k) =
            a₁ • P₁.map (frestrictLe k) + a₂ • P₂.map (frestrictLe k) := by
        ext s hs
        have hm_le : Measurable
            (frestrictLe (π := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) k) :=
          measurable_frestrictLe k
        simp only [Pmix, add_apply, smul_apply, smul_eq_mul, Measure.map_apply hm_le hs]
      have hHistSucc : Plaw.map (augHistOfTraj (k + 1)) = Pmix.map (augHistOfTraj (k + 1)) := by
        rw [hStepIndep, ih.2, hmap, hStepIndep π₁, hStepIndep π₂, hmap_le]
        ext s hs
        simp only [add_apply, smul_apply, smul_eq_mul,
          Measure.map_apply (measurable_augHistOfPrefix k) hs,
          Measure.compProd_apply (hs.preimage (measurable_augHistOfPrefix k))]
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
        simp only [smul_eq_mul, P₁, P₂]
      exact ⟨hHistSucc, hstep (k + 1) hHistSucc⟩
  have hproj_fam : ∀ (a b : ℕ) (hab : a ≤ b),
      (Pmix.map (frestrictLe b)).map
        (frestrictLe₂ (π := fun _ : ℕ ↦ AugState n × EuclideanSpace ℝ (Fin m)) hab) =
        Pmix.map (frestrictLe a) := by
    intro a b hab
    rw [Measure.map_map
        (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ AugState n × EuclideanSpace ℝ (Fin m)) hab)
        (measurable_frestrictLe b),
      frestrictLe₂_comp_frestrictLe]
  let _ : ∀ i : Finset ℕ,
      IsFiniteMeasure (inducedFamily (fun t ↦ Pmix.map (frestrictLe t)) i) :=
    fun _ ↦ inferInstance
  have hfam : IsProjectiveMeasureFamily
      (inducedFamily (fun t ↦ Pmix.map (frestrictLe t))) :=
    isProjectiveMeasureFamily_inducedFamily (fun t ↦ Pmix.map (frestrictLe t)) hproj_fam
  have hlim1 : IsProjectiveLimit Plaw (inducedFamily (fun t ↦ Pmix.map (frestrictLe t))) :=
    (isProjectiveLimit_nat_iff hfam Plaw).mpr fun t ↦ by rw [inducedFamily_Iic, hPrefix t]
  have hlim2 : IsProjectiveLimit Pmix (inducedFamily (fun t ↦ Pmix.map (frestrictLe t))) :=
    (isProjectiveLimit_nat_iff hfam Pmix).mpr fun t ↦ by rw [inducedFamily_Iic]
  exact hlim1.unique hlim2

/-- Linearity of `augCostₑ` under policy mixtures. -/
theorem augCostₑ_mixAugPolicy {hκ0 : 0 ≤ κ} {hκ1 : κ ≤ 1} :
    augCostₑ ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂) =
      ((ENNReal.ofReal κ : EReal) * augCostₑ ocp s₀ π₁) +
        ((ENNReal.ofReal (1 - κ) : EReal) * augCostₑ ocp s₀ π₂) := by
  have hm : Measurable (fun ω : AugTraj n m ↦
      ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) := by
    refine Measurable.tsum fun t ↦ ENNReal.measurable_ofReal.comp ?_
    exact ((measurable_subtype_coe.comp ((measurable_augState_phi n).comp
      (measurable_fst.comp (measurable_pi_apply t)))).mul
      ((IsDiscountedRiskOCP.measurable_stageCost (ocp := ocp)).comp
        (((measurable_augState_x n).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
          (measurable_snd.comp (measurable_pi_apply t)))))
  rw [augCostₑ_def, augTrajLaw_mixAugPolicy ocp s₀ κ π₁ π₂ (hκ0 := hκ0) (hκ1 := hκ1),
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    augCostₑ_def, augCostₑ_def]
  simp [EReal.coe_ennreal_add, EReal.coe_ennreal_mul]

/-- Linearity of `augRisk` under policy mixtures. -/
theorem augRisk_mixAugPolicy {hκ0 : 0 ≤ κ} {hκ1 : κ ≤ 1} :
    augRisk ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂) =
      κ * augRisk ocp s₀ π₁ + (1 - κ) * augRisk ocp s₀ π₂ := by
  have hm : Measurable (fun ω : AugTraj n m ↦
      ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) := by
    refine Measurable.tsum fun t ↦ ?_
    exact Measurable.ite
      ((measurableSet_singleton true).preimage
        ((measurable_augState_psi n).comp (measurable_fst.comp (measurable_pi_apply t))))
      measurable_const measurable_const
  have henn : augRiskENN ocp s₀ (mixAugPolicy ocp s₀ κ π₁ π₂) =
      ENNReal.ofReal κ * augRiskENN ocp s₀ π₁ +
        ENNReal.ofReal (1 - κ) * augRiskENN ocp s₀ π₂ := by
    rw [augRiskENN_def, augTrajLaw_mixAugPolicy ocp s₀ κ π₁ π₂ (hκ0 := hκ0) (hκ1 := hκ1),
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul, augRiskENN_def, augRiskENN_def]
  rw [augRisk_def, henn,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (augRiskENN_ne_top ocp s₀ π₁))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (augRiskENN_ne_top ocp s₀ π₂)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hκ1), augRisk_def, augRisk_def]

end MixDef

/-- Convexity of the real epigraph of the perturbation function $P_{s_0}$
(`\eqref{eq:convergence1}`–
`\eqref{eq:convergence4}`). -/
theorem convex_epigraph_perturbFnₑ (s₀ : AugState n) :
    Convex ℝ {p : ℝ × ℝ | perturbFnₑ ocp s₀ p.1 ≤ p.2} := by
  rintro ⟨eta₁, r₁⟩ hp₁ ⟨eta₂, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_mul, add_zero] at hab ⊢; subst hab; simpa using hp₁
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have ha_le : a ≤ 1 := by linarith
  have hbound : ∀ δ : ℝ, 0 < δ →
      perturbFnₑ ocp s₀ (a * eta₁ + b * eta₂) ≤ ((a * r₁ + b * r₂ + δ : ℝ) : EReal) := by
    intro δ hδ
    have hlt1 : perturbFnₑ ocp s₀ eta₁ < ((r₁ + δ : ℝ) : EReal) :=
      hp₁.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hlt2 : perturbFnₑ ocp s₀ eta₂ < ((r₂ + δ : ℝ) : EReal) :=
      hp₂.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [perturbFnₑ_apply, iInf_lt_iff] at hlt1 hlt2
    obtain ⟨π₁, hlt1⟩ := hlt1
    rw [iInf_lt_iff] at hlt1
    obtain ⟨hπ₁r, hπ₁c⟩ := hlt1
    obtain ⟨π₂, hlt2⟩ := hlt2
    rw [iInf_lt_iff] at hlt2
    obtain ⟨hπ₂r, hπ₂c⟩ := hlt2
    let πmix := mixAugPolicy ocp s₀ a π₁ π₂
    have hmix_risk : augRisk ocp s₀ πmix ≤ ocp.eps + (a * eta₁ + b * eta₂) := by
      rw [augRisk_mixAugPolicy ocp s₀ a π₁ π₂ (hκ0 := ha) (hκ1 := ha_le), ← hb_eq]
      have heps : a * ocp.eps + b * ocp.eps = ocp.eps := by linear_combination ocp.eps * hab
      nlinarith
    have hmix_cost : augCostₑ ocp s₀ πmix ≤ ((a * r₁ + b * r₂ + δ : ℝ) : EReal) := by
      rw [augCostₑ_mixAugPolicy ocp s₀ a π₁ π₂ (hκ0 := ha) (hκ1 := ha_le), ← hb_eq]
      have hc1 : ((ENNReal.ofReal a : EReal) * augCostₑ ocp s₀ π₁) ≤
          ((a * (r₁ + δ) : ℝ) : EReal) := by
        have : ((ENNReal.ofReal a : EReal) * augCostₑ ocp s₀ π₁) ≤
            ((ENNReal.ofReal a : EReal) * ((r₁ + δ : ℝ) : EReal)) :=
          mul_le_mul_of_nonneg_left hπ₁c.le (EReal.coe_ennreal_nonneg _)
        refine this.trans_eq ?_
        rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal ha, ← EReal.coe_mul]
      have hc2 : ((ENNReal.ofReal b : EReal) * augCostₑ ocp s₀ π₂) ≤
          ((b * (r₂ + δ) : ℝ) : EReal) := by
        have : ((ENNReal.ofReal b : EReal) * augCostₑ ocp s₀ π₂) ≤
            ((ENNReal.ofReal b : EReal) * ((r₂ + δ : ℝ) : EReal)) :=
          mul_le_mul_of_nonneg_left hπ₂c.le (EReal.coe_ennreal_nonneg _)
        refine this.trans_eq ?_
        rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hb, ← EReal.coe_mul]
      refine (add_le_add hc1 hc2).trans ?_
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by
        have : a * (r₁ + δ) + b * (r₂ + δ) = a * r₁ + b * r₂ + (a + b) * δ := by ring
        rw [this, hab, one_mul])
    rw [perturbFnₑ_apply]
    exact (iInf₂_le πmix hmix_risk).trans hmix_cost
  have hlt_top : perturbFnₑ ocp s₀ (a * eta₁ + b * eta₂) < ⊤ :=
    (hbound 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
  have hne_bot : perturbFnₑ ocp s₀ (a * eta₁ + b * eta₂) ≠ ⊥ :=
    perturbFnₑ_ne_bot ocp s₀ _
  rw [← EReal.coe_toReal hlt_top.ne hne_bot, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1 := hbound δ hδ
  rw [← EReal.coe_toReal hlt_top.ne hne_bot, EReal.coe_le_coe_iff] at h1
  exact h1

end PolicyMixtures

end Papers.arxiv_2608_01151
