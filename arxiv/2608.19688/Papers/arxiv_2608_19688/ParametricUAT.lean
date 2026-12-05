module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.AutonomousUAT
public import Papers.arxiv_2608_19688.BenchmarkSystems
public import Papers.arxiv_2608_19688.ParametricHamiltonianApprox
public import Papers.arxiv_2608_19688.ParametricSplittingConvergence
public import Papers.arxiv_2608_19688.StochasticWienerStratonovich

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parametric Universal Approximation Theorem (PGFHNN) and Benchmark Instantiations

Formalization of the Section 4.3 approximation chain for parametric time-`T` Lagrange-d'Alembert
maps `φ ∈ ParamLagrangeDAlembertMapSet n l r I` on `PhaseSpace n × I`, together with end-to-end
GFHNN / PGFHNN universal approximation instantiations on the Sections 5–6 systems:
1. Parametric Lie-Trotter $C^r(K)$ approximation
   (`exists_crNormOn_paramLieTrotter_sub_lt_of_mem_paramLagrangeDAlembertMapSet`).
2. Parametric explicit augmented LDE $C^r(K)$ approximation under standard Lean axioms via uniform
   spatial/parameter cutoff localization
   (`exists_paramLdeMapSet_chainComp_sub_lt_of_mem_paramLagrangeDAlembertMapSet`).
3. Parametric neural LDE block density and PGFHNN universal approximation theorem (Theorem 4.1):
   `exists_neuralParamLde_crNormOn_sub_lt`, `exists_pgfhnn_crNormOn_sub_lt`,
   `exists_pgfhnn_crNormOn_sub_lt_of_activation_succ`, `exists_pgfhnn_tanh_crNormOn_sub_lt`,
   `exists_pgfhnn_loss_lt`, `exists_pgfhnn_tanh_loss_lt`.
4. End-to-end instantiations on time-dependent systems
   (`exists_pgfhnn_tanh_approx_timeShiftedFlow`), linearly damped harmonic oscillator
   (`exists_gfhnn_tanh_approx_dampedOscFlow`, `exists_gfhnn_tanh_dampedOsc_trainGrid_loss_lt`,
   `exists_pgfhnn_tanh_approx_dampedOscParamFlow`), quadratically damped pendulum
   (`exists_gfhnn_tanh_approx_quadPendulum`), time-dependent damped oscillator
   (`exists_pgfhnn_tanh_approx_timeDepDampedOsc`), and forced Kubo oscillator
   (`exists_pgfhnn_tanh_approx_kuboParamFlow`, `exists_pgfhnn_tanh_approx_kuboWienerStep`).

## Main declarations

- **Parametric splitting & explicit LDE density**:
  `exists_crNormOn_paramLieTrotter_sub_lt_of_mem_paramLagrangeDAlembertMapSet`,
  `exists_paramLdeMapSet_chainComp_sub_lt_of_mem_paramLagrangeDAlembertMapSet`.
- **PGFHNN Universal Approximation Theorem (Theorem 4.1 & Eq. 4.4)**:
  `exists_neuralParamLde_crNormOn_sub_lt`, `exists_pgfhnn_crNormOn_sub_lt`,
  `exists_pgfhnn_crNormOn_sub_lt_of_activation_succ`, `exists_pgfhnn_tanh_crNormOn_sub_lt`,
  `exists_pgfhnn_loss_lt`, `exists_pgfhnn_tanh_loss_lt`.
- **Benchmark instantiations (Sections 5.1, 6.1–6.4)**:
  `exists_pgfhnn_tanh_approx_timeShiftedFlow`, `exists_gfhnn_tanh_approx_dampedOscFlow`,
  `exists_gfhnn_tanh_dampedOsc_trainGrid_loss_lt`,
  `exists_pgfhnn_tanh_approx_dampedOscParamFlow`, `exists_gfhnn_tanh_approx_quadPendulum`,
  `exists_pgfhnn_tanh_approx_timeDepDampedOsc`, `exists_pgfhnn_tanh_approx_kuboParamFlow`,
  `exists_pgfhnn_tanh_approx_kuboWienerStep`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 4.3 (`\label{sec: Universal approximation theorem for PGFHNNs}`, and Eq. (4.4)
  `\label{eq:Loss function for PGFHNN}`): parametric Prop. 3.1/3.2/3.3 and Theorem 4.1.
- Section 5.1:
  `exists_pgfhnn_tanh_approx_timeShiftedFlow`.
- Sections 6.1–6.4: `exists_gfhnn_tanh_approx_dampedOscFlow`,
  `exists_gfhnn_tanh_dampedOsc_trainGrid_loss_lt`,
  `exists_pgfhnn_tanh_approx_dampedOscParamFlow`, `exists_gfhnn_tanh_approx_quadPendulum`,
  `exists_pgfhnn_tanh_approx_timeDepDampedOsc`, `exists_pgfhnn_tanh_approx_kuboParamFlow`,
  `exists_pgfhnn_tanh_approx_kuboWienerStep`.

## Formalization Notes

- **Activation smoothness order in `NeuralParamLdeMapSet n l (r + 1) I σ`**: As shown in
  `Papers/arxiv_2608_19688/NeuralBlockDensity.lean` (`exists_activationClass_not_mem_succ`), the
  standing assumption `σ ∈ ActivationClass (r + 1)` yields PGFHNN chains in
  `NeuralParamLdeMapSet n l r I σ` (`exists_pgfhnn_crNormOn_sub_lt`), whereas chains in
  `NeuralParamLdeMapSet n l (r + 1) I σ` require `σ ∈ ActivationClass (r + 2)`
  (`exists_pgfhnn_crNormOn_sub_lt_of_activation_succ`, satisfied automatically by `Real.tanh`).
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Local Compact-Set $C^r$, Congruence, and Slice Derivative Helpers -/

section Helpers

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

private lemma crNormOn_congr_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K U : Set E} (hU : IsOpen U)
    (hKU : K ⊆ U) {g₁ g₂ : E → F} (hg : Set.EqOn g₁ g₂ U) :
    crNormOn r K g₁ = crNormOn r K g₂ := by
  rw [crNormOn_def, crNormOn_def]
  refine Finset.sup'_congr _ rfl fun l _ ↦ ?_
  simp only [derivSupOn_def]
  congr 1
  refine Set.image_congr fun x hx ↦ ?_
  rw [iteratedFDeriv_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hg) l]

private lemma crNormOn_clm_comp_left_le_of_eqOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℕ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {q : E → F} (hq : ContDiffOn ℝ (r : ℕ∞) q U)
    {p : E → G} (hp : Set.EqOn p (⇑L ∘ q) U) :
    crNormOn r K p ≤ crNormOn r K q := by
  have hp_sm : ContDiffOn ℝ (r : ℕ∞) p U := (L.contDiff.comp_contDiffOn hq).congr hp
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hU hKU hp_sm hm)
    (crNormOn_nonneg r K q)]
  intro m hm x hx
  have hev : p =ᶠ[𝓝 x] ⇑L ∘ q := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hp
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m,
    L.iteratedFDeriv_comp_left (hq.contDiffAt (hU.mem_nhds (hKU hx))) (by exact_mod_cast hm)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hL (norm_iteratedFDeriv_le_crNormOn hK hU hKU hq hm hx)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma crNormOn_const_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (c : ℝ) {h : E → F} (hh : ContDiffOn ℝ (r : ℕ∞) h U) :
    crNormOn r K (fun x ↦ c • h x) ≤ |c| * crNormOn r K h := by
  rw [crNormOn_le_iff hK (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU hKU (hh.const_smul c) hm)
    (mul_nonneg (abs_nonneg c) (crNormOn_nonneg r K h))]
  intro m hm x hx
  have hat : ContDiffAt ℝ (m : ℕ∞) h x :=
    (hh.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hm)
  change ‖iteratedFDeriv ℝ m (c • h) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_crNormOn hK hU hKU hh hm hx)
    (abs_nonneg c)

private lemma segment_mem_cthickening_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ρ : ℝ} {y₁ y₂ : E} (hy₂ : y₂ ∈ S) (hdist : ‖y₁ - y₂‖ ≤ ρ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • y₂ + θ • y₁ ∈ Metric.cthickening ρ S := by
  have hd : dist ((1 - θ) • y₂ + θ • y₁) y₂ ≤ ρ := by
    rw [dist_eq_norm, show (1 - θ) • y₂ + θ • y₁ - y₂ = θ • (y₁ - y₂) by module,
      norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hdist
  refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hy₂).trans ?_)
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd

private lemma contDiffOn_chainComp_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ∞} {U : Set E} {m : ℕ} {bs : Fin m → E → E}
    (hbs : ∀ i : Fin m, ContDiffOn ℝ s (bs i) U)
    (hmap : ∀ i : Fin m, Set.MapsTo (bs i) U U) :
    ContDiffOn ℝ s (chainComp bs) U ∧ Set.MapsTo (chainComp bs) U U := by
  induction m with
  | zero =>
    have hid : chainComp bs = id := funext fun _ ↦ rfl
    rw [hid]
    exact ⟨contDiffOn_id, Set.mapsTo_id U⟩
  | succ m ih =>
    obtain ⟨hcd, hm⟩ := ih (fun i ↦ hbs i.castSucc) (fun i ↦ hmap i.castSucc)
    rw [show chainComp bs = bs (Fin.last m) ∘ chainComp (Fin.init bs) from
      funext fun x ↦ chainComp_succ bs x]
    exact ⟨(hbs (Fin.last m)).comp hcd hm, (hmap (Fin.last m)).comp hm⟩

private lemma snd_eq_of_mem_paramLdeMapSet {n l s : ℕ} {I : Set (ConfigSpace l)}
    {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hΦ : Φ ∈ ParamLdeMapSet n l s I) (x : PhaseSpace n × ConfigSpace l) :
    (Φ x).2 = x.2 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hΦ
  rfl

private lemma snd_eq_of_mem_neuralParamLdeMapSet {n l s : ℕ} {I : Set (ConfigSpace l)}
    {σ : ℝ → ℝ} {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hΦ : Φ ∈ NeuralParamLdeMapSet n l s I σ) (x : PhaseSpace n × ConfigSpace l) :
    (Φ x).2 = x.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hΦ
  rfl

private lemma snd_chainComp_eq {α β : Type*} {m : ℕ} (bs : Fin m → α × β → α × β)
    (h : ∀ i : Fin m, ∀ x : α × β, (bs i x).2 = x.2) (x : α × β) :
    (chainComp bs x).2 = x.2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chainComp_succ, h (Fin.last m)]
    exact ih (Fin.init bs) fun i ↦ h i.castSucc

private lemma slice_iteratedFDeriv_eq_pull_left {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {V : Set X} (hV : IsOpen V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) {j : ℕ} (hj : j ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : X} (hx : x ∈ V) :
    let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
    iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x =
      pull (iteratedFDerivWithin ℝ j Ψ (V ×ˢ Set.Icc 0 T) (x, t)) := by
  intro ι₁ pull
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  let a : X × ℝ := (0, t)
  have hpre_V : (⇑ι₁) ⁻¹' ((-a) +ᵥ S_box) = V := by
    ext y; simp [ι₁, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, ht]
  have hvadd_eq : (-a) +ᵥ S_box = V ×ˢ Set.Icc (-t) (T - t) := by
    ext q; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
      Prod.fst_add, Prod.snd_add, zero_add, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hap : a + ι₁ x = (x, t) := by ext <;> simp [a, ι₁]
  have hshift_cont : ContDiffOn ℝ (k : ℕ∞) (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) :=
    hΨ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq; exact hq
  have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₁ hshift_cont
    (hvadd_eq ▸ _root_.UniqueDiffOn.prod hV.uniqueDiffOn
      (uniqueDiffOn_Icc (by linarith : -t < T - t)))
    (by rw [hpre_V]; exact hV.uniqueDiffOn)
    (x := x)
    (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]; exact ⟨hx, ht⟩)
    (i := j) (by exact_mod_cast hj)
  have hcomp_eq : ((fun q : X × ℝ ↦ Ψ (a + q)) ∘ ⇑ι₁) = fun y : X ↦ Ψ (y, t) := by
    ext y; simp [ι₁, a]
  have hshift_eq : iteratedFDerivWithin ℝ j (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) (ι₁ x) =
      iteratedFDerivWithin ℝ j Ψ S_box (x, t) := by
    rw [iteratedFDerivWithin_comp_add_left j a (ι₁ x), vadd_neg_vadd, hap]
  ext v
  conv_lhs => rw [← iteratedFDerivWithin_of_isOpen j hV hx, ← hpre_V, ← hcomp_eq, hclm, hshift_eq]
  simp [S_box, pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

private lemma exists_uniform_iteratedFDeriv_slice_bound {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x‖ ≤ B := by
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S_box := hV.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hKS : K ×ˢ Set.Icc 0 T ⊆ S_box := Set.prod_mono_left hKV
  have hKS_comp : IsCompact (K ×ˢ Set.Icc 0 T) := hK.prod isCompact_Icc
  have hj_bdd : ∀ j ≤ k, ∃ B_j : ℝ, 0 ≤ B_j ∧
      ∀ p ∈ K ×ˢ Set.Icc 0 T, ‖iteratedFDerivWithin ℝ j Ψ S_box p‖ ≤ B_j := by
    intro j hj
    have hcont : ContinuousOn (fun p ↦ ‖iteratedFDerivWithin ℝ j Ψ S_box p‖) (K ×ˢ Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn
        (hΨ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS_ud)).mono hKS
    obtain ⟨B_j, hBj⟩ := hKS_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B_j 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h := hBj p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose B_seq hB_seq using hj_bdd
  let B_fun : ℕ → ℝ := fun j ↦ if hj : j ≤ k then B_seq j hj else 0
  let B : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ B_fun + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ B_fun 0 := by simpa [B_fun] using (hB_seq 0 (Nat.zero_le k)).1
    have hle := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.succ_pos k))
    dsimp only [B]; linarith
  refine ⟨B, hB_pos, fun j hj t ht x hx ↦ ?_⟩
  let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
  have hpull_norm : ‖pull‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, one_mul]
    have hnorm_eq : (∏ i, ‖ι₁ (v i)‖) = ∏ i, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [ι₁, Prod.norm_def]
    simpa only [hnorm_eq] using M.le_opNorm fun i ↦ ι₁ (v i)
  rw [slice_iteratedFDeriv_eq_pull_left hT hV hΨ hj ht (hKV hx)]
  have hBj_le : ‖iteratedFDerivWithin ℝ j Ψ S_box (x, t)‖ ≤ B := by
    refine ((hB_seq j hj).2 (x, t) ⟨hx, ht⟩).trans ?_
    have h1 : B_seq j hj ≤ B_fun j := by simp [B_fun, hj]
    have h2 := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [B]; linarith
  exact (pull.le_opNorm _).trans
    ((mul_le_mul hpull_norm hBj_le (norm_nonneg _) zero_le_one).trans_eq (one_mul B))

private lemma exists_crNormOn_paramFlow_sub_euler_le {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δt, 0 ≤ Δt → Δt ≤ T → ∀ t₀ ∈ Set.Icc 0 (T - Δt),
      crNormOn r S (fun x ↦ paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
        (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) ≤ C * Δt ^ 2 := by
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  let g_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ (paramForcedHamiltonianVecField H f p.1.1 p.2 p.1.2, 0)
  have hg_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g_aug (Ω ×ˢ Set.Icc 0 T) :=
    ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
          (s := Ω ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, hp.1.2⟩).prodMk contDiffOn_const
  obtain ⟨W, F_bump, _, _, hW, hSW, _, hF_univ, _, _, _, hLip, _, hagree_vec, hagree_flow⟩ :=
    exists_bumped_flow_on_open hsys.1 (isOpen_univ.prod hsys.2.1) hg_aug
      (fun t s x ↦ (paramLagrangeDAlembertFlow T H f t s x, x.2))
      (fun x hx _ hs ↦ (continuousOn_odeTimeFlow (hsys.isRegularGlobalOde_at hx.2) hs x.1).prodMk
        continuousOn_const)
      (fun x _ _ hs ↦ Prod.ext (paramLagrangeDAlembertFlow_self T H f hs x) rfl)
      (fun _ hx _ _ _ _ ↦ ⟨trivial, hx.2⟩)
      (fun x hx _ hs τ hτ ↦ (hasDerivWithinAt_paramLagrangeDAlembertFlow hsys hs hx.2 hτ).prodMk
        (hasDerivWithinAt_const τ _ x.2))
      (fun y hy s hs γ hc hi _ hd t ht ↦ by
        have hsnd : ∀ τ ∈ Set.Icc 0 T, (γ τ).2 = y.2 := fun τ hτ ↦
          eqOn_Icc_of_hasDerivWithinAt_ode (r := 0) (g := fun _ : ConfigSpace l × ℝ ↦ 0)
            ⟨hsys.1, contDiffOn_const, fun w₀ _ _ ↦ ⟨fun _ ↦ w₀, continuousOn_const, rfl,
              fun _ _ ↦ hasDerivWithinAt_const _ _ w₀⟩⟩
            hs hc.snd continuousOn_const (fun u hu ↦ (hd u hu).snd)
            (fun _ _ ↦ hasDerivWithinAt_const _ _ y.2) (congrArg Prod.snd hi) hτ
        exact Prod.ext (paramLagrangeDAlembertFlow_eq_of_traj hsys hs hy.2 hc.fst
          (congrArg Prod.fst hi) (fun u hu ↦ by
            have hdf := (hd u hu).fst; dsimp only [g_aug] at hdf; rwa [hsnd u hu] at hdf) t ht)
          (hsnd t ht).symm)
      hS hSI
  let g_bump : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ F_bump p.2 p.1
  have hg_bump_reg : IsRegularGlobalOde r T g_bump :=
    ⟨hsys.1, hF_univ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩,
      fun x₀ t₀ ht₀ ↦ ⟨fun τ ↦ ODE.nonautFlow F_bump 0 T t₀ x₀ τ,
        ODE.continuousOn_nonautFlow ht₀ hF_univ.continuousOn hLip x₀,
        ODE.nonautFlow_init F_bump ht₀ x₀,
        fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_univ.continuousOn hLip x₀ ht⟩⟩
  have hflow_bump : ∀ x ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      odeTimeFlow T g_bump t t₀ x = (paramLagrangeDAlembertFlow T H f t t₀ x, x.2) :=
    fun x hx t₀ ht₀ t ht ↦
      (odeTimeFlow_eq_of_traj hg_bump_reg ht₀
        (ODE.continuousOn_nonautFlow ht₀ hF_univ.continuousOn hLip x)
        (ODE.nonautFlow_init F_bump ht₀ x)
        (fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_univ.continuousOn hLip x hτ) t ht).trans
        (hagree_flow x hx t₀ ht₀ t ht).symm
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hg_bump_reg hS
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  refine ⟨C_eu, hCeu_pos, fun Δt hΔt0 hΔtT t₀ ht₀ ↦ ?_⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt0]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt0], by linarith [ht₀.2]⟩
  have hgb_slice : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ g_bump (x, t₀)) W :=
    ((hg_bump_reg.2.1.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht₀_Icc⟩).mono
      (Set.subset_univ _)
  have hq_sm : ContDiffOn ℝ (r : ℕ∞)
      (fun x ↦ odeTimeFlow T g_bump (t₀ + Δt) t₀ x - (x + Δt • g_bump (x, t₀))) W :=
    ((contDiff_odeTimeFlow hg_bump_reg ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn.sub
      (contDiffOn_id.add (hgb_slice.const_smul Δt))
  have heq_W : Set.EqOn
      (fun x ↦ paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
        (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2))
      (⇑π₁ ∘ fun x ↦ odeTimeFlow T g_bump (t₀ + Δt) t₀ x - (x + Δt • g_bump (x, t₀))) W := by
    intro x hx
    dsimp only [Function.comp_apply, π₁]
    rw [hflow_bump x hx t₀ ht₀_Icc (t₀ + Δt) ht₁_Icc]
    have hgb_eq : g_bump (x, t₀) = (paramForcedHamiltonianVecField H f x.1 t₀ x.2, 0) :=
      hagree_vec t₀ ht₀_Icc x hx
    rw [hgb_eq]
    simp
  exact (crNormOn_clm_comp_left_le_of_eqOn hS hW hSW π₁ hπ₁ hq_sm heq_W).trans
    (hCeu Δt hΔt0 hΔtT t₀ ht₀)

end Helpers

/-! ### 2. Parametric Lie-Trotter and Explicit Augmented LDE Approximations -/

section ParametricLieTrotterAndLdeApprox

/-- Every parametric Lagrange-d'Alembert map `φ ∈ ParamLagrangeDAlembertMapSet n l r I` is
realized on `Set.univ ×ˢ I` by `paramLagrangeDAlembertFlow T H f T 0` for a regular parametric
forced Hamiltonian system `(T, H, f)` such that, for every compact `K ⊆ PhaseSpace n × I` and
`ε > 0`, an `N`-fold parametric Lie-Trotter iteration approximates `φ` within `ε` in `crNormOn`. -/
theorem exists_crNormOn_paramLieTrotter_sub_lt_of_mem_paramLagrangeDAlembertMapSet
    {n l r : ℕ} {I : Set (ConfigSpace l)} {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I) :
    ∃ (T : ℝ) (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
      (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n),
      IsRegularParamForcedHamiltonianSystem r T I H f ∧
      Set.EqOn φ (paramLagrangeDAlembertFlow T H f T 0) (Set.univ ×ˢ I) ∧
      ∀ {K : Set (PhaseSpace n × ConfigSpace l)}, IsCompact K → K ⊆ Set.univ ×ˢ I →
        ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, 0 < N ∧
          crNormOn r K (fun x ↦
            φ x - (oneStepIter (augOneStep (paramLieTrotterStep H f)) (T / (N : ℝ)) N x).1) <
            ε := by
  obtain ⟨_, T, H, f, hsys, hEqOn⟩ := mem_paramLagrangeDAlembertMapSet.mp hφ
  refine ⟨T, H, f, hsys, hEqOn, fun {K} hK hKI {ε} hε ↦ ?_⟩
  have hT_pos : 0 < T := hsys.1
  have hΩ : IsOpen ((Set.univ : Set (PhaseSpace n)) ×ˢ I) := isOpen_univ.prod hsys.2.1
  obtain ⟨C_K, Δt_K, hCK_pos, hΔtK_pos, hconv⟩ :=
    exists_crNormOn_paramLieTrotterStep_convergence hsys hK hKI
  have hm_pos : 0 < min Δt_K T := lt_min hΔtK_pos hT_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (max (T / min Δt_K T) ((C_K * T) / ε)))
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < N := (le_max_left 1 _).trans_lt hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT_pos hN_real
  have hh_lt : h < min Δt_K T := by
    have hge : T / min Δt_K T < N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : T < (N : ℝ) * min Δt_K T := (div_lt_iff₀ hm_pos).mp hge
    dsimp only [h]
    rw [div_lt_iff₀ hN_real]
    linarith
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real.ne'
  have hN_floor : N ≤ ⌊T / h⌋₊ := by
    have hdiv : T / h = N := by dsimp only [h]; field_simp [hT_pos.ne', hN_real.ne']
    rw [hdiv, Nat.floor_natCast]
  have hCK_lt : C_K * h < ε := by
    have hge : (C_K * T) / ε < N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : C_K * T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hge
    dsimp only [h]
    rw [mul_div_assoc', div_lt_iff₀ hN_real]
    linarith
  have hbound := hconv h ⟨hh_pos, hh_lt⟩ N hN_floor
  rw [hNh_eq] at hbound
  have hcongr : crNormOn r K (fun x ↦
      φ x - (oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1) =
      crNormOn r K (fun x ↦ (oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1 -
        paramLagrangeDAlembertFlow T H f T 0 x) := by
    have heq : crNormOn r K (fun x ↦
        φ x - (oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1) =
        crNormOn r K (fun x ↦ paramLagrangeDAlembertFlow T H f T 0 x -
          (oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1) :=
      crNormOn_congr_open hΩ hKI fun x hx ↦ by rw [hEqOn hx]
    rw [heq, show (fun x ↦ paramLagrangeDAlembertFlow T H f T 0 x -
        (oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1) =
      fun x ↦ -((oneStepIter (augOneStep (paramLieTrotterStep H f)) h N x).1 -
        paramLagrangeDAlembertFlow T H f T 0 x) from funext fun _ ↦ (neg_sub _ _).symm,
      crNormOn_neg]
  refine ⟨N, hN_pos, ?_⟩
  rw [hcongr]
  exact hbound.trans_lt hCK_lt

/-- Every parametric Lagrange-d'Alembert map `φ ∈ ParamLagrangeDAlembertMapSet n l r I` can be
approximated in the compact-set $C^r(K)$ seminorm to any accuracy `ε > 0` by the first component of
a finite composition of explicit $C^{r+1}$ augmented Lagrange-d'Alembert-Euler maps in
`ParamLdeMapSet n l (r + 1) I`. -/
theorem exists_paramLdeMapSet_chainComp_sub_lt_of_mem_paramLagrangeDAlembertMapSet
    {n l r : ℕ} {I : Set (ConfigSpace l)} {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, blocks i ∈ ParamLdeMapSet n l (r + 1) I) ∧
      crNormOn r K (fun x ↦ φ x - (chainComp blocks x).1) < ε := by
  obtain ⟨_, T, H, f, hsys, hEqOn⟩ := mem_paramLagrangeDAlembertMapSet.mp hφ
  have hT : 0 < T := hsys.1
  have hI : IsOpen I := hsys.2.1
  have hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) := hsys.2.2.1
  have hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)) := hsys.2.2.2.1
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hI
  obtain ⟨K_bar, U_bar, C_err, δ_max, hK_bar, hKbar_Ω, hU_bar, hUbar_Ω, _, hKbar_Ubar,
      hCerr_pos, hδmax_pos, _, herr⟩ :=
    crNormOn_paramHam_oneStep_error_of_defect hsys hK hKI
  obtain ⟨H_cut, C_cut, hCcut_pos, hH_cut_cd, _, _, hreg_h, _, hbound_h⟩ :=
    exists_cutoff_paramHamFlow_euler_sub_le hT hI hH hK_bar hKbar_Ω
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_crNormOn_paramFlow_sub_euler_le hsys hK_bar hKbar_Ω
  obtain ⟨η, hη_pos, hthick_Ω⟩ := hK_bar.exists_thickening_subset_open hΩ hKbar_Ω
  let ρ_dom : ℝ := min 1 (η / 2)
  have hρ_pos : 0 < ρ_dom := lt_min zero_lt_one (half_pos hη_pos)
  let K_dom : Set (PhaseSpace n × ConfigSpace l) := Metric.cthickening ρ_dom K_bar
  let V_dom : Set (PhaseSpace n × ConfigSpace l) := Metric.thickening (2 * η / 3) K_bar
  have hK_dom : IsCompact K_dom := hK_bar.cthickening
  have hV_dom : IsOpen V_dom := Metric.isOpen_thickening
  have hKV_dom : K_dom ⊆ V_dom := Metric.cthickening_subset_thickening
    (δ₁ := ⟨ρ_dom, hρ_pos.le⟩) (lt_of_le_of_lt (min_le_right _ _) (by linarith)) K_bar
  have hVdom_Ω : V_dom ⊆ Ω := (Metric.thickening_mono (by linarith) K_bar).trans hthick_Ω
  let F_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n :=
    fun p ↦ ((0 : ConfigSpace n), f (p.1.1, p.2, p.1.2))
  have hF_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_aug (V_dom ×ˢ Set.Icc 0 T) :=
    contDiffOn_const.prodMk (hf.comp ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
        (s := V_dom ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, (hVdom_Ω hp.1).2⟩)
  obtain ⟨B_F, hBF_pos, hBF⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hT hK_dom hV_dom hKV_dom hF_aug
  let X0_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ (paramForcedHamiltonianVecField H 0 p.1.1 p.2 p.1.2, (0 : ConfigSpace l))
  have hX0_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) X0_aug (U_bar ×ˢ Set.Icc 0 T) :=
    ((contDiffOn_paramForcedHamiltonianVecField hT hI hH contDiffOn_const).comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
          (s := U_bar ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, (hUbar_Ω hp.1).2⟩).prodMk contDiffOn_const
  obtain ⟨B_X0, hBX0_pos, hBX0⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hT hK_bar hU_bar hKbar_Ubar hX0_aug
  let C_H : ℝ := C_cut + B_X0
  have hCH_pos : 0 < C_H := add_pos hCcut_pos hBX0_pos
  let h_max : ℝ := min 1 (min T (ρ_dom / C_H))
  have hhmax_pos : 0 < h_max := lt_min zero_lt_one (lt_min hT (div_pos hρ_pos hCH_pos))
  let B_id : ℝ :=
    crNormOn r K_bar (id : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l)
  let B_Phi : ℝ := B_id + ρ_dom
  have hBid_nn : 0 ≤ B_id := crNormOn_nonneg r K_bar id
  have hBPhi_nn : 0 ≤ B_Phi := add_nonneg hBid_nn hρ_pos.le
  let C_comp : ℝ := crCompDiffConst r B_F B_Phi B_id
  have hCcomp_nn : 0 ≤ C_comp := crCompDiffConst_nonneg r hBF_pos.le hBPhi_nn hBid_nn
  let M_def : ℝ := C_cut + C_comp * C_H + C_eu
  have hMdef_pos : 0 < M_def := by dsimp only [M_def]; positivity
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁_norm : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  let hamStep (h t₀ : ℝ) : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
    odeTimeFlow h (fun p ↦ (sympHamVecField (fun w ↦ H_cut t₀ (w, p.1.2)) p.1.1, 0)) h 0
  let F_hat (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
    paramForcingEulerStep f t₁ t₀ (hamStep (t₁ - t₀) t₀ x)
  have hF_hat_props : ∀ {h : ℝ}, 0 < h → h ≤ h_max → ∀ t ∈ Set.Icc 0 (T - h),
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (F_hat (t + h) t) Ω ∧
      crNormOn r K_bar (fun x ↦ F_hat (t + h) t x - paramLagrangeDAlembertFlow T H f (t + h) t x) ≤
        M_def * h ^ 2 := by
    intro h hh0 hh_max t ht
    have hh1 : h ≤ 1 := hh_max.trans (min_le_left _ _)
    have hh_rho : C_H * h ≤ ρ_dom := by
      have hle : h ≤ ρ_dom / C_H := hh_max.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [mul_comm]
      exact (le_div_iff₀ hCH_pos).mp hle
    have hhT : h ≤ T := hh_max.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2, hh0]⟩
    have hth_Icc : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht.1, hh0], by linarith [ht.2]⟩
    let Φ_H : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l := hamStep h t
    have hΦ_reg := hreg_h t ht_Icc h hh0
    have hΦ_cd1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ_H :=
      contDiff_odeTimeFlow hΦ_reg (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le)
    have hΦ_r : ContDiff ℝ (r : ℕ∞) Φ_H := hΦ_cd1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hΦ_snd : ∀ x : PhaseSpace n × ConfigSpace l, (Φ_H x).2 = x.2 := fun x ↦
      odeTimeFlow_prod_zero_snd
        (V := fun y : PhaseSpace n × ConfigSpace l ↦
          sympHamVecField (fun w ↦ H_cut t (w, y.2)) y.1)
        hΦ_reg (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le) x
    have hΦ_maps_Ω : Set.MapsTo Φ_H Ω Ω := fun x hx ↦ ⟨trivial, (hΦ_snd x).symm ▸ hx.2⟩
    let F_t : PhaseSpace n × ConfigSpace l → PhaseSpace n := fun w ↦ F_aug (w, t)
    have hFt_Ω : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t Ω :=
      contDiffOn_const.prodMk (hf.comp ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun w : PhaseSpace n × ConfigSpace l ↦ (w.1, t, w.2)).contDiffOn (s := Ω))
        fun _ hw ↦ ⟨trivial, ht_Icc, hw.2⟩)
    have hFt_V : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t V_dom := hFt_Ω.mono hVdom_Ω
    have hFt_U : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t U_bar := hFt_Ω.mono hUbar_Ω
    have hFt_Ur : ContDiffOn ℝ (r : ℕ∞) F_t U_bar := hFt_U.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    let X0_t : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l := fun w ↦ X0_aug (w, t)
    have hX0_U : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) X0_t U_bar :=
      hX0_aug.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := U_bar))
        fun _ hw ↦ ⟨hw, ht_Icc⟩
    have hX0_Ur : ContDiffOn ℝ (r : ℕ∞) X0_t U_bar :=
      hX0_U.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hF_hat_eq : F_hat (t + h) t = fun x ↦ (Φ_H x).1 + h • F_t (Φ_H x) := by
      funext x; refine Prod.ext ?_ ?_
      · simp [F_hat, paramForcingEulerStep_fst, Φ_H, F_t, F_aug]
      · simp [F_hat, paramForcingEulerStep_snd, Φ_H, F_t, F_aug,
          add_sub_cancel_left]
    have hF_hat_cd1 : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (F_hat (t + h) t) Ω := by
      rw [hF_hat_eq]
      exact (contDiff_fst.comp hΦ_cd1).contDiffOn.add
        ((hFt_Ω.comp hΦ_cd1.contDiffOn hΦ_maps_Ω).const_smul h)
    have hF_hat_Ur : ContDiffOn ℝ (r : ℕ∞) (F_hat (t + h) t) U_bar :=
      (hF_hat_cd1.mono hUbar_Ω).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hX0_bound : crNormOn r K_bar X0_t ≤ B_X0 := by
      rw [crNormOn_le_iff hK_bar (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU_bar hKbar_Ubar
        hX0_Ur hm) hBX0_pos.le]
      intro m hm x hx
      exact hBX0 m (Nat.le_succ_of_le hm) t ht_Icc x hx
    have hΦ_eu : crNormOn r K_bar (fun x ↦ Φ_H x - (x + h • X0_t x)) ≤ C_cut * h ^ 2 :=
      hbound_h t ht_Icc h hh0 hh1
    have hΦ_sub_id : crNormOn r K_bar (fun x ↦ Φ_H x - id x) ≤ C_H * h := by
      have hsplit : (fun x ↦ Φ_H x - id x) =
          fun x ↦ (Φ_H x - (x + h • X0_t x)) + h • X0_t x := funext fun x ↦ by
        dsimp only [id_eq]; abel
      have hcd_diff : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ Φ_H x - (x + h • X0_t x)) U_bar :=
        hΦ_r.contDiffOn.sub (contDiffOn_id.add (hX0_Ur.const_smul h))
      have hadd := crNormOn_add_le hK_bar hU_bar hKbar_Ubar hcd_diff (hX0_Ur.const_smul h)
      have hsm_le : crNormOn r K_bar (fun x ↦ h • X0_t x) ≤ h * B_X0 := by
        calc crNormOn r K_bar (fun x ↦ h • X0_t x)
          _ ≤ |h| * crNormOn r K_bar X0_t :=
            crNormOn_const_smul_le hK_bar hU_bar hKbar_Ubar h hX0_Ur
          _ ≤ h * B_X0 := by rw [abs_of_pos hh0]; exact mul_le_mul_of_nonneg_left hX0_bound hh0.le
      have hsq : h ^ 2 ≤ h := by nlinarith [hh0, hh1]
      rw [hsplit]
      calc crNormOn r K_bar (fun x ↦ (Φ_H x - (x + h • X0_t x)) + h • X0_t x)
        _ ≤ crNormOn r K_bar (fun x ↦ Φ_H x - (x + h • X0_t x)) +
              crNormOn r K_bar (fun x ↦ h • X0_t x) := hadd
        _ ≤ C_cut * h ^ 2 + h * B_X0 := add_le_add hΦ_eu hsm_le
        _ ≤ C_cut * h + h * B_X0 := by gcongr
        _ = C_H * h := by dsimp only [C_H]; ring
    have hΦ_sub_rho : crNormOn r K_bar (fun x ↦ Φ_H x - id x) ≤ ρ_dom := hΦ_sub_id.trans hh_rho
    have hseg : ∀ x ∈ K_bar, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) • id x + θ • Φ_H x ∈ K_dom := fun x hx θ hθ ↦ by
      have h0 := norm_iteratedFDeriv_le_crNormOn_of_contDiff hK_bar
        (hΦ_r.sub contDiff_id) (Nat.zero_le r) hx
      rw [norm_iteratedFDeriv_zero] at h0
      exact segment_mem_cthickening_radius hx (h0.trans hΦ_sub_rho) hθ
    have hΦ_BPhi : crNormOn r K_bar Φ_H ≤ B_Phi := by
      have heq : Φ_H = fun x ↦ id x + (Φ_H x - id x) := funext fun _ ↦ by abel
      rw [heq]
      have hadd := crNormOn_add_le_of_contDiff hK_bar contDiff_id (hΦ_r.sub contDiff_id)
      dsimp only [B_Phi, B_id]
      linarith
    have hFt_dom : crNormOn (r + 1) K_dom F_t ≤ B_F := by
      rw [crNormOn_le_iff hK_dom (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hV_dom hKV_dom
        hFt_V hm) hBF_pos.le]
      intro m hm y hy
      exact hBF m hm t ht_Icc y hy
    have hcomp_F : crNormOn r K_bar (fun x ↦ F_t (Φ_H x) - F_t (id x)) ≤ C_comp * (C_H * h) := by
      have hc := crNormOn_comp_sub_le hK_bar hU_bar hKbar_Ubar hK_dom hV_dom hKV_dom hseg
        hΦ_r.contDiffOn contDiffOn_id hFt_V hBF_pos.le hFt_dom hBPhi_nn hΦ_BPhi hBid_nn le_rfl
      exact hc.trans (mul_le_mul_of_nonneg_left hΦ_sub_id hCcomp_nn)
    have hFt_Phi_Ur : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ F_t (Φ_H x)) U_bar :=
      ((hFt_Ω.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp hΦ_r.contDiffOn hΦ_maps_Ω).mono hUbar_Ω
    have hsm_F : crNormOn r K_bar (fun x ↦ h • (F_t (Φ_H x) - F_t (id x))) ≤
        (C_comp * C_H) * h ^ 2 := by
      calc crNormOn r K_bar (fun x ↦ h • (F_t (Φ_H x) - F_t (id x)))
        _ ≤ |h| * crNormOn r K_bar (fun x ↦ F_t (Φ_H x) - F_t (id x)) :=
            crNormOn_const_smul_le hK_bar hU_bar hKbar_Ubar h (hFt_Phi_Ur.sub hFt_Ur)
        _ ≤ h * (C_comp * (C_H * h)) := by
            rw [abs_of_pos hh0]; exact mul_le_mul_of_nonneg_left hcomp_F hh0.le
        _ = (C_comp * C_H) * h ^ 2 := by ring
    have hvf_eq : ∀ x : PhaseSpace n × ConfigSpace l,
        paramForcedHamiltonianVecField H f x.1 t x.2 = (X0_t x).1 + F_t x := fun x ↦
      Prod.ext (by simp [X0_t, X0_aug, F_t, F_aug]) (by simp [X0_t, X0_aug, F_t, F_aug])
    have heu_Fhat : crNormOn r K_bar (fun x ↦
        F_hat (t + h) t x - (x.1 + h • paramForcedHamiltonianVecField H f x.1 t x.2)) ≤
        (C_cut + C_comp * C_H) * h ^ 2 := by
      have heq : (fun x ↦
          F_hat (t + h) t x - (x.1 + h • paramForcedHamiltonianVecField H f x.1 t x.2)) =
          fun x ↦ π₁ (Φ_H x - (x + h • X0_t x)) + h • (F_t (Φ_H x) - F_t (id x)) :=
        funext fun x ↦ by rw [hF_hat_eq, hvf_eq]; dsimp only [id_eq, π₁]; simp; module
      have hcd1 : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ π₁ (Φ_H x - (x + h • X0_t x))) U_bar :=
        π₁.contDiff.comp_contDiffOn (hΦ_r.contDiffOn.sub (contDiffOn_id.add (hX0_Ur.const_smul h)))
      have hcd2 : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ h • (F_t (Φ_H x) - F_t (id x))) U_bar :=
        (hFt_Phi_Ur.sub hFt_Ur).const_smul h
      have hfst_le : crNormOn r K_bar (fun x ↦ π₁ (Φ_H x - (x + h • X0_t x))) ≤ C_cut * h ^ 2 :=
        (crNormOn_clm_comp_left_le_of_eqOn hK_bar hU_bar hKbar_Ubar π₁ hπ₁_norm
          (hΦ_r.contDiffOn.sub (contDiffOn_id.add (hX0_Ur.const_smul h)))
          fun _ _ ↦ rfl).trans hΦ_eu
      rw [heq]
      exact (crNormOn_add_le hK_bar hU_bar hKbar_Ubar hcd1 hcd2).trans
        ((add_le_add hfst_le hsm_F).trans_eq (by ring))
    have hvf_Ur : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ paramForcedHamiltonianVecField H f x.1 t x.2) U_bar := by
      have heq : (fun x ↦ paramForcedHamiltonianVecField H f x.1 t x.2) =
          fun x ↦ (X0_t x).1 + F_t x := funext hvf_eq
      rw [heq]
      exact (contDiff_fst.comp_contDiffOn hX0_Ur).add hFt_Ur
    have heu_ode : crNormOn r K_bar (fun x ↦
        (x.1 + h • paramForcedHamiltonianVecField H f x.1 t x.2) -
          paramLagrangeDAlembertFlow T H f (t + h) t x) ≤ C_eu * h ^ 2 := by
      have hneg : (fun x ↦ (x.1 + h • paramForcedHamiltonianVecField H f x.1 t x.2) -
            paramLagrangeDAlembertFlow T H f (t + h) t x) =
          fun x ↦ -(paramLagrangeDAlembertFlow T H f (t + h) t x -
            (x.1 + h • paramForcedHamiltonianVecField H f x.1 t x.2)) :=
        funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
      exact hCeu h hh0.le hhT t ht
    have hflow_Ur : ContDiffOn ℝ (r : ℕ∞) (paramLagrangeDAlembertFlow T H f (t + h) t) U_bar :=
      ((contDiffOn_paramLagrangeDAlembertFlow hsys ht_Icc hth_Icc).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).mono hUbar_Ω
    have htri := crNormOn_sub_triangle hK_bar hU_bar hKbar_Ubar hF_hat_Ur
      (contDiff_fst.contDiffOn.add (hvf_Ur.const_smul h)) hflow_Ur
    refine ⟨hF_hat_cd1, ?_⟩
    calc crNormOn r K_bar (fun x ↦
          F_hat (t + h) t x - paramLagrangeDAlembertFlow T H f (t + h) t x)
      _ ≤ _ := htri
      _ ≤ (C_cut + C_comp * C_H) * h ^ 2 + C_eu * h ^ 2 := add_le_add heu_Fhat heu_ode
      _ = M_def * h ^ 2 := by dsimp only [M_def]; ring
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max 1 (max (T / h_max) (max ((M_def * T) / δ_max) ((2 * C_err * M_def * T) / ε))))
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < N := (le_max_left 1 _).trans_lt hN_gt
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / (N : ℝ)
  have hh0 : 0 < h := div_pos hT hN_real
  have hh_max : h ≤ h_max := by
    have hge : T / h_max < N := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
    have hmul : T < (N : ℝ) * h_max := (div_lt_iff₀ hhmax_pos).mp hge
    dsimp only [h]; rw [div_le_iff₀ hN_real]; linarith
  have hhT : h ≤ T := hh_max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real.ne'
  have hδ_le : M_def * h ≤ δ_max := by
    have hge : (M_def * T) / δ_max < N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN_gt
    have hmul : M_def * T < (N : ℝ) * δ_max := (div_lt_iff₀ hδmax_pos).mp hge
    dsimp only [h]; rw [mul_div_assoc', div_le_iff₀ hN_real]; linarith
  have hCerr_lt : C_err * (M_def * h) < ε / 2 := by
    have hge : (2 * C_err * M_def * T) / ε < N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN_gt
    have hmul : 2 * C_err * M_def * T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hge
    dsimp only [h]
    have hprod : C_err * (M_def * (T / (N : ℝ))) = (C_err * M_def * T) / (N : ℝ) := by ring
    rw [hprod, div_lt_iff₀ hN_real]; linarith
  obtain ⟨_, _, hglobal_err⟩ := herr F_hat h (M_def * h) hh0 hhT (by positivity) hδ_le
    (fun t ht ↦ ((hF_hat_props hh0 hh_max t ht).1.of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).mono hUbar_Ω)
    (fun t ht ↦ (hF_hat_props hh0 hh_max t ht).2.trans_eq (by ring))
    N hNh_eq.le
  rw [hNh_eq] at hglobal_err
  let A : Fin N → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
    fun k ↦ augOneStep F_hat ((((k : ℕ) + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h)
  have hiter_eq : oneStepIter (augOneStep F_hat) h N = chainComp A := by
    have hgen : ∀ k : ℕ, oneStepIter (augOneStep F_hat) h k =
        chainComp (fun j : Fin k ↦
          augOneStep F_hat ((((j : ℕ) + 1 : ℕ) : ℝ) * h) ((j : ℝ) * h)) := by
      intro k
      induction k with
      | zero => funext x; rfl
      | succ k ih =>
        funext x
        rw [oneStepIter_succ, ih, chainComp_succ]
        rfl
    exact hgen N
  have hk_mem : ∀ k : Fin N, (k : ℝ) * h ∈ Set.Icc 0 (T - h) := fun k ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hh0.le, ?_⟩
    have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hle : ((k : ℕ) + 1 : ℝ) * h ≤ T := by
      calc ((k : ℕ) + 1 : ℝ) * h
        _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk1 hh0.le
        _ = T := hNh_eq
    linarith
  have hk_Icc : ∀ k : Fin N, (k : ℝ) * h ∈ Set.Icc 0 T := fun k ↦
    ⟨(hk_mem k).1, by linarith [(hk_mem k).2, hh0]⟩
  have hA_eq_comp : ∀ k : Fin N, A k =
      augOneStep (paramForcingEulerStep f) ((k : ℝ) * h + h) ((k : ℝ) * h) ∘
        hamStep h ((k : ℝ) * h) := fun k ↦ by
    have hadd : (((k : ℕ) + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    have hsnd := fun x ↦ odeTimeFlow_prod_zero_snd
      (V := fun y : PhaseSpace n × ConfigSpace l ↦
        sympHamVecField (fun w ↦ H_cut ((k : ℝ) * h) (w, y.2)) y.1)
      (hreg_h ((k : ℝ) * h) (hk_Icc k) h hh0)
      (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le) x
    funext x
    refine Prod.ext ?_ ?_
    · simp only [A, augOneStep_fst, Function.comp_apply, F_hat, hadd, add_sub_cancel_left]
    · simp only [A, augOneStep_snd, Function.comp_apply]
      exact (hsnd x).symm
  have hA_cd : ∀ k : Fin N, ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (A k) Ω := fun k ↦ by
    have hadd : (((k : ℕ) + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    have hcd1 := (hF_hat_props hh0 hh_max ((k : ℝ) * h) (hk_mem k)).1
    rw [show A k = fun x ↦ (F_hat ((k : ℝ) * h + h) ((k : ℝ) * h) x, x.2) from
      funext fun x ↦ by simp only [A, augOneStep_def, hadd]]
    exact hcd1.prodMk contDiffOn_snd
  have hA_map : ∀ (k : ℕ) (hk : k ≤ N), Set.MapsTo (chainComp (A ∘ Fin.castLE hk)) K Ω :=
    fun k hk x hx ↦ ⟨trivial, by
      rw [snd_chainComp_eq (A ∘ Fin.castLE hk) (fun _ _ ↦ augOneStep_snd _ _ _ _) x]
      exact (hKI hx).2⟩
  obtain ⟨K_stage, δ_stage, hspec, hbound⟩ :=
    exists_deltas_crNormOn_chainComp_sub_lt hK hΩ hKI hA_cd hA_map (half_pos hε)
  have hfactor : ∀ k : Fin N,
      ∃ (len_k : ℕ) (seg_k : Fin len_k →
          PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
        (∀ j : Fin len_k, seg_k j ∈ ParamLdeMapSet n l (r + 1) I) ∧
        crNormOn r (K_stage k) (fun x ↦ A k x - chainComp seg_k x) < δ_stage k := by
    intro k
    let t_k : ℝ := (k : ℝ) * h
    have hf_slice : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun x : PhaseSpace n × ConfigSpace l ↦ f (x.1, t_k, x.2)) Ω :=
      hf.comp ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun x : PhaseSpace n × ConfigSpace l ↦ (x.1, t_k, x.2)).contDiffOn (s := Ω))
        fun _ hx ↦ ⟨trivial, hk_Icc k, hx.2⟩
    let force_k : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
      augOneStep (paramForcingEulerStep f) (t_k + h) t_k
    have hforce_mem : force_k ∈ ParamLdeMapSet n l (r + 1) I :=
      augOneStep_paramForcingEulerStep_mem_paramLdeMapSet (t_k + h) t_k hf_slice
    have hforce_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) force_k Ω :=
      contDiffOn_of_mem_paramLdeMapSet hI hforce_mem
    have hham_reg := hreg_h t_k (hk_Icc k) h hh0
    have hham_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (hamStep h t_k) :=
      contDiff_odeTimeFlow hham_reg (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le)
    have hham_map : Set.MapsTo (hamStep h t_k) (K_stage k) Ω := fun x hx ↦ ⟨trivial, by
      rw [odeTimeFlow_prod_zero_snd
        (V := fun y : PhaseSpace n × ConfigSpace l ↦
          sympHamVecField (fun w ↦ H_cut t_k (w, y.2)) y.1)
        hham_reg (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le) x]
      exact ((hspec k).2.1 hx).2⟩
    obtain ⟨η_k, hη_k, hcomp_k⟩ := exists_delta_crNormOn_comp_sub_lt (hspec k).1 hΩ (hspec k).2.1
      hΩ (hham_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn hforce_cd hham_map
      (hspec k).2.2
    obtain ⟨m_k, hamBlocks_k, hham_mem_k, hham_err_k⟩ :=
      exists_paramLdeMapSet_chainComp_hamFlow_sub_lt I (hH_cut_cd t_k (hk_Icc k)) hh0 hham_reg
        (hspec k).1 hη_k
    have hham_blocks_cd : ContDiffOn ℝ (r : ℕ∞) (chainComp hamBlocks_k) Ω :=
      (contDiffOn_chainComp_mapsTo
        (fun j ↦ (contDiffOn_of_mem_paramLdeMapSet hI (hham_mem_k j)).of_le
          (Nat.cast_le.mpr (Nat.le_succ r)))
        (fun j x hx ↦ ⟨trivial, (snd_eq_of_mem_paramLdeMapSet (hham_mem_k j) x).symm ▸ hx.2⟩)).1
    have hham_err_neg : crNormOn r (K_stage k)
        (fun x ↦ hamStep h t_k x - chainComp hamBlocks_k x) < η_k := by
      have hneg : (fun x ↦ hamStep h t_k x - chainComp hamBlocks_k x) =
          fun x ↦ -(chainComp hamBlocks_k x - hamStep h t_k x) :=
        funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
      exact hham_err_k
    let seg_k : Fin (m_k + 1) → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
      Fin.snoc hamBlocks_k force_k
    have hseg_mem : ∀ j : Fin (m_k + 1), seg_k j ∈ ParamLdeMapSet n l (r + 1) I :=
      Fin.lastCases (by simpa only [seg_k, Fin.snoc_last] using hforce_mem)
        (fun i ↦ by simpa only [seg_k, Fin.snoc_castSucc] using hham_mem_k i)
    have hseg_eq : chainComp seg_k = fun x ↦ force_k (chainComp hamBlocks_k x) := by
      funext x
      rw [chainComp_succ]
      simp [seg_k]
    refine ⟨m_k + 1, seg_k, hseg_mem, ?_⟩
    rw [hA_eq_comp k, hseg_eq]
    exact (hcomp_k (chainComp hamBlocks_k) hham_blocks_cd hham_err_neg).2
  choose len seg hseg_mem hseg_err using hfactor
  let B : Fin N → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
    fun k ↦ chainComp (seg k)
  have hB_cd : ∀ k : Fin N, ContDiffOn ℝ (r : ℕ∞) (B k) Ω := fun k ↦
    (contDiffOn_chainComp_mapsTo
      (fun j ↦ (contDiffOn_of_mem_paramLdeMapSet hI (hseg_mem k j)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun j x hx ↦ ⟨trivial, (snd_eq_of_mem_paramLdeMapSet (hseg_mem k j) x).symm ▸ hx.2⟩)).1
  have hAB_err : crNormOn r K (fun x ↦ chainComp A x - chainComp B x) < ε / 2 :=
    hbound B hB_cd hseg_err
  obtain ⟨m, blocks, hblocks_mem, hblocks_eq⟩ :=
    exists_chainComp_flatten_of_mem (ParamLdeMapSet n l (r + 1) I) N len seg hseg_mem
  have hA_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp A) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun k ↦ (hA_cd k).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun k x hx ↦ ⟨trivial, (augOneStep_snd _ _ _ _).symm ▸ hx.2⟩)).1
  have hblocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp blocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI (hblocks_mem i)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial, (snd_eq_of_mem_paramLdeMapSet (hblocks_mem i) x).symm ▸ hx.2⟩)).1
  have hAB_fst : crNormOn r K (fun x ↦ (chainComp A x).1 - (chainComp blocks x).1) < ε / 2 := by
    have hB_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp B) Ω := hblocks_eq ▸ hblocks_Ω
    rw [hblocks_eq]
    exact (crNormOn_clm_comp_left_le_of_eqOn hK hΩ hKI π₁ hπ₁_norm (hA_Ω.sub hB_Ω)
      fun _ _ ↦ rfl).trans_lt hAB_err
  have hphi_A : crNormOn r K (fun x ↦ φ x - (chainComp A x).1) < ε / 2 := by
    have heq : crNormOn r K (fun x ↦ φ x - (chainComp A x).1) =
        crNormOn r K (fun x ↦ paramLagrangeDAlembertFlow T H f T 0 x - (chainComp A x).1) :=
      crNormOn_congr_open hΩ hKI fun x hx ↦ by rw [hEqOn hx]
    have hneg : (fun x ↦ paramLagrangeDAlembertFlow T H f T 0 x - (chainComp A x).1) =
        fun x ↦ -((oneStepIter (augOneStep F_hat) h N x).1 -
          paramLagrangeDAlembertFlow T H f T 0 x) := funext fun x ↦ by
      rw [hiter_eq]
      exact (neg_sub _ _).symm
    rw [heq, hneg, crNormOn_neg]
    exact hglobal_err.trans_lt hCerr_lt
  have hφ_Ω : ContDiffOn ℝ (r : ℕ∞) φ Ω :=
    (mem_paramLagrangeDAlembertMapSet.mp hφ).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have htri := crNormOn_sub_triangle hK hΩ hKI hφ_Ω (contDiff_fst.comp_contDiffOn hA_Ω)
    (contDiff_fst.comp_contDiffOn hblocks_Ω)
  exact ⟨m, blocks, hblocks_mem, (htri.trans_lt (add_lt_add hphi_A hAB_fst)).trans_eq
    (add_halves ε)⟩

end ParametricLieTrotterAndLdeApprox

/-! ### 3. Parametric Neural LDE Density, PGFHNN UAT (Thm. 4.1), and Training Loss -/

section PgfhnnUniversalApproximation

/-- **Parametric Proposition on approximating LDE maps by neural networks**:
`NeuralParamLdeMapSet n l r I σ` is uniformly $r$-dense on compact subsets of `PhaseSpace n × I`
in `ParamLdeMapSet n l r I` whenever `IsOpen I` and `σ ∈ ActivationClass (r + 1)`. -/
theorem exists_neuralParamLde_crNormOn_sub_lt {n l r : ℕ} {I : Set (ConfigSpace l)}
    (hI : IsOpen I) {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass (r + 1))
    {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hΦ : Φ ∈ ParamLdeMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ NeuralParamLdeMapSet n l r I σ, crNormOn r K (fun x ↦ Φ x - Ψ x) < ε :=
  exists_neuralParamLdeMapSet_crNormOn_sub_lt hI hσ hΦ hK hKI hε

/-- **Universal approximation theorem for PGFHNNs** under standing assumption
`σ ∈ ActivationClass (r + 1)`: every parametric Lagrange-d'Alembert map
`φ ∈ ParamLagrangeDAlembertMapSet n l r I` is $C^r(K)$-approximated in the first phase component
to any accuracy `ε > 0` by a finite composition of neural augmented LDE blocks in
`NeuralParamLdeMapSet n l r I σ`. -/
theorem exists_pgfhnn_crNormOn_sub_lt {n l r : ℕ} {I : Set (ConfigSpace l)} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1)) {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l r I σ) ∧
      crNormOn r K (fun x ↦ φ x - (chainComp nBlocks x).1) < ε := by
  obtain ⟨_, _, _, _, hsys, _⟩ := mem_paramLagrangeDAlembertMapSet.mp hφ
  have hI : IsOpen I := hsys.2.1
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hI
  obtain ⟨m, blocks, hblocks, happrox_lde⟩ :=
    exists_paramLdeMapSet_chainComp_sub_lt_of_mem_paramLagrangeDAlembertMapSet hφ hK hKI
      (half_pos hε)
  obtain ⟨nBlocks, hnBlocks, happrox_nn⟩ :=
    exists_neuralParamLde_chain_of_paramLde_chain hI hσ hblocks hK hKI (half_pos hε)
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁_norm : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  have hblocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp blocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI (hblocks i)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial, (snd_eq_of_mem_paramLdeMapSet (hblocks i) x).symm ▸ hx.2⟩)).1
  have hnBlocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp nBlocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ contDiffOn_of_mem_paramLdeMapSet hI
        (neuralParamLdeMapSet_subset_paramLdeMapSet n l r I σ (hnBlocks i)))
      (fun i x hx ↦ ⟨trivial,
        (snd_eq_of_mem_neuralParamLdeMapSet (hnBlocks i) x).symm ▸ hx.2⟩)).1
  have hnn_fst :
      crNormOn r K (fun x ↦ (chainComp blocks x).1 - (chainComp nBlocks x).1) < ε / 2 :=
    (crNormOn_clm_comp_left_le_of_eqOn hK hΩ hKI π₁ hπ₁_norm (hblocks_Ω.sub hnBlocks_Ω)
      fun _ _ ↦ rfl).trans_lt happrox_nn
  have hφ_Ω : ContDiffOn ℝ (r : ℕ∞) φ Ω :=
    (mem_paramLagrangeDAlembertMapSet.mp hφ).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have htri := crNormOn_sub_triangle hK hΩ hKI hφ_Ω (contDiff_fst.comp_contDiffOn hblocks_Ω)
    (contDiff_fst.comp_contDiffOn hnBlocks_Ω)
  exact ⟨m, nBlocks, hnBlocks, (htri.trans_lt (add_lt_add happrox_lde hnn_fst)).trans_eq
    (add_halves ε)⟩

/-- **Universal approximation theorem for PGFHNNs with $C^{r+2}$ activation**: under
`σ ∈ ActivationClass (r + 2)`, every `φ ∈ ParamLagrangeDAlembertMapSet n l r I` is
$C^r(K)$-approximated in the first phase component to any accuracy `ε > 0` by a finite composition
of blocks in `NeuralParamLdeMapSet n l (r + 1) I σ`. -/
theorem exists_pgfhnn_crNormOn_sub_lt_of_activation_succ {n l r : ℕ} {I : Set (ConfigSpace l)}
    {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass (r + 2))
    {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l (r + 1) I σ) ∧
      crNormOn r K (fun x ↦ φ x - (chainComp nBlocks x).1) < ε := by
  obtain ⟨_, _, _, _, hsys, _⟩ := mem_paramLagrangeDAlembertMapSet.mp hφ
  have hI : IsOpen I := hsys.2.1
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hI
  obtain ⟨m, blocks, hblocks, happrox_lde⟩ :=
    exists_paramLdeMapSet_chainComp_sub_lt_of_mem_paramLagrangeDAlembertMapSet hφ hK hKI
      (half_pos hε)
  obtain ⟨nBlocks, hnBlocks, happrox_nn⟩ :=
    exists_neuralParamLde_succ_chain_of_paramLde_chain hI hσ hblocks hK hKI (half_pos hε)
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁_norm : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  have hblocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp blocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI (hblocks i)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial, (snd_eq_of_mem_paramLdeMapSet (hblocks i) x).symm ▸ hx.2⟩)).1
  have hnBlocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp nBlocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI
        (neuralParamLdeMapSet_subset_paramLdeMapSet n l (r + 1) I σ (hnBlocks i))).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial,
        (snd_eq_of_mem_neuralParamLdeMapSet (hnBlocks i) x).symm ▸ hx.2⟩)).1
  have hnn_fst :
      crNormOn r K (fun x ↦ (chainComp blocks x).1 - (chainComp nBlocks x).1) < ε / 2 :=
    (crNormOn_clm_comp_left_le_of_eqOn hK hΩ hKI π₁ hπ₁_norm (hblocks_Ω.sub hnBlocks_Ω)
      fun _ _ ↦ rfl).trans_lt happrox_nn
  have hφ_Ω : ContDiffOn ℝ (r : ℕ∞) φ Ω :=
    (mem_paramLagrangeDAlembertMapSet.mp hφ).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have htri := crNormOn_sub_triangle hK hΩ hKI hφ_Ω (contDiff_fst.comp_contDiffOn hblocks_Ω)
    (contDiff_fst.comp_contDiffOn hnBlocks_Ω)
  exact ⟨m, nBlocks, hnBlocks, (htri.trans_lt (add_lt_add happrox_lde hnn_fst)).trans_eq
    (add_halves ε)⟩

/-- Concrete `Real.tanh` specialization of the PGFHNN universal approximation theorem in
`NeuralParamLdeMapSet n l (r + 1) I Real.tanh`. -/
theorem exists_pgfhnn_tanh_crNormOn_sub_lt {n l r : ℕ} {I : Set (ConfigSpace l)}
    {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l (r + 1) I Real.tanh) ∧
      crNormOn r K (fun x ↦ φ x - (chainComp nBlocks x).1) < ε :=
  exists_pgfhnn_crNormOn_sub_lt_of_activation_succ (tanh_mem_activationClass (r + 2)) hφ hK hKI hε

/-- Arbitrary-accuracy PGFHNN training-loss approximation on any finite dataset `(zA, zB, μ)`
with `μ i ∈ I` and `zB i = φ (zA i, μ i)` for `φ ∈ ParamLagrangeDAlembertMapSet n l r I` and
`σ ∈ ActivationClass (r + 2)`. -/
theorem exists_pgfhnn_loss_lt {n l r d : ℕ} [NeZero n] [NeZero d] {I : Set (ConfigSpace l)}
    {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass (r + 2))
    {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    (zA zB : Fin d → PhaseSpace n) (μ : Fin d → ConfigSpace l) (hμ : ∀ i : Fin d, μ i ∈ I)
    (hzB : ∀ i : Fin d, zB i = φ (zA i, μ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l (r + 1) I σ) ∧
      pgfhnnLoss zA zB μ (chainComp nBlocks) < ε := by
  obtain ⟨_, _, _, _, hsys, _⟩ := mem_paramLagrangeDAlembertMapSet.mp hφ
  have hI : IsOpen I := hsys.2.1
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hI
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let η : ℝ := Real.sqrt ((n : ℝ) * ε)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hn_pos hε)
  have hη_sq : η ^ 2 = (n : ℝ) * ε := Real.sq_sqrt (mul_pos hn_pos hε).le
  let xA : Fin d → PhaseSpace n × ConfigSpace l := fun i ↦ (zA i, μ i)
  let K : Set (PhaseSpace n × ConfigSpace l) := Set.range xA
  have hK : IsCompact K := (Set.finite_range xA).isCompact
  have hKI : K ⊆ Ω := by rintro _ ⟨i, rfl⟩; exact ⟨trivial, hμ i⟩
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ :=
    exists_pgfhnn_crNormOn_sub_lt_of_activation_succ hσ hφ hK hKI hη_pos
  have hφ_Ω : ContDiffOn ℝ (r : ℕ∞) φ Ω :=
    (mem_paramLagrangeDAlembertMapSet.mp hφ).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_Ω : ContDiffOn ℝ (r : ℕ∞) (chainComp nBlocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI
        (neuralParamLdeMapSet_subset_paramLdeMapSet n l (r + 1) I σ (hnBlocks i))).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial,
        (snd_eq_of_mem_neuralParamLdeMapSet (hnBlocks i) x).symm ▸ hx.2⟩)).1
  have hsnd : ∀ i : Fin d, (chainComp nBlocks (zA i, μ i)).2 = μ i := fun i ↦
    snd_chainComp_eq nBlocks (fun j ↦ snd_eq_of_mem_neuralParamLdeMapSet (hnBlocks j)) (zA i, μ i)
  have hterm_lt : ∀ i : Fin d,
      ‖phaseParamToConfigEquiv n l
        ((zB i, μ i) - chainComp nBlocks (zA i, μ i))‖ ^ 2 < 2 * η ^ 2 := by
    intro i
    have hpt : ‖φ (xA i) - (chainComp nBlocks (xA i)).1‖ < η := by
      have h0 := norm_iteratedFDeriv_le_crNormOn hK hΩ hKI
        (hφ_Ω.sub (contDiff_fst.comp_contDiffOn hnBlocks_Ω))
        (Nat.zero_le r) (Set.mem_range_self i)
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans_lt happrox
    change ‖φ (zA i, μ i) - (chainComp nBlocks (zA i, μ i)).1‖ < η at hpt
    rw [← hzB i] at hpt
    have hsq_pt : ‖zB i - (chainComp nBlocks (zA i, μ i)).1‖ ^ 2 < η ^ 2 := by
      have hnn := norm_nonneg (zB i - (chainComp nBlocks (zA i, μ i)).1)
      nlinarith
    have hcomp_sq :
        ‖phaseParamToConfigEquiv n l ((zB i, μ i) - chainComp nBlocks (zA i, μ i))‖ ^ 2 ≤
          2 * ‖zB i - (chainComp nBlocks (zA i, μ i)).1‖ ^ 2 := by
      have heq1 : ((zB i, μ i) - chainComp nBlocks (zA i, μ i)).1 =
          zB i - (chainComp nBlocks (zA i, μ i)).1 := rfl
      have heq2 : ((zB i, μ i) - chainComp nBlocks (zA i, μ i)).2 = 0 := by
        simp [hsnd i]
      rw [norm_sq_phaseParamToConfigEquiv, heq1, heq2, norm_zero, sq (0 : ℝ), zero_mul, add_zero]
      have h1 : ‖(zB i - (chainComp nBlocks (zA i, μ i)).1).1‖ ≤
          ‖zB i - (chainComp nBlocks (zA i, μ i)).1‖ := norm_fst_le _
      have h2 : ‖(zB i - (chainComp nBlocks (zA i, μ i)).1).2‖ ≤
          ‖zB i - (chainComp nBlocks (zA i, μ i)).1‖ := norm_snd_le _
      nlinarith [norm_nonneg (zB i - (chainComp nBlocks (zA i, μ i)).1).1,
        norm_nonneg (zB i - (chainComp nBlocks (zA i, μ i)).1).2]
    linarith
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  have hsum_lt :
      (∑ i : Fin d,
        ‖phaseParamToConfigEquiv n l ((zB i, μ i) - chainComp nBlocks (zA i, μ i))‖ ^ 2) <
        (d : ℝ) * (2 * η ^ 2) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm_lt i
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hlt
  refine ⟨m, nBlocks, hnBlocks, ?_⟩
  rw [pgfhnnLoss_def]
  have hcoef : 0 < 1 / (2 * (n : ℝ) * (d : ℝ)) := by positivity
  calc (1 / (2 * (n : ℝ) * (d : ℝ))) *
        ∑ i : Fin d,
          ‖phaseParamToConfigEquiv n l ((zB i, μ i) - chainComp nBlocks (zA i, μ i))‖ ^ 2
    _ < (1 / (2 * (n : ℝ) * (d : ℝ))) * ((d : ℝ) * (2 * η ^ 2)) :=
        mul_lt_mul_of_pos_left hsum_lt hcoef
    _ = ε := by
        rw [hη_sq]
        field_simp [hn_pos.ne', hd_pos.ne']

/-- Concrete `Real.tanh` specialization of `exists_pgfhnn_loss_lt`. -/
theorem exists_pgfhnn_tanh_loss_lt {n l r d : ℕ} [NeZero n] [NeZero d] {I : Set (ConfigSpace l)}
    {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hφ : φ ∈ ParamLagrangeDAlembertMapSet n l r I)
    (zA zB : Fin d → PhaseSpace n) (μ : Fin d → ConfigSpace l) (hμ : ∀ i : Fin d, μ i ∈ I)
    (hzB : ∀ i : Fin d, zB i = φ (zA i, μ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l (r + 1) I Real.tanh) ∧
      pgfhnnLoss zA zB μ (chainComp nBlocks) < ε :=
  exists_pgfhnn_loss_lt (tanh_mem_activationClass (r + 2)) hφ zA zB μ hμ hzB hε

end PgfhnnUniversalApproximation

/-! ### 4. End-to-End Instantiations on Sections 5–6 Benchmark Systems -/

section BenchmarkInstantiations

/-- **Time-dependent flow instantiation**: the time-stepped flow `(z, μ) ↦ lagrangeDAlembertFlow
T H f (μ 0 + Δt) (μ 0) z` of any regular time-dependent forced Hamiltonian system is
$C^r(K)$-approximated on compact `K ⊆ PhaseSpace n × timeParamOpenSet T Δt` by a `Real.tanh` PGFHNN.
-/
theorem exists_pgfhnn_tanh_approx_timeShiftedFlow {n r : ℕ} {T Δt : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) (hΔt_pos : 0 < Δt) (hΔt_lt : Δt < T)
    {K : Set (PhaseSpace n × ConfigSpace 1)} (hK : IsCompact K)
    (hKI : K ⊆ Set.univ ×ˢ timeParamOpenSet T Δt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace n × ConfigSpace 1 → PhaseSpace n × ConfigSpace 1),
      (∀ i : Fin m,
        nBlocks i ∈ NeuralParamLdeMapSet n 1 (r + 1) (timeParamOpenSet T Δt) Real.tanh) ∧
      crNormOn r K (fun x ↦
        lagrangeDAlembertFlow T H f (x.2 0 + Δt) (x.2 0) x.1 - (chainComp nBlocks x).1) < ε := by
  obtain ⟨_, hmem⟩ := timeShiftedFlow_mem_paramLagrangeDAlembertMapSet hsys hΔt_pos hΔt_lt
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ :=
    exists_pgfhnn_tanh_crNormOn_sub_lt hmem hK hKI hε
  have heq : crNormOn r K (fun x ↦
      lagrangeDAlembertFlow T H f (x.2 0 + Δt) (x.2 0) x.1 - (chainComp nBlocks x).1) =
      crNormOn r K (fun x ↦
        paramLagrangeDAlembertFlow Δt (timeShiftedParamHam H) (timeShiftedParamForce f) Δt 0 x -
          (chainComp nBlocks x).1) := by
    refine crNormOn_congr_open (isOpen_univ.prod (isOpen_timeParamOpenSet T Δt)) hKI ?_
    rintro ⟨z, μ⟩ ⟨_, hμ⟩
    have hμ_Ioo : (z, μ).2 0 ∈ Set.Ioo 0 (T - Δt) := mem_timeParamOpenSet.mp hμ
    change lagrangeDAlembertFlow T H f (μ 0 + Δt) (μ 0) z - (chainComp nBlocks (z, μ)).1 = _
    rw [lagrangeDAlembertFlow_eq_paramFlow_timeShifted hsys hΔt_pos hμ_Ioo z,
      scalarToConfig1_coord]
  refine ⟨m, nBlocks, hnBlocks, ?_⟩
  rw [heq]
  exact happrox

/-- **Linearly damped harmonic oscillator (autonomous) instantiation**: on any compact set
`K ⊆ PhaseSpace 1`, a `Real.tanh` GFHNN approximates the time-`Δt` flow of the linearly damped
harmonic oscillator in `crNormOn r K`. -/
theorem exists_gfhnn_tanh_approx_dampedOscFlow (r : ℕ) {ν Δt : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (hΔt : 0 < Δt) {K : Set (PhaseSpace 1)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 → PhaseSpace 1),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet 1 (r + 1) Real.tanh) ∧
      crNormOn r K (fun z ↦ dampedOscExactSol ν z Δt - chainComp nBlocks z) < ε :=
  exists_gfhnn_tanh_crNormOn_sub_lt (dampedOscFlow_mem_lagrangeDAlembertMapSet r hν₀ hν₂ hΔt) hK hε

/-- **Linearly damped harmonic oscillator training-grid loss instantiation**: on the `20 × 20`
training grid `trainGridPoint 20` with time-`Δt` targets from `dampedOscExactSol ν`, a
`Real.tanh` GFHNN achieves `gfhnnLoss < ε`. -/
theorem exists_gfhnn_tanh_dampedOsc_trainGrid_loss_lt (r : ℕ) {ν Δt : ℝ} (hν₀ : 0 ≤ ν)
    (hν₂ : ν < 2) (hΔt : 0 < Δt) {ε : ℝ} (hε : 0 < ε) :
    let e := finProdFinEquiv (m := 20) (n := 20)
    let zA : Fin (20 * 20) → PhaseSpace 1 := fun k ↦
      trainGridPoint 20 (e.symm k).1 (e.symm k).2
    let zB : Fin (20 * 20) → PhaseSpace 1 := fun k ↦ dampedOscExactSol ν (zA k) Δt
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 → PhaseSpace 1),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet 1 (r + 1) Real.tanh) ∧
      gfhnnLoss zA zB (chainComp nBlocks) < ε := by
  intro e zA zB
  exact exists_gfhnn_tanh_loss_lt (dampedOscFlow_mem_lagrangeDAlembertMapSet r hν₀ hν₂ hΔt)
    zA zB (fun _ ↦ rfl) hε

/-- **Linearly damped harmonic oscillator (parametric) instantiation**: a `Real.tanh` PGFHNN
approximates the damping-parameterized harmonic oscillator flow
`(z, ν) ↦ dampedOscExactSol (ν 0) z Δt` in `crNormOn r K` on compact subsets
`K ⊆ PhaseSpace 1 × { μ | 0 < μ 0 ∧ μ 0 < 2 }`. -/
theorem exists_pgfhnn_tanh_approx_dampedOscParamFlow (r : ℕ) {Δt : ℝ} (hΔt : 0 < Δt)
    {K : Set (PhaseSpace 1 × ConfigSpace 1)} (hK : IsCompact K)
    (hKI : K ⊆ Set.univ ×ˢ { μ : ConfigSpace 1 | 0 < μ 0 ∧ μ 0 < 2 })
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 × ConfigSpace 1 → PhaseSpace 1 × ConfigSpace 1),
      (∀ i : Fin m, nBlocks i ∈
        NeuralParamLdeMapSet 1 1 (r + 1) { μ : ConfigSpace 1 | 0 < μ 0 ∧ μ 0 < 2 } Real.tanh) ∧
      crNormOn r K (fun x ↦ dampedOscExactSol (x.2 0) x.1 Δt - (chainComp nBlocks x).1) < ε :=
  exists_pgfhnn_tanh_crNormOn_sub_lt (dampedOscParamFlow_mem_paramLagrangeDAlembertMapSet r hΔt)
    hK hKI hε

/-- **Quadratically damped pendulum instantiation**: on any compact set `K ⊆ PhaseSpace 1`, a
`Real.tanh` GFHNN in `NeuralLdeMapSet 1 1 Real.tanh` uniformly approximates the exact forward
time-`T` evolution of the quadratically damped pendulum for every initial state `z₀ ∈ K`. -/
theorem exists_gfhnn_tanh_approx_quadPendulum {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {K : Set (PhaseSpace 1)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 → PhaseSpace 1),
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet 1 1 Real.tanh) ∧
      ∀ z₀ ∈ K, ∀ γ : ℝ → PhaseSpace 1, ContinuousOn γ (Set.Icc 0 T) → γ 0 = z₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
          (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν) (γ t) t)
          (Set.Icc 0 T) t) →
        ‖γ T - chainComp nBlocks z₀‖ < ε := by
  obtain ⟨f_K, _, hmem, _, hflow_eq⟩ := exists_quadPendulum_cutoff_lagrangeDAlembert hν hT hK
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ := exists_gfhnn_tanh_crNormOn_sub_lt hmem hK hε
  refine ⟨m, nBlocks, hnBlocks, fun z₀ hz₀ γ hγ_cont hγ_init hγ_deriv ↦ ?_⟩
  rw [← hflow_eq z₀ hz₀ γ hγ_cont hγ_init hγ_deriv T (Set.right_mem_Icc.mpr hT.le)]
  have hφ_cd : ContDiff ℝ (0 : ℕ∞) (lagrangeDAlembertFlow T quadPendulumHam f_K T 0) :=
    (mem_lagrangeDAlembertMapSet.mp hmem).1.contDiff.of_le (Nat.cast_le.mpr (Nat.zero_le 1))
  have hnn_cd : ContDiff ℝ (0 : ℕ∞) (chainComp nBlocks) := by
    have hcd : ∀ k : ℕ, ∀ bs : Fin k → PhaseSpace 1 → PhaseSpace 1,
        (∀ i : Fin k, ContDiff ℝ (0 : ℕ∞) (bs i)) → ContDiff ℝ (0 : ℕ∞) (chainComp bs) := by
      intro k bs hbs
      induction k with
      | zero => exact contDiff_id
      | succ k ih =>
        rw [show chainComp bs = bs (Fin.last k) ∘ chainComp (Fin.init bs) from
          funext fun _ ↦ chainComp_succ bs _]
        exact (hbs (Fin.last k)).comp (ih (Fin.init bs) fun i ↦ hbs i.castSucc)
    exact hcd m nBlocks fun i ↦
      (contDiff_of_mem_ldeMapSet
        (neuralLdeMapSet_subset_ldeMapSet 1 1 Real.tanh (hnBlocks i))).of_le
        (Nat.cast_le.mpr (Nat.zero_le 1))
  have h0 := norm_iteratedFDeriv_le_crNormOn_of_contDiff hK (hφ_cd.sub hnn_cd) le_rfl hz₀
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0.trans_lt happrox

/-- **Time-dependent damped harmonic oscillator instantiation**: a `Real.tanh` PGFHNN approximates
the time-stepped flow `(z, μ) ↦ paramLagrangeDAlembertFlow Δt (timeShiftedParamHam
(timeDepDampedOscHam V₀ Ω)) (timeShiftedParamForce (dampedOscForce ν)) Δt 0 (z, μ)` of the
sinusoidally driven damped harmonic oscillator in `crNormOn r K` on any compact
`K : Set (PhaseSpace 1 × ConfigSpace 1)` over `Set.univ : Set (ConfigSpace 1)`, matching
`lagrangeDAlembertFlow` across `(0, T_tot - Δt)` and `timeDepDampedOscExactSol` at `μ = 0`. -/
theorem exists_pgfhnn_tanh_approx_timeDepDampedOsc (r : ℕ) (V₀ : ℝ) {Ω ν Δt : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (hΔt : 0 < Δt)
    {K : Set (PhaseSpace 1 × ConfigSpace 1)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 × ConfigSpace 1 → PhaseSpace 1 × ConfigSpace 1),
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet 1 1 (r + 1) Set.univ Real.tanh) ∧
      crNormOn r K (fun x ↦
        paramLagrangeDAlembertFlow Δt (timeShiftedParamHam (timeDepDampedOscHam V₀ Ω))
          (timeShiftedParamForce (dampedOscForce ν)) Δt 0 x - (chainComp nBlocks x).1) < ε ∧
      (∀ T_tot : ℝ, Δt < T_tot → ∀ x ∈ K, x.2 0 ∈ Set.Ioo 0 (T_tot - Δt) →
        ‖lagrangeDAlembertFlow T_tot (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν)
            (x.2 0 + Δt) (x.2 0) x.1 - (chainComp nBlocks x).1‖ < ε) ∧
      (∀ z₀ : PhaseSpace 1, (z₀, (0 : ConfigSpace 1)) ∈ K →
        ‖timeDepDampedOscExactSol V₀ Ω ν z₀ Δt -
            (chainComp nBlocks (z₀, (0 : ConfigSpace 1))).1‖ < ε) := by
  have hmem := timeDepDampedOsc_paramFlow_mem_mapSet r V₀ hν₀ hν₂ hres hΔt
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ :=
    exists_pgfhnn_tanh_crNormOn_sub_lt hmem hK (fun _ _ ↦ ⟨trivial, trivial⟩) hε
  let φ : PhaseSpace 1 × ConfigSpace 1 → PhaseSpace 1 :=
    paramLagrangeDAlembertFlow Δt (timeShiftedParamHam (timeDepDampedOscHam V₀ Ω))
      (timeShiftedParamForce (dampedOscForce ν)) Δt 0
  let Ω_all : Set (PhaseSpace 1 × ConfigSpace 1) := Set.univ ×ˢ Set.univ
  have hΩ_all : IsOpen Ω_all := isOpen_univ.prod isOpen_univ
  have hφ_cd : ContDiffOn ℝ (r : ℕ∞) φ Ω_all :=
    (mem_paramLagrangeDAlembertMapSet.mp hmem).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_cd : ContDiffOn ℝ (r : ℕ∞) (chainComp nBlocks) Ω_all :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet isOpen_univ
        (neuralParamLdeMapSet_subset_paramLdeMapSet 1 1 (r + 1) Set.univ Real.tanh
          (hnBlocks i))).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun _ _ _ ↦ ⟨trivial, trivial⟩)).1
  have hpt : ∀ x ∈ K, ‖φ x - (chainComp nBlocks x).1‖ < ε := fun x hx ↦ by
    have h0 := norm_iteratedFDeriv_le_crNormOn hK hΩ_all (fun _ _ ↦ ⟨trivial, trivial⟩)
      (hφ_cd.sub (contDiff_fst.comp_contDiffOn hnBlocks_cd)) (Nat.zero_le r) hx
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans_lt happrox
  refine ⟨m, nBlocks, hnBlocks, happrox, fun T_tot hT_tot x hx hx_Ioo ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
  · have hsys := isRegularForcedHamiltonianSystem_timeDepDampedOsc r V₀ hν₀ hν₂ hres
      (lt_trans hΔt hT_tot)
    have hflow_eq := lagrangeDAlembertFlow_eq_paramFlow_timeShifted hsys hΔt hx_Ioo x.1
    rw [hflow_eq, scalarToConfig1_coord, Prod.mk.eta]
    exact hpt x hx
  · have hg_eq :
        (fun y : PhaseSpace 1 × ℝ ↦
          paramForcedHamiltonianVecField (timeShiftedParamHam (timeDepDampedOscHam V₀ Ω))
            (timeShiftedParamForce (dampedOscForce ν)) y.1 y.2 (0 : ConfigSpace 1)) =
        (fun y : PhaseSpace 1 × ℝ ↦
          forcedHamiltonianVecField (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) y.1 y.2) := by
      funext ⟨z, τ⟩
      simp [paramForcedHamiltonianVecField_def, forcedHamiltonianVecField_def]
    have hphi_zero : φ (z₀, 0) = timeDepDampedOscExactSol V₀ Ω ν z₀ Δt := by
      dsimp only [φ]
      rw [paramLagrangeDAlembertFlow_def, hg_eq, ← lagrangeDAlembertFlow_def]
      exact lagrangeDAlembertFlow_timeDepDampedOsc_eq V₀ hν₀ hν₂ hres hΔt z₀
        (Set.right_mem_Icc.mpr hΔt.le)
    rw [← hphi_zero]
    exact hpt (z₀, 0) hz₀

/-- **Parametric forced Kubo oscillator flow instantiation**: a `Real.tanh` PGFHNN approximates
the exact parameter-dependent Kubo flow map `(z, μ) ↦ dampedOscExactSol ν z (Δt + β * μ 0)` in
`crNormOn r K` on any compact `K ⊆ PhaseSpace 1 × kuboParamOpenSet Δt β`. -/
theorem exists_pgfhnn_tanh_approx_kuboParamFlow (r : ℕ) {ν Δt : ℝ} (β : ℝ)
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hΔt : 0 < Δt)
    {K : Set (PhaseSpace 1 × ConfigSpace 1)} (hK : IsCompact K)
    (hKI : K ⊆ Set.univ ×ˢ kuboParamOpenSet Δt β) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 × ConfigSpace 1 → PhaseSpace 1 × ConfigSpace 1),
      (∀ i : Fin m,
        nBlocks i ∈ NeuralParamLdeMapSet 1 1 (r + 1) (kuboParamOpenSet Δt β) Real.tanh) ∧
      crNormOn r K (fun x ↦
        dampedOscExactSol ν x.1 (Δt + β * x.2 0) - (chainComp nBlocks x).1) < ε :=
  exists_pgfhnn_tanh_crNormOn_sub_lt
    (kuboParamFlow_mem_paramLagrangeDAlembertMapSet r β hν₀ hν₂ hΔt) hK hKI hε

/-- **Forced Kubo oscillator Wiener-path step instantiation**: for any compact phase-space region
`K_z`, increment bound `R : ℝ` satisfying `|β| * R < Δt`, and tolerance `0 < ε`, a `Real.tanh`
PGFHNN uniformly approximates one `Δt`-step of `kuboExactSol` at any `0 ≤ t` along every path `w`
of the `[0, ∞)` Brownian motion `canonicalWienerProcess 1` whenever the state lies in `K_z` and
`‖wienerIncrement (canonicalWienerProcess 1) t (t + Δt) w‖ ≤ R`. -/
theorem exists_pgfhnn_tanh_approx_kuboWienerStep (r : ℕ) {ν Δt β R : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hΔt : 0 < Δt) (hβR : |β| * R < Δt)
    {K_z : Set (PhaseSpace 1)} (hKz : IsCompact K_z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (nBlocks : Fin m → PhaseSpace 1 × ConfigSpace 1 → PhaseSpace 1 × ConfigSpace 1),
      (∀ i : Fin m,
        nBlocks i ∈ NeuralParamLdeMapSet 1 1 (r + 1) (kuboParamOpenSet Δt β) Real.tanh) ∧
      ∀ (w : Fin 1 → ℕ → C(unitInterval, ℝ)) (z₀ : PhaseSpace 1) (t : ℝ),
        0 ≤ t →
        let W := fun τ : ℝ ↦ canonicalWienerProcess 1 w τ 0
        let ΔW := wienerIncrement (canonicalWienerProcess 1) t (t + Δt) w
        kuboExactSol ν β W z₀ t ∈ K_z → ‖ΔW‖ ≤ R →
          ‖kuboExactSol ν β W z₀ (t + Δt) -
              (chainComp nBlocks (kuboExactSol ν β W z₀ t, ΔW)).1‖ < ε := by
  let K : Set (PhaseSpace 1 × ConfigSpace 1) := K_z ×ˢ Metric.closedBall (0 : ConfigSpace 1) R
  have hK : IsCompact K := hKz.prod (isCompact_closedBall 0 R)
  let Ω : Set (PhaseSpace 1 × ConfigSpace 1) := Set.univ ×ˢ kuboParamOpenSet Δt β
  have hΩ : IsOpen Ω := isOpen_univ.prod (isOpen_kuboParamOpenSet Δt β)
  have hKI : K ⊆ Ω := by
    rintro ⟨z, μ⟩ ⟨_, hμ⟩
    refine ⟨trivial, ?_⟩
    rw [mem_kuboParamOpenSet]
    have hnorm : |μ 0| ≤ R := by
      have h0 : |μ 0| ≤ ‖μ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le μ 0
      exact h0.trans (mem_closedBall_zero_iff.mp hμ)
    have habs : |β * μ 0| < Δt := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg β)).trans_lt hβR
    linarith [(abs_lt.mp habs).1]
  have hmem := kuboParamFlow_mem_paramLagrangeDAlembertMapSet r β hν₀ hν₂ hΔt
  obtain ⟨m, nBlocks, hnBlocks, happrox⟩ :=
    exists_pgfhnn_tanh_approx_kuboParamFlow r β hν₀ hν₂ hΔt hK hKI hε
  have hφ_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun x : PhaseSpace 1 × ConfigSpace 1 ↦ dampedOscExactSol ν x.1 (Δt + β * x.2 0)) Ω :=
    (mem_paramLagrangeDAlembertMapSet.mp hmem).1.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hnBlocks_cd : ContDiffOn ℝ (r : ℕ∞) (chainComp nBlocks) Ω :=
    (contDiffOn_chainComp_mapsTo
      (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet (isOpen_kuboParamOpenSet Δt β)
        (neuralParamLdeMapSet_subset_paramLdeMapSet 1 1 (r + 1) (kuboParamOpenSet Δt β) Real.tanh
          (hnBlocks i))).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
      (fun i x hx ↦ ⟨trivial,
        (snd_eq_of_mem_neuralParamLdeMapSet (hnBlocks i) x).symm ▸ hx.2⟩)).1
  refine ⟨m, nBlocks, hnBlocks, ?_⟩
  intro w z₀ t _ht W ΔW hzK hΔW
  have hstep := kuboExactSol_step_eq hν₀ hν₂ β W z₀ t Δt
  have hinc : W (t + Δt) - W t = ΔW 0 := by
    simp [W, ΔW, wienerIncrement_apply]
  rw [hstep, hinc]
  have hxK : (kuboExactSol ν β W z₀ t, ΔW) ∈ K :=
    ⟨hzK, mem_closedBall_zero_iff.mpr hΔW⟩
  have h0 := norm_iteratedFDeriv_le_crNormOn hK hΩ hKI
    (hφ_cd.sub (contDiff_fst.comp_contDiffOn hnBlocks_cd)) (Nat.zero_le r) hxK
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0.trans_lt happrox

end BenchmarkInstantiations

end Papers.arxiv_2608_19688

end
end
