module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20739.PipelineTrajectories

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Oracle Fubini, Block-Sigma Independence, and Uniform Powerset Measures

Infrastructure for proving convergence and moment bounds on genuine `ProbabilityTheory.iIndepFun`
pipelined stochastic-gradient trajectories without `[SecondCountableTopology E]` on the parameter
space `E`:

* `Papers.arxiv_2607_20739.indepFun_of_disjoint_blockSigma`,
  `Papers.arxiv_2607_20739.indepFun_blockSigma_singleton`: `IndepFun` wrappers from disjoint
  `TauCeti.Probability.blockSigma` blocks.
* `Papers.arxiv_2607_20739.stronglyMeasurable_comp_finset`: strong measurability of a
  `Finset ℕ`-indexed random selection `ω ↦ f (J ω) ω` with respect to an arbitrary
  `MeasurableSpace α`, using countability of `Finset ℕ`.
* `Papers.arxiv_2607_20739.memLp_and_var_oracle_noise`,
  `Papers.arxiv_2607_20739.integral_inner_oracle_noise_zero`,
  `Papers.arxiv_2607_20739.integral_inner_grad_oracle_noise_bounds_of_loo`: state-dependent
  Fubini variance, orthogonality, and leave-one-out monotonicity/Lipschitz bounds for random
  iterates `(x_base, x_eval)` independent of fresh oracle noise `Z₀`.
* `Papers.arxiv_2607_20739.uniformPowersetMeasure`,
  `Papers.arxiv_2607_20739.integral_uniformPowersetMeasure`,
  `Papers.arxiv_2607_20739.ae_mem_powersetCard_of_map`,
  `Papers.arxiv_2607_20739.integral_uniformPowerset_finset_mul`,
  `Papers.arxiv_2607_20739.prob_mem_uniformPowerset`: uniform probability measure over
  `k`-element subsets of `range n` (`Finset.powersetCard`), almost-sure support, and exact
  expectation reduction for randomly selected straggler patterns `J`.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Block-Sigma Independence and `Finset ℕ`-Indexed Strong Measurability -/

section BlockSigmaIndep

/-- Random variables measurable with respect to disjoint `TauCeti.Probability.blockSigma` blocks of
an `iIndepFun` noise family are independent (`IndepFun`). -/
theorem indepFun_of_disjoint_blockSigma {Ω ι : Type*} {δ : ι → Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [∀ i, MeasurableSpace (δ i)] {Z : ∀ i, Ω → δ i}
    (hZ : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S T : Set ι} (hST : Disjoint S T)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable[TauCeti.Probability.blockSigma Z S] X)
    (hY : Measurable[TauCeti.Probability.blockSigma Z T] Y) :
    IndepFun X Y P := by
  have hIndep := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hST
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  exact (Indep_iff _ _ P).1 hIndep _ _ (hX hs) (hY ht)

/-- Specialization of `indepFun_of_disjoint_blockSigma` against a single coordinate `Z i₀` outside
the block `S`. -/
theorem indepFun_blockSigma_singleton {Ω ι : Type*} {δ : ι → Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [∀ i, MeasurableSpace (δ i)] {Z : ∀ i, Ω → δ i}
    (hZ : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma Z S] X) :
    IndepFun X (Z i₀) P :=
  indepFun_of_disjoint_blockSigma hZ hZ_meas (disjoint_singleton_right.2 hi₀) hX
    (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton i₀))

/-- Strong measurability of a `Finset ℕ`-selected family `ω ↦ f (J ω) ω` with respect to an
arbitrary sigma-algebra `m`, using countability of `Finset ℕ` and pointwise finite-sum limits. -/
theorem stronglyMeasurable_comp_finset {α E : Type*} [NormedAddCommGroup E]
    (m : MeasurableSpace α) {J : α → Finset ℕ} (hJ : Measurable[m] J)
    {f : Finset ℕ → α → E} (hf : ∀ K, StronglyMeasurable[m] (f K)) :
    StronglyMeasurable[m] (fun a ↦ f (J a) a) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  let A : ℕ → Set α := fun k ↦ {a | J a = e k ∧ ∀ i < k, J a ≠ e i}
  have hA : ∀ k, MeasurableSet[m] (A k) := by
    intro k
    have heq :
        A k = (J ⁻¹' {e k}) ∩ ⋂ i ∈ range k, (J ⁻¹' {e i})ᶜ := by
      ext a
      simp [A, Finset.mem_range]
    rw [heq]
    refine MeasurableSet.inter (hJ (MeasurableSet.singleton (e k))) ?_
    refine MeasurableSet.biInter (range k).countable_toSet fun i _ ↦ ?_
    exact (hJ (MeasurableSet.singleton (e i))).compl
  let g : ℕ → α → E := fun N a ↦ ∑ k ∈ range N, (A k).indicator (f (e k)) a
  have hg_sm : ∀ N, StronglyMeasurable[m] (g N) := fun N ↦
    Finset.stronglyMeasurable_fun_sum (m := m)
      (f := fun k a ↦ (A k).indicator (f (e k)) a) (range N) fun k _ ↦
        @StronglyMeasurable.indicator _ _ _ m _ _ (hf (e k)) _ (hA k)
  have hlim : Filter.Tendsto g Filter.atTop (nhds (fun a ↦ f (J a) a)) := by
    rw [tendsto_pi_nhds]
    intro a
    have hex : ∃ k, e k = J a := he (J a)
    let k₀ := Nat.find hex
    have hk₀_eq : J a = e k₀ := (Nat.find_spec hex).symm
    have hk₀_min : ∀ i < k₀, J a ≠ e i := fun i hi heq ↦ Nat.find_min hex hi heq.symm
    have ha_in : a ∈ A k₀ := ⟨hk₀_eq, hk₀_min⟩
    have ha_uniq : ∀ k, k ≠ k₀ → a ∉ A k := by
      intro k hk hmem
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · exact hk₀_min k hlt hmem.1
      · exact hk rfl
      · exact hmem.2 k₀ hgt hk₀_eq
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
    have hk₀_mem : k₀ ∈ range N := Finset.mem_range.2 (by omega)
    dsimp only [g]
    rw [sum_eq_single k₀]
    · simp [Set.indicator_of_mem ha_in, hk₀_eq]
    · intro k _ hk_ne
      simp [Set.indicator_of_notMem (ha_uniq k hk_ne)]
    · intro hnot
      exact (hnot hk₀_mem).elim
  exact stronglyMeasurable_of_tendsto (m := m) Filter.atTop hg_sm hlim

end BlockSigmaIndep

/-! ### State-Dependent Stochastic Oracle Fubini Lemmas -/

section OracleFubini

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini second-moment and variance bound for a state-dependent stochastic gradient call
`G (x ω) (Z₀ ω)` when the iterate `x` and fresh oracle noise `Z₀` are independent. -/
theorem memLp_and_var_oracle_noise [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ] {G : E → Ωs → E}
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    {gradF : E → E} (hgrad_cont : Continuous gradF) {ξ : ℝ}
    (hG_memLp : ∀ y : E, MemLp (G y) 2 μ)
    (hG_var : ∀ y : E, ∫ z, ‖G y z - gradF y‖ ^ 2 ∂μ ≤ ξ * ‖gradF y‖ ^ 2)
    {x : Ω → E} (hx_sm : StronglyMeasurable x) (hgrad_x_L2 : MemLp (fun ω ↦ gradF (x ω)) 2 P)
    {Z₀ : Ω → Ωs} (hZ₀_meas : Measurable Z₀) (hZ₀_map : P.map Z₀ = μ) (hind : IndepFun x Z₀ P) :
    MemLp (fun ω ↦ G (x ω) (Z₀ ω)) 2 P ∧
      MemLp (fun ω ↦ G (x ω) (Z₀ ω) - gradF (x ω)) 2 P ∧
      ∫ ω, ‖G (x ω) (Z₀ ω) - gradF (x ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P := by
  have hx_meas : Measurable x := hx_sm.measurable
  have hprod_meas : Measurable (fun ω ↦ (x ω, Z₀ ω)) := hx_meas.prodMk hZ₀_meas
  have hmap_eq : P.map (fun ω ↦ (x ω, Z₀ ω)) = (P.map x).prod μ := by
    rw [← hZ₀_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hx_meas.aemeasurable
      hZ₀_meas.aemeasurable).1 hind
  have hid_map : AEStronglyMeasurable (id : E → E) (P.map x) :=
    hx_sm.aestronglyMeasurable.aestronglyMeasurable_id_map
  have hfst_aem : AEStronglyMeasurable (fun p : E × Ωs ↦ p.1) ((P.map x).prod μ) :=
    hid_map.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgrad_prod_aem : AEStronglyMeasurable (fun p : E × Ωs ↦ gradF p.1) ((P.map x).prod μ) :=
    hgrad_cont.comp_aestronglyMeasurable hfst_aem
  have hδ_prod_aem :
      AEStronglyMeasurable (fun p : E × Ωs ↦ ‖G p.1 p.2 - gradF p.1‖ ^ 2) ((P.map x).prod μ) :=
    ((hG_sm.aestronglyMeasurable.sub hgrad_prod_aem).norm).pow 2
  have hrhs_sm : StronglyMeasurable (fun y : E ↦ ξ * ‖gradF y‖ ^ 2) :=
    ((hgrad_cont.norm.pow 2).const_mul ξ).stronglyMeasurable
  have hrhs_int_P : Integrable (fun ω ↦ ξ * ‖gradF (x ω)‖ ^ 2) P :=
    (hgrad_x_L2.integrable_norm_pow (by norm_num)).const_mul ξ
  have hrhs_int_map : Integrable (fun y : E ↦ ξ * ‖gradF y‖ ^ 2) (P.map x) :=
    (integrable_map_measure hrhs_sm.aestronglyMeasurable hx_meas.aemeasurable).2 hrhs_int_P
  have hδ_sq_prod_int :
      Integrable (fun p : E × Ωs ↦ ‖G p.1 p.2 - gradF p.1‖ ^ 2) ((P.map x).prod μ) := by
    refine (integrable_prod_iff hδ_prod_aem).2 ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      exact ((hG_memLp y).sub (memLp_const (gradF y))).integrable_norm_pow (by norm_num)
    · have hnorm_aem :
          AEStronglyMeasurable (fun y : E ↦ ∫ z, ‖‖G y z - gradF y‖ ^ 2‖ ∂μ) (P.map x) :=
        hδ_prod_aem.norm.integral_prod_right'
      refine hrhs_int_map.mono' hnorm_aem (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hrew :
          ∫ z, ‖‖G y z - gradF y‖ ^ 2‖ ∂μ = ∫ z, ‖G y z - gradF y‖ ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (sq_nonneg _)])
      rw [hrew]
      exact hG_var y
  have hδ_sq_int_P : Integrable (fun ω ↦ ‖G (x ω) (Z₀ ω) - gradF (x ω)‖ ^ 2) P := by
    have hδ_aem_map :
        AEStronglyMeasurable (fun p : E × Ωs ↦ ‖G p.1 p.2 - gradF p.1‖ ^ 2)
          (P.map (fun ω ↦ (x ω, Z₀ ω))) := by
      rw [hmap_eq]
      exact hδ_prod_aem
    exact (integrable_map_measure hδ_aem_map hprod_meas.aemeasurable).1 (hmap_eq ▸ hδ_sq_prod_int)
  have hδ_sm : StronglyMeasurable (fun ω ↦ G (x ω) (Z₀ ω) - gradF (x ω)) :=
    (hG_sm.comp_measurable hprod_meas).sub (hgrad_cont.comp_stronglyMeasurable hx_sm)
  have hδ_L2 : MemLp (fun ω ↦ G (x ω) (Z₀ ω) - gradF (x ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hδ_sm.aestronglyMeasurable).2 hδ_sq_int_P
  have hG_L2 : MemLp (fun ω ↦ G (x ω) (Z₀ ω)) 2 P := by
    have hrew :
        (fun ω ↦ G (x ω) (Z₀ ω)) = fun ω ↦ (G (x ω) (Z₀ ω) - gradF (x ω)) + gradF (x ω) :=
      funext fun _ ↦ by abel
    rw [hrew]
    exact hδ_L2.add hgrad_x_L2
  have hvar_bound :
      ∫ ω, ‖G (x ω) (Z₀ ω) - gradF (x ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P := by
    have hδ_aem_map :
        AEStronglyMeasurable (fun p : E × Ωs ↦ ‖G p.1 p.2 - gradF p.1‖ ^ 2)
          (P.map (fun ω ↦ (x ω, Z₀ ω))) := by
      rw [hmap_eq]
      exact hδ_prod_aem
    have hinner_int_aem :
        AEStronglyMeasurable (fun y : E ↦ ∫ z, ‖G y z - gradF y‖ ^ 2 ∂μ) (P.map x) :=
      hδ_prod_aem.integral_prod_right'
    have hinner_int_map :
        Integrable (fun y : E ↦ ∫ z, ‖G y z - gradF y‖ ^ 2 ∂μ) (P.map x) := by
      refine hrhs_int_map.mono' hinner_int_aem (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hG_var y
    have hgrad_sq_sm : StronglyMeasurable (fun y : E ↦ ‖gradF y‖ ^ 2) :=
      (hgrad_cont.norm.pow 2).stronglyMeasurable
    calc ∫ ω, ‖G (x ω) (Z₀ ω) - gradF (x ω)‖ ^ 2 ∂P
        = ∫ p : E × Ωs, ‖G p.1 p.2 - gradF p.1‖ ^ 2 ∂(P.map (fun ω ↦ (x ω, Z₀ ω))) := by
          rw [integral_map hprod_meas.aemeasurable hδ_aem_map]
      _ = ∫ p : E × Ωs, ‖G p.1 p.2 - gradF p.1‖ ^ 2 ∂((P.map x).prod μ) := by rw [hmap_eq]
      _ = ∫ y : E, (∫ z : Ωs, ‖G y z - gradF y‖ ^ 2 ∂μ) ∂(P.map x) :=
          integral_prod _ hδ_sq_prod_int
      _ ≤ ∫ y : E, ξ * ‖gradF y‖ ^ 2 ∂(P.map x) :=
          integral_mono hinner_int_map hrhs_int_map hG_var
      _ = ξ * ∫ y : E, ‖gradF y‖ ^ 2 ∂(P.map x) := integral_const_mul ξ _
      _ = ξ * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P := by
          congr 1
          exact integral_map hx_meas.aemeasurable hgrad_sq_sm.aestronglyMeasurable
  exact ⟨hG_L2, hδ_L2, hvar_bound⟩

end OracleFubini

section OracleFubiniInner

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fubini orthogonality without `[SecondCountableTopology E]`: when `(u, x)` is independent of
the fresh oracle sample `Z₀` and `G y` has `μ`-mean `gradF y`,
`∫ ω, ⟪u ω, G (x ω) (Z₀ ω) - gradF (x ω)⟫ ∂P = 0`. -/
theorem integral_inner_oracle_noise_zero [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ] {G : E → Ωs → E}
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    {gradF : E → E} (hgrad_cont : Continuous gradF)
    (hG_memLp : ∀ y : E, MemLp (G y) 2 μ)
    (hG_mean : ∀ y : E, ∫ z, G y z ∂μ = gradF y)
    {u x : Ω → E} (hu_sm : StronglyMeasurable u) (hx_sm : StronglyMeasurable x)
    (hu_L2 : MemLp u 2 P) {Z₀ : Ω → Ωs}
    (hδ_L2 : MemLp (fun ω ↦ G (x ω) (Z₀ ω) - gradF (x ω)) 2 P)
    (hZ₀_meas : Measurable Z₀) (hZ₀_map : P.map Z₀ = μ)
    (hind : IndepFun (fun ω ↦ (u ω, x ω)) Z₀ P) :
    ∫ ω, ⟪u ω, G (x ω) (Z₀ ω) - gradF (x ω)⟫ ∂P = 0 := by
  let U : Ω → E × E := fun ω ↦ (u ω, x ω)
  have hU_meas : Measurable U := hu_sm.measurable.prodMk hx_sm.measurable
  have hprod_meas : Measurable (fun ω ↦ (U ω, Z₀ ω)) := hU_meas.prodMk hZ₀_meas
  have hmap_eq : P.map (fun ω ↦ (U ω, Z₀ ω)) = (P.map U).prod μ := by
    rw [← hZ₀_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
      hZ₀_meas.aemeasurable).1 hind
  have hmap_u : (P.map U).map Prod.fst = P.map u := by
    rw [Measure.map_map measurable_fst hU_meas]
    rfl
  have hmap_x : (P.map U).map Prod.snd = P.map x := by
    rw [Measure.map_map measurable_snd hU_meas]
    rfl
  have hqmp_fst : QuasiMeasurePreserving Prod.fst ((P.map U).prod μ) (P.map U) :=
    Measure.quasiMeasurePreserving_fst
  have hqmp_u : QuasiMeasurePreserving (Prod.fst : E × E → E) (P.map U) (P.map u) := by
    rw [← hmap_u]
    exact ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hqmp_x : QuasiMeasurePreserving (Prod.snd : E × E → E) (P.map U) (P.map x) := by
    rw [← hmap_x]
    exact ⟨measurable_snd.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hu_aem :
      AEStronglyMeasurable (fun p : (E × E) × Ωs ↦ p.1.1) ((P.map U).prod μ) :=
    hu_sm.aestronglyMeasurable.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
      (hqmp_u.comp hqmp_fst)
  have hx_aem :
      AEStronglyMeasurable (fun p : (E × E) × Ωs ↦ p.1.2) ((P.map U).prod μ) :=
    hx_sm.aestronglyMeasurable.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
      (hqmp_x.comp hqmp_fst)
  have hG_aem :
      AEStronglyMeasurable (fun p : (E × E) × Ωs ↦ G p.1.2 p.2) ((P.map U).prod μ) :=
    (hG_sm.comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have hinner_aem :
      AEStronglyMeasurable (fun p : (E × E) × Ωs ↦ ⟪p.1.1, G p.1.2 p.2 - gradF p.1.2⟫)
        ((P.map U).prod μ) :=
    hu_aem.inner (hG_aem.sub (hgrad_cont.comp_aestronglyMeasurable hx_aem))
  have hinner_aem_map :
      AEStronglyMeasurable (fun p : (E × E) × Ωs ↦ ⟪p.1.1, G p.1.2 p.2 - gradF p.1.2⟫)
        (P.map (fun ω ↦ (U ω, Z₀ ω))) := by
    rw [hmap_eq]
    exact hinner_aem
  have hint_P : Integrable (fun ω ↦ ⟪u ω, G (x ω) (Z₀ ω) - gradF (x ω)⟫) P :=
    integrable_inner_of_memLp hu_L2 hδ_L2
  have hint_prod :
      Integrable (fun p : (E × E) × Ωs ↦ ⟪p.1.1, G p.1.2 p.2 - gradF p.1.2⟫)
        ((P.map U).prod μ) := by
    rw [← hmap_eq]
    exact (integrable_map_measure hinner_aem_map hprod_meas.aemeasurable).2 hint_P
  calc ∫ ω, ⟪u ω, G (x ω) (Z₀ ω) - gradF (x ω)⟫ ∂P
      = ∫ p : (E × E) × Ωs, ⟪p.1.1, G p.1.2 p.2 - gradF p.1.2⟫
          ∂(P.map (fun ω ↦ (U ω, Z₀ ω))) := by
        rw [integral_map hprod_meas.aemeasurable hinner_aem_map]
    _ = ∫ p : (E × E) × Ωs, ⟪p.1.1, G p.1.2 p.2 - gradF p.1.2⟫ ∂((P.map U).prod μ) := by
        rw [hmap_eq]
    _ = ∫ p : E × E, (∫ z : Ωs, ⟪p.1, G p.2 z - gradF p.2⟫ ∂μ) ∂(P.map U) :=
        integral_prod _ hint_prod
    _ = ∫ _p : E × E, (0 : ℝ) ∂(P.map U) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        have hsub_int : Integrable (fun z ↦ G p.2 z - gradF p.2) μ :=
          ((hG_memLp p.2).integrable one_le_two).sub (integrable_const (gradF p.2))
        have hcomm :
            ∫ z, (innerSL ℝ p.1) (G p.2 z - gradF p.2) ∂μ =
              (innerSL ℝ p.1) (∫ z, (G p.2 z - gradF p.2) ∂μ) :=
          ContinuousLinearMap.integral_comp_comm (innerSL ℝ p.1) hsub_int
        simpa [innerSL_apply_apply, integral_sub ((hG_memLp p.2).integrable one_le_two)
          (integrable_const (gradF p.2)), integral_const, probReal_univ, hG_mean p.2] using hcomm
    _ = 0 := integral_zero _ _

/-- State-dependent leave-one-out monotonicity and Lipschitz sandwich: when `(x_base, x_eval)`
is independent of fresh oracle noise `Z₀` (`δ = G x_eval Z₀ - gradF x_eval`) and `w ≥ 0` is
independent of `‖δ‖ ^ 2`,
`- (L * (∫ w) * ∫ ‖δ‖^2) ≤ ∫ ⟪gradF (x_base - w • δ), δ⟫ ≤ 0`. -/
theorem integral_inner_grad_oracle_noise_bounds_of_loo [IsProbabilityMeasure P]
    {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hconv : ConvexOn ℝ univ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : Measure Ωs} [IsProbabilityMeasure μ] {G : E → Ωs → E}
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hG_memLp : ∀ y : E, MemLp (G y) 2 μ)
    (hG_mean : ∀ y : E, ∫ z, G y z ∂μ = gradF y)
    {x_base x_eval : Ω → E} {w : Ω → ℝ} {Z₀ : Ω → Ωs}
    (hx_base_sm : StronglyMeasurable x_base) (hx_base_L2 : MemLp x_base 2 P)
    (hx_eval_sm : StronglyMeasurable x_eval)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_int : Integrable w P)
    (hwδ : MemLp (fun ω ↦ w ω • (G (x_eval ω) (Z₀ ω) - gradF (x_eval ω))) 2 P)
    (hδ_L2 : MemLp (fun ω ↦ G (x_eval ω) (Z₀ ω) - gradF (x_eval ω)) 2 P)
    (hZ₀_meas : Measurable Z₀) (hZ₀_map : P.map Z₀ = μ)
    (hind_Z : IndepFun (fun ω ↦ (x_base ω, x_eval ω)) Z₀ P)
    (hind_w : IndepFun w (fun ω ↦ ‖G (x_eval ω) (Z₀ ω) - gradF (x_eval ω)‖ ^ 2) P) :
    let δ : Ω → E := fun ω ↦ G (x_eval ω) (Z₀ ω) - gradF (x_eval ω);
    -(L * (∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) ≤
        ∫ ω, ⟪gradF (x_base ω - w ω • δ ω), δ ω⟫ ∂P ∧
      ∫ ω, ⟪gradF (x_base ω - w ω • δ ω), δ ω⟫ ∂P ≤ 0 := by
  intro δ
  let xNew : Ω → E := fun ω ↦ x_base ω - w ω • δ ω
  have hxNew_L2 : MemLp xNew 2 P := hx_base_L2.sub hwδ
  have hgradNew : MemLp (fun ω ↦ gradF (xNew ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hxNew_L2
  have hgradBase : MemLp (fun ω ↦ gradF (x_base ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hx_base_L2
  have hint_new : Integrable (fun ω ↦ ⟪gradF (xNew ω), δ ω⟫) P :=
    integrable_inner_of_memLp hgradNew hδ_L2
  have hint_base : Integrable (fun ω ↦ ⟪gradF (x_base ω), δ ω⟫) P :=
    integrable_inner_of_memLp hgradBase hδ_L2
  have hbase_zero : ∫ ω, ⟪gradF (x_base ω), δ ω⟫ ∂P = 0 := by
    have hgrad_base_sm : StronglyMeasurable (fun ω ↦ gradF (x_base ω)) :=
      hsmooth.continuous_grad.comp_stronglyMeasurable hx_base_sm
    have hind_grad : IndepFun (fun ω ↦ (gradF (x_base ω), x_eval ω)) Z₀ P :=
      hind_Z.comp ((hsmooth.continuous_grad.measurable.comp measurable_fst).prodMk measurable_snd)
        measurable_id
    exact integral_inner_oracle_noise_zero hG_sm hsmooth.continuous_grad hG_memLp hG_mean
      hgrad_base_sm hx_eval_sm hgradBase hδ_L2 hZ₀_meas hZ₀_map hind_grad
  have hδ_sq_int : Integrable (fun ω ↦ ‖δ ω‖ ^ 2) P := hδ_L2.integrable_norm_pow (by norm_num)
  have hint_wδ : Integrable (fun ω ↦ w ω * ‖δ ω‖ ^ 2) P :=
    hind_w.integrable_mul hw_int hδ_sq_int
  have hint_wδ_eq : ∫ ω, w ω * ‖δ ω‖ ^ 2 ∂P = (∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P :=
    hind_w.integral_mul_eq_mul_integral hw_int.1 hδ_sq_int.1
  have hpt_nonpos : ∀ ω, ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ≤ 0 := by
    intro ω
    have hmono := convexOn_mono_inner hconv hsmooth.hasFDerivAt (x_base ω) (xNew ω)
    have hdiff : x_base ω - xNew ω = w ω • δ ω := by
      dsimp [xNew]
      abel
    rw [hdiff, real_inner_smul_right, inner_sub_left] at hmono
    by_cases hw0 : w ω = 0
    · have hxeq : xNew ω = x_base ω := by simp [xNew, hw0]
      rw [hxeq, sub_self, inner_zero_left]
    · have hwpos : 0 < w ω := lt_of_le_of_ne (hw_nonneg ω) (Ne.symm hw0)
      have hsub_nn : 0 ≤ ⟪gradF (x_base ω), δ ω⟫ - ⟪gradF (xNew ω), δ ω⟫ :=
        nonneg_of_mul_nonneg_right hmono hwpos
      rw [inner_sub_left]
      linarith
  have hpt_lower :
      ∀ ω, -(L * (w ω * ‖δ ω‖ ^ 2)) ≤ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ := by
    intro ω
    have hcs :
        -⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ≤
          ‖gradF (xNew ω) - gradF (x_base ω)‖ * ‖δ ω‖ := by
      calc -⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫
          ≤ |⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫| := neg_le_abs _
        _ ≤ ‖gradF (xNew ω) - gradF (x_base ω)‖ * ‖δ ω‖ := abs_real_inner_le_norm _ _
    have hlip : ‖gradF (xNew ω) - gradF (x_base ω)‖ ≤ L * ‖xNew ω - x_base ω‖ :=
      hsmooth.lipschitz (xNew ω) (x_base ω)
    have hnx : ‖xNew ω - x_base ω‖ = w ω * ‖δ ω‖ := by
      have hsub : xNew ω - x_base ω = -(w ω • δ ω) := by
        dsimp [xNew]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (hw_nonneg ω)]
    rw [hnx] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (δ ω))
    nlinarith
  have hdiff_int : Integrable (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) P := by
    have heq :
        (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) =
          fun ω ↦ ⟪gradF (xNew ω), δ ω⟫ - ⟪gradF (x_base ω), δ ω⟫ :=
      funext fun ω ↦ inner_sub_left _ _ _
    rw [heq]
    exact hint_new.sub hint_base
  have hdiff_eq :
      ∫ ω, ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ∂P =
        ∫ ω, ⟪gradF (xNew ω), δ ω⟫ ∂P := by
    have heq :
        (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) =
          fun ω ↦ ⟪gradF (xNew ω), δ ω⟫ - ⟪gradF (x_base ω), δ ω⟫ :=
      funext fun ω ↦ inner_sub_left _ _ _
    rw [heq, integral_sub hint_new hint_base, hbase_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · have hneg_int : Integrable (fun ω ↦ -(L * (w ω * ‖δ ω‖ ^ 2))) P :=
      (hint_wδ.const_mul L).neg
    have hmono := integral_mono hneg_int hdiff_int hpt_lower
    have hneg_eq :
        ∫ ω, -(L * (w ω * ‖δ ω‖ ^ 2)) ∂P = -((L * ∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) := by
      rw [integral_neg (fun ω ↦ L * (w ω * ‖δ ω‖ ^ 2)), integral_const_mul, hint_wδ_eq]
      ring
    linarith [hmono, hneg_eq, hdiff_eq]
  · have hzero_int : Integrable (fun _ : Ω ↦ (0 : ℝ)) P := integrable_zero _ _ _
    have hmono := integral_mono hdiff_int hzero_int hpt_nonpos
    have hzero_eq : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero _ _
    linarith [hmono, hzero_eq, hdiff_eq]

end OracleFubiniInner

/-! ### Canonical Uniform Probability Measure on `k`-Subsets of `range n` -/

section UniformPowerset

/-- Uniform probability measure on the finite family `(range n).powersetCard k` of `k`-element
subsets of `{0, ..., n - 1}` (well-normalized whenever `k ≤ n`). -/
noncomputable def uniformPowersetMeasure (n k : ℕ) : Measure (Finset ℕ) :=
  (((range n).powersetCard k).card : ENNReal)⁻¹ •
    ∑ J ∈ (range n).powersetCard k, Measure.dirac J

theorem uniformPowersetMeasure_def (n k : ℕ) :
    uniformPowersetMeasure n k =
      (((range n).powersetCard k).card : ENNReal)⁻¹ •
        ∑ J ∈ (range n).powersetCard k, Measure.dirac J := by
  rfl

private lemma finset_sum_dirac_apply (S : Finset (Finset ℕ)) (A : Set (Finset ℕ)) :
    (∑ J ∈ S, Measure.dirac J) A = ∑ J ∈ S, Measure.dirac J A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert J S hJ ih =>
    rw [sum_insert hJ, sum_insert hJ, add_apply, ih]

private lemma integrable_finset_sum_dirac {F : Type*} [NormedAddCommGroup F]
    (S : Finset (Finset ℕ)) (f : Finset ℕ → F) :
    Integrable f (∑ J ∈ S, Measure.dirac J) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact integrable_zero_measure
  | @insert J S hJ ih =>
    rw [sum_insert hJ]
    exact (integrable_dirac (eNorm_lt_top)).add_measure ih

private lemma integral_finset_sum_dirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (S : Finset (Finset ℕ)) (f : Finset ℕ → F) :
    ∫ J, f J ∂(∑ J ∈ S, Measure.dirac J) = ∑ J ∈ S, f J := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact integral_zero_measure f
  | @insert J S hJ ih =>
    rw [sum_insert hJ, sum_insert hJ,
      integral_add_measure (integrable_dirac (eNorm_lt_top)) (integrable_finset_sum_dirac S f),
      integral_dirac' f J StronglyMeasurable.of_discrete, ih]

/-- `uniformPowersetMeasure n k` is a probability measure whenever `k ≤ n`. -/
theorem isProbabilityMeasure_uniformPowersetMeasure {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (uniformPowersetMeasure n k) := by
  refine ⟨?_⟩
  rw [uniformPowersetMeasure_def, smul_apply, smul_eq_mul, finset_sum_dirac_apply]
  have hsum :
      ∑ J ∈ (range n).powersetCard k, Measure.dirac J (univ : Set (Finset ℕ)) =
        (((range n).powersetCard k).card : ENNReal) := by
    simp
  have hcard_pos : 0 < ((range n).powersetCard k).card := by
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos hk
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral over `uniformPowersetMeasure n k` equals the uniform average over
`(range n).powersetCard k`. -/
theorem integral_uniformPowersetMeasure {n k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Finset ℕ → F) :
    ∫ J, f J ∂(uniformPowersetMeasure n k) =
      (((range n).powersetCard k).card : ℝ)⁻¹ • ∑ J ∈ (range n).powersetCard k, f J := by
  rw [uniformPowersetMeasure_def, integral_smul_measure, integral_finset_sum_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- If `P.map J = uniformPowersetMeasure n k`, then `J ω ∈ (range n).powersetCard k`
almost surely. -/
theorem ae_mem_powersetCard_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {J : Ω → Finset ℕ}
    (hJ_meas : Measurable J) (hJ_map : P.map J = uniformPowersetMeasure n k) :
    ∀ᵐ ω ∂P, J ω ∈ (range n).powersetCard k := by
  let S := (range n).powersetCard k
  have hmap_ae : ∀ᵐ K ∂(uniformPowersetMeasure n k), K ∈ (S : Set (Finset ℕ)) := by
    rw [ae_iff]
    change uniformPowersetMeasure n k ((S : Set (Finset ℕ))ᶜ) = 0
    rw [uniformPowersetMeasure_def, smul_apply, smul_eq_mul, finset_sum_dirac_apply]
    have hsum : ∑ K ∈ S, Measure.dirac K ((S : Set (Finset ℕ))ᶜ) = 0 := by
      refine sum_eq_zero fun K hK ↦ ?_
      rw [Measure.dirac_apply K ((S : Set (Finset ℕ))ᶜ)]
      simp [hK]
    rw [hsum, mul_zero]
  exact (ae_map_iff hJ_meas.aemeasurable S.measurableSet).1 (hJ_map ▸ hmap_ae)

/-- Averaging a `Finset ℕ`-indexed real random variable `ω ↦ Y (J ω) ω` when `J` is uniformly
distributed over `(range n).powersetCard k` (`k ≤ n`) and independent of each `Y K`. -/
theorem integral_uniformPowerset_finset_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hk : k ≤ n) {J : Ω → Finset ℕ}
    (hJ_meas : Measurable J) (hJ_map : P.map J = uniformPowersetMeasure n k)
    {Y : Finset ℕ → Ω → ℝ}
    (hY_int : ∀ K ∈ (range n).powersetCard k, Integrable (Y K) P)
    (hIndep : ∀ K ∈ (range n).powersetCard k, IndepFun J (Y K) P) :
    Integrable (fun ω ↦ Y (J ω) ω) P ∧
      ∫ ω, Y (J ω) ω ∂P =
        (((range n).powersetCard k).card : ℝ)⁻¹ *
          ∑ K ∈ (range n).powersetCard k, ∫ ω, Y K ω ∂P := by
  let S := (range n).powersetCard k
  let g : Ω → ℝ := fun ω ↦ ∑ K ∈ S, (if J ω = K then (1 : ℝ) else 0) * Y K ω
  have hInd_int : ∀ K ∈ S, Integrable (fun ω ↦ if J ω = K then (1 : ℝ) else 0) P := by
    intro K _
    have hm : StronglyMeasurable (fun L : Finset ℕ ↦ if L = K then (1 : ℝ) else 0) :=
      StronglyMeasurable.of_discrete
    have hint_map :
        Integrable (fun L : Finset ℕ ↦ if L = K then (1 : ℝ) else 0)
          (uniformPowersetMeasure n k) := by
      have := isProbabilityMeasure_uniformPowersetMeasure hk
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun L ↦ ?_)
      split_ifs <;> norm_num
    rw [← hJ_map] at hint_map
    exact (integrable_map_measure hm.aestronglyMeasurable hJ_meas.aemeasurable).1 hint_map
  have hterm_int :
      ∀ K ∈ S, Integrable (fun ω ↦ (if J ω = K then (1 : ℝ) else 0) * Y K ω) P := by
    intro K hK
    have hindK : IndepFun (fun ω ↦ if J ω = K then (1 : ℝ) else 0) (Y K) P :=
      (hIndep K hK).comp (φ := fun L : Finset ℕ ↦ if L = K then (1 : ℝ) else 0) (ψ := id)
        StronglyMeasurable.of_discrete.measurable measurable_id
    exact hindK.integrable_mul (hInd_int K hK) (hY_int K hK)
  have hg_int : Integrable g P := by
    have hsum :
        g = fun ω ↦ ∑ K ∈ S, (if J ω = K then (1 : ℝ) else 0) * Y K ω := rfl
    rw [hsum]
    exact integrable_finsetSum S hterm_int
  have hae_mem : ∀ᵐ ω ∂P, J ω ∈ S := ae_mem_powersetCard_of_map hJ_meas hJ_map
  have hae_eq : (fun ω ↦ Y (J ω) ω) =ᵐ[P] g := by
    filter_upwards [hae_mem] with ω hω
    dsimp only [g]
    rw [sum_eq_single (J ω)]
    · simp
    · intro K _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot hω).elim
  have hY_J_int : Integrable (fun ω ↦ Y (J ω) ω) P := hg_int.congr hae_eq.symm
  have hcard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos hk
  have hprob_K : ∀ K ∈ S, ∫ ω, (if J ω = K then (1 : ℝ) else 0) ∂P = (S.card : ℝ)⁻¹ := by
    intro K hK
    have hm : StronglyMeasurable (fun L : Finset ℕ ↦ if L = K then (1 : ℝ) else 0) :=
      StronglyMeasurable.of_discrete
    calc ∫ ω, (if J ω = K then (1 : ℝ) else 0) ∂P
        = ∫ L, (if L = K then (1 : ℝ) else 0) ∂(P.map J) := by
          rw [integral_map hJ_meas.aemeasurable hm.aestronglyMeasurable]
      _ = ∫ L, (if L = K then (1 : ℝ) else 0) ∂(uniformPowersetMeasure n k) := by rw [hJ_map]
      _ = (S.card : ℝ)⁻¹ * ∑ L ∈ S, (if L = K then (1 : ℝ) else 0) := by
          rw [integral_uniformPowersetMeasure, smul_eq_mul]
      _ = (S.card : ℝ)⁻¹ := by
          simp [sum_ite_eq' S K, hK]
  have hterm_eq :
      ∀ K ∈ S,
        ∫ ω, (if J ω = K then (1 : ℝ) else 0) * Y K ω ∂P =
          (S.card : ℝ)⁻¹ * ∫ ω, Y K ω ∂P := by
    intro K hK
    have hindK : IndepFun (fun ω ↦ if J ω = K then (1 : ℝ) else 0) (Y K) P :=
      (hIndep K hK).comp (φ := fun L : Finset ℕ ↦ if L = K then (1 : ℝ) else 0) (ψ := id)
        StronglyMeasurable.of_discrete.measurable measurable_id
    rw [← hprob_K K hK]
    exact hindK.integral_mul_eq_mul_integral (hInd_int K hK).aestronglyMeasurable
      (hY_int K hK).aestronglyMeasurable
  refine ⟨hY_J_int, ?_⟩
  calc ∫ ω, Y (J ω) ω ∂P
      = ∫ ω, g ω ∂P := integral_congr_ae hae_eq
    _ = ∑ K ∈ S, ∫ ω, (if J ω = K then (1 : ℝ) else 0) * Y K ω ∂P := by
        dsimp only [g]
        exact integral_finsetSum S hterm_int
    _ = ∑ K ∈ S, (S.card : ℝ)⁻¹ * ∫ ω, Y K ω ∂P := sum_congr rfl hterm_eq
    _ = (S.card : ℝ)⁻¹ * ∑ K ∈ S, ∫ ω, Y K ω ∂P := by rw [← mul_sum]

/-- Integrability and exact expectation of an indicator `if j ∈ J ω then c else 0` when `J` is
uniformly distributed over `(range n).powersetCard (n - s)` (`s < n`, `j < n`). -/
theorem prob_mem_uniformPowerset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s j : ℕ} (hs : s < n) (hj : j ∈ range n) {J : Ω → Finset ℕ}
    (hJ_meas : Measurable J) (hJ_map : P.map J = uniformPowersetMeasure n (n - s)) (c : ℝ) :
    Integrable (fun ω ↦ if j ∈ J ω then c else 0) P ∧
      ∫ ω, (if j ∈ J ω then c else 0) ∂P = (((n - s : ℕ) : ℝ) / (n : ℝ)) * c := by
  let S := (range n).powersetCard (n - s)
  let f : Finset ℕ → ℝ := fun K ↦ if j ∈ K then c else 0
  have hf_sm : StronglyMeasurable f := StronglyMeasurable.of_discrete
  have hint_map : Integrable f (uniformPowersetMeasure n (n - s)) := by
    have := isProbabilityMeasure_uniformPowersetMeasure (Nat.sub_le n s)
    refine Integrable.of_bound hf_sm.aestronglyMeasurable |c|
      (Filter.Eventually.of_forall fun K ↦ ?_)
    dsimp only [f]
    split_ifs <;> simp
  have hint_P : Integrable (fun ω ↦ f (J ω)) P := by
    rw [← hJ_map] at hint_map
    exact (integrable_map_measure hf_sm.aestronglyMeasurable hJ_meas.aemeasurable).1 hint_map
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hScard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos (Nat.sub_le n s)
  have hprob : (S.card : ℝ)⁻¹ * ∑ K ∈ S, f K = (((n - s : ℕ) : ℝ) / (n : ℝ)) * c := by
    have hsum : ∑ K ∈ S, f K = ((S.filter (fun K ↦ j ∈ K)).card : ℝ) * c := by
      dsimp only [f]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hreal :
        ((S.filter (fun K ↦ j ∈ K)).card : ℝ) * (n : ℝ) =
          ((n - s : ℕ) : ℝ) * (S.card : ℝ) := by
      exact_mod_cast choose_singleton_prob hs j hj
    have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hScard_pos.ne'
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hsum]
    calc (S.card : ℝ)⁻¹ * (((S.filter (fun K ↦ j ∈ K)).card : ℝ) * c)
        = (((S.filter (fun K ↦ j ∈ K)).card : ℝ) * (n : ℝ)) * c / ((S.card : ℝ) * (n : ℝ)) := by
            field_simp
      _ = ((((n - s : ℕ) : ℝ) * (S.card : ℝ)) * c) / ((S.card : ℝ) * (n : ℝ)) := by
            rw [hreal]
      _ = (((n - s : ℕ) : ℝ) / (n : ℝ)) * c := by field_simp
  refine ⟨hint_P, ?_⟩
  calc ∫ ω, (if j ∈ J ω then c else 0) ∂P
      = ∫ K, f K ∂(P.map J) := (integral_map hJ_meas.aemeasurable hf_sm.aestronglyMeasurable).symm
    _ = ∫ K, f K ∂(uniformPowersetMeasure n (n - s)) := by rw [hJ_map]
    _ = (S.card : ℝ)⁻¹ * ∑ K ∈ S, f K := by rw [integral_uniformPowersetMeasure, smul_eq_mul]
    _ = (((n - s : ℕ) : ℝ) / (n : ℝ)) * c := hprob

end UniformPowerset

end Papers.arxiv_2607_20739
