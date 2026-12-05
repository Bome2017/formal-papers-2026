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

public import Papers.arxiv_2604_26472.CausalPaths

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Causal Identification of Supported Paths and the $g$-Formula

Formalizes cumulative propensity positivity, inverse-probability weighting invariance, and the
longitudinal $g$-formula identification theorem (`\label{thm:gformula-main}`,
`\label{eq:gformula-supported-path}`) from Section 6 (`\label{sec:causal}`) and Appendix D
(`\label{app:causal}`) of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on
Ideal Lattices* (`arXiv:2604.26472`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Support separation (`\label{thm:support-separation-main}`) and optimal policy
identification (`\label{cor:policy-main}`) follow in
`Papers.«arxiv-2604.26472».SupportSeparation`.

## Main declarations

- `prefixWeight_pos_ae`, `withDensity_inv_prefixWeight`, `absolutelyContinuous_pathInducedTrajLaw`,
  `pathInducedTrajLaw_eq_of_obsLaw_eq`, `gFormulaValue_ae_eq_of_obsLaw_eq`.
- `trajGFormulaValue`, `trajGFormula_ae`, `gFormula_ae`, `gFormula_of_pos`,
  `QValue_identified_ae`, `QValue_identified_of_pos` (`\label{thm:gformula-main}`,
  `\label{eq:gformula-supported-path}`).

## Source correspondence

- `nipsreal.tex`, Section `\label{sec:causal}` and Appendix
  `\label{app:causal}`: Theorem `\label{thm:gformula-main}` (`\label{eq:gformula-backward}`,
  `\label{eq:gformula-supported-path}`).

-/

public section

namespace Papers.arxiv_2604_26472

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Prefix Weight Positivity, Absolute Continuity, and Observational Invariance -/

section PrefixWeightInvariance

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Measurability of a singleton reduced-state atom `{z}` when `𝒳` has measurable singletons. -/
lemma measurableSet_singleton_state [MeasurableSingletonClass 𝒳]
    (z : LowerSet S × 𝒳) : MeasurableSet ({z} : Set (LowerSet S × 𝒳)) := by
  rw [show ({z} : Set (LowerSet S × 𝒳)) = {z.1} ×ˢ {z.2} by ext p; simp [Prod.ext_iff]]
  exact MeasurableSet.of_discrete.prod (measurableSet_singleton z.2)

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Pointwise extraction from an `a.e.` property under `μ.restrict {z}` when `μ {z} ≠ 0`. -/
lemma of_ae_restrict_singleton [MeasurableSingletonClass 𝒳]
    {μ : Measure (LowerSet S × 𝒳)} {z : LowerSet S × 𝒳} (hz : μ {z} ≠ 0)
    {P : LowerSet S × 𝒳 → Prop} (h : ∀ᵐ x ∂μ.restrict {z}, P x) : P z := by
  by_contra hnot; apply hz
  have h0 : μ.restrict {z} {x | ¬ P x} = 0 := ae_iff.mp h
  rw [Measure.restrict_apply' (measurableSet_singleton_state z)] at h0
  exact measure_mono_null (fun x hx ↦ by obtain rfl : x = z := hx; exact ⟨hnot, rfl⟩) h0

omit [Fintype S] [DiscreteMeasurableSpace S] in
private lemma map_prefix_pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳)) [IsFiniteMeasure ν₀]
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b < γ.length) :
    (pathInducedTrajLaw transKernel ν₀ γ (b + 1)).map (fun s : Traj S 𝒳 (b + 1) ↦ s.1.1) =
      pathInducedTrajLaw transKernel ν₀ γ b := by
  let a := γ.actions[b]'(γ.length_def ▸ hb)
  let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S := fun t ↦ (t, some a)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  rw [show (fun s : Traj S 𝒳 (b + 1) ↦ s.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst,
    pathInducedTrajLaw_succ_of_lt transKernel ν₀ γ hb]
  have : IsFiniteMeasure ((pathInducedTrajLaw transKernel ν₀ γ b).map f) :=
    Measure.isFiniteMeasure_map _ _
  have hfst := Measure.fst_compProd ((pathInducedTrajLaw transKernel ν₀ γ b).map f)
    ((sliceActionKernel (transKernel b) a).comap (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
      (measurable_trajLast.comp measurable_fst))
  rw [Measure.fst] at hfst; rw [hfst, Measure.map_map measurable_fst hf]; exact Measure.map_id

omit [Fintype S] in
private lemma trajActions_ae_eq_of_pathInducedTrajKernel
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    ∀ (b : ℕ) (hb : b ≤ γ.length) (z₀ : LowerSet S × 𝒳),
      ∀ᵐ t ∂(pathInducedTrajKernel transKernel γ b z₀),
        trajActions t =
          fun k : Fin b ↦ some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb))
  | 0, _, _ => ae_of_all _ fun _ ↦ funext fun k ↦ Fin.elim0 k
  | b + 1, hb, z₀ => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hb_le : b ≤ γ.length := Nat.le_of_lt hb_lt
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S := fun t ↦ (t, some a)
      have hf : Measurable f := measurable_id.prodMk measurable_const
      have : IsFiniteMeasure ((pathInducedTrajKernel transKernel γ b z₀).map f) :=
        Measure.isFiniteMeasure_map _ _
      have hfst : (pathInducedTrajKernel transKernel γ (b + 1) z₀).map Prod.fst =
          (pathInducedTrajKernel transKernel γ b z₀).map f := by
        rw [← Measure.dirac_bind (Kernel.measurable _) z₀, ← pathInducedTrajLaw_def,
          pathInducedTrajLaw_succ_of_lt transKernel (Measure.dirac z₀) γ hb_lt,
          pathInducedTrajLaw_def, Measure.dirac_bind (Kernel.measurable _) z₀]
        exact Measure.fst_compProd _ _
      let P_pair : Traj S 𝒳 b × Option S → Prop := fun p ↦ p.2 = some a ∧ trajActions p.1 =
        fun k : Fin b ↦ some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb_le))
      have hmP : MeasurableSet {p : Traj S 𝒳 b × Option S | P_pair p} := by
        rw [show {p : Traj S 𝒳 b × Option S | P_pair p} = (Prod.snd ⁻¹' {some a}) ∩
            ⋂ k : Fin b, (fun p : Traj S 𝒳 b × Option S ↦ trajActions p.1 k) ⁻¹'
              {some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb_le))} by
          ext p; simp [P_pair, funext_iff]]
        exact (measurable_snd (measurableSet_singleton _)).inter (MeasurableSet.iInter fun k ↦
          (((measurable_pi_apply k).comp measurable_trajActions).comp measurable_fst)
            (measurableSet_singleton _))
      have hae_pair : ∀ᵐ p ∂((pathInducedTrajKernel transKernel γ b z₀).map f), P_pair p := by
        rw [ae_map_iff hf.aemeasurable hmP]
        filter_upwards [trajActions_ae_eq_of_pathInducedTrajKernel transKernel γ b hb_le z₀]
          with _ ht using ⟨rfl, ht⟩
      rw [← hfst, ae_map_iff measurable_fst.aemeasurable hmP] at hae_pair
      filter_upwards [hae_pair] with _ ⟨hs2, hs1⟩
      exact funext fun k ↦ Fin.lastCases (by rw [trajActions_succ_last, hs2]; rfl)
        (fun j ↦ by rw [trajActions_succ_castSucc]; exact congrFun hs1 j) k

omit [Fintype S] in
private lemma trajActions_ae_eq_of_pathInducedTrajLaw
    (transKernel : ℕ → Kernel ((LowerSet S × 𝒳) × S) (LowerSet S × 𝒳))
    [∀ b, IsMarkovKernel (transKernel b)] (ν₀ : Measure (LowerSet S × 𝒳))
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {b : ℕ} (hb : b ≤ γ.length) :
    ∀ᵐ t ∂(pathInducedTrajLaw transKernel ν₀ γ b),
      trajActions t =
        fun k : Fin b ↦ some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb)) := by
  let g : Fin b → Option S :=
    fun k ↦ some (γ.actions[k.1]'(γ.length_def ▸ lt_of_lt_of_le k.2 hb))
  have hm : MeasurableSet {t : Traj S 𝒳 b | ¬ trajActions t = g} := by
    have heq : {t : Traj S 𝒳 b | trajActions t = g} =
        ⋂ k : Fin b, (fun t ↦ trajActions t k) ⁻¹' {g k} := by ext t; simp [funext_iff]
    exact (heq ▸ MeasurableSet.iInter fun k ↦
      ((measurable_pi_apply k).comp measurable_trajActions) (measurableSet_singleton _)).compl
  rw [ae_iff, pathInducedTrajLaw_def, Measure.bind_apply hm (Kernel.aemeasurable _)]
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hm)).mpr (ae_of_all _ fun z₀ ↦
    ae_iff.mp (trajActions_ae_eq_of_pathInducedTrajKernel transKernel γ b hb z₀))

/-- Measurability of the set of initial states `z₀` at which an admissible path `γ` is
supported. -/
theorem measurableSet_isSupportedPath (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    MeasurableSet {z₀ : LowerSet S × 𝒳 | IsSupportedPath M z₀ γ} := by
  have heq : {z₀ : LowerSet S × 𝒳 | IsSupportedPath M z₀ γ} =
      (Prod.fst ⁻¹' {I₀}) ∩ ⋂ k : Fin γ.length,
        (fun z₀ ↦ pathInducedStateKernel M.transKernel γ k.1 z₀
          {z | ¬ 0 < (M.propensity k.1 z
            {some (γ.actions[k.1]'(γ.length_def ▸ k.2))}).toReal}) ⁻¹' {0} := by
    ext z₀; simp only [isSupportedPath_iff, pathInducedStateLaw_def, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, ae_iff]
    exact and_congr_right fun _ ↦ ⟨fun h k ↦ h k.1 k.2, fun h b hb ↦ h ⟨b, hb⟩⟩
  rw [heq]
  exact (measurable_fst .of_discrete).inter (MeasurableSet.iInter fun k ↦
    (Kernel.measurable_coe _ ((((M.propensity k.1).measurable_coe
      (measurableSet_singleton _)).ennreal_toReal measurableSet_Ioi).compl))
      (measurableSet_singleton 0))

private lemma propensity_pos_ae_pathInducedTrajLaw (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {ν₀ : Measure (LowerSet S × 𝒳)}
    (hsupp : ∀ᵐ z₀ ∂ν₀, IsSupportedPath M z₀ γ) {b : ℕ} (hb : b < γ.length) :
    ∀ᵐ t ∂(pathInducedTrajLaw M.transKernel ν₀ γ b),
      0 < M.propensity b (trajLast t) {some (γ.actions[b]'(γ.length_def ▸ hb))} := by
  let a := γ.actions[b]'(γ.length_def ▸ hb)
  have hm_good : MeasurableSet {z : LowerSet S × 𝒳 | 0 < M.propensity b z {some a}} :=
    ((M.propensity b).measurable_coe (measurableSet_singleton _)) measurableSet_Ioi
  have hm_bad : MeasurableSet {z : LowerSet S × 𝒳 | ¬ 0 < M.propensity b z {some a}} :=
    hm_good.compl
  have hstate : ∀ᵐ z ∂(pathInducedStateKernel M.transKernel γ b ∘ₘ ν₀),
      0 < M.propensity b z {some a} := by
    rw [ae_iff, Measure.bind_apply hm_bad (Kernel.aemeasurable _)]
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hm_bad)).mpr ?_
    filter_upwards [hsupp] with z₀ hz₀ using ae_iff.mp (hz₀.pos_ennreal hb)
  rw [← map_trajLast_pathInducedTrajLaw M.transKernel ν₀ γ (Nat.le_of_lt hb)] at hstate
  exact (ae_map_iff (measurable_trajLast (b := b)).aemeasurable hm_good).mp hstate

/-- For any measurable `U` on which `γ` is supported, `prefixWeight M γ b` is strictly positive
almost everywhere under `pathInducedTrajLaw` at every stage `b ≤ γ.length`. -/
theorem prefixWeight_pos_ae (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ) :
    ∀ (b : ℕ), b ≤ γ.length →
      ∀ᵐ t ∂(pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b),
        0 < prefixWeight M γ b t
  | 0, _ => ae_of_all _ fun _ ↦ by rw [prefixWeight_zero]; exact zero_lt_one
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      let ν₀ := (M.P.map (M.Z 0)).restrict U
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      have hmul : ∀ᵐ t ∂(pathInducedTrajLaw M.transKernel ν₀ γ b),
          0 < prefixWeight M γ b t * M.propensity b (trajLast t) {some a} := by
        filter_upwards [prefixWeight_pos_ae M γ hU hsupp b (Nat.le_of_lt hb_lt),
          propensity_pos_ae_pathInducedTrajLaw M γ
            ((ae_restrict_iff' hU).mpr (ae_of_all _ hsupp)) hb_lt] with _ ht₁ ht₂
        exact ENNReal.mul_pos ht₁.ne' ht₂.ne'
      have hm_pos : MeasurableSet {t : Traj S 𝒳 b |
          0 < prefixWeight M γ b t * M.propensity b (trajLast t) {some a}} :=
        ((measurable_prefixWeight M γ b).mul (((M.propensity b).measurable_coe
          (measurableSet_singleton _)).comp measurable_trajLast)) measurableSet_Ioi
      rw [← map_prefix_pathInducedTrajLaw M.transKernel ν₀ γ hb_lt] at hmul
      filter_upwards [(ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hm_pos).mp
        hmul] with s hs
      rwa [prefixWeight_succ_of_lt M γ hb_lt s]

/-- Inverse-probability weighting identity: reweighting `μ_b.withDensity (prefixWeight M γ b)` by
`(prefixWeight M γ b)⁻¹` recovers `μ_b` whenever `γ` is supported on `U`. -/
theorem withDensity_inv_prefixWeight (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    {b : ℕ} (hb : b ≤ γ.length) :
    let μ := pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b
    (μ.withDensity (prefixWeight M γ b)).withDensity (fun t ↦ (prefixWeight M γ b t)⁻¹) = μ := by
  intro μ
  change (μ.withDensity (prefixWeight M γ b)).withDensity (prefixWeight M γ b)⁻¹ = μ
  rw [← withDensity_mul _ (measurable_prefixWeight M γ b) (measurable_prefixWeight M γ b).inv]
  have hae : (prefixWeight M γ b * (prefixWeight M γ b)⁻¹) =ᵐ[μ] 1 := by
    filter_upwards [prefixWeight_pos_ae M γ hU hsupp b hb] with t ht
    exact ENNReal.mul_inv_cancel ht.ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (prefixWeight_le_one M γ b t))
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Restricted absolute continuity: `pathInducedTrajLaw` on `U` is absolutely continuous with
respect to `(M.P.restrict (pathPrefixEvent M γ U b hb)).map (M.traj b)`. -/
theorem absolutelyContinuous_pathInducedTrajLaw_restrict (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    {b : ℕ} (hb : b ≤ γ.length) :
    pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b ≪
      (M.P.restrict (pathPrefixEvent M γ U b hb)).map (M.traj b) := by
  rw [← withDensity_inv_prefixWeight M γ hU hsupp hb,
    map_traj_restrict_pathPrefixEvent M γ hU b hb]
  exact withDensity_absolutelyContinuous _ _

/-- Absolute continuity of the intervention-induced trajectory law `μ_b` with respect to the
observational trajectory distribution `M.P.map (M.traj b)` for any supported set `U`. -/
theorem absolutelyContinuous_pathInducedTrajLaw (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    {b : ℕ} (hb : b ≤ γ.length) :
    pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b ≪
      M.P.map (M.traj b) :=
  (absolutelyContinuous_pathInducedTrajLaw_restrict M γ hU hsupp hb).trans
    (Measure.absolutelyContinuous_of_le
      (Measure.map_mono Measure.restrict_le_self (M.measurable_traj b)))

private lemma trajAux_obs_eq (M : LongitudinalCausalModel S 𝒳) (ω : M.Ω) :
    ∀ b : ℕ, trajAux (fun k (p : (ℕ → LowerSet S × 𝒳) × (ℕ → Option S) × (ℕ → ℝ)) ↦ p.1 k)
        (fun k p ↦ p.2.1 k) b (fun k ↦ M.Z k ω, fun k ↦ M.A k ω, fun L ↦ M.R_obs L ω) =
        M.traj b ω
  | 0 => by rw [M.traj_def]; rfl
  | r + 1 => by
      rw [M.traj_def]
      exact Prod.ext (Prod.ext (by rw [← M.traj_def]; exact trajAux_obs_eq M ω r) rfl) rfl

private lemma map_trajAux_obsLaw (M : LongitudinalCausalModel S 𝒳) (b : ℕ) :
    (obsLaw M).map (trajAux (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) b) = M.P.map (M.traj b) := by
  have hproj : Measurable (trajAux
      (fun k (p : (ℕ → LowerSet S × 𝒳) × (ℕ → Option S) × (ℕ → ℝ)) ↦ p.1 k)
      (fun k p ↦ p.2.1 k) b) :=
    measurable_trajAux (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) b
  have hm_obs : Measurable fun ω ↦ (fun k ↦ M.Z k ω, fun k ↦ M.A k ω, fun L ↦ M.R_obs L ω) :=
    (measurable_pi_iff.mpr M.measurable_Z).prodMk
      ((measurable_pi_iff.mpr M.measurable_A).prodMk (measurable_pi_iff.mpr M.measurable_R_obs))
  rw [obsLaw_def, Measure.map_map hproj hm_obs]
  exact Measure.map_congr (ae_of_all _ fun ω ↦ trajAux_obs_eq M ω b)

private lemma map_traj_eq_of_obsLaw_eq {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hobs : obsLaw M₁ = obsLaw M₂) (b : ℕ) : M₁.P.map (M₁.traj b) = M₂.P.map (M₂.traj b) := by
  rw [← map_trajAux_obsLaw M₁ b, hobs, map_trajAux_obsLaw M₂ b]

private lemma propensity_trajLast_ae_eq_of_obsLaw_eq
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ)
    {b : ℕ} (hb : b ≤ γ.length) (a : S) :
    ∀ᵐ t ∂(pathInducedTrajLaw M₁.transKernel ((M₁.P.map (M₁.Z 0)).restrict U) γ b),
      M₁.propensity b (trajLast t) {some a} = M₂.propensity b (trajLast t) {some a} := by
  have hZ : (M₁.P.map (M₁.traj b)).map (trajLast (b := b)) = M₁.P.map (M₁.Z b) := by
    rw [Measure.map_map (measurable_trajLast (b := b)) (M₁.measurable_traj b)]
    exact Measure.map_congr (ae_of_all _ fun ω ↦ M₁.trajLast_traj b ω)
  have hac : (pathInducedTrajLaw M₁.transKernel ((M₁.P.map (M₁.Z 0)).restrict U) γ b).map
      (trajLast (b := b)) ≪ M₁.P.map (M₁.Z b) :=
    hZ ▸ (absolutelyContinuous_pathInducedTrajLaw M₁ γ hU hsupp hb).map
      (measurable_trajLast (b := b))
  have hm_eq : MeasurableSet {z : LowerSet S × 𝒳 |
      M₁.propensity b z {some a} = M₂.propensity b z {some a}} :=
    measurableSet_eq_fun ((M₁.propensity b).measurable_coe (measurableSet_singleton _))
      ((M₂.propensity b).measurable_coe (measurableSet_singleton _))
  refine (ae_map_iff (measurable_trajLast (b := b)).aemeasurable hm_eq).mp (hac.ae_le ?_)
  filter_upwards [propensity_ae_eq_of_obsLaw_eq hobs b] with _ hz; rw [hz]

private lemma prefixWeight_ae_eq_of_obsLaw_eq
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ) :
    ∀ (b : ℕ), b ≤ γ.length →
      prefixWeight M₁ γ b =ᵐ[pathInducedTrajLaw M₁.transKernel
        ((M₁.P.map (M₁.Z 0)).restrict U) γ b] prefixWeight M₂ γ b
  | 0, _ => ae_of_all _ fun _ ↦ rfl
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hb_le : b ≤ γ.length := Nat.le_of_lt hb_lt
      let ν₁ := (M₁.P.map (M₁.Z 0)).restrict U
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      have hmul : ∀ᵐ t ∂(pathInducedTrajLaw M₁.transKernel ν₁ γ b),
          prefixWeight M₁ γ b t * M₁.propensity b (trajLast t) {some a} =
            prefixWeight M₂ γ b t * M₂.propensity b (trajLast t) {some a} := by
        filter_upwards [prefixWeight_ae_eq_of_obsLaw_eq hobs γ hU hsupp b hb_le,
          propensity_trajLast_ae_eq_of_obsLaw_eq hobs γ hU hsupp hb_le a] with _ ht₁ ht₂
        rw [ht₁, ht₂]
      have hm_eq : MeasurableSet {t : Traj S 𝒳 b |
          prefixWeight M₁ γ b t * M₁.propensity b (trajLast t) {some a} =
            prefixWeight M₂ γ b t * M₂.propensity b (trajLast t) {some a}} :=
        measurableSet_eq_fun ((measurable_prefixWeight M₁ γ b).mul
          (((M₁.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast))
          ((measurable_prefixWeight M₂ γ b).mul (((M₂.propensity b).measurable_coe
            (measurableSet_singleton _)).comp measurable_trajLast))
      rw [← map_prefix_pathInducedTrajLaw M₁.transKernel ν₁ γ hb_lt] at hmul
      filter_upwards [(ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable hm_eq).mp
        hmul] with s hs
      rw [prefixWeight_succ_of_lt M₁ γ hb_lt s, prefixWeight_succ_of_lt M₂ γ hb_lt s]; exact hs

/-- **Observational invariance of `pathInducedTrajLaw` (without countability assumptions on `𝒳`):**
if `obsLaw M₁ = obsLaw M₂` and `γ` is supported in `M₁` on a measurable set `U`, then `M₁` and `M₂`
induce identical trajectory laws starting from `(P.map (Z 0)).restrict U` at every stage
`b ≤ γ.length`. -/
theorem pathInducedTrajLaw_eq_of_obsLaw_eq
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ) :
    ∀ (b : ℕ), b ≤ γ.length →
      pathInducedTrajLaw M₁.transKernel ((M₁.P.map (M₁.Z 0)).restrict U) γ b =
        pathInducedTrajLaw M₂.transKernel ((M₂.P.map (M₂.Z 0)).restrict U) γ b
  | 0, _ => by rw [pathInducedTrajLaw_zero, pathInducedTrajLaw_zero, map_Z_eq_of_obsLaw_eq hobs 0]
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hb_le : b ≤ γ.length := Nat.le_of_lt hb_lt
      let ν₁ := (M₁.P.map (M₁.Z 0)).restrict U; let ν₂ := (M₂.P.map (M₂.Z 0)).restrict U
      let μ₁ := pathInducedTrajLaw M₁.transKernel ν₁ γ (b + 1)
      let μ₂ := pathInducedTrajLaw M₂.transKernel ν₂ γ (b + 1)
      have hT := measurableSet_pathPrefixTrajSet γ hU (b + 1) hb
      have hwd : μ₁.withDensity (prefixWeight M₁ γ (b + 1)) =
          μ₂.withDensity (prefixWeight M₂ γ (b + 1)) := by
        rw [← map_traj_restrict_pathPrefixEvent M₁ γ hU (b + 1) hb,
          ← map_traj_restrict_pathPrefixEvent M₂ γ hU (b + 1) hb,
          pathPrefixEvent_eq_preimage, pathPrefixEvent_eq_preimage,
          ← Measure.restrict_map (M₁.measurable_traj (b + 1)) hT,
          ← Measure.restrict_map (M₂.measurable_traj (b + 1)) hT,
          map_traj_eq_of_obsLaw_eq hobs (b + 1)]
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let g₁ : Traj S 𝒳 b → ℝ≥0∞ :=
        fun t ↦ prefixWeight M₁ γ b t * M₁.propensity b (trajLast t) {some a}
      let g₂ : Traj S 𝒳 b → ℝ≥0∞ :=
        fun t ↦ prefixWeight M₂ γ b t * M₂.propensity b (trajLast t) {some a}
      have hg₁ : Measurable g₁ := (measurable_prefixWeight M₁ γ b).mul
        (((M₁.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)
      have hg₂ : Measurable g₂ := (measurable_prefixWeight M₂ γ b).mul
        (((M₂.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast)
      have h_on_b : ∀ᵐ t ∂(pathInducedTrajLaw M₁.transKernel ν₁ γ b), g₁ t = g₂ t ∧ 0 < g₁ t := by
        filter_upwards [prefixWeight_ae_eq_of_obsLaw_eq hobs γ hU hsupp b hb_le,
          propensity_trajLast_ae_eq_of_obsLaw_eq hobs γ hU hsupp hb_le a,
          prefixWeight_pos_ae M₁ γ hU hsupp b hb_le,
          propensity_pos_ae_pathInducedTrajLaw M₁ γ ((ae_restrict_iff' hU).mpr (ae_of_all _ hsupp))
            hb_lt] with _ hw hp hwpos hppos
        exact ⟨by dsimp [g₁, g₂]; rw [hw, hp], ENNReal.mul_pos hwpos.ne' hppos.ne'⟩
      have hm_set : MeasurableSet {t : Traj S 𝒳 b | g₁ t = g₂ t ∧ 0 < g₁ t} :=
        (measurableSet_eq_fun hg₁ hg₂).inter (hg₁ (measurableSet_Ioi (a := (0 : ℝ≥0∞))))
      rw [pathInducedTrajLaw_eq_of_obsLaw_eq hobs γ hU hsupp b hb_le,
        ← map_prefix_pathInducedTrajLaw M₂.transKernel ν₂ γ hb_lt] at h_on_b
      have hinv₂ : (μ₂.withDensity (prefixWeight M₂ γ (b + 1))).withDensity
          (prefixWeight M₁ γ (b + 1))⁻¹ = μ₂ := by
        rw [← withDensity_mul _ (measurable_prefixWeight M₂ γ (b + 1))
          (measurable_prefixWeight M₁ γ (b + 1)).inv]
        have hae : (prefixWeight M₂ γ (b + 1) * (prefixWeight M₁ γ (b + 1))⁻¹) =ᵐ[μ₂] 1 := by
          filter_upwards [(ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
            hm_set).mp h_on_b] with s ⟨heq, hpos⟩
          have hs₁ : prefixWeight M₁ γ (b + 1) s = g₁ s.1.1 := prefixWeight_succ_of_lt M₁ γ hb_lt s
          have hs₂ : prefixWeight M₂ γ (b + 1) s = g₂ s.1.1 := prefixWeight_succ_of_lt M₂ γ hb_lt s
          have heq' : g₁ s.1.1 = g₂ s.1.1 := heq; have hpos' : 0 < g₁ s.1.1 := hpos
          change prefixWeight M₂ γ (b + 1) s * (prefixWeight M₁ γ (b + 1) s)⁻¹ = 1
          rw [hs₂, ← heq', ← hs₁]
          exact ENNReal.mul_inv_cancel (hs₁ ▸ hpos'.ne')
            (ne_top_of_le_ne_top ENNReal.one_ne_top (prefixWeight_le_one M₁ γ (b + 1) s))
        rw [withDensity_congr_ae hae, withDensity_one]
      rw [← withDensity_inv_prefixWeight M₁ γ hU hsupp hb]
      exact (congrArg (fun m ↦ m.withDensity (prefixWeight M₁ γ (b + 1))⁻¹) hwd).trans hinv₂

/-- If `obsLaw M₁ = obsLaw M₂` and `γ` is supported in `M₁` on a measurable set `U`, then `γ` is
also supported in `M₂` for `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. initial state. -/
theorem isSupportedPath_ae_of_obsLaw_eq
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ) :
    ∀ᵐ z₀ ∂((M₁.P.map (M₁.Z 0)).restrict U), IsSupportedPath M₂ z₀ γ := by
  let ν₁ := (M₁.P.map (M₁.Z 0)).restrict U; let ν₂ := (M₂.P.map (M₂.Z 0)).restrict U
  have hν : ν₁ = ν₂ := by dsimp [ν₁, ν₂]; rw [map_Z_eq_of_obsLaw_eq hobs 0]
  have hsupp_ae : ∀ᵐ z₀ ∂ν₁, IsSupportedPath M₁ z₀ γ :=
    (ae_restrict_iff' hU).mpr (ae_of_all _ hsupp)
  have hall : ∀ k : Fin γ.length, ∀ᵐ z₀ ∂ν₁,
      ∀ᵐ z ∂(pathInducedStateLaw M₂.transKernel γ z₀ k.1),
        0 < (M₂.propensity k.1 z {some (γ.actions[k.1]'(γ.length_def ▸ k.2))}).toReal := fun k ↦ by
    let a := γ.actions[k.1]'(γ.length_def ▸ k.2)
    let N₂ : Set (LowerSet S × 𝒳) := {z | ¬ 0 < (M₂.propensity k.1 z {some a}).toReal}
    have hN₂ : MeasurableSet N₂ :=
      (((M₂.propensity k.1).measurable_coe (measurableSet_singleton _)).ennreal_toReal
        measurableSet_Ioi).compl
    have hpos₂ : ∀ᵐ t ∂(pathInducedTrajLaw M₁.transKernel ν₁ γ k.1),
        0 < (M₂.propensity k.1 (trajLast t) {some a}).toReal := by
      filter_upwards [propensity_trajLast_ae_eq_of_obsLaw_eq hobs γ hU hsupp
          (Nat.le_of_lt k.2) a, propensity_pos_ae_pathInducedTrajLaw M₁ γ hsupp_ae k.2]
        with _ heq hpos using ENNReal.toReal_pos (heq ▸ hpos.ne') (measure_ne_top _ _)
    have hbind : (pathInducedStateKernel M₂.transKernel γ k.1 ∘ₘ ν₁) N₂ = 0 := by
      rw [hν, ← map_trajLast_pathInducedTrajLaw M₂.transKernel ν₂ γ (Nat.le_of_lt k.2),
        ← pathInducedTrajLaw_eq_of_obsLaw_eq hobs γ hU hsupp k.1 (Nat.le_of_lt k.2),
        Measure.map_apply (measurable_trajLast (b := k.1)) hN₂]
      exact ae_iff.mp hpos₂
    rw [Measure.bind_apply hN₂ (Kernel.aemeasurable _),
      lintegral_eq_zero_iff (Kernel.measurable_coe _ hN₂)] at hbind
    filter_upwards [hbind] with _ hz₀; rwa [pathInducedStateLaw_def, ae_iff]
  filter_upwards [hsupp_ae, ae_all_iff.mpr hall] with z₀ hz₀ hk
  exact isSupportedPath_iff M₂ z₀ γ |>.mpr ⟨hz₀.1, fun b hb ↦ hk ⟨b, hb⟩⟩

/-- Pointwise observational invariance of `IsSupportedPath` on positive-mass initial atoms. -/
theorem isSupportedPath_of_obsLaw_eq_of_pos [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} {γ : AdmissiblePath I₀ J} {z₀ : LowerSet S × 𝒳}
    (hz₀ : (M₁.P.map (M₁.Z 0)) {z₀} ≠ 0) (hsupp : IsSupportedPath M₁ z₀ γ) :
    IsSupportedPath M₂ z₀ γ :=
  of_ae_restrict_singleton hz₀ (isSupportedPath_ae_of_obsLaw_eq hobs γ
    (measurableSet_singleton_state z₀) fun _ h ↦ by obtain rfl : _ = z₀ := h; exact hsupp)

private lemma lintegral_kernel_ae_eq_of_compProd_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} [IsFiniteMeasure ν]
    {η₁ η₂ : Kernel α β} [IsMarkovKernel η₁] [IsMarkovKernel η₂]
    (hcomp : ν ⊗ₘ η₁ = ν ⊗ₘ η₂) {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    (fun a ↦ ∫⁻ b, f (a, b) ∂(η₁ a)) =ᵐ[ν] fun a ↦ ∫⁻ b, f (a, b) ∂(η₂ a) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (hf.lintegral_kernel_prod_right' (κ := η₁.prodMkLeft Unit |>.comap (fun a ↦ ((), a))
      (measurable_const.prodMk measurable_id)))
    (hf.lintegral_kernel_prod_right' (κ := η₂.prodMkLeft Unit |>.comap (fun a ↦ ((), a))
      (measurable_const.prodMk measurable_id))) fun s hs _ ↦ ?_
  have h₁ := Measure.setLIntegral_compProd (μ := ν) (κ := η₁) hf hs MeasurableSet.univ
  have h₂ := Measure.setLIntegral_compProd (μ := ν) (κ := η₂) hf hs MeasurableSet.univ
  simp_rw [Measure.restrict_univ] at h₁ h₂; rw [← h₁, hcomp, h₂]

private lemma integral_kernel_ae_eq_of_compProd_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} [IsFiniteMeasure ν]
    {η₁ η₂ : Kernel α β} [IsMarkovKernel η₁] [IsMarkovKernel η₂]
    (hcomp : ν ⊗ₘ η₁ = ν ⊗ₘ η₂) {F : α × β → ℝ} (hF : Measurable F) :
    (fun a ↦ ∫ b, F (a, b) ∂(η₁ a)) =ᵐ[ν] fun a ↦ ∫ b, F (a, b) ∂(η₂ a) := by
  filter_upwards [lintegral_kernel_ae_eq_of_compProd_eq hcomp hF.eNorm,
    lintegral_kernel_ae_eq_of_compProd_eq hcomp hF.ennreal_ofReal,
    lintegral_kernel_ae_eq_of_compProd_eq hcomp
      (measurable_neg.comp hF).ennreal_ofReal] with a hna hpa hnga
  have hFa : Measurable fun b ↦ F (a, b) := hF.comp (measurable_const.prodMk measurable_id)
  by_cases hi₁ : Integrable (fun b ↦ F (a, b)) (η₁ a)
  · have hi₂ : Integrable (fun b ↦ F (a, b)) (η₂ a) :=
      ⟨hFa.aestronglyMeasurable, by rw [hasFiniteIntegral_def, ← hna]; exact hi₁.2⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi₁,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi₂, hpa]
    change _ - (∫⁻ b, ENNReal.ofReal ((Neg.neg ∘ F) (a, b)) ∂(η₁ a)).toReal = _
    rw [hnga]; rfl
  · have hi₂ : ¬ Integrable (fun b ↦ F (a, b)) (η₂ a) :=
      fun h ↦ hi₁ ⟨hFa.aestronglyMeasurable, by rw [hasFiniteIntegral_def, hna]; exact h.2⟩
    rw [integral_undef hi₁, integral_undef hi₂]

/-- **Observational invariance of `gFormulaValue` (without countability assumptions on `𝒳`):**
if `obsLaw M₁ = obsLaw M₂` and `γ` is supported in `M₁` on measurable `U`, then
`gFormulaValue M₁ γ` and `gFormulaValue M₂ γ` coincide `(M₁.P.map (M₁.Z 0)).restrict U`-a.e. -/
theorem gFormulaValue_ae_eq_of_obsLaw_eq
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ) :
    gFormulaValue M₁ γ =ᵐ[(M₁.P.map (M₁.Z 0)).restrict U] gFormulaValue M₂ γ := by
  let L := γ.length
  let ν₁ := (M₁.P.map (M₁.Z 0)).restrict U; let ν₂ := (M₂.P.map (M₂.Z 0)).restrict U
  have hν : ν₁ = ν₂ := by dsimp [ν₁, ν₂]; rw [map_Z_eq_of_obsLaw_eq hobs 0]
  let η₁ := pathInducedStateKernel M₁.transKernel γ L
  let η₂ := pathInducedStateKernel M₂.transKernel γ L
  have hcomp : ν₁ ⊗ₘ η₁ = ν₁ ⊗ₘ η₂ := by
    rw [← map_trajHeadLast_pathInducedTrajLaw M₁.transKernel ν₁ γ le_rfl,
      pathInducedTrajLaw_eq_of_obsLaw_eq hobs γ hU hsupp L le_rfl,
      map_trajHeadLast_pathInducedTrajLaw M₂.transKernel ν₂ γ le_rfl, ← hν]
  let acts : Fin L → Option S := fun k ↦ some (γ.actions[k.1]'(γ.length_def ▸ k.2))
  let g : (LowerSet S × 𝒳) × (LowerSet S × 𝒳) →
      (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) := fun p ↦ (p.2, acts, p.1)
  have hg : Measurable g := measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
  have hmap_g : (ν₁ ⊗ₘ η₁).map g = (pathInducedTrajLaw M₁.transKernel ν₁ γ L).map
      (fun t ↦ (trajLast t, trajActions t, trajHead t)) := by
    rw [← map_trajHeadLast_pathInducedTrajLaw M₁.transKernel ν₁ γ le_rfl,
      Measure.map_map hg (measurable_trajHead.prodMk measurable_trajLast)]
    refine Measure.map_congr ?_
    filter_upwards [trajActions_ae_eq_of_pathInducedTrajLaw M₁.transKernel ν₁ γ le_rfl] with _ ht
    dsimp [g, Function.comp_def, acts]; rw [ht]
  have hac_key : (ν₁ ⊗ₘ η₁).map g ≪ M₁.P.map (obsEndKey M₁ L) := by
    have hkey : (M₁.P.map (M₁.traj L)).map (fun t ↦ (trajLast t, trajActions t, trajHead t)) =
        M₁.P.map (obsEndKey M₁ L) := by
      rw [Measure.map_map (measurable_trajLast.prodMk
        (measurable_trajActions.prodMk measurable_trajHead)) (M₁.measurable_traj L)]
      refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
      change (trajLast (M₁.traj L ω), trajActions (M₁.traj L ω), trajHead (M₁.traj L ω)) =
        (M₁.Z L ω, (fun k : Fin L ↦ M₁.A k.1 ω), M₁.Z 0 ω)
      rw [M₁.trajLast_traj, M₁.trajHead_traj]
      exact Prod.ext rfl (Prod.ext (funext fun k ↦ M₁.trajActions_traj k ω) rfl)
    rw [hmap_g, ← hkey]
    exact (absolutelyContinuous_pathInducedTrajLaw M₁ γ hU hsupp le_rfl).map
      (measurable_trajLast.prodMk (measurable_trajActions.prodMk measurable_trajHead))
  have hreg_ae := hac_key.ae_eq (obsOutcomeReg_ae_eq_of_obsLaw_eq hobs L)
  have hm_neq : MeasurableSet {y | obsOutcomeReg M₁ L y ≠ obsOutcomeReg M₂ L y} :=
    (measurableSet_eq_fun (obsOutcomeReg_measurable M₁ L) (obsOutcomeReg_measurable M₂ L)).compl
  have hnull_prod : (ν₁ ⊗ₘ η₁) (g ⁻¹' {y | obsOutcomeReg M₁ L y ≠ obsOutcomeReg M₂ L y}) = 0 := by
    rw [← Measure.map_apply hg hm_neq]; exact ae_iff.mp hreg_ae
  have hslice : ∀ᵐ z₀ ∂ν₁,
      (fun zL ↦ obsOutcomeReg M₁ L (g (z₀, zL))) =ᵐ[η₁ z₀]
        fun zL ↦ obsOutcomeReg M₂ L (g (z₀, zL)) := by
    rw [Measure.compProd_apply (hg hm_neq),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hg hm_neq))] at hnull_prod
    filter_upwards [hnull_prod] with _ hz₀ using ae_iff.mpr hz₀
  filter_upwards [hslice,
    integral_kernel_ae_eq_of_compProd_eq hcomp ((obsOutcomeReg_measurable M₂ L).comp hg)]
    with _ hz₁ hz₂
  rw [gFormulaValue_def, gFormulaValue_def, pathInducedStateLaw_def, pathInducedStateLaw_def]
  exact (integral_congr_ae hz₁).trans hz₂

/-- Pointwise observational invariance of `gFormulaValue` on positive-mass initial atoms. -/
theorem gFormulaValue_eq_of_obsLaw_eq_of_pos [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳} (hobs : obsLaw M₁ = obsLaw M₂)
    {I₀ J : LowerSet S} {γ : AdmissiblePath I₀ J} {z₀ : LowerSet S × 𝒳}
    (hz₀ : (M₁.P.map (M₁.Z 0)) {z₀} ≠ 0) (hsupp : IsSupportedPath M₁ z₀ γ) :
    gFormulaValue M₁ γ z₀ = gFormulaValue M₂ γ z₀ :=
  of_ae_restrict_singleton hz₀ (gFormulaValue_ae_eq_of_obsLaw_eq hobs γ
    (measurableSet_singleton_state z₀) fun _ h ↦ by obtain rfl : _ = z₀ := h; exact hsupp)

end PrefixWeightInvariance

/-! ### Theorem 6.7: Identification of Supported Path Values via the $g$-Formula -/

section SupportedPathIdentification

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

/-- Full-trajectory $g$-formula functional integrating `trajOutcomeReg M γ.length` against
`pathInducedTrajKernel M.transKernel γ γ.length z₀`. -/
noncomputable def trajGFormulaValue (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) : ℝ :=
  ∫ t, trajOutcomeReg M γ.length t ∂(pathInducedTrajKernel M.transKernel γ γ.length z₀)

/-- Definitional unfolding of `trajGFormulaValue`. -/
lemma trajGFormulaValue_def (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) (z₀ : LowerSet S × 𝒳) :
    trajGFormulaValue M γ z₀ =
      ∫ t, trajOutcomeReg M γ.length t ∂(pathInducedTrajKernel M.transKernel γ γ.length z₀) := by
  rfl

lemma trajGFormulaValue_stronglyMeasurable (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) :
    StronglyMeasurable (trajGFormulaValue M γ) :=
  ((trajOutcomeReg_stronglyMeasurable M γ.length).comp_measurable measurable_snd
    ).integral_kernel_prod_right'

private noncomputable def condFactor {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) : β → ℝ :=
  Classical.choose (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap key inferInstance) (f := f)))

private lemma condFactor_stronglyMeasurable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) :
    StronglyMeasurable (condFactor μ key f) :=
  (Classical.choose_spec (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ)
      (m := MeasurableSpace.comap key inferInstance) (f := f)))).1

private lemma condFactor_comp_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (key : Ω → β) (f : Ω → ℝ) :
    condFactor μ key f ∘ key = μ[f | MeasurableSpace.comap key inferInstance] :=
  (Classical.choose_spec (StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (μ := μ)
      (m := MeasurableSpace.comap key inferInstance) (f := f)))).2.symm

private lemma condFactor_integrable_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} {key : Ω → β} (hk : Measurable key) (f : Ω → ℝ) :
    Integrable (condFactor μ key f) (μ.map key) := by
  refine (integrable_map_measure (condFactor_stronglyMeasurable μ key f).aestronglyMeasurable
    hk.aemeasurable).mpr ?_
  rw [condFactor_comp_eq]; exact integrable_condExp

private lemma setIntegral_condFactor_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {key : Ω → β} (hk : Measurable key)
    {f : Ω → ℝ} (hf : Integrable f μ) {W : Set β} (hW : MeasurableSet W) :
    ∫ b in W, condFactor μ key f b ∂(μ.map key) = ∫ ω in key ⁻¹' W, f ω ∂μ := by
  rw [setIntegral_map hW (condFactor_stronglyMeasurable μ key f).aestronglyMeasurable
    hk.aemeasurable]
  have hcomp := condFactor_comp_eq μ key f
  calc ∫ ω in key ⁻¹' W, condFactor μ key f (key ω) ∂μ
      = ∫ ω in key ⁻¹' W, μ[f | MeasurableSpace.comap key inferInstance] ω ∂μ := by
          simp_rw [show ∀ ω, condFactor μ key f (key ω) = _ from fun ω ↦ congrFun hcomp ω]
    _ = ∫ ω in key ⁻¹' W, f ω ∂μ := setIntegral_condExp hk.comap_le hf ⟨W, hW, rfl⟩

private lemma integral_mul_eq_condExp_mul_of_condIndepFun (M : LongitudinalCausalModel S 𝒳)
    (b : ℕ) {X₁ X₂ : M.Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hbdd₁ : ∀ ω, |X₁ ω| ≤ 1) (hi₂ : Integrable X₂ M.P)
    (hCI : X₁ ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] X₂) :
    ∫ ω, X₁ ω * X₂ ω ∂M.P =
      ∫ ω, M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] ω * X₂ ω ∂M.P := by
  have hm' : MeasurableSpace.comap (M.Z b) inferInstance ≤ M.mΩ := (M.measurable_Z b).comap_le
  have hi₁ : Integrable X₁ M.P := Integrable.of_bound hX₁.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd₁ ω)
  have hi₁₂ : Integrable (X₁ * X₂) M.P := by
    refine hi₂.mono (hX₁.mul hX₂).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.mul_apply, norm_mul]; nth_rw 1 [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg (X₂ ω)) (hbdd₁ ω)
  have hmul_ce : M.P[X₁ * X₂ | MeasurableSpace.comap (M.Z b) inferInstance] =ᵐ[M.P]
      M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] *
        M.P[X₂ | MeasurableSpace.comap (M.Z b) inferInstance] := by
    filter_upwards [ae_eq_of_ae_eq_trim
        ((condIndepFun_iff_map_prod_eq_prod_map_map (hm' := hm') hX₁ hX₂).mp hCI),
      condExp_ae_eq_integral_condExpKernel hm' hi₁₂, condExp_ae_eq_integral_condExpKernel hm' hi₁,
      condExp_ae_eq_integral_condExpKernel hm' hi₂] with ω hκ h12 h1 h2
    let κ := condExpKernel M.P (MeasurableSpace.comap (M.Z b) inferInstance) ω
    have hκ' : κ.map (fun y ↦ (X₁ y, X₂ y)) = (κ.map X₁).prod (κ.map X₂) := by
      simpa [κ, Kernel.map_apply _ (hX₁.prodMk hX₂), Kernel.prod_apply,
        Kernel.map_apply _ hX₁, Kernel.map_apply _ hX₂] using hκ
    rw [Pi.mul_apply, h12]
    change ∫ y, ((Prod.fst * Prod.snd : ℝ × ℝ → ℝ)) (X₁ y, X₂ y) ∂κ = _
    rw [← integral_map (hX₁.prodMk hX₂).aemeasurable
        (continuous_fst.mul continuous_snd).aestronglyMeasurable, hκ']
    change ∫ z : ℝ × ℝ, z.1 * z.2 ∂((κ.map X₁).prod (κ.map X₂)) = _
    rw [integral_prod_mul (fun u : ℝ ↦ u) (fun v : ℝ ↦ v),
      integral_map hX₁.aemeasurable continuous_id'.aestronglyMeasurable,
      integral_map hX₂.aemeasurable continuous_id'.aestronglyMeasurable, ← h1, ← h2]
  have hi_ce₁_X₂ :
      Integrable (M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] * X₂) M.P := by
    refine hi₂.mono ((stronglyMeasurable_condExp.mono hm').aestronglyMeasurable.mul hi₂.1) ?_
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hbdd₁)] with ω hω
    rw [Pi.mul_apply, norm_mul]; nth_rw 1 [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg (X₂ ω)) hω
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := MeasurableSpace.comap (M.Z b) inferInstance) stronglyMeasurable_condExp hi_ce₁_X₂ hi₂
  calc ∫ ω, X₁ ω * X₂ ω ∂M.P
      = ∫ ω, M.P[X₁ * X₂ | MeasurableSpace.comap (M.Z b) inferInstance] ω ∂M.P :=
          (integral_condExp hm').symm
    _ = ∫ ω, (M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] *
          M.P[X₂ | MeasurableSpace.comap (M.Z b) inferInstance]) ω ∂M.P :=
          integral_congr_ae hmul_ce
    _ = ∫ ω, M.P[M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] * X₂ |
          MeasurableSpace.comap (M.Z b) inferInstance] ω ∂M.P := integral_congr_ae hpull.symm
    _ = ∫ ω, M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] ω * X₂ ω ∂M.P :=
          integral_condExp hm'

private lemma condExp_indicator_action_ae_eq (M : LongitudinalCausalModel S 𝒳) (b : ℕ) (a : S) :
    let X₁ : M.Ω → ℝ := fun ω ↦ ({some a} : Set (Option S)).indicator (fun _ ↦ (1 : ℝ)) (M.A b ω)
    M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] =ᵐ[M.P]
      fun ω ↦ (M.propensity b (M.Z b ω) {some a}).toReal := by
  intro X₁
  let π_r : LowerSet S × 𝒳 → ℝ := fun z ↦ (M.propensity b z {some a}).toReal
  have hm_π : Measurable π_r :=
    ((M.propensity b).measurable_coe (measurableSet_singleton _)).ennreal_toReal
  have hi_π : Integrable (π_r ∘ M.Z b) M.P := by
    refine Integrable.of_bound (hm_π.comp (M.measurable_Z b)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq (M.measurable_Z b).comap_le
    ((integrable_indicator_iff ((M.measurable_A b) (measurableSet_singleton _))).mpr
      integrableOn_const)
    (fun _ _ _ ↦ hi_π.integrableOn) (fun s hs _ ↦ ?_)
    (hm_π.stronglyMeasurable.comp_measurable (comap_measurable (M.Z b))).aestronglyMeasurable).symm
  rcases hs with ⟨B, hB, rfl⟩
  have hL : ∫ ω in M.Z b ⁻¹' B, (π_r ∘ M.Z b) ω ∂M.P =
      (∫⁻ z in B, M.propensity b z {some a} ∂(M.P.map (M.Z b))).toReal := by
    dsimp only [Function.comp_apply]
    rw [← setIntegral_map hB hm_π.stronglyMeasurable.aestronglyMeasurable
      (M.measurable_Z b).aemeasurable]
    exact integral_toReal
      (((M.propensity b).measurable_coe (measurableSet_singleton _)).aemeasurable.restrict)
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  have hind : X₁ = (M.A b ⁻¹' {some a}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : M.A b ω = some a <;> simp [X₁, h]
  have hR : ∫ ω in M.Z b ⁻¹' B, (M.A b ⁻¹' {some a}).indicator (fun _ ↦ (1 : ℝ)) ω ∂M.P =
      (∫⁻ z in B, M.propensity b z {some a} ∂(M.P.map (M.Z b))).toReal := by
    rw [setIntegral_indicator ((M.measurable_A b) (measurableSet_singleton _)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      show M.Z b ⁻¹' B ∩ M.A b ⁻¹' {some a} =
        (fun ω ↦ (M.Z b ω, M.A b ω)) ⁻¹' (B ×ˢ {some a}) from rfl,
      ← Measure.map_apply ((M.measurable_Z b).prodMk (M.measurable_A b))
        (hB.prod (measurableSet_singleton _)), M.propensity_pair_disintegration b,
      Measure.compProd_apply_prod hB (measurableSet_singleton _)]
  rw [hL, ← hind]; exact hR.symm

private lemma compProd_restrict_univ_singleton' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {y : β} (hy : MeasurableSet ({y} : Set β)) :
    (μ ⊗ₘ κ).restrict (Set.univ ×ˢ {y}) =
      (μ.withDensity (fun x ↦ κ x {y})).map (fun x ↦ (x, y)) := by
  ext W hW
  have hmp : Measurable fun x : α ↦ (x, y) := measurable_id.prodMk measurable_const
  rw [Measure.restrict_apply hW, Measure.compProd_apply (hW.inter (MeasurableSet.univ.prod hy)),
    Measure.map_apply hmp hW, withDensity_apply _ (hmp hW), ← lintegral_indicator (hmp hW)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxy : (x, y) ∈ W
  · have hsec : Prod.mk x ⁻¹' (W ∩ Set.univ ×ˢ {y}) = {y} := by ext b; simp [hxy, eq_comm]
    simp [hxy, hsec]
  · have hsec : Prod.mk x ⁻¹' (W ∩ Set.univ ×ˢ {y}) = ∅ := by ext b; simp [hxy]
    simp [hxy, hsec]

private lemma obs_step_disintegration_some (M : LongitudinalCausalModel S 𝒳) (b : ℕ) (a : S)
    {W : Set (Traj S 𝒳 b)} (hW : MeasurableSet W) :
    let ρ := ((M.P.map (M.traj b)).withDensity
      (fun t ↦ M.propensity b (trajLast t) {some a})).restrict W
    (M.P.map (M.traj (b + 1))).restrict ((W ×ˢ {some a}) ×ˢ Set.univ) =
      (ρ.map (fun t ↦ (t, some a))) ⊗ₘ
        ((sliceActionKernel (M.transKernel b) a).comap
          (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1)
          (measurable_trajLast.comp measurable_fst)) := by
  intro ρ
  have ha_m : MeasurableSet ({some a} : Set (Option S)) := measurableSet_singleton _
  have h_tA : (M.P.map (fun ω ↦ (M.traj b ω, M.A b ω))).restrict (W ×ˢ {some a}) =
      ρ.map (fun t ↦ (t, some a)) := by
    have hdis : M.P.map (fun ω ↦ (M.traj b ω, M.A b ω)) =
        M.P.map (M.traj b) ⊗ₘ (M.propensity b).comap trajLast measurable_trajLast :=
      M.propensity_disintegration b
    rw [show W ×ˢ ({some a} : Set (Option S)) = (Set.univ ×ˢ {some a}) ∩ (W ×ˢ Set.univ) by
        ext p; simp [and_comm],
      ← Measure.restrict_restrict (MeasurableSet.univ.prod ha_m), hdis,
      ← Measure.compProd_restrict_left _ _ hW, compProd_restrict_univ_singleton' _ _ ha_m]
    have hcomap : (fun t : Traj S 𝒳 b ↦
        ((M.propensity b).comap (trajLast (b := b)) measurable_trajLast) t {some a}) =
        fun t ↦ M.propensity b (trajLast t) {some a} := by ext t; rw [Kernel.comap_apply]
    rw [hcomap, ← restrict_withDensity hW]
  have htr : M.P.map (M.traj (b + 1)) =
      M.P.map (fun ω ↦ (M.traj b ω, M.A b ω)) ⊗ₘ
        (stepKernel (M.transKernel b) (M.idleKernel b)).comap
          (Prod.map trajLast id) (measurable_trajLast.prodMap measurable_id) :=
    M.trans_disintegration b
  rw [htr, ← Measure.compProd_restrict_left _ _ (hW.prod ha_m), h_tA]
  refine Measure.compProd_congr ?_
  have hmp : Measurable fun t : Traj S 𝒳 b ↦ (t, some a) := measurable_id.prodMk measurable_const
  have hnull : (ρ.map (fun t ↦ (t, some a))) (Set.univ ×ˢ {some a})ᶜ = 0 := by
    rw [Measure.map_apply hmp (MeasurableSet.univ.prod ha_m).compl]; simp
  filter_upwards [ae_iff.mpr hnull] with p hp
  rcases p with ⟨t, oa⟩; obtain rfl : oa = some a := hp.2; rfl

private lemma condFactor_step_ae_eq (M : LongitudinalCausalModel S 𝒳) (b : ℕ) (a : S)
    {Y : M.Ω → ℝ} (hY : Measurable Y) (hiY : Integrable Y M.P)
    (hCI : M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, Y ω))) :
    let ρ := (M.P.map (M.traj b)).withDensity (fun t ↦ M.propensity b (trajLast t) {some a})
    (∀ᵐ t ∂ρ, Integrable (fun z' ↦ condFactor M.P (M.traj (b + 1)) Y ((t, some a), z'))
      (M.transKernel b (trajLast t, a))) ∧
    condFactor M.P (M.traj b) Y =ᵐ[ρ]
      fun t ↦ ∫ z', condFactor M.P (M.traj (b + 1)) Y ((t, some a), z')
        ∂(M.transKernel b (trajLast t, a)) := by
  intro ρ
  let q_b := condFactor M.P (M.traj b) Y
  let q_s := condFactor M.P (M.traj (b + 1)) Y
  let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S := fun t ↦ (t, some a)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  let κ_a : Kernel (Traj S 𝒳 b × Option S) (LowerSet S × 𝒳) :=
    (sliceActionKernel (M.transKernel b) a).comap
      (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1) (measurable_trajLast.comp measurable_fst)
  have hρ_le : ρ ≤ M.P.map (M.traj b) := Measure.le_intro fun s hs _ ↦ by
    rw [withDensity_apply _ hs]
    exact (setLIntegral_mono (measurable_const (a := (1 : ℝ≥0∞)))
      fun _ _ ↦ prob_le_one).trans (by rw [setLIntegral_one])
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hρ_le
  have : IsFiniteMeasure (ρ.map f) := Measure.isFiniteMeasure_map _ _
  have hobs_univ := obs_step_disintegration_some M b a MeasurableSet.univ
  simp only [Measure.restrict_univ] at hobs_univ
  have hi_compProd : Integrable q_s ((ρ.map f) ⊗ₘ κ_a) :=
    hobs_univ ▸ (condFactor_integrable_map (M.measurable_traj (b + 1)) Y).restrict
  have hiff := (Measure.integrable_compProd_iff hi_compProd.1).mp hi_compProd
  have hae_slice : ∀ᵐ t ∂ρ,
      Integrable (fun z' ↦ q_s ((t, some a), z')) (M.transKernel b (trajLast t, a)) := by
    have hm_int : MeasurableSet {p : Traj S 𝒳 b × Option S |
        Integrable (fun z' ↦ q_s (p, z')) (κ_a p)} := by
      rw [show {p : Traj S 𝒳 b × Option S | Integrable (fun z' ↦ q_s (p, z')) (κ_a p)} =
          {p | ∫⁻ z', ‖q_s (p, z')‖ₑ ∂(κ_a p) < ⊤} by
        ext p; exact ⟨fun hi ↦ hi.2, fun hlt ↦
          ⟨((condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y).comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hlt⟩⟩]
      exact ((condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y).measurable.eNorm
        |>.lintegral_kernel_prod_right' (κ := κ_a.prodMkLeft Unit |>.comap (fun p ↦ ((), p))
          (measurable_const.prodMk measurable_id))) measurableSet_Iio
    filter_upwards [(ae_map_iff hf.aemeasurable hm_int).mp hiff.1] with _ ht
    simpa [κ_a, f, sliceActionKernel_apply] using ht
  let ψ : Traj S 𝒳 b → ℝ :=
    fun t ↦ ∫ z', q_s ((t, some a), z') ∂(M.transKernel b (trajLast t, a))
  have hsm_ψ : StronglyMeasurable ψ :=
    ((condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y).comp_measurable
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).integral_kernel_prod_right'
      (κ := (sliceActionKernel (M.transKernel b) a).comap trajLast measurable_trajLast)
  have hi_ψ : Integrable ψ ρ :=
    ((integrable_map_measure ((condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y
      ).norm.integral_kernel_prod_right' (κ := κ_a)).aestronglyMeasurable hf.aemeasurable).mp
      hiff.2).mono' hsm_ψ.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  refine ⟨hae_slice, Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((condFactor_integrable_map (M.measurable_traj b) Y).mono_measure hρ_le) hi_ψ fun W hW _ ↦ ?_⟩
  have hm_π : Measurable fun t : Traj S 𝒳 b ↦ M.propensity b (trajLast t) {some a} :=
    ((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast
  have hRHS : ∫ t in W, ψ t ∂ρ =
      ∫ ω in {ω | M.traj b ω ∈ W ∧ M.A b ω = some a}, Y ω ∂M.P := by
    have hobs_W := obs_step_disintegration_some M b a hW
    have hi_W : Integrable q_s (((ρ.restrict W).map f) ⊗ₘ κ_a) :=
      hobs_W ▸ (condFactor_integrable_map (M.measurable_traj (b + 1)) Y).restrict
    have h1 : ∫ s in (W ×ˢ {some a}) ×ˢ Set.univ, q_s s ∂(M.P.map (M.traj (b + 1))) =
        ∫ t in W, ψ t ∂ρ := by
      rw [hobs_W, Measure.integral_compProd hi_W, integral_map hf.aemeasurable
        ((condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y
          ).integral_kernel_prod_right' (κ := κ_a)).aestronglyMeasurable]; rfl
    rw [← h1, setIntegral_condFactor_eq (M.measurable_traj (b + 1)) hiY
      ((hW.prod (measurableSet_singleton _)).prod MeasurableSet.univ)]
    congr 2; ext ω
    change ((M.traj b ω, M.A b ω), M.Z (b + 1) ω) ∈ (W ×ˢ {some a}) ×ˢ Set.univ ↔ _; simp
  have hLHS : ∫ t in W, q_b t ∂ρ =
      ∫ ω in M.traj b ⁻¹' W, (M.propensity b (M.Z b ω) {some a}).toReal * Y ω ∂M.P := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm_π
      (ae_of_all _ fun _ ↦ measure_lt_top _ _) q_b hW]
    simp_rw [smul_eq_mul]
    let π_t : Traj S 𝒳 b → ℝ := fun t ↦ (M.propensity b (trajLast t) {some a}).toReal
    have hm_πt : Measurable π_t := hm_π.ennreal_toReal
    change ∫ t in W, (π_t * q_b) t ∂(M.P.map (M.traj b)) = _
    rw [setIntegral_map hW (hm_πt.stronglyMeasurable.mul
      (condFactor_stronglyMeasurable M.P (M.traj b) Y)).aestronglyMeasurable
      (M.measurable_traj b).aemeasurable]
    have hcomp := condFactor_comp_eq M.P (M.traj b) Y
    have hi_πY : Integrable ((π_t ∘ M.traj b) * Y) M.P := by
      refine hiY.mono ((hm_πt.comp (M.measurable_traj b)).mul hY).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, norm_mul]; nth_rw 1 [Real.norm_eq_abs]
      rw [Function.comp_apply, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg (Y ω))
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hm_πt.stronglyMeasurable.comp_measurable (comap_measurable (M.traj b))) hi_πY hiY
    calc ∫ ω in M.traj b ⁻¹' W, (π_t * q_b) (M.traj b ω) ∂M.P
        = ∫ ω in M.traj b ⁻¹' W, ((π_t ∘ M.traj b) *
            M.P[Y | MeasurableSpace.comap (M.traj b) inferInstance]) ω ∂M.P := by
            simp_rw [Pi.mul_apply, Function.comp_apply,
              show ∀ ω, q_b (M.traj b ω) = _ from fun ω ↦ congrFun hcomp ω]
      _ = ∫ ω in M.traj b ⁻¹' W,
            M.P[(π_t ∘ M.traj b) * Y | MeasurableSpace.comap (M.traj b) inferInstance] ω ∂M.P :=
            setIntegral_congr_ae ((M.measurable_traj b) hW) (by
              filter_upwards [hpull] with _ hω _; exact hω.symm)
      _ = ∫ ω in M.traj b ⁻¹' W, (M.propensity b (M.Z b ω) {some a}).toReal * Y ω ∂M.P := by
            rw [setIntegral_condExp (M.measurable_traj b).comap_le hi_πY ⟨W, hW, rfl⟩]
            exact setIntegral_congr_fun ((M.measurable_traj b) hW) fun _ _ ↦ by simp [π_t]
  rw [hLHS, hRHS]
  let X₁ : M.Ω → ℝ := fun ω ↦ ({some a} : Set (Option S)).indicator (fun _ ↦ (1 : ℝ)) (M.A b ω)
  let X₂ : M.Ω → ℝ := fun ω ↦ W.indicator (fun _ ↦ (1 : ℝ)) (M.traj b ω) * Y ω
  have hX₁ : Measurable X₁ :=
    (measurable_const.indicator (measurableSet_singleton _)).comp (M.measurable_A b)
  have hX₂ : Measurable X₂ :=
    ((measurable_const.indicator hW).comp (M.measurable_traj b)).mul hY
  have hi₂ : Integrable X₂ M.P := by
    rw [show X₂ = (M.traj b ⁻¹' W).indicator Y by
      ext ω; by_cases h : M.traj b ω ∈ W <;> simp [X₂, h]]
    exact hiY.indicator ((M.measurable_traj b) hW)
  have hbdd₁ : ∀ ω, |X₁ ω| ≤ 1 := fun ω ↦ by
    change |({some a} : Set (Option S)).indicator (fun _ ↦ (1 : ℝ)) (M.A b ω)| ≤ 1
    by_cases h : M.A b ω = some a
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]; norm_num
  have hmul := integral_mul_eq_condExp_mul_of_condIndepFun M b hX₁ hX₂ hbdd₁ hi₂
    (hCI.comp (measurable_const.indicator (measurableSet_singleton _))
      (((measurable_const.indicator hW).comp measurable_fst).mul measurable_snd))
  have h₁ : ∫ ω, M.P[X₁ | MeasurableSpace.comap (M.Z b) inferInstance] ω * X₂ ω ∂M.P =
      ∫ ω in M.traj b ⁻¹' W, (M.propensity b (M.Z b ω) {some a}).toReal * Y ω ∂M.P := by
    rw [← integral_indicator ((M.measurable_traj b) hW)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_indicator_action_ae_eq M b a] with ω hω
    rw [hω]; by_cases h : M.traj b ω ∈ W <;> simp [X₂, h]
  have h₂ : ∫ ω, X₁ ω * X₂ ω ∂M.P =
      ∫ ω in {ω | M.traj b ω ∈ W ∧ M.A b ω = some a}, Y ω ∂M.P := by
    have hm_inter : MeasurableSet {ω | M.traj b ω ∈ W ∧ M.A b ω = some a} :=
      ((M.measurable_traj b) hW).inter ((M.measurable_A b) (measurableSet_singleton (some a)))
    rw [← integral_indicator hm_inter]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h1 : M.traj b ω ∈ W <;> by_cases h2 : M.A b ω = some a <;> simp [X₁, X₂, h1, h2]
  linarith

private lemma absolutelyContinuous_withDensity_propensity (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    {b : ℕ} (hb : b < γ.length) :
    pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b ≪
      (M.P.map (M.traj b)).withDensity
        (fun t ↦ M.propensity b (trajLast t) {some (γ.actions[b]'(γ.length_def ▸ hb))}) := by
  let a := γ.actions[b]'(γ.length_def ▸ hb)
  let π : Traj S 𝒳 b → ℝ≥0∞ := fun t ↦ M.propensity b (trajLast t) {some a}
  have hm_π : Measurable π :=
    ((M.propensity b).measurable_coe (measurableSet_singleton _)).comp measurable_trajLast
  have hpos_μ := propensity_pos_ae_pathInducedTrajLaw M γ
    ((ae_restrict_iff' hU).mpr (ae_of_all (M.P.map (M.Z 0)) hsupp)) hb
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
  rw [withDensity_apply _ hE, lintegral_eq_zero_iff hm_π] at h0
  have hae_E : ∀ᵐ t ∂(M.P.map (M.traj b)), t ∈ E → π t = 0 := (ae_restrict_iff' hE).mp h0
  have hP_pos : (M.P.map (M.traj b)) (E ∩ {t | 0 < π t}) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_E)
    intro himp
    exact ht.2.ne' (himp ht.1)
  refine measure_mono_null (fun t htE ↦ by
      by_cases ht : 0 < π t
      · exact Or.inl ⟨htE, ht⟩
      · exact Or.inr ht)
    (measure_union_null ((absolutelyContinuous_pathInducedTrajLaw M γ hU hsupp
      (Nat.le_of_lt hb)) hP_pos) (ae_iff.mp hpos_μ))

private lemma condFactor_nonneg_ae (M : LongitudinalCausalModel S 𝒳) (b : ℕ)
    {Y : M.Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) :
    ∀ᵐ t ∂(M.P.map (M.traj b)), 0 ≤ condFactor M.P (M.traj b) Y t := by
  have hnn : 0 ≤ᵐ[M.P] M.P[Y | MeasurableSpace.comap (M.traj b) inferInstance] :=
    condExp_nonneg (ae_of_all _ hY0)
  rw [← condFactor_comp_eq] at hnn
  exact (ae_map_iff (M.measurable_traj b).aemeasurable
    ((condFactor_stronglyMeasurable M.P (M.traj b) Y).measurable measurableSet_Ici)).mpr hnn

private lemma integrable_and_integral_condFactor_of_nonneg (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    {Y : M.Ω → ℝ} (hY : Measurable Y) (hiY : Integrable Y M.P) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, Y ω))) :
    ∀ (b : ℕ), b ≤ γ.length →
      let μ_b := pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b
      Integrable (condFactor M.P (M.traj b) Y) μ_b ∧
        ∫ t, condFactor M.P (M.traj b) Y t ∂μ_b =
          ∫ z₀ in U, condFactor M.P (M.Z 0) Y z₀ ∂(M.P.map (M.Z 0))
  | 0, _ => by
      rw [pathInducedTrajLaw_zero]
      exact ⟨(condFactor_integrable_map (M.measurable_Z 0) Y).restrict, rfl⟩
  | b + 1, hb => by
      have hb_lt : b < γ.length := Nat.lt_of_succ_le hb
      have hb_le : b ≤ γ.length := Nat.le_of_lt hb_lt
      let ν₀ := (M.P.map (M.Z 0)).restrict U
      let μ_b := pathInducedTrajLaw M.transKernel ν₀ γ b
      let μ_s := pathInducedTrajLaw M.transKernel ν₀ γ (b + 1)
      let a := γ.actions[b]'(γ.length_def ▸ hb_lt)
      let q_b := condFactor M.P (M.traj b) Y
      let q_s := condFactor M.P (M.traj (b + 1)) Y
      obtain ⟨hi_b, hint_b⟩ :=
        integrable_and_integral_condFactor_of_nonneg M γ hU hsupp hY hiY hY0 hCI b hb_le
      have hac_ρ := absolutelyContinuous_withDensity_propensity M γ hU hsupp hb_lt
      obtain ⟨hslice_ρ, hstep_ρ⟩ := condFactor_step_ae_eq M b a hY hiY (hCI b)
      have hslice_μ := hac_ρ.ae_le hslice_ρ
      have hstep_μ := hac_ρ.ae_eq hstep_ρ
      have hnn_b : 0 ≤ᵐ[μ_b] q_b :=
        (absolutelyContinuous_pathInducedTrajLaw M γ hU hsupp hb_le).ae_le
          (condFactor_nonneg_ae M b hY0)
      have hnn_s : 0 ≤ᵐ[μ_s] q_s :=
        (absolutelyContinuous_pathInducedTrajLaw M γ hU hsupp hb).ae_le
          (condFactor_nonneg_ae M (b + 1) hY0)
      let f : Traj S 𝒳 b → Traj S 𝒳 b × Option S := fun t ↦ (t, some a)
      have hf : Measurable f := fun _ hs ↦ (measurable_id.prodMk measurable_const) hs
      let κ_a : Kernel (Traj S 𝒳 b × Option S) (LowerSet S × 𝒳) :=
        (sliceActionKernel (M.transKernel b) a).comap
          (fun p : Traj S 𝒳 b × Option S ↦ trajLast p.1) (measurable_trajLast.comp measurable_fst)
      have : IsFiniteMeasure (μ_b.map f) := Measure.isFiniteMeasure_map _ _
      have hcomp_eq : μ_s = (μ_b.map f) ⊗ₘ κ_a :=
        pathInducedTrajLaw_succ_of_lt M.transKernel ν₀ γ hb_lt
      have hm_qs : Measurable q_s :=
        (condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y).measurable
      have hnn_slice : ∀ᵐ t ∂μ_b,
          0 ≤ᵐ[M.transKernel b (trajLast t, a)] fun z' ↦ q_s ((t, some a), z') := by
        have hm_neg : MeasurableSet {s : Traj S 𝒳 (b + 1) | ¬ 0 ≤ q_s s} :=
          (hm_qs (measurableSet_Ici (a := (0 : ℝ)))).compl
        have h0 : μ_s {s | ¬ 0 ≤ q_s s} = 0 := ae_iff.mp hnn_s
        have hm_k : Measurable fun p ↦ κ_a p (Prod.mk p ⁻¹' {s | ¬ 0 ≤ q_s s}) :=
          Kernel.measurable_kernel_prodMk_left hm_neg
        have hm_kf : Measurable fun t ↦ κ_a (f t) (Prod.mk (f t) ⁻¹' {s | ¬ 0 ≤ q_s s}) :=
          hm_k.comp hf
        rw [hcomp_eq, Measure.compProd_apply hm_neg, lintegral_map hm_k hf,
          lintegral_eq_zero_iff hm_kf] at h0
        filter_upwards [h0] with _ ht
        rw [Filter.EventuallyLE, ae_iff]; simpa [κ_a, f, sliceActionKernel_apply] using ht
      have hlint : ∫⁻ s, ENNReal.ofReal (q_s s) ∂μ_s = ∫⁻ t, ENNReal.ofReal (q_b t) ∂μ_b := by
        have hm_int : Measurable fun p : Traj S 𝒳 b × Option S ↦
            ∫⁻ z', ENNReal.ofReal (q_s (p, z')) ∂(κ_a p) :=
          hm_qs.ennreal_ofReal.lintegral_kernel_prod_right'
            (κ := κ_a.prodMkLeft Unit |>.comap (fun p ↦ ((), p))
              (measurable_const.prodMk measurable_id))
        rw [hcomp_eq, Measure.lintegral_compProd hm_qs.ennreal_ofReal, lintegral_map hm_int hf]
        refine lintegral_congr_ae ?_
        filter_upwards [hslice_μ, hnn_slice, hstep_μ] with t hit hnnt hstept
        change ∫⁻ z', ENNReal.ofReal (q_s ((t, some a), z'))
          ∂(M.transKernel b (trajLast t, a)) = ENNReal.ofReal (q_b t)
        rw [← ofReal_integral_eq_lintegral_ofReal hit hnnt]
        exact congrArg ENNReal.ofReal hstept.symm
      have hi_s : Integrable q_s μ_s := by
        refine ⟨hm_qs.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def, lintegral_congr_ae (by
            filter_upwards [hnn_s] with _ hs using Real.eNorm_eq_ofReal hs),
          hlint, ← ofReal_integral_eq_lintegral_ofReal hi_b hnn_b]
        exact ENNReal.ofReal_lt_top
      have hint_s : ∫ s, q_s s ∂μ_s = ∫ t, q_b t ∂μ_b := by
        rw [hcomp_eq, Measure.integral_compProd (hcomp_eq ▸ hi_s),
          integral_map hf.aemeasurable (condFactor_stronglyMeasurable M.P (M.traj (b + 1)) Y
            ).integral_kernel_prod_right'.aestronglyMeasurable]
        exact (integral_congr_ae hstep_μ).symm
      exact ⟨hi_s, hint_s.trans hint_b⟩

private lemma trajPotReg_integrable_and_integral (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω)))
    {b : ℕ} (hb : b ≤ γ.length) :
    let μ_b := pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b
    Integrable (M.trajPotReg γ b) μ_b ∧
      ∫ z₀ in U, M.QValue γ z₀ ∂(M.P.map (M.Z 0)) = ∫ t, M.trajPotReg γ b t ∂μ_b := by
  let Rpos : M.Ω → ℝ := fun ω ↦ max (M.R_pot γ ω) 0
  let Rneg : M.Ω → ℝ := fun ω ↦ max (-M.R_pot γ ω) 0
  have hi_pos : Integrable Rpos M.P := (M.integrable_R_pot γ).pos_part
  have hi_neg : Integrable Rneg M.P := (M.integrable_R_pot γ).neg.pos_part
  obtain ⟨hi_b_pos, heq_pos⟩ := integrable_and_integral_condFactor_of_nonneg M γ hU hsupp
    (Y := Rpos) ((M.measurable_R_pot γ).max measurable_const) hi_pos (fun _ ↦ le_max_right _ _)
    (fun r ↦ (hCI r).comp measurable_id
      (measurable_fst.prodMk (measurable_snd.max measurable_const))) b hb
  obtain ⟨hi_b_neg, heq_neg⟩ := integrable_and_integral_condFactor_of_nonneg M γ hU hsupp
    (Y := Rneg) ((M.measurable_R_pot γ).neg.max measurable_const) hi_neg (fun _ ↦ le_max_right _ _)
    (fun r ↦ (hCI r).comp measurable_id
      (measurable_fst.prodMk (measurable_snd.neg.max measurable_const))) b hb
  have hdecomp : M.R_pot γ = Rpos - Rneg := by
    ext ω; exact (max_zero_sub_eq_self (M.R_pot γ ω)).symm
  have hae_b : M.trajPotReg γ b =ᵐ[pathInducedTrajLaw M.transKernel
      ((M.P.map (M.Z 0)).restrict U) γ b]
      condFactor M.P (M.traj b) Rpos - condFactor M.P (M.traj b) Rneg := by
    have hce_sub : M.trajPotReg γ b ∘ M.traj b =ᵐ[M.P]
        (condFactor M.P (M.traj b) Rpos - condFactor M.P (M.traj b) Rneg) ∘ M.traj b := by
      rw [M.trajPotReg_comp_eq_condExp γ b, hdecomp]
      filter_upwards [condExp_sub hi_pos hi_neg
        (MeasurableSpace.comap (M.traj b) inferInstance)] with _ hω
      rw [hω, Pi.sub_apply, Function.comp_apply, Pi.sub_apply,
        ← Function.comp_apply (f := condFactor M.P (M.traj b) Rpos),
        ← Function.comp_apply (f := condFactor M.P (M.traj b) Rneg),
        condFactor_comp_eq, condFactor_comp_eq]
    have hm_eq := measurableSet_eq_fun (M.trajPotReg_measurable γ b)
      ((condFactor_stronglyMeasurable M.P (M.traj b) Rpos).measurable.sub
        (condFactor_stronglyMeasurable M.P (M.traj b) Rneg).measurable)
    exact (absolutelyContinuous_pathInducedTrajLaw M γ hU hsupp hb).ae_eq
      ((ae_map_iff (M.measurable_traj b).aemeasurable hm_eq).mpr hce_sub)
  refine ⟨(hi_b_pos.sub hi_b_neg).congr hae_b.symm, ?_⟩
  rw [integral_congr_ae hae_b]; simp_rw [Pi.sub_apply]
  rw [integral_sub hi_b_pos hi_b_neg, heq_pos, heq_neg,
    setIntegral_condFactor_eq (M.measurable_Z 0) hi_pos hU,
    setIntegral_condFactor_eq (M.measurable_Z 0) hi_neg hU,
    ← integral_sub hi_pos.integrableOn hi_neg.integrableOn, M.setIntegral_QValue_eq γ hU, hdecomp]
  rfl

/-- Under sequential trajectory ignorability and path support on `U`, `M.trajPotReg γ b` is
integrable with respect to `pathInducedTrajLaw` at every stage `b ≤ γ.length`. -/
theorem integrable_trajPotReg_pathInducedTrajLaw (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω)))
    {b : ℕ} (hb : b ≤ γ.length) :
    Integrable (M.trajPotReg γ b)
      (pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b) :=
  (trajPotReg_integrable_and_integral M γ hU hsupp hCI hb).1

/-- Backward-induction integral identity (`\label{eq:gformula-backward}`): for any supported set
`U` and stage `b ≤ γ.length`, the integral of `M.QValue γ` on `U` equals the integral of
`M.trajPotReg γ b` against `pathInducedTrajLaw`. -/
theorem setIntegral_QValue_eq_integral_trajPotReg (M : LongitudinalCausalModel S 𝒳)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J) {U : Set (LowerSet S × 𝒳)}
    (hU : MeasurableSet U) (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω)))
    {b : ℕ} (hb : b ≤ γ.length) :
    ∫ z₀ in U, M.QValue γ z₀ ∂(M.P.map (M.Z 0)) =
      ∫ t, M.trajPotReg γ b t
        ∂(pathInducedTrajLaw M.transKernel ((M.P.map (M.Z 0)).restrict U) γ b) :=
  (trajPotReg_integrable_and_integral M γ hU hsupp hCI hb).2

private lemma trajPotReg_ae_eq_trajOutcomeReg (M : LongitudinalCausalModel S 𝒳)
    (hC1 : IsConsistent M) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ) :
    M.trajPotReg γ γ.length =ᵐ[pathInducedTrajLaw M.transKernel
      ((M.P.map (M.Z 0)).restrict U) γ γ.length] trajOutcomeReg M γ.length := by
  let L := γ.length
  let T := pathPrefixTrajSet γ U L le_rfl
  have hT := measurableSet_pathPrefixTrajSet γ hU L le_rfl
  have hrestr : M.trajPotReg γ L =ᵐ[(M.P.map (M.traj L)).restrict T] trajOutcomeReg M L := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (M.trajPotReg_integrable_map γ L).restrict
      (trajOutcomeReg_integrable_map M L).restrict fun W hW _ ↦ ?_
    rw [Measure.restrict_restrict hW, M.setIntegral_trajPotReg_eq γ L (hW.inter hT),
      setIntegral_trajOutcomeReg_eq M L (hW.inter hT)]
    refine setIntegral_congr_fun ((M.measurable_traj L) (hW.inter hT)) fun ω hω ↦ ?_
    have hmem : M.Z 0 ω ∈ U ∧
        ∀ k : Fin L, M.A k.1 ω = some (γ.actions[k.1]'(γ.length_def ▸ k.2)) := by
      have hωT : ω ∈ M.traj L ⁻¹' pathPrefixTrajSet γ U L le_rfl := hω.2
      rwa [← pathPrefixEvent_eq_preimage] at hωT
    exact (isConsistent_iff M |>.mp hC1 γ ω (hsupp _ hmem.1).1 hmem.2).symm
  have hmap : (M.P.map (M.traj L)).restrict T =
      (M.P.restrict (pathPrefixEvent M γ U L le_rfl)).map (M.traj L) := by
    rw [pathPrefixEvent_eq_preimage, Measure.restrict_map (M.measurable_traj L) hT]
  exact (hmap ▸ absolutelyContinuous_pathInducedTrajLaw_restrict M γ hU hsupp le_rfl).ae_eq hrestr

/-- Full-trajectory $g$-formula identification under **C1** and trajectory sequential
ignorability alone (without reduced-state outcome sufficiency). -/
theorem trajGFormula_ae (M : LongitudinalCausalModel S 𝒳) (hC1 : IsConsistent M)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω)))
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ) :
    M.QValue γ =ᵐ[(M.P.map (M.Z 0)).restrict U] trajGFormulaValue M γ := by
  let L := γ.length
  let ν₀ := (M.P.map (M.Z 0)).restrict U
  let κ := pathInducedTrajKernel M.transKernel γ L
  have hi_out : Integrable (trajOutcomeReg M L) (κ ∘ₘ ν₀) :=
    (integrable_trajPotReg_pathInducedTrajLaw M γ hU hsupp hCI le_rfl).congr
      (trajPotReg_ae_eq_trajOutcomeReg M hC1 γ hU hsupp)
  have hi_trajG : Integrable (trajGFormulaValue M γ) ν₀ :=
    (Measure.integrable_integral_norm_of_integrable_comp hi_out).mono'
      (trajGFormulaValue_stronglyMeasurable M γ).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (M.QValue_integrable_map γ).restrict hi_trajG fun V hV _ ↦ ?_
  have hUV : MeasurableSet (V ∩ U) := hV.inter hU
  have hsupp_UV : ∀ z₀ ∈ V ∩ U, IsSupportedPath M z₀ γ := fun z₀ hz₀ ↦ hsupp z₀ hz₀.2
  change ∫ z₀, M.QValue γ z₀ ∂(ν₀.restrict V) = ∫ z₀, trajGFormulaValue M γ z₀ ∂(ν₀.restrict V)
  rw [Measure.restrict_restrict hV]
  let ν' := (M.P.map (M.Z 0)).restrict (V ∩ U)
  have hi_out' : Integrable (trajOutcomeReg M L) (κ ∘ₘ ν') :=
    (integrable_trajPotReg_pathInducedTrajLaw M γ hUV hsupp_UV hCI le_rfl).congr
      (trajPotReg_ae_eq_trajOutcomeReg M hC1 γ hUV hsupp_UV)
  have hbind : ∫ z₀, trajGFormulaValue M γ z₀ ∂ν' = ∫ t, trajOutcomeReg M L t ∂(κ ∘ₘ ν') := by
    simp_rw [trajGFormulaValue_def]
    rw [← Measure.integral_compProd ((Measure.integrable_compProd_snd_iff hi_out'.1).mpr hi_out'),
      ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
        (trajOutcomeReg_stronglyMeasurable M L).aestronglyMeasurable]
  rw [hbind]
  change ∫ z₀ in V ∩ U, M.QValue γ z₀ ∂(M.P.map (M.Z 0)) =
    ∫ t, trajOutcomeReg M L t ∂(pathInducedTrajLaw M.transKernel ν' γ L)
  rw [← integral_congr_ae (trajPotReg_ae_eq_trajOutcomeReg M hC1 γ hUV hsupp_UV)]
  exact setIntegral_QValue_eq_integral_trajPotReg M γ hUV hsupp_UV hCI le_rfl

/-- Pointwise full-trajectory $g$-formula identification on positive-mass initial atoms. -/
theorem trajGFormula_of_pos [MeasurableSingletonClass 𝒳] (M : LongitudinalCausalModel S 𝒳)
    (hC1 : IsConsistent M) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    (hCI : ∀ b, M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] (fun ω ↦ (M.traj b ω, M.R_pot γ ω)))
    {z₀ : LowerSet S × 𝒳} (hz₀ : (M.P.map (M.Z 0)) {z₀} ≠ 0)
    (hsupp : IsSupportedPath M z₀ γ) :
    M.QValue γ z₀ = trajGFormulaValue M γ z₀ :=
  of_ae_restrict_singleton hz₀
    (trajGFormula_ae M hC1 γ hCI (measurableSet_singleton_state z₀)
      fun _ h ↦ by obtain rfl : _ = z₀ := h; exact hsupp)

private lemma trajGFormulaValue_eq_integral_obsOutcomeReg_ae (M : LongitudinalCausalModel S 𝒳)
    (hMarkov : IsMarkovReducedState M) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ) :
    trajGFormulaValue M γ =ᵐ[(M.P.map (M.Z 0)).restrict U] gFormulaValue M γ := by
  let L := γ.length
  let ν₀ := (M.P.map (M.Z 0)).restrict U
  let κ := pathInducedTrajKernel M.transKernel γ L
  have hcomap_eq : MeasurableSpace.comap
      (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) inferInstance =
      MeasurableSpace.comap (M.traj L) inferInstance := by
    apply le_antisymm
    · rw [show (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) =
          (fun t : Traj S 𝒳 L ↦ (t, trajActions t)) ∘ M.traj L by
        funext ω; exact Prod.ext rfl (funext fun k ↦ (M.trajActions_traj k ω).symm),
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.prodMk measurable_trajActions).comap_le
    · rw [show M.traj L = Prod.fst ∘ (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hce := hMarkov.condExp_R_obs_eq L; rw [hcomap_eq] at hce
  let keyT : Traj S 𝒳 L → (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) :=
    fun t ↦ (trajLast t, trajActions t, trajHead t)
  have hm_keyT : Measurable keyT :=
    measurable_trajLast.prodMk (measurable_trajActions.prodMk measurable_trajHead)
  have hcomp_ae : (obsOutcomeReg M L ∘ keyT) ∘ M.traj L =ᵐ[M.P] trajOutcomeReg M L ∘ M.traj L := by
    have hkey_eq : (obsOutcomeReg M L ∘ keyT) ∘ M.traj L = obsOutcomeReg M L ∘ obsEndKey M L := by
      ext ω; dsimp only [Function.comp_apply, keyT]
      change obsOutcomeReg M L (trajLast (M.traj L ω), trajActions (M.traj L ω),
          trajHead (M.traj L ω)) = obsOutcomeReg M L (M.Z L ω, (fun k : Fin L ↦ M.A k.1 ω), M.Z 0 ω)
      rw [M.trajLast_traj, M.trajHead_traj]
      congr 1; exact Prod.ext rfl (Prod.ext (funext fun k ↦ M.trajActions_traj k ω) rfl)
    rw [hkey_eq, obsOutcomeReg_comp_eq_condExp M L, trajOutcomeReg_comp_eq_condExp M L]; exact hce
  have hm_eq : MeasurableSet {t : Traj S 𝒳 L | obsOutcomeReg M L (keyT t) = trajOutcomeReg M L t} :=
    measurableSet_eq_fun ((obsOutcomeReg_measurable M L).comp hm_keyT)
      (trajOutcomeReg_measurable M L)
  have hnull : (κ ∘ₘ ν₀) {t | obsOutcomeReg M L (keyT t) = trajOutcomeReg M L t}ᶜ = 0 :=
    ae_iff.mp ((absolutelyContinuous_pathInducedTrajLaw M γ hU hsupp le_rfl).ae_eq
      ((ae_map_iff (M.measurable_traj L).aemeasurable hm_eq).mpr hcomp_ae))
  rw [Measure.bind_apply hm_eq.compl (Kernel.aemeasurable _),
    lintegral_eq_zero_iff (Kernel.measurable_coe _ hm_eq.compl)] at hnull
  let acts : Fin L → Option S := fun k ↦ some (γ.actions[k.1]'(γ.length_def ▸ k.2))
  filter_upwards [hnull] with z₀ hz₀
  have hslice : ∀ᵐ t ∂(κ z₀), trajOutcomeReg M L t = obsOutcomeReg M L (keyT t) := by
    filter_upwards [ae_iff.mpr hz₀] with _ ht using ht.symm
  rw [trajGFormulaValue_def, integral_congr_ae hslice, gFormulaValue_def]
  let h_z₀ : LowerSet S × 𝒳 → (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) :=
    fun zL ↦ (zL, acts, z₀)
  have hm_hz₀ : Measurable h_z₀ :=
    fun _ hs ↦ (measurable_id.prodMk (measurable_const.prodMk measurable_const)) hs
  have hmap_z₀ : (κ z₀).map keyT = (pathInducedStateLaw M.transKernel γ z₀ L).map h_z₀ := by
    let g_acts : (LowerSet S × 𝒳) × (LowerSet S × 𝒳) →
        (LowerSet S × 𝒳) × (Fin L → Option S) × (LowerSet S × 𝒳) := fun p ↦ (p.2, acts, p.1)
    have hg_acts : Measurable g_acts :=
      measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    have hcongr_key : ((κ z₀).map (fun t ↦ (trajHead t, trajLast t))).map g_acts =
        (κ z₀).map keyT := by
      rw [Measure.map_map hg_acts (measurable_trajHead.prodMk measurable_trajLast)]
      refine Measure.map_congr ?_
      filter_upwards [trajActions_ae_eq_of_pathInducedTrajKernel M.transKernel γ L le_rfl z₀]
        with _ ht
      dsimp [g_acts, keyT, Function.comp_def, acts]; rw [ht]
    rw [← hcongr_key, map_trajHeadLast_pathInducedTrajKernel M.transKernel γ L le_rfl z₀]
    ext B hB
    have hm_sec : Measurable fun x : LowerSet S × 𝒳 ↦
        (pathInducedStateLaw M.transKernel γ z₀ L) (Prod.mk x ⁻¹' (g_acts ⁻¹' B)) :=
      Kernel.measurable_kernel_prodMk_left
        (κ := Kernel.const (LowerSet S × 𝒳) (pathInducedStateLaw M.transKernel γ z₀ L)) (hg_acts hB)
    rw [Measure.map_apply hg_acts hB, Measure.prod_apply (hg_acts hB), Measure.map_apply hm_hz₀ hB,
      lintegral_dirac' _ hm_sec]; rfl
  rw [← integral_map hm_keyT.aemeasurable
    (obsOutcomeReg_stronglyMeasurable M L).aestronglyMeasurable, hmap_z₀,
    integral_map hm_hz₀.aemeasurable (obsOutcomeReg_stronglyMeasurable M L).aestronglyMeasurable]

/-- **Theorem 6.7 (`\label{thm:gformula-main}`, a.e. form):** under **C1** and
`IsMarkovReducedState`, `M.QValue γ` coincides `(M.P.map (M.Z 0)).restrict U`-almost everywhere
with the observational $g$-formula `gFormulaValue M γ` on any measurable set `U` where `γ` is
supported. -/
theorem gFormula_ae (M : LongitudinalCausalModel S 𝒳) (hC1 : IsConsistent M)
    (hMarkov : IsMarkovReducedState M) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z₀ ∈ U, IsSupportedPath M z₀ γ) :
    M.QValue γ =ᵐ[(M.P.map (M.Z 0)).restrict U] gFormulaValue M γ :=
  (trajGFormula_ae M hC1 γ (fun b ↦ hMarkov.condIndep_traj b γ) hU hsupp).trans
    (trajGFormulaValue_eq_integral_obsOutcomeReg_ae M hMarkov γ hU hsupp)

/-- **Theorem 6.7 (`\label{thm:gformula-main}`, `\label{eq:gformula-supported-path}`, pointwise
form):** on any positive-mass initial state `z₀` at which `γ` is supported, `M.QValue γ z₀` equals
`gFormulaValue M γ z₀`. -/
theorem gFormula_of_pos [MeasurableSingletonClass 𝒳] (M : LongitudinalCausalModel S 𝒳)
    (hC1 : IsConsistent M) (hMarkov : IsMarkovReducedState M)
    {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {z₀ : LowerSet S × 𝒳} (hz₀ : (M.P.map (M.Z 0)) {z₀} ≠ 0)
    (hsupp : IsSupportedPath M z₀ γ) :
    M.QValue γ z₀ = gFormulaValue M γ z₀ :=
  of_ae_restrict_singleton hz₀
    (gFormula_ae M hC1 hMarkov γ (measurableSet_singleton_state z₀)
      fun _ h ↦ by obtain rfl : _ = z₀ := h; exact hsupp)

/-- **Observational identification of supported path values (a.e. form):** if `M₁` and `M₂`
satisfy **C1** and `IsMarkovReducedState`, share the same observational law `obsLaw M₁ = obsLaw M₂`,
and `γ` is supported in `M₁` on measurable `U`, then `M₁.QValue γ` and `M₂.QValue γ` agree
`(M₁.P.map (M₁.Z 0)).restrict U`-almost everywhere. -/
theorem QValue_identified_ae {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {U : Set (LowerSet S × 𝒳)} (hU : MeasurableSet U)
    (hsupp : ∀ z₀ ∈ U, IsSupportedPath M₁ z₀ γ) :
    M₁.QValue γ =ᵐ[(M₁.P.map (M₁.Z 0)).restrict U] M₂.QValue γ := by
  let U₂ : Set (LowerSet S × 𝒳) := U ∩ {z₀ | IsSupportedPath M₂ z₀ γ}
  have hU₂ : MeasurableSet U₂ := hU.inter (measurableSet_isSupportedPath M₂ γ)
  have hres₂ : (M₂.P.map (M₂.Z 0)).restrict U₂ = (M₁.P.map (M₁.Z 0)).restrict U := by
    rw [← map_Z_eq_of_obsLaw_eq hobs 0,
      show U₂ = {z₀ | IsSupportedPath M₂ z₀ γ} ∩ U from Set.inter_comm _ _,
      ← Measure.restrict_restrict (measurableSet_isSupportedPath M₂ γ)]
    exact Measure.restrict_eq_self_of_ae_mem (isSupportedPath_ae_of_obsLaw_eq hobs γ hU hsupp)
  have hg₂ := gFormula_ae M₂ hC1₂ hMarkov₂ γ hU₂ (fun _ hz ↦ hz.2)
  rw [hres₂] at hg₂
  exact (gFormula_ae M₁ hC1₁ hMarkov₁ γ hU hsupp).trans
    ((gFormulaValue_ae_eq_of_obsLaw_eq hobs γ hU hsupp).trans hg₂.symm)

/-- **Observational identification of supported path values (pointwise form):** on any
positive-mass initial atom `z₀` where `γ` is supported in `M₁`,
`M₁.QValue γ z₀ = M₂.QValue γ z₀`. -/
theorem QValue_identified_of_pos [MeasurableSingletonClass 𝒳]
    {M₁ M₂ : LongitudinalCausalModel S 𝒳}
    (hC1₁ : IsConsistent M₁) (hMarkov₁ : IsMarkovReducedState M₁)
    (hC1₂ : IsConsistent M₂) (hMarkov₂ : IsMarkovReducedState M₂)
    (hobs : obsLaw M₁ = obsLaw M₂) {I₀ J : LowerSet S} (γ : AdmissiblePath I₀ J)
    {z₀ : LowerSet S × 𝒳} (hz₀ : (M₁.P.map (M₁.Z 0)) {z₀} ≠ 0)
    (hsupp : IsSupportedPath M₁ z₀ γ) :
    M₁.QValue γ z₀ = M₂.QValue γ z₀ :=
  of_ae_restrict_singleton hz₀
    (QValue_identified_ae hC1₁ hMarkov₁ hC1₂ hMarkov₂ hobs γ (measurableSet_singleton_state z₀)
      fun _ h ↦ by obtain rfl : _ = z₀ := h; exact hsupp)

end SupportedPathIdentification

end Papers.arxiv_2604_26472
