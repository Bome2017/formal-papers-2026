module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Ali Nikseresht,
   Jehum Cho, Yashar Ghiassi-Farrokhfal, "Dynamic Congestion Pricing in Distribution Networks
   via a Convex-Analytic Bilevel Reformulation", arXiv:2607.03359,
   https://arxiv.org/abs/2607.03359v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03359.PenalizedDC

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Sequential Convex Approximation Subproblems and DC Criticality

Formalization of Sections III.D (`subsec:algorithm`--`subsec:convergence`, `alg:fy_sca`,
`prop:convex_subproblem`, `prop:stationarity`) of Baghbadorani, Nikseresht, Cho, and
Ghiassi-Farrokhfal (`arXiv:2607.03359v1`), *"Dynamic Congestion Pricing in Distribution Networks
via a Convex-Analytic Bilevel Reformulation"*:

1. **Subproblem convexity & exact DC/DCA equivalence** (`prop:convex_subproblem`, `L971-974`):
   `scaSubproblemObj`, `penalizedG`, `penalizedH`, $\Gamma_0$ and convexity proofs (`InGamma0`
   and `ConvexOn`), and `dcMajorizer_penalized_eq_scaSubproblemObj`.
2. **Algorithm 1 (`alg:fy_sca`) & cluster-point stationarity** (`subsec:algorithm`--
   `subsec:convergence`, `prop:stationarity` `L980-987`): per-hub residuals `fyResidual`, maximum
   residual `fyMaxResidual`, step diagnostic `scaStepDiagnostic`, adaptive stall-triggered penalty
   update `scaNextPenalty` with positive upper-capped invariants, stopping certificate, and
   accumulation-point DC criticality via
   `Optimization.isDCCriticalPoint_of_tendsto_isDCASequence_sublevel` and
   `Optimization.exists_tendsto_isDCCriticalPoint_of_isCompact_sublevel`.

## Main declarations

- `Papers.arxiv_2607_03359.scaSubproblemObj`,
  `Papers.arxiv_2607_03359.inGamma0_scaSubproblemObj`,
  `Papers.arxiv_2607_03359.inGamma0_scaSubproblemObj_of_standing`,
  `Papers.arxiv_2607_03359.convexOn_toReal_scaSubproblemObj`.
- `Papers.arxiv_2607_03359.penalizedG`, `Papers.arxiv_2607_03359.penalizedH`,
  `Papers.arxiv_2607_03359.dcMajorizer_penalized_eq_scaSubproblemObj`.
- `Papers.arxiv_2607_03359.fyResidual`, `Papers.arxiv_2607_03359.fyMaxResidual`,
  `Papers.arxiv_2607_03359.scaStepDiagnostic`, `Papers.arxiv_2607_03359.scaNextPenalty`,
  `Papers.arxiv_2607_03359.IsFYSCASequence`,
  `Papers.arxiv_2607_03359.prop_stationarity_cluster`,
  `Papers.arxiv_2607_03359.exists_cluster_critical_of_compact_sublevel`.

## Source correspondence

Compiled source `arXiv_v1.tex` (`arXiv:2607.03359v1`):

- `subsec:algorithm` (`alg:fy_sca`, `L875-913`): `fyResidual`, `fyMaxResidual`,
  `scaStepDiagnostic`, `scaNextPenalty`, `IsFYSCAAlgorithmStep`, `IsFYSCASequence`.
- `subsec:convergence` (`prop:convex_subproblem`, `prop:stationarity`): `inGamma0_scaSubproblemObj`,
  `convexOn_toReal_scaSubproblemObj`, `dcMajorizer_penalized_eq_scaSubproblemObj`,
  `prop_stationarity_cluster`, `exists_cluster_critical_of_compact_sublevel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03359

open Filter Set Topology
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsProperPotential charIndicator fenchelYoungGap)
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### Private `EReal`, `Finset`, and affine helpers -/

private lemma ereal_sum_ne_bot_sca {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) ha

private lemma ereal_coe_mul_ne_bot_sca {r : ℝ} (hr : 0 ≤ r) {a : EReal} (ha : a ≠ ⊥) :
    (r : EReal) * a ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    rcases eq_or_lt_of_le hr with rfl | hp
    · simp
    · rw [EReal.coe_mul_top_of_pos hp]; exact top_ne_bot
  | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_coe_mul_ne_top_sca {r : ℝ} (hr : 0 ≤ r) {a : EReal} (ha : a ≠ ⊤) :
    (r : EReal) * a ≠ ⊤ := by
  induction a with
  | bot =>
    rcases eq_or_lt_of_le hr with rfl | hp
    · simp
    · rw [EReal.coe_mul_bot_of_pos hp]; exact bot_ne_top
  | top => exact absurd rfl ha
  | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _

private lemma ereal_coe_mul_add_sca {r : ℝ} (hr : 0 ≤ r) {a b : EReal}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (r : EReal) * (a + b) = (r : EReal) * a + (r : EReal) * b := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    induction b with
    | bot => exact absurd rfl hb
    | top =>
      rcases eq_or_lt_of_le hr with rfl | hp
      · simp
      · rw [EReal.top_add_top, EReal.coe_mul_top_of_pos hp, EReal.top_add_top]
    | coe y =>
      rcases eq_or_lt_of_le hr with rfl | hp
      · simp
      · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hp,
          ← EReal.coe_mul, EReal.top_add_coe]
  | coe x =>
    induction b with
    | bot => exact absurd rfl hb
    | top =>
      rcases eq_or_lt_of_le hr with rfl | hp
      · simp
      · rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hp,
          ← EReal.coe_mul, EReal.coe_add_top]
    | coe y => simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring

private lemma ereal_coe_mul_sum_sub_coe {ι : Type*} (s : Finset ι) (a : ι → EReal) (c : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≠ ⊥) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : EReal) * ∑ i ∈ s, (a i - (c i : EReal)) =
      (ρ : EReal) * (∑ i ∈ s, a i) - ((ρ * ∑ i ∈ s, c i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha_i : a i ≠ ⊥ := ha i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, a j ≠ ⊥ := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum_s : ∑ j ∈ s, a j ≠ ⊥ := ereal_sum_ne_bot_sca s a ha_s
    have hsum_sub : ∑ j ∈ s, (a j - (c j : EReal)) ≠ ⊥ :=
      ereal_sum_ne_bot_sca s _ fun j hj ↦ by
        rw [sub_eq_add_neg, ← EReal.coe_neg]
        exact EReal.add_ne_bot_iff.2 ⟨ha_s j hj, EReal.coe_ne_bot _⟩
    have hai_sub : a i - (c i : EReal) ≠ ⊥ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.2 ⟨ha_i, EReal.coe_ne_bot _⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    rw [ereal_coe_mul_add_sca hρ.le hai_sub hsum_sub,
      ereal_coe_mul_add_sca hρ.le ha_i hsum_s, ih ha_s]
    have hmuli : (ρ : EReal) * (a i - (c i : EReal)) =
        (ρ : EReal) * a i - ((ρ * c i : ℝ) : EReal) := by
      cases h_ai : a i with
      | bot => exact absurd h_ai ha_i
      | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos hρ, EReal.top_sub_coe]
      | coe x => simp only [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
    rw [hmuli]
    set X := (ρ : EReal) * a i
    set Y := (ρ : EReal) * ∑ j ∈ s, a j
    have hX : X ≠ ⊥ := ereal_coe_mul_ne_bot_sca hρ.le ha_i
    have hY : Y ≠ ⊥ := ereal_coe_mul_ne_bot_sca hρ.le hsum_s
    set u := ρ * c i
    set v := ρ * ∑ j ∈ s, c j
    rw [show ((ρ * (c i + ∑ j ∈ s, c j) : ℝ) : EReal) = ((u + v : ℝ) : EReal) by
      congr 1; simp only [u, v]; ring]
    cases hX_eq : X with
    | bot => exact absurd hX_eq hX
    | top =>
      cases hY_eq : Y with
      | bot => exact absurd hY_eq hY
      | top => simp only [EReal.top_sub_coe, EReal.top_add_top]
      | coe y =>
        rw [EReal.top_sub_coe, ← EReal.coe_sub, EReal.top_add_coe, EReal.top_add_coe,
          EReal.top_sub_coe]
    | coe x =>
      cases hY_eq : Y with
      | bot => exact absurd hY_eq hY
      | top => rw [EReal.top_sub_coe, ← EReal.coe_sub, EReal.coe_add_top, EReal.coe_add_top,
          EReal.top_sub_coe]
      | coe y => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private lemma inGamma0_const_zero {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] :
    InGamma0 (fun _ : E ↦ (0 : EReal)) :=
  VariationalAnalysis.inGamma0_coe_of_convexOn (convexOn_const 0 convex_univ) continuous_const

private lemma inGamma0_sum_finset {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    (s : Finset ι) (f : ι → E → EReal) (hf : ∀ i ∈ s, InGamma0 (f i))
    (hdom : ∃ z₀ : E, ∀ i ∈ s, f i z₀ ≠ ⊤) : InGamma0 (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inGamma0_const_zero
  | @insert i s hi ih =>
    have hf_i : InGamma0 (f i) := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, InGamma0 (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨z₀, hz₀⟩ := hdom
    have hz_s : ∃ w₀ : E, ∀ j ∈ s, f j w₀ ≠ ⊤ :=
      ⟨z₀, fun j hj ↦ hz₀ j (Finset.mem_insert_of_mem hj)⟩
    have ihs := ih hf_s hz_s
    have hsum_top : (∑ j ∈ s, f j z₀) ≠ ⊤ :=
      Finset.sum_induction (fun j ↦ f j z₀) (· ≠ ⊤)
        (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
        (fun j hj ↦ hz₀ j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using
      hf_i.add_of_exists_ne_top ihs ⟨z₀, hz₀ i (Finset.mem_insert_self i s), hsum_top⟩

private lemma ereal_sub_coe_add_comm (a b : EReal) (r : ℝ) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + (b - (r : EReal)) = (a + b) - (r : EReal) := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    induction b with
    | bot => exact absurd rfl hb
    | top => rw [EReal.top_sub_coe, EReal.top_add_top, EReal.top_sub_coe]
    | coe y => rw [← EReal.coe_sub, EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe]
  | coe x =>
    induction b with
    | bot => exact absurd rfl hb
    | top => rw [EReal.top_sub_coe, EReal.coe_add_top, EReal.top_sub_coe]
    | coe y => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma continuousAffineMap_eval_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ᴬ[ℝ] F) (x : E) :
    f x = f.contLinear x + f 0 := by
  simpa using f.map_vadd 0 x

/-! ### 3. Subproblem Convexity and Exact DC/DCA Equivalence
(`prop:convex_subproblem`, `L971-974`) -/

section SubproblemAndDCA

variable {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]

private noncomputable def hubDCLinearMap [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) :
    SCAVarSpace Hubs Idx Delta →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Idx i) × EuclideanSpace ℝ (Idx i)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((hubResponseProj i).comp (WithLp.fstL 2 ℝ (HubResponseSpace Hubs Idx) Delta)).prod
      ((lam i).contLinear.comp (WithLp.sndL 2 ℝ (HubResponseSpace Hubs Idx) Delta)))

private lemma hubDCLinearMap_apply [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) (z : SCAVarSpace Hubs Idx Delta) :
    hubDCLinearMap lam i z = WithLp.toLp 2 (z.fst i, (lam i).contLinear z.snd) := rfl

private lemma hubDCVar_eq_affine [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) (z : SCAVarSpace Hubs Idx Delta) :
    WithLp.toLp 2 (z.fst i, lam i z.snd) =
      hubDCLinearMap lam i z + WithLp.toLp 2 (0, lam i 0) := by
  refine WithLp.ofLp_injective 2 ?_
  rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hubDCLinearMap_apply,
    WithLp.ofLp_toLp, Prod.mk_add_mk, add_zero, continuousAffineMap_eval_eq]

private noncomputable def hubDiffCLM [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) : SCAVarSpace Hubs Idx Delta →L[ℝ] EuclideanSpace ℝ (Idx i) :=
  (hubResponseProj i).comp (WithLp.fstL 2 ℝ (HubResponseSpace Hubs Idx) Delta) -
    (lam i).contLinear.comp (WithLp.sndL 2 ℝ (HubResponseSpace Hubs Idx) Delta)

private lemma hubDiffCLM_sub_eq [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) (w : SCAVarSpace Hubs Idx Delta) :
    hubDiffCLM lam i w - lam i 0 = w.fst i - lam i w.snd := by
  simp only [hubDiffCLM, sub_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, hubResponseProj_apply]
  rw [continuousAffineMap_eval_eq (lam i) w.snd]
  abel

/-- Objective of each convex SCA subproblem in Algorithm 1 (`alg:fy_sca` `L888-892`), including
the upper-level feasibility indicator `charIndicator D δ`. -/
noncomputable def scaSubproblemObj [Fintype Hubs] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (x_k : HubResponseSpace Hubs Idx) (δ_k : Delta)
    (z : SCAVarSpace Hubs Idx Delta) : EReal :=
  (F z.fst z.snd : EReal) + charIndicator D z.snd +
    (ρ : EReal) * ∑ i : Hubs,
      majorizedGap (phiExtended (Q i) (q i) (X i)) (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)

/-- Definitional unfolding of `scaSubproblemObj`. -/
theorem scaSubproblemObj_def [Fintype Hubs] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (x_k : HubResponseSpace Hubs Idx) (δ_k : Delta)
    (z : SCAVarSpace Hubs Idx Delta) :
    scaSubproblemObj Q q X lam D F ρ x_k δ_k z =
      (F z.fst z.snd : EReal) + charIndicator D z.snd +
        (ρ : EReal) * ∑ i : Hubs,
          majorizedGap (phiExtended (Q i) (q i) (X i))
            (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd) := rfl

private lemma inGamma0_leader_add_indicator {E DSp : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup DSp] [InnerProductSpace ℝ DSp]
    {D : Set DSp} (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {F : E → DSp → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : WithLp 2 (E × DSp) ↦ F z.fst z.snd))
    (hF_cont : Continuous (fun z : WithLp 2 (E × DSp) ↦ F z.fst z.snd))
    (hdom : ∃ z₀ : WithLp 2 (E × DSp), z₀.snd ∈ D) :
    InGamma0 (fun z : WithLp 2 (E × DSp) ↦ (F z.fst z.snd : EReal) + charIndicator D z.snd) := by
  have hF_gamma : InGamma0 (fun z : WithLp 2 (E × DSp) ↦ (F z.fst z.snd : EReal)) :=
    VariationalAnalysis.inGamma0_coe_of_convexOn hF_conv hF_cont
  have hD_gamma : InGamma0 (fun z : WithLp 2 (E × DSp) ↦ charIndicator D z.snd) := by
    have hcomp := (VariationalAnalysis.inGamma0_charIndicator_iff.2
        ⟨hD_ne, hD_cl, hD_conv⟩).comp_affine (WithLp.sndL 2 ℝ E DSp) 0
      (let ⟨δ₀, hδ₀⟩ := hD_ne
       ⟨WithLp.toLp 2 (0, δ₀), by
         simp only [WithLp.sndL_apply, WithLp.toLp_snd, add_zero]
         rw [VariationalAnalysis.charIndicator_of_mem hδ₀]
         exact EReal.coe_ne_top 0⟩)
    simpa only [WithLp.sndL_apply, add_zero] using hcomp
  obtain ⟨z₀, hz₀⟩ := hdom
  exact hF_gamma.add_of_exists_ne_top hD_gamma
    ⟨z₀, EReal.coe_ne_top _, by
      rw [VariationalAnalysis.charIndicator_of_mem hz₀]; exact EReal.coe_ne_top 0⟩

private lemma majorizedGap_ne_top_of_mem {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    {q : ι → ℝ} {X : Set (EuclideanSpace ℝ ι)} {x lam x_k lam_k : EuclideanSpace ℝ ι}
    (hx : x ∈ X)
    (hreg : fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) (-lam) ≠ ⊤) :
    majorizedGap (phiExtended Q q X) x_k lam_k x lam ≠ ⊤ := by
  rw [majorizedGap_def, sub_eq_add_neg, ← EReal.coe_neg]
  refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
  rw [dcPlus_def]
  exact EReal.add_ne_top (EReal.add_ne_top (phiExtended_ne_top_iff.2 hx) hreg) (EReal.coe_ne_top _)

/-- **Convexity & $\Gamma_0$ regularity of each SCA subproblem (`prop:convex_subproblem`,
`L971-974`)**: when Assumption (i) holds, $\mathcal{D}$ is nonempty closed convex, $F$ is jointly
convex and continuous, $\lambda_i$ is affine, $\rho > 0$, and there exists a jointly domain-regular
point $(x_0, \delta_0)$, `scaSubproblemObj` belongs to $\Gamma_0$ on `SCAVarSpace`. -/
theorem inGamma0_scaSubproblemObj [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    (hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∃ (x₀ : HubResponseSpace Hubs Idx) (δ₀ : Delta),
      δ₀ ∈ D ∧ ∀ i, x₀ i ∈ X i ∧
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (-lam i δ₀) ≠ ⊤)
    (x_k : HubResponseSpace Hubs Idx) (δ_k : Delta) :
    InGamma0 (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k) := by
  obtain ⟨x₀, δ₀, hδ₀, hdom_i⟩ := hdom
  let z₀ : SCAVarSpace Hubs Idx Delta := WithLp.toLp 2 (x₀, δ₀)
  have hz₀_fst : z₀.fst = x₀ := rfl
  have hz₀_snd : z₀.snd = δ₀ := rfl
  have hLD := inGamma0_leader_add_indicator hD_ne hD_cl hD_conv hF_conv hF_cont ⟨z₀, hδ₀⟩
  have hmaj_i : ∀ i : Hubs, InGamma0 (fun z : SCAVarSpace Hubs Idx Delta ↦
      majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)) := fun i ↦ by
    have hphi := h1.inGamma0 q i
    have hm := inGamma0_majorizedGap hphi
      ⟨x₀ i, lam i δ₀, phiExtended_ne_top_iff.2 (hdom_i i).1, (hdom_i i).2⟩
      (x_k i) (lam i δ_k)
    have heval : majorizedGap (phiExtended (Q i) (q i) (X i)) (x_k i) (lam i δ_k)
          (hubDCLinearMap lam i z₀ + WithLp.toLp 2 (0, lam i 0)).fst
          (hubDCLinearMap lam i z₀ + WithLp.toLp 2 (0, lam i 0)).snd =
        majorizedGap (phiExtended (Q i) (q i) (X i)) (x_k i) (lam i δ_k)
          (x₀ i) (lam i δ₀) := by
      rw [← hubDCVar_eq_affine lam i z₀]
      rfl
    have hcomp := hm.comp_affine (hubDCLinearMap lam i) (WithLp.toLp 2 (0, lam i 0))
      ⟨z₀, by
        rw [heval]
        exact majorizedGap_ne_top_of_mem (hdom_i i).1 (hdom_i i).2⟩
    have heq : (fun z : SCAVarSpace Hubs Idx Delta ↦
        majorizedGap (phiExtended (Q i) (q i) (X i))
          (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)) =
        (fun z : SCAVarSpace Hubs Idx Delta ↦
          majorizedGap (phiExtended (Q i) (q i) (X i)) (x_k i) (lam i δ_k)
            (hubDCLinearMap lam i z + WithLp.toLp 2 (0, lam i 0)).fst
            (hubDCLinearMap lam i z + WithLp.toLp 2 (0, lam i 0)).snd) := by
      ext z
      rw [← hubDCVar_eq_affine lam i z]
      rfl
    rw [heq]
    exact hcomp
  have hsum : InGamma0 (fun z : SCAVarSpace Hubs Idx Delta ↦ ∑ i : Hubs,
      majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)) :=
    inGamma0_sum_finset Finset.univ _ (fun i _ ↦ hmaj_i i)
      ⟨z₀, fun i _ ↦ by
        rw [hz₀_fst, hz₀_snd]
        exact majorizedGap_ne_top_of_mem (hdom_i i).1 (hdom_i i).2⟩
  have hpen := hsum.smul_pos hρ
  have hsum_z0 : (∑ i : Hubs, majorizedGap (phiExtended (Q i) (q i) (X i))
      (x_k i) (lam i δ_k) (z₀.fst i) (lam i z₀.snd)) ≠ ⊤ :=
    Finset.sum_induction _ (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
      fun i _ ↦ by
        rw [hz₀_fst, hz₀_snd]
        exact majorizedGap_ne_top_of_mem (hdom_i i).1 (hdom_i i).2
  refine hLD.add_of_exists_ne_top hpen ⟨z₀, ?_, ereal_coe_mul_ne_top_sca hρ.le hsum_z0⟩
  rw [hz₀_snd, VariationalAnalysis.charIndicator_of_mem hδ₀, add_zero]
  exact EReal.coe_ne_top _

/-- Finite-dimensional specialization of `inGamma0_scaSubproblemObj` matching `StandingAssumptions`
directly (`ass:convex_price_response`--`ass:conjugate_regular`, without explicit `hF_cont`). -/
theorem inGamma0_scaSubproblemObj_of_standing [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [FiniteDimensional ℝ Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hSA : StandingAssumptions Q q X (fun i δ ↦ lam i δ) D F)
    {ρ : ℝ} (hρ : 0 < ρ) (x_k : HubResponseSpace Hubs Idx) (δ_k : Delta) :
    InGamma0 (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k) := by
  have hFD : FiniteDimensional ℝ (SCAVarSpace Hubs Idx Delta) := inferInstance
  have hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd) :=
    continuousOn_univ.1 (hSA.2.2.1.2.2.2.continuousOn isOpen_univ)
  obtain ⟨δ₀, hδ₀⟩ := hSA.2.2.1.1
  have hresp : ∀ i, ∃ x₀_i, x₀_i ∈ X i := fun i ↦ (hSA.1 i).1
  choose x₀ hx₀ using hresp
  exact inGamma0_scaSubproblemObj hSA.1 lam hSA.2.2.1.1 hSA.2.2.1.2.1 hSA.2.2.1.2.2.1
    hSA.2.2.1.2.2.2 hF_cont hρ
    ⟨WithLp.toLp 2 x₀, δ₀, hδ₀, fun i ↦ ⟨hx₀ i, hSA.2.2.2 δ₀ hδ₀ i⟩⟩ x_k δ_k

private lemma toReal_majorizedGap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : InGamma0 φ) (x_k lam_k : H)
    {x₁ lam₁ x₂ lam₂ : H}
    (hx₁ : φ x₁ ≠ ⊤) (hr₁ : fenchelConjugate (innerₗ H) φ (-lam₁) ≠ ⊤)
    (hx₂ : φ x₂ ≠ ⊤) (hr₂ : fenchelConjugate (innerₗ H) φ (-lam₂) ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (majorizedGap φ x_k lam_k (a • x₁ + b • x₂) (a • lam₁ + b • lam₂)).toReal ≤
      a * (majorizedGap φ x_k lam_k x₁ lam₁).toReal +
        b * (majorizedGap φ x_k lam_k x₂ lam₂).toReal := by
  have hmaj_g := inGamma0_majorizedGap hφ ⟨x₁, lam₁, hx₁, hr₁⟩ x_k lam_k
  let p₁ : WithLp 2 (H × H) := WithLp.toLp 2 (x₁, lam₁)
  let p₂ : WithLp 2 (H × H) := WithLp.toLp 2 (x₂, lam₂)
  have hne_top : ∀ {x lam : H}, φ x ≠ ⊤ → fenchelConjugate (innerₗ H) φ (-lam) ≠ ⊤ →
      majorizedGap φ x_k lam_k x lam ≠ ⊤ := fun hx hr ↦ by
    rw [majorizedGap_def, sub_eq_add_neg, ← EReal.coe_neg]
    refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    rw [dcPlus_def]
    exact EReal.add_ne_top (EReal.add_ne_top hx hr) (EReal.coe_ne_top _)
  have h₁ : majorizedGap φ x_k lam_k p₁.fst p₁.snd ≠ ⊤ := hne_top hx₁ hr₁
  have h₂ : majorizedGap φ x_k lam_k p₂.fst p₂.snd ≠ ⊤ := hne_top hx₂ hr₂
  have hep := TauCeti.le_coe_of_convex_epigraph
    (f := fun w : WithLp 2 (H × H) ↦ majorizedGap φ x_k lam_k w.fst w.snd)
    hmaj_g.convex_epigraph h₁ h₂ ha hb hab
  have hc_fst : (a • p₁ + b • p₂).fst = a • x₁ + b • x₂ := rfl
  have hc_snd : (a • p₁ + b • p₂).snd = a • lam₁ + b • lam₂ := rfl
  rw [hc_fst, hc_snd] at hep
  have hbot : majorizedGap φ x_k lam_k (a • x₁ + b • x₂) (a • lam₁ + b • lam₂) ≠ ⊥ :=
    majorizedGap_ne_bot hφ.isProperPotential _ _ _ _
  have htop_c : majorizedGap φ x_k lam_k (a • x₁ + b • x₂) (a • lam₁ + b • lam₂) ≠ ⊤ := by
    intro htop
    rw [htop] at hep
    exact EReal.coe_ne_top _ (top_le_iff.1 hep)
  change majorizedGap φ x_k lam_k (a • x₁ + b • x₂) (a • lam₁ + b • lam₂) ≤
    ((a * (majorizedGap φ x_k lam_k x₁ lam₁).toReal +
      b * (majorizedGap φ x_k lam_k x₂ lam₂).toReal : ℝ) : EReal) at hep
  rwa [← EReal.coe_toReal htop_c hbot, EReal.coe_le_coe_iff] at hep

/-- **Real-valued convexity of the SCA subproblem (`prop:convex_subproblem`)**: on its effective
domain $\{ (x, \delta) \mid \delta \in \mathcal{D},\ x_i \in \mathcal{X}_i,\
\phi_i^*(-\lambda_i(\delta)) < \infty \}$, `fun z ↦ (scaSubproblemObj ... z).toReal` is convex for
all $\rho \ge 0$. -/
theorem convexOn_toReal_scaSubproblemObj [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (hD_conv : Convex ℝ D)
    {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x_k : HubResponseSpace Hubs Idx) (δ_k : Delta) :
    let S : Set (SCAVarSpace Hubs Idx Delta) :=
      {z | z.snd ∈ D ∧ ∀ i, z.fst i ∈ X i ∧
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (-lam i z.snd) ≠ ⊤}
    ConvexOn ℝ S (fun z ↦
      (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k z).toReal) := by
  intro S
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨hD_conv hz₁.1 hz₂.1 ha hb hab, fun i ↦ ⟨(h1 i).2.2.1 (hz₁.2 i).1 (hz₂.2 i).1 ha hb hab,
        ?_⟩⟩
    have hconj := (h1.inGamma0 q i).fenchelConjugate
    have hneg : InGamma0 (fun δ : Delta ↦ fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
        (phiExtended (Q i) (q i) (X i)) (-lam i δ)) := by
      have hc := hconj.comp_neg.comp_affine (lam i).contLinear (lam i 0)
        ⟨z₁.snd, by
          rw [← continuousAffineMap_eval_eq (lam i) z₁.snd]
          exact (hz₁.2 i).2⟩
      rw [show (fun δ : Delta ↦ fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (-lam i δ)) =
          (fun δ : Delta ↦ fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
            (phiExtended (Q i) (q i) (X i)) (-((lam i).contLinear δ + lam i 0))) from
          funext fun δ ↦ by rw [← continuousAffineMap_eval_eq (lam i) δ]]
      exact hc
    have h1r := TauCeti.le_coe_of_convex_epigraph
      (f := fun δ : Delta ↦ fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
        (phiExtended (Q i) (q i) (X i)) (-lam i δ))
      hneg.convex_epigraph (hz₁.2 i).2 (hz₂.2 i).2 ha hb hab
    have heq_δ : a • z₁.snd + b • z₂.snd = (a • z₁ + b • z₂).snd := by simp
    rw [← heq_δ]
    intro htop
    rw [htop] at h1r
    exact EReal.coe_ne_top _ (top_le_iff.1 h1r)
  refine ⟨hS_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hlin : ∀ z ∈ S, (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k z).toReal =
      F z.fst z.snd + ρ * ∑ i : Hubs,
        (majorizedGap (phiExtended (Q i) (q i) (X i))
          (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)).toReal := by
    intro z hz
    have hmaj_bot : ∀ i, majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd) ≠ ⊥ := fun i ↦
      majorizedGap_ne_bot (h1.inGamma0 q i).isProperPotential _ _ _ _
    have hmaj_top : ∀ i, majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd) ≠ ⊤ := fun i ↦
      majorizedGap_ne_top_of_mem (hz.2 i).1 (hz.2 i).2
    have hsum_coe : (∑ i : Hubs, majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)) =
        ((∑ i : Hubs, (majorizedGap (phiExtended (Q i) (q i) (X i))
          (x_k i) (lam i δ_k) (z.fst i) (lam i z.snd)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hmaj_top i) (hmaj_bot i)).symm
    rw [scaSubproblemObj_def, VariationalAnalysis.charIndicator_of_mem hz.1, add_zero, hsum_coe,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
  change (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k (a • z₁ + b • z₂)).toReal ≤
    a * (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k z₁).toReal +
      b * (scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ x_k δ_k z₂).toReal
  rw [hlin _ (hS_conv hz₁ hz₂ ha hb hab), hlin _ hz₁, hlin _ hz₂]
  have hF_le : F (a • z₁ + b • z₂).fst (a • z₁ + b • z₂).snd ≤
      a * F z₁.fst z₁.snd + b * F z₂.fst z₂.snd := by
    simpa only [smul_eq_mul] using hF_conv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  have hmaj_le : ∀ i : Hubs,
      (majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) ((a • z₁ + b • z₂).fst i) (lam i (a • z₁ + b • z₂).snd)).toReal ≤
      a * (majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z₁.fst i) (lam i z₁.snd)).toReal +
      b * (majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) (z₂.fst i) (lam i z₂.snd)).toReal := fun i ↦ by
    have hfst : (a • z₁ + b • z₂).fst i = a • z₁.fst i + b • z₂.fst i := by
      simp only [WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply]
    have hsnd : lam i (a • z₁ + b • z₂).snd = a • lam i z₁.snd + b • lam i z₂.snd := by
      have hs : (a • z₁ + b • z₂).snd = a • z₁.snd + b • z₂.snd := by
        simp only [WithLp.add_snd, WithLp.smul_snd]
      rw [hs, continuousAffineMap_eval_eq (lam i), continuousAffineMap_eval_eq (lam i) z₁.snd,
        continuousAffineMap_eval_eq (lam i) z₂.snd, map_add, map_smul, map_smul]
      have hc : lam i 0 = a • lam i 0 + b • lam i 0 := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hc]
      module
    rw [hfst, hsnd]
    exact toReal_majorizedGap_le (h1.inGamma0 q i) (x_k i) (lam i δ_k)
      (phiExtended_ne_top_iff.2 (hz₁.2 i).1) (hz₁.2 i).2
      (phiExtended_ne_top_iff.2 (hz₂.2 i).1) (hz₂.2 i).2 ha hb hab
  have hsum_le : ∑ i : Hubs, (majorizedGap (phiExtended (Q i) (q i) (X i))
        (x_k i) (lam i δ_k) ((a • z₁ + b • z₂).fst i) (lam i (a • z₁ + b • z₂).snd)).toReal ≤
      a * ∑ i : Hubs, (majorizedGap (phiExtended (Q i) (q i) (X i))
          (x_k i) (lam i δ_k) (z₁.fst i) (lam i z₁.snd)).toReal +
        b * ∑ i : Hubs, (majorizedGap (phiExtended (Q i) (q i) (X i))
          (x_k i) (lam i δ_k) (z₂.fst i) (lam i z₂.snd)).toReal := by
    calc ∑ i : Hubs, _ ≤ ∑ i : Hubs, (a * (majorizedGap (phiExtended (Q i) (q i) (X i))
            (x_k i) (lam i δ_k) (z₁.fst i) (lam i z₁.snd)).toReal +
          b * (majorizedGap (phiExtended (Q i) (q i) (X i))
            (x_k i) (lam i δ_k) (z₂.fst i) (lam i z₂.snd)).toReal) :=
        Finset.sum_le_sum fun i _ ↦ hmaj_le i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hρ]

/-- Convex DC component $G_\rho(x, \delta)$ of the penalized single-level problem on
`SCAVarSpace`. -/
noncomputable def penalizedG [Fintype Hubs] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) : EReal :=
  (F z.fst z.snd : EReal) + charIndicator D z.snd +
    (ρ : EReal) * ∑ i : Hubs,
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)

/-- Definitional unfolding of `penalizedG`. -/
theorem penalizedG_def [Fintype Hubs] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) :
    penalizedG Q q X lam D F ρ z =
      (F z.fst z.snd : EReal) + charIndicator D z.snd +
        (ρ : EReal) * ∑ i : Hubs,
          dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd) := rfl

/-- Differentiable convex DC component $H_\rho(x, \delta) = \rho \sum_i
\frac{1}{4}\|x_i - \lambda_i(\delta)\|^2$ of the penalized single-level problem. -/
noncomputable def penalizedH [Fintype Hubs]
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) : ℝ :=
  ρ * ∑ i : Hubs, dcMinus (z.fst i) (lam i z.snd)

/-- Definitional unfolding of `penalizedH`. -/
theorem penalizedH_def [Fintype Hubs]
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) :
    penalizedH lam ρ z = ρ * ∑ i : Hubs, dcMinus (z.fst i) (lam i z.snd) := rfl

private lemma dcPlus_ne_top_of_mem {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    {q : ι → ℝ} {X : Set (EuclideanSpace ℝ ι)} {x lam : EuclideanSpace ℝ ι} (hx : x ∈ X)
    (hreg : fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) (-lam) ≠ ⊤) :
    dcPlus (phiExtended Q q X) x lam ≠ ⊤ := by
  rw [dcPlus_def]
  exact EReal.add_ne_top (EReal.add_ne_top (phiExtended_ne_top_iff.2 hx) hreg) (EReal.coe_ne_top _)

/-- Regularity `InGamma0` of `penalizedG` on `SCAVarSpace`. -/
theorem inGamma0_penalizedG [Fintype Hubs] [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    (hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∃ (x₀ : HubResponseSpace Hubs Idx) (δ₀ : Delta),
      δ₀ ∈ D ∧ ∀ i, x₀ i ∈ X i ∧
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (-lam i δ₀) ≠ ⊤) :
    InGamma0 (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ) := by
  obtain ⟨x₀, δ₀, hδ₀, hdom_i⟩ := hdom
  let z₀ : SCAVarSpace Hubs Idx Delta := WithLp.toLp 2 (x₀, δ₀)
  have hz₀_fst : z₀.fst = x₀ := rfl
  have hz₀_snd : z₀.snd = δ₀ := rfl
  have hLD := inGamma0_leader_add_indicator hD_ne hD_cl hD_conv hF_conv hF_cont ⟨z₀, hδ₀⟩
  have hplus_i : ∀ i : Hubs, InGamma0 (fun z : SCAVarSpace Hubs Idx Delta ↦
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)) := fun i ↦ by
    have hphi := h1.inGamma0 q i
    have hp := inGamma0_dcPlus hphi
      ⟨x₀ i, lam i δ₀, phiExtended_ne_top_iff.2 (hdom_i i).1, (hdom_i i).2⟩
    have heval : dcPlus (phiExtended (Q i) (q i) (X i))
          (hubDCLinearMap lam i z₀ + WithLp.toLp 2 (0, lam i 0)).fst
          (hubDCLinearMap lam i z₀ + WithLp.toLp 2 (0, lam i 0)).snd =
        dcPlus (phiExtended (Q i) (q i) (X i)) (x₀ i) (lam i δ₀) := by
      rw [← hubDCVar_eq_affine lam i z₀]
      rfl
    have hcomp := hp.comp_affine (hubDCLinearMap lam i) (WithLp.toLp 2 (0, lam i 0))
      ⟨z₀, by
        rw [heval]
        exact dcPlus_ne_top_of_mem (hdom_i i).1 (hdom_i i).2⟩
    have heq : (fun z : SCAVarSpace Hubs Idx Delta ↦
        dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)) =
        (fun z : SCAVarSpace Hubs Idx Delta ↦
          dcPlus (phiExtended (Q i) (q i) (X i))
            (hubDCLinearMap lam i z + WithLp.toLp 2 (0, lam i 0)).fst
            (hubDCLinearMap lam i z + WithLp.toLp 2 (0, lam i 0)).snd) := by
      ext z
      rw [← hubDCVar_eq_affine lam i z]
      rfl
    rw [heq]
    exact hcomp
  have hsum : InGamma0 (fun z : SCAVarSpace Hubs Idx Delta ↦ ∑ i : Hubs,
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)) :=
    inGamma0_sum_finset Finset.univ _ (fun i _ ↦ hplus_i i)
      ⟨z₀, fun i _ ↦ by
        rw [hz₀_fst, hz₀_snd]
        exact dcPlus_ne_top_of_mem (hdom_i i).1 (hdom_i i).2⟩
  have hpen := hsum.smul_pos hρ
  have hsum_z0 : (∑ i : Hubs, dcPlus (phiExtended (Q i) (q i) (X i))
      (z₀.fst i) (lam i z₀.snd)) ≠ ⊤ :=
    Finset.sum_induction _ (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
      fun i _ ↦ by
        rw [hz₀_fst, hz₀_snd]
        exact dcPlus_ne_top_of_mem (hdom_i i).1 (hdom_i i).2
  refine hLD.add_of_exists_ne_top hpen ⟨z₀, ?_, ereal_coe_mul_ne_top_sca hρ.le hsum_z0⟩
  rw [hz₀_snd, VariationalAnalysis.charIndicator_of_mem hδ₀, add_zero]
  exact EReal.coe_ne_top _

/-- Finite-dimensional specialization of `inGamma0_penalizedG` under `StandingAssumptions`. -/
theorem inGamma0_penalizedG_of_standing [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [FiniteDimensional ℝ Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hSA : StandingAssumptions Q q X (fun i δ ↦ lam i δ) D F)
    {ρ : ℝ} (hρ : 0 < ρ) :
    InGamma0 (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ) := by
  have hFD : FiniteDimensional ℝ (SCAVarSpace Hubs Idx Delta) := inferInstance
  have hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd) :=
    continuousOn_univ.1 (hSA.2.2.1.2.2.2.continuousOn isOpen_univ)
  obtain ⟨δ₀, hδ₀⟩ := hSA.2.2.1.1
  have hresp : ∀ i, ∃ x₀_i, x₀_i ∈ X i := fun i ↦ (hSA.1 i).1
  choose x₀ hx₀ using hresp
  exact inGamma0_penalizedG hSA.1 lam hSA.2.2.1.1 hSA.2.2.1.2.1 hSA.2.2.1.2.2.1
    hSA.2.2.1.2.2.2 hF_cont hρ
    ⟨WithLp.toLp 2 x₀, δ₀, hδ₀, fun i ↦ ⟨hx₀ i, hSA.2.2.2 δ₀ hδ₀ i⟩⟩

/-- Global convexity of `penalizedH` on `SCAVarSpace` whenever `0 ≤ ρ` and `lam_i` are affine. -/
theorem convexOn_penalizedH [Fintype Hubs] [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (penalizedH (Idx := Idx) (fun i δ ↦ lam i δ) ρ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hterm : ∀ i : Hubs,
      dcMinus ((a • z₁ + b • z₂).fst i) (lam i (a • z₁ + b • z₂).snd) ≤
        a * dcMinus (z₁.fst i) (lam i z₁.snd) +
          b * dcMinus (z₂.fst i) (lam i z₂.snd) := fun i ↦ by
    have hsq : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Idx i) ↦ (1 / 4 : ℝ) * ‖v‖ ^ 2) :=
      ((convexOn_univ_norm (E := EuclideanSpace ℝ (Idx i))).pow
        (fun _ _ ↦ norm_nonneg _) 2).smul (by norm_num)
    have hcomb : (a • z₁ + b • z₂).fst i - lam i (a • z₁ + b • z₂).snd =
        a • (z₁.fst i - lam i z₁.snd) + b • (z₂.fst i - lam i z₂.snd) := by
      have hf : (a • z₁ + b • z₂).fst i = a • z₁.fst i + b • z₂.fst i := by
        simp only [WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply]
      have hs : (a • z₁ + b • z₂).snd = a • z₁.snd + b • z₂.snd := by
        simp only [WithLp.add_snd, WithLp.smul_snd]
      rw [hf, hs, continuousAffineMap_eval_eq (lam i), continuousAffineMap_eval_eq (lam i) z₁.snd,
        continuousAffineMap_eval_eq (lam i) z₂.snd, map_add, map_smul, map_smul]
      have hc : lam i 0 = a • lam i 0 + b • lam i 0 := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hc]
      module
    simpa only [dcMinus_def, hcomb, smul_eq_mul] using
      hsq.2 (mem_univ (z₁.fst i - lam i z₁.snd)) (mem_univ (z₂.fst i - lam i z₂.snd)) ha hb hab
  have hsum : ∑ i : Hubs, dcMinus ((a • z₁ + b • z₂).fst i) (lam i (a • z₁ + b • z₂).snd) ≤
      a * ∑ i : Hubs, dcMinus (z₁.fst i) (lam i z₁.snd) +
        b * ∑ i : Hubs, dcMinus (z₂.fst i) (lam i z₂.snd) := by
    calc ∑ i : Hubs, _ ≤ ∑ i : Hubs, (a * dcMinus (z₁.fst i) (lam i z₁.snd) +
          b * dcMinus (z₂.fst i) (lam i z₂.snd)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [penalizedH_def, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsum hρ]

private lemma hasFDerivAt_penalizedH_term [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (i : Hubs) (z : SCAVarSpace Hubs Idx Delta) :
    HasFDerivAt (fun w : SCAVarSpace Hubs Idx Delta ↦ dcMinus (w.fst i) (lam i w.snd))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Idx i))
          ((1 / 2 : ℝ) • (z.fst i - lam i z.snd))).comp
        (hubDiffCLM lam i)) z := by
  have hfd : HasFDerivAt (fun w : SCAVarSpace Hubs Idx Delta ↦
        (1 / 4 : ℝ) * ‖hubDiffCLM lam i w - lam i 0‖ ^ 2)
      ((1 / 4 : ℝ) • (2 • (innerSL ℝ (hubDiffCLM lam i z - lam i 0)).comp
        (hubDiffCLM lam i))) z :=
    ((hubDiffCLM lam i).hasFDerivAt.sub_const (lam i 0)).norm_sq.const_mul (1 / 4 : ℝ)
  have hfg : HasFDerivAt (fun w : SCAVarSpace Hubs Idx Delta ↦
        (1 / 4 : ℝ) * ‖hubDiffCLM lam i w - lam i 0‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Idx i))
          ((1 / 2 : ℝ) • (z.fst i - lam i z.snd))).comp
        (hubDiffCLM lam i)) z := by
    refine hfd.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, hubDiffCLM_sub_eq lam i z, real_inner_smul_left,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine hfg.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [dcMinus_def, hubDiffCLM_sub_eq]

/-- Differentiability of `penalizedH` on `SCAVarSpace` when `lam_i` are affine. -/
theorem differentiable_penalizedH [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (ρ : ℝ) : Differentiable ℝ (penalizedH (Idx := Idx) (fun i δ ↦ lam i δ) ρ) := fun z ↦
  ((HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_penalizedH_term lam i z).const_smul
    ρ).differentiableAt

/-- Exact directional derivative of `penalizedH` along `z - z_k`. -/
theorem inner_gradient_penalizedH_sub [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [CompleteSpace Delta]
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (ρ : ℝ) (z_k z : SCAVarSpace Hubs Idx Delta) :
    ⟪gradient (penalizedH (Idx := Idx) (fun i δ ↦ lam i δ) ρ) z_k, z - z_k⟫_ℝ =
      ρ * ∑ i : Hubs,
        (⟪(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), z.fst i - z_k.fst i⟫_ℝ +
          ⟪-(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), lam i z.snd - lam i z_k.snd⟫_ℝ) := by
  have hfd : HasFDerivAt (penalizedH (Idx := Idx) (fun i δ ↦ lam i δ) ρ)
      (ρ • ∑ i : Hubs, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Idx i))
          ((1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd))).comp
        (hubDiffCLM lam i)) z_k :=
    (HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_penalizedH_term lam i z_k).const_smul ρ
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hfd.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : hubDiffCLM lam i (z - z_k) =
      (z.fst i - z_k.fst i) - (lam i z.snd - lam i z_k.snd) := by
    simp only [hubDiffCLM, sub_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, hubResponseProj_apply, map_sub,
      continuousAffineMap_eval_eq (lam i) z.snd,
      continuousAffineMap_eval_eq (lam i) z_k.snd]
    abel
  rw [hdiff, inner_sub_right, show (-(1 / 2 : ℝ)) • (z_k.fst i - lam i z_k.snd) =
      -((1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd)) from neg_smul _ _, inner_neg_left,
    sub_eq_add_neg]

/-- Exact DC identity (`eq:penalized_problem` = `Optimization.dcObj penalizedG penalizedH`):
`penalizedExtendedObj = dcObj penalizedG penalizedH`. -/
theorem penalizedExtendedObj_eq_dcObj [Fintype Hubs] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (h1 : IsConvexPriceResponse Q X) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (z : SCAVarSpace Hubs Idx Delta) :
    penalizedExtendedObj Q q X lam D F ρ z =
      Optimization.dcObj (penalizedG Q q X lam D F ρ) (penalizedH lam ρ) z := by
  rw [penalizedExtendedObj_def, penalizedObj_def, Optimization.dcObj_def, penalizedG_def,
    penalizedH_def]
  simp_rw [fy_gap_eq_dcPlus_sub_dcMinus]
  have hbot_i : ∀ i ∈ (Finset.univ : Finset Hubs),
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd) ≠ ⊥ := fun i _ ↦
    dcPlus_ne_bot (h1.inGamma0 q i).isProperPotential _ _
  rw [ereal_coe_mul_sum_sub_coe Finset.univ _ _ hbot_i hρ]
  have hLD_bot : ((F z.fst z.snd : EReal) + charIndicator D z.snd) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot D z.snd⟩
  have hsum_bot : ((ρ : EReal) * ∑ i : Hubs,
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)) ≠ ⊥ :=
    ereal_coe_mul_ne_bot_sca hρ.le (ereal_sum_ne_bot_sca Finset.univ _ hbot_i)
  rw [add_assoc, add_comm ((ρ : EReal) * _ - _) (charIndicator D z.snd), ← add_assoc,
    ereal_sub_coe_add_comm _ _ _ hLD_bot hsum_bot]

/-- **Core SCA-to-DCA identity**: the exact DCA majorizer of `(penalizedG, penalizedH)` at iterate
`z_k` coincides everywhere on `SCAVarSpace` with `scaSubproblemObj`. -/
theorem dcMajorizer_penalized_eq_scaSubproblemObj [Fintype Hubs] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [CompleteSpace Delta]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))) (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (z_k z : SCAVarSpace Hubs Idx Delta) :
    Optimization.dcMajorizer
        (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
        (penalizedH (fun i δ ↦ lam i δ) ρ)
        (gradient (penalizedH (fun i δ ↦ lam i δ) ρ)) z_k z =
      scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ z_k.fst z_k.snd z := by
  rw [Optimization.dcMajorizer_def, penalizedG_def, penalizedH_def,
    inner_gradient_penalizedH_sub lam ρ z_k z, scaSubproblemObj_def]
  have halg : ρ * ∑ i : Hubs, dcMinus (z_k.fst i) (lam i z_k.snd) +
      ρ * ∑ i : Hubs,
        (⟪(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), z.fst i - z_k.fst i⟫_ℝ +
          ⟪-(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), lam i z.snd - lam i z_k.snd⟫_ℝ) =
      ρ * ∑ i : Hubs,
        (dcMinus (z_k.fst i) (lam i z_k.snd) +
          ⟪(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), z.fst i - z_k.fst i⟫_ℝ +
          ⟪-(1 / 2 : ℝ) • (z_k.fst i - lam i z_k.snd), lam i z.snd - lam i z_k.snd⟫_ℝ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [halg]
  have hbot_i : ∀ i ∈ (Finset.univ : Finset Hubs),
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd) ≠ ⊥ := fun i _ ↦
    dcPlus_ne_bot (h1.inGamma0 q i).isProperPotential _ _
  simp_rw [majorizedGap_def]
  rw [ereal_coe_mul_sum_sub_coe Finset.univ _ _ hbot_i hρ]
  have hLD_bot : ((F z.fst z.snd : EReal) + charIndicator D z.snd) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot D z.snd⟩
  have hsum_bot : ((ρ : EReal) * ∑ i : Hubs,
      dcPlus (phiExtended (Q i) (q i) (X i)) (z.fst i) (lam i z.snd)) ≠ ⊥ :=
    ereal_coe_mul_ne_bot_sca hρ.le (ereal_sum_ne_bot_sca Finset.univ _ hbot_i)
  exact (ereal_sub_coe_add_comm _ _ _ hLD_bot hsum_bot).symm

end SubproblemAndDCA

/-! ### 4. Algorithm 1 Diagnostics, Penalty Update, and Cluster Criticality
(`subsec:algorithm`--`subsec:convergence`, `alg:fy_sca`, `prop:stationarity`) -/

section AlgorithmAndStationarity

/-- Per-hub Fenchel--Young optimality residual $r_i = D_{\phi_i}(x_i, -\lambda_i(\delta))$
(`alg:fy_sca` `L897`). -/
noncomputable def fyResidual {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (i : Hubs)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) : EReal :=
  fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
    (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ)

/-- Definitional unfolding of `fyResidual`. -/
theorem fyResidual_def {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (i : Hubs)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    fyResidual Q q X lam i x δ =
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
        (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) := rfl

theorem fyResidual_nonneg {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (i : Hubs)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    0 ≤ fyResidual Q q X lam i x δ :=
  VariationalAnalysis.fenchelYoungGap_nonneg _ (h1.inGamma0 q i).isProperPotential _ _

/-- Maximum per-hub Fenchel--Young residual $r_{\max} = \max_{i \in \mathcal{H}} r_i$
(`alg:fy_sca` `L898`). -/
noncomputable def fyMaxResidual {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (x : HubResponseSpace Hubs Idx) (δ : Delta) : EReal :=
  (Finset.univ : Finset Hubs).sup' Finset.univ_nonempty fun i ↦ fyResidual Q q X lam i x δ

/-- Definitional unfolding of `fyMaxResidual`. -/
theorem fyMaxResidual_def {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    fyMaxResidual Q q X lam x δ =
      (Finset.univ : Finset Hubs).sup' Finset.univ_nonempty fun i ↦
        fyResidual Q q X lam i x δ := rfl

theorem fyResidual_le_fyMaxResidual {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (i : Hubs) (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    fyResidual Q q X lam i x δ ≤ fyMaxResidual Q q X lam x δ :=
  Finset.le_sup' (fun j ↦ fyResidual Q q X lam j x δ) (Finset.mem_univ i)

theorem fyMaxResidual_nonneg {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    0 ≤ fyMaxResidual Q q X lam x δ :=
  let i₀ : Hubs := Classical.arbitrary Hubs
  (fyResidual_nonneg h1 lam i₀ x δ).trans (fyResidual_le_fyMaxResidual Q q X lam i₀ x δ)

theorem fyMaxResidual_le_iff {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)}
    {x : HubResponseSpace Hubs Idx} {δ : Delta} {c : EReal} :
    fyMaxResidual Q q X lam x δ ≤ c ↔ ∀ i, fyResidual Q q X lam i x δ ≤ c := by
  rw [fyMaxResidual_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem fyMaxResidual_eq_zero_iff {Hubs Delta : Type*} [Fintype Hubs] [Nonempty Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)}
    {x : HubResponseSpace Hubs Idx} {δ : Delta} :
    fyMaxResidual Q q X lam x δ = 0 ↔ ∀ i, fyResidual Q q X lam i x δ = 0 :=
  ⟨fun h0 i ↦ le_antisymm (h0 ▸ fyResidual_le_fyMaxResidual Q q X lam i x δ)
      (fyResidual_nonneg h1 lam i x δ),
    fun h0 ↦ le_antisymm (fyMaxResidual_le_iff.2 fun i ↦ (h0 i).le)
      (fyMaxResidual_nonneg h1 lam x δ)⟩

/-- Stopping certificate (`alg:fy_sca` `L901-903`): when $\delta \in \mathcal{D}$ and
$r_{\max} = 0$, the iterate $(x, \delta)$ is certified exact bilevel feasible (`thm:fy_exact`). -/
theorem isBilevelFeasible_of_fyMaxResidual_eq_zero {Hubs Delta : Type*} [Fintype Hubs]
    [Nonempty Hubs] {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {x : HubResponseSpace Hubs Idx} {δ : Delta} (hδ : δ ∈ D)
    (hres : fyMaxResidual Q q X lam x δ = 0) :
    IsBilevelFeasible Q q X lam D x δ :=
  (isBilevelFeasible_iff_isSingleLevelFYFeasible h1 q lam D x δ).2
    ⟨hδ, (fyMaxResidual_eq_zero_iff h1).1 hres⟩

/-- Step diagnostic $s^{k+1} = \|\delta^{k+1} - \delta^k\|_2 + \sum_i \|x_i^{k+1} - x_i^k\|_2$
(`alg:fy_sca` `L900`). -/
noncomputable def scaStepDiagnostic {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    (xNext : HubResponseSpace Hubs Idx) (δNext : Delta)
    (xPrev : HubResponseSpace Hubs Idx) (δPrev : Delta) : ℝ :=
  ‖δNext - δPrev‖ + ∑ i : Hubs, ‖xNext i - xPrev i‖

/-- Definitional unfolding of `scaStepDiagnostic`. -/
theorem scaStepDiagnostic_def {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    (xNext : HubResponseSpace Hubs Idx) (δNext : Delta)
    (xPrev : HubResponseSpace Hubs Idx) (δPrev : Delta) :
    scaStepDiagnostic xNext δNext xPrev δPrev =
      ‖δNext - δPrev‖ + ∑ i : Hubs, ‖xNext i - xPrev i‖ := rfl

theorem scaStepDiagnostic_nonneg {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    (xNext : HubResponseSpace Hubs Idx) (δNext : Delta)
    (xPrev : HubResponseSpace Hubs Idx) (δPrev : Delta) :
    0 ≤ scaStepDiagnostic xNext δNext xPrev δPrev :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Adaptive stall-triggered penalty update (`alg:fy_sca` `L904-908`): for $k \ge 1$, if
$r_{\max}^{k+1} > \varepsilon_{\mathrm{gap}}$ and $r_{\max}^{k+1} > \eta_\rho r_{\max}^k$,
increase $\rho_{k+1} = \min\{\gamma_\rho \rho_k, \rho_{\max}\}$; otherwise hold
$\rho_{k+1} = \rho_k$. -/
noncomputable def scaNextPenalty (ρMax γρ ηρ epsGap : ℝ) (k : ℕ)
    (rPrev rCurr : EReal) (ρ : ℝ) : ℝ :=
  if 1 ≤ k ∧ (epsGap : EReal) < rCurr ∧ (ηρ : EReal) * rPrev < rCurr then min (γρ * ρ) ρMax
  else ρ

/-- Definitional unfolding of `scaNextPenalty`. -/
theorem scaNextPenalty_def (ρMax γρ ηρ epsGap : ℝ) (k : ℕ) (rPrev rCurr : EReal) (ρ : ℝ) :
    scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ =
      if 1 ≤ k ∧ (epsGap : EReal) < rCurr ∧ (ηρ : EReal) * rPrev < rCurr then
        min (γρ * ρ) ρMax
      else ρ := rfl

theorem scaNextPenalty_pos {ρMax γρ ηρ epsGap : ℝ} (k : ℕ) (rPrev rCurr : EReal) {ρ : ℝ}
    (hρ : 0 < ρ) (hMax : 0 < ρMax) (hγ : 0 < γρ) :
    0 < scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ := by
  rw [scaNextPenalty_def]
  split_ifs
  · exact lt_min (mul_pos hγ hρ) hMax
  · exact hρ

theorem scaNextPenalty_le_ρMax {ρMax γρ ηρ epsGap : ℝ} (k : ℕ) (rPrev rCurr : EReal) {ρ : ℝ}
    (hρ : ρ ≤ ρMax) : scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ ≤ ρMax := by
  rw [scaNextPenalty_def]
  split_ifs
  · exact min_le_right _ _
  · exact hρ

theorem le_scaNextPenalty {ρMax γρ ηρ epsGap : ℝ} (k : ℕ) (rPrev rCurr : EReal) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρMax) (hγ : 1 ≤ γρ) :
    ρ ≤ scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ := by
  rw [scaNextPenalty_def]
  split_ifs
  · exact le_min (le_mul_of_one_le_left hρ0 hγ) hρ
  · exact le_rfl

theorem scaNextPenalty_eq_of_le_eps (ρMax γρ ηρ epsGap : ℝ) (k : ℕ) {rPrev rCurr : EReal}
    (h : rCurr ≤ (epsGap : EReal)) (ρ : ℝ) :
    scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ = ρ := by
  rw [scaNextPenalty_def, ite_eq_right_iff]
  intro ⟨_, h1, _⟩
  exact absurd h (not_le_of_gt h1)

theorem scaNextPenalty_eq_of_sufficient_decrease (ρMax γρ ηρ epsGap : ℝ) (k : ℕ)
    {rPrev rCurr : EReal} (h : rCurr ≤ (ηρ : EReal) * rPrev) (ρ : ℝ) :
    scaNextPenalty ρMax γρ ηρ epsGap k rPrev rCurr ρ = ρ := by
  rw [scaNextPenalty_def, ite_eq_right_iff]
  intro ⟨_, _, h2⟩
  exact absurd h (not_le_of_gt h2)

/-- One exact SCA subproblem step of Algorithm 1 (`alg:fy_sca` `L885-893`) at penalty $\rho$. -/
def IsFYSCAAlgorithmStep {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (zPrev zNext : SCAVarSpace Hubs Idx Delta) : Prop :=
  IsMinOn (scaSubproblemObj Q q X lam D F ρ zPrev.fst zPrev.snd) Set.univ zNext

theorem isFYSCAAlgorithmStep_def {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (zPrev zNext : SCAVarSpace Hubs Idx Delta) :
    IsFYSCAAlgorithmStep Q q X lam D F ρ zPrev zNext =
      IsMinOn (scaSubproblemObj Q q X lam D F ρ zPrev.fst zPrev.snd) Set.univ zNext := rfl

@[simp]
theorem isFYSCAAlgorithmStep_iff {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {F : HubResponseSpace Hubs Idx → Delta → ℝ} {ρ : ℝ}
    {zPrev zNext : SCAVarSpace Hubs Idx Delta} :
    IsFYSCAAlgorithmStep Q q X lam D F ρ zPrev zNext ↔
      IsMinOn (scaSubproblemObj Q q X lam D F ρ zPrev.fst zPrev.snd) Set.univ zNext := Iff.rfl

/-- Sequence generated by Algorithm 1 (`alg:fy_sca`) with penalty schedule `ρSeq : ℕ → ℝ`. -/
def IsFYSCASequence {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρSeq : ℕ → ℝ)
    (z : ℕ → SCAVarSpace Hubs Idx Delta) : Prop :=
  ∀ k : ℕ, IsFYSCAAlgorithmStep Q q X lam D F (ρSeq k) (z k) (z (k + 1))

theorem isFYSCASequence_def {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρSeq : ℕ → ℝ)
    (z : ℕ → SCAVarSpace Hubs Idx Delta) :
    IsFYSCASequence Q q X lam D F ρSeq z =
      (∀ k : ℕ, IsFYSCAAlgorithmStep Q q X lam D F (ρSeq k) (z k) (z (k + 1))) := rfl

@[simp]
theorem isFYSCASequence_iff {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {F : HubResponseSpace Hubs Idx → Delta → ℝ} {ρSeq : ℕ → ℝ}
    {z : ℕ → SCAVarSpace Hubs Idx Delta} :
    IsFYSCASequence Q q X lam D F ρSeq z ↔
      ∀ k : ℕ, IsFYSCAAlgorithmStep Q q X lam D F (ρSeq k) (z k) (z (k + 1)) := Iff.rfl

/-- With fixed $\rho > 0$ and affine $\lambda_i$, a sequence generated by Algorithm 1 (`alg:fy_sca`)
is identical to an `Optimization.IsDCASequence` for `(penalizedG, penalizedH)`. -/
theorem isFYSCASequence_const_iff_isDCASequence {Hubs Delta : Type*} [Fintype Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [CompleteSpace Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (z : ℕ → SCAVarSpace Hubs Idx Delta) :
    IsFYSCASequence Q q X (fun i δ ↦ lam i δ) D F (fun _ ↦ ρ) z ↔
      Optimization.IsDCASequence
        (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
        (penalizedH (fun i δ ↦ lam i δ) ρ)
        (gradient (penalizedH (fun i δ ↦ lam i δ) ρ)) z := by
  have heq : ∀ k : ℕ,
      scaSubproblemObj Q q X (fun i δ ↦ lam i δ) D F ρ (z k).fst (z k).snd =
        Optimization.dcMajorizer
          (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
          (penalizedH (fun i δ ↦ lam i δ) ρ)
          (gradient (penalizedH (fun i δ ↦ lam i δ) ρ)) (z k) := fun k ↦ by
    ext w
    exact (dcMajorizer_penalized_eq_scaSubproblemObj Q q X h1 lam D F hρ (z k) w).symm
  simp only [isFYSCASequence_iff, isFYSCAAlgorithmStep_iff, Optimization.isDCASequence_iff, heq]

private lemma penalizedG_ne_top_of_mem {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {F : HubResponseSpace Hubs Idx → Delta → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : SCAVarSpace Hubs Idx Delta} (hzD : z.snd ∈ D) (hzX : ∀ i, z.fst i ∈ X i)
    (hzreg : ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (-lam i z.snd) ≠ ⊤) :
    penalizedG Q q X lam D F ρ z ≠ ⊤ := by
  rw [penalizedG_def, VariationalAnalysis.charIndicator_of_mem hzD, add_zero]
  have hsum_top : (∑ i : Hubs, dcPlus (phiExtended (Q i) (q i) (X i))
      (z.fst i) (lam i z.snd)) ≠ ⊤ :=
    Finset.sum_induction _ (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
      fun i _ ↦ dcPlus_ne_top_of_mem (hzX i) (hzreg i)
  exact EReal.add_ne_top (EReal.coe_ne_top _) (ereal_coe_mul_ne_top_sca hρ hsum_top)

/-- **Stationarity of limit points (`prop:stationarity`, `L980-987`)**: when `ρ_k = ρ > 0` is
fixed, the penalized initial sublevel set `{z | penalizedExtendedObj ... z ≤ ... (z 0)}` is
compact, `(x_0, δ_0)` lies in the effective domain, and the SCA subproblems are solved exactly,
every accumulation point `zStar` of the Algorithm 1 sequence is a DC critical point of the
penalized DC problem `(penalizedG, penalizedH)`. -/
theorem prop_stationarity_cluster {Hubs Delta : Type*} [Fintype Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [CompleteSpace Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    (hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → SCAVarSpace Hubs Idx Delta}
    (hz : IsFYSCASequence Q q X (fun i δ ↦ lam i δ) D F (fun _ ↦ ρ) z)
    (hz0_D : (z 0).snd ∈ D) (hz0_X : ∀ i, (z 0).fst i ∈ X i)
    (hz0_reg : ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (-lam i (z 0).snd) ≠ ⊤)
    (hsub : IsCompact {w : SCAVarSpace Hubs Idx Delta |
      penalizedExtendedObj Q q X (fun i δ ↦ lam i δ) D F ρ w ≤
        penalizedExtendedObj Q q X (fun i δ ↦ lam i δ) D F ρ (z 0)})
    {zStar : SCAVarSpace Hubs Idx Delta} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar)) :
    Optimization.IsDCCriticalPoint
      (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
      (penalizedH (fun i δ ↦ lam i δ) ρ) zStar := by
  have hG := inGamma0_penalizedG h1 lam hD_ne hD_cl hD_conv hF_conv hF_cont hρ
    ⟨(z 0).fst, (z 0).snd, hz0_D, fun i ↦ ⟨hz0_X i, hz0_reg i⟩⟩
  have hH_conv := convexOn_penalizedH lam hρ.le
  have hH_diff := differentiable_penalizedH lam ρ
  have hdca := (isFYSCASequence_const_iff_isDCASequence h1 lam D F hρ z).1 hz
  have hG0 := penalizedG_ne_top_of_mem (F := F) hρ.le hz0_D hz0_X hz0_reg
  have hsub' : IsCompact {w : SCAVarSpace Hubs Idx Delta |
      Optimization.dcObj (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
          (penalizedH (fun i δ ↦ lam i δ) ρ) w ≤
        Optimization.dcObj (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
          (penalizedH (fun i δ ↦ lam i δ) ρ) (z 0)} := by
    simpa only [penalizedExtendedObj_eq_dcObj Q q X h1 _ D F hρ] using hsub
  exact Optimization.isDCCriticalPoint_of_tendsto_isDCASequence_sublevel
    hG hH_conv hH_diff hdca hG0 hsub' hφ hz_lim

/-- **Existence of a DC critical cluster point (`prop:stationarity`)**: under compact initial
sublevel sets and fixed penalty $\rho > 0$, any Algorithm 1 sequence admits a convergent subsequence
whose limit is a DC critical point of `(penalizedG, penalizedH)`. -/
theorem exists_cluster_critical_of_compact_sublevel {Hubs Delta : Type*} [Fintype Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta]
    [InnerProductSpace ℝ Delta] [CompleteSpace Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta →ᴬ[ℝ] EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    {F : HubResponseSpace Hubs Idx → Delta → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    (hF_cont : Continuous (fun z : SCAVarSpace Hubs Idx Delta ↦ F z.fst z.snd))
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → SCAVarSpace Hubs Idx Delta}
    (hz : IsFYSCASequence Q q X (fun i δ ↦ lam i δ) D F (fun _ ↦ ρ) z)
    (hz0_D : (z 0).snd ∈ D) (hz0_X : ∀ i, (z 0).fst i ∈ X i)
    (hz0_reg : ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (-lam i (z 0).snd) ≠ ⊤)
    (hsub : IsCompact {w : SCAVarSpace Hubs Idx Delta |
      penalizedExtendedObj Q q X (fun i δ ↦ lam i δ) D F ρ w ≤
        penalizedExtendedObj Q q X (fun i δ ↦ lam i δ) D F ρ (z 0)}) :
    ∃ (zStar : SCAVarSpace Hubs Idx Delta) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar) ∧
      Optimization.IsDCCriticalPoint
        (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
        (penalizedH (fun i δ ↦ lam i δ) ρ) zStar := by
  have hG := inGamma0_penalizedG h1 lam hD_ne hD_cl hD_conv hF_conv hF_cont hρ
    ⟨(z 0).fst, (z 0).snd, hz0_D, fun i ↦ ⟨hz0_X i, hz0_reg i⟩⟩
  have hH_conv := convexOn_penalizedH lam hρ.le
  have hH_diff := differentiable_penalizedH lam ρ
  have hdca := (isFYSCASequence_const_iff_isDCASequence h1 lam D F hρ z).1 hz
  have hG0 := penalizedG_ne_top_of_mem (F := F) hρ.le hz0_D hz0_X hz0_reg
  have hsub' : IsCompact {w : SCAVarSpace Hubs Idx Delta |
      Optimization.dcObj (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
          (penalizedH (fun i δ ↦ lam i δ) ρ) w ≤
        Optimization.dcObj (penalizedG Q q X (fun i δ ↦ lam i δ) D F ρ)
          (penalizedH (fun i δ ↦ lam i δ) ρ) (z 0)} := by
    simpa only [penalizedExtendedObj_eq_dcObj Q q X h1 _ D F hρ] using hsub
  exact Optimization.exists_tendsto_isDCCriticalPoint_of_isCompact_sublevel
    hG hH_conv hH_diff hdca hG0 hsub'

end AlgorithmAndStationarity

end Papers.arxiv_2607_03359
