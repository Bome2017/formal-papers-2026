module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_01649.ConvexTools
public import Papers.arxiv_2601_01649.MinimaxDefs
public import Papers.arxiv_2601_01649.MinimaxOneStage
public import Papers.arxiv_2601_01649.MinimaxSplit
public import Papers.arxiv_2601_01649.ProbabilityTools
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Stage CyCp-Minimax Convergence Theorem (Theorem 1 / `thm:coda_plus`)

This module proves Theorem 1 (`thm:coda_plus`, `main.tex:905-911, 1672-1875`) for Algorithm 2
(CyCp-Minimax) under `MinimaxAssumptions` (Assumption 1) and full-group participation (`M = G₀`):

* `cycpMinimax_weak_convex_pl_bound`: Eq. (`local:nemi_thm_partial_P_s_2`, `main.tex:1675-1706`).
* `cycpMinimax_stage_grad_sq_le_gap`: Eq. (`local:nemi_thm_P_smooth_1`, `main.tex:1728-1732`).
* `cycpMinimax_single_stage_contraction`: Eq. (`equ:codaplus:recursiveDelta`, `main.tex:1714-1785`).
* `cycpMinimax_recursive_potential`: multi-stage potential bound (`main.tex:1787-1814`).
* `cycpMinimax_convergence`: Theorem 1 (`thm:coda_plus`) guaranteeing
  `𝔼[φ(v_S) - φ(v*_φ)] ≤ ε` after an explicit closed-form stage count `S`.
* `cycpMinimax_iteration_complexity` and `cycpMinimax_communication_complexity`:
  explicit `Õ(L̂ / (μ² M ε))` iteration complexity and `Õ(K / (μ^{3/2} ε^{1/2}))` communication
  complexity (`main.tex:910, 1830-1874`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace

section StageContraction

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Stage envelope smoothness constant `L̂ = L + 2 ℓ` (`main.tex:907, 1728`). -/
def cycpMinimaxLHat (ℓ L : NNReal) : ℝ :=
  (L : ℝ) + 2 * (ℓ : ℝ)

/-- Contraction denominator constant `c = 4 ℓ + (248 / 53) L̂` (`main.tex:1751`). -/
noncomputable def cycpMinimaxCConst (ℓ L : NNReal) : ℝ :=
  4 * (ℓ : ℝ) + (248 / 53 : ℝ) * cycpMinimaxLHat ℓ L

/-- Stage Lyapunov potential `Δ_s(v, α) = (φ(v) - φ(v*)) + (8 L̂ / (53 c)) Gap_v(v, α)`
(`main.tex:1779`). -/
noncomputable def cycpMinimaxPotential (P : FederatedMinimaxObj V Z) (ℓ L : NNReal)
    (vStar v : V) (α : ℝ) : ℝ :=
  (P.phi v - P.phi vStar) +
    (8 * cycpMinimaxLHat ℓ L / (53 * cycpMinimaxCConst ℓ L)) *
      FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v (2 * (ℓ : ℝ))) v α

/-- Formula for `cycpMinimaxLHat`. -/
theorem cycpMinimaxLHat_eq (ℓ L : NNReal) : cycpMinimaxLHat ℓ L = (L : ℝ) + 2 * (ℓ : ℝ) := by rfl

/-- Formula for `cycpMinimaxCConst`. -/
theorem cycpMinimaxCConst_eq (ℓ L : NNReal) :
    cycpMinimaxCConst ℓ L = 4 * (ℓ : ℝ) + (248 / 53 : ℝ) * cycpMinimaxLHat ℓ L := by rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Formula for `cycpMinimaxPotential`. -/
theorem cycpMinimaxPotential_eq (P : FederatedMinimaxObj V Z) (ℓ L : NNReal)
    (vStar v : V) (α : ℝ) :
    cycpMinimaxPotential P ℓ L vStar v α =
      (P.phi v - P.phi vStar) +
        (8 * cycpMinimaxLHat ℓ L / (53 * cycpMinimaxCConst ℓ L)) *
          FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v (2 * (ℓ : ℝ))) v α := by rfl

/-- Stage duality gap is always nonnegative under `MinimaxAssumptions`. -/
theorem stageGap_nonneg {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center v : V) (α : ℝ) :
    0 ≤ FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center (2 * (ℓ : ℝ))) v α := by
  obtain ⟨vHat, hv⟩ := hA.best_v_stage_exists center α
  obtain ⟨αHat, hα⟩ := hA.best_alpha_exists v
  have hα' : IsMaxOn (P.stageGlobalObj center (2 * (ℓ : ℝ)) v) Set.univ αHat := fun a _ => by
    change P.stageGlobalObj center (2 * (ℓ : ℝ)) v a ≤
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v αHat
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left (hα (Set.mem_univ a)) ((2 * (ℓ : ℝ) / 2) * ‖v - center‖ ^ 2)
  rw [FederatedMinimaxObj.minimaxGap_eq_of_extr hα' hv]
  have h1 : P.stageGlobalObj center (2 * (ℓ : ℝ)) vHat α ≤
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v α := hv (Set.mem_univ v)
  have h2 : P.stageGlobalObj center (2 * (ℓ : ℝ)) v α ≤
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v αHat := hα' (Set.mem_univ α)
  linarith

/-- The stage potential dominates primal suboptimality: `φ(v) - φ(v*) ≤ Δ(v, α)`. -/
theorem phi_sub_le_cycpMinimaxPotential {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (vStar v : V) (α : ℝ) :
    P.phi v - P.phi vStar ≤ cycpMinimaxPotential P ℓ L vStar v α := by
  rw [cycpMinimaxPotential_eq]
  have hLHat : 0 < cycpMinimaxLHat ℓ L := by
    rw [cycpMinimaxLHat_eq]; linarith [hA.hL_pos, hA.hℓ_pos]
  have hcPos : 0 < cycpMinimaxCConst ℓ L := by
    rw [cycpMinimaxCConst_eq]; linarith [hA.hℓ_pos]
  have hgap := stageGap_nonneg hA v v α
  have hterm : 0 ≤ (8 * cycpMinimaxLHat ℓ L / (53 * cycpMinimaxCConst ℓ L)) *
      FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v (2 * (ℓ : ℝ))) v α :=
    mul_nonneg (by positivity) hgap
  linarith

/-- The stage potential is nonnegative whenever `vStar` minimizes `φ`. -/
theorem cycpMinimaxPotential_nonneg {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    {vStar : V} (hvStar : IsMinOn P.phi Set.univ vStar) (v : V) (α : ℝ) :
    0 ≤ cycpMinimaxPotential P ℓ L vStar v α := by
  have h1 : 0 ≤ P.phi v - P.phi vStar := sub_nonneg.mpr (hvStar (Set.mem_univ v))
  linarith [phi_sub_le_cycpMinimaxPotential hA vStar v α]

/-- Weak-convexity plus `μ`-PL inequality (`local:nemi_thm_partial_P_s_2`, `main.tex:1675-1706`):
`(4 ℓ + 2 μ) (φ(v_s) - φ(v*)) - 4 ℓ (φ(v_{s-1}) - φ(v*)) ≤ ‖∇ φ_s(v_s)‖²`. -/
theorem cycpMinimax_weak_convex_pl_bound {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    {vStar : V} (hvStar : IsMinOn P.phi Set.univ vStar) (vPrev vCurr : V) :
    (4 * (ℓ : ℝ) + 2 * μ) * (P.phi vCurr - P.phi vStar) -
      4 * (ℓ : ℝ) * (P.phi vPrev - P.phi vStar) ≤
      ‖gradient (P.stagePhi vPrev (2 * (ℓ : ℝ))) vCurr‖ ^ 2 := by
  have hℓpos := hA.hℓ_pos
  -- First-order weak-convexity inequality for `φ` at `vCurr` evaluated at `vPrev`:
  have hwc : P.phi vCurr + ⟪gradient P.phi vCurr, vPrev - vCurr⟫ -
      ((ℓ : ℝ) / 2) * ‖vPrev - vCurr‖ ^ 2 ≤ P.phi vPrev := by
    have hsc0 : StrongConvexOn Set.univ 0 (fun v => P.phi v + ((ℓ : ℝ) / 2) * ‖v‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]
      simpa only [zero_div, zero_mul, sub_zero] using hA.phi_weaklyConvex
    have hgrad_quad : HasGradientAt (fun v : V => ((ℓ : ℝ) / 2) * ‖v‖ ^ 2)
        ((ℓ : ℝ) • vCurr) vCurr := by
      simpa only [sub_zero] using hasGradientAt_half_mul_norm_sub_sq (ℓ : ℝ) (0 : V) vCurr
    have hgrad := hasGradientAt_add (hA.phi_smooth.hasGradientAt vCurr) hgrad_quad
    have h := hsc0.add_inner_add_le_of_hasGradientAt (Set.mem_univ vCurr)
      (Set.mem_univ vPrev) hgrad
    have hquad : ‖vPrev - vCurr‖ ^ 2 = ‖vPrev‖ ^ 2 - 2 * ⟪vCurr, vPrev⟫ + ‖vCurr‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hinner : ⟪gradient P.phi vCurr + (ℓ : ℝ) • vCurr, vPrev - vCurr⟫ =
        ⟪gradient P.phi vCurr, vPrev - vCurr⟫ + (ℓ : ℝ) * (⟪vCurr, vPrev⟫ - ‖vCurr‖ ^ 2) := by
      rw [inner_add_left, real_inner_smul_left, inner_sub_right (x := vCurr),
        real_inner_self_eq_norm_sq]
    simp only [zero_div, zero_mul, add_zero] at h
    rw [hinner] at h
    rw [hquad]
    linarith
  -- Express `vPrev - vCurr` in terms of `g_s = ∇ φ_s(vCurr)` and `g = ∇ φ(vCurr)`:
  set g : V := gradient P.phi vCurr
  set gs : V := gradient (P.stagePhi vPrev (2 * (ℓ : ℝ))) vCurr
  have hgs : gs = g + (2 * (ℓ : ℝ)) • (vCurr - vPrev) := by
    have hfun : P.stagePhi vPrev (2 * (ℓ : ℝ)) =
        fun v => P.phi v + ((2 * (ℓ : ℝ)) / 2) * ‖v - vPrev‖ ^ 2 := by
      ext v; exact P.stagePhi_eq vPrev (2 * (ℓ : ℝ)) v
    dsimp only [gs]
    rw [hfun]
    exact gradient_add_prox hA.phi_smooth.differentiable (2 * (ℓ : ℝ)) vPrev vCurr
  have hdiff : vPrev - vCurr = -((2 * (ℓ : ℝ))⁻¹ • (gs - g)) := by
    have h1 : (2 * (ℓ : ℝ)) • (vCurr - vPrev) = gs - g := by rw [hgs]; abel
    have h2 : vCurr - vPrev = (2 * (ℓ : ℝ))⁻¹ • (gs - g) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    calc vPrev - vCurr = -(vCurr - vPrev) := by abel
      _ = -((2 * (ℓ : ℝ))⁻¹ • (gs - g)) := by rw [h2]
  have hinner_id : ⟪g, vPrev - vCurr⟫ - ((ℓ : ℝ) / 2) * ‖vPrev - vCurr‖ ^ 2 =
      -(1 / (8 * (ℓ : ℝ))) * ‖gs‖ ^ 2 - (1 / (4 * (ℓ : ℝ))) * ⟪gs, g⟫ +
      (3 / (8 * (ℓ : ℝ))) * ‖g‖ ^ 2 := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm g gs]
    field_simp [hℓpos.ne']
    ring
  have hcs : ⟪gs, g⟫ ≤ (1 / 2 : ℝ) * (‖gs‖ ^ 2 + ‖g‖ ^ 2) := by
    have h := inner_le_young gs g (c := 1) one_pos
    linarith
  have hpl : μ * (P.phi vCurr - P.phi vStar) ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 :=
    (hA.phi_pl vStar hvStar).apply vCurr
  have hstep : P.phi vCurr - P.phi vPrev ≤
      (1 / (4 * (ℓ : ℝ))) * ‖gs‖ ^ 2 - (1 / (4 * (ℓ : ℝ))) * ‖g‖ ^ 2 := by
    have hcs' : (1 / (4 * (ℓ : ℝ))) * ⟪gs, g⟫ ≤
        (1 / (8 * (ℓ : ℝ))) * ‖gs‖ ^ 2 + (1 / (8 * (ℓ : ℝ))) * ‖g‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / (4 * (ℓ : ℝ)))
      have heq : (1 / (4 * (ℓ : ℝ))) * ((1 / 2 : ℝ) * (‖gs‖ ^ 2 + ‖g‖ ^ 2)) =
          (1 / (8 * (ℓ : ℝ))) * ‖gs‖ ^ 2 + (1 / (8 * (ℓ : ℝ))) * ‖g‖ ^ 2 := by ring
      linarith
    have hcomb : (1 / (8 * (ℓ : ℝ))) * ‖gs‖ ^ 2 + (1 / (8 * (ℓ : ℝ))) * ‖gs‖ ^ 2 =
        (1 / (4 * (ℓ : ℝ))) * ‖gs‖ ^ 2 := by ring
    have hcomb2 : (3 / (8 * (ℓ : ℝ))) * ‖g‖ ^ 2 - (1 / (8 * (ℓ : ℝ))) * ‖g‖ ^ 2 =
        (1 / (4 * (ℓ : ℝ))) * ‖g‖ ^ 2 := by ring
    linarith
  have hmul4 : 4 * (ℓ : ℝ) * (P.phi vCurr - P.phi vPrev) ≤ ‖gs‖ ^ 2 - ‖g‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 4 * (ℓ : ℝ))
    have hcancel : 4 * (ℓ : ℝ) * ((1 / (4 * (ℓ : ℝ))) * ‖gs‖ ^ 2 -
        (1 / (4 * (ℓ : ℝ))) * ‖g‖ ^ 2) = ‖gs‖ ^ 2 - ‖g‖ ^ 2 := by
      field_simp [hℓpos.ne']
    linarith
  linarith

/-- Self-boundedness of the stage primal envelope gradient by the stage duality gap
(`local:nemi_thm_P_smooth_1`, `main.tex:1728-1732`):
`‖∇ φ_s(v)‖² ≤ 2 L̂ Gap_s(v, α)`. -/
theorem cycpMinimax_stage_grad_sq_le_gap {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center v : V) (α : ℝ) :
    ‖gradient (P.stagePhi center (2 * (ℓ : ℝ))) v‖ ^ 2 ≤
      2 * cycpMinimaxLHat ℓ L *
        FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center (2 * (ℓ : ℝ))) v α := by
  obtain ⟨vHat, hv⟩ := hA.best_v_stage_exists center α
  obtain ⟨αHat, hα⟩ := hA.best_alpha_exists v
  have hα' : IsMaxOn (P.stageGlobalObj center (2 * (ℓ : ℝ)) v) Set.univ αHat := fun a _ => by
    change P.stageGlobalObj center (2 * (ℓ : ℝ)) v a ≤
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v αHat
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left (hα (Set.mem_univ a)) ((2 * (ℓ : ℝ) / 2) * ‖v - center‖ ^ 2)
  have hlow : ∀ u : V, P.stageGlobalObj center (2 * (ℓ : ℝ)) vHat α ≤
      P.stagePhi center (2 * (ℓ : ℝ)) u := fun u => by
    obtain ⟨αu, hαu⟩ := hA.best_alpha_exists u
    have h1 : P.stageGlobalObj center (2 * (ℓ : ℝ)) vHat α ≤
        P.stageGlobalObj center (2 * (ℓ : ℝ)) u α := hv (Set.mem_univ u)
    have h2 : P.globalObj u α ≤ P.phi u := by
      rw [P.phi_eq]
      exact le_ciSup ⟨P.globalObj u αu, fun _ ⟨a', ha'⟩ => ha' ▸ hαu (Set.mem_univ a')⟩ α
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq] at h1
    rw [P.stageGlobalObj_eq, P.stagePhi_eq]
    linarith
  have hnes := (hA.stagePhi_isSmooth center).norm_gradient_sq_le hlow v
  have hphi_sup : P.stagePhi center (2 * (ℓ : ℝ)) v =
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v αHat := by
    rw [P.stagePhi_eq, P.stageGlobalObj_eq, P.phi_eq]
    have hsup : ⨆ a : ℝ, P.globalObj v a = P.globalObj v αHat := by
      refine le_antisymm (ciSup_le fun a => hα (Set.mem_univ a)) ?_
      exact le_ciSup ⟨P.globalObj v αHat, fun _ ⟨a', ha'⟩ => ha' ▸ hα (Set.mem_univ a')⟩ αHat
    rw [hsup]
  rw [FederatedMinimaxObj.minimaxGap_eq_of_extr hα' hv, ← hphi_sup]
  have hcoe : ((L + 2 * ℓ : NNReal) : ℝ) = cycpMinimaxLHat ℓ L := by
    rw [cycpMinimaxLHat_eq]; push_cast; ring
  rw [hcoe] at hnes
  exact hnes

/-- Single-stage Lyapunov contraction (`equ:codaplus:recursiveDelta`, `main.tex:1714-1785`):
for one OSFM stage from `(v₀, α₀)` with `M = G₀`, `μ ≤ L̂`, `η T μ₂ ≥ 212`, and drift bound
`≤ η σ² / M`, the expected stage potential contracts by `c / (c + 2 μ)`. -/
theorem cycpMinimax_single_stage_contraction {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (hμ_le : μ ≤ cycpMinimaxLHat ℓ L) {vStar : V} (hvStar : IsMinOn P.phi Set.univ vStar)
    (η G : ℝ) {E I : ℕ} (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (hT : 212 ≤ η * ((E : ℝ) * (P.K : ℝ) * (I : ℝ)) * μ₂)
    (hdrift : (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
      36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 ≤ η * σ ^ 2 / (P.M : ℝ))
    (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P v₀ (2 * (ℓ : ℝ)) η E I G v₀ α₀) :
    let LHat := cycpMinimaxLHat ℓ L
    let c := cycpMinimaxCConst ℓ L
    pmfExpInf (P.osfmOutputPMF v₀ (2 * (ℓ : ℝ)) η E I hA.hMG v₀ α₀)
      (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) ≤
      (c / (c + 2 * μ)) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
      (32 * η * LHat * σ ^ 2) / ((c + 2 * μ) * (P.M : ℝ)) := by
  intro LHat c
  set γ : ℝ := 2 * (ℓ : ℝ)
  set p := P.osfmOutputPMF v₀ γ η E I hA.hMG v₀ α₀
  have hp : p.support.Finite := P.support_finite_osfmOutputPMF v₀ γ η E I hA.hMG v₀ α₀
  have hℓpos := hA.hℓ_pos
  have hLpos := hA.hL_pos
  have hμpos := hA.hμ_pos
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hLHat : 0 < LHat := by simp only [LHat, cycpMinimaxLHat_eq]; linarith
  have hcPos : 0 < c := by simp only [c, cycpMinimaxCConst_eq]; linarith
  have hc2μ : 0 < c + 2 * μ := by linarith
  -- Step 1: One-stage duality gap bound (`main.tex:1720-1725`):
  set gap0 := FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v₀ γ) v₀ α₀
  set Egap_s :=
    pmfExpInf p (fun st => FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v₀ γ) st.1 st.2)
  set Egap_next :=
    pmfExpInf p (fun st => FederatedMinimaxObj.minimaxGap (P.stageGlobalObj st.1 γ) st.1 st.2)
  set Ephi_next := pmfExpInf p (fun st => P.phi st.1 - P.phi vStar)
  have hgap0_nn : 0 ≤ gap0 := stageGap_nonneg hA v₀ v₀ α₀
  have hEgap_s_nn : 0 ≤ Egap_s := by
    have h0 : pmfExpInf p (fun _ => (0 : ℝ)) ≤ Egap_s :=
      pmfExpInf_mono p hp fun st _ => stageGap_nonneg hA v₀ st.1 st.2
    rwa [pmfExpInf_const p hp] at h0
  have hEgap_next_nn : 0 ≤ Egap_next := by
    have h0 : pmfExpInf p (fun _ => (0 : ℝ)) ≤ Egap_next :=
      pmfExpInf_mono p hp fun st _ => stageGap_nonneg hA st.1 st.1 st.2
    rwa [pmfExpInf_const p hp] at h0
  have hgap_bound : Egap_s ≤ 4 * η * σ ^ 2 / (P.M : ℝ) + (1 / 53 : ℝ) * (gap0 + Egap_s) := by
    have h1 := osfm_one_stage_gap_fullGroup hA hfull v₀ η G hE hI hη hstep v₀ α₀ hG
    dsimp only at h1
    have hcoef : 4 / (η * ((E : ℝ) * (P.K : ℝ) * (I : ℝ)) * μ₂) ≤ 1 / 53 := by
      have hpos : 0 < η * ((E : ℝ) * (P.K : ℝ) * (I : ℝ)) * μ₂ := by linarith
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 53)]
      linarith
    have hprod : (4 / (η * ((E : ℝ) * (P.K : ℝ) * (I : ℝ)) * μ₂)) * (gap0 + Egap_s) ≤
        (1 / 53 : ℝ) * (gap0 + Egap_s) :=
      mul_le_mul_of_nonneg_right hcoef (by linarith)
    have h4sig : η * σ ^ 2 / (P.M : ℝ) + 3 * η * σ ^ 2 / (P.M : ℝ) =
        4 * η * σ ^ 2 / (P.M : ℝ) := by ring
    linarith
  -- Step 2: Expected stage gradient norm bound (`main.tex:1732-1748`):
  have hgrad_exp : pmfExpInf p (fun st => ‖gradient (P.stagePhi v₀ γ) st.1‖ ^ 2) ≤
      2 * LHat * (16 * η * σ ^ 2 / (P.M : ℝ) + (4 / 53 : ℝ) * gap0 -
        (93 / 530 : ℝ) * Egap_next - (124 / 53 : ℝ) * (Ephi_next - (P.phi v₀ - P.phi vStar))) := by
    have hnes : pmfExpInf p (fun st => ‖gradient (P.stagePhi v₀ γ) st.1‖ ^ 2) ≤
        2 * LHat * Egap_s := by
      have h := pmfExpInf_mono p hp fun st _ => cycpMinimax_stage_grad_sq_le_gap hA v₀ st.1 st.2
      rwa [pmfExpInf_const_mul p hp] at h
    have hyan5 : (3 / 50 : ℝ) * Egap_next + (4 / 5 : ℝ) * (Ephi_next - (P.phi v₀ - P.phi vStar)) ≤
        Egap_s := by
      have h := pmfExpInf_mono p hp fun st _ => yan_lemma5_gap_lower_bound hA v₀ st.1 st.2
      have hrew : pmfExpInf p (fun st =>
            (3 / 50 : ℝ) * FederatedMinimaxObj.minimaxGap (P.stageGlobalObj st.1 γ) st.1 st.2 +
              (4 / 5 : ℝ) * (P.phi st.1 - P.phi v₀)) =
          (3 / 50 : ℝ) * Egap_next + (4 / 5 : ℝ) * (Ephi_next - (P.phi v₀ - P.phi vStar)) := by
        rw [pmfExpInf_add p hp, pmfExpInf_const_mul p hp, pmfExpInf_const_mul p hp]
        congr 2
        have hsub : (fun st : V × ℝ => P.phi st.1 - P.phi v₀) =
            fun st => (P.phi st.1 - P.phi vStar) + (-(P.phi v₀ - P.phi vStar)) := by
          ext st; ring
        rw [hsub, pmfExpInf_add p hp, pmfExpInf_const p hp]
        ring
      rw [hrew] at h
      exact h
    have h4m3 : Egap_s ≤ 16 * η * σ ^ 2 / (P.M : ℝ) + (4 / 53 : ℝ) * gap0 -
        (155 / 53 : ℝ) * Egap_s := by
      have h4 : 4 * (4 * η * σ ^ 2 / (P.M : ℝ)) = 16 * η * σ ^ 2 / (P.M : ℝ) := by ring
      linarith
    have hcomb : Egap_s ≤ 16 * η * σ ^ 2 / (P.M : ℝ) + (4 / 53 : ℝ) * gap0 -
        (93 / 530 : ℝ) * Egap_next - (124 / 53 : ℝ) * (Ephi_next - (P.phi v₀ - P.phi vStar)) := by
      linarith
    nlinarith
  -- Step 3: Expected weak-convex + PL inequality (`main.tex:1704`):
  have hpl_exp : (4 * (ℓ : ℝ) + 2 * μ) * Ephi_next - 4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar) ≤
      pmfExpInf p (fun st => ‖gradient (P.stagePhi v₀ γ) st.1‖ ^ 2) := by
    have h := pmfExpInf_mono p hp fun st _ => cycpMinimax_weak_convex_pl_bound hA hvStar v₀ st.1
    have hrew : pmfExpInf p (fun st =>
          (4 * (ℓ : ℝ) + 2 * μ) * (P.phi st.1 - P.phi vStar) -
            4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar)) =
        (4 * (ℓ : ℝ) + 2 * μ) * Ephi_next - 4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar) := by
      have hsub : (fun st : V × ℝ =>
            (4 * (ℓ : ℝ) + 2 * μ) * (P.phi st.1 - P.phi vStar) -
              4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar)) =
          fun st => (4 * (ℓ : ℝ) + 2 * μ) * (P.phi st.1 - P.phi vStar) +
            (-(4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar))) := by
        ext st; ring
      rw [hsub, pmfExpInf_add p hp, pmfExpInf_const_mul p hp, pmfExpInf_const p hp]
      ring
    rw [hrew] at h
    exact h
  -- Step 4: Coefficient check `(c + 2 μ) * (8 L̂ / (53 c)) ≤ (93 / 265) L̂` (`main.tex:1765`):
  have hcoef_gap : (c + 2 * μ) * (8 * LHat / (53 * c)) ≤ (93 / 265 : ℝ) * LHat := by
    have hc_ge : (248 / 53 : ℝ) * LHat ≤ c := by
      simp only [c, cycpMinimaxCConst_eq]; linarith
    have h1 : (c + 2 * μ) * (8 * LHat / (53 * c)) =
        (8 / 53 : ℝ) * LHat + (16 * μ * LHat) / (53 * c) := by
      field_simp [hcPos.ne']; ring
    have h2 : (16 * μ * LHat) / (53 * c) ≤ (16 / 248 : ℝ) * LHat := by
      rw [div_le_iff₀ (by positivity)]
      have h53c : 248 * LHat ≤ 53 * c := by linarith
      nlinarith
    rw [h1]
    linarith
  -- Step 5: Combine into potential recursion (`main.tex:1772-1782`):
  have hcomb : (c + 2 * μ) * Ephi_next + (93 / 265 : ℝ) * LHat * Egap_next ≤
      c * (P.phi v₀ - P.phi vStar) + (8 * LHat / 53) * gap0 +
        32 * η * LHat * σ ^ 2 / (P.M : ℝ) := by
    have hc_def : c = 4 * (ℓ : ℝ) + (248 / 53 : ℝ) * LHat := cycpMinimaxCConst_eq ℓ L
    have hexp : 2 * LHat * (16 * η * σ ^ 2 / (P.M : ℝ) + (4 / 53 : ℝ) * gap0 -
          (93 / 530 : ℝ) * Egap_next - (124 / 53 : ℝ) * (Ephi_next - (P.phi v₀ - P.phi vStar))) =
        32 * η * LHat * σ ^ 2 / (P.M : ℝ) + (8 * LHat / 53) * gap0 -
          (93 / 265 : ℝ) * LHat * Egap_next -
          (248 / 53 : ℝ) * LHat * (Ephi_next - (P.phi v₀ - P.phi vStar)) := by ring
    have hcE : (c + 2 * μ) * Ephi_next - c * (P.phi v₀ - P.phi vStar) =
        (4 * (ℓ : ℝ) + 2 * μ) * Ephi_next - 4 * (ℓ : ℝ) * (P.phi v₀ - P.phi vStar) +
          (248 / 53 : ℝ) * LHat * (Ephi_next - (P.phi v₀ - P.phi vStar)) := by
      rw [hc_def]; ring
    linarith
  have hpot_next : pmfExpInf p (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) =
      Ephi_next + (8 * LHat / (53 * c)) * Egap_next := by
    have heq : (fun st : V × ℝ => cycpMinimaxPotential P ℓ L vStar st.1 st.2) =
        fun st => (P.phi st.1 - P.phi vStar) +
          (8 * LHat / (53 * c)) *
            FederatedMinimaxObj.minimaxGap (P.stageGlobalObj st.1 γ) st.1 st.2 :=
      funext fun st => cycpMinimaxPotential_eq P ℓ L vStar st.1 st.2
    rw [heq, pmfExpInf_add p hp, pmfExpInf_const_mul p hp]
  have hpot_init : c * cycpMinimaxPotential P ℓ L vStar v₀ α₀ =
      c * (P.phi v₀ - P.phi vStar) + (8 * LHat / 53) * gap0 := by
    rw [cycpMinimaxPotential_eq]
    change c * ((P.phi v₀ - P.phi vStar) + (8 * LHat / (53 * c)) * gap0) = _
    field_simp [hcPos.ne']
  have hmain : (c + 2 * μ) * pmfExpInf p (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) ≤
      c * cycpMinimaxPotential P ℓ L vStar v₀ α₀ + 32 * η * LHat * σ ^ 2 / (P.M : ℝ) := by
    rw [hpot_next, hpot_init]
    have hle : (c + 2 * μ) * ((8 * LHat / (53 * c)) * Egap_next) ≤
        (93 / 265 : ℝ) * LHat * Egap_next := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef_gap hEgap_next_nn
    linarith
  have hdiv : pmfExpInf p (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) ≤
      (c * cycpMinimaxPotential P ℓ L vStar v₀ α₀ + 32 * η * LHat * σ ^ 2 / (P.M : ℝ)) /
        (c + 2 * μ) :=
    (le_div_iff₀' hc2μ).mpr hmain
  have halg : (c * cycpMinimaxPotential P ℓ L vStar v₀ α₀ + 32 * η * LHat * σ ^ 2 / (P.M : ℝ)) /
        (c + 2 * μ) =
      (c / (c + 2 * μ)) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
        (32 * η * LHat * σ ^ 2) / ((c + 2 * μ) * (P.M : ℝ)) := by
    field_simp [hc2μ.ne', hMpos.ne']
  linarith

end StageContraction

section MainTheorem

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Multi-stage potential bound (`main.tex:1787-1814`) for `S` stages of Algorithm 2 (CyCp-Minimax)
with exponentially decaying step sizes `η_s = η₀ exp(-s r)`, `r = 2 μ / (c + 2 μ)`. -/
theorem cycpMinimax_recursive_potential {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (hμ_le : μ ≤ cycpMinimaxLHat ℓ L) {vStar : V} (hvStar : IsMinOn P.phi Set.univ vStar)
    (η₀ G : ℝ) (hη₀ : 0 < η₀) (Es Is : ℕ → ℕ) (v₀ : V) (α₀ : ℝ) (S : ℕ)
    (hE : ∀ s < S, 1 ≤ Es s) (hI : ∀ s < S, 1 ≤ Is s)
    (hstep : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      ηs s * (P.K : ℝ) * (Is s : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (hT : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      212 ≤ ηs s * ((Es s : ℝ) * (P.K : ℝ) * (Is s : ℝ)) * μ₂)
    (hdrift : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * (ηs s) ^ 2 * (Is s : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 ≤ ηs s * σ ^ 2 / (P.M : ℝ))
    (hG : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      ∀ st ∈ (P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ s).support,
        OsfmStageGradBound P st.1 (2 * (ℓ : ℝ)) (ηs s) (Es s) (Is s) G st.1 st.2) :
    let LHat := cycpMinimaxLHat ℓ L
    let c := cycpMinimaxCConst ℓ L
    let r := 2 * μ / (c + 2 * μ)
    let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
    pmfExpInf (P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S)
      (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) ≤
      Real.exp (-(S : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
      (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
        Real.exp r * (S : ℝ) * Real.exp (-(S : ℝ) * r) := by
  intro LHat c r ηs
  have hℓpos := hA.hℓ_pos
  have hLpos := hA.hL_pos
  have hμpos := hA.hμ_pos
  have hLHat : 0 < LHat := by simp only [LHat, cycpMinimaxLHat_eq]; linarith
  have hcPos : 0 < c := by simp only [c, cycpMinimaxCConst_eq]; linarith
  have hc2μ : 0 < c + 2 * μ := by linarith
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hr_exp : c / (c + 2 * μ) ≤ Real.exp (-r) := by
    have h1 : c / (c + 2 * μ) = 1 + (-r) := by simp only [r]; field_simp [hc2μ.ne']; ring
    rw [h1]
    linarith [Real.add_one_le_exp (-r)]
  induction S with
  | zero =>
    rw [P.cycpMinimaxPMF_zero, pmfExpInf_pure]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, add_zero,
      le_refl]
  | succ k ih =>
    have hlt : ∀ j < k, j < k + 1 := fun j hj => Nat.lt_succ_of_lt hj
    have ihk := ih (fun j hj => hE j (hlt j hj)) (fun j hj => hI j (hlt j hj))
      (fun j hj => hstep j (hlt j hj)) (fun j hj => hT j (hlt j hj))
      (fun j hj => hdrift j (hlt j hj)) (fun j hj => hG j (hlt j hj))
    set pk := P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ k
    have hpk : pk.support.Finite := P.support_finite_cycpMinimaxPMF _ _ _ _ _ _ _ k
    rw [P.cycpMinimaxPMF_succ, pmfExpInf_bind_of_finite pk hpk _
      (fun st => P.support_finite_osfmOutputPMF _ _ _ _ _ _ _ _)]
    have hklt : k < k + 1 := Nat.lt_succ_self k
    have hηk : 0 < ηs k := mul_pos hη₀ (Real.exp_pos _)
    have hstage : ∀ st ∈ pk.support,
        pmfExpInf (P.osfmOutputPMF st.1 (2 * (ℓ : ℝ)) (ηs k) (Es k) (Is k) hA.hMG st.1 st.2)
          (fun out => cycpMinimaxPotential P ℓ L vStar out.1 out.2) ≤
        (c / (c + 2 * μ)) * cycpMinimaxPotential P ℓ L vStar st.1 st.2 +
          (32 * ηs k * LHat * σ ^ 2) / ((c + 2 * μ) * (P.M : ℝ)) := fun st hst =>
      cycpMinimax_single_stage_contraction hA hfull hμ_le hvStar (ηs k) G (hE k hklt) (hI k hklt)
        hηk (hstep k hklt) (hT k hklt) (hdrift k hklt) st.1 st.2 (hG k hklt st hst)
    have hmono := pmfExpInf_mono pk hpk hstage
    rw [pmfExpInf_add pk hpk, pmfExpInf_const_mul pk hpk, pmfExpInf_const pk hpk] at hmono
    have hpot_nn : 0 ≤ pmfExpInf pk (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) := by
      have h0 := pmfExpInf_mono pk hpk (fun st _ => cycpMinimaxPotential_nonneg hA hvStar st.1 st.2)
      rwa [pmfExpInf_const pk hpk] at h0
    have hmul_c : (c / (c + 2 * μ)) *
          pmfExpInf pk (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) ≤
        Real.exp (-r) * (Real.exp (-(k : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
          (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
            Real.exp r * (k : ℝ) * Real.exp (-(k : ℝ) * r)) := by
      calc (c / (c + 2 * μ)) *
            pmfExpInf pk (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2)
          ≤ Real.exp (-r) *
              pmfExpInf pk (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) :=
            mul_le_mul_of_nonneg_right hr_exp hpot_nn
        _ ≤ Real.exp (-r) * _ := mul_le_mul_of_nonneg_left ihk (Real.exp_pos _).le
    have hexp_succ : Real.exp (-r) * Real.exp (-(k : ℝ) * r) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_k : Real.exp (-(k : ℝ) * r) = Real.exp r * Real.exp (-((k + 1 : ℕ) : ℝ) * r) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hnoise_k : (32 * ηs k * LHat * σ ^ 2) / ((c + 2 * μ) * (P.M : ℝ)) =
        (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
          Real.exp r * Real.exp (-((k + 1 : ℕ) : ℝ) * r) := by
      simp only [ηs]
      rw [hexp_k]
      ring
    have halg : Real.exp (-r) * (Real.exp (-(k : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
          (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
            Real.exp r * (k : ℝ) * Real.exp (-(k : ℝ) * r)) +
        (32 * ηs k * LHat * σ ^ 2) / ((c + 2 * μ) * (P.M : ℝ)) =
        Real.exp (-((k + 1 : ℕ) : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ +
        (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
          Real.exp r * ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) * r) := by
      rw [hnoise_k, mul_add]
      have h1 : Real.exp (-r) * (Real.exp (-(k : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀) =
          Real.exp (-((k + 1 : ℕ) : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ := by
        rw [← mul_assoc, hexp_succ]
      have h2 : Real.exp (-r) * ((32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
            Real.exp r * (k : ℝ) * Real.exp (-(k : ℝ) * r)) =
          (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
            Real.exp r * (k : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) * r) := by
        calc Real.exp (-r) * ((32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
                Real.exp r * (k : ℝ) * Real.exp (-(k : ℝ) * r))
            = (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
                Real.exp r * (k : ℝ) * (Real.exp (-r) * Real.exp (-(k : ℝ) * r)) := by ring
          _ = _ := by rw [hexp_succ]
      rw [h1, h2]
      push_cast
      ring
    linarith

/-- Theorem 1 (`thm:coda_plus`, `main.tex:905-911, 1672-1829`):
under `MinimaxAssumptions` and full-group participation (`M = G₀`), running `S` stages of
Algorithm 2 (CyCp-Minimax) with exponentially decaying step sizes achieves
`𝔼[φ(v_S) - φ(v*_φ)] ≤ ε` whenever `S` satisfies the logarithmic lower bounds.
Note: `μ ≤ L̂` is derived automatically whenever `φ` is non-constant (and when `φ` is constant,
the suboptimality is identically `0 ≤ ε`). -/
theorem cycpMinimax_convergence {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ ε : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (hε : 0 < ε) {vStar : V} (hvStar : IsMinOn P.phi Set.univ vStar)
    (η₀ G : ℝ) (hη₀ : 0 < η₀) (Es Is : ℕ → ℕ) (v₀ : V) (α₀ : ℝ) (S : ℕ)
    (hE : ∀ s < S, 1 ≤ Es s) (hI : ∀ s < S, 1 ≤ Is s)
    (hstep : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      ηs s * (P.K : ℝ) * (Is s : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (hT : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      212 ≤ ηs s * ((Es s : ℝ) * (P.K : ℝ) * (Is s : ℝ)) * μ₂)
    (hdrift : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * (ηs s) ^ 2 * (Is s : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 ≤ ηs s * σ ^ 2 / (P.M : ℝ))
    (hG : ∀ s < S,
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
      ∀ st ∈ (P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ s).support,
        OsfmStageGradBound P st.1 (2 * (ℓ : ℝ)) (ηs s) (Es s) (Is s) G st.1 st.2)
    (hS_init :
      let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
      Real.exp (-(S : ℝ) * r) * cycpMinimaxPotential P ℓ L vStar v₀ α₀ ≤ ε / 2)
    (hS_noise :
      let LHat := cycpMinimaxLHat ℓ L
      let c := cycpMinimaxCConst ℓ L
      let r := 2 * μ / (c + 2 * μ)
      (32 * η₀ * LHat * σ ^ 2 / ((c + 2 * μ) * (P.M : ℝ))) *
        Real.exp r * (S : ℝ) * Real.exp (-(S : ℝ) * r) ≤ ε / 2) :
    let r := 2 * μ / (cycpMinimaxCConst ℓ L + 2 * μ)
    let ηs := fun j : ℕ => η₀ * Real.exp (-(j : ℝ) * r)
    pmfExpInf (P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S)
      (fun st => P.phi st.1 - P.phi vStar) ≤ ε := by
  intro r ηs
  by_cases hconst : ∀ v : V, P.phi v = P.phi vStar
  · set pS := P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S
    have hpS := P.support_finite_cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S
    have h0 : pmfExpInf pS (fun st => P.phi st.1 - P.phi vStar) = 0 := by
      have heq : (fun st : V × ℝ => P.phi st.1 - P.phi vStar) = fun _ => (0 : ℝ) := by
        ext st; rw [hconst st.1, sub_self]
      rw [heq, pmfExpInf_const pS hpS]
    linarith
  · push Not at hconst
    obtain ⟨v1, hv1⟩ := hconst
    have hlt : P.phi vStar < P.phi v1 := lt_of_le_of_ne (hvStar (Set.mem_univ v1)) hv1.symm
    have hμL : μ ≤ (L : ℝ) :=
      pl_le_smooth hA.phi_smooth (fun v => hvStar (Set.mem_univ v)) (hA.phi_pl vStar hvStar) hlt
    have hμ_le : μ ≤ cycpMinimaxLHat ℓ L := by
      rw [cycpMinimaxLHat_eq]; linarith [hA.hℓ_pos]
    have hrec := cycpMinimax_recursive_potential hA hfull hμ_le hvStar η₀ G hη₀ Es Is v₀ α₀ S
      hE hI hstep hT hdrift hG
    set pS := P.cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S
    have hpS := P.support_finite_cycpMinimaxPMF (2 * (ℓ : ℝ)) ηs Es Is hA.hMG v₀ α₀ S
    have hle : pmfExpInf pS (fun st => P.phi st.1 - P.phi vStar) ≤
        pmfExpInf pS (fun st => cycpMinimaxPotential P ℓ L vStar st.1 st.2) :=
      pmfExpInf_mono pS hpS fun st _ => phi_sub_le_cycpMinimaxPotential hA vStar st.1 st.2
    linarith

/-- Explicit closed-form stage-count sufficiency for the two conditions `hS_init` and `hS_noise`
of Theorem 1 (`main.tex:909, 1816-1829`), resolving the implicit `S log S` dependence cleanly via
`r S / 2 ≤ exp(r S / 2)`. -/
theorem cycpMinimax_stage_count_suffices {r Δ₀ B ε : ℝ} (hr : 0 < r) (hΔ : 0 ≤ Δ₀)
    (hB : 0 ≤ B) (hε : 0 < ε) {S : ℕ}
    (h1 : (1 / r) * Real.log (2 * (Δ₀ + 1) / ε) ≤ (S : ℝ))
    (h2 : (2 / r) * Real.log (4 * (B + 1) / (r * ε)) ≤ (S : ℝ)) :
    Real.exp (-(S : ℝ) * r) * Δ₀ ≤ ε / 2 ∧
    B * (S : ℝ) * Real.exp (-(S : ℝ) * r) ≤ ε / 2 := by
  constructor
  · have hpos : 0 < 2 * (Δ₀ + 1) / ε := by positivity
    have hlog : Real.log (2 * (Δ₀ + 1) / ε) ≤ (S : ℝ) * r := by
      have hmul := mul_le_mul_of_nonneg_right h1 hr.le
      have hc : (1 / r) * Real.log (2 * (Δ₀ + 1) / ε) * r = Real.log (2 * (Δ₀ + 1) / ε) := by
        field_simp [hr.ne']
      linarith
    have hexp : 2 * (Δ₀ + 1) / ε ≤ Real.exp ((S : ℝ) * r) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog
    have hinv : Real.exp (-(S : ℝ) * r) ≤ ε / (2 * (Δ₀ + 1)) := by
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
      have hne : Real.exp ((S : ℝ) * r) ≠ 0 := (Real.exp_pos _).ne'
      rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hexp hε.le
      have hcancel : ε * (2 * (Δ₀ + 1) / ε) = 2 * (Δ₀ + 1) := by field_simp [hε.ne']
      linarith
    have hΔle : Δ₀ ≤ Δ₀ + 1 := by linarith
    calc Real.exp (-(S : ℝ) * r) * Δ₀
        ≤ (ε / (2 * (Δ₀ + 1))) * (Δ₀ + 1) :=
          mul_le_mul hinv hΔle hΔ (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < Δ₀ + 1).ne']
  · have hpos : 0 < 4 * (B + 1) / (r * ε) := by positivity
    have hlog : Real.log (4 * (B + 1) / (r * ε)) ≤ (S : ℝ) * r / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ r / 2)
      have hc : (2 / r) * Real.log (4 * (B + 1) / (r * ε)) * (r / 2) =
          Real.log (4 * (B + 1) / (r * ε)) := by field_simp [hr.ne']
      linarith
    have hexp : 4 * (B + 1) / (r * ε) ≤ Real.exp ((S : ℝ) * r / 2) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog
    have hlin : (S : ℝ) * r / 2 ≤ Real.exp ((S : ℝ) * r / 2) := by
      linarith [Real.add_one_le_exp ((S : ℝ) * r / 2)]
    have hSexp : (S : ℝ) * Real.exp (-(S : ℝ) * r) ≤ (2 / r) * Real.exp (-((S : ℝ) * r / 2)) := by
      have hsplit : Real.exp (-(S : ℝ) * r) =
          Real.exp (-((S : ℝ) * r / 2)) * Real.exp (-((S : ℝ) * r / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h1' : (S : ℝ) * Real.exp (-((S : ℝ) * r / 2)) ≤ 2 / r := by
        rw [Real.exp_neg, le_div_iff₀ hr, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _)]
        linarith
      calc (S : ℝ) * (Real.exp (-((S : ℝ) * r / 2)) * Real.exp (-((S : ℝ) * r / 2)))
          = ((S : ℝ) * Real.exp (-((S : ℝ) * r / 2))) * Real.exp (-((S : ℝ) * r / 2)) := by ring
        _ ≤ (2 / r) * Real.exp (-((S : ℝ) * r / 2)) :=
            mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
    have hinv : Real.exp (-((S : ℝ) * r / 2)) ≤ (r * ε) / (4 * (B + 1)) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have hrec : ((r * ε) / (4 * (B + 1)))⁻¹ = 4 * (B + 1) / (r * ε) := by
        field_simp [hr.ne', hε.ne', (by positivity : (0 : ℝ) < B + 1).ne']
      rw [hrec]
      exact hexp
    calc B * (S : ℝ) * Real.exp (-(S : ℝ) * r)
        = B * ((S : ℝ) * Real.exp (-(S : ℝ) * r)) := by ring
      _ ≤ (B + 1) * ((2 / r) * Real.exp (-((S : ℝ) * r / 2))) :=
          mul_le_mul (by linarith) hSexp (by positivity) (by positivity)
      _ ≤ (B + 1) * ((2 / r) * ((r * ε) / (4 * (B + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
      _ = ε / 2 := by field_simp [hr.ne', (by positivity : (0 : ℝ) < B + 1).ne']; ring

/-- Exact geometric-sum bound for total iterations in Theorem 1 (`equ:codaplus:iter_comp`,
`main.tex:910, 1830-1846`):
with `T_s = (212 / (η₀ μ₂)) exp(s r)`,
`∑_{s=0}^{S-1} T_s ≤ (212 / (η₀ μ₂ r)) * exp(S r)`, yielding `Õ(L̂ / (μ² M ε))` iterations. -/
theorem cycpMinimax_iteration_complexity {η₀ μ₂ r : ℝ} (hη₀ : 0 < η₀) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) (S : ℕ) :
    ∑ s ∈ Finset.range S, (212 / (η₀ * μ₂)) * Real.exp ((s : ℝ) * r) ≤
      (212 / (η₀ * μ₂ * r)) * Real.exp ((S : ℝ) * r) := by
  have hgeom : ∑ s ∈ Finset.range S, Real.exp ((s : ℝ) * r) ≤ Real.exp ((S : ℝ) * r) / r := by
    have hpow : ∀ s : ℕ, Real.exp ((s : ℝ) * r) = (Real.exp r) ^ s := fun s => by
      rw [← Real.exp_nat_mul]
    simp_rw [hpow]
    have hgt : 1 < Real.exp r := by linarith [Real.add_one_le_exp r]
    have hsum : (∑ s ∈ Finset.range S, (Real.exp r) ^ s) * (Real.exp r - 1) =
        (Real.exp r) ^ S - 1 := by
      have h := mul_geom_sum (Real.exp r) S
      linarith
    have hsub_ge : r ≤ Real.exp r - 1 := by linarith [Real.add_one_le_exp r]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range S, (Real.exp r) ^ s :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
    rw [le_div_iff₀ hr]
    nlinarith
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 212 / (η₀ * μ₂))
  have h2 : (212 / (η₀ * μ₂)) * (Real.exp ((S : ℝ) * r) / r) =
      (212 / (η₀ * μ₂ * r)) * Real.exp ((S : ℝ) * r) := by
    field_simp [hη₀.ne', hμ₂.ne', hr.ne']
  linarith

/-- Exact geometric-sum bound for total communication rounds in Theorem 1
(`main.tex:910, 1850-1874`): with local step schedule `I_s ≥ c_I / (K √(M η_s))` (so
`T_s / I_s ≤ (212 K √M / (c_I √η₀ μ₂)) exp(s r / 2)`), the total communication cost satisfies
`∑_{s=0}^{S-1} T_s / I_s ≤ (424 K √M / (c_I √η₀ μ₂ r)) exp(S r / 2)`,
yielding `Õ(K / (μ^{3/2} ε^{1/2}))` communications. -/
theorem cycpMinimax_communication_complexity {η₀ μ₂ r K M c_I : ℝ} (hη₀ : 0 < η₀) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) (hK : 0 < K) (hM : 0 < M) (hcI : 0 < c_I) (S : ℕ) :
    ∑ s ∈ Finset.range S,
        ((212 / (η₀ * μ₂)) * Real.exp ((s : ℝ) * r)) /
          (c_I / (K * Real.sqrt (M * (η₀ * Real.exp (-(s : ℝ) * r))))) ≤
      (424 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂ * r)) *
        Real.exp ((S : ℝ) * r / 2) := by
  have hterm : ∀ s : ℕ,
      ((212 / (η₀ * μ₂)) * Real.exp ((s : ℝ) * r)) /
        (c_I / (K * Real.sqrt (M * (η₀ * Real.exp (-(s : ℝ) * r))))) =
      (212 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂)) * Real.exp ((s : ℝ) * (r / 2)) :=
    fun s => by
      have hsq1 : Real.sqrt (M * (η₀ * Real.exp (-(s : ℝ) * r))) =
          Real.sqrt M * Real.sqrt η₀ * Real.exp (-((s : ℝ) * r) / 2) := by
        rw [Real.sqrt_mul hM.le, Real.sqrt_mul hη₀.le, ← Real.exp_half]
        have heq : -(s : ℝ) * r / 2 = -((s : ℝ) * r) / 2 := by ring
        rw [heq, mul_assoc]
      have hsqη : Real.sqrt η₀ * Real.sqrt η₀ = η₀ := Real.mul_self_sqrt hη₀.le
      have hexp : Real.exp ((s : ℝ) * r) * Real.exp (-((s : ℝ) * r) / 2) =
          Real.exp ((s : ℝ) * (r / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq1]
      have hne : Real.sqrt η₀ ≠ 0 := by positivity
      calc ((212 / (η₀ * μ₂)) * Real.exp ((s : ℝ) * r)) /
            (c_I / (K * (Real.sqrt M * Real.sqrt η₀ * Real.exp (-((s : ℝ) * r) / 2))))
          = (212 * K * Real.sqrt M * Real.sqrt η₀ / (c_I * η₀ * μ₂)) *
              (Real.exp ((s : ℝ) * r) * Real.exp (-((s : ℝ) * r) / 2)) := by
            field_simp [hη₀.ne', hμ₂.ne', hcI.ne']
        _ = (212 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂)) *
              Real.exp ((s : ℝ) * (r / 2)) := by
            rw [hexp]
            congr 1
            field_simp [hne, hη₀.ne', hμ₂.ne', hcI.ne']
            nlinarith [hsqη]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeom : ∑ s ∈ Finset.range S, Real.exp ((s : ℝ) * (r / 2)) ≤
      Real.exp ((S : ℝ) * (r / 2)) / (r / 2) := by
    have hpow : ∀ s : ℕ, Real.exp ((s : ℝ) * (r / 2)) = (Real.exp (r / 2)) ^ s := fun s => by
      rw [← Real.exp_nat_mul]
    simp_rw [hpow]
    have hsum : (∑ s ∈ Finset.range S, (Real.exp (r / 2)) ^ s) * (Real.exp (r / 2) - 1) =
        (Real.exp (r / 2)) ^ S - 1 := by
      have h := mul_geom_sum (Real.exp (r / 2)) S
      linarith
    have hsub_ge : r / 2 ≤ Real.exp (r / 2) - 1 := by linarith [Real.add_one_le_exp (r / 2)]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range S, (Real.exp (r / 2)) ^ s :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hgeom
    (by positivity : (0 : ℝ) ≤ 212 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂))
  have h2 : (212 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂)) *
        (Real.exp ((S : ℝ) * (r / 2)) / (r / 2)) =
      (424 * K * Real.sqrt M / (c_I * Real.sqrt η₀ * μ₂ * r)) *
        Real.exp ((S : ℝ) * r / 2) := by
    have hexp_eq : (S : ℝ) * (r / 2) = (S : ℝ) * r / 2 := by ring
    rw [hexp_eq]
    field_simp [hcI.ne', (by positivity : (0 : ℝ) < Real.sqrt η₀).ne', hμ₂.ne', hr.ne']
    ring
  linarith

end MainTheorem

end Papers.arxiv_2601_01649
