module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22301.WirtingerGradient
public import Papers.arxiv_2606_22301.RateRegionOptimization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Hop Gaussian MAC Network and Relay-Shared Differentiability

Formalization of Section V-C (`sec:exp_random_mac`) and Figure 4(a) (`figures/random_mac.pdf`) of
Wadayama and Na (`arXiv:2606.22301v1`) under standard Lean axioms: 12-node, 19-edge DAG, shared
`relayOutgoingFactorization`, `PosDef`, differentiability on `DesignParamSpace`, uniform
`totalPowerBall` membership (`‖F‖^2 = 9d = 36` at `d = 4`), and a non-vacuous SISO witness.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_22301

open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace

section Topology

/-- Exact parent sets of the 12-node, 19-edge layered multi-hop Gaussian MAC network of
Figure 4(a) (`0 = s_1`, `1 = s_2`, layers `1..3` at `{2,3,4}`, `{5,6,7}`, `{8,9,10}`,
sink `11 = t`). -/
def multiHopMACParents : Fin 12 → Finset (Fin 12)
  | 0 | 1 => ∅
  | 2 => {1}
  | 3 | 4 => {0}
  | 5 | 7 => {2, 3, 4}
  | 6 => {4}
  | 8 => {5, 6}
  | 9 => {6}
  | 10 => {5, 6, 7}
  | 11 => {8, 9, 10}
theorem multiHopMACParents_root {r : Fin 12} (hr : r.val < 2) : multiHopMACParents r = ∅ := by
  fin_cases r <;> first | rfl | exact absurd hr (by decide)
theorem multiHopMACParents_lt {j : Fin 12} (hj : 2 ≤ j.val) (i : Fin 12)
    (hi : i ∈ multiHopMACParents j) : i.val < j.val := by
  fin_cases j <;> first | exact absurd hj (by decide) |
    (simp only [multiHopMACParents, Finset.mem_insert, Finset.mem_singleton] at hi
     rcases hi with rfl | rfl | rfl <;> decide)
theorem multiHopMACParents_lt_of_mem {j i : Fin 12} (hi : i ∈ multiHopMACParents j) :
    i.val < j.val := by
  by_cases hj : j.val < 2
  · rw [multiHopMACParents_root hj] at hi; exact absurd hi (Finset.notMem_empty _)
  · exact multiHopMACParents_lt (Nat.not_lt.mp hj) i hi
theorem multiHopMACParents_edge_count : (∑ j : Fin 12, (multiHopMACParents j).card) = 19 := by
  decide
end Topology

section SharedRelayFactorization
/-- Uniform `d × d` matrix shape for the 9 relay nodes `r ∈ Fin 9` (nodes `2, ..., 10`). -/
abbrev multiHopRelayDim (d : ℕ) : Fin 9 → ℕ := fun _ => d
/-- Controllable relay tuple `F : Fin 9 → Matrix (Fin d) (Fin d) ℂ` for the 9 relays. -/
abbrev multiHopRelayDesign (d : ℕ) := DesignParams (multiHopRelayDim d) (multiHopRelayDim d)
/-- Independent source root covariance matrix on `{0, 1}` with marginal covariances `S₁, S₂`. -/
def multiHopRootCov {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℂ) (r r' : Fin 12)
    (_hr : r.val < 2) (_hr' : r'.val < 2) : Matrix (Fin d) (Fin d) ℂ :=
  if r.val = 0 ∧ r'.val = 0 then S₁ else if r.val = 1 ∧ r'.val = 1 then S₂ else 0
theorem multiHopRootCov_def {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℂ) (r r' : Fin 12)
    (hr : r.val < 2) (hr' : r'.val < 2) : multiHopRootCov S₁ S₂ r r' hr hr' =
      if r.val = 0 ∧ r'.val = 0 then S₁ else if r.val = 1 ∧ r'.val = 1 then S₂ else 0 := (rfl)
theorem multiHopRootCov_herm {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ}
    (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian) :
    ∀ (r r' : Fin 12) (hr : r.val < 2) (hr' : r'.val < 2),
      (multiHopRootCov S₁ S₂ r r' hr hr')ᴴ = multiHopRootCov S₁ S₂ r' r hr' hr := by
  intro r r' hr hr'; simp only [multiHopRootCov_def]; fin_cases r <;> fin_cases r' <;> first
    | exact absurd hr (by decide) | exact absurd hr' (by decide)
    | (norm_num; exact hS₁.eq) | (norm_num; exact hS₂.eq) | norm_num

/-- Edge factor chain on `(j, i)` using `relayOutgoingFactorization (H j i) (F (i - 2))` across
all outgoing edges of relay `i` (`sec02_prelim.tex:89-103`). -/
def multiHopEdgeChain {d : ℕ} (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (F : multiHopRelayDesign d) (j i : Fin 12) : EdgeFactorChain d d :=
  if hij : i ∈ multiHopMACParents j then
    if i.val < 2 then EdgeFactorChain.single (H j i)
    else
      have hr : i.val - 2 < 9 := by have := multiHopMACParents_lt_of_mem hij; omega
      relayOutgoingFactorization (H j i) (F ⟨i.val - 2, hr⟩)
  else EdgeFactorChain.single 0

/-- Structured factor specification assigning `const (H j i)` on source outgoing edges and
the two-factor shared relay chain `H_{ji} F_{i-2}` on relay outgoing edges. -/
def multiHopMACSpecs {d : ℕ} (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (j i : Fin 12) : FactorChainSpec (multiHopRelayDim d) (multiHopRelayDim d) d d :=
  if hij : i ∈ multiHopMACParents j then
    if i.val < 2 then FactorChainSpec.single (FactorSpec.const (H j i))
    else
      have hr : i.val - 2 < 9 := by have := multiHopMACParents_lt_of_mem hij; omega
      FactorChainSpec.cons (FactorSpec.const (H j i))
        (FactorChainSpec.single (FactorSpec.param ⟨i.val - 2, hr⟩))
  else FactorChainSpec.single (FactorSpec.const 0)

theorem multiHopMACSpecs_eval_zero {d : ℕ} (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (F : multiHopRelayDesign d) {j i : Fin 12} (hij : i ∉ multiHopMACParents j) :
    (multiHopMACSpecs H j i).eval F = 0 := by simp [multiHopMACSpecs, hij]
theorem multiHopMACSpecs_eval_eq {d : ℕ} (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (F : multiHopRelayDesign d) (j i : Fin 12) :
    (multiHopMACSpecs H j i).eval F = (multiHopEdgeChain H F j i).eval := by
  by_cases hij : i ∈ multiHopMACParents j
  · by_cases hi2 : i.val < 2 <;> simp [multiHopMACSpecs, multiHopEdgeChain, hij, hi2]
  · simp [multiHopMACSpecs, multiHopEdgeChain, hij]
private theorem linearGaussianDAG_ext {M K : ℕ} {d : Fin M → ℕ} {G₁ G₂ : LinearGaussianDAG M K d}
    (hpar : G₁.parents = G₂.parents) (hroot : G₁.rootCov = G₂.rootCov)
    (hedge : G₁.edgeMat = G₂.edgeMat) (hnoise : G₁.noiseCov = G₂.noiseCov) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only at hpar hroot hedge hnoise; subst hpar hroot hedge hnoise; rfl

section WithDAGParams
variable {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ} (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian)
  (noiseCov : ∀ (j : Fin 12), 2 ≤ j.val → Matrix (Fin d) (Fin d) ℂ)
  (hnoise : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).IsHermitian)
  (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
/-- The 12-node, 19-edge multi-hop Gaussian MAC `LinearGaussianDAG` parameterized by source
covariances `S₁, S₂`, noise covariances `noiseCov`, channel matrices `H`, and 9-relay tuple `F`. -/
def multiHopMACDAG (F : multiHopRelayDesign d) : LinearGaussianDAG 12 2 (fun _ => d) where
  hK := by decide
  parents := multiHopMACParents
  parents_root := multiHopMACParents_root
  parents_lt := multiHopMACParents_lt
  rootCov := multiHopRootCov S₁ S₂
  rootCov_herm := multiHopRootCov_herm hS₁ hS₂
  edgeMat j i := (multiHopEdgeChain H F j i).eval
  edgeMat_eq_zero_of_not_mem hij := by simp [multiHopEdgeChain, hij]
  noiseCov := noiseCov
  noiseCov_herm := hnoise
theorem multiHopMACDAG_edgeMat_source (F : multiHopRelayDesign d) {j i : Fin 12}
    (hij : i ∈ multiHopMACParents j) (hi2 : i.val < 2) :
    (multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F).edgeMat j i = H j i := by
  change (multiHopEdgeChain H F j i).eval = H j i
  dsimp only [multiHopEdgeChain]; split_ifs; exact EdgeFactorChain.eval_single _
theorem multiHopMACDAG_edgeMat_relay (F : multiHopRelayDesign d) {j i : Fin 12}
    (hij : i ∈ multiHopMACParents j) (hi2 : 2 ≤ i.val) (hr : i.val - 2 < 9) :
    (multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F).edgeMat j i = H j i * F ⟨i.val - 2, hr⟩ := by
  change (multiHopEdgeChain H F j i).eval = H j i * F ⟨i.val - 2, hr⟩
  dsimp only [multiHopEdgeChain]
  split_ifs <;> first | omega | exact relayOutgoingFactorization_eval _ _
/-- Parametric edge factorization of `multiHopMACDAG` with shared relay fan-out over the
9 controllable relay matrices `F : multiHopRelayDesign d`. -/
def multiHopMACFactorization (F₀ : multiHopRelayDesign d) :
    ParametricEdgeFactorization (multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F₀)
      (multiHopRelayDim d) (multiHopRelayDim d) where
  factors j i F := multiHopEdgeChain H F j i
  eval_zero_of_not_mem F hij := by
    change _ ∉ multiHopMACParents _ at hij
    dsimp only [multiHopEdgeChain]; split_ifs; exact EdgeFactorChain.eval_single _
  nominal := F₀
  eval_nominal _ _ := rfl
theorem multiHopMACFactorization_factors_relay (F₀ F : multiHopRelayDesign d) {j i : Fin 12}
    (hij : i ∈ multiHopMACParents j) (hi2 : 2 ≤ i.val) (hr : i.val - 2 < 9) :
    (multiHopMACFactorization hS₁ hS₂ noiseCov hnoise H F₀).factors j i F =
      relayOutgoingFactorization (H j i) (F ⟨i.val - 2, hr⟩) := by
  dsimp only [multiHopMACFactorization, multiHopEdgeChain]; split_ifs <;> first | rfl | omega
theorem multiHopMACFactorization_dagAt (F₀ F : multiHopRelayDesign d) :
    (multiHopMACFactorization hS₁ hS₂ noiseCov hnoise H F₀).dagAt F =
      multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F :=
  linearGaussianDAG_ext (ParametricEdgeFactorization.dagAt_parents _ _)
    (by funext _ _ _ _; exact ParametricEdgeFactorization.dagAt_rootCov _ _ _ _ _ _)
    (by funext j i; rw [ParametricEdgeFactorization.dagAt_edgeMat]; rfl)
    (by funext _ _; exact ParametricEdgeFactorization.dagAt_noiseCov _ _ _ _)

end WithDAGParams
end SharedRelayFactorization

section PosDefAndDifferentiability

theorem multiHopMACDAG_stackedRootCov_posDef {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ}
    {hS₁ : S₁.IsHermitian} {hS₂ : S₂.IsHermitian} (hS₁_pd : S₁.PosDef) (hS₂_pd : S₂.PosDef)
    {noiseCov : ∀ (j : Fin 12), 2 ≤ j.val → Matrix (Fin d) (Fin d) ℂ}
    {hnoise : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).IsHermitian}
    (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ) (F : multiHopRelayDesign d) :
    (multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F).stackedRootCov.PosDef := by
  let G := multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F
  have hherm : G.stackedRootCov.IsHermitian := by
    ext u v; simp only [Matrix.conjTranspose_apply, LinearGaussianDAG.stackedRootCov_apply]
    exact congrFun (congrFun (G.rootCov_herm v.1.1 u.1.1 v.1.2 u.1.2) u.2) v.2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  let r₀ : {r : Fin 12 // r.val < 2} := ⟨0, by decide⟩
  let r₁ : {r : Fin 12 // r.val < 2} := ⟨1, by decide⟩
  let x₀ : Fin d → ℂ := fun c => x ⟨r₀, c⟩; let x₁ : Fin d → ℂ := fun c => x ⟨r₁, c⟩
  have hsum : ∀ f : {r : Fin 12 // r.val < 2} → ℂ, (∑ r, f r) = f r₀ + f r₁ := fun f => by
    have hu : (Finset.univ : Finset {r : Fin 12 // r.val < 2}) = {r₀, r₁} := by
      ext ⟨r, hr⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hr (by decide)
    rw [hu, Finset.sum_pair (by decide)]
  have hquad : star x ⬝ᵥ G.stackedRootCov *ᵥ x =
      star x₀ ⬝ᵥ (S₁ *ᵥ x₀) + star x₁ ⬝ᵥ (S₂ *ᵥ x₁) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Pi.star_apply,
      LinearGaussianDAG.stackedRootCov_apply]
    rw [hsum]; congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;>
      (congr 1; rw [hsum]; simp [G, multiHopMACDAG, multiHopRootCov, r₀, r₁, x₀, x₁])
  rw [hquad]; by_cases hx₀ : x₀ = 0
  · refine add_pos_of_nonneg_of_pos (hS₁_pd.posSemidef.dotProduct_mulVec_nonneg x₀)
      (hS₂_pd.dotProduct_mulVec_pos fun hx1 => hx <| funext fun ⟨⟨r, hr⟩, c⟩ => ?_)
    fin_cases r <;> first
      | exact congrFun hx₀ c | exact congrFun hx1 c | exact absurd hr (by decide)
  · exact add_pos_of_pos_of_nonneg (hS₁_pd.dotProduct_mulVec_pos hx₀)
      (hS₂_pd.posSemidef.dotProduct_mulVec_nonneg x₁)
/-- Global covariance `K_V` of the multi-hop MAC DAG is Hermitian positive definite whenever both
user source covariances `S₁, S₂` and all non-root noise covariances `noiseCov j hj` are `PosDef`. -/
theorem multiHopMACDAG_globalCov_posDef {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ}
    {hS₁ : S₁.IsHermitian} {hS₂ : S₂.IsHermitian} (hS₁_pd : S₁.PosDef) (hS₂_pd : S₂.PosDef)
    {noiseCov : ∀ (j : Fin 12), 2 ≤ j.val → Matrix (Fin d) (Fin d) ℂ}
    {hnoise : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).IsHermitian}
    (hnoise_pd : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).PosDef)
    (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ) (F : multiHopRelayDesign d) :
    (multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F).globalCov.PosDef :=
  LinearGaussianDAG.globalCov_posDef _ (LinearGaussianDAG.globalNoiseCov_posDef_of_blocks _
    (multiHopMACDAG_stackedRootCov_posDef hS₁_pd hS₂_pd H F) hnoise_pd)
/-- Positive definiteness specialization for isotropic noise `σ² • 1` (`0 < σ²`). -/
theorem multiHopMACDAG_isotropic_globalCov_posDef {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ}
    {hS₁ : S₁.IsHermitian} {hS₂ : S₂.IsHermitian} (hS₁_pd : S₁.PosDef) (hS₂_pd : S₂.PosDef)
    {σSq : ℝ} (hσSq : 0 < σSq) (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (F : multiHopRelayDesign d) :
    (multiHopMACDAG hS₁ hS₂ (fun _ _ => (σSq : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      (fun _ _ => (Matrix.PosDef.one.smul (by exact_mod_cast hσSq)).isHermitian)
      H F).globalCov.PosDef :=
  multiHopMACDAG_globalCov_posDef hS₁_pd hS₂_pd
    (fun _ _ => Matrix.PosDef.one.smul (by exact_mod_cast hσSq)) H F
/-- MAC rate-region facet sum `U = I(V_{s₁}; V_t | V_{s₂}) + I(V_{s₂}; V_t | V_{s₁}) +
I(V_{s₁}, V_{s₂}; V_t)` (`sec04_experiments.tex:231-236`). -/
noncomputable def multiHopMACObjective {d : Fin 12 → ℕ} (G : LinearGaussianDAG 12 2 d) : ℝ :=
  G.condMutualInfo (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (11 : Fin 12))
      (fun _ : Unit => (1 : Fin 12)) +
    G.condMutualInfo (fun _ : Unit => (1 : Fin 12)) (fun _ : Unit => (11 : Fin 12))
      (fun _ : Unit => (0 : Fin 12)) +
    G.condMutualInfo (Sum.elim (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (1 : Fin 12)))
      (fun _ : Unit => (11 : Fin 12)) Empty.elim
theorem multiHopMACObjective_def {d : Fin 12 → ℕ} (G : LinearGaussianDAG 12 2 d) :
    multiHopMACObjective G =
      G.condMutualInfo (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (11 : Fin 12))
          (fun _ : Unit => (1 : Fin 12)) +
        G.condMutualInfo (fun _ : Unit => (1 : Fin 12)) (fun _ : Unit => (11 : Fin 12))
          (fun _ : Unit => (0 : Fin 12)) +
        G.condMutualInfo (Sum.elim (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (1 : Fin 12)))
          (fun _ : Unit => (11 : Fin 12)) Empty.elim := (rfl)
private theorem hinj_triple (a b c : Fin 12) (hab : a ≠ b := by decide)
    (hac : a ≠ c := by decide) (hbc : b ≠ c := by decide) :
    Function.Injective (Sum.elim (fun _ : Unit => a)
      (Sum.elim (fun _ : Unit => b) (fun _ : Unit => c))) := by
  rintro (⟨⟩ | (⟨⟩ | ⟨⟩)) (⟨⟩ | (⟨⟩ | ⟨⟩)) h
  all_goals first | rfl | exact absurd h hab | exact absurd h hac | exact absurd h hbc |
    exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm hbc
private theorem hinj_s12_t : Function.Injective (Sum.elim
    (Sum.elim (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (1 : Fin 12)))
    (Sum.elim (fun _ : Unit => (11 : Fin 12)) Empty.elim)) := by
  rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | e)) ((⟨⟩ | ⟨⟩) | (⟨⟩ | e')) h
  all_goals first | exact e.elim | exact e'.elim | simp at h ⊢
theorem multiHopMACDAG_polymatroid_ineqs {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ}
    {hS₁ : S₁.IsHermitian} {hS₂ : S₂.IsHermitian} (hS₁_pd : S₁.PosDef) (hS₂_pd : S₂.PosDef)
    {noiseCov : ∀ (j : Fin 12), 2 ≤ j.val → Matrix (Fin d) (Fin d) ℂ}
    {hnoise : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).IsHermitian}
    (hnoise_pd : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).PosDef)
    (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ) (F : multiHopRelayDesign d) :
    let G := multiHopMACDAG hS₁ hS₂ noiseCov hnoise H F
    let I1 := G.condMutualInfo (fun _ : Unit => 0) (fun _ : Unit => 11) (fun _ : Unit => 1)
    let I2 := G.condMutualInfo (fun _ : Unit => 1) (fun _ : Unit => 11) (fun _ : Unit => 0)
    let I12 := G.condMutualInfo
      (Sum.elim (fun _ : Unit => 0) (fun _ : Unit => 1)) (fun _ : Unit => 11) Empty.elim
    I1 ≤ I12 ∧ I2 ≤ I12 ∧ I12 ≤ I1 + I2 := by
  intro G
  have hK : G.globalCov.PosDef := multiHopMACDAG_globalCov_posDef hS₁_pd hS₂_pd hnoise_pd H F
  have hindep : G.blockExtract (fun _ : Unit => (0 : Fin 12)) (fun _ : Unit => (1 : Fin 12)) =
      0 := by
    ext ⟨_, i⟩ ⟨_, j⟩; simp [LinearGaussianDAG.blockExtract_apply, G, multiHopMACDAG,
      LinearGaussianDAG.kBlock_root, multiHopRootCov]
  exact mac_polymatroid_ineqs G (fun _ : Unit => 0) (fun _ : Unit => 1) (fun _ : Unit => 11)
    (G.supportCov_posDef hK (hinj_triple 11 0 1)) hindep

/-- End-to-end differentiability of `multiHopMACObjective` on the 9-relay Hilbert parameter space
`DesignParamSpace` at every relay tuple `Θ₀`, with no external edge-differentiability
assumption (`sec04_experiments.tex:259-263`). -/
theorem differentiableAt_multiHopMACObjective {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ} (hS₁_pd : S₁.PosDef) (hS₂_pd : S₂.PosDef)
    {noiseCov : ∀ (j : Fin 12), 2 ≤ j.val → Matrix (Fin d) (Fin d) ℂ}
    (hnoise_pd : ∀ (j : Fin 12) (hj : 2 ≤ j.val), (noiseCov j hj).PosDef)
    (H : Fin 12 → Fin 12 → Matrix (Fin d) (Fin d) ℂ)
    (Θ₀ : DesignParamSpace (multiHopRelayDim d) (multiHopRelayDim d)) :
    DifferentiableAt ℝ (fun Θ : DesignParamSpace (multiHopRelayDim d) (multiHopRelayDim d) =>
      multiHopMACObjective (multiHopMACDAG hS₁_pd.isHermitian hS₂_pd.isHermitian noiseCov
        (fun j hj => (hnoise_pd j hj).isHermitian) H
        (designParamEquiv (multiHopRelayDim d) (multiHopRelayDim d) Θ))) Θ₀ := by
  let F₀ := designParamEquiv (multiHopRelayDim d) (multiHopRelayDim d) Θ₀
  let G₀ := multiHopMACDAG hS₁_pd.isHermitian hS₂_pd.isHermitian noiseCov
    (fun j hj => (hnoise_pd j hj).isHermitian) H F₀
  have hK : G₀.globalCov.PosDef := multiHopMACDAG_globalCov_posDef hS₁_pd hS₂_pd hnoise_pd H F₀
  have hspecs_zero : ∀ {j i : Fin 12} (F : multiHopRelayDesign d),
      i ∉ G₀.parents j → (multiHopMACSpecs H j i).eval F = 0 :=
    fun {j i} F hij => multiHopMACSpecs_eval_zero H F hij
  have heval_nom : ∀ j i : Fin 12, (multiHopMACSpecs H j i).eval F₀ = G₀.edgeMat j i :=
    fun j i => multiHopMACSpecs_eval_eq H F₀ j i
  have hdag_eq : ∀ F : multiHopRelayDesign d,
      (FactorChainSpec.toParametricEdgeFactorization G₀ (multiHopMACSpecs H)
        hspecs_zero F₀ heval_nom).dagAt F = multiHopMACDAG hS₁_pd.isHermitian hS₂_pd.isHermitian
          noiseCov (fun j hj => (hnoise_pd j hj).isHermitian) H F := fun F =>
    linearGaussianDAG_ext (ParametricEdgeFactorization.dagAt_parents _ _)
      (by funext _ _ _ _; exact ParametricEdgeFactorization.dagAt_rootCov _ _ _ _ _ _)
      (by
        funext j i
        simp only [ParametricEdgeFactorization.dagAt_edgeMat,
          FactorChainSpec.toParametricEdgeFactorization_factors, FactorChainSpec.toChain_eval]
        exact multiHopMACSpecs_eval_eq H F j i)
      (by funext _ _; exact ParametricEdgeFactorization.dagAt_noiseCov _ _ _ _)
  have diffTerm : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      {eA : α → Fin 12} {eB : β → Fin 12} {eC : γ → Fin 12},
      Function.Injective (Sum.elim eA (Sum.elim eB eC)) →
      DifferentiableAt ℝ (fun Θ : DesignParamSpace (multiHopRelayDim d) (multiHopRelayDim d) =>
        (multiHopMACDAG hS₁_pd.isHermitian hS₂_pd.isHermitian noiseCov
          (fun j hj => (hnoise_pd j hj).isHermitian) H
          (designParamEquiv (multiHopRelayDim d) (multiHopRelayDim d) Θ)).condMutualInfo
          eA eB eC) Θ₀ := by
    intro α β γ _ _ _ _ _ _ eA eB eC hinj
    have hd := differentiableAt_factorChainSpec_condMutualInfo (G := G₀) (multiHopMACSpecs H)
      hspecs_zero F₀ heval_nom (Θ₀ := Θ₀) (by rw [hdag_eq]; exact G₀.supportCov_posDef hK hinj)
    simpa only [hdag_eq] using hd
  exact ((diffTerm (hinj_triple 0 11 1)).add (diffTerm (hinj_triple 1 11 0))).add
    (diffTerm hinj_s12_t)
/-- Uniform identity relay initialization `F_r = I_d` across all 9 relays
(`sec04_experiments.tex:242-244`). -/
noncomputable def multiHopUniformInit (d : ℕ) :
    DesignParamSpace (multiHopRelayDim d) (multiHopRelayDim d) :=
  WithLp.toLp 2 (fun _ : Fin 9 => (1 : Matrix (Fin d) (Fin d) ℂ))
private theorem sum_normSq_multiHopUniformInit (d : ℕ) : (∑ k : Fin 9, ∑ i : Fin d, ∑ j : Fin d,
    Complex.normSq (multiHopUniformInit d k i j)) = (9 * d : ℝ) := by
  have hk : ∀ k : Fin 9, multiHopUniformInit d k = (1 : Matrix (Fin d) (Fin d) ℂ) := fun _ => rfl
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, Complex.normSq ((1 : Matrix (Fin d) (Fin d) ℂ) i j)) = 1 := fun i => by
    have hite : ∀ j : Fin d, Complex.normSq ((1 : Matrix (Fin d) (Fin d) ℂ) i j) =
        if j = i then 1 else 0 := fun j => by
      simp only [Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, eq_comm]
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hk, hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; norm_num
theorem norm_sq_multiHopUniformInit (d : ℕ) : ‖multiHopUniformInit d‖ ^ 2 = (9 * d : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  exact sum_normSq_multiHopUniformInit d
theorem multiHopMAC_uniform_mem_totalPowerBall (d : ℕ) {P : ℝ} (hP : (9 * d : ℝ) ≤ P) :
    multiHopUniformInit d ∈ totalPowerBall (multiHopRelayDim d) (multiHopRelayDim d) P := by
  rw [mem_totalPowerBall_iff, sum_normSq_multiHopUniformInit]; exact hP
theorem multiHopMAC_uniform_mem_totalPowerBall_36 :
    multiHopUniformInit 4 ∈ totalPowerBall (multiHopRelayDim 4) (multiHopRelayDim 4) 36 :=
  multiHopMAC_uniform_mem_totalPowerBall 4 (by norm_num)
theorem multiHopMAC_uniform_proj_36 :
    totalPowerBallProj 36 (multiHopUniformInit 4) = multiHopUniformInit 4 := by
  rw [totalPowerBallProj_apply]
  exact powerBallProj_of_mem (mem_powerBall_iff.mpr (by rw [norm_sq_multiHopUniformInit]; norm_num))

end PosDefAndDifferentiability

section ConcreteWitness
/-- Concrete non-vacuous SISO (`d = 1`, `σ² = 1`, `H = 1`, `F = 1`) witness for the 12-node,
19-edge multi-hop Gaussian MAC network. -/
def multiHopWitnessDAG : LinearGaussianDAG 12 2 (fun _ => 1) :=
  multiHopMACDAG Matrix.isHermitian_one Matrix.isHermitian_one
    (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => Matrix.isHermitian_one)
    (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
theorem multiHopWitnessDAG_globalCov_posDef : multiHopWitnessDAG.globalCov.PosDef :=
  multiHopMACDAG_globalCov_posDef Matrix.PosDef.one Matrix.PosDef.one
    (fun _ _ => Matrix.PosDef.one) _ _
theorem multiHopWitness_mem_totalPowerBall :
    multiHopUniformInit 1 ∈ totalPowerBall (multiHopRelayDim 1) (multiHopRelayDim 1) 9 :=
  multiHopMAC_uniform_mem_totalPowerBall 1 (by norm_num)
theorem multiHopWitness_differentiableAt :
    DifferentiableAt ℝ (fun Θ : DesignParamSpace (multiHopRelayDim 1) (multiHopRelayDim 1) =>
      multiHopMACObjective (multiHopMACDAG Matrix.isHermitian_one Matrix.isHermitian_one
        (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => Matrix.isHermitian_one)
        (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (designParamEquiv (multiHopRelayDim 1) (multiHopRelayDim 1) Θ)))
      (multiHopUniformInit 1) :=
  differentiableAt_multiHopMACObjective Matrix.PosDef.one Matrix.PosDef.one
    (fun _ _ => Matrix.PosDef.one) _ _
theorem multiHopWitness_kBlock_11_0 : multiHopWitnessDAG.kBlock 11 0 0 0 = 9 := by
  let kb : Fin 12 → ℂ := fun j => multiHopWitnessDAG.kBlock j 0 0 0
  let p := multiHopMACParents
  have hstep : ∀ j : Fin 12, (hj : 2 ≤ j.val := by decide) → (hj0 : 0 < j.val := by decide) →
      kb j = ∑ i ∈ p j, kb i := by
    intro j hj hj0; dsimp only [kb]
    rw [multiHopWitnessDAG.kBlock_lt hj hj0]; simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_; by_cases hi2 : i.val < 2
    · rw [show multiHopWitnessDAG.edgeMat j i = 1 from
        multiHopMACDAG_edgeMat_source _ _ _ _ _ _ hi hi2, Matrix.one_mul]
    · have hr : i.val - 2 < 9 := by have := multiHopMACParents_lt hj i hi; omega
      rw [show multiHopWitnessDAG.edgeMat j i = 1 by
        dsimp only [multiHopWitnessDAG]
        rw [multiHopMACDAG_edgeMat_relay _ _ _ _ _ _ hi (Nat.not_lt.mp hi2) hr, Matrix.mul_one],
        Matrix.one_mul]
  have h0 : kb 0 = 1 := by
    dsimp only [kb]; rw [multiHopWitnessDAG.kBlock_root (j := 0) (k := 0) (by decide) (by decide)]
    simp [multiHopWitnessDAG, multiHopMACDAG, multiHopRootCov]
  have h1 : kb 1 = 0 := by
    dsimp only [kb]; rw [multiHopWitnessDAG.kBlock_root (j := 1) (k := 0) (by decide) (by decide)]
    simp [multiHopWitnessDAG, multiHopMACDAG, multiHopRootCov]
  have h2 : kb 2 = 0 := by rw [hstep 2]; simp [p, multiHopMACParents, h1]
  have h3 : kb 3 = 1 := by rw [hstep 3]; simp [p, multiHopMACParents, h0]
  have h4 : kb 4 = 1 := by rw [hstep 4]; simp [p, multiHopMACParents, h0]
  have h5 : kb 5 = 2 := by rw [hstep 5]; simp [p, multiHopMACParents, h2, h3, h4]; norm_num
  have h6 : kb 6 = 1 := by rw [hstep 6]; simp [p, multiHopMACParents, h4]
  have h7 : kb 7 = 2 := by rw [hstep 7]; simp [p, multiHopMACParents, h2, h3, h4]; norm_num
  have h8 : kb 8 = 3 := by rw [hstep 8]; simp [p, multiHopMACParents, h5, h6]; norm_num
  have h9 : kb 9 = 1 := by rw [hstep 9]; simp [p, multiHopMACParents, h6]
  have h10 : kb 10 = 5 := by rw [hstep 10]; simp [p, multiHopMACParents, h5, h6, h7]; norm_num
  change kb 11 = 9; rw [hstep 11]; simp [p, multiHopMACParents, h8, h9, h10]; norm_num
theorem multiHopWitness_objective_pos : 0 < multiHopMACObjective multiHopWitnessDAG := by
  have hK := multiHopWitnessDAG_globalCov_posDef
  have h1_nn := multiHopWitnessDAG.condMutualInfo_nonneg
    (multiHopWitnessDAG.supportCov_posDef hK (hinj_triple 0 11 1))
  have h2_nn := multiHopWitnessDAG.condMutualInfo_nonneg
    (multiHopWitnessDAG.supportCov_posDef hK (hinj_triple 1 11 0))
  have h12_nn := multiHopWitnessDAG.condMutualInfo_nonneg
    (multiHopWitnessDAG.supportCov_posDef hK hinj_s12_t)
  have h1_ne : multiHopWitnessDAG.condMutualInfo (fun _ : Unit => (0 : Fin 12))
      (fun _ : Unit => (11 : Fin 12)) (fun _ : Unit => (1 : Fin 12)) ≠ 0 := by
    intro h0
    rw [multiHopWitnessDAG.condMutualInfo_eq_zero_iff_condCrossCov_eq_zero
      (multiHopWitnessDAG.supportCov_posDef hK (hinj_triple 0 11 1))] at h0
    have hentry := congrFun (congrFun h0 ⟨(), 0⟩) ⟨(), 0⟩
    have h01 : multiHopWitnessDAG.blockExtract (fun _ : Unit => (0 : Fin 12))
        (fun _ : Unit => (1 : Fin 12)) = 0 := by
      ext ⟨_, a⟩ ⟨_, b⟩; simp [LinearGaussianDAG.blockExtract_apply, multiHopWitnessDAG,
        multiHopMACDAG, LinearGaussianDAG.kBlock_root, multiHopRootCov]
    rw [LinearGaussianDAG.condCrossCov_def, h01, Matrix.zero_mul, Matrix.zero_mul,
      sub_zero] at hentry
    have h0_11 : multiHopWitnessDAG.kBlock 0 11 0 0 = 9 := by
      rw [← multiHopWitnessDAG.kBlock_conjTranspose 11 0, Matrix.conjTranspose_apply,
        multiHopWitness_kBlock_11_0]; simp
    simp only [LinearGaussianDAG.blockExtract_apply, Matrix.zero_apply] at hentry
    rw [h0_11] at hentry; norm_num at hentry
  have h1_pos := lt_of_le_of_ne h1_nn (Ne.symm h1_ne)
  rw [multiHopMACObjective_def]; linarith
end ConcreteWitness

end Papers.arxiv_2606_22301
