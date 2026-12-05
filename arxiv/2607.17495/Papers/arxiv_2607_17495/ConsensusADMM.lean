module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shuting Wu, Karl H. Johansson,
   Apostolos I. Rikos, "CADMM-Prox: A Bi-level Consensus ADMM for Non-smooth Non-convex
   Distributed Consensus Optimization", arXiv:2607.17495, https://arxiv.org/abs/2607.17495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17495.Defs
public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Mathlib.Analysis.Convex.Continuous

/-!
# Consensus ADMM Subroutine, Strong Duality, and Inner Convergence for CADMM-Prox

Formalization of the classical Consensus ADMM iteration (Section III) and
the inner-level convex convergence and $O(1/t)$ sublinear rate analysis (Section IV-B) of Du,
Wu, Johansson, and Rikos (`arXiv:2607.17495`).

## Main declarations

- `consensusLocalUpdate`, `isMinOn_localSubproblem_iff_eq_consensusLocalUpdate`,
  `neg_add_smul_sub_mem_subdifferential_consensusLocalUpdate`: proximal realization, unique
  minimality, and subdifferential optimality of the local primal update `\eqref{eq: local update}`.
- `consensusGlobalUpdate`, `consensusDualUpdate`, `consensusAdmmStep`,
  `sum_consensusDualUpdate_eq_zero`: global consensus averaging `\eqref{eq: z update}`, dual
  multiplier update `\eqref{eq: dual update}`, full Consensus ADMM step `\eqref{eq: CADMM}`, and
  zero-sum dual invariant $\sum_{i \in \mathcal{V}} \lambda_i^{[t+1]} = 0$.
- `exists_kktMultipliers_surrogate`, `isSaddlePoint_consensusAugLagrangian_surrogate`: existence
  of zero-sum KKT dual multipliers and augmented Lagrangian saddle-point strong duality for the
  strongly convex surrogate consensus problem **P2** (`\eqref{eq: Convex DC}`).
- `consensusLyapunov`, `consensusLyapunov_step_add_le`: quadratic Lyapunov energy and one-step
  strong Fejér descent inequality for Consensus ADMM.
- `tendsto_consensusAdmmStep_surrogate_snd_fst`, `tendsto_consensusAdmmStep_surrogate_fst`,
  `ergodic_consensusAdmmStep_residual_le`, `ergodicAverage_consensusAdmmStep_residual_le`,
  `exists_innerStoppingCriterion_of_ne_surrogateMinimizer`: global convergence of inner primal
  iterates to `surrogateMinimizer h z`, $O(1/T)$ sublinear ergodic residual bounds, and
  finite-time triggering of the inner stopping criterion `\eqref{eq: criterion}`.

## Source correspondence

Anchored to `arxiv_version.tex`:
- `\label{eq: CADMM}`,
  `\label{eq: dual update}`: `consensusLocalUpdate`, `consensusGlobalUpdate`,
  `consensusDualUpdate`, `consensusAdmmStep`, `sum_consensusDualUpdate_eq_zero`.
- `\label{eq: Convex DC}`, `\label{eq: criterion}`:
  `exists_kktMultipliers_surrogate`, `isSaddlePoint_consensusAugLagrangian_surrogate`,
  `exists_innerStoppingCriterion_of_ne_surrogateMinimizer`.
- `\label{lemma: convex convergence}`:
  `consensusLyapunov`, `consensusLyapunov_step_add_le`,
  `tendsto_consensusAdmmStep_surrogate_snd_fst`, `tendsto_consensusAdmmStep_surrogate_fst`,
  `ergodic_consensusAdmmStep_residual_le`, `ergodicAverage_consensusAdmmStep_residual_le`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_17495

/-! ### Private Epigraph, Strong Monotonicity, and Inner-Product Helpers -/

section PrivateHelpers

private lemma convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hg.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma convexOn_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} (hm : 0 ≤ m) {g : E → ℝ} (hg : StrongConvexOn Set.univ m g) :
    ConvexOn ℝ Set.univ g :=
  hg.convexOn fun r ↦ by positivity

private lemma lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun w : E ↦ (g w : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r using EReal.rec with
  | bot => convert isClosed_empty; ext y; simp
  | coe r =>
    convert (lowerSemicontinuous_iff_isClosed_preimage.mp hg) r using 1
    ext y; simp
  | top => convert isClosed_univ; ext y; simp

private lemma localSubproblem_eq_penalized_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y lam x : E) :
    g x + ⟪lam, x⟫ + (ρ / 2) * ‖x - y‖ ^ 2 =
      (g x + ‖(y - ρ⁻¹ • lam) - x‖ ^ 2 / (2 * ρ⁻¹)) +
        (⟪lam, y⟫ - (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2) := by
  have hrew : (y - ρ⁻¹ • lam) - x = -((x - y) + ρ⁻¹ • lam) := by abel
  rw [hrew, norm_neg, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
    inner_sub_left, real_inner_comm x lam, real_inner_comm y lam]
  field_simp [hρ.ne']
  ring

private lemma mem_strongSubdifferential_coe_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} {m : ℝ} (hg : StrongConvexOn Set.univ m g) {x v : E}
    (hv : v ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (g w : EReal)) x) :
    v ∈ TauCeti.strongSubdifferential m (fun w ↦ (g w : EReal)) x := by
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsub : ∀ w : E, g x + ⟪v, w - x⟫ ≤ g w := by
    intro w
    have hw := ((TauCeti.mem_subdifferential_iff (innerₗ E)).1 hv).2.2 w
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw
    exact hw
  have hcont : Continuous fun t : ℝ ↦ g y - g x - (1 - t) * (m / 2 * ‖x - y‖ ^ 2) := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ g y - g x - (1 - t) * (m / 2 * ‖x - y‖ ^ 2))
      (𝓝[>] 0) (𝓝 (g y - g x - 1 * (m / 2 * ‖x - y‖ ^ 2))) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪v, y - x⟫ ≤ g y - g x - (1 - t) * (m / 2 * ‖x - y‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have ht0 : 0 ≤ t := ht.1.le
    set w := (1 - t) • x + t • y
    have h1 := hsub w
    have hwx : w - x = t • (y - x) := by
      simp only [w]
      module
    rw [hwx, real_inner_smul_right] at h1
    have hsc := hg.2 (mem_univ x) (mem_univ y) h1t ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hsc
    have hmul : t * ⟪v, y - x⟫ ≤ t * (g y - g x - (1 - t) * (m / 2 * ‖x - y‖ ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hle := ge_of_tendsto hlim hev
  rw [norm_sub_rev x y] at hle
  linarith

private lemma two_mul_inner_sub_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c : E) :
    2 * ⟪a - b, a - c⟫ = ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 := by
  have hbc : b - c = (a - c) - (a - b) := by abel
  rw [hbc, norm_sub_sq_real (a - c) (a - b), real_inner_comm (a - c) (a - b)]
  ring

private lemma tendsto_zero_of_sum_range_le {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) {C : ℝ}
    (hsum : ∀ T : ℕ, ∑ k ∈ Finset.range T, d k ≤ C) :
    Tendsto d atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun T ↦ ∑ k ∈ Finset.range T, d k
  have hmono : Monotone S := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hd k
  have hbdd : BddAbove (Set.range S) := ⟨C, by rintro _ ⟨T, rfl⟩; exact hsum T⟩
  have hSlim : Tendsto S atTop (𝓝 (⨆ T, S T)) := tendsto_atTop_ciSup hmono hbdd
  have hSlim1 : Tendsto (fun T ↦ S (T + 1)) atTop (𝓝 (⨆ T, S T)) :=
    hSlim.comp (tendsto_add_atTop_nat 1)
  have hdiff : ∀ T : ℕ, d T = S (T + 1) - S T := fun T ↦ by
    simp [S, Finset.sum_range_succ]
  have hd_eq : d = fun T ↦ S (T + 1) - S T := funext hdiff
  rw [hd_eq]
  have h0 := hSlim1.sub hSlim
  rwa [sub_self] at h0

private lemma sum_norm_sq_nonneg_of_avg {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (u : ι → E) :
    ‖∑ k ∈ s, u k‖ ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖u k‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, ‖u j - u k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hexp : ∑ j ∈ s, ∑ k ∈ s, ‖u j - u k‖ ^ 2 =
      2 * (s.card : ℝ) * (∑ k ∈ s, ‖u k‖ ^ 2) - 2 * ‖∑ k ∈ s, u k‖ ^ 2 := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
    ring
  linarith

end PrivateHelpers

/-! ### Consensus ADMM Update Operators -/

section ConsensusADMMDefs

/-- Local primal update `\eqref{eq: local update}` of Consensus ADMM:
$x_i^{[t+1]} = \arg\min_{x_i} \left(g(x_i) + \langle \lambda_i^{[t]}, x_i \rangle
+ \frac{\rho}{2}\|x_i - y^{[t]}\|^2\right)
= \mathrm{prox}_{\rho^{-1} g}(y^{[t]} - \rho^{-1}\lambda_i^{[t]})$. -/
@[expose] noncomputable def consensusLocalUpdate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (ρ : ℝ) (y lam : E) : E :=
  TauCeti.proximalMap (fun w ↦ (g w : EReal)) (Real.toNNReal ρ⁻¹) (y - ρ⁻¹ • lam)

/-- Definitional unfolding of `consensusLocalUpdate`. -/
theorem consensusLocalUpdate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (ρ : ℝ) (y lam : E) :
    consensusLocalUpdate g ρ y lam =
      TauCeti.proximalMap (fun w ↦ (g w : EReal)) (Real.toNNReal ρ⁻¹) (y - ρ⁻¹ • lam) :=
  rfl

/-- Global consensus averaging step `\eqref{eq: z update}`:
$y^{[t+1]} = \frac{1}{|\mathcal{V}|} \sum_{i \in \mathcal{V}}
\left(x_i^{[t+1]} + \rho^{-1}\lambda_i^{[t]}\right)$. -/
@[expose] noncomputable def consensusGlobalUpdate {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ) (x' : V → E) (lam : V → E) : E :=
  ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, (x' i + ρ⁻¹ • lam i)

/-- Definitional unfolding of `consensusGlobalUpdate`. -/
theorem consensusGlobalUpdate_def {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ) (x' : V → E) (lam : V → E) :
    consensusGlobalUpdate ρ x' lam =
      ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, (x' i + ρ⁻¹ • lam i) :=
  rfl

/-- Dual multiplier ascent step `\eqref{eq: dual update}`:
$\lambda_i^{[t+1]} = \lambda_i^{[t]} + \rho \left(x_i^{[t+1]} - y^{[t+1]}\right)$. -/
@[expose] def consensusDualUpdate {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (x' : V → E) (y' : E) (lam : V → E) (i : V) : E :=
  lam i + ρ • (x' i - y')

/-- Definitional unfolding of `consensusDualUpdate`. -/
theorem consensusDualUpdate_def {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (x' : V → E) (y' : E) (lam : V → E) (i : V) :
    consensusDualUpdate ρ x' y' lam i = lam i + ρ • (x' i - y') :=
  rfl

/-- Single Jacobi-parallel Consensus ADMM iteration (`\eqref{eq: CADMM}`), updating `(x, y, λ)`
to `(x', y', λ')`. -/
@[expose] noncomputable def consensusAdmmStep {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : V → E → ℝ) (ρ : ℝ) (s : (V → E) × E × (V → E)) :
    (V → E) × E × (V → E) :=
  let x' : V → E := fun i ↦ consensusLocalUpdate (g i) ρ s.2.1 (s.2.2 i)
  let y' : E := consensusGlobalUpdate ρ x' s.2.2
  let lam' : V → E := consensusDualUpdate ρ x' y' s.2.2
  (x', y', lam')

/-- First component of `consensusAdmmStep` (`\eqref{eq: local update}`). -/
@[simp]
theorem consensusAdmmStep_fst {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : V → E → ℝ) (ρ : ℝ) (s : (V → E) × E × (V → E)) :
    (consensusAdmmStep g ρ s).1 = fun i ↦ consensusLocalUpdate (g i) ρ s.2.1 (s.2.2 i) :=
  rfl

/-- Second-first component of `consensusAdmmStep` (`\eqref{eq: z update}`). -/
@[simp]
theorem consensusAdmmStep_snd_fst {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : V → E → ℝ) (ρ : ℝ) (s : (V → E) × E × (V → E)) :
    (consensusAdmmStep g ρ s).2.1 =
      consensusGlobalUpdate ρ (consensusAdmmStep g ρ s).1 s.2.2 :=
  rfl

/-- Second-second component of `consensusAdmmStep` (`\eqref{eq: dual update}`). -/
@[simp]
theorem consensusAdmmStep_snd_snd {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : V → E → ℝ) (ρ : ℝ) (s : (V → E) × E × (V → E)) :
    (consensusAdmmStep g ρ s).2.2 =
      consensusDualUpdate ρ (consensusAdmmStep g ρ s).1 (consensusAdmmStep g ρ s).2.1 s.2.2 :=
  rfl

end ConsensusADMMDefs

/-! ### Optimality of Local Subproblems and Dual Zero-Sum Invariant -/

section SubproblemAndDualSum

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `consensusLocalUpdate g ρ y lam` is the unique global minimizer of the local augmented
Lagrangian subproblem $x \mapsto g(x) + \langle \lambda, x \rangle + \frac{\rho}{2}\|x - y\|^2$
(`\eqref{eq: local update}`). -/
theorem isMinOn_localSubproblem_iff_eq_consensusLocalUpdate [CompleteSpace E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hlsc : LowerSemicontinuous g)
    {ρ : ℝ} (hρ : 0 < ρ) (y lam x' : E) :
    IsMinOn (fun x ↦ g x + ⟪lam, x⟫ + (ρ / 2) * ‖x - y‖ ^ 2) Set.univ x' ↔
      x' = consensusLocalUpdate g ρ y lam := by
  let τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.2 hρ.le)
  rw [consensusLocalUpdate_def,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe g)
      (convex_epigraph_coe hg) (lowerSemicontinuous_coe hlsc) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hτ_coe,
    localSubproblem_eq_penalized_add_const g hρ y lam x',
    localSubproblem_eq_penalized_add_const g hρ y lam w]
  exact add_le_add_iff_right (⟪lam, y⟫ - (ρ / 2) * ‖ρ⁻¹ • lam‖ ^ 2)

/-- Subdifferential optimality condition for `consensusLocalUpdate g ρ y lam`:
$-(\lambda + \rho (x' - y)) \in \partial g(x')$ at
$x' = \mathrm{consensusLocalUpdate}\ g\ \rho\ y\ \lambda$. -/
theorem neg_add_smul_sub_mem_subdifferential_consensusLocalUpdate [CompleteSpace E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hlsc : LowerSemicontinuous g)
    {ρ : ℝ} (hρ : 0 < ρ) (y lam : E) :
    -(lam + ρ • (consensusLocalUpdate g ρ y lam - y)) ∈
      TauCeti.subdifferential (innerₗ E) (fun w ↦ (g w : EReal))
        (consensusLocalUpdate g ρ y lam) := by
  let τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.2 hρ.le)
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe g)
    (convex_epigraph_coe hg) (lowerSemicontinuous_coe hlsc) hτ (y - ρ⁻¹ • lam)
  rw [← consensusLocalUpdate_def] at hsub
  have hid : ((τ : ℝ)⁻¹ • ((y - ρ⁻¹ • lam) - consensusLocalUpdate g ρ y lam)) =
      -(lam + ρ • (consensusLocalUpdate g ρ y lam - y)) := by
    rw [hτ_coe, inv_inv, smul_sub, smul_sub, smul_inv_smul₀ hρ.ne']
    module
  rwa [hid] at hsub

/-- Zero-sum dual invariant after any Consensus ADMM step (`\eqref{eq: z update}`,
`\eqref{eq: dual update}`): $\sum_{i \in \mathcal{V}} \lambda_i^{[t+1]} = 0$. -/
theorem sum_consensusDualUpdate_eq_zero [Fintype V] [Nonempty V] (g : V → E → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (s : (V → E) × E × (V → E)) :
    ∑ i : V, (consensusAdmmStep g ρ s).2.2 i = 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ρ * (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) = ρ := by field_simp [hN]
  have h2 : ρ * ((Fintype.card V : ℝ)⁻¹ * ρ⁻¹) * (Fintype.card V : ℝ) = 1 := by
    field_simp [hN, hρ.ne']
  simp only [consensusAdmmStep_snd_snd, consensusAdmmStep_snd_fst, consensusDualUpdate_def,
    consensusGlobalUpdate_def, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
    smul_add, h1, h2, one_smul]
  abel

/-- Every positive iterate `(consensusAdmmStep g ρ)^[t + 1] s₀` has zero-sum dual variables. -/
theorem sum_consensusAdmmStep_iterate_dual_eq_zero [Fintype V] [Nonempty V] (g : V → E → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (s₀ : (V → E) × E × (V → E)) (t : ℕ) :
    ∑ i : V, ((consensusAdmmStep g ρ)^[t + 1] s₀).2.2 i = 0 := by
  rw [Function.iterate_succ_apply']
  exact sum_consensusDualUpdate_eq_zero g hρ _

end SubproblemAndDualSum

/-! ### Strong Duality and KKT Saddle Point for the Surrogate Problem **P2** -/

section SurrogateStrongDuality

variable {V E : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of KKT dual multipliers $\lambda^* \in E^{\mathcal{V}}$ for the strongly convex
surrogate consensus problem **P2** (`\eqref{eq: Convex DC}`): at
$y^* = \mathrm{surrogateMinimizer}\ h\ z$, $\sum_{i \in \mathcal{V}} \lambda_i^* = 0$ and
$-\lambda_i^* \in \partial F_i^z(y^*)$ for all $i$. -/
theorem exists_kktMultipliers_surrogate [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) (z : E) :
    ∃ lamStar : V → E,
      (∑ i : V, lamStar i = 0) ∧
      ∀ i : V, -(lamStar i) ∈
        TauCeti.subdifferential (innerₗ E) (fun w ↦ (proxRegFun (f i) γ z w : EReal))
          (surrogateMinimizer h z) := by
  let yStar := surrogateMinimizer h z
  have hγα : 0 ≤ γ - α := (sub_pos.2 h.2.1).le
  have hmin : IsMinOn (fun y ↦ (surrogateMerit f γ z y : EReal)) Set.univ yStar := by
    intro y _
    exact EReal.coe_le_coe_iff.2 (surrogateMinimizer_isMinOn h z (mem_univ y))
  have hzero : (0 : E) ∈ TauCeti.subdifferential (innerₗ E)
      (fun y ↦ (surrogateMerit f γ z y : EReal)) yStar :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ E) (TauCeti.isProper_coe _) yStar).2 hmin
  have hsum_eq : (fun y ↦ (surrogateMerit f γ z y : EReal)) =
      fun y ↦ ((∑ i : V, (1 : ℝ) * proxRegFun (f i) γ z y : ℝ) : EReal) := by
    ext y
    simp [surrogateMerit_def]
  rw [hsum_eq, Optimization.subdifferential_innerₗ_sum_mul_of_finiteDimensional
    (fun _ ↦ zero_le_one)
    (fun i ↦ convexOn_of_strongConvexOn hγα (strongConvexOn_proxRegFun (h.2.2.2.1 i) γ z))
    yStar] at hzero
  obtain ⟨ξ, hξ, hsum0⟩ := hzero
  refine ⟨fun i ↦ -ξ i, ?_, fun i ↦ by simpa using hξ i⟩
  simp only [one_smul] at hsum0
  rw [Finset.sum_neg_distrib, ← hsum0, neg_zero]

/-- Augmented Lagrangian saddle-point strong duality for the strongly convex surrogate consensus
problem **P2** (`\eqref{eq: Convex DC}`): there exists $\lambda^*$ with $\sum_i \lambda_i^* = 0$
such that $((y^*, \dots, y^*), y^*, \lambda^*)$ is a global saddle point of the augmented
Lagrangian with saddle value $\Phi(z, y^*)$. -/
theorem isSaddlePoint_consensusAugLagrangian_surrogate [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 ≤ ρ) (z : E) :
    ∃ lamStar : V → E,
      (∑ i : V, lamStar i = 0) ∧
      (∀ (x : V → E) (y : E),
        surrogateMerit f γ z (surrogateMinimizer h z) ≤
          consensusAugLagrangian (fun i ↦ proxRegFun (f i) γ z) ρ x y lamStar) ∧
      (∀ lam : V → E,
        consensusAugLagrangian (fun i ↦ proxRegFun (f i) γ z) ρ
          (fun _ ↦ surrogateMinimizer h z) (surrogateMinimizer h z) lam =
          surrogateMerit f γ z (surrogateMinimizer h z)) := by
  obtain ⟨lamStar, hsum, hsub⟩ := exists_kktMultipliers_surrogate h z
  let yStar := surrogateMinimizer h z
  refine ⟨lamStar, hsum, fun x y ↦ ?_, fun lam ↦ ?_⟩
  · have hterm : ∀ i : V,
        proxRegFun (f i) γ z yStar ≤
          proxRegFun (f i) γ z (x i) + ⟪lamStar i, x i - yStar⟫ := by
      intro i
      have hmem := ((TauCeti.mem_subdifferential_iff (innerₗ E)).1 (hsub i)).2.2 (x i)
      rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmem
      linarith
    have hsum_inner : ∑ i : V, ⟪lamStar i, x i - yStar⟫ = ∑ i : V, ⟪lamStar i, x i - y⟫ := by
      have hid : ∀ i : V, ⟪lamStar i, x i - yStar⟫ =
          ⟪lamStar i, x i - y⟫ + ⟪lamStar i, y - yStar⟫ := fun i ↦ by
        rw [← inner_add_right, sub_add_sub_cancel]
      simp_rw [hid, Finset.sum_add_distrib, ← sum_inner, hsum, inner_zero_left, add_zero]
    have hpen : 0 ≤ ∑ i : V, (ρ / 2) * ‖x i - y‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    calc
      surrogateMerit f γ z yStar
          = ∑ i : V, proxRegFun (f i) γ z yStar := rfl
      _ ≤ ∑ i : V, (proxRegFun (f i) γ z (x i) + ⟪lamStar i, x i - yStar⟫) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i : V, proxRegFun (f i) γ z (x i) + ∑ i : V, ⟪lamStar i, x i - y⟫ := by
          rw [Finset.sum_add_distrib, hsum_inner]
      _ ≤ ∑ i : V, proxRegFun (f i) γ z (x i) + ∑ i : V, ⟪lamStar i, x i - y⟫ +
            ∑ i : V, (ρ / 2) * ‖x i - y‖ ^ 2 := le_add_of_nonneg_right hpen
      _ = consensusAugLagrangian (fun i ↦ proxRegFun (f i) γ z) ρ x y lamStar := by
          simp only [consensusAugLagrangian_def, Finset.sum_add_distrib, add_assoc]
  · exact consensusAugLagrangian_of_isConsensus _ ρ (fun _ ↦ rfl) lam

end SurrogateStrongDuality

/-! ### Lyapunov Energy, Fejér Descent, and Lemma 1 -/

section ConvergenceAnalysis

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E]

/-- Quadratic Lyapunov energy $V(y, \lambda) = \frac{\rho N}{2} \|y - y^*\|^2 +
\frac{1}{2\rho} \sum_{i \in \mathcal{V}} \|\lambda_i - \lambda_i^*\|^2$ for Consensus ADMM
around a KKT saddle point `(yStar, lamStar)`. -/
@[expose] noncomputable def consensusLyapunov (ρ : ℝ) (yStar : E) (lamStar : V → E)
    (s : (V → E) × E × (V → E)) : ℝ :=
  ((ρ * (Fintype.card V : ℝ)) / 2) * ‖s.2.1 - yStar‖ ^ 2 +
    (1 / (2 * ρ)) * ∑ i : V, ‖s.2.2 i - lamStar i‖ ^ 2

/-- Definitional unfolding of `consensusLyapunov`. -/
theorem consensusLyapunov_def (ρ : ℝ) (yStar : E) (lamStar : V → E)
    (s : (V → E) × E × (V → E)) :
    consensusLyapunov ρ yStar lamStar s =
      ((ρ * (Fintype.card V : ℝ)) / 2) * ‖s.2.1 - yStar‖ ^ 2 +
        (1 / (2 * ρ)) * ∑ i : V, ‖s.2.2 i - lamStar i‖ ^ 2 :=
  rfl

/-- Nonnegativity of `consensusLyapunov` when `0 < ρ`. -/
theorem consensusLyapunov_nonneg {ρ : ℝ} (hρ : 0 < ρ) (yStar : E) (lamStar : V → E)
    (s : (V → E) × E × (V → E)) :
    0 ≤ consensusLyapunov ρ yStar lamStar s := by
  rw [consensusLyapunov_def]
  have h1 : 0 ≤ ((ρ * (Fintype.card V : ℝ)) / 2) * ‖s.2.1 - yStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * ρ)) * ∑ i : V, ‖s.2.2 i - lamStar i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

section HilbertStepDescent

variable [InnerProductSpace ℝ E]

/-- One-step strong Fejér descent inequality for Consensus ADMM on `μ`-strongly convex, lower
semicontinuous local objectives around a KKT saddle point `(yStar, lamStar)`. -/
theorem consensusLyapunov_step_add_le [Nonempty V] [CompleteSpace E]
    {g : V → E → ℝ} {μ ρ : ℝ} (hμ : 0 ≤ μ)
    (hg : ∀ i : V, StrongConvexOn Set.univ μ (g i))
    (hlsc : ∀ i : V, LowerSemicontinuous (g i))
    (hρ : 0 < ρ) {yStar : E} {lamStar : V → E}
    (hsum_star : ∑ i : V, lamStar i = 0)
    (hsub_star : ∀ i : V, -(lamStar i) ∈
      TauCeti.subdifferential (innerₗ E) (fun w ↦ (g i w : EReal)) yStar)
    {s : (V → E) × E × (V → E)} (hsum_lam : ∑ i : V, s.2.2 i = 0) :
    consensusLyapunov ρ yStar lamStar (consensusAdmmStep g ρ s) +
      μ * ∑ i : V, ‖(consensusAdmmStep g ρ s).1 i - yStar‖ ^ 2 +
      ((ρ * (Fintype.card V : ℝ)) / 2) * ‖(consensusAdmmStep g ρ s).2.1 - s.2.1‖ ^ 2 +
      (ρ / 2) * ∑ i : V,
        ‖(consensusAdmmStep g ρ s).1 i - (consensusAdmmStep g ρ s).2.1‖ ^ 2 ≤
      consensusLyapunov ρ yStar lamStar s := by
  set s' := consensusAdmmStep g ρ s
  have hsum_lam' : ∑ i : V, s'.2.2 i = 0 := sum_consensusDualUpdate_eq_zero g hρ s
  have hmono : ∀ i : V, μ * ‖s'.1 i - yStar‖ ^ 2 ≤
      ⟪-(s'.2.2 i - lamStar i) - ρ • (s'.2.1 - s.2.1), s'.1 i - yStar⟫ := by
    intro i
    have h1 := mem_strongSubdifferential_coe_of_strongConvexOn (hg i)
      (neg_add_smul_sub_mem_subdifferential_consensusLocalUpdate
        (convexOn_of_strongConvexOn hμ (hg i)) (hlsc i) hρ s.2.1 (s.2.2 i))
    have h2 := mem_strongSubdifferential_coe_of_strongConvexOn (hg i) (hsub_star i)
    have hmin := TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential h1 h2
    change μ * ‖s'.1 i - yStar‖ ^ 2 ≤
      ⟪-(s.2.2 i + ρ • (s'.1 i - s.2.1)) - -(lamStar i), s'.1 i - yStar⟫ at hmin
    have hgrad : -(s.2.2 i + ρ • (s'.1 i - s.2.1)) - -(lamStar i) =
        -(s'.2.2 i - lamStar i) - ρ • (s'.2.1 - s.2.1) := by
      simp only [s', consensusAdmmStep_snd_snd, consensusDualUpdate_def]
      module
    rwa [hgrad] at hmin
  have hsum_mono : μ * ∑ i : V, ‖s'.1 i - yStar‖ ^ 2 ≤
      -(∑ i : V, ⟪s'.2.2 i - lamStar i, s'.1 i - yStar⟫) -
        ρ * ∑ i : V, ⟪s'.2.1 - s.2.1, s'.1 i - yStar⟫ := by
    calc
      μ * ∑ i : V, ‖s'.1 i - yStar‖ ^ 2
          = ∑ i : V, μ * ‖s'.1 i - yStar‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : V, ⟪-(s'.2.2 i - lamStar i) - ρ • (s'.2.1 - s.2.1), s'.1 i - yStar⟫ :=
          Finset.sum_le_sum fun i _ ↦ hmono i
      _ = -(∑ i : V, ⟪s'.2.2 i - lamStar i, s'.1 i - yStar⟫) -
            ρ * ∑ i : V, ⟪s'.2.1 - s.2.1, s'.1 i - yStar⟫ := by
          simp only [inner_sub_left, inner_neg_left, real_inner_smul_left, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hx_diff : ∀ i : V, s'.1 i - s'.2.1 = ρ⁻¹ • (s'.2.2 i - s.2.2 i) := fun i ↦ by
    simp only [s', consensusAdmmStep_snd_snd, consensusDualUpdate_def, add_sub_cancel_left,
      inv_smul_smul₀ hρ.ne']
  have hterm1 : ∑ i : V, ⟪s'.2.2 i - lamStar i, s'.1 i - yStar⟫ =
      (1 / (2 * ρ)) * ∑ i : V,
        (‖s'.2.2 i - lamStar i‖ ^ 2 + ‖s'.2.2 i - s.2.2 i‖ ^ 2 - ‖lamStar i - s.2.2 i‖ ^ 2) := by
    have hsplit : ∀ i : V, ⟪s'.2.2 i - lamStar i, s'.1 i - yStar⟫ =
        ⟪s'.2.2 i - lamStar i, s'.1 i - s'.2.1⟫ + ⟪s'.2.2 i - lamStar i, s'.2.1 - yStar⟫ :=
      fun i ↦ by rw [← inner_add_right, sub_add_sub_cancel]
    have horth : ∑ i : V, ⟪s'.2.2 i - lamStar i, s'.2.1 - yStar⟫ = 0 := by
      rw [← sum_inner, Finset.sum_sub_distrib, hsum_lam', hsum_star, sub_self, inner_zero_left]
    simp_rw [hsplit, Finset.sum_add_distrib, horth, add_zero, hx_diff, real_inner_smul_right,
      ← Finset.mul_sum]
    have hpol : ∀ i : V, ⟪s'.2.2 i - lamStar i, s'.2.2 i - s.2.2 i⟫ =
        (1 / 2) * (‖s'.2.2 i - lamStar i‖ ^ 2 + ‖s'.2.2 i - s.2.2 i‖ ^ 2 -
          ‖lamStar i - s.2.2 i‖ ^ 2) := fun i ↦ by
      linarith [two_mul_inner_sub_eq_norm_sq (s'.2.2 i) (lamStar i) (s.2.2 i)]
    simp_rw [hpol, ← Finset.mul_sum]
    ring
  have hterm2 : ρ * ∑ i : V, ⟪s'.2.1 - s.2.1, s'.1 i - yStar⟫ =
      ((ρ * (Fintype.card V : ℝ)) / 2) *
        (‖s'.2.1 - s.2.1‖ ^ 2 + ‖s'.2.1 - yStar‖ ^ 2 - ‖s.2.1 - yStar‖ ^ 2) := by
    have hsplit : ∀ i : V, ⟪s'.2.1 - s.2.1, s'.1 i - yStar⟫ =
        ⟪s'.2.1 - s.2.1, s'.1 i - s'.2.1⟫ + ⟪s'.2.1 - s.2.1, s'.2.1 - yStar⟫ :=
      fun i ↦ by rw [← inner_add_right, sub_add_sub_cancel]
    have horth : ∑ i : V, ⟪s'.2.1 - s.2.1, s'.1 i - s'.2.1⟫ = 0 := by
      rw [← inner_sum]
      simp_rw [hx_diff]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_lam', hsum_lam, sub_self, smul_zero,
        inner_zero_right]
    simp_rw [hsplit, Finset.sum_add_distrib, horth, zero_add, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hpol : ⟪s'.2.1 - s.2.1, s'.2.1 - yStar⟫ =
        (1 / 2) * (‖s'.2.1 - s.2.1‖ ^ 2 + ‖s'.2.1 - yStar‖ ^ 2 - ‖s.2.1 - yStar‖ ^ 2) := by
      linarith [two_mul_inner_sub_eq_norm_sq s'.2.1 s.2.1 yStar]
    rw [hpol]
    ring
  have hdual_prim : (1 / (2 * ρ)) * ∑ i : V, ‖s'.2.2 i - s.2.2 i‖ ^ 2 =
      (ρ / 2) * ∑ i : V, ‖s'.1 i - s'.2.1‖ ^ 2 := by
    have hnorm : ∀ i : V, ‖s'.2.2 i - s.2.2 i‖ ^ 2 = ρ ^ 2 * ‖s'.1 i - s'.2.1‖ ^ 2 := fun i ↦ by
      simp only [s', consensusAdmmStep_snd_snd, consensusDualUpdate_def, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    simp_rw [hnorm, ← Finset.mul_sum]
    field_simp [hρ.ne']
  have hsym : ∀ i : V, ‖lamStar i - s.2.2 i‖ ^ 2 = ‖s.2.2 i - lamStar i‖ ^ 2 :=
    fun i ↦ by rw [norm_sub_rev]
  rw [hterm1, hterm2] at hsum_mono
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym] at hsum_mono
  simp only [consensusLyapunov_def]
  linarith

private lemma norm_inv_smul_sum_sq_le {ι : Type*} (s : Finset ι) (u : ι → E) :
    ‖((s.card : ℝ)⁻¹) • ∑ k ∈ s, u k‖ ^ 2 ≤
      (1 / (s.card : ℝ)) * ∑ k ∈ s, ‖u k‖ ^ 2 := by
  rcases eq_or_ne s.card 0 with h0 | hne
  · simp [h0]
  · have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), mul_pow]
    calc
      (s.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ s, u k‖ ^ 2
          ≤ (s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, ‖u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_nonneg_of_avg s u) (sq_nonneg _)
      _ = (1 / (s.card : ℝ)) * ∑ k ∈ s, ‖u k‖ ^ 2 := by field_simp [hc.ne']

private lemma telescoping_consensusAdmmStep_surrogate [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) :
    ∃ (lamStar : V → E),
      ∀ T : ℕ,
        ∑ k ∈ Finset.range T,
          (((γ - α) * ∑ i : V,
              ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
                surrogateMinimizer h z‖ ^ 2) +
            ((ρ * (Fintype.card V : ℝ)) / 2) *
              ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1 -
                ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 1] s₀).2.1‖ ^ 2 +
            (ρ / 2) * ∑ i : V,
              ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
                ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1‖ ^ 2) ≤
          consensusLyapunov ρ (surrogateMinimizer h z) lamStar
            ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[1] s₀) := by
  obtain ⟨lamStar, hsum_star, hsub_star⟩ := exists_kktMultipliers_surrogate h z
  let step := consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ
  let yStar := surrogateMinimizer h z
  have hγα : 0 ≤ γ - α := (sub_pos.2 h.2.1).le
  have hg : ∀ i : V, StrongConvexOn Set.univ (γ - α) (proxRegFun (f i) γ z) :=
    fun i ↦ strongConvexOn_proxRegFun (h.2.2.2.1 i) γ z
  have hlsc : ∀ i : V, LowerSemicontinuous (proxRegFun (f i) γ z) :=
    fun i ↦ lowerSemicontinuous_proxRegFun (h.2.2.1 i) γ z
  have hstep : ∀ k : ℕ,
      consensusLyapunov ρ yStar lamStar (step^[k + 2] s₀) +
        ((γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2 +
          ((ρ * (Fintype.card V : ℝ)) / 2) * ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2 +
          (ρ / 2) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2) ≤
        consensusLyapunov ρ yStar lamStar (step^[k + 1] s₀) := by
    intro k
    have hiter : step^[k + 2] s₀ = step (step^[k + 1] s₀) := Function.iterate_succ_apply' _ _ _
    have hdesc := consensusLyapunov_step_add_le hγα hg hlsc hρ hsum_star hsub_star
      (sum_consensusAdmmStep_iterate_dual_eq_zero (fun i ↦ proxRegFun (f i) γ z) hρ s₀ k)
    dsimp only [step, yStar] at hiter ⊢
    rw [hiter]
    linarith
  refine ⟨lamStar, fun T ↦ ?_⟩
  let term : ℕ → ℝ := fun k ↦
    ((γ - α) * ∑ i : V,
        ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
          surrogateMinimizer h z‖ ^ 2) +
      ((ρ * (Fintype.card V : ℝ)) / 2) *
        ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1 -
          ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 1] s₀).2.1‖ ^ 2 +
      (ρ / 2) * ∑ i : V,
        ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
          ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1‖ ^ 2
  have htel : ∀ T : ℕ,
      consensusLyapunov ρ (surrogateMinimizer h z) lamStar
          ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[T + 1] s₀) +
        ∑ k ∈ Finset.range T, term k ≤
      consensusLyapunov ρ (surrogateMinimizer h z) lamStar
        ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[1] s₀) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hT : consensusLyapunov ρ (surrogateMinimizer h z) lamStar
            ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[T + 2] s₀) + term T ≤
          consensusLyapunov ρ (surrogateMinimizer h z) lamStar
            ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[T + 1] s₀) := hstep T
      linarith
  have hnonneg := consensusLyapunov_nonneg hρ (surrogateMinimizer h z) lamStar
    ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[T + 1] s₀)
  have htelT := htel T
  change ∑ k ∈ Finset.range T, term k ≤
    consensusLyapunov ρ (surrogateMinimizer h z) lamStar
      ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[1] s₀)
  linarith

private lemma tendsto_surrogate_residual_zero [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) :
    Tendsto (fun k : ℕ ↦
      ((γ - α) * ∑ i : V,
          ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
            surrogateMinimizer h z‖ ^ 2) +
        ((ρ * (Fintype.card V : ℝ)) / 2) *
          ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1 -
            ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 1] s₀).2.1‖ ^ 2 +
        (ρ / 2) * ∑ i : V,
          ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
            ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨_, htel⟩ := telescoping_consensusAdmmStep_surrogate h hρ z s₀
  have hγα : 0 < γ - α := sub_pos.2 h.2.1
  refine tendsto_zero_of_sum_range_le (fun k ↦ ?_) htel
  have h1 : 0 ≤ (γ - α) * ∑ i : V,
      ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
        surrogateMinimizer h z‖ ^ 2 :=
    mul_nonneg hγα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ((ρ * (Fintype.card V : ℝ)) / 2) *
      ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1 -
        ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 1] s₀).2.1‖ ^ 2 := by
    positivity
  have h3 : 0 ≤ (ρ / 2) * ∑ i : V,
      ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
        ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Global convergence of every local primal variable $x_i^{[t]}$ generated by Consensus ADMM on
the strongly convex surrogate problem **P2** to `surrogateMinimizer h z`. -/
theorem tendsto_consensusAdmmStep_surrogate_fst [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) (i : V) :
    Tendsto (fun t ↦ ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[t] s₀).1 i)
      atTop (𝓝 (surrogateMinimizer h z)) := by
  let step := consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ
  let yStar := surrogateMinimizer h z
  have hγα : 0 < γ - α := sub_pos.2 h.2.1
  have hd_lim := tendsto_surrogate_residual_zero h hρ z s₀
  have hx_sq : Tendsto (fun k ↦ ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hd_lim.div_const (γ - α))
    rw [le_div_iff₀' hγα]
    have hle_sum : ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2 ≤
        ∑ j : V, ‖(step^[k + 2] s₀).1 j - yStar‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖(step^[k + 2] s₀).1 j - yStar‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ((ρ * (Fintype.card V : ℝ)) / 2) *
        ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2 := by positivity
    have h3 : 0 ≤ (ρ / 2) * ∑ j : V, ‖(step^[k + 2] s₀).1 j - (step^[k + 2] s₀).2.1‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    dsimp only [step, yStar] at hle_sum h2 h3 ⊢
    nlinarith
  have hx_norm : Tendsto (fun k ↦ ‖(step^[k + 2] s₀).1 i - yStar‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hx_sq.sqrt
  exact (tendsto_add_atTop_iff_nat 2).1 (tendsto_iff_norm_sub_tendsto_zero.2 hx_norm)

/-- Global convergence of the consensus variable $y^{[t]}$ generated by Consensus ADMM on the
strongly convex surrogate problem **P2** to the unique surrogate minimizer
`surrogateMinimizer h z`. -/
theorem tendsto_consensusAdmmStep_surrogate_snd_fst [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) :
    Tendsto (fun t ↦ ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[t] s₀).2.1)
      atTop (𝓝 (surrogateMinimizer h z)) := by
  let step := consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ
  let yStar := surrogateMinimizer h z
  let i₀ : V := Classical.arbitrary V
  have hγα : 0 < γ - α := sub_pos.2 h.2.1
  have hd_lim := tendsto_surrogate_residual_zero h hρ z s₀
  have hcons_sq : Tendsto (fun k ↦ ‖(step^[k + 2] s₀).1 i₀ - (step^[k + 2] s₀).2.1‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hd_lim.div_const (ρ / 2))
    rw [le_div_iff₀' (by positivity : 0 < ρ / 2)]
    have hle_sum : ‖(step^[k + 2] s₀).1 i₀ - (step^[k + 2] s₀).2.1‖ ^ 2 ≤
        ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have h1 : 0 ≤ (γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2 :=
      mul_nonneg hγα.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have h2 : 0 ≤ ((ρ * (Fintype.card V : ℝ)) / 2) *
        ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2 := by positivity
    dsimp only [step, yStar] at hle_sum h1 h2 ⊢
    nlinarith
  have hcons_norm : Tendsto (fun k ↦ ‖(step^[k + 2] s₀).1 i₀ - (step^[k + 2] s₀).2.1‖)
      atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hcons_sq.sqrt
  have hx_lim : Tendsto (fun k ↦ (step^[k + 2] s₀).1 i₀) atTop (𝓝 yStar) :=
    (tendsto_consensusAdmmStep_surrogate_fst h hρ z s₀ i₀).comp (tendsto_add_atTop_nat 2)
  have hcons_lim : Tendsto (fun k ↦ (step^[k + 2] s₀).1 i₀ - (step^[k + 2] s₀).2.1)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hcons_norm
  have hy_shift : Tendsto (fun k ↦ (step^[k + 2] s₀).2.1) atTop (𝓝 yStar) := by
    simpa using hx_lim.sub hcons_lim
  exact (tendsto_add_atTop_iff_nat 2).1 hy_shift

/-- Explicit $O(1/T)$ sublinear Cesàro-averaged squared residual bound for Consensus ADMM on the
strongly convex surrogate problem **P2**. -/
theorem ergodic_consensusAdmmStep_residual_le [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (((γ - α) * ∑ i : V,
            ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
              surrogateMinimizer h z‖ ^ 2) +
          ((ρ * (Fintype.card V : ℝ)) / 2) *
            ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1 -
              ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 1] s₀).2.1‖ ^ 2 +
          (ρ / 2) * ∑ i : V,
            ‖((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).1 i -
              ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[k + 2] s₀).2.1‖ ^ 2) ≤
        C / (T : ℝ) := by
  obtain ⟨lamStar, htel⟩ := telescoping_consensusAdmmStep_surrogate h hρ z s₀
  refine ⟨consensusLyapunov ρ (surrogateMinimizer h z) lamStar
    ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[1] s₀),
    consensusLyapunov_nonneg hρ _ _ _, fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (htel T) hTpos.le

/-- Explicit $O(1/T)$ sublinear residual bound for the ergodic time-averaged iterates
$\bar{x}_i^{(T)} = \frac{1}{T}\sum_{k=0}^{T-1} x_i^{[k+2]}$ and
$\bar{y}^{(T)} = \frac{1}{T}\sum_{k=0}^{T-1} y^{[k+2]}$. -/
theorem ergodicAverage_consensusAdmmStep_residual_le [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) (z : E)
    (s₀ : (V → E) × E × (V → E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      let step := consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ
      let xBar : V → E := fun i ↦ ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i
      let yBar : E := ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, (step^[k + 2] s₀).2.1
      (γ - α) * ∑ i : V, ‖xBar i - surrogateMinimizer h z‖ ^ 2 +
        (ρ / 2) * ∑ i : V, ‖xBar i - yBar‖ ^ 2 ≤ C / (T : ℝ) := by
  obtain ⟨C, hC0, herg⟩ := ergodic_consensusAdmmStep_residual_le h hρ z s₀
  refine ⟨C, hC0, fun T hT ↦ ?_⟩
  dsimp only
  let step := consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ
  let yStar := surrogateMinimizer h z
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  have hγα : 0 < γ - α := sub_pos.2 h.2.1
  have hJensen_x : ∀ i : V,
      ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) - yStar‖ ^ 2 ≤
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2 := by
    intro i
    have hdiff : ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) - yStar =
        ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, ((step^[k + 2] s₀).1 i - yStar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
    rw [hdiff]
    simpa [Finset.card_range] using norm_inv_smul_sum_sq_le (Finset.range T)
      (fun k ↦ (step^[k + 2] s₀).1 i - yStar)
  have hJensen_cons : ∀ i : V,
      ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) -
          ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).2.1)‖ ^ 2 ≤
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2 := by
    intro i
    have hdiff : ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) -
        ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).2.1) =
        ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, ((step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    simpa [Finset.card_range] using norm_inv_smul_sum_sq_le (Finset.range T)
      (fun k ↦ (step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1)
  have h1 : (γ - α) * ∑ i : V,
      ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) - yStar‖ ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ((γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2) := by
    calc
      (γ - α) * ∑ i : V,
          ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) - yStar‖ ^ 2
          ≤ (γ - α) * ∑ i : V,
              ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hJensen_x i) hγα.le
      _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ((γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring
  have h2 : (ρ / 2) * ∑ i : V,
      ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) -
        ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).2.1)‖ ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ((ρ / 2) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2) := by
    calc
      (ρ / 2) * ∑ i : V,
          ‖((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).1 i) -
            ((T : ℝ)⁻¹) • (∑ k ∈ Finset.range T, (step^[k + 2] s₀).2.1)‖ ^ 2
          ≤ (ρ / 2) * ∑ i : V, ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hJensen_cons i) (by positivity)
      _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ((ρ / 2) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring
  have hmid : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      (((ρ * (Fintype.card V : ℝ)) / 2) *
        ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
  have hsum_split : (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      (((γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2) +
        ((ρ * (Fintype.card V : ℝ)) / 2) *
          ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2 +
        (ρ / 2) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2) =
      ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ((γ - α) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - yStar‖ ^ 2)) +
      ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (((ρ * (Fintype.card V : ℝ)) / 2) *
          ‖(step^[k + 2] s₀).2.1 - (step^[k + 1] s₀).2.1‖ ^ 2)) +
      ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        ((ρ / 2) * ∑ i : V, ‖(step^[k + 2] s₀).1 i - (step^[k + 2] s₀).2.1‖ ^ 2)) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hergT := herg T hT
  dsimp only [step, yStar] at h1 h2 hmid hsum_split
  linarith

/-- Finite-time triggering of the inner stopping criterion `\eqref{eq: criterion}`: whenever
`surrogateMinimizer h z ≠ z`, Consensus ADMM reaches an iterate $y^{[t+1]}$ satisfying
$\Phi(z, y^{[t+1]}) < \Phi(z, z)$ in finitely many steps. -/
theorem exists_innerStoppingCriterion_of_ne_surrogateMinimizer [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {α γ ρ : ℝ} (h : Assumptions f α γ) (hρ : 0 < ρ) {z : E}
    (hne : surrogateMinimizer h z ≠ z) (s₀ : (V → E) × E × (V → E)) :
    ∃ t : ℕ,
      surrogateMerit f γ z
        ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[t + 1] s₀).2.1 <
        surrogateMerit f γ z z := by
  have hγα : 0 ≤ γ - α := (sub_pos.2 h.2.1).le
  have hcont : Continuous (surrogateMerit f γ z) := by
    classical
    have hsum : ∀ s : Finset V, Continuous fun y : E ↦ ∑ i ∈ s, proxRegFun (f i) γ z y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t hat ih =>
        have heq : (fun y : E ↦ ∑ i ∈ insert a t, proxRegFun (f i) γ z y) =
            fun y ↦ proxRegFun (f a) γ z y + ∑ i ∈ t, proxRegFun (f i) γ z y :=
          funext fun y ↦ Finset.sum_insert hat
        rw [heq]
        exact (convexOn_of_strongConvexOn hγα
          (strongConvexOn_proxRegFun (h.2.2.2.1 a) γ z)).locallyLipschitz.continuous.add ih
    exact hsum Finset.univ
  have hlim : Tendsto
      (fun t ↦ surrogateMerit f γ z
        ((consensusAdmmStep (fun i ↦ proxRegFun (f i) γ z) ρ)^[t + 1] s₀).2.1)
      atTop (𝓝 (surrogateMerit f γ z (surrogateMinimizer h z))) :=
    (hcont.tendsto _).comp
      ((tendsto_consensusAdmmStep_surrogate_snd_fst h hρ z s₀).comp (tendsto_add_atTop_nat 1))
  exact (hlim.eventually_lt_const (surrogateMerit_surrogateMinimizer_lt_self h hne)).exists

end HilbertStepDescent

end ConvergenceAnalysis

end Papers.arxiv_2607_17495
