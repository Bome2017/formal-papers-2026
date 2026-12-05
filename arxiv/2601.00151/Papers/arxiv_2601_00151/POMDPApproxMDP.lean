module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_00151.POMDPBeliefMDP

import TauCeti.MeasureTheory.Integral.Bind

/-!
# $\pi$-Approximate Finite-Memory MDP and Optimal Bellman Equations (Section 4.3)

Formalizes the $\pi$-approximate finite-memory MDP (`approxFinMemCost`, `approxFinMemKernel`),
its policy value `approxPolicyValue` and contractive Bellman operator (`approxBellmanOp`,
`approxBellmanMap_contracting`, `approxBellmanOp_fixedPoint_unique`), as well as the optimal
Bellman fixed-point characterization (`optBellmanFun`, `mdpOptValue`, `approxOptValue`) and
measurable $\delta$-optimal selectors (`exists_measurable_delta_opt_selector`) from Section 4.3 of
`arXiv:2601.00151v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.approxFinMemCost`, `Papers.arxiv_2601_00151.approxFinMemKernel`,
  `Papers.arxiv_2601_00151.approxPolicyValue`, `Papers.arxiv_2601_00151.approxBellmanOp`:
  $\pi$-approximate stage cost, transition kernel, policy value, and Bellman operator $T^N$.
- `Papers.arxiv_2601_00151.approxBellmanMap_contracting`,
  `Papers.arxiv_2601_00151.approxBellmanOp_fixedPoint_unique`: Banach fixed-point uniqueness on
  bounded measurable functions `BddMeasFun`.
- `Papers.arxiv_2601_00151.optBellmanFun`, `Papers.arxiv_2601_00151.mdpOptValue`,
  `Papers.arxiv_2601_00151.approxOptValue`: optimal Bellman operator and discounted value.
- `Papers.arxiv_2601_00151.exists_measurable_delta_opt_selector`: measurable $\delta$-optimal
  action selector for countable action spaces.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.3
  (`\label{app_section}`, `\label{cost_window}`, `\label{eta_N}`, `\label{fin_mem_Bellman}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Helpers

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma measurable_nat_find {S : Type*} [MeasurableSpace S] {P : ℕ → S → Prop}
    [∀ s, DecidablePred (P · s)] (hex : ∀ s, ∃ n, P n s)
    (hPm : ∀ n, MeasurableSet {s | P n s}) : Measurable fun s ↦ Nat.find (hex s) := fun A _ ↦ by
  rw [show (fun s ↦ Nat.find (hex s)) ⁻¹' A = ⋃ n ∈ A, {s | Nat.find (hex s) = n} by
    ext s; simp]
  exact MeasurableSet.biUnion (Set.to_countable A) fun n _ ↦ by
    rw [show {s | Nat.find (hex s) = n} = {s | P n s} ∩ ⋂ k ∈ Finset.range n, {s | ¬ P k s} by
      ext s; simp [Nat.find_eq_iff]]
    exact (hPm n).inter (Finset.measurableSet_biInter _ fun k _ ↦ (hPm k).compl)

theorem geom_series_le_of_step {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {a b : ℕ → ℝ}
    (hC : ∀ t, |a t| ≤ C) (hstep : ∀ t, a t ≤ b t + β * a (t + 1))
    (hsum : Summable fun t ↦ β ^ t * b t) : a 0 ≤ ∑' t : ℕ, β ^ t * b t := by
  have htele : ∀ T : ℕ, a 0 ≤ (∑ t ∈ Finset.range T, β ^ t * b t) + β ^ T * a T := fun T ↦ by
    have h0 := Finset.sum_range_sub' (fun t ↦ β ^ t * a t) T
    have hle : ∑ t ∈ Finset.range T, (β ^ t * a t - β ^ (t + 1) * a (t + 1)) ≤
        ∑ t ∈ Finset.range T, β ^ t * b t := Finset.sum_le_sum fun t _ ↦ by
      have := mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hβ₀ t); rw [pow_succ']; linarith
    rw [pow_zero, one_mul] at h0; linarith
  have hpow : Tendsto (fun T : ℕ ↦ β ^ T * a T) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun T : ℕ ↦ β ^ T * C) (fun T ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ T)]
      exact mul_le_mul_of_nonneg_left (hC T) (pow_nonneg hβ₀ T))
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const C)
  have htend := hsum.hasSum.tendsto_sum_nat.add hpow
  rw [add_zero] at htend; exact ge_of_tendsto htend (Eventually.of_forall htele)

theorem bddBelow_range_bellman {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η] {β M C : ℝ}
    (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β) {f : S → ℝ} (hf_bdd : ∀ s, |f s| ≤ C) (s : S) :
    BddBelow (Set.range fun u : U ↦ c s u + β * ∫ s₁, f s₁ ∂(η (s, u))) ∧
      ∀ u, |c s u + β * ∫ s₁, f s₁ ∂(η (s, u))| ≤ max M 0 + β * max C 0 := by
  have hg : ∀ u : U, |c s u + β * ∫ s₁, f s₁ ∂(η (s, u))| ≤ max M 0 + β * max C 0 := fun u ↦ by
    refine (abs_add_le _ _).trans (add_le_add ((hM s u).trans (le_max_left _ _)) ?_)
    rw [abs_mul, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_ae_le (ae_of_all _ fun s₁ ↦
      (hf_bdd s₁).trans (le_max_left _ _))) hβ₀
  exact ⟨⟨-(max M 0 + β * max C 0), Set.forall_mem_range.mpr fun u ↦ (abs_le.mp (hg u)).1⟩, hg⟩

end Helpers

/-! ### Section 4.3: $\pi$-Approximate Finite-Memory MDP -/

section ApproxFinMemMDP

variable {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]

/-- Approximate stage cost $\hat{c}_\pi(h, u) := \hat{c}(\pi, h, u)$ fixing prior $\pi$. -/
noncomputable def approxFinMemCost (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (h : FinMemHistory Y U N) (u : U) : ℝ := finMemBelCost P N (π, h) u

theorem approxFinMemCost_def (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (h : FinMemHistory Y U N) (u : U) :
    approxFinMemCost P N π h u = finMemBelCost P N (π, h) u := by rfl

theorem measurable_approxFinMemCost (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M) :
    Measurable (Function.uncurry (approxFinMemCost P N π)) :=
  (measurable_finMemBelCost P N hM).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem abs_approxFinMemCost_le (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M) (h : FinMemHistory Y U N) (u : U) :
    |approxFinMemCost P N π h u| ≤ M := abs_finMemBelCost_le P N hM (π, h) u

/-- Approximate kernel $\eta_\pi(h' \mid h, u) := \eta(\mathcal{P}(X), h' \mid \pi, h, u)$. -/
noncomputable def approxFinMemKernel (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) :
    Kernel (FinMemHistory Y U N × U) (FinMemHistory Y U N) :=
  ((finMemBelKernel P N).comap (fun q : FinMemHistory Y U N × U ↦ ((π, q.1), q.2))
    (by fun_prop)).map Prod.snd

theorem approxFinMemKernel_def (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) :
    approxFinMemKernel P N π =
      ((finMemBelKernel P N).comap (fun q : FinMemHistory Y U N × U ↦ ((π, q.1), q.2))
        (by fun_prop)).map Prod.snd := by rfl

instance instIsMarkovKernel_approxFinMemKernel (P : POMDP X Y U) (N : ℕ)
    (π : ProbabilityMeasure X) : IsMarkovKernel (approxFinMemKernel P N π) := by
  rw [approxFinMemKernel]; exact Kernel.IsMarkovKernel.map _ measurable_snd

theorem approxFinMemKernel_eq_nextObs_map (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (h : FinMemHistory Y U N) (u : U) :
    approxFinMemKernel P N π (h, u) = (nextObsKernel P N ((π, h), u)).map (shiftHistory h u) := by
  rw [approxFinMemKernel, Kernel.map_apply _ measurable_snd, Kernel.comap_apply]
  exact finMemBelKernel_map_snd P N (π, h) u

/-- Policy value $J_\beta^N(h_0, \gamma^N)$ in the $\pi$-approximate finite-memory MDP. -/
noncomputable def approxPolicyValue (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) (h₀ : FinMemHistory Y U N) : ℝ :=
  mdpPolicyValue (approxFinMemCost P N π) (approxFinMemKernel P N π) γN P.β h₀

theorem approxPolicyValue_def (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) (h₀ : FinMemHistory Y U N) :
    approxPolicyValue P N π γN h₀ =
      mdpPolicyValue (approxFinMemCost P N π) (approxFinMemKernel P N π) γN P.β h₀ := by rfl

/-- Finite-memory policy Bellman operator $T^N$ on bounded measurable functions. -/
noncomputable def approxBellmanOp (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) (f : FinMemHistory Y U N → ℝ)
    (h : FinMemHistory Y U N) : ℝ :=
  policyBellmanFun (approxFinMemCost P N π) (approxFinMemKernel P N π) γN P.β f h

theorem approxBellmanOp_apply (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) (f : FinMemHistory Y U N → ℝ)
    (h : FinMemHistory Y U N) : approxBellmanOp P N π γN f h =
      ∫ u, (approxFinMemCost P N π h u +
        P.β * ∫ h₁, f h₁ ∂(approxFinMemKernel P N π (h, u))) ∂(γN h) := by
  rw [approxBellmanOp, policyBellmanFun_apply]

theorem approxBellmanOp_approxPolicyValue_eq (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] {M : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) :
    approxBellmanOp P N π γN (approxPolicyValue P N π γN) = approxPolicyValue P N π γN :=
  policyBellmanFun_mdpPolicyValue_eq (measurable_approxFinMemCost P N π hM)
    (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one

/-- Complete normed space of bounded measurable real functions on `α`. -/
abbrev BddMeasFun (α : Type*) [MeasurableSpace α] :=
  {f : lp (fun _ : α ↦ ℝ) ∞ // Measurable (f : α → ℝ)}

private lemma isClosed_bddMeasFun (α : Type*) [MeasurableSpace α] :
    IsClosed {f : lp (fun _ : α ↦ ℝ) ∞ | Measurable (f : α → ℝ)} := by
  refine IsSeqClosed.isClosed fun f g hf hlim ↦
    measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun x ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ lp.norm_apply_le_norm (by simp)
    (f n - g) x) (tendsto_iff_norm_sub_tendsto_zero.mp hlim)

private lemma completeSpace_bddMeasFun (α : Type*) [MeasurableSpace α] :
    CompleteSpace (BddMeasFun α) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_bddMeasFun α).isComplete

/-- Construct a `BddMeasFun` from a bounded measurable function. -/
noncomputable def bddMeasFun_mk {α : Type*} [MeasurableSpace α] (f : α → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : BddMeasFun α :=
  ⟨⟨f, memℓp_infty ⟨C, Set.forall_mem_range.mpr fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩⟩,
    hf⟩

private lemma lp_abs_le {α : Type*} [MeasurableSpace α] (f : BddMeasFun α) (x : α) :
    |f.1 x| ≤ ‖f.1‖ := by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) f.1 x

private lemma bddMeasFun_nonempty (α : Type*) [MeasurableSpace α] : Nonempty (BddMeasFun α) :=
  ⟨bddMeasFun_mk 0 measurable_const (C := 0) fun _ ↦ by simp⟩

private lemma abs_integral_sub_le_dist {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : BddMeasFun α) :
    |∫ x, f.1 x ∂μ - ∫ x, g.1 x ∂μ| ≤ dist f g := by
  rw [← integral_sub (int_abs f.2 (lp_abs_le f)) (int_abs g.2 (lp_abs_le g))]
  refine abs_integral_le_of_ae_le (ae_of_all _ fun x ↦ ?_)
  have hn := lp.norm_apply_le_norm (by simp) (f.1 - g.1) x
  rwa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, ← Subtype.dist_eq] at hn

/-- Contractive Bellman operator map on `BddMeasFun` for the $\pi$-approximate MDP. -/
noncomputable def approxBellmanMap (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    (f : BddMeasFun (FinMemHistory Y U N)) : BddMeasFun (FinMemHistory Y U N) :=
  bddMeasFun_mk (approxBellmanOp P N π γN (f.1 : FinMemHistory Y U N → ℝ))
    (by
      rw [show approxBellmanOp P N π γN (f.1 : _ → ℝ) = fun h ↦ ∫ u, (approxFinMemCost P N π h u +
        P.β * ∫ h₁, (f.1 : _ → ℝ) h₁ ∂(approxFinMemKernel P N π (h, u))) ∂(γN h) from
        funext fun h ↦ approxBellmanOp_apply P N π γN _ h]
      exact ((measurable_approxFinMemCost P N π hM).add ((f.2.stronglyMeasurable.integral_kernel
        ).const_mul P.β).measurable).stronglyMeasurable.integral_kernel_prod_right.measurable)
    (C := max M 0 + P.β * ‖f.1‖) (fun h ↦ by
      rw [approxBellmanOp_apply]
      refine abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ (abs_add_le _ _).trans (add_le_add
        ((abs_approxFinMemCost_le P N π hM h u).trans (le_max_left _ _)) ?_))
      rw [abs_mul, abs_of_nonneg P.hβ_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_ae_le (ae_of_all _ (lp_abs_le f)))
        P.hβ_nonneg)

theorem approxBellmanMap_contracting (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] {M : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) :
    ContractingWith P.β.toNNReal (approxBellmanMap P N π γN hM) := by
  refine ⟨by simpa [Real.toNNReal_lt_one] using P.hβ_lt_one,
    LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg (by simp) dist_nonneg) fun h ↦ ?_
  change |approxBellmanOp P N π γN (f.1 : _ → ℝ) h - approxBellmanOp P N π γN (g.1 : _ → ℝ) h| ≤ _
  have hint (k : BddMeasFun (FinMemHistory Y U N)) : Integrable (fun u ↦
      approxFinMemCost P N π h u + P.β * ∫ h₁, (k.1 : _ → ℝ) h₁ ∂(approxFinMemKernel P N π (h, u)))
      (γN h) :=
    int_abs (((measurable_approxFinMemCost P N π hM).add ((k.2.stronglyMeasurable.integral_kernel
      ).const_mul P.β).measurable).comp measurable_prodMk_left) (C := max M 0 + P.β * ‖k.1‖)
      fun u ↦ (abs_add_le _ _).trans (add_le_add ((abs_approxFinMemCost_le P N π hM h u).trans
        (le_max_left _ _)) (by
        rw [abs_mul, abs_of_nonneg P.hβ_nonneg]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_of_ae_le (ae_of_all _ (lp_abs_le k)))
          P.hβ_nonneg))
  rw [approxBellmanOp_apply, approxBellmanOp_apply, ← integral_sub (hint f) (hint g)]
  refine abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg P.hβ_nonneg,
    Real.coe_toNNReal _ P.hβ_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_dist _ f g) P.hβ_nonneg

theorem approxBellmanOp_fixedPoint_unique (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    {f : FinMemHistory Y U N → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ h, |f h| ≤ C)
    (hfp : approxBellmanOp P N π γN f = f) : f = approxPolicyValue P N π γN := by
  obtain ⟨C, hC⟩ := hf_bdd
  have := bddMeasFun_nonempty (FinMemHistory Y U N)
  have := completeSpace_bddMeasFun (FinMemHistory Y U N)
  have hc := approxBellmanMap_contracting P N π γN hM
  have hf1 : Function.IsFixedPt (approxBellmanMap P N π γN hM) (bddMeasFun_mk f hf hC) :=
    Subtype.ext (lp.ext hfp)
  have hf2 : Function.IsFixedPt (approxBellmanMap P N π γN hM) (bddMeasFun_mk
      (approxPolicyValue P N π γN) (measurable_mdpPolicyValue (measurable_approxFinMemCost P N π hM)
      (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one)
      (abs_mdpPolicyValue_le (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one)) :=
    Subtype.ext (lp.ext (approxBellmanOp_approxPolicyValue_eq P N π γN hM))
  ext h; exact congrArg (fun k : BddMeasFun (FinMemHistory Y U N) ↦ (k.1 : _ → ℝ) h)
    ((hc.fixedPoint_unique hf1).trans (hc.fixedPoint_unique hf2).symm)

end ApproxFinMemMDP

/-! ### Optimal Bellman Equation and Measurable $\delta$-Optimal Selectors -/

section OptBellmanHelpers

/-- Optimal Bellman operator $(T^* f)(s) := \inf_{u} (c(s, u) + \beta \int f\,d\eta(s, u))$. -/
noncomputable def optBellmanFun {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (c : S → U → ℝ) (η : Kernel (S × U) S) (β : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  ⨅ u : U, (c s u + β * ∫ s₁, f s₁ ∂(η (s, u)))

@[simp]
theorem optBellmanFun_apply {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (c : S → U → ℝ) (η : Kernel (S × U) S) (β : ℝ) (f : S → ℝ) (s : S) :
    optBellmanFun c η β f s = ⨅ u : U, (c s u + β * ∫ s₁, f s₁ ∂(η (s, u))) := by rfl

/-- Optimal infinite-horizon discounted MDP value $V^*(s_0) := \inf_\gamma J_\beta(s_0, \gamma)$. -/
noncomputable def mdpOptValue {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η] (β : ℝ) (s₀ : S) : ℝ :=
  ⨅ γ : HistPolicy S U, mdpHistValue c η γ β s₀

theorem mdpOptValue_def {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η] (β : ℝ) (s₀ : S) :
    mdpOptValue c η β s₀ = ⨅ γ : HistPolicy S U, mdpHistValue c η γ β s₀ := by rfl

/-- Optimal value $J_\beta^N(h_0)$ in the $\pi$-approximate finite-memory MDP. -/
noncomputable def approxOptValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) (h₀ : FinMemHistory Y U N) : ℝ :=
  mdpOptValue (approxFinMemCost P N π) (approxFinMemKernel P N π) P.β h₀

theorem approxOptValue_def {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) (h₀ : FinMemHistory Y U N) :
    approxOptValue P N π h₀ =
      mdpOptValue (approxFinMemCost P N π) (approxFinMemKernel P N π) P.β h₀ := by rfl

private lemma abs_mdpHistValue_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η] {γ : HistPolicy S U}
    {β M : ℝ} (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s₀ : S) :
    |mdpHistValue c η γ β s₀| ≤ M / (1 - β) := by
  have hle : ∀ t : ℕ, ‖β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ)‖ ≤
      M * β ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦ hM _ _))
      (pow_nonneg hβ₀ t)
  have hsum : Summable fun t : ℕ ↦ M * β ^ t := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M
  have hts : Summable fun t : ℕ ↦
      β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) :=
    hsum.of_norm_bounded hle
  rw [mdpHistValue_apply, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hts.norm).trans ((Summable.tsum_le_tsum hle hts.norm hsum).trans_eq
    ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]

theorem abs_mdpOptValue_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] [Nonempty U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η] {β M : ℝ}
    (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s₀ : S) :
    |mdpOptValue c η β s₀| ≤ M / (1 - β) := by
  have : Nonempty (HistPolicy S U) :=
    ⟨⟨fun _ ↦ Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const,
      fun _ ↦ inferInstance⟩⟩
  refine abs_le.mpr ⟨le_ciInf fun γ ↦ (abs_le.mp (abs_mdpHistValue_le hM hβ₀ hβ₁ s₀)).1, ?_⟩
  exact (ciInf_le ⟨-(M / (1 - β)), Set.forall_mem_range.mpr fun γ ↦
    (abs_le.mp (abs_mdpHistValue_le hM hβ₀ hβ₁ s₀)).1⟩ (Classical.arbitrary _)).trans
    (abs_le.mp (abs_mdpHistValue_le hM hβ₀ hβ₁ s₀)).2

private lemma optValue_le_mdpHistValue {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η] {β M C : ℝ}
    (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {f : S → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s, |f s| ≤ C)
    (hf_sub : ∀ s u, f s ≤ c s u + β * ∫ s₁, f s₁ ∂(η (s, u)))
    (γ : HistPolicy S U) (s₀ : S) : f s₀ ≤ mdpHistValue c η γ β s₀ := by
  let P := mdpHistLaw η (Measure.dirac s₀) γ
  have hstep : ∀ t : ℕ, ∫ ω, f (ω t).1 ∂P ≤
      ∫ ω, c (ω t).1 (ω t).2 ∂P + β * ∫ ω, f (ω (t + 1)).1 ∂P := fun t ↦ by
    let μt := P.map (fun ω ↦ ω t)
    have hfl : ∫ ω, f (ω t).1 ∂P = ∫ p : S × U, f p.1 ∂μt :=
      (integral_map (μ := P) (φ := fun ω ↦ ω t) (measurable_pi_apply t).aemeasurable
        (hf_meas.comp measurable_fst).aestronglyMeasurable).symm
    have hcl : ∫ ω, c (ω t).1 (ω t).2 ∂P = ∫ p : S × U, Function.uncurry c p ∂μt :=
      (integral_map (μ := P) (φ := fun ω ↦ ω t) (measurable_pi_apply t).aemeasurable
        hc.aestronglyMeasurable).symm
    have hfr : ∫ ω, f (ω (t + 1)).1 ∂P = ∫ p : S × U, (∫ s₁, f s₁ ∂(η p)) ∂μt := by
      rw [← integral_map (μ := P) (φ := fun ω ↦ (ω (t + 1)).1)
        (measurable_fst.comp (measurable_pi_apply (t + 1))).aemeasurable
        hf_meas.aestronglyMeasurable, mdpHistLaw_map_succ_fst η (Measure.dirac s₀) γ t]
      exact Measure.integral_bind (Kernel.aemeasurable η) (int_abs hf_meas hf_bdd)
    have hic := int_abs (μ := μt) hc fun p ↦ hM p.1 p.2
    have hif := (int_abs (μ := μt) (hf_meas.stronglyMeasurable.integral_kernel (κ := η)).measurable
      (C := C) fun p ↦ abs_integral_le_of_ae_le (ae_of_all _ hf_bdd)).const_mul β
    rw [hfl, hcl, hfr, ← integral_const_mul, ← integral_add hic hif]
    exact integral_mono (int_abs (hf_meas.comp measurable_fst) fun p ↦ hf_bdd p.1) (hic.add hif)
      fun p ↦ hf_sub p.1 p.2
  have h0 : ∫ ω, f (ω 0).1 ∂P = f s₀ := by
    rw [← integral_map (μ := P) (φ := fun ω ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable hf_meas.aestronglyMeasurable,
      mdpHistLaw_map_eval_zero, integral_dirac' f s₀ hf_meas.stronglyMeasurable]
  have hsum : Summable fun t : ℕ ↦ β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂P :=
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_norm_bounded fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦ hM _ _))
        (pow_nonneg hβ₀ t)
  rw [← h0, mdpHistValue_apply]
  exact geom_series_le_of_step hβ₀ hβ₁ (fun t ↦ abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦
    hf_bdd _)) hstep hsum

private noncomputable def optBellmanMap {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β M : ℝ} (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β)
    (f : BddMeasFun S) : BddMeasFun S :=
  bddMeasFun_mk (optBellmanFun c η β (f.1 : S → ℝ))
    (Measurable.iInf fun u ↦ (hc.comp measurable_prodMk_right).add
      (((f.2.stronglyMeasurable.integral_kernel).comp_measurable
        measurable_prodMk_right).const_mul β).measurable)
    (C := max M 0 + β * max ‖f.1‖ 0) (fun s ↦ by
      obtain ⟨hb, hg⟩ := bddBelow_range_bellman (η := η) hM hβ₀ (lp_abs_le f) s
      exact abs_le.mpr ⟨le_ciInf fun u ↦ (abs_le.mp (hg u)).1,
        (ciInf_le hb (Classical.arbitrary U)).trans (abs_le.mp (hg _)).2⟩)

private lemma optBellmanMap_contracting {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β M : ℝ} (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith β.toNNReal (optBellmanMap c η hc hM hβ₀) := by
  refine ⟨by simpa [Real.toNNReal_lt_one] using hβ₁, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg (by simp) dist_nonneg) fun s ↦ ?_
  change |optBellmanFun c η β f.1 s - optBellmanFun c η β g.1 s| ≤ _
  have hdiff (u : U) : |(c s u + β * ∫ s₁, f.1 s₁ ∂(η (s, u))) -
      (c s u + β * ∫ s₁, g.1 s₁ ∂(η (s, u)))| ≤ β * dist f g := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_dist _ f g) hβ₀
  rw [Real.coe_toNNReal _ hβ₀]
  obtain ⟨hbf, _⟩ := bddBelow_range_bellman (η := η) hM hβ₀ (lp_abs_le f) s
  obtain ⟨hbg, _⟩ := bddBelow_range_bellman (η := η) hM hβ₀ (lp_abs_le g) s
  refine abs_sub_le_iff.mpr ⟨sub_le_comm.mp (le_ciInf fun u ↦ ?_),
    sub_le_comm.mp (le_ciInf fun u ↦ ?_)⟩
  · have h1 : optBellmanFun c η β (f.1 : S → ℝ) s ≤ c s u + β * ∫ s₁, f.1 s₁ ∂(η (s, u)) :=
      ciInf_le hbf u
    linarith [(abs_le.mp (hdiff u)).2]
  · have h1 : optBellmanFun c η β (g.1 : S → ℝ) s ≤ c s u + β * ∫ s₁, g.1 s₁ ∂(η (s, u)) :=
      ciInf_le hbg u
    linarith [(abs_le.mp (hdiff u)).1]

private lemma exists_selector_of_fixedPt {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S)
    {β δ : ℝ} (hc : Measurable (Function.uncurry c)) (hδ : 0 < δ) {V : S → ℝ}
    (hVm : Measurable V) (hfp : optBellmanFun c η β V = V) :
    ∃ u : S → U, Measurable u ∧ ∀ s, c s (u s) + β * ∫ s₁, V s₁ ∂(η (s, u s)) ≤ V s + δ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat U
  let P : ℕ → S → Prop := fun n s ↦ c s (e n) + β * ∫ s₁, V s₁ ∂(η (s, e n)) < V s + δ
  have hex : ∀ s, ∃ n, P n s := fun s ↦ by
    by_contra hn; push Not at hn
    have hle : V s + δ ≤ V s := by
      conv_rhs => rw [← hfp]
      exact le_ciInf fun u ↦ by obtain ⟨n, rfl⟩ := he u; exact not_lt.mp (hn n)
    linarith
  have hPm : ∀ n, MeasurableSet {s | P n s} := fun n ↦ measurableSet_lt
    ((hc.comp measurable_prodMk_right).add (((hVm.stronglyMeasurable.integral_kernel
      ).comp_measurable measurable_prodMk_right).const_mul β).measurable) (hVm.add measurable_const)
  exact ⟨fun s ↦ e (Nat.find (hex s)), (measurable_of_countable e).comp
    (measurable_nat_find hex hPm), fun s ↦ (Nat.find_spec (hex s)).le⟩

private lemma mdpOptValue_eq_fixedPoint {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β M : ℝ} (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    have : Nonempty (BddMeasFun S) := bddMeasFun_nonempty S
    have : CompleteSpace (BddMeasFun S) := completeSpace_bddMeasFun S
    mdpOptValue c η β = ((optBellmanMap_contracting c η hc hM hβ₀ hβ₁).fixedPoint).1 := by
  have := bddMeasFun_nonempty S
  have := completeSpace_bddMeasFun S
  have : Nonempty (HistPolicy S U) :=
    ⟨⟨fun _ ↦ Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const,
      fun _ ↦ inferInstance⟩⟩
  let hct := optBellmanMap_contracting c η hc hM hβ₀ hβ₁
  let V := hct.fixedPoint
  have hfp : optBellmanFun c η β V.1 = V.1 :=
    funext fun s ↦ congrArg (fun k : BddMeasFun S ↦ (k.1 : S → ℝ) s) hct.fixedPoint_isFixedPt
  have hV_le : ∀ s, V.1 s ≤ mdpOptValue c η β s := fun s ↦ le_ciInf fun γ ↦
    optValue_le_mdpHistValue hc hM hβ₀ hβ₁ V.2 (lp_abs_le V) (fun s' u ↦ by
      obtain ⟨hb, _⟩ := bddBelow_range_bellman (η := η) hM hβ₀ (lp_abs_le V) s'
      calc V.1 s' = optBellmanFun c η β (V.1 : S → ℝ) s' := (congrFun hfp s').symm
        _ ≤ c s' u + β * ∫ s₁, V.1 s₁ ∂(η (s', u)) := ciInf_le hb u) γ s
  have h_le_V : ∀ s, mdpOptValue c η β s ≤ V.1 s := fun s ↦ by
    have : Nonempty S := ⟨s⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := ε * (1 - β)
    have hδ : 0 < δ := mul_pos hε (sub_pos.mpr hβ₁)
    obtain ⟨uSel, huSel, hu_bd⟩ := exists_selector_of_fixedPt c η hc hδ V.2 hfp
    let γδ : Kernel S U := Kernel.deterministic uSel huSel
    let Jδ := mdpPolicyValue c η γδ β
    have hJm := measurable_mdpPolicyValue (η := η) (γ := γδ) hc hM hβ₀ hβ₁
    have hJb : ∀ x, |Jδ x| ≤ M / (1 - β) := abs_mdpPolicyValue_le (η := η) (γ := γδ) hM hβ₀ hβ₁
    have hJfp := policyBellmanFun_mdpPolicyValue_eq (η := η) (γ := γδ) hc hM hβ₀ hβ₁
    let D : ℝ := ⨆ x : S, (Jδ x - V.1 x)
    have hD_bdd : BddAbove (Set.range fun x : S ↦ Jδ x - V.1 x) :=
      ⟨M / (1 - β) + ‖V.1‖, Set.forall_mem_range.mpr fun x ↦ by
        linarith [(abs_le.mp (hJb x)).2, (abs_le.mp (lp_abs_le V x)).1]⟩
    have hDx : ∀ x, Jδ x - V.1 x ≤ δ + β * D := fun x ↦ by
      have hJx := congrFun hJfp x
      have hmF : Measurable fun u ↦ c x u + β * ∫ s₁, Jδ s₁ ∂(η (x, u)) :=
        (hc.comp measurable_prodMk_left).add
          ((hJm.stronglyMeasurable.integral_kernel.comp_measurable
            measurable_prodMk_left).measurable.const_mul β)
      rw [policyBellmanFun_apply, Kernel.deterministic_apply,
        integral_dirac' _ _ hmF.stronglyMeasurable] at hJx
      have hint : ∫ s₁, (Jδ s₁ - V.1 s₁) ∂(η (x, uSel x)) ≤ D :=
        (integral_mono ((int_abs hJm hJb).sub (int_abs V.2 (lp_abs_le V))) (integrable_const D)
          fun s₁ ↦ le_ciSup hD_bdd s₁).trans_eq (by simp)
      rw [integral_sub (int_abs hJm hJb) (int_abs V.2 (lp_abs_le V))] at hint
      change c x (uSel x) + β * ∫ s₁, Jδ s₁ ∂(η (x, uSel x)) = Jδ x at hJx
      linarith [hu_bd x, mul_le_mul_of_nonneg_left hint hβ₀]
    have hD_le : D ≤ ε := by
      have h1 : (1 - β) * D ≤ δ := by linarith [ciSup_le hDx]
      have h2 := div_le_div_of_nonneg_right h1 (sub_pos.mpr hβ₁).le
      rw [mul_div_cancel_left₀ D (sub_pos.mpr hβ₁).ne'] at h2
      simpa [δ, mul_div_cancel_right₀ ε (sub_pos.mpr hβ₁).ne'] using h2
    have hopt_le : mdpOptValue c η β s ≤ Jδ s := by
      change mdpOptValue c η β s ≤ mdpPolicyValue c η γδ β s
      rw [← mdpHistValue_ofStationary_eq hc hM η γδ β s]
      exact ciInf_le ⟨-(M / (1 - β)), Set.forall_mem_range.mpr fun γ' ↦
        (abs_le.mp (abs_mdpHistValue_le hM hβ₀ hβ₁ s)).1⟩ (HistPolicy.ofStationary γδ)
    linarith [le_ciSup hD_bdd s, hD_le, hopt_le]
  exact funext fun s ↦ le_antisymm (h_le_V s) (hV_le s)

theorem measurable_mdpOptValue {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β M : ℝ} (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : Measurable (mdpOptValue c η β) := by
  have := bddMeasFun_nonempty S; have := completeSpace_bddMeasFun S
  rw [mdpOptValue_eq_fixedPoint c η hc hM hβ₀ hβ₁]
  exact (optBellmanMap_contracting c η hc hM hβ₀ hβ₁).fixedPoint.2

theorem optBellmanFun_mdpOptValue_eq {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β M : ℝ} (hc : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    optBellmanFun c η β (mdpOptValue c η β) = mdpOptValue c η β := by
  have := bddMeasFun_nonempty S; have := completeSpace_bddMeasFun S
  rw [mdpOptValue_eq_fixedPoint c η hc hM hβ₀ hβ₁]
  exact funext fun s ↦ congrArg (fun k : BddMeasFun S ↦ (k.1 : S → ℝ) s)
    (optBellmanMap_contracting c η hc hM hβ₀ hβ₁).fixedPoint_isFixedPt

theorem exists_measurable_delta_opt_selector {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] [Countable U] [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S)
    [IsMarkovKernel η] {β M δ : ℝ} (hc : Measurable (Function.uncurry c))
    (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hδ : 0 < δ) :
    ∃ u : S → U, Measurable u ∧ ∀ s,
      c s (u s) + β * ∫ s₁, mdpOptValue c η β s₁ ∂(η (s, u s)) ≤ mdpOptValue c η β s + δ :=
  exists_selector_of_fixedPt c η hc hδ (measurable_mdpOptValue c η hc hM hβ₀ hβ₁)
    (optBellmanFun_mdpOptValue_eq c η hc hM hβ₀ hβ₁)

end OptBellmanHelpers

end Papers.arxiv_2601_00151
