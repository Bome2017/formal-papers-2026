module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07336.AcceleratedGradient
public import Papers.arxiv_2608_07336.RegularizationAndProximal

/-!
# Convergence-Rate Comparison and Proximal Parameter Scaling (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Remark 4.4 (ill-conditioning under vanishing
proximal steps $\gamma_k \to 0^+$ vs constant $\gamma$) and Section 4.4 (Comparison of Convergence
Rates) of Alberto Bemporad and Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized
Nash Equilibrium Problems via Quadratic Programming* (`arXiv:2608.07336v1`,
`main.tex`, lines 490–492 and 528–546).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Remark 4.4 proximal Hessian scaling: `proxSubproblemHessian`,
  `posDef_proxSubproblemHessian`, `tendsto_inv_proxParam_atTop`.
- Section 4.4 asymptotic dominance and unified rate comparison:
  `isLittleO_inv_sq_inv_natCast`, `isLittleO_inv_sq_inv_sqrt`,
  `apg_vs_extragradient_rate_comparison`.
- Concrete non-potential benchmarks: `exists_nonPotential_unbounded_apg_rates`,
  `exists_nonPotential_compactBox_apg_and_extragradient_rates`.

## Source correspondence

Anchored to `main.tex` (lines 490–492 and 528–546):
- Remark 4.4 (`\label{eq:guler_prox_qp}` conditioning, lines 490–492):
  `proxSubproblemHessian`, `posDef_proxSubproblemHessian`, `tendsto_inv_proxParam_atTop`.
- Section 4.4 rate comparison (lines 528–546):
  `isLittleO_inv_sq_inv_natCast`, `isLittleO_inv_sq_inv_sqrt`,
  `apg_vs_extragradient_rate_comparison`, `exists_nonPotential_unbounded_apg_rates`,
  `exists_nonPotential_compactBox_apg_and_extragradient_rates`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators Topology

namespace Papers.arxiv_2608_07336

open GameTheory Optimization

/-! ### 1. Remark 4.4: Proximal Subproblem Hessian Conditioning vs Constant $\gamma$ -/

section ProximalConditioning

/-- Packed primal-dual Hessian matrix of the proximal subproblem `\label{eq:guler_prox_qp}` at
proximal step `γ`: $2\,\mathrm{diag}(F_s, 0, 0) + (1 / \gamma)\, I$. -/
noncomputable def proxSubproblemHessian {ι : Type*} {ν : ι → Type*} {μ κ : Type*}
    [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (γ : ℝ) :
    Matrix ((Σ k, ν k) ⊕ μ ⊕ κ) ((Σ k, ν k) ⊕ μ ⊕ κ) ℝ :=
  Matrix.of (fun r s ↦
    match r, s with
    | Sum.inl p, Sum.inl q => 2 * Matrix.symPart F p q
    | _, _ => 0) + (1 / γ) • (1 : Matrix ((Σ k, ν k) ⊕ μ ⊕ κ) ((Σ k, ν k) ⊕ μ ⊕ κ) ℝ)

theorem proxSubproblemHessian_def {ι : Type*} {ν : ι → Type*} {μ κ : Type*}
    [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (γ : ℝ) :
    proxSubproblemHessian (μ := μ) (κ := κ) F γ =
      Matrix.of (fun r s ↦
        match r, s with
        | Sum.inl p, Sum.inl q => 2 * Matrix.symPart F p q
        | _, _ => 0) + (1 / γ) • (1 : Matrix ((Σ k, ν k) ⊕ μ ⊕ κ) ((Σ k, ν k) ⊕ μ ⊕ κ) ℝ) := by
  rfl

/-- Under `IsMonotonePseudograd F f`, the proximal subproblem Hessian `proxSubproblemHessian F γ` is
strictly positive definite for every `0 < γ` with uniform lower bound `(1 / γ) * (v ⬝ᵥ v)`. -/
theorem posDef_proxSubproblemHessian {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] {μ κ : Type*} [Fintype μ] [Fintype κ]
    [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) {γ : ℝ} (hγ : 0 < γ) :
    (proxSubproblemHessian (μ := μ) (κ := κ) F γ).PosDef ∧
      ∀ v : ((Σ k, ν k) ⊕ μ ⊕ κ) → ℝ,
        (1 / γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (proxSubproblemHessian F γ *ᵥ v) := by
  classical
  have hFs := (isMonotonePseudograd_iff_posSemidef_symPart F f).mp hmon
  have hquad_nn : ∀ v : ((Σ k, ν k) ⊕ μ ⊕ κ) → ℝ,
      (0 : ℝ) ≤ v ⬝ᵥ (Matrix.of (fun r s : ((Σ k, ν k) ⊕ μ ⊕ κ) ↦
        match r, s with
        | Sum.inl p, Sum.inl q => 2 * Matrix.symPart F p q
        | _, _ => 0) *ᵥ v) := by
    intro v
    have hmul : v ⬝ᵥ (Matrix.of (fun r s : ((Σ k, ν k) ⊕ μ ⊕ κ) ↦
          match r, s with
          | Sum.inl p, Sum.inl q => 2 * Matrix.symPart F p q
          | _, _ => 0) *ᵥ v) =
        2 * ((fun p ↦ v (Sum.inl p)) ⬝ᵥ (Matrix.symPart F *ᵥ fun p ↦ v (Sum.inl p))) := by
      conv_lhs =>
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.of_apply, zero_mul,
          Finset.sum_const_zero, mul_zero, add_zero]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hmul]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hquad_p : (0 : ℝ) ≤ (fun p ↦ v (Sum.inl p)) ⬝ᵥ
        (Matrix.symPart F *ᵥ fun p ↦ v (Sum.inl p)) := by
      simpa [star_trivial] using hFs.dotProduct_mulVec_nonneg (fun p ↦ v (Sum.inl p))
    exact mul_nonneg h2 hquad_p
  have hlb : ∀ v : ((Σ k, ν k) ⊕ μ ⊕ κ) → ℝ,
      (1 / γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (proxSubproblemHessian F γ *ᵥ v) := by
    intro v
    rw [proxSubproblemHessian_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    exact le_add_of_nonneg_left (hquad_nn v)
  have hHerm : (proxSubproblemHessian (μ := μ) (κ := κ) F γ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, proxSubproblemHessian_def,
      transpose_add, transpose_smul, transpose_one]
    congr 1
    ext r s
    rw [transpose_apply, Matrix.of_apply, Matrix.of_apply]
    rcases r with p | _ | _ <;> rcases s with q | _ | _ <;>
      simp [symPart_apply, add_comm]
  refine ⟨(Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hHerm, fun v hv ↦ ?_⟩, hlb⟩
  have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm))
  simpa [star_trivial] using lt_of_lt_of_le (mul_pos (one_div_pos.mpr hγ) hvv) (hlb v)

/-- As vanishing proximal steps $\gamma_k \to 0^+$, the subproblem regularization scale
$1 / \gamma_k$ diverges to $+\infty$ while the game/constraint entries stay fixed, formalizing
Remark 4.4's motivation for choosing a constant proximal parameter $\gamma_k \equiv \gamma > 0$. -/
theorem tendsto_inv_proxParam_atTop {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγ_tendsto : Filter.Tendsto γ Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ 1 / γ k) Filter.atTop Filter.atTop := by
  simp only [one_div]
  exact Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨hγ_tendsto, Filter.Eventually.of_forall hγ_pos⟩)

end ProximalConditioning

/-! ### 2. Section 4.4 Rate Comparison ($O(1/k^2)$ vs $O(1/K)$ and $O(1/\sqrt{K})$) -/

section RateComparison

private lemma isBigO_const_div_add_one_sq (C : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2)
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound |C| (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (pow_le_pow_left₀ hk_pos.le (by linarith) 2)
  rw [show C / ((k : ℝ) + 1) ^ 2 = C * (1 / ((k : ℝ) + 1) ^ 2) from div_eq_mul_one_div _ _,
    norm_mul, Real.norm_eq_abs C, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg C)

/-- Strict asymptotic dominance $1 / k^2 = o(1 / k)$ as $k \to \infty$. -/
theorem isLittleO_inv_sq_inv_natCast :
    (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) =o[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hinv_le : 1 / (k : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      (by exact_mod_cast hk)).trans hN.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show 1 / (k : ℝ) ^ 2 = (1 / (k : ℝ)) * (1 / (k : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right hinv_le (by positivity)

/-- Strict asymptotic dominance $1 / k^2 = o(1 / \sqrt{k})$ as $k \to \infty$, comparing the
$O(1/k^2)$ last-iterate appGNE rate of Propositions 4.3 & 4.5 with the $O(1/\sqrt{k})$ ergodic
appGNE rate of Korpelevich's extragradient method. -/
theorem isLittleO_inv_sq_inv_sqrt :
    (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) =o[Filter.atTop] (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ k))
  have hdiv_le : 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ ε := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) ?_).trans hN.le
    calc (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
      _ ≤ (k : ℝ) * Real.sqrt (k : ℝ) := le_mul_of_one_le_right hk_pos.le hsqrt_ge1
  have hfac : 1 / (k : ℝ) ^ 2 = (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) * (1 / Real.sqrt (k : ℝ)) := by
    have hs : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt hk_pos.le
    have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    field_simp; linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hfac]
  exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)

private lemma isBigO_const_div_add_one_sq_isLittleO_inv_sqrt (C : ℝ) :
    (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2) =o[Filter.atTop] (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) :=
  (isBigO_const_div_add_one_sq C).trans_isLittleO isLittleO_inv_sq_inv_sqrt

/-- **Unified Section 4.4 convergence-rate comparison (`prop_acc_pp` & `prop_acc_gd` vs Nemirovski
ergodic EG)**: under symmetric player Hessians `hQ`, monotone pseudogradient `hmon`,
`0 < Matrix.spectralNorm F_s`, constant APP parameter `0 < γ`, and a joint KKT solution
`(xStar, lamStar, nuStar)` on a compact shared constraint set `sharedConstraintSet A b E e` with
feasible `x₀` and extragradient stepsize `0 < α` satisfying
`α * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1`:
1. `primalDualGulerConstX` (`prop_acc_pp`) and `apgCanonicalPrimalX` (`prop_acc_gd`) attain
   last-iterate $O(1/k^2)$-appGNE rates from any `z₀` (without needing compactness on their own);
2. `lqErgodicExtragradientY` achieves $m(\bar{y}^K) \le \mathrm{Gap}(\bar{y}^K)$ with
   $m(\bar{y}^K) = O(1/K)$ and $\varepsilon_{\mathrm{EG}}(K) = O(1/\sqrt{K})$-appGNE; and
3. both $\varepsilon_{\mathrm{APP}}$ and $\varepsilon_{\mathrm{APG}}$ are $o(1/\sqrt{k})$ and,
   whenever $0 < \mathrm{diam}(\mathcal{X})$, $o(\varepsilon_{\mathrm{EG}}(k))$. -/
theorem apg_vs_extragradient_rate_comparison
    {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hK : IsCompact (sharedConstraintSet A b E e))
    {x₀ : EuclideanSpace ℝ (Σ k, ν k)} (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
    (hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)))
    {γ : ℝ} (hγ : 0 < γ)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {α : ℝ} (hα : 0 < α)
    (hα_sqrt : α * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat Q)) ≤ 1) :
    let F := pseudogradMat Q; let f := pseudogradVec c
    let hne : (primalDualQPFeasibleSet F f A b E e).Nonempty :=
      ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
        ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e
          xStar lamStar nuStar).mp hkkt).1⟩
    let epsAPG : ℕ → ℝ := fun k ↦
      4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 /
        ((k : ℝ) + 1) ^ 2
    let epsEG : ℕ → ℝ := fun K ↦ lqErgodicGapBound F A b E e α K
    (∃ epsAPP : ℕ → ℝ,
        (∀ k ≥ 1, 0 ≤ epsAPP k ∧
          IsAppGNE Q c A b E e (epsAPP k) (primalDualGulerConstX F f A b E e γ z₀ k)) ∧
        Asymptotics.IsBigO Filter.atTop epsAPP (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
        Asymptotics.IsLittleO Filter.atTop epsAPP (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) ∧
        (0 < Metric.diam (sharedConstraintSet A b E e) →
          Asymptotics.IsLittleO Filter.atTop epsAPP epsEG)) ∧
      Asymptotics.IsBigO Filter.atTop epsAPG (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      (∀ k ≥ 1, IsAppGNE Q c A b E e (epsAPG k) (apgCanonicalPrimalX F f A b E e hne z₀ k)) ∧
      (∀ K ≥ 1,
        lqMintyGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K) ≤
          lqPrimalGap F f A b E e (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun K : ℕ ↦ lqMintyGap F f A b E e
          (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K))
        (fun K : ℕ ↦ 1 / (K : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop epsEG (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) ∧
      (∀ K ≥ 1, IsAppGNE Q c A b E e (epsEG K)
        (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f α x₀ K)) ∧
      Asymptotics.IsLittleO Filter.atTop epsAPG (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) ∧
      (0 < Metric.diam (sharedConstraintSet A b E e) →
        Asymptotics.IsLittleO Filter.atTop epsAPG epsEG) := by
  dsimp only
  set F := pseudogradMat Q; set f := pseudogradVec c
  have hne : (primalDualQPFeasibleSet F f A b E e).Nonempty :=
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e
        xStar lamStar nuStar).mp hkkt).1⟩
  obtain ⟨-, epsAPP, hepsAPP_iter, hepsAPP_O⟩ := prop_acc_pp hQ hmon hkkt hγ z₀
  obtain ⟨hapg_O, hapg_iter⟩ := prop_acc_gd hQ hmon hne hFs z₀ hkkt
  let D := Metric.diam (sharedConstraintSet A b E e)
  let cEG := Real.sqrt (2 * Matrix.spectralNorm F / α) * D ^ 2 + D ^ 2 / (2 * α)
  have heg_O : Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ lqErgodicGapBound F A b E e α K) (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound cEG (Filter.eventually_atTop.mpr ⟨1, fun K _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (lqErgodicGapBound_nonneg F A b E e hα K),
      Real.norm_of_nonneg (by positivity), lqErgodicGapBound_def, div_eq_mul_one_div]
  have heg_scaled : ∀ (hD : 0 < D) (g : ℕ → ℝ),
      g =o[Filter.atTop] (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) →
      g =o[Filter.atTop] (fun K : ℕ ↦ lqErgodicGapBound F A b E e α K) := by
    intro hD g hg
    have hcEG_pos : 0 < cEG := by positivity
    refine (hg.const_mul_right hcEG_pos.ne').congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun K ↦ ?_)
    dsimp only [D, cEG]
    rw [lqErgodicGapBound_def]
    ring
  refine ⟨⟨epsAPP, hepsAPP_iter, hepsAPP_O, hepsAPP_O.trans_isLittleO isLittleO_inv_sq_inv_sqrt,
      fun hD ↦ heg_scaled hD epsAPP (hepsAPP_O.trans_isLittleO isLittleO_inv_sq_inv_sqrt)⟩,
    hapg_O, fun k hk ↦ (hapg_iter k hk).2,
    fun K hK_pos ↦ lqMintyGap_le_lqPrimalGap_of_isCompact hmon hK
      (lqErgodicExtragradientY_mem A b E e ⟨x₀, hx₀⟩ F f α x₀ hK_pos),
    isBigO_lqMintyGap_ergodicExtragradient hmon hK hx₀ hα hα_sqrt, heg_O,
    fun K hK_pos ↦ isAppGNE_ergodicExtragradient_lqErgodicGapBound hQ hmon hK hx₀ hα hα_sqrt hK_pos,
    isBigO_const_div_add_one_sq_isLittleO_inv_sqrt _,
    fun hD ↦ heg_scaled hD _ (isBigO_const_div_add_one_sq_isLittleO_inv_sqrt _)⟩

end RateComparison

/-! ### 3. Non-Potential Unbounded & Compact-Box Comparison Benchmarks -/

section NonPotentialRateBenchmarks

private def rateIdx0 : Σ _ : Fin 2, Fin 1 := ⟨0, 0⟩
private def rateIdx1 : Σ _ : Fin 2, Fin 1 := ⟨1, 0⟩

private def rateQ : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 1 else -1

private def rateC : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ := fun _ _ ↦ 0

private def unbA : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
private def unbB : Fin 1 → ℝ := fun _ ↦ -2
private def unbE : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun r _ ↦ Fin.elim0 r

private def cboxA :
    Matrix ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl p => if col = p then 1 else 0
    | Sum.inr p => if col = p then -1 else 0

private def cboxB : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 1
private def cboxE : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun r _ ↦ Fin.elim0 r

private lemma sum_sigma_rate (g : (Σ _ : Fin 2, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 2, Fin 1, g p) = g rateIdx0 + g rateIdx1 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

private lemma norm_sq_rate (x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) :
    ‖x‖ ^ 2 = x.ofLp rateIdx0 ^ 2 + x.ofLp rateIdx1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_sigma_rate]; simp [Real.norm_eq_abs, sq_abs]

private lemma symPart_rateQ_eq_one : Matrix.symPart (pseudogradMat rateQ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [symPart_apply, pseudogradMat_apply, rateQ, Matrix.one_apply]

private lemma spectralNorm_symPart_rateQ :
    Matrix.spectralNorm (Matrix.symPart (pseudogradMat rateQ)) = 1 := by
  have hiso : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1),
      ‖(WithLp.toLp 2 (Matrix.symPart (pseudogradMat rateQ) *ᵥ x.ofLp) :
        EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ = ‖x‖ := fun x ↦ by
    rw [symPart_rateQ_eq_one, one_mulVec]
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact (hiso x).le
  · let e₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else 0
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_rate]; simp [e₀, rateIdx0, rateIdx1, h10])
    have hle :
        ‖(WithLp.toLp 2 (Matrix.symPart (pseudogradMat rateQ) *ᵥ e₀.ofLp) :
          EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ ≤
          Matrix.spectralNorm (Matrix.symPart (pseudogradMat rateQ)) * ‖e₀‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm _ e₀
    rw [hiso e₀, he₀, mul_one] at hle; exact hle

private lemma cboxA_mulVec_inl (x : (Σ _ : Fin 2, Fin 1) → ℝ) (p : Σ _ : Fin 2, Fin 1) :
    (cboxA *ᵥ x) (Sum.inl p) = x p := by
  classical simp [cboxA, mulVec, dotProduct, ite_mul, one_mul, zero_mul]

private lemma cboxA_mulVec_inr (x : (Σ _ : Fin 2, Fin 1) → ℝ) (p : Σ _ : Fin 2, Fin 1) :
    (cboxA *ᵥ x) (Sum.inr p) = -x p := by
  classical simp [cboxA, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul]

private lemma isCompact_sharedConstraintSet_cbox :
    IsCompact (sharedConstraintSet cboxA cboxB cboxE Fin.elim0) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) 2).of_isClosed_subset
    (isClosed_sharedConstraintSet cboxA cboxB cboxE Fin.elim0) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hA := (mem_sharedConstraintSet_iff.mp hx).1
  have hlo : ∀ p, -1 ≤ x.ofLp p := fun p ↦ by
    have h := hA (Sum.inr p); rw [cboxA_mulVec_inr, cboxB] at h; linarith
  have hhi : ∀ p, x.ofLp p ≤ 1 := fun p ↦ by
    have h := hA (Sum.inl p); rw [cboxA_mulVec_inl, cboxB] at h; linarith
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_rate]
    nlinarith [hlo rateIdx0, hhi rateIdx0, hlo rateIdx1, hhi rateIdx1]
  nlinarith [norm_nonneg x]

private lemma spectralNorm_pseudogradMat_rateQ :
    Matrix.spectralNorm (pseudogradMat rateQ) = Real.sqrt 2 := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hiso : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1),
      ‖(WithLp.toLp 2 (pseudogradMat rateQ *ᵥ x.ofLp) :
        EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ = Real.sqrt 2 * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_rate, mul_pow, Real.sq_sqrt zero_le_two, norm_sq_rate]
    simp only [mulVec, dotProduct, sum_sigma_rate, pseudogradMat_apply, rateIdx0, rateIdx1, rateQ,
      Matrix.of_apply, h10, ↓reduceIte]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ (hiso x).le
  · let e₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else 0
    have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_rate]; simp [e₀, rateIdx0, rateIdx1, h10])
    have hle :
        ‖(WithLp.toLp 2 (pseudogradMat rateQ *ᵥ e₀.ofLp) :
          EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ ≤
          Matrix.spectralNorm (pseudogradMat rateQ) * ‖e₀‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm _ e₀
    rw [hiso e₀, he₀, mul_one, mul_one] at hle; exact hle

/-- **Non-potential unbounded-domain APG benchmark (Section 4.4)**: on the unbounded half-space
shared constraint set $x_0 + x_1 \ge 2$ (`¬ IsCompact (sharedConstraintSet ...)`), the 2-player
non-potential monotone LQ-GNEP with `pseudogradMat rateQ ≠ Matrix.symPart (pseudogradMat rateQ)`
and `0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat rateQ))` enjoys last-iterate
$O(1/k^2)$-appGNE guarantees via both `primalDualGulerConstX` and `apgCanonicalPrimalX` from a
nontrivial feasible initial triple $z^0$ (`0 < primalDualQPPackedObj ... z₀`). -/
theorem exists_nonPotential_unbounded_apg_rates :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) (lamStar : Fin 1 → ℝ) (nuStar : Fin 0 → ℝ)
      (z₀ : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ Fin 1 ⊕ Fin 0)),
      let F := pseudogradMat Q; let f := pseudogradVec c
      (∀ i, (Q i).IsSymm) ∧ F ≠ Matrix.symPart F ∧ IsMonotonePseudograd F f ∧
      0 < Matrix.spectralNorm (Matrix.symPart F) ∧
      ¬ Bornology.IsBounded (sharedConstraintSet A b E e) ∧
      ¬ IsCompact (sharedConstraintSet A b E e) ∧
      IsJointKKT F f A b E e xStar lamStar nuStar ∧ IsVGNE F f A b E e xStar ∧
      z₀ ∈ primalDualQPFeasibleSet F f A b E e ∧ 0 < primalDualQPPackedObj F f b e z₀ ∧
      (∃ ε₁ : ℕ → ℝ, (∀ k ≥ 1, 0 ≤ ε₁ k ∧
          IsAppGNE Q c A b E e (ε₁ k) (primalDualGulerConstX F f A b E e 1 z₀ k)) ∧
        Asymptotics.IsBigO Filter.atTop ε₁ (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) ∧
      (∃ ε₂ : ℕ → ℝ, (∀ k, 0 ≤ ε₂ k) ∧
        Asymptotics.IsBigO Filter.atTop ε₂ (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
        ∀ k ≥ 1, ∃ hne : (primalDualQPFeasibleSet F f A b E e).Nonempty,
          apgCanonicalPrimalX F f A b E e hne z₀ k ∈ sharedConstraintSet A b E e ∧
          IsAppGNE Q c A b E e (ε₂ k) (apgCanonicalPrimalX F f A b E e hne z₀ k)) := by
  have hQ : ∀ i, (rateQ i).IsSymm := fun i ↦ by fin_cases i <;> ext p q <;> simp [rateQ, eq_comm]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hnonpot : pseudogradMat rateQ ≠ Matrix.symPart (pseudogradMat rateQ) := fun heq ↦ by
    have h01 := congrFun (congrFun heq rateIdx0) rateIdx1
    norm_num [rateIdx0, rateIdx1, rateQ, pseudogradMat_apply, symPart_apply] at h01
  have hmon : IsMonotonePseudograd (pseudogradMat rateQ) (pseudogradVec rateC) := by
    rw [isMonotonePseudograd_iff_posSemidef_symPart, symPart_rateQ_eq_one,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_one, fun v ↦ by
      simpa [one_mulVec, star_trivial, dotProduct] using Finset.sum_nonneg fun _ _ ↦
        mul_self_nonneg _⟩
  have hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat rateQ)) := by
    rw [spectralNorm_symPart_rateQ]; exact zero_lt_one
  have hunb : ¬ Bornology.IsBounded (sharedConstraintSet unbA unbB unbE Fin.elim0) := by
    intro hb
    rw [isBounded_iff_forall_norm_le] at hb
    obtain ⟨C, hC⟩ := hb
    obtain ⟨N, hN⟩ := exists_nat_gt C
    let w : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then (N : ℝ) + 2 else 0
    have hw_mem : w ∈ sharedConstraintSet unbA unbB unbE Fin.elim0 := by
      rw [mem_sharedConstraintSet_iff]
      refine ⟨fun j ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
      fin_cases j
      simp only [unbA, unbB, mulVec, dotProduct, sum_sigma_rate, Matrix.of_apply, rateIdx0,
        rateIdx1, w, h10, ↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hnorm : (N : ℝ) + 2 ≤ ‖w‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [norm_sq_rate]; simp [w, rateIdx0, rateIdx1, h10]
    linarith [hC w hw_mem]
  have hnot_comp : ¬ IsCompact (sharedConstraintSet unbA unbB unbE Fin.elim0) :=
    fun hc ↦ hunb hc.isBounded
  let xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else 2
  let lamStar : Fin 1 → ℝ := fun _ ↦ 2
  have hkkt : IsJointKKT (pseudogradMat rateQ) (pseudogradVec rateC) unbA unbB unbE Fin.elim0
      xStar lamStar Fin.elim0 := by
    rw [isJointKKT_iff]
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, fun j ↦ ?_, fun _ ↦ by norm_num [lamStar], ?_⟩
    · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [xStar, lamStar, rateQ, rateC, unbA, unbE, mulVec, dotProduct, sum_sigma_rate,
          rateIdx0, rateIdx1]
    · fin_cases j
      simp [xStar, unbA, unbB, mulVec, dotProduct, sum_sigma_rate, rateIdx0, rateIdx1]
    · simp [xStar, lamStar, unbA, unbB, mulVec, dotProduct, sum_sigma_rate, rateIdx0, rateIdx1]
  have hvgne : IsVGNE (pseudogradMat rateQ) (pseudogradVec rateC) unbA unbB unbE Fin.elim0 xStar :=
    (isVGNE_iff_exists_isJointKKT _ _ _ _ _ _ xStar).mpr ⟨lamStar, Fin.elim0, hkkt⟩
  let x₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else 4
  let lam₀ : Fin 1 → ℝ := fun _ ↦ 4
  let z₀ := packPrimalDual x₀ lam₀ Fin.elim0
  have hz₀_mem : z₀ ∈ primalDualQPFeasibleSet (pseudogradMat rateQ) (pseudogradVec rateC)
      unbA unbB unbE Fin.elim0 := by
    rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, isPrimalDualQPFeasible_iff]
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, fun j ↦ ?_, fun _ ↦ by norm_num [lam₀]⟩
    · ext ⟨i, j⟩
      have he0 : unbEᵀ *ᵥ (Fin.elim0 : Fin 0 → ℝ) = 0 :=
        funext fun _ ↦ by simp [mulVec, dotProduct]
      rw [he0, add_zero, Pi.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [x₀, lam₀, rateQ, rateC, unbA, mulVec, dotProduct, sum_sigma_rate,
          rateIdx0, rateIdx1]
    · fin_cases j
      simp only [unbA, unbB, mulVec, dotProduct, sum_sigma_rate, Matrix.of_apply, x₀, h10,
        rateIdx0, rateIdx1, ↓reduceIte]
      norm_num
  have hz₀_pos : 0 < primalDualQPPackedObj (pseudogradMat rateQ) (pseudogradVec rateC)
      unbB Fin.elim0 z₀ := by
    rw [primalDualQPPackedObj_packPrimalDual, primalDualQPObj_def, dotProduct_symPart_mulVec]
    simp [dotProduct, mulVec, sum_sigma_rate, rateQ, rateC, rateIdx0, rateIdx1, x₀, lam₀, unbB, h10]
    norm_num
  have hne : (primalDualQPFeasibleSet (pseudogradMat rateQ) (pseudogradVec rateC)
      unbA unbB unbE Fin.elim0).Nonempty := ⟨z₀, hz₀_mem⟩
  obtain ⟨hbigO, hiter⟩ := prop_acc_gd hQ hmon hne hFs z₀ hkkt
  exact ⟨rateQ, rateC, unbA, unbB, unbE, Fin.elim0, xStar, lamStar, Fin.elim0, z₀,
    hQ, hnonpot, hmon, hFs, hunb, hnot_comp, hkkt, hvgne, hz₀_mem, hz₀_pos,
    (prop_acc_pp hQ hmon hkkt one_pos z₀).2,
    ⟨_, fun _ ↦ by positivity, hbigO, fun k hk ↦ ⟨hne, hiter k hk⟩⟩⟩

/-- **Simultaneous non-potential compact-box comparison (Section 4.4)**: on `[-1, 1]^2` with
$F = \begin{bmatrix} 1 & 1 \\ -1 & 1 \end{bmatrix}$ (`Matrix.symPart F = I`, $\|F\|_2 = \sqrt{2}$),
`apg_vs_extragradient_rate_comparison` yields last-iterate $O(1/k^2)$-appGNE for
`apgCanonicalPrimalX`, $O(1/K)$ Minty gap and $O(1/\sqrt{K})$-appGNE for
`lqErgodicExtragradientY` at stepsize $\alpha = 1/2$, strict domination
$\varepsilon_{\mathrm{APG}} = o(\varepsilon_{\mathrm{EG}})$, and Korpelevich last-iterate
convergence. -/
theorem exists_nonPotential_compactBox_apg_and_extragradient_rates :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) (Σ _ : Fin 2, Fin 1) ℝ)
      (b : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (x₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) (hx₀ : x₀ ∈ sharedConstraintSet A b E e)
      (z₀ : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕
        ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ⊕ Fin 0)),
      let F := pseudogradMat Q; let f := pseudogradVec c
      z₀ ∈ primalDualQPFeasibleSet F f A b E e ∧ 0 < primalDualQPPackedObj F f b e z₀ ∧
      (∀ i, (Q i).IsSymm) ∧ F ≠ Matrix.symPart F ∧ IsMonotonePseudograd F f ∧
      IsCompact (sharedConstraintSet A b E e) ∧ 0 < Metric.diam (sharedConstraintSet A b E e) ∧
      0 < Matrix.spectralNorm (Matrix.symPart F) ∧ Matrix.spectralNorm F = Real.sqrt 2 ∧
      (1 / 2 : ℝ) * (Real.sqrt 2 * Matrix.spectralNorm F) ≤ 1 ∧
      0 < lqMintyGap F f A b E e x₀ ∧
      IsJointKKT F f A b E e 0 0 Fin.elim0 ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ ↦ 4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₀‖ ^ 2 / ((k : ℝ) + 1) ^ 2)
        (fun K : ℕ ↦ lqErgodicGapBound F A b E e (1 / 2) K) ∧
      (∀ (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) (k : ℕ), 1 ≤ k →
        IsAppGNE Q c A b E e
          (4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₀‖ ^ 2 / ((k : ℝ) + 1) ^ 2)
          (apgCanonicalPrimalX F f A b E e hne z₀ k)) ∧
      (∀ K ≥ 1, IsAppGNE Q c A b E e (lqErgodicGapBound F A b E e (1 / 2) K)
        (lqErgodicExtragradientY A b E e ⟨x₀, hx₀⟩ F f (1 / 2) x₀ K)) ∧
      (∃ xLim, IsVGNE F f A b E e xLim ∧ IsGNE Q c A b E e xLim ∧
        Filter.Tendsto
          (lqExtragradientSeq A b E e ⟨x₀, hx₀⟩ F f (1 / 2) x₀) Filter.atTop (𝓝 xLim) ∧
        Filter.Tendsto
          (lqExtragradientYSeq A b E e ⟨x₀, hx₀⟩ F f (1 / 2) x₀) Filter.atTop (𝓝 xLim)) := by
  let x₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let lam₀ : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ := fun idx ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr p => if p.1 = 0 then 2 else 0
  let z₀ := packPrimalDual x₀ lam₀ Fin.elim0
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hx₀ : x₀ ∈ sharedConstraintSet cboxA cboxB cboxE Fin.elim0 := by
    rw [mem_sharedConstraintSet_iff]
    refine ⟨fun row ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
    rcases row with p | p
    · simp [cboxA_mulVec_inl, cboxB, x₀]
    · simp [cboxA_mulVec_inr, cboxB, x₀]
  have h0_mem : (0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) ∈
      sharedConstraintSet cboxA cboxB cboxE Fin.elim0 := by
    rw [mem_sharedConstraintSet_iff]
    refine ⟨fun row ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
    rcases row with p | p
    · rw [cboxA_mulVec_inl, cboxB]; norm_num
    · rw [cboxA_mulVec_inr, cboxB]; norm_num
  have hQ : ∀ i, (rateQ i).IsSymm := fun i ↦ by fin_cases i <;> ext p q <;> simp [rateQ, eq_comm]
  have hnonpot : pseudogradMat rateQ ≠ Matrix.symPart (pseudogradMat rateQ) := fun heq ↦ by
    have h01 := congrFun (congrFun heq rateIdx0) rateIdx1
    norm_num [rateIdx0, rateIdx1, rateQ, pseudogradMat_apply, symPart_apply] at h01
  have hmon : IsMonotonePseudograd (pseudogradMat rateQ) (pseudogradVec rateC) := by
    rw [isMonotonePseudograd_iff_posSemidef_symPart, symPart_rateQ_eq_one,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_one, fun v ↦ by
      simpa [one_mulVec, star_trivial, dotProduct] using Finset.sum_nonneg fun _ _ ↦
        mul_self_nonneg _⟩
  have hK : IsCompact (sharedConstraintSet cboxA cboxB cboxE Fin.elim0) :=
    isCompact_sharedConstraintSet_cbox
  have hdiam : 0 < Metric.diam (sharedConstraintSet cboxA cboxB cboxE Fin.elim0) := by
    have hx0_pos : (0 : ℝ) < dist x₀ 0 := by
      rw [dist_zero_right, norm_pos_iff]
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) ↦ v.ofLp rateIdx0) h0
      norm_num [x₀, rateIdx0] at hc
    exact hx0_pos.trans_le (Metric.dist_le_diam_of_mem hK.isBounded hx₀ h0_mem)
  have hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat rateQ)) := by
    rw [spectralNorm_symPart_rateQ]; exact zero_lt_one
  have hα_sqrt : (1 / 2 : ℝ) * (Real.sqrt 2 * Matrix.spectralNorm (pseudogradMat rateQ)) ≤ 1 := by
    rw [spectralNorm_pseudogradMat_rateQ, ← mul_assoc, mul_assoc (1 / 2 : ℝ), Real.mul_self_sqrt
      zero_le_two]; norm_num
  have hα_lt : (1 / 2 : ℝ) * Matrix.spectralNorm (pseudogradMat rateQ) < 1 := by
    rw [spectralNorm_pseudogradMat_rateQ]
    have hlt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hminty_pos : 0 < lqMintyGap (pseudogradMat rateQ) (pseudogradVec rateC)
      cboxA cboxB cboxE Fin.elim0 x₀ := by
    let zTest : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else 1
    have hz_mem : zTest ∈ sharedConstraintSet cboxA cboxB cboxE Fin.elim0 := by
      rw [mem_sharedConstraintSet_iff]
      refine ⟨fun row ↦ ?_, funext fun r ↦ Fin.elim0 r⟩
      rcases row with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
        simp [cboxA_mulVec_inl, cboxA_mulVec_inr, cboxB, zTest]
    have hval : inner ℝ (pseudogradient (pseudogradMat rateQ) (pseudogradVec rateC) zTest)
        (x₀ - zTest) = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [ofLp_pseudogradient, mulVec, dotProduct, sum_sigma_rate, pseudogradMat_apply,
        pseudogradVec_apply, rateIdx0, rateIdx1, rateQ, rateC, x₀, zTest, h10]
    rw [lqMintyGap_def]
    exact zero_lt_one.trans_le (hval ▸ inner_le_mintyGap
      (bddAbove_lqMintyGap_of_isCompact (pseudogradMat rateQ) (pseudogradVec rateC) hK x₀) hz_mem)
  have hkkt : IsJointKKT (pseudogradMat rateQ) (pseudogradVec rateC) cboxA cboxB cboxE Fin.elim0
      0 0 Fin.elim0 := by
    rw [isJointKKT_iff]
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, fun row ↦ ?_, fun _ ↦ le_rfl, by simp⟩
    · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [rateC, cboxE]
    · rcases row with p | p
      · rw [cboxA_mulVec_inl, cboxB]; norm_num
      · rw [cboxA_mulVec_inr, cboxB]; norm_num
  have hvgne0 : IsVGNE (pseudogradMat rateQ) (pseudogradVec rateC) cboxA cboxB cboxE Fin.elim0 0 :=
    (isVGNE_iff_exists_isJointKKT _ _ _ _ _ _ 0).mpr ⟨0, Fin.elim0, hkkt⟩
  have hz₀_mem : z₀ ∈ primalDualQPFeasibleSet (pseudogradMat rateQ) (pseudogradVec rateC)
      cboxA cboxB cboxE Fin.elim0 := by
    rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, isPrimalDualQPFeasible_iff]
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, fun row ↦ ?_, fun row ↦ ?_⟩
    · ext ⟨i, j⟩
      have hlam_tr : ∀ p, (cboxAᵀ *ᵥ lam₀) p = lam₀ (Sum.inl p) - lam₀ (Sum.inr p) := fun p ↦ by
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, transpose_apply, cboxA,
          Matrix.of_apply, ite_mul, one_mul, neg_mul, zero_mul]
        simp_rw [@eq_comm _ p]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hrow : (pseudogradMat rateQ *ᵥ x₀.ofLp + pseudogradVec rateC +
          cboxAᵀ *ᵥ lam₀ + cboxEᵀ *ᵥ Fin.elim0) ⟨i, j⟩ =
          (pseudogradMat rateQ *ᵥ x₀.ofLp) ⟨i, j⟩ +
            (lam₀ (Sum.inl ⟨i, j⟩) - lam₀ (Sum.inr ⟨i, j⟩)) := by
        simp [rateC, hlam_tr]
      rw [hrow, Pi.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [x₀, rateQ, mulVec, dotProduct, sum_sigma_rate, rateIdx0, rateIdx1, lam₀, h10]
    · rcases row with p | p
      · simp [cboxA_mulVec_inl, cboxB, x₀]
      · simp [cboxA_mulVec_inr, cboxB, x₀]
    · rcases row with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> simp [lam₀]
  have hz₀_pos : 0 < primalDualQPPackedObj (pseudogradMat rateQ) (pseudogradVec rateC)
      cboxB Fin.elim0 z₀ := by
    rw [primalDualQPPackedObj_packPrimalDual, primalDualQPObj_def]
    have hx_q : x₀.ofLp ⬝ᵥ (Matrix.symPart (pseudogradMat rateQ) *ᵥ x₀.ofLp) = 2 := by
      rw [symPart_rateQ_eq_one, one_mulVec, dotProduct, sum_sigma_rate]; norm_num [x₀]
    have hbl : cboxB ⬝ᵥ lam₀ = 2 := by
      simp [dotProduct, Fintype.sum_sum_type, sum_sigma_rate, cboxB, lam₀, rateIdx0, rateIdx1, h10]
    have hf0 : pseudogradVec rateC ⬝ᵥ x₀.ofLp = 0 := by simp [dotProduct, rateC]
    rw [hx_q, hf0, hbl]; norm_num
  have hcmp := apg_vs_extragradient_rate_comparison hQ hmon hK hx₀ hFs one_pos hkkt z₀
    (by norm_num : (0 : ℝ) < 1 / 2) hα_sqrt
  have hlittle := hcmp.2.2.2.2.2.2.2.2 hdiam
  have hpd0 : packPrimalDual (0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))
      (0 : (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1) → ℝ) Fin.elim0 = 0 := by
    ext (p | j | r)
    · simp
    · simp
    · exact Fin.elim0 r
  rw [hpd0, sub_zero] at hlittle
  exact ⟨rateQ, rateC, cboxA, cboxB, cboxE, Fin.elim0, x₀, hx₀, z₀, hz₀_mem, hz₀_pos,
    hQ, hnonpot, hmon, hK, hdiam, hFs, spectralNorm_pseudogradMat_rateQ, hα_sqrt, hminty_pos,
    hkkt, hlittle,
    fun hne k hk ↦ by
      have happ := (prop_acc_gd hQ hmon hne hFs z₀ hkkt).2 k hk
      simpa [hpd0, sub_zero] using happ.2,
    fun K hK_pos ↦ hcmp.2.2.2.2.2.2.1 K hK_pos,
    exists_isVGNE_isGNE_tendsto_lqExtragradientSeq hQ hmon hx₀ (by norm_num : (0 : ℝ) < 1 / 2)
      hα_lt ⟨0, hvgne0⟩⟩

end NonPotentialRateBenchmarks

end Papers.arxiv_2608_07336
