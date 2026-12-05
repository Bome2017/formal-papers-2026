module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and
   Its Inexact Version", arXiv:2608.01584, https://arxiv.org/abs/2608.01584v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Resolvent
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity

/-!
# Pair Monotonicity, Warped Resolvents, and Pair-Monotone GPPA Convergence

This module formalizes the paper-specific results and supplemental API on pair monotonicity
(`MonotoneOperator.IsSetPairMonotone`), pair strong monotonicity
(`MonotoneOperator.IsSetPairStronglyMonotone`), warped resolvents
(`MonotoneOperator.setWarpedResolvent`), and sequential weak-to-strong graph closedness
(`MonotoneOperator.IsSeqWeakToStrongClosed`) used in Sections 2 and 3 of `arXiv:2608.01584`
(*Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and Its Inexact
Version* by Ba Khiet Le, Boris S. Mordukhovich, and Michel A. Théra) on canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

- Domain, range, and maximality:
  `Papers.arxiv_2608_01584.operatorRange_opInv_eq_effectiveDomain`,
  `Papers.arxiv_2608_01584.isMaximalMonotone_iff_graph_maximal`.
- Supplemental pair monotonicity and pair strong monotonicity API:
  `Papers.arxiv_2608_01584.isSetPairMonotone_self_iff_isAtMostSingleValued`,
  `Papers.arxiv_2608_01584.isSetPairMonotone_add_sub_iff_norm_le`,
  `Papers.arxiv_2608_01584.isSetPairMonotone_add_sub_of_norm_le`,
  `Papers.arxiv_2608_01584.isSetPairStronglyMonotone_zero_iff`,
  `Papers.arxiv_2608_01584.isSetPairStronglyMonotone_id_iff_isSetStronglyMonotone`.
- Maximal monotonicity and weak-to-strong graph closedness:
  `Papers.arxiv_2608_01584.isSeqWeakToStrongClosed_of_isMaximalMonotone`.
- Warped resolvent API (`MonotoneOperator.setWarpedResolvent`):
  `Papers.arxiv_2608_01584.nonempty_setWarpedResolvent_iff_range_subset`,
  `Papers.arxiv_2608_01584.zeroSet_subset_fixedPoints_setWarpedResolvent`,
  `Papers.arxiv_2608_01584.mem_setWarpedResolvent_opSmul_self_of_mem_zeroSet`,
  `Papers.arxiv_2608_01584.setWarpedResolvent_opSmul_id`,
  `Papers.arxiv_2608_01584.mem_setWarpedResolvent_iff_sub`,
  `Papers.arxiv_2608_01584.mem_setWarpedResolvent_opSmul_iff`,
  `Papers.arxiv_2608_01584.mem_setWarpedResolvent_opSmul_iff_neg`,
  `Papers.arxiv_2608_01584.mem_setWarpedResolvent_opSmul_self_iff`,
  `Papers.arxiv_2608_01584.eq_apply_of_mem_setWarpedResolvent_of_isSetPairMonotone`.
- GPPA convergence (monotone case):
  `Papers.arxiv_2608_01584.norm_v_sub_sq_add_sq_le_of_gppa`,
  `Papers.arxiv_2608_01584.antitone_norm_v_sub_of_gppa`,
  `Papers.arxiv_2608_01584.sum_norm_v_succ_sub_sq_le_of_gppa`,
  `Papers.arxiv_2608_01584.summable_norm_v_succ_sub_sq_of_gppa`,
  `Papers.arxiv_2608_01584.tsum_norm_v_succ_sub_sq_le_of_gppa`,
  `Papers.arxiv_2608_01584.tendsto_norm_v_succ_sub_zero_of_gppa`,
  `Papers.arxiv_2608_01584.mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_of_gppa`,
  `Papers.arxiv_2608_01584.mem_zeroSet_of_tendsto_toWeakSpace_of_gppa`.
- Planar reflection separation lemmas:
  `Papers.arxiv_2608_01584.isSetPairMonotone_planarReflect_witness`,
  `Papers.arxiv_2608_01584.not_isSetMonotone_planarReflect_witness`.

## Source correspondence

Anchored to `Inexact_GPPA.tex` (`arXiv:2608.01584`):
- Section 2: inverse domain/range and maximal monotonicity (`L331–349`),
  Definition `\label{mono}` (`L363–368`: `MonotoneOperator.IsSetPairMonotone`),
  Definition `\label{stmono-alpha}` (`L426–431`: `MonotoneOperator.IsSetPairStronglyMonotone`),
  Definition `\label{wa}` (`L468–475`: `MonotoneOperator.setWarpedResolvent`).
- Section 3, first theorem (`L578–604`): `MonotoneOperator.IsSeqWeakToStrongClosed`,
  `norm_v_sub_sq_add_sq_le_of_gppa`, `antitone_norm_v_sub_of_gppa`,
  `summable_norm_v_succ_sub_sq_of_gppa`, `tendsto_norm_v_succ_sub_zero_of_gppa`,
  `mem_zeroSet_of_tendsto_toWeakSpace_of_gppa`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_01584

open Filter MonotoneOperator Set Topology
open PaperLib.MonotoneOperator hiding mem_setWarpedResolvent_iff_sub
  isSeqWeakToStrongClosed_of_isMaximalMonotone
open scoped InnerProductSpace

/-! ### Domain, Range, and Graph Maximality -/

section DomainRangeAndMaximality

/-- The operator range of $A^{-1}$ coincides with the effective domain of $A$. -/
theorem operatorRange_opInv_eq_effectiveDomain {α β : Type*} (A : α → Set β) :
    operatorRange (opInv A) = effectiveDomain A := by
  rw [operatorRange_eq_effectiveDomain_opInv, opInv_opInv]

/-- An operator $A : H \to \mathcal{P}(H)$ on a real inner product space is maximally monotone if
and only if it is monotone and no monotone operator has a strictly larger graph. -/
theorem isMaximalMonotone_iff_graph_maximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} :
    IsMaximalMonotone A ↔
      IsSetMonotone A ∧
        ∀ G : H → Set H, IsSetMonotone G → graph A ⊆ graph G → graph A = graph G := by
  rw [isMaximalMonotone_iff]
  constructor
  · rintro ⟨hmono, hmax⟩
    refine ⟨hmono, fun G hG hsub ↦ Set.Subset.antisymm hsub fun ⟨x, u⟩ hGu ↦ ?_⟩
    rw [mem_graph_iff] at hGu ⊢
    exact hmax x u fun y v hv ↦
      hG hGu (mem_graph_iff.mp (hsub (mem_graph_iff (p := (y, v)).mpr hv)))
  · rintro ⟨hmono, hmax⟩
    refine ⟨hmono, fun x u hrel ↦ ?_⟩
    classical
    let G : H → Set H := fun y ↦ if y = x then insert u (A x) else A y
    have hsub : graph A ⊆ graph G := fun ⟨y, v⟩ hy ↦ by
      rw [mem_graph_iff] at hy ⊢
      by_cases hyx : y = x
      · subst hyx
        simp [G, hy]
      · simp [G, hyx, hy]
    have hG : IsSetMonotone G := by
      rw [isSetMonotone_iff]
      intro y₁ y₂ v₁ v₂ hv₁ hv₂
      by_cases h₁ : y₁ = x <;> by_cases h₂ : y₂ = x
      · subst h₁; subst h₂; simp
      · simp only [G, h₁, ↓reduceIte, Set.mem_insert_iff] at hv₁
        simp only [G, h₂, ↓reduceIte] at hv₂
        rcases hv₁ with rfl | hv₁
        · rw [h₁]; exact hrel hv₂
        · rw [h₁]; exact hmono hv₁ hv₂
      · simp only [G, h₁, ↓reduceIte] at hv₁
        simp only [G, h₂, ↓reduceIte, Set.mem_insert_iff] at hv₂
        rcases hv₂ with hvu | hv₂
        · rw [h₂, hvu, show y₁ - x = -(x - y₁) by abel, show v₁ - u = -(u - v₁) by abel,
            inner_neg_left, inner_neg_right, neg_neg]
          exact hrel hv₁
        · rw [h₂]; exact hmono hv₁ hv₂
      · simp only [G, h₁, h₂, ↓reduceIte] at hv₁ hv₂
        exact hmono hv₁ hv₂
    have heq : graph A = graph G := hmax G hG hsub
    have hmemG : (x, u) ∈ graph G := by
      rw [mem_graph_iff]
      simp [G]
    rw [← heq, mem_graph_iff] at hmemG
    exact hmemG

end DomainRangeAndMaximality

/-! ### Pair Monotonicity and Pair Strong Monotonicity -/

section PairMonotonicity

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $F$ is pair monotone with itself if and only if $F$ is at most single-valued. -/
theorem isSetPairMonotone_self_iff_isAtMostSingleValued {F : α → Set H} :
    IsSetPairMonotone F F ↔ IsAtMostSingleValued F := by
  rw [isSetPairMonotone_iff, isAtMostSingleValued_iff]
  constructor
  · intro h x u hu v hv
    have hineq := h hu hv hv hu
    rw [show v - u = -(u - v) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
      neg_nonneg] at hineq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
  · intro h x y u v a b hu hv ha hb
    rw [h x hu ha, h y hv hb, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Pair monotonicity of `(f + g, f - g)` is equivalent to pointwise Lipschitz dominance
$\|g(x) - g(y)\| \le \|f(x) - f(y)\|$ for all $x, y$. -/
theorem isSetPairMonotone_add_sub_iff_norm_le {f g : α → H} :
    IsSetPairMonotone (ofFun fun x ↦ f x + g x) (ofFun fun x ↦ f x - g x) ↔
      ∀ x y : α, ‖g x - g y‖ ≤ ‖f x - f y‖ := by
  rw [isSetPairMonotone_ofFun_right_iff]
  have hid : ∀ x y : α,
      ⟪(f x + g x) - (f y + g y), (f x - g x) - (f y - g y)⟫_ℝ =
        ‖f x - f y‖ ^ 2 - ‖g x - g y‖ ^ 2 := fun x y ↦ by
    rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by abel,
      show (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) by abel,
      inner_sub_right, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (g x - g y) (f x - f y)]
    ring
  constructor
  · intro h x y
    have hxy := h (x := x) (y := y) rfl rfl
    rw [hid, sub_nonneg] at hxy
    have hsq := Real.sqrt_le_sqrt hxy
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  · intro hle x y _ _ ha hb
    rw [mem_ofFun_iff] at ha hb
    subst ha; subst hb
    rw [hid, sub_nonneg]
    exact sq_le_sq' (by linarith [norm_nonneg (g x - g y), hle x y]) (hle x y)

/-- If $\|g(x) - g(y)\| \le \|f(x) - f(y)\|$ for all $x, y$, then `(f + g, f - g)` is pair
monotone. -/
theorem isSetPairMonotone_add_sub_of_norm_le {f g : α → H}
    (hle : ∀ x y : α, ‖g x - g y‖ ≤ ‖f x - f y‖) :
    IsSetPairMonotone (ofFun fun x ↦ f x + g x) (ofFun fun x ↦ f x - g x) :=
  isSetPairMonotone_add_sub_iff_norm_le.mpr hle

/-- At modulus $0$, `IsSetPairStronglyMonotone 0 F₁ F₂` coincides with
`IsSetPairMonotone F₁ F₂`. -/
theorem isSetPairStronglyMonotone_zero_iff {F₁ F₂ : H → Set H} :
    IsSetPairStronglyMonotone 0 F₁ F₂ ↔ IsSetPairMonotone F₁ F₂ := by
  rw [isSetPairStronglyMonotone_iff, isSetPairMonotone_iff]
  simp

/-- Pair $\alpha$-strong monotonicity with respect to `ofFun id` coincides with
`IsSetStronglyMonotone`. -/
theorem isSetPairStronglyMonotone_id_iff_isSetStronglyMonotone {α : ℝ} {F : H → Set H} :
    IsSetPairStronglyMonotone α F (ofFun id) ↔ IsSetStronglyMonotone α F := by
  rw [isSetPairStronglyMonotone_ofFun_right_iff, isSetStronglyMonotone_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y a b ha hb ↦ ?_⟩
  · rw [real_inner_comm]; exact h hu hv
  · rw [real_inner_comm]; exact h ha hb

end PairMonotonicity

/-! ### Strongly-Weakly Sequentially Closed Graphs -/

section StronglyWeaklyClosedGraph

/-- Every maximally monotone operator on a real inner product space has a strongly-weakly
sequentially closed graph (`IsSeqWeakToStrongClosed`). -/
theorem isSeqWeakToStrongClosed_of_isMaximalMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsSeqWeakToStrongClosed A :=
  fun _ _ _ _ hmem hx hu ↦ hA.mem_of_tendsto_toWeakSpace_of_tendsto hx hu hmem

end StronglyWeaklyClosedGraph

/-! ### Warped Resolvents -/

section WarpedResolvent

section Add

variable {H : Type*} [Add H]

/-- Everywhere-nonemptiness of the warped resolvent `setWarpedResolvent F v` holds if and only if
$\mathrm{ran}(v) \subseteq \mathrm{ran}(F + v)$. -/
theorem nonempty_setWarpedResolvent_iff_range_subset (F : H → Set H) (v : H → H) :
    (∀ x : H, (setWarpedResolvent F v x).Nonempty) ↔
      Set.range v ⊆ operatorRange (opAdd F (ofFun v)) := by
  simp only [Set.Nonempty, mem_setWarpedResolvent_iff, Set.range_subset_iff,
    mem_operatorRange_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · intro h x
    obtain ⟨y, u, hu, heq⟩ := h x
    exact ⟨y, u, hu, v y, rfl, heq⟩
  · intro h x
    obtain ⟨y, u, hu, _, hw, heq⟩ := h x
    exact ⟨y, u, hu, hw ▸ heq⟩

end Add

section Monoid

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Every zero of $F$ is a fixed point of the warped resolvent `setWarpedResolvent (opSmul γ F) v`
for any $\gamma \in \mathbb{R}$. -/
theorem zeroSet_subset_fixedPoints_setWarpedResolvent (F : H → Set H) (v : H → H) (γ : ℝ) :
    zeroSet F ⊆ {x : H | x ∈ setWarpedResolvent (opSmul γ F) v x} := by
  intro x hx
  rw [Set.mem_ofPred_eq, mem_setWarpedResolvent_iff]
  exact ⟨0, mem_opSmul_iff.mpr ⟨0, mem_zeroSet_iff.mp hx, smul_zero γ⟩, zero_add (v x)⟩

/-- Direct membership form of `zeroSet_subset_fixedPoints_setWarpedResolvent`. -/
theorem mem_setWarpedResolvent_opSmul_self_of_mem_zeroSet {F : H → Set H} {v : H → H} {γ : ℝ}
    {x : H} (hx : x ∈ zeroSet F) : x ∈ setWarpedResolvent (opSmul γ F) v x :=
  zeroSet_subset_fixedPoints_setWarpedResolvent F v γ hx

/-- When `v = id`, the scaled warped resolvent `setWarpedResolvent (opSmul γ F) id` coincides with
the standard set-valued resolvent `setResolvent F γ`. -/
theorem setWarpedResolvent_opSmul_id (F : H → Set H) (γ : ℝ) :
    setWarpedResolvent (opSmul γ F) id = setResolvent F γ := by
  funext x
  ext y
  rw [mem_setWarpedResolvent_iff, mem_setResolvent_iff]
  simp only [mem_opSmul_iff, id_eq]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by rwa [add_comm]⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨γ • u, ⟨u, hu, rfl⟩, by rwa [add_comm]⟩⟩

end Monoid

section Group

variable {H : Type*} [AddCommGroup H]

/-- Difference membership characterization of `setWarpedResolvent`. -/
theorem mem_setWarpedResolvent_iff_sub {F : H → Set H} {v : H → H} {x y : H} :
    y ∈ setWarpedResolvent F v x ↔ v x - v y ∈ F y := by
  rw [mem_setWarpedResolvent_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, add_sub_cancel_right]; exact hu,
    fun h ↦ ⟨v x - v y, h, sub_add_cancel (v x) (v y)⟩⟩

variable [Module ℝ H]

/-- Scaled membership characterization: for $\gamma \neq 0$,
$y \in J_{\gamma F}^v(x) \iff \gamma^{-1}(v(x) - v(y)) \in F(y)$. -/
theorem mem_setWarpedResolvent_opSmul_iff {γ : ℝ} (hγ : γ ≠ 0) {F : H → Set H} {v : H → H}
    {x y : H} :
    y ∈ setWarpedResolvent (opSmul γ F) v x ↔ γ⁻¹ • (v x - v y) ∈ F y := by
  rw [mem_setWarpedResolvent_iff_sub, mem_opSmul_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, inv_smul_smul₀ hγ]; exact hu,
    fun h ↦ ⟨γ⁻¹ • (v x - v y), h, smul_inv_smul₀ hγ _⟩⟩

/-- Negated-scaling membership characterization:
$y \in J_{\gamma F}^v(x) \iff v(y) - v(x) \in (-\gamma F)(y)$. -/
theorem mem_setWarpedResolvent_opSmul_iff_neg {γ : ℝ} {F : H → Set H} {v : H → H} {x y : H} :
    y ∈ setWarpedResolvent (opSmul γ F) v x ↔ v y - v x ∈ opSmul (-γ) F y := by
  rw [mem_setWarpedResolvent_iff_sub, mem_opSmul_iff, mem_opSmul_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    rw [neg_smul, h, neg_sub]
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    rw [neg_smul, neg_eq_iff_eq_neg, neg_sub] at h
    exact h

/-- For $\gamma \neq 0$, $x$ is a fixed point of `setWarpedResolvent (opSmul γ F) v` if and only
if $x \in \mathrm{zer}(F)$. -/
theorem mem_setWarpedResolvent_opSmul_self_iff {γ : ℝ} (hγ : γ ≠ 0) {F : H → Set H} {v : H → H}
    {x : H} :
    x ∈ setWarpedResolvent (opSmul γ F) v x ↔ x ∈ zeroSet F := by
  rw [mem_setWarpedResolvent_opSmul_iff hγ, sub_self, smul_zero, mem_zeroSet_iff]

end Group

/-- If `IsSetPairMonotone F (ofFun v)` and $\gamma > 0$, then $v$ takes a single value on the
entire warped resolvent set `setWarpedResolvent (opSmul γ F) v x`. -/
theorem eq_apply_of_mem_setWarpedResolvent_of_isSetPairMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) {γ : ℝ} (hγ : 0 < γ) {x y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent (opSmul γ F) v x)
    (hy₂ : y₂ ∈ setWarpedResolvent (opSmul γ F) v x) :
    v y₁ = v y₂ := by
  rw [mem_setWarpedResolvent_opSmul_iff hγ.ne'] at hy₁ hy₂
  have hmono := isSetPairMonotone_ofFun_right_iff.mp hF hy₁ hy₂
  have hrew : γ⁻¹ • (v x - v y₁) - γ⁻¹ • (v x - v y₂) = -(γ⁻¹ • (v y₁ - v y₂)) := by
    rw [← smul_sub, ← smul_neg]
    congr 1
    abel
  rw [hrew, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_nonneg] at hmono
  have hsq : ‖v y₁ - v y₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmono (inv_pos.mpr hγ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v y₁ - v y₂)]))

end WarpedResolvent

/-! ### Generalized Proximal Point Algorithm (GPPA) Convergence -/

section GPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sq_sub_add_norm_sq_sub_eq (a b c : H) :
    ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖b - a‖ ^ 2 = 2 * ⟪a - b, b - c⟫_ℝ := by
  have hnorm : ‖a - c‖ ^ 2 = ‖(a - b) + (b - c)‖ ^ 2 := by rw [sub_add_sub_cancel]
  rw [hnorm, norm_add_sq_real, norm_sub_rev b a]
  ring

private lemma inner_gppa_step_nonneg {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) {γ : ℝ} (hγ : 0 < γ) {xPrev xCurr z : H}
    (hstep : xCurr ∈ setWarpedResolvent (opSmul γ F) v xPrev) (hz : z ∈ zeroSet F) :
    0 ≤ ⟪v xPrev - v xCurr, v xCurr - v z⟫_ℝ := by
  rw [mem_setWarpedResolvent_opSmul_iff hγ.ne'] at hstep
  have hmono := isSetPairMonotone_ofFun_right_iff.mp hF hstep (mem_zeroSet_iff.mp hz)
  rw [sub_zero, real_inner_smul_left] at hmono
  exact nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)

/-- **GPPA one-step Fejér descent (monotone case)**: if `(F, ofFun v)` is pair monotone,
$\gamma > 0$, $x_{k+1} \in J_{\gamma F}^v(x_k)$, and $z \in \mathrm{zer}(F)$, then
$\|v(x_{k+1}) - v(z)\|^2 + \|v(x_{k+1}) - v(x_k)\|^2 \le \|v(x_k) - v(z)\|^2$. -/
theorem norm_v_sub_sq_add_sq_le_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    {z : H} (hz : z ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v z‖ ^ 2 + ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤ ‖v (x k) - v z‖ ^ 2 := by
  have hid := norm_sq_sub_add_norm_sq_sub_eq (v (x k)) (v (x (k + 1))) (v z)
  have hinner := inner_gppa_step_nonneg hF hγ (hgppa k) hz
  linarith

/-- Monotone nonincreasing property of $k \mapsto \|v(x_k) - v(z)\|$ along a GPPA sequence in the
pair monotone case. -/
theorem antitone_norm_v_sub_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    {z : H} (hz : z ∈ zeroSet F) :
    Antitone (fun k : ℕ ↦ ‖v (x k) - v z‖) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsq : ‖v (x (k + 1)) - v z‖ ^ 2 ≤ ‖v (x k) - v z‖ ^ 2 := by
    linarith [norm_v_sub_sq_add_sq_le_of_gppa hF hγ hgppa hz k, sq_nonneg ‖v (x (k + 1)) - v (x k)‖]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Finite-sum bound on squared $v$-residuals along a GPPA sequence:
$\sum_{k=0}^{N-1} \|v(x_{k+1}) - v(x_k)\|^2 \le \|v(x_0) - v(z)\|^2$ for every $N \in \mathbb{N}$
and $z \in \mathrm{zer}(F)$. -/
theorem sum_norm_v_succ_sub_sq_le_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    {z : H} (hz : z ∈ zeroSet F) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤ ‖v (x 0) - v z‖ ^ 2 := by
  have hterm : ∀ k : ℕ, ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤
      ‖v (x k) - v z‖ ^ 2 - ‖v (x (k + 1)) - v z‖ ^ 2 := fun k ↦ by
    linarith [norm_v_sub_sq_add_sq_le_of_gppa hF hγ hgppa hz k]
  calc ∑ k ∈ Finset.range N, ‖v (x (k + 1)) - v (x k)‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, (‖v (x k) - v z‖ ^ 2 - ‖v (x (k + 1)) - v z‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ‖v (x 0) - v z‖ ^ 2 - ‖v (x N) - v z‖ ^ 2 :=
        Finset.sum_range_sub' (fun k ↦ ‖v (x k) - v z‖ ^ 2) N
    _ ≤ ‖v (x 0) - v z‖ ^ 2 := sub_le_self _ (sq_nonneg _)

/-- Summability of squared $v$-step differences along a GPPA sequence whenever
$\mathrm{zer}(F) \neq \varnothing$. -/
theorem summable_norm_v_succ_sub_sq_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    (hzer : (zeroSet F).Nonempty) :
    Summable (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hzer
  exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_norm_v_succ_sub_sq_le_of_gppa hF hγ hgppa hz)

/-- Infinite-sum bound $\sum_{k=0}^\infty \|v(x_{k+1}) - v(x_k)\|^2 \le \|v(x_0) - v(z)\|^2$
for every $z \in \mathrm{zer}(F)$. -/
theorem tsum_norm_v_succ_sub_sq_le_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    {z : H} (hz : z ∈ zeroSet F) :
    ∑' k : ℕ, ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤ ‖v (x 0) - v z‖ ^ 2 :=
  (summable_norm_v_succ_sub_sq_of_gppa hF hγ hgppa ⟨z, hz⟩).tsum_le_of_sum_range_le
    (sum_norm_v_succ_sub_sq_le_of_gppa hF hγ hgppa hz)

/-- Asymptotic $v$-regularity of GPPA: $\|v(x_{k+1}) - v(x_k)\| \to 0$ as $k \to \infty$ whenever
$\mathrm{zer}(F) \neq \varnothing$. -/
theorem tendsto_norm_v_succ_sub_zero_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    (hzer : (zeroSet F).Nonempty) :
    Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) := by
  have hsq := (summable_norm_v_succ_sub_sq_of_gppa hF hγ hgppa hzer).tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Index-shifted weak cluster-point lemma: if $F$ has a strongly-weakly sequentially closed
graph, $\gamma \neq 0$, $x_{k+1} \in J_{\gamma F}^v(x_k)$ for all $k$,
$\|v(x_{k+1}) - v(x_k)\| \to 0$, and a subsequence $x_{\varphi(j)}$ converges weakly to $\bar{x}$,
then $\bar{x} \in \mathrm{zer}(F)$. -/
theorem mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_of_gppa {F : H → Set H} {v : H → H}
    {γ : ℝ} {x : ℕ → H} (hclosed : IsSeqWeakToStrongClosed F) (hγ : γ ≠ 0)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    (hstep : Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hx : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H xBar))) :
    xBar ∈ zeroSet F := by
  let m : ℕ → ℕ := fun j ↦ φ (j + 1) - 1
  have hm_succ : ∀ j : ℕ, m j + 1 = φ (j + 1) := fun j ↦ by
    have hpos : j + 1 ≤ φ (j + 1) := hφ.id_le (j + 1)
    dsimp only [m]
    omega
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_id
    have hle : j + 1 ≤ φ (j + 1) := hφ.id_le (j + 1)
    dsimp only [m, id_eq]
    omega
  let u : ℕ → H := fun j ↦ γ⁻¹ • (v (x (m j)) - v (x (φ (j + 1))))
  have hu_mem : ∀ j : ℕ, u j ∈ F (x (φ (j + 1))) := fun j ↦ by
    have hstep_j := hgppa (m j)
    rw [hm_succ j, mem_setWarpedResolvent_opSmul_iff hγ] at hstep_j
    exact hstep_j
  have hu_norm : Tendsto (fun j ↦ ‖u j‖) atTop (𝓝 0) := by
    have hnorm_k : Tendsto (fun k : ℕ ↦ ‖γ⁻¹‖ * ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) := by
      simpa using hstep.const_mul ‖γ⁻¹‖
    refine (hnorm_k.comp hm_tendsto).congr fun j ↦ ?_
    dsimp only [Function.comp_def, u]
    rw [hm_succ j, norm_smul, norm_sub_rev (v (x (m j))) (v (x (φ (j + 1))))]
  have hu_tendsto : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm
  have hx_shift : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ (j + 1)))) atTop
      (𝓝 (toWeakSpace ℝ H xBar)) := hx.comp (tendsto_add_atTop_nat 1)
  exact mem_zeroSet_iff.mpr (hclosed (fun j ↦ x (φ (j + 1))) u xBar 0 hu_mem hx_shift hu_tendsto)

/-- **GPPA weak cluster-point theorem (monotone case)**: if `(F, ofFun v)` is pair monotone,
$\mathrm{zer}(F) \neq \varnothing$, $F$ has a strongly-weakly sequentially closed graph,
$\gamma > 0$, $x_{k+1} \in J_{\gamma F}^v(x_k)$, and $x_{\varphi(j)} \rightharpoonup \bar{x}$
weakly along a strictly increasing subsequence, then $\bar{x} \in \mathrm{zer}(F)$. -/
theorem mem_zeroSet_of_tendsto_toWeakSpace_of_gppa {F : H → Set H} {v : H → H} {γ : ℝ}
    {x : ℕ → H} (hF : IsSetPairMonotone F (ofFun v)) (hzer : (zeroSet F).Nonempty)
    (hclosed : IsSeqWeakToStrongClosed F) (hγ : 0 < γ)
    (hgppa : ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hx : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H xBar))) :
    xBar ∈ zeroSet F :=
  mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_of_gppa hclosed hγ.ne' hgppa
    (tendsto_norm_v_succ_sub_zero_of_gppa hF hγ hgppa hzer) hφ hx

end GPPA

/-! ### Planar Reflection Separation Lemmas -/

section PlanarWitness

/-- On `EuclideanSpace ℝ (Fin 2)`, the non-monotone map $(x_0, x_1) \mapsto (3x_0, -x_1)$ is pair
monotone with respect to $(x_0, x_1) \mapsto (x_0, -3x_1)$ via
`isSetPairMonotone_add_sub_of_norm_le`. -/
theorem isSetPairMonotone_planarReflect_witness :
    let F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 3 * x 0 else -x 1)
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -(3 * x 1))
    IsSetPairMonotone F (ofFun v) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * x 0 else -(2 * x 1))
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x i)
  have hF_eq : (ofFun fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 3 * x 0 else -x 1)) =
      ofFun (fun x ↦ f x + g x) := by
    congr 1; funext x; ext i; fin_cases i <;> simp [f, g] <;> ring
  have hv_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -(3 * x 1))) =
      fun x ↦ f x - g x := by
    funext x; ext i; fin_cases i <;> simp [f, g] <;> ring
  rw [hF_eq, hv_eq]
  refine isSetPairMonotone_add_sub_of_norm_le fun x y ↦ ?_
  have hnorm_f : ‖f x - f y‖ = 2 * ‖x - y‖ := by
    have h2 : ‖f x - f y‖ ^ 2 = (2 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp only [f]; norm_num; ring
    have hsqrt := congrArg Real.sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))] at hsqrt
  have hnorm_g : ‖g x - g y‖ = ‖x - y‖ := by
    have hg : g = id := by funext z; ext i; rfl
    rw [hg, id_eq, id_eq]
  rw [hnorm_f, hnorm_g]; linarith [norm_nonneg (x - y)]

/-- The operator `(x₀, x₁) ↦ (3x₀, -x₁)` on `EuclideanSpace ℝ (Fin 2)` fails ordinary
monotonicity (`¬ IsSetMonotone`). -/
theorem not_isSetMonotone_planarReflect_witness :
    ¬ IsSetMonotone (ofFun fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 3 * x 0 else -x 1)) := by
  intro hmono
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hineq := hmono (x := e₁) (y := 0) rfl rfl
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hineq
  simp [e₁] at hineq; norm_num at hineq

end PlanarWitness

end Papers.arxiv_2608_01584
