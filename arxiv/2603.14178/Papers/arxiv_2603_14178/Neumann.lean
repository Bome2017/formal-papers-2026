module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.NeumannPoincare
public import «Papers».arxiv_2603_14178.Variational

/-!
# Degenerate Case $\lambda = 0$: Neumann-Type Hybrid Problem

Formalizes Section 4 (`\label{sec:neumann}`, Theorem 4.4 `\label{thm:neumann}`, Proposition 4.6
`\label{prop:lambda-limit}`, lines 608–621 and 673–763) and the constant-one identity from
Section 5.5 (lines 1083–1090) of Abbas, Azzouz, Rahman, and Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- Thm. 4.4: `HasZeroMean`, `hasZeroMean_iff`, `hasZeroMean_iff_integral_add_sum`,
  `IsNeumannWeakSolution`, `isNeumannWeakSolution_iff`, `isNeumannWeakSolution_iff_inner`,
  `neumannFunctional`, `neumannFunctional_def`, `neumannFunctional_eq`,
  `neumannFunctional_not_bddBelow`, `neumann_existsUnique_meanZero`,
  `neumann_exists_iff_hasZeroMean`, `isNeumannWeakSolution_iff_eq_add_const`,
  `neumann_apriori_bounds`, `isNeumannWeakSolution_iff_isMinimizer`,
  `neumann_existsUnique_minimizer_meanZero`.
- Prop. 4.6, §5.5 & witness: `weakSolution_mem_meanZeroSubspace_of_hasZeroMean`,
  `weakSolution_sub_neumann_norm_le`, `tendsto_weakSolution_neumann`,
  `weakSolution_uniform_bound_of_hasZeroMean`, `hybridMean_weakSolution_const_one`,
  `nonvacuity_neumann_compatible_data`.

## Source correspondence

Section 4 (`\label{sec:neumann}`, `\eqref{eq:J0}`–`\eqref{eq:compatibility}`, Thm. 4.4
`\label{thm:neumann}`, Prop. 4.6 `\label{prop:lambda-limit}`, lines 608–621, 673–763) and §5.5
(lines 1083–1090) of `arXiv:2603.14178v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped InnerProductSpace Topology

/-! ### 4. Neumann-type hybrid problem (Theorem 4.4) -/

/-- Compatibility condition `\eqref{eq:compatibility}`: $\int_{\mathbb{T}} f\,d\mu = 0$. -/
def HasZeroMean {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) : Prop :=
  ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N = 0

theorem hasZeroMean_iff {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) :
    HasZeroMean f ↔ ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N = 0 := Iff.rfl

/-- Phase-split form of `\eqref{eq:compatibility}` (line 681). -/
theorem hasZeroMean_iff_integral_add_sum {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) :
    HasZeroMean f ↔ (∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x) +
      ∑ k ∈ hybridDiscreteNodes N, (f : ℝ → ℝ) (k : ℝ) = 0 := by
  rw [hasZeroMean_iff, integral_hybridMeasure
    (integrable_hybridMeasure_iff.mp (integrable_hybridMeasure_of_mem_Lp f))]

/-- Weak solution predicate for `\eqref{eq:neumann-weak}` (line 673). -/
def IsNeumannWeakSolution {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : Prop := IsWeakSolution α 0 f u

theorem isNeumannWeakSolution_iff {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : IsNeumannWeakSolution α f u ↔ ∀ φ : HybridSpace N α,
      hybridBilin α u φ = ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  simp only [IsNeumannWeakSolution, isWeakSolution_iff, zero_mul, add_zero]

theorem isNeumannWeakSolution_iff_inner {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : IsNeumannWeakSolution α f u ↔
      ∀ φ : HybridSpace N α, hybridBilin α u φ = ⟪f, φ.toHybridL2⟫_ℝ := by
  simp only [isNeumannWeakSolution_iff, integral_mul_hybridMeasure_eq_inner]

/-- Degenerate quadratic functional `\eqref{eq:J0}` (line 612). -/
def neumannFunctional {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : ℝ := hybridFunctional α 0 f u

theorem neumannFunctional_def {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : neumannFunctional α f u = hybridFunctional α 0 f u := by rfl

theorem neumannFunctional_eq {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : neumannFunctional α f u = (1 / 2 : ℝ) * hybridEnergy α u -
      ∫ x, (f : ℝ → ℝ) x * (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  rw [neumannFunctional_def, hybridFunctional_def]; ring

private lemma integral_mul_hybridConst (N : ℕ) (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N)) (c : ℝ) :
    ∫ x, (f : ℝ → ℝ) x * ((hybridConst N α c).toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
      c * ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N := by
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [hybridConst_toHybridL2_ae_eq N α c] with x hx; rw [hx, mul_comm]

private lemma neumannFunctional_hybridConst (N : ℕ) (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (c : ℝ) : neumannFunctional α f (hybridConst N α c) =
      -c * ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N := by
  rw [neumannFunctional_eq, hybridEnergy_hybridConst, mul_zero, zero_sub,
    integral_mul_hybridConst]; ring

private lemma inner_const_eq_zero_of_hasZeroMean {N : ℕ} {α : ℝ}
    {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f) (c : ℝ) :
    ⟪f, (hybridConst N α c).toHybridL2⟫_ℝ = 0 := by
  rw [← integral_mul_hybridMeasure_eq_inner, integral_mul_hybridConst,
    (hasZeroMean_iff f).mp hf, mul_zero]

/-- Theorem 4.4(i), unboundedness below (`\label{thm:neumann}`, line 683). -/
theorem neumannFunctional_not_bddBelow {N : ℕ} {α : ℝ} {f : Lp ℝ 2 (hybridMeasure N)}
    (hf : ¬ HasZeroMean f) : ¬ BddBelow (Set.range (neumannFunctional α f)) := by
  intro ⟨M, hM⟩; set I : ℝ := ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N
  have hI : I ≠ 0 := by rwa [hasZeroMean_iff] at hf
  have hle := hM ⟨hybridConst N α ((|M| + 1) / I), rfl⟩
  rw [neumannFunctional_hybridConst, show -((|M| + 1) / I) * I = -(|M| + 1) by
    field_simp [hI]] at hle; linarith only [hle, neg_abs_le M]

/-- Theorem 4.4(ii), existence and uniqueness in $\mathcal{H}_{\alpha,0}$ (`\label{thm:neumann}`,
line 684). -/
theorem neumann_existsUnique_meanZero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f) :
    ∃! u₀ : meanZeroSubspace N α, IsNeumannWeakSolution α f u₀.1 := by
  let ι := (meanZeroSubspace N α).subtypeL
  let B₀ := (((hybridWeakFormBilin N α 0).comp ι).flip.comp ι).flip
  let ℓ₀ := (hybridRhsFunctional N α f).comp ι
  have hB₀ : ∀ u φ : meanZeroSubspace N α, B₀ u φ = hybridBilin α u.1 φ.1 := fun u φ ↦ by
    simp only [B₀, ι, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, hybridWeakFormBilin_apply, zero_mul, add_zero]
  have hℓ₀ : ∀ φ : meanZeroSubspace N α, ℓ₀ φ = ⟪f, φ.1.toHybridL2⟫_ℝ := fun φ ↦ by
    simp only [ℓ₀, ι, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, hybridRhsFunctional_apply]
  have hpos : 0 < 1 + 4 * hybridPoincareConst N α := by
    linarith only [(hybridPoincareConst_pos N α).le]
  have hB₀_coerc : IsCoercive B₀ :=
    ⟨(1 + 4 * hybridPoincareConst N α)⁻¹, inv_pos.mpr hpos, fun u ↦ by
      rw [hB₀, hybridBilin_self, mul_assoc, ← sq]
      exact (inv_mul_le_iff₀ hpos).mpr (meanZero_norm_sq_equiv hN hα u.2).2⟩
  rcases hB₀_coerc.existsUnique_forall_eq ℓ₀ with ⟨u₀, hu₀_eq, hu₀_uniq⟩
  refine ⟨u₀, ?_, fun u₁ hu₁ ↦ hu₀_uniq u₁ fun φ ↦ by
    rw [hB₀, hℓ₀]; exact (isNeumannWeakSolution_iff_inner α f u₁.1).mp hu₁ φ.1⟩
  dsimp only; rw [isNeumannWeakSolution_iff_inner]; intro φ
  set φ₀ : meanZeroSubspace N α :=
    ⟨φ - hybridConst N α φ.hybridMean, sub_hybridConst_mean_mem_meanZeroSubspace φ⟩
  rw [← hybridBilin_sub_hybridConst_right N α φ.hybridMean u₀.1 φ, ← hB₀ u₀ φ₀,
    ← sub_add_cancel φ (hybridConst N α φ.hybridMean), HybridSpace.toHybridL2_add,
    inner_add_right, inner_const_eq_zero_of_hasZeroMean hf, add_zero]
  exact (hu₀_eq φ₀).trans (hℓ₀ φ₀)

/-- Theorem 4.4(i), solvability characterization (`\label{thm:neumann}`, lines 679–682). -/
theorem neumann_exists_iff_hasZeroMean {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (hybridMeasure N)) :
    (∃ u : HybridSpace N α, IsNeumannWeakSolution α f u) ↔ HasZeroMean f := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hf ↦ let ⟨u₀, hu₀, _⟩ := neumann_existsUnique_meanZero hN hα hf
    ⟨u₀.1, hu₀⟩⟩
  have ht := (isNeumannWeakSolution_iff_inner α f u).mp hu (hybridConst N α 1)
  rw [hybridBilin_hybridConst_right, ← integral_mul_hybridMeasure_eq_inner,
    integral_mul_hybridConst, one_mul] at ht; exact (hasZeroMean_iff f).mpr ht.symm

/-- Theorem 4.4(ii), solution affine family (`\label{thm:neumann}`, line 684). -/
theorem isNeumannWeakSolution_iff_eq_add_const {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 (hybridMeasure N)} {u₀ : meanZeroSubspace N α}
    (hu₀ : IsNeumannWeakSolution α f u₀.1) (u : HybridSpace N α) :
    IsNeumannWeakSolution α f u ↔ ∃ c : ℝ, u = u₀.1 + hybridConst N α c := by
  constructor
  · intro hu; have hE0 : hybridEnergy α (u - u₀.1) = 0 := by
      rw [← hybridBilin_self, sub_eq_add_neg, hybridBilin_add_left, ← neg_one_smul ℝ u₀.1,
        hybridBilin_smul_left]
      have h1 := (isNeumannWeakSolution_iff_inner α f u).mp hu (u - u₀.1)
      have h0 := (isNeumannWeakSolution_iff_inner α f u₀.1).mp hu₀ (u - u₀.1)
      rw [sub_eq_add_neg, ← neg_one_smul ℝ u₀.1] at h1 h0; linarith only [h1, h0]
    rcases (hybridEnergy_eq_zero_iff_const hN hα (u - u₀.1)).mp hE0 with ⟨c, hc⟩
    exact ⟨c, eq_add_of_sub_eq' hc⟩
  · rintro ⟨c, rfl⟩; rw [isNeumannWeakSolution_iff_inner]; intro φ
    rw [hybridBilin_add_left, hybridBilin_hybridConst_left, add_zero]
    exact (isNeumannWeakSolution_iff_inner α f u₀.1).mp hu₀ φ

private lemma hybridEnergy_le_of_le_mul_L2 {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {w : HybridSpace N α} (hw : w ∈ meanZeroSubspace N α) {A : ℝ}
    (hE : hybridEnergy α w ≤ A * ‖w.toHybridL2‖) :
    hybridEnergy α w ≤ 4 * A ^ 2 * hybridPoincareConst N α := by
  rcases eq_or_lt_of_le (hybridEnergy_nonneg α w) with hz | hpos
  · rw [← hz]
    exact mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) (hybridPoincareConst_pos N α).le
  refine le_of_mul_le_mul_right ?_ hpos
  calc hybridEnergy α w * hybridEnergy α w = hybridEnergy α w ^ 2 := (sq _).symm
    _ ≤ (A * ‖w.toHybridL2‖) ^ 2 := pow_le_pow_left₀ hpos.le hE 2
    _ = A ^ 2 * ‖w.toHybridL2‖ ^ 2 := by ring
    _ ≤ A ^ 2 * (4 * hybridPoincareConst N α * hybridEnergy α w) :=
        mul_le_mul_of_nonneg_left (global_poincare_meanZero hN hα hw) (sq_nonneg _)
    _ = (4 * A ^ 2 * hybridPoincareConst N α) * hybridEnergy α w := by ring

/-- Theorem 4.4(iii), a priori bounds (`\label{thm:neumann}`, lines 685–690). -/
theorem neumann_apriori_bounds {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 (hybridMeasure N)} {u₀ : HybridSpace N α}
    (hu₀_mem : u₀ ∈ meanZeroSubspace N α) (hu₀_sol : IsNeumannWeakSolution α f u₀) :
    hybridEnergy α u₀ ≤ 4 * hybridPoincareConst N α * ‖f‖ ^ 2 ∧
      ‖u₀‖ ^ 2 ≤ 4 * hybridPoincareConst N α * (1 + 4 * hybridPoincareConst N α) * ‖f‖ ^ 2 := by
  have hE_le : hybridEnergy α u₀ ≤ 4 * hybridPoincareConst N α * ‖f‖ ^ 2 :=
    (hybridEnergy_le_of_le_mul_L2 hN hα hu₀_mem (by
      rw [← hybridBilin_self, (isNeumannWeakSolution_iff_inner α f u₀).mp hu₀_sol u₀]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _))).trans_eq (by ring)
  exact ⟨hE_le, (meanZero_norm_sq_equiv hN hα hu₀_mem).2.trans ((mul_le_mul_of_nonneg_left hE_le
    (by linarith only [(hybridPoincareConst_pos N α).le])).trans_eq (by ring))⟩

private lemma quad_nonneg_imp_eq_zero {L Q : ℝ} (hQ : 0 ≤ Q)
    (hquad : ∀ t : ℝ, 0 ≤ t * L + (1 / 2 : ℝ) * t ^ 2 * Q) : L = 0 := by
  by_contra hne; have hQ1 : 0 < Q + 1 := by linarith only [hQ]
  have h1 : -(L / (Q + 1)) * L + (1 / 2 : ℝ) * (-(L / (Q + 1))) ^ 2 * Q =
      -(L ^ 2 * (Q + 2)) / (2 * (Q + 1) ^ 2) := by field_simp [hQ1.ne']; ring
  linarith only [hquad (-(L / (Q + 1))), h1, div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos
    (sq_pos_of_ne_zero hne) (by linarith only [hQ] : 0 < Q + 2)))
    (mul_pos zero_lt_two (sq_pos_of_pos hQ1))]

/-- Theorem 4.4(iv), variational equivalence (`\label{thm:neumann}`, lines 691, 712–716). -/
theorem isNeumannWeakSolution_iff_isMinimizer {N : ℕ} {α : ℝ}
    {f : Lp ℝ 2 (hybridMeasure N)} (u : HybridSpace N α) :
    IsNeumannWeakSolution α f u ↔ IsMinimizer α 0 f u := by
  constructor
  · intro hweak; rw [isNeumannWeakSolution_iff_inner] at hweak; rw [isMinimizer_iff]; intro w
    have hdiff := hybridFunctional_add_sub 0 f u (w - u); rw [add_sub_cancel] at hdiff
    simp only [zero_mul, add_zero] at hdiff
    linarith only [hdiff, hweak (w - u), hybridEnergy_nonneg α (w - u)]
  · intro hmin; rw [isMinimizer_iff] at hmin; rw [isNeumannWeakSolution_iff_inner]; intro φ
    refine sub_eq_zero.mp (quad_nonneg_imp_eq_zero (hybridEnergy_nonneg α φ) fun t ↦ ?_)
    have hdiff := hybridFunctional_add_sub 0 f u (t • φ)
    have hE_smul : hybridEnergy α (t • φ) = t ^ 2 * hybridEnergy α φ := by
      rw [← hybridBilin_self, hybridBilin_smul_left, hybridBilin_comm α φ (t • φ),
        hybridBilin_smul_left, hybridBilin_comm α φ φ, hybridBilin_self]; ring
    rw [hybridBilin_comm α u (t • φ), hybridBilin_smul_left, hybridBilin_comm α φ u,
      hE_smul] at hdiff
    simp only [HybridSpace.toHybridL2_smul, real_inner_smul_right, zero_mul, add_zero] at hdiff
    linarith only [hdiff, sub_nonneg.mpr (hmin (u + t • φ))]

/-- Theorem 4.4(iv), uniqueness of the mean-zero minimizer (`\label{thm:neumann}`, line 691). -/
theorem neumann_existsUnique_minimizer_meanZero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f) :
    ∃! u₀ : meanZeroSubspace N α,
      ∀ w : meanZeroSubspace N α, neumannFunctional α f u₀.1 ≤ neumannFunctional α f w.1 := by
  rcases neumann_existsUnique_meanZero hN hα hf with ⟨u₀, hu₀_sol, _⟩
  have hu₀_min := (isMinimizer_iff α 0 f u₀.1).mp
    ((isNeumannWeakSolution_iff_isMinimizer u₀.1).mp hu₀_sol)
  refine ⟨u₀, fun w ↦ hu₀_min w.1, fun u₁ hu₁_min ↦ ?_⟩
  have hdiff := hybridFunctional_add_sub 0 f u₀.1 (u₁.1 - u₀.1)
  rw [add_sub_cancel, ← neumannFunctional_def, ← neumannFunctional_def] at hdiff
  simp only [zero_mul, add_zero] at hdiff
  have hE0 : hybridEnergy α (u₁.1 - u₀.1) = 0 := by
    linarith only [hdiff, (isNeumannWeakSolution_iff_inner α f u₀.1).mp hu₀_sol (u₁.1 - u₀.1),
      hu₁_min u₀, hybridEnergy_nonneg α (u₁.1 - u₀.1)]
  have hle := global_poincare_meanZero hN hα (Submodule.sub_mem _ u₁.2 u₀.2)
  rw [hE0, mul_zero] at hle
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [(u₁.1 - u₀.1).norm_sq_eq, le_antisymm hle (sq_nonneg _), hE0, add_zero]))))

/-! ### 5. Vanishing zero-order term (Proposition 4.6) and constant-one identity (Section 5.5) -/

/-- Prop. 4.6 (`\label{prop:lambda-limit}`, line 740): $u_\lambda \in \mathcal{H}_{\alpha,0}$. -/
theorem weakSolution_mem_meanZeroSubspace_of_hasZeroMean {N : ℕ} {α lam : ℝ} (hlam : lam ≠ 0)
    {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f) {u : HybridSpace N α}
    (hu : IsWeakSolution α lam f u) : u ∈ meanZeroSubspace N α := by
  have htest := (isWeakSolution_iff_inner α lam f u).mp hu (hybridConst N α 1)
  rw [hybridBilin_hybridConst_right, zero_add, inner_const_eq_zero_of_hasZeroMean hf] at htest
  have h0 := (mul_eq_zero.mp htest).resolve_left hlam
  rw [← integral_mul_hybridMeasure_eq_inner, integral_mul_hybridConst, one_mul] at h0
  exact (mem_meanZeroSubspace_iff u).mpr h0

/-- Prop. 4.6 (`\label{prop:lambda-limit}`, lines 730–735): quantitative $O(\lambda)$ error. -/
theorem weakSolution_sub_neumann_norm_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam) {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f)
    {u_lam u₀ : HybridSpace N α} (hu_lam : IsWeakSolution α lam f u_lam)
    (hu₀_mem : u₀ ∈ meanZeroSubspace N α) (hu₀_sol : IsNeumannWeakSolution α f u₀) :
    ‖u_lam - u₀‖ ≤ 2 * lam * Real.sqrt (hybridPoincareConst N α *
        (1 + 4 * hybridPoincareConst N α)) * ‖u₀.toHybridL2‖ ∧
      ‖u_lam - u₀‖ ≤ 8 * lam * hybridPoincareConst N α *
        Real.sqrt (hybridPoincareConst N α * (1 + 4 * hybridPoincareConst N α)) * ‖f‖ := by
  set C_P : ℝ := hybridPoincareConst N α; have hC_P0 : 0 ≤ C_P := (hybridPoincareConst_pos N α).le
  set w : HybridSpace N α := u_lam - u₀
  have hw_mem : w ∈ meanZeroSubspace N α := Submodule.sub_mem _
    (weakSolution_mem_meanZeroSubspace_of_hasZeroMean hlam.ne' hf hu_lam) hu₀_mem
  have hsub : hybridEnergy α w + lam * (‖w.toHybridL2‖ ^ 2 + ⟪u₀.toHybridL2, w.toHybridL2⟫_ℝ) =
      0 := by
    have hsp : ⟪u_lam.toHybridL2, w.toHybridL2⟫_ℝ =
        ‖w.toHybridL2‖ ^ 2 + ⟪u₀.toHybridL2, w.toHybridL2⟫_ℝ := by
      rw [← sub_add_cancel u_lam u₀, HybridSpace.toHybridL2_add, inner_add_left,
        real_inner_self_eq_norm_sq]
    rw [← hybridBilin_self]; change hybridBilin α (u_lam - u₀) w + _ = 0
    rw [sub_eq_add_neg, hybridBilin_add_left, ← neg_one_smul ℝ u₀, hybridBilin_smul_left, ← hsp]
    linarith only [(isWeakSolution_iff_inner α lam f u_lam).mp hu_lam w,
      (isNeumannWeakSolution_iff_inner α f u₀).mp hu₀_sol w]
  have hE_le : hybridEnergy α w ≤ (lam * ‖u₀.toHybridL2‖) * ‖w.toHybridL2‖ := by
    have hcs : -lam * ⟪u₀.toHybridL2, w.toHybridL2⟫_ℝ ≤
        lam * (‖u₀.toHybridL2‖ * ‖w.toHybridL2‖) := (le_abs_self _).trans <|
      (by rw [abs_mul, abs_neg, abs_of_pos hlam] : |-lam * ⟪u₀.toHybridL2, w.toHybridL2⟫_ℝ| =
        lam * |⟪u₀.toHybridL2, w.toHybridL2⟫_ℝ|).trans_le
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hlam.le)
    linarith only [hsub, hcs, mul_nonneg hlam.le (sq_nonneg ‖w.toHybridL2‖)]
  have hE_le2 := hybridEnergy_le_of_le_mul_L2 hN hα hw_mem hE_le
  have hnorm_w_le : ‖w‖ ≤ 2 * lam * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖u₀.toHybridL2‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam.le)
      (Real.sqrt_nonneg _)) (norm_nonneg _))
    calc ‖w‖ ^ 2
        ≤ (1 + 4 * C_P) * hybridEnergy α w := (meanZero_norm_sq_equiv hN hα hw_mem).2
      _ ≤ (1 + 4 * C_P) * (4 * (lam * ‖u₀.toHybridL2‖) ^ 2 * C_P) :=
          mul_le_mul_of_nonneg_left hE_le2 (by linarith only [hC_P0])
      _ = (2 * lam * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖u₀.toHybridL2‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (mul_nonneg hC_P0 (by linarith only [hC_P0] : 0 ≤ 1 + 4 * C_P))]
          ring
  have hu₀_l2 : ‖u₀.toHybridL2‖ ≤ 4 * C_P * ‖f‖ := le_of_sq_le_sq
    ((global_poincare_meanZero hN hα hu₀_mem).trans ((mul_le_mul_of_nonneg_left
      (neumann_apriori_bounds hN hα hu₀_mem hu₀_sol).1 (mul_nonneg zero_le_four hC_P0)).trans_eq
        (by ring))) (mul_nonneg (mul_nonneg zero_le_four hC_P0) (norm_nonneg _))
  exact ⟨hnorm_w_le, (hnorm_w_le.trans (mul_le_mul_of_nonneg_left hu₀_l2
    (mul_nonneg (mul_nonneg zero_le_two hlam.le) (Real.sqrt_nonneg _)))).trans_eq (by ring)⟩

/-- Prop. 4.6 (`\label{prop:lambda-limit}`, line 736): $u_\lambda \to u_0$ as $\lambda \to 0^+$. -/
theorem tendsto_weakSolution_neumann {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {f : Lp ℝ 2 (hybridMeasure N)} (hf : HasZeroMean f)
    {u_lam : ℝ → HybridSpace N α} (hu_lam : ∀ {lam : ℝ}, 0 < lam →
      IsWeakSolution α lam f (u_lam lam))
    {u₀ : HybridSpace N α} (hu₀_mem : u₀ ∈ meanZeroSubspace N α)
    (hu₀_sol : IsNeumannWeakSolution α f u₀) : Filter.Tendsto u_lam (𝓝[>] 0) (𝓝 u₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := 8 * hybridPoincareConst N α *
    Real.sqrt (hybridPoincareConst N α * (1 + 4 * hybridPoincareConst N α)) * ‖f‖
  have ht : Filter.Tendsto (fun x : ℝ ↦ C * x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ C * x) (𝓝[>] 0) (𝓝 (C * 0)) :=
      ((continuous_const.mul continuous_id').tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (weakSolution_sub_neumann_norm_le hN hα hlam hf (hu_lam hlam) hu₀_mem
    hu₀_sol).2.trans_eq (by dsimp only [C]; ring)

/-- Prop. 4.6 (`\label{prop:lambda-limit}`, line 736): uniform bound for $0 < \lambda \le 1$. -/
theorem weakSolution_uniform_bound_of_hasZeroMean {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ {f : Lp ℝ 2 (hybridMeasure N)}, HasZeroMean f →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ u_lam : HybridSpace N α,
        IsWeakSolution α lam f u_lam → ‖u_lam‖ ≤ C * ‖f‖ := by
  set C_P : ℝ := hybridPoincareConst N α; have hP := hybridPoincareConst_pos N α
  set C : ℝ := 8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) + Real.sqrt (4 * C_P * (1 + 4 * C_P))
  refine ⟨C, add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hP.le)
    (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_four hP)
      (by linarith only [hP]))), fun {f} hf {lam} hlam hlam1 u_lam hu_lam ↦ ?_⟩
  rcases (neumann_existsUnique_meanZero hN hα hf).exists with ⟨u₀, hu₀_sol⟩
  have hdiff1 : ‖u_lam - u₀.1‖ ≤ 8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖ := by
    calc ‖u_lam - u₀.1‖
        ≤ 8 * lam * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖ :=
          (weakSolution_sub_neumann_norm_le hN hα hlam hf hu_lam u₀.2 hu₀_sol).2
      _ = lam * (8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖) := by ring
      _ ≤ 1 * (8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖) :=
          mul_le_mul_of_nonneg_right hlam1 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            hP.le) (Real.sqrt_nonneg _)) (norm_nonneg f))
      _ = 8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖ := one_mul _
  have hu₀_norm : ‖u₀.1‖ ≤ Real.sqrt (4 * C_P * (1 + 4 * C_P)) * ‖f‖ := by
    refine le_of_sq_le_sq ((neumann_apriori_bounds hN hα u₀.2 hu₀_sol).2.trans_eq ?_)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt
      (mul_nonneg (mul_nonneg zero_le_four hP.le) (by linarith only [hP]))]
  have htri : ‖u_lam‖ ≤ ‖u_lam - u₀.1‖ + ‖u₀.1‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u_lam - u₀.1) u₀.1
  have hCmul : C * ‖f‖ = 8 * C_P * Real.sqrt (C_P * (1 + 4 * C_P)) * ‖f‖ +
      Real.sqrt (4 * C_P * (1 + 4 * C_P)) * ‖f‖ := by
    dsimp only [C]; ring
  linarith only [htri, hdiff1, hu₀_norm, hCmul]

/-- Section 5.5 constant-one identity (lines 1083–1090):
$\langle u_\lambda \rangle_\mu = \lambda^{-1}$. -/
theorem hybridMean_weakSolution_const_one {N : ℕ} {α lam : ℝ} (hlam : lam ≠ 0)
    {u : HybridSpace N α} (hu : IsWeakSolution α lam (hybridConst N α 1).toHybridL2 u) :
    u.hybridMean = lam⁻¹ := by
  have htest := (isWeakSolution_iff_inner α lam (hybridConst N α 1).toHybridL2 u).mp hu
    (hybridConst N α 1)
  rw [hybridBilin_hybridConst_right, zero_add, real_inner_self_eq_norm_sq,
    norm_hybridConst_one_toHybridL2, Real.sq_sqrt (Nat.cast_add_one_pos N).le,
    ← integral_mul_hybridMeasure_eq_inner, integral_mul_hybridConst, one_mul] at htest
  rw [hybridMean_def, show ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N = ((N : ℝ) + 1) / lam
    by rw [← htest, mul_div_cancel_left₀ _ hlam], div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_add_one_pos N : (0 : ℝ) < _).ne', one_mul]

/-- Non-vacuity witness for compatible Neumann data (`2 ≤ N`): $f = 1$ on $(0, 1)$, $f(2) = -1$,
and $f(k) = 0$ for $k > 2$ satisfies $f \ne 0$ and $\int_{\mathbb{T}} f\,d\mu = 0$. -/
theorem nonvacuity_neumann_compatible_data {N : ℕ} (hN : 2 ≤ N) :
    let a : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun i : Fin N ↦ if (i : ℕ) = 0 then (-1 : ℝ) else 0
    let f : Lp ℝ 2 (hybridMeasure N) :=
      (hybridL2Equiv N).symm (WithLp.toLp 2 (unitIntervalConstLp 1, a))
    HasZeroMean f ∧ f ≠ 0 := by
  intro a f
  have hcont : (f : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun _ ↦ (1 : ℝ) := (ae_eq_hybridMeasure_iff.mp (hybridL2Equiv_symm_coeFn N _)).1.trans
    ((hybridCombine_ae_eq_restrict_Ioo N _ _).trans (unitIntervalConstLp_coeFn 1))
  have hdisc : ∀ i : Fin N, (f : ℝ → ℝ) (hybridNode i) =
      if (i : ℕ) = 0 then (-1 : ℝ) else 0 := fun i ↦
    ((ae_eq_hybridMeasure_iff.mp (hybridL2Equiv_symm_coeFn N _)).2 i).trans
      (hybridCombine_hybridNode N _ _ i)
  refine ⟨?_, fun hzero ↦ ?_⟩
  · have hi : (∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x) = 1 := by
      rw [integral_congr_ae hcont, setIntegral_const, Measure.real, Real.volume_Ioo]; norm_num
    rw [hasZeroMean_iff, integral_hybridMeasure_fin (integrable_hybridMeasure_iff.mp
      (integrable_hybridMeasure_of_mem_Lp f)), hi, Finset.sum_congr rfl fun i _ ↦ hdisc i,
      Finset.sum_eq_single ⟨0, by omega⟩ (fun _ _ hi ↦ ite_eq_right fun h0 ↦ hi (Fin.ext h0))
        (fun habs ↦ absurd (Finset.mem_univ _) habs), ite_eq_left rfl]; ring
  · have hfst := congrArg (fun g : Lp ℝ 2 (hybridMeasure N) ↦
      (hybridL2Equiv N g).snd ⟨0, by omega⟩) hzero
    have h0 : a ⟨0, by omega⟩ = 0 := by simpa [f] using hfst
    have h1 : (-1 : ℝ) = 0 := by simp [a] at h0
    linarith only [h1]

end Papers.arxiv_2603_14178
