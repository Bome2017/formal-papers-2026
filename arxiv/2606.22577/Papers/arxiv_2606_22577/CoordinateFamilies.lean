module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22577.ScalarCriterion
public import Papers.arxiv_2606_22577.CompactSupport

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import PaperLib.Analysis.LipschitzFree.Duality

/-!
# Coordinate Families in Lipschitz-Free Spaces and Dalet's Predual

This module formalizes Section 4 of Luigi D'Onofrio's article on metric quotient coordinate
families and $c_0$-admissibility in Lipschitz-free spaces, together with the general pointed-metric
definitions of the little Lipschitz space $\mathrm{lip}_0(M)$ and Dalet's predual $S(M)$ used in
Sections 5 and 6:

1. **Metric quotient coordinate families (`coordSumOperator`, `IsMetricQuotientCoordFamily`,
   `coordC0Subspace`, `IsC0Admissible`)**: for a sequence
   $\mu = (\mu_n)_{n \in \mathbb{N}} \subset B_{\mathcal{F}(M)}$, the $\ell^1$-summation operator
   $T_\mu : \ell^1(\mathbb{N}, \mathbb{R}) \to \mathcal{F}(M)$, the isometric norming property on
   $\mathrm{Lip}_0(M)$, the coordinate $c_0$-subspace $E_{c_0}(\mu)$, and $c_0$-admissibility.
2. **Preduality and biduality from $c_0$-admissibility (`freeToCoordC0Dual`,
   `freeToCoordC0Dual_bijective_and_isometry`, `coordC0DualIso`, `coordC0BidualIso`,
   `coordC0BidualIso_spec`)**: canonical isometric identifications
   $\mathcal{F}(M) \simeq_{\mathrm{li}} E_{c_0}(\mu)^*$ and
   $E_{c_0}(\mu)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(M)$ deduced from the scalar
   $c_0$-criterion.
3. **Compact-support sufficient condition (`isC0Admissible_of_compactSupport_le`,
   `compact_support_admissible_and_duality`)**: on a proper pointed metric space, inclusion
   $\mathrm{Lip}_{0,c}(M) \le E_{c_0}(\mu)$ implies $c_0$-admissibility and canonical
   biduality.
4. **Little Lipschitz space and Dalet's predual (`smallScaleSlopeSup`, `tailSlopeSup`,
   `littleLipZero`, `daletPredual`, `daletPredual_eq_littleLipZero_of_isBounded`)**: the closed
   submodules $\mathrm{lip}_0(M)$ and $S(M) \le \mathrm{Lip}_0(M)$ and their $\varepsilon$-$\delta$
   and $\varepsilon$-$r$ characterizations.

## Main declarations

- `Papers.arxiv_2606_22577.coordSumOperator`,
  `Papers.arxiv_2606_22577.IsMetricQuotientCoordFamily`,
  `Papers.arxiv_2606_22577.IsMetricQuotientCoordFamily.isScalarNormingFamily`,
  `Papers.arxiv_2606_22577.coordC0Subspace`,
  `Papers.arxiv_2606_22577.IsC0Admissible`.
- `Papers.arxiv_2606_22577.freeToCoordC0Dual`,
  `Papers.arxiv_2606_22577.freeToCoordC0Dual_bijective_and_isometry`,
  `Papers.arxiv_2606_22577.coordC0DualIso`,
  `Papers.arxiv_2606_22577.coordC0BidualIso`,
  `Papers.arxiv_2606_22577.coordC0BidualIso_spec`.
- `Papers.arxiv_2606_22577.isC0Admissible_of_compactSupport_le`,
  `Papers.arxiv_2606_22577.compact_support_admissible_and_duality`.
- `Papers.arxiv_2606_22577.smallScaleSlopeSup`,
  `Papers.arxiv_2606_22577.tailSlopeSup`,
  `Papers.arxiv_2606_22577.littleLipZero`,
  `Papers.arxiv_2606_22577.daletPredual`,
  `Papers.arxiv_2606_22577.daletPredual_eq_littleLipZero_of_isBounded`.

## Source correspondence

- `c0_gap_coordinate_article.tex`:
  - `\label{def:coordinate-quotient}`: `coordSumOperator`, `IsMetricQuotientCoordFamily`,
    `IsMetricQuotientCoordFamily.isScalarNormingFamily`, `coordC0Subspace`, `IsC0Admissible`.
  - `\label{prop:admissible}`: `freeToCoordC0Dual`, `freeToCoordC0Dual_bijective_and_isometry`,
    `coordC0DualIso`, `coordC0BidualIso`, `coordC0BidualIso_spec`.
  - `\label{cor:compact-admissible}`: `isC0Admissible_of_compactSupport_le`,
    `compact_support_admissible_and_duality`.
  - Dalet's predual definition preceding `\label{thm:gap-dalet}`: `smallScaleSlopeSup`,
    `tailSlopeSup`, `littleLipZero`, `daletPredual`,
    `daletPredual_eq_littleLipZero_of_isBounded`.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2606_22577

/-! ### 1. Metric quotient coordinate families and $c_0$-admissibility -/

section CoordinateDefinition

variable {M : Type*} [MetricSpace M]

private theorem summable_norm_lpOne (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖a n‖) := by
  simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a).summable

private theorem norm_lpOne_eq_tsum (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖a‖ = ∑' n : ℕ, ‖a n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp

private theorem summable_smul_coord (o : M) (μ : ℕ → LipschitzFree M o)
    (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1) (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ a n • μ n) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_lpOne a))
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hμ n)

private theorem norm_tsum_smul_coord_le (o : M) (μ : ℕ → LipschitzFree M o)
    (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1) (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖∑' n : ℕ, a n • μ n‖ ≤ 1 * ‖a‖ := by
  have ha : Summable (fun n : ℕ ↦ ‖a n‖) := summable_norm_lpOne a
  have hle : ∀ n : ℕ, ‖a n • μ n‖ ≤ ‖a n‖ := fun n ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hμ n)
  have hsum : Summable (fun n : ℕ ↦ ‖a n • μ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle ha
  rw [one_mul]
  calc ‖∑' n : ℕ, a n • μ n‖
      ≤ ∑' n : ℕ, ‖a n • μ n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ‖a n‖ := hsum.tsum_le_tsum hle ha
    _ = ‖a‖ := (norm_lpOne_eq_tsum a).symm

/-- The summation operator $T_\mu : \ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}}[\mathbb{R}]
\mathcal{F}(M)$ sending $(a_n)_{n \in \mathbb{N}} \mapsto \sum_{n=0}^\infty a_n \mu_n$ for a
sequence $\mu = (\mu_n)_{n \in \mathbb{N}}$ in the unit ball of $\mathcal{F}(M)$. -/
def coordSumOperator (o : M) (μ : ℕ → LipschitzFree M o) (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] LipschitzFree M o :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' n : ℕ, a n • μ n
      map_add' := fun a b ↦ by
        have h : (fun n : ℕ ↦ (a + b) n • μ n) = fun n : ℕ ↦ a n • μ n + b n • μ n := by
          ext n; rw [lp.coeFn_add, Pi.add_apply, add_smul]
        rw [h, (summable_smul_coord o μ hμ a).tsum_add (summable_smul_coord o μ hμ b)]
      map_smul' := fun c a ↦ by
        have h : (fun n : ℕ ↦ (c • a) n • μ n) = fun n : ℕ ↦ c • (a n • μ n) := by
          ext n; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [h, (summable_smul_coord o μ hμ a).tsum_const_smul c]
        rfl }
    1
    (norm_tsum_smul_coord_le o μ hμ)

/-- Definitional evaluation of `coordSumOperator o μ hμ`. -/
theorem coordSumOperator_apply (o : M) (μ : ℕ → LipschitzFree M o) (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    coordSumOperator o μ hμ a = ∑' n : ℕ, a n • μ n := by
  dsimp only [coordSumOperator]
  rfl

/-- `coordSumOperator o μ hμ` is contractive. -/
theorem norm_coordSumOperator_le_one (o : M) (μ : ℕ → LipschitzFree M o)
    (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1) :
    ‖coordSumOperator o μ hμ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem coordSumOperator_single (o : M) (μ : ℕ → LipschitzFree M o) (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1)
    (n : ℕ) (c : ℝ) :
    coordSumOperator o μ hμ (lp.single 1 n c) = c • μ n := by
  rw [coordSumOperator_apply, tsum_eq_single n]
  · rw [lp.single_apply_self]
  · intro m hm
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n c hm, zero_smul]

@[simp]
theorem coe_coordSumOperator_apply (o : M) (μ : ℕ → LipschitzFree M o)
    (hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1) (a : lp (fun _ : ℕ ↦ ℝ) 1) (f : LipZeroMap M o ℝ) :
    ((coordSumOperator o μ hμ a : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
      ∑' n : ℕ, a n * ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
  let evalf : LipschitzFree M o →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ f).comp (LipschitzFree.diracSpan M o).topologicalClosure.subtypeL
  change evalf (coordSumOperator o μ hμ a) = _
  rw [coordSumOperator_apply]
  simpa [evalf, smul_eq_mul] using evalf.map_tsum (summable_smul_coord o μ hμ a)

/-- A sequence $\mu = (\mu_n)_{n \in \mathbb{N}} \subset B_{\mathcal{F}(M)}$ is a *metric quotient
coordinate family* (`def:coordinate-quotient`) if every $\mu_n$ has norm at most $1$ and the
summation operator $T_\mu : \ell^1(\mathbb{N}, \mathbb{R}) \to \mathcal{F}(M)$ is a metric
quotient map. -/
structure IsMetricQuotientCoordFamily (o : M) (μ : ℕ → LipschitzFree M o) : Prop where
  /-- Each coordinate element belongs to the closed unit ball of $\mathcal{F}(M)$. -/
  norm_le_one : ∀ n : ℕ, ‖μ n‖ ≤ 1
  /-- The $\ell^1$-synthesis operator $T_\mu$ is a metric quotient onto $\mathcal{F}(M)$. -/
  isMetricQuotient : (coordSumOperator o μ norm_le_one).IsMetricQuotient

/-- Definitional unfolding of `IsMetricQuotientCoordFamily`. -/
theorem isMetricQuotientCoordFamily_def (o : M) (μ : ℕ → LipschitzFree M o) :
    IsMetricQuotientCoordFamily o μ ↔
      ∃ hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1, (coordSumOperator o μ hμ).IsMetricQuotient :=
  ⟨fun h ↦ ⟨h.norm_le_one, h.isMetricQuotient⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp]
theorem isMetricQuotientCoordFamily_iff (o : M) (μ : ℕ → LipschitzFree M o) :
    IsMetricQuotientCoordFamily o μ ↔
      ∃ hμ : ∀ n : ℕ, ‖μ n‖ ≤ 1, (coordSumOperator o μ hμ).IsMetricQuotient :=
  isMetricQuotientCoordFamily_def o μ

/-- Coordinate linear functional $f \mapsto \langle f, \mu_n \rangle$ in $\mathrm{Lip}_0(M)^*$. -/
def coordFunctional (o : M) (μ : ℕ → LipschitzFree M o) (n : ℕ) :
    StrongDual ℝ (LipZeroMap M o ℝ) :=
  (μ n : StrongDual ℝ (LipZeroMap M o ℝ))

@[simp]
theorem coordFunctional_apply (o : M) (μ : ℕ → LipschitzFree M o) (n : ℕ) (f : LipZeroMap M o ℝ) :
    coordFunctional o μ n f = ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
  rfl

/-- Every metric quotient coordinate family induces an isometric scalar norming family on
$\mathrm{Lip}_0(M)$: $\|f\|_{\mathrm{Lip}} = \sup_{n \in \mathbb{N}} |\langle f, \mu_n \rangle|$. -/
theorem IsMetricQuotientCoordFamily.isScalarNormingFamily {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) :
    IsScalarNormingFamily (coordFunctional o μ) where
  norm_le_one n := hμ.norm_le_one n
  norm_eq_ciSup f := by
    have hle_each : ∀ n : ℕ, |coordFunctional o μ n f| ≤ ‖f‖ := fun n ↦ by
      calc |coordFunctional o μ n f|
          ≤ ‖coordFunctional o μ n‖ * ‖f‖ := by
            simpa [Real.norm_eq_abs] using (coordFunctional o μ n).le_opNorm f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (hμ.norm_le_one n) (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ |coordFunctional o μ n f|) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hle_each n
    refine le_antisymm ?_ (ciSup_le hle_each)
    set C : ℝ := ⨆ n : ℕ, |coordFunctional o μ n f|
    have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (le_ciSup hbdd 0)
    let T := coordSumOperator o μ hμ.norm_le_one
    let ψ : StrongDual ℝ (LipschitzFree M o) := (LipschitzFree.dualEquiv M o).symm f
    have hnorm_eq : ‖f‖ = ‖ψ.comp T‖ := by
      have h1 : ‖f‖ = ‖ψ‖ := ((LipschitzFree.dualEquiv M o).symm.norm_map f).symm
      have h2 : ‖ψ.comp T‖ = ‖ψ‖ :=
        hμ.isMetricQuotient.isometry_precomp.norm_map_of_map_zero
          (map_zero (ContinuousLinearMap.precomp ℝ T)) ψ
      exact h1.trans h2.symm
    rw [hnorm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun a ↦ ?_
    have heval : (ψ.comp T) a = ∑' n : ℕ, a n * coordFunctional o μ n f := by
      change (LipschitzFree.dualEquiv M o).symm f (T a) = _
      rw [LipschitzFree.dualEquiv_symm_eq_eval, coe_coordSumOperator_apply]
      rfl
    rw [heval, Real.norm_eq_abs]
    have ha : Summable (fun n : ℕ ↦ ‖a n‖) := summable_norm_lpOne a
    have hterm_le : ∀ n : ℕ, ‖a n * coordFunctional o μ n f‖ ≤ ‖a n‖ * C := fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (a n)]
      exact mul_le_mul_of_nonneg_left (le_ciSup hbdd n) (norm_nonneg _)
    have hsum_prod : Summable (fun n : ℕ ↦ ‖a n * coordFunctional o μ n f‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha.mul_right C)
    calc |∑' n : ℕ, a n * coordFunctional o μ n f|
        ≤ ∑' n : ℕ, ‖a n * coordFunctional o μ n f‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_prod
      _ ≤ ∑' n : ℕ, ‖a n‖ * C := hsum_prod.tsum_le_tsum hterm_le (ha.mul_right C)
      _ = (∑' n : ℕ, ‖a n‖) * C := tsum_mul_right
      _ = C * ‖a‖ := by rw [← norm_lpOne_eq_tsum a, mul_comm]

end CoordinateDefinition

section CoordinateC0Subspace

/-- The $c_0$-coordinate subspace
$E_{c_0}(\mu) = \{f \in \mathrm{Lip}_0(M) : (\langle f, \mu_n \rangle)_{n \in \mathbb{N}} \in c_0\}$
inside `LipZeroMap M o ℝ` (`def:coordinate-quotient`). -/
def coordC0Subspace (M : Type*) [MetricSpace M] (o : M) (μ : ℕ → LipschitzFree M o) :
    Submodule ℝ (LipZeroMap M o ℝ) where
  carrier := {f : LipZeroMap M o ℝ |
    Filter.Tendsto (fun n : ℕ ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)
      Filter.atTop (nhds 0)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    simpa only [map_add, add_zero] using hf.add hg
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    simpa only [map_smul, smul_eq_mul, mul_zero] using hf.const_mul c

/-- Definitional carrier of `coordC0Subspace M o μ`. -/
theorem coordC0Subspace_def (M : Type*) [MetricSpace M] (o : M) (μ : ℕ → LipschitzFree M o) :
    (coordC0Subspace M o μ : Set (LipZeroMap M o ℝ)) =
      {f : LipZeroMap M o ℝ |
        Filter.Tendsto
          (fun n : ℕ ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)
          Filter.atTop (nhds 0)} := by
  dsimp only [coordC0Subspace]
  rfl

variable {M : Type*} [MetricSpace M]

@[simp]
theorem mem_coordC0Subspace_iff {o : M} {μ : ℕ → LipschitzFree M o} {f : LipZeroMap M o ℝ} :
    f ∈ coordC0Subspace M o μ ↔
      Filter.Tendsto (fun n : ℕ ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)
        Filter.atTop (nhds 0) := by
  dsimp only [coordC0Subspace]
  rfl

/-- For a metric quotient coordinate family $\mu$, `coordC0Subspace M o μ` coincides with the
abstract scalar $c_0$-subspace `c0Subspace hμ.isScalarNormingFamily`. -/
theorem coordC0Subspace_eq_c0Subspace {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) :
    coordC0Subspace M o μ = c0Subspace hμ.isScalarNormingFamily := by
  ext f
  rw [mem_coordC0Subspace_iff, mem_c0Subspace_iff_tendsto]
  simp only [coordFunctional_apply, ← Real.norm_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero

/-- For a metric quotient coordinate family $\mu$, `coordC0Subspace M o μ` is norm-closed in
`LipZeroMap M o ℝ`. -/
theorem IsMetricQuotientCoordFamily.isClosed_coordC0Subspace {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) :
    IsClosed (coordC0Subspace M o μ : Set (LipZeroMap M o ℝ)) := by
  rw [coordC0Subspace_eq_c0Subspace hμ]
  exact isClosed_c0Subspace hμ.isScalarNormingFamily

/-- A coordinate sequence $\mu = (\mu_n)_{n \in \mathbb{N}}$ in $\mathcal{F}(M)$ is
*$c_0$-admissible* (`def:coordinate-quotient`) if every $f \in \mathrm{Lip}_0(M)$ is the
coordinatewise limit along $(\mu_n)$ of a sequence in $E_{c_0}(\mu)$ bounded in Lipschitz norm by
$\|f\|_{\mathrm{Lip}}$. -/
def IsC0Admissible (o : M) (μ : ℕ → LipschitzFree M o) : Prop :=
  ∀ f : LipZeroMap M o ℝ, ∃ fk : ℕ → coordC0Subspace M o μ,
    (∀ k : ℕ, ‖(fk k : LipZeroMap M o ℝ)‖ ≤ ‖f‖) ∧
      ∀ n : ℕ, Filter.Tendsto
        (fun k : ℕ ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (fk k))
        Filter.atTop
        (nhds (((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f))

/-- Definitional unfolding of `IsC0Admissible`. -/
theorem isC0Admissible_def (o : M) (μ : ℕ → LipschitzFree M o) :
    IsC0Admissible o μ ↔
      ∀ f : LipZeroMap M o ℝ, ∃ fk : ℕ → coordC0Subspace M o μ,
        (∀ k : ℕ, ‖(fk k : LipZeroMap M o ℝ)‖ ≤ ‖f‖) ∧
          ∀ n : ℕ, Filter.Tendsto
            (fun k ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (fk k))
            Filter.atTop
            (nhds (((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)) := by
  dsimp only [IsC0Admissible]
  rfl

@[simp]
theorem isC0Admissible_iff (o : M) (μ : ℕ → LipschitzFree M o) :
    IsC0Admissible o μ ↔
      ∀ f : LipZeroMap M o ℝ, ∃ fk : ℕ → coordC0Subspace M o μ,
        (∀ k : ℕ, ‖(fk k : LipZeroMap M o ℝ)‖ ≤ ‖f‖) ∧
          ∀ n : ℕ, Filter.Tendsto
            (fun k ↦ ((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (fk k))
            Filter.atTop
            (nhds (((μ n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)) := by
  dsimp only [IsC0Admissible]
  rfl

end CoordinateC0Subspace

/-! ### 2. Preduality and biduality for $c_0$-admissible families -/

section AdmissibleDuality

variable {M : Type*} [MetricSpace M]

/-- Canonical restriction map $\mathcal{F}(M) \to_{\mathrm{L}}[\mathbb{R}] E_{c_0}(\mu)^*$ sending
$\eta \mapsto \eta|_{E_{c_0}(\mu)}$ (`prop:admissible`). -/
def freeToCoordC0Dual (o : M) (μ : ℕ → LipschitzFree M o) :
    LipschitzFree M o →L[ℝ] StrongDual ℝ (coordC0Subspace M o μ) :=
  (ContinuousLinearMap.precomp ℝ (coordC0Subspace M o μ).subtypeL).comp
    (LipschitzFree.diracSpan M o).topologicalClosure.subtypeL

/-- Definitional unfolding of `freeToCoordC0Dual o μ`. -/
theorem freeToCoordC0Dual_def (o : M) (μ : ℕ → LipschitzFree M o) :
    freeToCoordC0Dual o μ =
      (ContinuousLinearMap.precomp ℝ (coordC0Subspace M o μ).subtypeL).comp
        (LipschitzFree.diracSpan M o).topologicalClosure.subtypeL := by
  rfl

@[simp]
theorem freeToCoordC0Dual_apply (o : M) (μ : ℕ → LipschitzFree M o)
    (η : LipschitzFree M o) (g : coordC0Subspace M o μ) :
    freeToCoordC0Dual o μ η g =
      ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (g : LipZeroMap M o ℝ) := by
  rfl

private def submoduleEqIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} (hS : S₁ = S₂) : S₁ ≃ₗᵢ[ℝ] S₂ where
  toFun x := ⟨x.1, hS ▸ x.2⟩
  invFun y := ⟨y.1, hS.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private def quotientEqIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} (hS : S₁ = S₂) : (E ⧸ S₁) ≃ₗᵢ[ℝ] (E ⧸ S₂) where
  toLinearEquiv := Submodule.quotEquivOfEq S₁ S₂ hS
  norm_map' q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S₁ q
    change ‖S₂.mkQL x‖ = ‖S₁.mkQL x‖
    rw [Submodule.norm_mkQL_apply, Submodule.norm_mkQL_apply, hS]

private def strongDualCongr {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (e : G₁ ≃ₗᵢ[ℝ] G₂) :
    StrongDual ℝ G₂ ≃ₗᵢ[ℝ] StrongDual ℝ G₁ where
  toFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv ψ := by ext x; simp
  right_inv φ := by ext y; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ψ := by
    refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun y ↦ ?_)
    · have he : ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]; exact (e.norm_map x).le
      exact (ψ.opNorm_comp_le _).trans (by simpa using mul_le_of_le_one_right (norm_nonneg ψ) he)
    · have hy : ψ y = (ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y) := by
        simp
      rw [hy]
      calc ‖(ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y)‖
          ≤ ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e.symm y‖ :=
            (ψ.comp _).le_opNorm _
        _ = ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖y‖ := by
            rw [e.symm.norm_map]

private theorem predualSumVSharp_eq_subtype_comp_coordSumOperator {o : M}
    {μ : ℕ → LipschitzFree M o} (hμ : IsMetricQuotientCoordFamily o μ)
    (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    predualSumVSharp hμ.isScalarNormingFamily ξ =
      ((coordSumOperator o μ hμ.norm_le_one ξ : LipschitzFree M o) :
        StrongDual ℝ (LipZeroMap M o ℝ)) := by
  ext f
  rw [predualSumVSharp_apply_apply, coe_coordSumOperator_apply]
  rfl

private theorem ker_predualSumVSharp_eq_ker_coordSumOperator {o : M}
    {μ : ℕ → LipschitzFree M o} (hμ : IsMetricQuotientCoordFamily o μ) :
    LinearMap.ker (predualSumVSharp hμ.isScalarNormingFamily :
      lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ (LipZeroMap M o ℝ)) =
    LinearMap.ker (coordSumOperator o μ hμ.norm_le_one :
      lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] LipschitzFree M o) := by
  ext ξ
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change predualSumVSharp hμ.isScalarNormingFamily ξ = 0 ↔
    coordSumOperator o μ hμ.norm_le_one ξ = 0
  rw [predualSumVSharp_eq_subtype_comp_coordSumOperator hμ ξ, Submodule.coe_eq_zero]

private def atomicPredualEquivFree {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) :
    AtomicPredual hμ.isScalarNormingFamily ≃ₗᵢ[ℝ] LipschitzFree M o :=
  (quotientEqIso (ker_predualSumVSharp_eq_ker_coordSumOperator hμ)).trans
    hμ.isMetricQuotient.quotientIso

private theorem coe_atomicPredualEquivFree {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (y : AtomicPredual hμ.isScalarNormingFamily) :
    ((atomicPredualEquivFree hμ y : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) =
      atomicPredualInclusion hμ.isScalarNormingFamily y := by
  obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, atomicPredualInclusion_apply_mk,
    predualSumVSharp_eq_subtype_comp_coordSumOperator hμ ξ]
  dsimp only [atomicPredualEquivFree, quotientEqIso]
  change ((hμ.isMetricQuotient.quotientIso (Submodule.Quotient.mk ξ) : LipschitzFree M o) :
    StrongDual ℝ (LipZeroMap M o ℝ)) = _
  rw [ContinuousLinearMap.IsMetricQuotient.quotientIso_apply_mk]

private theorem evalMapJ_bijective_and_isometry {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) :
    Function.Bijective (evalMapJ hμ.isScalarNormingFamily) ∧
      Isometry (evalMapJ hμ.isScalarNormingFamily) := by
  let e : LipZeroMap M o ℝ ≃ₗᵢ[ℝ] StrongDual ℝ (AtomicPredual hμ.isScalarNormingFamily) :=
    (LipschitzFree.dualEquiv M o).symm.trans (strongDualCongr (atomicPredualEquivFree hμ))
  have heq : (evalMapJ hμ.isScalarNormingFamily :
      LipZeroMap M o ℝ → StrongDual ℝ (AtomicPredual hμ.isScalarNormingFamily)) = e := by
    funext g
    ext y
    rw [evalMapJ_apply, ← coe_atomicPredualEquivFree hμ y]
    change _ = (LipschitzFree.dualEquiv M o).symm g (atomicPredualEquivFree hμ y)
    rw [LipschitzFree.dualEquiv_symm_eq_eval]
  rw [heq]
  exact ⟨e.bijective, e.isometry⟩

/-- **Preduality for $c_0$-admissible coordinate families** (`prop:admissible`, part 1): if $\mu$
is a $c_0$-admissible metric quotient coordinate family on $(M, o)$, then the canonical restriction
map $\mathcal{F}(M) \to_{\mathrm{L}}[\mathbb{R}] E_{c_0}(\mu)^*$ is a bijective linear isometry. -/
theorem freeToCoordC0Dual_bijective_and_isometry {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (hadm : IsC0Admissible o μ) :
    Function.Bijective (freeToCoordC0Dual o μ) ∧ Isometry (freeToCoordC0Dual o μ) := by
  let hf := hμ.isScalarNormingFamily
  have hJ := evalMapJ_bijective_and_isometry hμ
  have hsub : coordC0Subspace M o μ = c0Subspace hf := coordC0Subspace_eq_c0Subspace hμ
  have happrox : ∀ f : LipZeroMap M o ℝ, ∃ u : ℕ → c0Subspace hf,
      BddAbove (Set.range fun k ↦ ‖u k‖) ∧
        ∀ n : ℕ, Filter.Tendsto (fun k ↦ coordFunctional o μ n (u k)) Filter.atTop
          (nhds (coordFunctional o μ n f)) := by
    intro f
    obtain ⟨fk, hfk_norm, hfk_lim⟩ := hadm f
    refine ⟨fun k ↦ submoduleEqIso hsub (fk k), ⟨‖f‖, ?_⟩, fun n ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hfk_norm k
    · exact hfk_lim n
  have hΛ := (scalar_c0_criterion_iff hf hJ).mpr happrox
  let eΛ : AtomicPredual hf ≃ₗᵢ[ℝ] StrongDual ℝ (c0Subspace hf) :=
    LinearIsometryEquiv.ofSurjective
      ({ toLinearMap := (restrictionLambda hf).toLinearMap
         norm_map' := (AddMonoidHomClass.isometry_iff_norm (restrictionLambda hf)).mp hΛ.2 } :
        AtomicPredual hf →ₗᵢ[ℝ] StrongDual ℝ (c0Subspace hf))
      hΛ.1.2
  let eTot : LipschitzFree M o ≃ₗᵢ[ℝ] StrongDual ℝ (coordC0Subspace M o μ) :=
    (atomicPredualEquivFree hμ).symm.trans (eΛ.trans (strongDualCongr (submoduleEqIso hsub)))
  have heq : (freeToCoordC0Dual o μ :
      LipschitzFree M o → StrongDual ℝ (coordC0Subspace M o μ)) = eTot := by
    funext η
    ext g
    rw [freeToCoordC0Dual_apply]
    change ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) g.1 =
      restrictionLambda hf ((atomicPredualEquivFree hμ).symm η) (submoduleEqIso hsub g)
    rw [restrictionLambda_apply_apply, ← coe_atomicPredualEquivFree hμ,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq]
  exact ⟨eTot.bijective, eTot.isometry⟩

/-- Canonical linear isometric isomorphism
$\mathcal{F}(M) \simeq_{\mathrm{li}}[\mathbb{R}] E_{c_0}(\mu)^*$ for a $c_0$-admissible metric
quotient coordinate family (`prop:admissible`). -/
def coordC0DualIso {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (hadm : IsC0Admissible o μ) :
    LipschitzFree M o ≃ₗᵢ[ℝ] StrongDual ℝ (coordC0Subspace M o μ) :=
  let h := freeToCoordC0Dual_bijective_and_isometry hμ hadm
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := (freeToCoordC0Dual o μ).toLinearMap
       norm_map' := (AddMonoidHomClass.isometry_iff_norm (freeToCoordC0Dual o μ)).mp h.2 } :
      LipschitzFree M o →ₗᵢ[ℝ] StrongDual ℝ (coordC0Subspace M o μ))
    h.1.2

@[simp]
theorem coordC0DualIso_apply {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (hadm : IsC0Admissible o μ)
    (η : LipschitzFree M o) (g : coordC0Subspace M o μ) :
    coordC0DualIso hμ hadm η g =
      ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (g : LipZeroMap M o ℝ) := by
  dsimp only [coordC0DualIso, freeToCoordC0Dual]
  rfl

/-- Canonical linear isometric isomorphism
$E_{c_0}(\mu)^{**} \simeq_{\mathrm{li}}[\mathbb{R}] \mathrm{Lip}_0(M)$ for a $c_0$-admissible
metric quotient coordinate family (`prop:admissible`, part 2). -/
def coordC0BidualIso {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (hadm : IsC0Admissible o μ) :
    StrongDual ℝ (StrongDual ℝ (coordC0Subspace M o μ)) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ :=
  (strongDualCongr
    (G₁ := LipschitzFree M o) (G₂ := StrongDual ℝ (coordC0Subspace M o μ))
    (coordC0DualIso hμ hadm)).trans (LipschitzFree.dualEquiv M o)

/-- Canonical pairing and inclusion compatibility for `coordC0BidualIso` (`prop:admissible`). -/
theorem coordC0BidualIso_spec {o : M} {μ : ℕ → LipschitzFree M o}
    (hμ : IsMetricQuotientCoordFamily o μ) (hadm : IsC0Admissible o μ) :
    (∀ (Φ : StrongDual ℝ (StrongDual ℝ (coordC0Subspace M o μ))) (η : LipschitzFree M o),
      ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))
        (coordC0BidualIso hμ hadm Φ) = Φ (freeToCoordC0Dual o μ η)) ∧
    (∀ g : coordC0Subspace M o μ,
      coordC0BidualIso hμ hadm
        (NormedSpace.inclusionInDoubleDual ℝ (coordC0Subspace M o μ) g) =
        (g : LipZeroMap M o ℝ)) := by
  refine ⟨fun Φ η ↦ ?_, fun g ↦ ?_⟩
  · rw [← LipschitzFree.dualEquiv_symm_eq_eval]
    change (LipschitzFree.dualEquiv M o).symm
      ((LipschitzFree.dualEquiv M o)
        (strongDualCongr
          (G₁ := LipschitzFree M o) (G₂ := StrongDual ℝ (coordC0Subspace M o μ))
          (coordC0DualIso hμ hadm) Φ)) η = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · ext x
    change LipschitzFree.dualEquiv M o
      (strongDualCongr
        (G₁ := LipschitzFree M o) (G₂ := StrongDual ℝ (coordC0Subspace M o μ))
        (coordC0DualIso hμ hadm)
        (NormedSpace.inclusionInDoubleDual ℝ (coordC0Subspace M o μ) g)) x = g.1 x
    rw [LipschitzFree.dualEquiv_apply]
    rfl

/-- **Compact-support sufficient condition for $c_0$-admissibility** (`cor:compact-admissible`,
part 1): on a proper pointed metric space $(M, o)$, if
$\mathrm{Lip}_{0,c}(M) \le E_{c_0}(\mu)$, then $\mu$ is $c_0$-admissible. -/
theorem isC0Admissible_of_compactSupport_le [ProperSpace M] {o : M} {μ : ℕ → LipschitzFree M o}
    (hle : lipZeroCompactSupport M o ≤ coordC0Subspace M o μ) :
    IsC0Admissible o μ := by
  intro f
  obtain ⟨u, hu_norm, hu_lim⟩ := tendsto_weakStar_lipZeroCompactSupport M o f
  exact ⟨fun k ↦ ⟨(u k : LipZeroMap M o ℝ), hle (u k).2⟩, hu_norm, fun n ↦ hu_lim (μ n)⟩

/-- **Compact-support sufficient condition and biduality** (`cor:compact-admissible`): on a proper
pointed metric space $(M, o)$, any metric quotient coordinate family $\mu$ satisfying
$\mathrm{Lip}_{0,c}(M) \le E_{c_0}(\mu)$ is $c_0$-admissible and induces canonical linear isometric
isomorphisms $\mathcal{F}(M) \simeq_{\mathrm{li}} E_{c_0}(\mu)^*$ and
$E_{c_0}(\mu)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(M)$. -/
theorem compact_support_admissible_and_duality [ProperSpace M] {o : M}
    {μ : ℕ → LipschitzFree M o} (hμ : IsMetricQuotientCoordFamily o μ)
    (hle : lipZeroCompactSupport M o ≤ coordC0Subspace M o μ) :
    IsC0Admissible o μ ∧
      (Function.Bijective (freeToCoordC0Dual o μ) ∧ Isometry (freeToCoordC0Dual o μ)) ∧
      Nonempty (LipschitzFree M o ≃ₗᵢ[ℝ] StrongDual ℝ (coordC0Subspace M o μ)) ∧
      Nonempty
        (StrongDual ℝ (StrongDual ℝ (coordC0Subspace M o μ)) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ) := by
  have hadm := isC0Admissible_of_compactSupport_le hle
  exact ⟨hadm, freeToCoordC0Dual_bijective_and_isometry hμ hadm,
    ⟨coordC0DualIso hμ hadm⟩, ⟨coordC0BidualIso hμ hadm⟩⟩

end AdmissibleDuality

/-! ### 3. Little Lipschitz space $\mathrm{lip}_0(M)$ and Dalet's predual $S(M)$ -/

section DaletPredual

variable {M : Type*} [MetricSpace M]

/-- Supremum of incremental quotients $|f(x) - f(y)| / d(x, y)$ over pairs $x, y \in M$ at scale
$0 < d(x, y) < \delta$. -/
def smallScaleSlopeSup {o : M} (f : LipZeroMap M o ℝ) (δ : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x y : M, 0 < dist x y ∧ dist x y < δ ∧ q = |f x - f y| / dist x y}

/-- Supremum of incremental quotients $|f(x) - f(y)| / d(x, y)$ over distinct pairs $x \neq y$ in
$M$ with $x \notin B(o, r)$ or $y \notin B(o, r)$ (where $B(o, r)$ is the closed ball). -/
def tailSlopeSup (o : M) (f : LipZeroMap M o ℝ) (r : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x y : M, x ≠ y ∧
    (x ∉ Metric.closedBall o r ∨ y ∉ Metric.closedBall o r) ∧
    q = |f x - f y| / dist x y}

private theorem slope_nonneg_and_le_norm {o : M} (f : LipZeroMap M o ℝ) {x y : M}
    (hxy : 0 < dist x y) :
    0 ≤ |f x - f y| / dist x y ∧ |f x - f y| / dist x y ≤ ‖f‖ := by
  refine ⟨div_nonneg (abs_nonneg _) hxy.le, (div_le_iff₀ hxy).mpr ?_⟩
  simpa only [Real.norm_eq_abs] using f.norm_sub_apply_le x y

private theorem smallScaleSlopeSup_nonneg {o : M} (f : LipZeroMap M o ℝ) (δ : ℝ) :
    0 ≤ smallScaleSlopeSup f δ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, y, hpos, -, rfl⟩
  exact (slope_nonneg_and_le_norm f hpos).1

private theorem bddAbove_smallScaleSlopeSet {o : M} (f : LipZeroMap M o ℝ) (δ : ℝ) :
    BddAbove {q : ℝ | ∃ x y : M, 0 < dist x y ∧ dist x y < δ ∧ q = |f x - f y| / dist x y} := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, y, hpos, -, rfl⟩
  exact (slope_nonneg_and_le_norm f hpos).2

private theorem tailSlopeSup_nonneg (o : M) (f : LipZeroMap M o ℝ) (r : ℝ) :
    0 ≤ tailSlopeSup o f r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, y, hne, -, rfl⟩
  exact (slope_nonneg_and_le_norm f (dist_pos.mpr hne)).1

private theorem bddAbove_tailSlopeSet (o : M) (f : LipZeroMap M o ℝ) (r : ℝ) :
    BddAbove {q : ℝ | ∃ x y : M, x ≠ y ∧
      (x ∉ Metric.closedBall o r ∨ y ∉ Metric.closedBall o r) ∧
      q = |f x - f y| / dist x y} := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, y, hne, -, rfl⟩
  exact (slope_nonneg_and_le_norm f (dist_pos.mpr hne)).2

private theorem tendsto_smallScaleSlopeSup_iff {o : M} (f : LipZeroMap M o ℝ) :
    Filter.Tendsto (smallScaleSlopeSup f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : M, 0 < dist x y → dist x y < δ → |f x - f y| / dist x y < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hpos hd ↦ ?_⟩
    have hδ2_pos : 0 < (dist x y + δ) / 2 := by linarith
    have hδ2_lt : dist ((dist x y + δ) / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ2_pos]
      linarith
    have hsup_lt : smallScaleSlopeSup f ((dist x y + δ) / 2) < ε := by
      have hdist := hlt hδ2_pos hδ2_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (smallScaleSlopeSup_nonneg f _)] at hdist
      exact hdist
    refine (le_csSup (bddAbove_smallScaleSlopeSet f _) ?_).trans_lt hsup_lt
    exact ⟨x, y, hpos, by linarith, rfl⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun η hη_mem hη_dist ↦ ?_⟩
    have hη_pos : 0 < η := hη_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hη_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (smallScaleSlopeSup_nonneg f η)]
    have hle : smallScaleSlopeSup f η ≤ ε / 2 := by
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro _ ⟨x, y, hpos, hlt_η, rfl⟩
      exact (hbound x y hpos (hlt_η.trans hη_dist)).le
    linarith

private theorem tendsto_tailSlopeSup_iff (o : M) (f : LipZeroMap M o ℝ) :
    Filter.Tendsto (tailSlopeSup o f) Filter.atTop (nhds 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ x y : M, x ≠ y → (x ∉ Metric.closedBall o r ∨ y ∉ Metric.closedBall o r) →
          |f x - f y| / dist x y < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨r₀, hr₀⟩ := h ε hε
    let r : ℝ := max r₀ 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨r, hr_pos, fun x y hne hout ↦ ?_⟩
    have hsup_lt : tailSlopeSup o f r < ε := by
      have hdist := hr₀ r (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSlopeSup_nonneg o f r)] at hdist
      exact hdist
    refine (le_csSup (bddAbove_tailSlopeSet o f r) ?_).trans_lt hsup_lt
    exact ⟨x, y, hne, hout, rfl⟩
  · intro h ε hε
    obtain ⟨r₀, _, hbound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨r₀, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSlopeSup_nonneg o f r)]
    have hle : tailSlopeSup o f r ≤ ε / 2 := by
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro _ ⟨x, y, hne, hout, rfl⟩
      have hout₀ : x ∉ Metric.closedBall o r₀ ∨ y ∉ Metric.closedBall o r₀ :=
        hout.imp (fun hx hxr₀ ↦ hx (Metric.closedBall_subset_closedBall hr hxr₀))
          (fun hy hyr₀ ↦ hy (Metric.closedBall_subset_closedBall hr hyr₀))
      exact (hbound x y hne hout₀).le
    linarith

end DaletPredual

section DaletSubmodules

/-- The *little Lipschitz* submodule $\mathrm{lip}_0(M) \le \mathrm{Lip}_0(M)$ of pointed Lipschitz
functions whose small-scale incremental quotients tend uniformly to $0$ as $\delta \to 0^+$. -/
def littleLipZero (M : Type*) [MetricSpace M] (o : M) :
    Submodule ℝ (LipZeroMap M o ℝ) where
  carrier := {f : LipZeroMap M o ℝ |
    Filter.Tendsto (smallScaleSlopeSup f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)}
  zero_mem' := by
    change Filter.Tendsto (smallScaleSlopeSup 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    rw [tendsto_smallScaleSlopeSup_iff]
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simpa using hε⟩
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [tendsto_smallScaleSlopeSup_iff] at hf hg ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hfδ⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hgδ⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hpos hlt ↦ ?_⟩
    have htri : |(f + g) x - (f + g) y| / dist x y ≤
        |f x - f y| / dist x y + |g x - g y| / dist x y := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have hid : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
        simp only [LipZeroMap.add_apply]; ring
      rw [hid]
      exact abs_add_le _ _
    linarith [hfδ x y hpos (hlt.trans_le (min_le_left _ _)),
      hgδ x y hpos (hlt.trans_le (min_le_right _ _))]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [tendsto_smallScaleSlopeSup_iff] at hf ⊢
    intro ε hε
    by_cases hc : c = 0
    · subst hc
      exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simpa using hε⟩
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hfδ⟩ := hf (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun x y hpos hlt ↦ ?_⟩
      have hid : |(c • f) x - (c • f) y| / dist x y = |c| * (|f x - f y| / dist x y) := by
        simp only [LipZeroMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_div_assoc]
      rw [hid]
      calc |c| * (|f x - f y| / dist x y)
          < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hfδ x y hpos hlt) hc_pos
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Definitional carrier of `littleLipZero M o`. -/
theorem littleLipZero_def (M : Type*) [MetricSpace M] (o : M) :
    (littleLipZero M o : Set (LipZeroMap M o ℝ)) =
      {f : LipZeroMap M o ℝ |
        Filter.Tendsto (smallScaleSlopeSup f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)} := by
  dsimp only [littleLipZero]
  rfl

@[simp]
theorem mem_littleLipZero_iff {M : Type*} [MetricSpace M] {o : M} {f : LipZeroMap M o ℝ} :
    f ∈ littleLipZero M o ↔
      Filter.Tendsto (smallScaleSlopeSup f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only [littleLipZero]
  rfl

/-- Explicit $\varepsilon$-$\delta$ characterization of membership in `littleLipZero M o`. -/
theorem mem_littleLipZero_iff_forall {M : Type*} [MetricSpace M] {o : M} {f : LipZeroMap M o ℝ} :
    f ∈ littleLipZero M o ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : M, 0 < dist x y → dist x y < δ → |f x - f y| / dist x y < ε :=
  tendsto_smallScaleSlopeSup_iff f

/-- Dalet's predual submodule
$S(M) = \{f \in \mathrm{lip}_0(M) : \lim_{r \to \infty} \sup_{x \text{ or } y \notin B(o, r),\;
x \neq y} |f(x) - f(y)| / d(x, y) = 0\}$ inside `LipZeroMap M o ℝ`. -/
def daletPredual (M : Type*) [MetricSpace M] (o : M) :
    Submodule ℝ (LipZeroMap M o ℝ) where
  carrier := {f : LipZeroMap M o ℝ |
    f ∈ littleLipZero M o ∧ Filter.Tendsto (tailSlopeSup o f) Filter.atTop (nhds 0)}
  zero_mem' := by
    refine ⟨(littleLipZero M o).zero_mem, ?_⟩
    rw [tendsto_tailSlopeSup_iff]
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simpa using hε⟩
  add_mem' {f g} hf hg := by
    refine ⟨(littleLipZero M o).add_mem hf.1 hg.1, ?_⟩
    rw [tendsto_tailSlopeSup_iff]
    have hf2 := (tendsto_tailSlopeSup_iff o f).mp hf.2
    have hg2 := (tendsto_tailSlopeSup_iff o g).mp hg.2
    intro ε hε
    obtain ⟨r₁, hr₁, hfr⟩ := hf2 (ε / 2) (half_pos hε)
    obtain ⟨r₂, hr₂, hgr⟩ := hg2 (ε / 2) (half_pos hε)
    refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁, fun x y hne hout ↦ ?_⟩
    have hout₁ : x ∉ Metric.closedBall o r₁ ∨ y ∉ Metric.closedBall o r₁ :=
      hout.imp (fun hx hxr ↦ hx (Metric.closedBall_subset_closedBall (le_max_left _ _) hxr))
        (fun hy hyr ↦ hy (Metric.closedBall_subset_closedBall (le_max_left _ _) hyr))
    have hout₂ : x ∉ Metric.closedBall o r₂ ∨ y ∉ Metric.closedBall o r₂ :=
      hout.imp (fun hx hxr ↦ hx (Metric.closedBall_subset_closedBall (le_max_right _ _) hxr))
        (fun hy hyr ↦ hy (Metric.closedBall_subset_closedBall (le_max_right _ _) hyr))
    have hpos : 0 < dist x y := dist_pos.mpr hne
    have htri : |(f + g) x - (f + g) y| / dist x y ≤
        |f x - f y| / dist x y + |g x - g y| / dist x y := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have hid : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
        simp only [LipZeroMap.add_apply]; ring
      rw [hid]
      exact abs_add_le _ _
    linarith [hfr x y hne hout₁, hgr x y hne hout₂]
  smul_mem' c {f} hf := by
    refine ⟨(littleLipZero M o).smul_mem c hf.1, ?_⟩
    rw [tendsto_tailSlopeSup_iff]
    have hf2 := (tendsto_tailSlopeSup_iff o f).mp hf.2
    intro ε hε
    by_cases hc : c = 0
    · subst hc
      exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simpa using hε⟩
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨r, hr, hfr⟩ := hf2 (ε / |c|) (div_pos hε hc_pos)
      refine ⟨r, hr, fun x y hne hout ↦ ?_⟩
      have hid : |(c • f) x - (c • f) y| / dist x y = |c| * (|f x - f y| / dist x y) := by
        simp only [LipZeroMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_div_assoc]
      rw [hid]
      calc |c| * (|f x - f y| / dist x y)
          < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hfr x y hne hout) hc_pos
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Definitional carrier of `daletPredual M o`. -/
theorem daletPredual_def (M : Type*) [MetricSpace M] (o : M) :
    (daletPredual M o : Set (LipZeroMap M o ℝ)) =
      {f : LipZeroMap M o ℝ |
        f ∈ littleLipZero M o ∧ Filter.Tendsto (tailSlopeSup o f) Filter.atTop (nhds 0)} := by
  dsimp only [daletPredual]
  rfl

@[simp]
theorem mem_daletPredual_iff {M : Type*} [MetricSpace M] {o : M} {f : LipZeroMap M o ℝ} :
    f ∈ daletPredual M o ↔
      f ∈ littleLipZero M o ∧ Filter.Tendsto (tailSlopeSup o f) Filter.atTop (nhds 0) := by
  dsimp only [daletPredual]
  rfl

/-- Explicit $\varepsilon$-$\delta$ and $\varepsilon$-$r$ characterization of membership in
`daletPredual M o`. -/
theorem mem_daletPredual_iff_forall {M : Type*} [MetricSpace M] {o : M} {f : LipZeroMap M o ℝ} :
    f ∈ daletPredual M o ↔
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : M, 0 < dist x y → dist x y < δ → |f x - f y| / dist x y < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ x y : M, x ≠ y → (x ∉ Metric.closedBall o r ∨ y ∉ Metric.closedBall o r) →
          |f x - f y| / dist x y < ε) := by
  rw [mem_daletPredual_iff, mem_littleLipZero_iff_forall, tendsto_tailSlopeSup_iff]

/-- `daletPredual M o` is contained in `littleLipZero M o`. -/
theorem daletPredual_le_littleLipZero (M : Type*) [MetricSpace M] (o : M) :
    daletPredual M o ≤ littleLipZero M o := fun _ hf ↦ hf.1

/-- When $M$ is bounded, the vanishing-at-infinity condition in `daletPredual M o` is vacuous, so
$S(M) = \mathrm{lip}_0(M)$. -/
theorem daletPredual_eq_littleLipZero_of_isBounded {M : Type*} [MetricSpace M] (o : M)
    (hbdd : Bornology.IsBounded (Set.univ : Set M)) :
    daletPredual M o = littleLipZero M o := by
  ext f
  rw [mem_daletPredual_iff, and_iff_left_iff_imp]
  intro _
  rw [tendsto_tailSlopeSup_iff]
  intro ε _
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall o
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y _ hout ↦ ?_⟩
  have hsub : (Set.univ : Set M) ⊆ Metric.closedBall o (max R 1) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  rcases hout with hx | hy
  · exact False.elim (hx (hsub (Set.mem_univ x)))
  · exact False.elim (hy (hsub (Set.mem_univ y)))

/-- `littleLipZero M o` is norm-closed in `LipZeroMap M o ℝ`. -/
theorem isClosed_littleLipZero (M : Type*) [MetricSpace M] (o : M) :
    IsClosed (littleLipZero M o : Set (LipZeroMap M o ℝ)) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  rw [SetLike.mem_coe, mem_littleLipZero_iff_forall]
  intro ε hε
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, mem_littleLipZero_iff_forall] at hg_mem
  obtain ⟨δ, hδ, hgδ⟩ := hg_mem (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x y hpos hlt ↦ ?_⟩
  rw [dist_eq_norm] at hfg
  have hdiff : |(f - g) x - (f - g) y| / dist x y ≤ ‖f - g‖ :=
    (slope_nonneg_and_le_norm (f - g) hpos).2
  have htri : |f x - f y| / dist x y ≤
      |(f - g) x - (f - g) y| / dist x y + |g x - g y| / dist x y := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hid : f x - f y = ((f - g) x - (f - g) y) + (g x - g y) := by
      simp only [LipZeroMap.sub_apply]; ring
    rw [hid]
    exact abs_add_le _ _
  linarith [hgδ x y hpos hlt]

/-- `daletPredual M o` is norm-closed in `LipZeroMap M o ℝ`. -/
theorem isClosed_daletPredual (M : Type*) [MetricSpace M] (o : M) :
    IsClosed (daletPredual M o : Set (LipZeroMap M o ℝ)) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  have hf_little : f ∈ littleLipZero M o := by
    rw [← SetLike.mem_coe]
    exact (isClosed_littleLipZero M o).closure_subset
      (closure_mono (daletPredual_le_littleLipZero M o) hf)
  rw [SetLike.mem_coe, mem_daletPredual_iff]
  refine ⟨hf_little, (tendsto_tailSlopeSup_iff o f).mpr fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hgr⟩ := (tendsto_tailSlopeSup_iff o g).mp hg_mem.2 (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun x y hne hout ↦ ?_⟩
  rw [dist_eq_norm] at hfg
  have hpos : 0 < dist x y := dist_pos.mpr hne
  have hdiff : |(f - g) x - (f - g) y| / dist x y ≤ ‖f - g‖ :=
    (slope_nonneg_and_le_norm (f - g) hpos).2
  have htri : |f x - f y| / dist x y ≤
      |(f - g) x - (f - g) y| / dist x y + |g x - g y| / dist x y := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hid : f x - f y = ((f - g) x - (f - g) y) + (g x - g y) := by
      simp only [LipZeroMap.sub_apply]; ring
    rw [hid]
    exact abs_add_le _ _
  linarith [hgr x y hne hout]

end DaletSubmodules

end Papers.arxiv_2606_22577
