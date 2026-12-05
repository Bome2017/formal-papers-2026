module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishan Shao, Liang Tian, Georgiy
   Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen,
   Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen, "The Functional Structure of Post-Compression
   Recovery in Low-Rank LLMs", arXiv:2610.05504 (v1), https://arxiv.org/abs/2610.05504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05504.FixedCoordinate
public import Papers.arxiv_2610_05504.RecoveryPressure
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Finite-Budget Recoverability, Rank Invariance, and Pressure Reorganization

This module formalizes finite-budget recoverability, Spearman rank invariance under dense-reference
subtraction, proportional scaling invariance vs. selective module reorganization, forward-only
characterization shares, and nonlocal pressure redistribution in multi-layer gated residual
networks under standard Lean axioms:

1. **Finite-budget recoverability (`Papers.«arxiv-2610.05504».remainingLossGap`,
   `Papers.«arxiv-2610.05504».recoveryResponse`,
   `Papers.«arxiv-2610.05504».recoveryTrajectory`)**: remaining signed loss gap
   $D_t = \mathcal{L}_{\mathrm{val}}(c_t) - \mathcal{L}_{\mathrm{val}}(d_0)$, recovery response
   $H_t = D_0 - D_t = \mathcal{L}_{\mathrm{val}}(c_0) - \mathcal{L}_{\mathrm{val}}(c_t)$,
   trajectory $\mathcal{H}_T(c_0; \mathcal{I}) = \{H_t\}_{t=0}^T$, and pairwise comparative margin
   shift and rank reversal.
2. **Spearman rank invariance under dense subtraction (`Papers.«arxiv-2610.05504».empiricalRank`,
   `Papers.«arxiv-2610.05504».spearmanRankCorr`,
   `Papers.«arxiv-2610.05504».spearmanRankCorr_remainingLossGap_eq`)**: 1-based midranks, Pearson
   correlation of midranks under `MeasureTheory.Measure.uniformOfFinset`, strict-monotone
   invariance, and $\rho(P_0, D_0) = \rho(P_0, L_0)$ for
   $D_0 = L_0 - \mathcal{L}_{\mathrm{val}}(d_0)$.
3. **Module reorganization and multi-layer nonlocal response
   (`Papers.«arxiv-2610.05504».normalizedShare`,
   `Papers.«arxiv-2610.05504».modulePressureShare_eq_of_proportional`,
   `Papers.«arxiv-2610.05504».share_gt_of_attenuation_ratio`,
   `Papers.«arxiv-2610.05504».forwardShare`,
   `Papers.«arxiv-2610.05504».twoLayerGatedResidual`)**: proportional scaling invariance, relative
   share growth under global absolute attenuation, forward-only normalized module profiles, and
   nonlocal pressure change at a frozen module under single-site `fixedCoordinateOp` adaptation.

## Main declarations

- `Papers.«arxiv-2610.05504».remainingLossGap`, `Papers.«arxiv-2610.05504».recoveryResponse`,
  `Papers.«arxiv-2610.05504».recoveryTrajectory`,
  `Papers.«arxiv-2610.05504».comparative_margin_shift`,
  `Papers.«arxiv-2610.05504».endpoint_order_reversal_iff`.
- `Papers.«arxiv-2610.05504».empiricalRank`, `Papers.«arxiv-2610.05504».spearmanRankCorr`,
  `Papers.«arxiv-2610.05504».spearmanRankCorr_remainingLossGap_eq`.
- `Papers.«arxiv-2610.05504».normalizedShare`,
  `Papers.«arxiv-2610.05504».modulePressureShare_eq_normalizedShare`,
  `Papers.«arxiv-2610.05504».modulePressureShare_eq_of_proportional`,
  `Papers.«arxiv-2610.05504».share_gt_of_attenuation_ratio`,
  `Papers.«arxiv-2610.05504».exists_share_increase_under_global_attenuation`,
  `Papers.«arxiv-2610.05504».forwardShare`.
- `Papers.«arxiv-2610.05504».twoLayerGatedResidual`,
  `Papers.«arxiv-2610.05504».exists_nonlocal_pressure_change_under_local_fixedCoordinateOp`.

## Source correspondence

- Section 3.1 & `\label{def:finite_budget_recovery}` (`arXiv:2610.05504v1`,
  `text/methodology.tex:229-234, 297-314`): `remainingLossGap`, `recoveryResponse`,
  `recoveryTrajectory`, `recoveryResponse_eq_loss_sub`, `comparative_margin_shift`,
  `endpoint_order_reversal_iff`.
- `\label{app:pressure_loss_relation}` (`arXiv:2610.05504v1`,
  `text/appendix_experiment.tex:64-73`): `empiricalRank`, `spearmanRankCorr`,
  `spearmanRankCorr_remainingLossGap_eq`.
- Section 5 (`arXiv:2610.05504v1`, `text/recovery_dynamics.tex:421-451`,
  `text/appendix_experiment.tex:330-340`): `normalizedShare`,
  `normalizedShare_eq_of_proportional_of_pos`, `modulePressureShare_eq_of_proportional`,
  `share_gt_of_attenuation_ratio`, `exists_share_increase_under_global_attenuation`,
  `twoLayerGatedResidual`, `exists_nonlocal_pressure_change_under_local_fixedCoordinateOp`.
- `\label{app:forward_backward_alignment}` (`arXiv:2610.05504v1`,
  `text/appendix_experiment.tex:254-268`): `forwardShare`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05504

/-! ### Finite-Budget Recoverability and Comparative Margin Shifts -/

section Recoverability

/-- Remaining signed loss gap
$D_t = \mathcal{L}_{\mathrm{val}}(c_t) - \mathcal{L}_{\mathrm{val}}(d_0)$ relative to a fixed
dense reference loss `Ld`. -/
def remainingLossGap (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) : ℝ :=
  L t - Ld

lemma remainingLossGap_def (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) :
    remainingLossGap L Ld t = L t - Ld := by rfl

/-- Recovery response $H_t = D_0 - D_t$ at step `t` relative to dense reference loss `Ld`. -/
def recoveryResponse (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) : ℝ :=
  remainingLossGap L Ld 0 - remainingLossGap L Ld t

lemma recoveryResponse_def (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) :
    recoveryResponse L Ld t = remainingLossGap L Ld 0 - remainingLossGap L Ld t := by rfl

/-- Finite-budget recovery trajectory $\mathcal{H}_T(c_0; \mathcal{I}) = \{H_t\}_{t=0}^T$. -/
def recoveryTrajectory (L : ℕ → ℝ) (Ld : ℝ) (T : ℕ) : Fin (T + 1) → ℝ :=
  fun t ↦ recoveryResponse L Ld t.val

lemma recoveryTrajectory_def (L : ℕ → ℝ) (Ld : ℝ) (T : ℕ) :
    recoveryTrajectory L Ld T = fun t ↦ recoveryResponse L Ld t.val := by rfl

@[simp, grind =]
lemma recoveryTrajectory_apply (L : ℕ → ℝ) (Ld : ℝ) (T : ℕ) (t : Fin (T + 1)) :
    recoveryTrajectory L Ld T t = recoveryResponse L Ld t.val := by rfl

/-- Cancellation of the fixed dense reference loss:
$H_t = D_0 - D_t = \mathcal{L}_{\mathrm{val}}(c_0) - \mathcal{L}_{\mathrm{val}}(c_t)$. -/
theorem recoveryResponse_eq_loss_sub (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) :
    recoveryResponse L Ld t = L 0 - L t := by
  simp [recoveryResponse_def, remainingLossGap_def]

@[simp, grind =]
lemma recoveryResponse_zero (L : ℕ → ℝ) (Ld : ℝ) :
    recoveryResponse L Ld 0 = 0 := by
  simp [recoveryResponse_def]

/-- Conservation identity $H_t + D_t = D_0$ relating recovery response and remaining gap. -/
theorem recoveryResponse_add_remainingLossGap (L : ℕ → ℝ) (Ld : ℝ) (t : ℕ) :
    recoveryResponse L Ld t + remainingLossGap L Ld t = remainingLossGap L Ld 0 := by
  rw [recoveryResponse_def, sub_add_cancel]

/-- Pairwise endpoint-to-recovered loss-margin shift equals the difference in recovery responses:
$(L'_0 - L_0) - (L'_T - L_T) = H'_T - H_T$. -/
theorem comparative_margin_shift (L L' : ℕ → ℝ) (Ld : ℝ) (T : ℕ) :
    (L' 0 - L 0) - (L' T - L T) = recoveryResponse L' Ld T - recoveryResponse L Ld T := by
  rw [recoveryResponse_eq_loss_sub, recoveryResponse_eq_loss_sub]
  ring

/-- Endpoint loss ordering strictly reverses after recovery ($L_0 < L'_0$ yet $L'_T < L_T$) if and
only if $L_0 < L'_0$ and the recovery-response advantage $H'_T - H_T$ strictly exceeds the initial
endpoint margin $L'_0 - L_0$. -/
theorem endpoint_order_reversal_iff (L L' : ℕ → ℝ) (Ld : ℝ) (T : ℕ) :
    (L 0 < L' 0 ∧ L' T < L T) ↔
      (L 0 < L' 0 ∧ L' 0 - L 0 < recoveryResponse L' Ld T - recoveryResponse L Ld T) := by
  rw [← comparative_margin_shift L L' Ld T]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

end Recoverability

/-! ### Empirical Spearman Rank Correlation and Dense-Reference Invariance -/

section SpearmanRank

/-- Standard 1-based empirical midrank of `x i` among `{x j | j : ι}`:
$1 + |\{j \mid x_j < x_i\}| + \frac{|\{j \mid x_j = x_i\}| - 1}{2}$. -/
noncomputable def empiricalRank {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  1 + ((Finset.univ.filter fun j ↦ x j < x i).card : ℝ) +
    (((Finset.univ.filter fun j ↦ x j = x i).card : ℝ) - 1) / 2

lemma empiricalRank_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    empiricalRank x i =
      1 + ((Finset.univ.filter fun j ↦ x j < x i).card : ℝ) +
        (((Finset.univ.filter fun j ↦ x j = x i).card : ℝ) - 1) / 2 := by rfl

/-- Strictly monotone transformations preserve empirical midranks identically. -/
theorem empiricalRank_comp_strictMono {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} (hf : StrictMono f) (x : ι → ℝ) :
    empiricalRank (f ∘ x) = empiricalRank x := by
  ext i
  simp only [empiricalRank_def, Function.comp_apply, hf.lt_iff_lt, hf.injective.eq_iff]

/-- Finite-sample Spearman rank correlation $\rho(x, y)$, defined as the Pearson correlation of
the empirical midrank vectors under `MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
noncomputable def spearmanRankCorr {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  @ProbabilityTheory.pearsonCorr ι ⊤ (empiricalRank x) (empiricalRank y)
    (@MeasureTheory.Measure.uniformOfFinset ι ⊤ Finset.univ)

lemma spearmanRankCorr_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    spearmanRankCorr x y =
      @ProbabilityTheory.pearsonCorr ι ⊤ (empiricalRank x) (empiricalRank y)
        (@MeasureTheory.Measure.uniformOfFinset ι ⊤ Finset.univ) := by rfl

private lemma memLp_two_of_top {ι : Type*} [Fintype ι] [Nonempty ι] [m : MeasurableSpace ι]
    (hm : m = ⊤) (f : ι → ℝ) :
    MeasureTheory.MemLp f 2 (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset ι)) := by
  have hf_meas : Measurable f := fun _ _ ↦ by rw [hm]; trivial
  exact MeasureTheory.MemLp.of_bound hf_meas.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖f k‖)
    (Filter.Eventually.of_forall fun i ↦ Finset.le_sup' (fun k ↦ ‖f k‖) (Finset.mem_univ i))

private lemma abs_pearsonCorr_top_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    [m : MeasurableSpace ι] (hm : m = ⊤) (f g : ι → ℝ) :
    |ProbabilityTheory.pearsonCorr f g
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset ι))| ≤ 1 :=
  ProbabilityTheory.abs_pearsonCorr_le_one (memLp_two_of_top hm f) (memLp_two_of_top hm g)

private lemma pearsonCorr_top_self {ι : Type*} [Fintype ι] [Nonempty ι] [m : MeasurableSpace ι]
    (hm : m = ⊤) (f : ι → ℝ) {i j : ι} (hij : f i ≠ f j) :
    ProbabilityTheory.pearsonCorr f f
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset ι)) = 1 := by
  have hf := memLp_two_of_top hm f
  have hsing : MeasurableSingletonClass ι := ⟨fun _ ↦ by rw [hm]; trivial⟩
  set μ := MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset ι)
  have hvar_pos : 0 < ProbabilityTheory.variance f μ := by
    refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) (fun hzero ↦ ?_)
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hf hzero.symm
    set c := ∫ x, f x ∂μ
    have hpt : ∀ k : ι, f k = c := by
      intro k
      by_contra hk
      have hsub : ({k} : Set ι) ⊆ {x | f x ≠ c} := fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hk
      have hzero_meas : μ {k} = 0 :=
        nonpos_iff_eq_zero.mp
          ((MeasureTheory.measure_mono hsub).trans (le_of_eq (MeasureTheory.ae_iff.mp hae)))
      rw [MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ k)]
        at hzero_meas
      exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hzero_meas
    exact hij ((hpt i).trans (hpt j).symm)
  exact ProbabilityTheory.pearsonCorr_self hf hvar_pos

/-- Spearman rank correlation lies in `[-1, 1]`. -/
theorem abs_spearmanRankCorr_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    |spearmanRankCorr x y| ≤ 1 := by
  rw [spearmanRankCorr_def]
  exact @abs_pearsonCorr_top_le_one ι _ _ ⊤ rfl (empiricalRank x) (empiricalRank y)

/-- Symmetry of Spearman rank correlation. -/
theorem spearmanRankCorr_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    spearmanRankCorr x y = spearmanRankCorr y x := by
  rw [spearmanRankCorr_def, spearmanRankCorr_def]
  exact @ProbabilityTheory.pearsonCorr_comm ι ⊤ (empiricalRank x) (empiricalRank y)
    (@MeasureTheory.Measure.uniformOfFinset ι ⊤ Finset.univ)

/-- Invariance of Spearman rank correlation under strictly monotone transformations. -/
theorem spearmanRankCorr_comp_strictMono {ι : Type*} [Fintype ι]
    {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) (x y : ι → ℝ) :
    spearmanRankCorr (f ∘ x) (g ∘ y) = spearmanRankCorr x y := by
  rw [spearmanRankCorr_def, spearmanRankCorr_def, empiricalRank_comp_strictMono hf,
    empiricalRank_comp_strictMono hg]

/-- Strict monotonicity of empirical midranks: `x i < x j` implies
`empiricalRank x i + 1 ≤ empiricalRank x j`. -/
theorem empiricalRank_lt_of_lt {ι : Type*} [Fintype ι]
    (x : ι → ℝ) {i j : ι} (hij : x i < x j) :
    empiricalRank x i + 1 ≤ empiricalRank x j := by
  classical
  let A := Finset.univ.filter fun k ↦ x k < x i
  let B := Finset.univ.filter fun k ↦ x k = x i
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    rw [Finset.mem_filter] at hkA hkB
    linarith
  have hsub : A ∪ B ⊆ Finset.univ.filter fun k ↦ x k < x j := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
    rw [Finset.mem_filter]
    rcases hk with ⟨_, hlt⟩ | ⟨_, heq⟩
    · exact ⟨Finset.mem_univ k, hlt.trans hij⟩
    · exact ⟨Finset.mem_univ k, heq ▸ hij⟩
  have hcard_lt : A.card + B.card ≤ (Finset.univ.filter fun k ↦ x k < x j).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hiB : 1 ≤ B.card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hjD : 1 ≤ (Finset.univ.filter fun k ↦ x k = x j).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  have hcard_lt' : (A.card : ℝ) + (B.card : ℝ) ≤
      ((Finset.univ.filter fun k ↦ x k < x j).card : ℝ) := by exact_mod_cast hcard_lt
  have hiB' : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hiB
  have hjD' : (1 : ℝ) ≤ ((Finset.univ.filter fun k ↦ x k = x j).card : ℝ) := by
    exact_mod_cast hjD
  rw [empiricalRank_def, empiricalRank_def]
  change 1 + (A.card : ℝ) + ((B.card : ℝ) - 1) / 2 + 1 ≤ _
  linarith

/-- A vector with at least two distinct entries has Spearman rank correlation `1` with itself. -/
theorem spearmanRankCorr_self {ι : Type*} [Fintype ι]
    (x : ι → ℝ) {i j : ι} (hij : x i ≠ x j) :
    spearmanRankCorr x x = 1 := by
  have hne : Nonempty ι := ⟨i⟩
  have hrank_ne : empiricalRank x i ≠ empiricalRank x j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [empiricalRank_lt_of_lt x hlt]
    · linarith [empiricalRank_lt_of_lt x hgt]
  rw [spearmanRankCorr_def]
  exact @pearsonCorr_top_self ι _ hne ⊤ rfl (empiricalRank x) i j hrank_ne

/-- Two order-equivalent non-constant vectors have Spearman rank correlation `1`. -/
theorem spearmanRankCorr_eq_one_of_orderEquiv {ι : Type*} [Fintype ι]
    {x y : ι → ℝ} {i j : ι} (hij : x i ≠ x j)
    (hord : ∀ a b : ι, x a < x b ↔ y a < y b) :
    spearmanRankCorr x y = 1 := by
  have heq_iff : ∀ a b : ι, x a = x b ↔ y a = y b := by
    intro a b
    simp only [eq_iff_le_not_lt, ← not_lt, hord a b, hord b a]
  have hrank : empiricalRank y = empiricalRank x := by
    ext k
    simp only [empiricalRank_def, hord _ k, heq_iff _ k]
  rw [spearmanRankCorr_def, hrank, ← spearmanRankCorr_def]
  exact spearmanRankCorr_self x hij

/-- Within each backbone and validation set where the dense-reference loss `Ld` is fixed,
subtracting `Ld` preserves Spearman rank correlation: $\rho(P_0, D_0) = \rho(P_0, L_0)$ for
$D_0 = L_0 - \mathcal{L}_{\mathrm{val}}(d_0)$. -/
theorem spearmanRankCorr_remainingLossGap_eq {ι : Type*} [Fintype ι]
    (P₀ L₀ : ι → ℝ) (Ld : ℝ) :
    spearmanRankCorr P₀ (fun m ↦ L₀ m - Ld) = spearmanRankCorr P₀ L₀ :=
  spearmanRankCorr_comp_strictMono strictMono_id (fun _ _ h ↦ sub_lt_sub_right h Ld) P₀ L₀

end SpearmanRank

/-! ### Normalized Shares, Proportional Scaling, Forward Profiles, and Multi-Layer Dynamics -/

section ModuleReorganization

/-- Normalized module share $q_m = E_m / \sum_{j \in \mathcal{M}} E_j$ for nonnegative module
energies $E_m \ge 0$ with positive total energy $\sum_{j \in \mathcal{M}} E_j > 0$. -/
noncomputable def normalizedShare {M : Type*} [Fintype M] (E : M → ℝ) (m : M) : ℝ :=
  E m / ∑ j : M, E j

lemma normalizedShare_def {M : Type*} [Fintype M] (E : M → ℝ) (m : M) :
    normalizedShare E m = E m / ∑ j : M, E j := by rfl

/-- `modulePressureShare p` coincides with `normalizedShare (modulePressureEnergy p)`. -/
theorem modulePressureShare_eq_normalizedShare {M : Type*} [Fintype M] {d : M → ℕ}
    (p : EuclideanSpace ℝ (Σ m : M, Fin (d m))) (m : M) :
    modulePressureShare p m = normalizedShare (modulePressureEnergy p) m := by
  rw [modulePressureShare_def, normalizedShare_def,
    pressureMagnitude_sq_eq_sum_modulePressureEnergy]

/-- Nonnegativity of `normalizedShare E m` when energies are nonnegative and total energy is
positive. -/
theorem normalizedShare_nonneg {M : Type*} [Fintype M]
    {E : M → ℝ} (hE : ∀ m : M, 0 ≤ E m) (hsum : 0 < ∑ j : M, E j) (m : M) :
    0 ≤ normalizedShare E m := by
  rw [normalizedShare_def]
  exact div_nonneg (hE m) hsum.le

/-- Upper bound `normalizedShare E m ≤ 1` for nonnegative energies with positive total energy. -/
theorem normalizedShare_le_one {M : Type*} [Fintype M]
    {E : M → ℝ} (hE : ∀ m : M, 0 ≤ E m) (hsum : 0 < ∑ j : M, E j) (m : M) :
    normalizedShare E m ≤ 1 := by
  rw [normalizedShare_def]
  exact (div_le_one hsum).mpr (Finset.single_le_sum (fun j _ ↦ hE j) (Finset.mem_univ m))

/-- Normalized module shares sum to `1` whenever total energy is strictly positive. -/
theorem sum_normalizedShare_eq_one {M : Type*} [Fintype M]
    {E : M → ℝ} (hsum : 0 < ∑ j : M, E j) :
    ∑ m : M, normalizedShare E m = 1 := by
  simp only [normalizedShare_def, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- **Proportional Scaling Invariance**: If recovery scales all module energies by a common factor
$\alpha_t$ ($E_{m,t} = \alpha_t E_{m,0}$ for all $m \in \mathcal{M}$) and total energy remains
positive, then $\alpha_t > 0$, initial total energy is positive, and $q_{m,t} = q_{m,0}$. -/
theorem normalizedShare_eq_of_proportional_of_pos {M : Type*} [Fintype M]
    {E₀ Et : M → ℝ} {α : ℝ}
    (hE₀ : ∀ m : M, 0 ≤ E₀ m)
    (hprop : ∀ m : M, Et m = α * E₀ m)
    (hpos : 0 < ∑ m : M, Et m) :
    0 < α ∧ 0 < ∑ m : M, E₀ m ∧ ∀ m : M, normalizedShare Et m = normalizedShare E₀ m := by
  have hsum_eq : ∑ m : M, Et m = α * ∑ m : M, E₀ m := by
    simp_rw [hprop, ← Finset.mul_sum]
  have hE₀_nonneg : 0 ≤ ∑ m : M, E₀ m := Finset.sum_nonneg fun m _ ↦ hE₀ m
  have hE₀_ne : ∑ m : M, E₀ m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsum_eq
    exact hpos.ne' hsum_eq
  have hE₀_pos : 0 < ∑ m : M, E₀ m := lt_of_le_of_ne hE₀_nonneg (Ne.symm hE₀_ne)
  have hα_pos : 0 < α := by
    rw [hsum_eq] at hpos
    exact pos_of_mul_pos_left hpos hE₀_nonneg
  refine ⟨hα_pos, hE₀_pos, fun m ↦ ?_⟩
  rw [normalizedShare_def, normalizedShare_def, hprop m, hsum_eq,
    mul_div_mul_left _ _ hα_pos.ne']

/-- Specialization of proportional scaling invariance to backward recovery-pressure vectors: if
$\|p_{m,t}\|_2^2 = \alpha_t \|p_{m,0}\|_2^2$ for every module and $P_t > 0$, then $P_0 > 0$ and
$q_{m,t} = q_{m,0}$ for every module $m$. -/
theorem modulePressureShare_eq_of_proportional {M : Type*} [Fintype M] {d : M → ℕ}
    {p₀ pt : EuclideanSpace ℝ (Σ m : M, Fin (d m))} {α : ℝ}
    (hprop : ∀ m : M, modulePressureEnergy pt m = α * modulePressureEnergy p₀ m)
    (hpt : 0 < pressureMagnitude pt) (m : M) :
    modulePressureShare pt m = modulePressureShare p₀ m := by
  have hpos : 0 < ∑ j : M, modulePressureEnergy pt j := by
    rw [← pressureMagnitude_sq_eq_sum_modulePressureEnergy]
    exact sq_pos_of_pos hpt
  rw [modulePressureShare_eq_normalizedShare, modulePressureShare_eq_normalizedShare]
  exact (normalizedShare_eq_of_proportional_of_pos
    (modulePressureEnergy_nonneg p₀) hprop hpos).2.2 m

/-- **Relative Share Growth Under Absolute Attenuation**: When module $m$ attenuates more slowly
than the network total ($E_{m,t} / E_{m,0} > (\sum_j E_{j,t}) / (\sum_j E_{j,0})$), its normalized
share strictly increases ($q_{m,t} > q_{m,0}$). -/
theorem share_gt_of_attenuation_ratio {M : Type*} [Fintype M]
    {E₀ Et : M → ℝ} {m : M}
    (hE₀m : 0 < E₀ m)
    (hE₀sum : 0 < ∑ j : M, E₀ j)
    (hEtsum : 0 < ∑ j : M, Et j)
    (hratio : (∑ j : M, Et j) / (∑ j : M, E₀ j) < Et m / E₀ m) :
    normalizedShare E₀ m < normalizedShare Et m := by
  rw [normalizedShare_def, normalizedShare_def, div_lt_div_iff₀ hE₀sum hEtsum]
  rw [div_lt_div_iff₀ hE₀sum hE₀m] at hratio
  linarith

/-- Witness demonstrating that every module's absolute pressure energy can strictly decrease
($0 < E_{m,t} < E_{m,0}$ for all $m$) while a module's relative pressure share strictly increases
($q_{0,t} > q_{0,0}$). -/
theorem exists_share_increase_under_global_attenuation :
    ∃ E₀ Et : Fin 2 → ℝ,
      (∀ m : Fin 2, 0 < Et m ∧ Et m < E₀ m) ∧
      normalizedShare E₀ 0 < normalizedShare Et 0 := by
  refine ⟨![4, 12], ![2, 1], fun m ↦ ?_, ?_⟩
  · fin_cases m <;> norm_num
  · norm_num [normalizedShare_def, Fin.sum_univ_two]

/-- Forward-only normalized module share $q_m^{\mathrm{F}} = e_m^{\mathrm{F}} /
\sum_{j \in \mathcal{M}} e_j^{\mathrm{F}}$. -/
noncomputable def forwardShare {M : Type*} [Fintype M] (eF : M → ℝ) (m : M) : ℝ :=
  normalizedShare eF m

lemma forwardShare_def {M : Type*} [Fintype M] (eF : M → ℝ) (m : M) :
    forwardShare eF m = eF m / ∑ j : M, eF j := by rfl

/-- Nonnegativity of `forwardShare` for nonnegative forward discrepancy energies with positive
total energy. -/
theorem forwardShare_nonneg {M : Type*} [Fintype M]
    {eF : M → ℝ} (heF : ∀ m : M, 0 ≤ eF m) (hsum : 0 < ∑ j : M, eF j) (m : M) :
    0 ≤ forwardShare eF m := by
  rw [forwardShare_def, ← normalizedShare_def]
  exact normalizedShare_nonneg heF hsum m

/-- Upper bound `forwardShare eF m ≤ 1` for nonnegative forward discrepancy energies with positive
total energy. -/
theorem forwardShare_le_one {M : Type*} [Fintype M]
    {eF : M → ℝ} (heF : ∀ m : M, 0 ≤ eF m) (hsum : 0 < ∑ j : M, eF j) (m : M) :
    forwardShare eF m ≤ 1 := by
  rw [forwardShare_def, ← normalizedShare_def]
  exact normalizedShare_le_one heF hsum m

/-- Forward-only module shares sum to `1` whenever total forward discrepancy energy is strictly
positive. -/
theorem sum_forwardShare_eq_one {M : Type*} [Fintype M]
    {eF : M → ℝ} (hsum : 0 < ∑ j : M, eF j) :
    ∑ m : M, forwardShare eF m = 1 := by
  simp only [forwardShare_def, ← normalizedShare_def]
  exact sum_normalizedShare_eq_one hsum

/-- Two-module channel-gated residual network on multi-token activation matrices
`X : Matrix (Fin L) (Fin d) ℝ`: module 0 computes $Z_0 = X W_0^{\mathsf{T}}$ gated by $g_0$ into
$U_1 = X + g_0 \odot Z_0$, and module 1 computes $Z_1 = U_1 W_1^{\mathsf{T}}$ gated by $g_1$ into
$U_1 + g_1 \odot Z_1$. -/
def twoLayerGatedResidual {L d : ℕ}
    (W₀ W₁ : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ d)))
    (X : Matrix (Fin L) (Fin d) ℝ) : Matrix (Fin L) (Fin d) ℝ :=
  let U₁ : Matrix (Fin L) (Fin d) ℝ :=
    Matrix.of fun τ j ↦ X τ j + g ⟨0, j⟩ * (X * W₀ᵀ) τ j
  Matrix.of fun τ j ↦ U₁ τ j + g ⟨1, j⟩ * (U₁ * W₁ᵀ) τ j

lemma twoLayerGatedResidual_def {L d : ℕ}
    (W₀ W₁ : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ d)))
    (X : Matrix (Fin L) (Fin d) ℝ) :
    twoLayerGatedResidual W₀ W₁ g X =
      let U₁ : Matrix (Fin L) (Fin d) ℝ :=
        Matrix.of fun τ j ↦ X τ j + g ⟨0, j⟩ * (X * W₀ᵀ) τ j
      Matrix.of fun τ j ↦ U₁ τ j + g ⟨1, j⟩ * (U₁ * W₁ᵀ) τ j := by rfl

/-- At $g = \mathbf{1}$, `twoLayerGatedResidual` recovers the unperturbed two-layer residual
network `X + X * W₀ᵀ + (X + X * W₀ᵀ) * W₁ᵀ`. -/
@[simp]
theorem twoLayerGatedResidual_gateOne {L d : ℕ}
    (W₀ W₁ : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin L) (Fin d) ℝ) :
    twoLayerGatedResidual W₀ W₁ (gateOne (GateIdx (Fin 2) (fun _ ↦ d))) X =
      X + X * W₀ᵀ + (X + X * W₀ᵀ) * W₁ᵀ := by
  have hU₁ : (Matrix.of fun τ' j' ↦ X τ' j' + (1 : ℝ) * (X * W₀ᵀ) τ' j') = X + X * W₀ᵀ := by
    ext τ' j'
    simp
  rw [twoLayerGatedResidual_def]
  simp only [gateOne_apply, hU₁]
  ext τ j
  simp [add_assoc]

/-- Updating only module 0 via a rank-1 `fixedCoordinateOp` update ($r = 1 < k = d = 2$, $L = 2$
tokens, $|\mathcal{Q}| = 2$ windows) while holding module 1 strictly frozen can alter the backward
recovery pressure at the frozen downstream module 1. -/
theorem exists_nonlocal_pressure_change_under_local_fixedCoordinateOp :
    ∃ (W₂ : Matrix (Fin 2) (Fin 2) ℝ) (W₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (M₁ Wd₀ Wd₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      A * B ≠ 0 ∧
      let lossOf := fun (M₀ M₁' : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2)
          (g : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2))) ↦
        (twoLayerGatedResidual M₀ M₁' g (X q) 0 0) ^ 2 / 2
      let pBefore := backwardPressure (lossOf (W₂ * W₁) M₁) (lossOf Wd₀ Wd₁)
      let pAfter := backwardPressure (lossOf (fixedCoordinateOp W₂ W₁ A B) M₁) (lossOf Wd₀ Wd₁)
      modulePressureEnergy pBefore 1 ≠ modulePressureEnergy pAfter 1 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hAB : A * B ≠ 0 := by
    intro h
    have h00 : (A * B) 0 0 = 0 := by rw [h]; rfl
    simp [A, B, Matrix.mul_apply] at h00
  refine ⟨I₂, I₂, A, B, I₂, I₂, I₂, fun _ ↦ I₂, hAB, ?_⟩
  intro lossOf pBefore pAfter
  have hpBefore : pBefore = 0 := by dsimp [pBefore, I₂]; rw [one_mul, backwardPressure_self]
  have hE0 : modulePressureEnergy pBefore 1 = 0 := by
    rw [hpBefore, modulePressureEnergy_def]
    have hsl : moduleSlice (0 : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2))) 1 = 0 := by
      ext j; simp
    rw [hsl]; simp
  let idx1 : GateIdx (Fin 2) (fun _ ↦ 2) := ⟨1, 0⟩
  let e1 : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2)) :=
    WithLp.toLp 2 fun k ↦ if k = idx1 then 1 else 0
  let proj0 : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, 0⟩
  let proj1 : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨1, 0⟩
  have hfixed : fixedCoordinateOp I₂ I₂ A B =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = j then 1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [I₂, A, B, fixedCoordinateOp_def, fixedCoordinateMiddle_def, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  have hC_eval : ∀ g, probeLoss (lossOf (fixedCoordinateOp I₂ I₂ A B) I₂) g =
      ((1 + 2 * proj0 g) * (1 + proj1 g)) ^ 2 / 2 := by
    intro g
    rw [probeLoss_def, Fin.sum_univ_two, Fintype.card_fin]
    simp [lossOf, hfixed, I₂, twoLayerGatedResidual_def, Matrix.mul_apply, Fin.sum_univ_two,
      proj0, proj1]
    ring
  have hD_eval : ∀ g, probeLoss (lossOf I₂ I₂) g = ((1 + proj0 g) * (1 + proj1 g)) ^ 2 / 2 := by
    intro g
    rw [probeLoss_def, Fin.sum_univ_two, Fintype.card_fin]
    simp [lossOf, I₂, twoLayerGatedResidual_def, Matrix.mul_apply, Fin.sum_univ_two, proj0, proj1]
    ring
  have hΔ_eval : lossContrast (lossOf (fixedCoordinateOp I₂ I₂ A B) I₂) (lossOf I₂ I₂) =
      fun g ↦ ((1 + 2 * proj0 g) * (1 + proj1 g)) ^ 2 / 2 -
        ((1 + proj0 g) * (1 + proj1 g)) ^ 2 / 2 := by
    ext g; rw [lossContrast_def, hC_eval g, hD_eval g]
  let g₀ := gateOne (GateIdx (Fin 2) (fun _ ↦ 2))
  have h0 : HasFDerivAt proj0 proj0 g₀ := proj0.hasFDerivAt
  have h1 : HasFDerivAt proj1 proj1 g₀ := proj1.hasFDerivAt
  have huC : HasFDerivAt (fun g ↦ (1 + 2 * proj0 g) * (1 + proj1 g))
      ((1 + 2 * proj0 g₀) • proj1 + (1 + proj1 g₀) • ((2 : ℝ) • proj0)) g₀ :=
    (by simpa using (h0.const_mul 2).const_add 1 : HasFDerivAt _ _ g₀).fun_mul
      (by simpa using h1.const_add 1)
  have huD : HasFDerivAt (fun g ↦ (1 + proj0 g) * (1 + proj1 g))
      ((1 + proj0 g₀) • proj1 + (1 + proj1 g₀) • proj0) g₀ :=
    (by simpa using h0.const_add 1 : HasFDerivAt _ _ g₀).fun_mul (by simpa using h1.const_add 1)
  have hsq_half : ∀ {f : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2)) → ℝ}
      {f' : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 2)) →L[ℝ] ℝ} (hf : HasFDerivAt f f' g₀),
      HasFDerivAt (fun g ↦ f g ^ 2 / 2) (f g₀ • f') g₀ := by
    intro f f' hf
    have hmul := (hf.fun_mul hf).const_mul (1 / 2 : ℝ)
    have hfn : (fun x ↦ (1 / 2 : ℝ) * (f x * f x)) = fun g ↦ f g ^ 2 / 2 := by ext g; ring
    have hclm : (1 / 2 : ℝ) • (f g₀ • f' + f g₀ • f') = f g₀ • f' := by ext v; simp; ring
    rw [hfn, hclm] at hmul; exact hmul
  have hΔ_fderiv := (hsq_half huC).fun_sub (hsq_half huD)
  rw [← hΔ_eval] at hΔ_fderiv
  have hdir1 :
      fderiv ℝ (lossContrast (lossOf (fixedCoordinateOp I₂ I₂ A B) I₂) (lossOf I₂ I₂)) g₀ e1 =
        10 := by
    rw [hΔ_fderiv.fderiv]
    have hp0_g0 : proj0 g₀ = 1 := by simp [proj0, g₀]
    have hp1_g0 : proj1 g₀ = 1 := by simp [proj1, g₀]
    have hp0_e1 : proj0 e1 = 0 := by simp [proj0, e1, idx1]
    have hp1_e1 : proj1 e1 = 1 := by simp [proj1, e1, idx1]
    simp [hp0_g0, hp1_g0, hp0_e1, hp1_e1]; norm_num
  have hgrad1 : pAfter idx1 = 10 := by
    have hinner := (localSensitivity_directional hΔ_fderiv.differentiableAt e1).2
    rw [← backwardPressure_def] at hinner
    change _ = ∑ i, pAfter i * e1 i at hinner
    rw [hdir1] at hinner
    have hsum : (∑ i : GateIdx (Fin 2) (fun _ ↦ 2), pAfter i * e1 i) = pAfter idx1 := by
      rw [Fintype.sum_eq_single idx1]; · simp [e1]
      · intro k hk; simp [e1, hk]
    linarith
  have hE_after : 0 < modulePressureEnergy pAfter 1 := by
    rw [modulePressureEnergy_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [moduleSlice_apply, Real.norm_eq_abs, sq_abs]
    have hnonneg : 0 ≤ pAfter ⟨1, 1⟩ ^ 2 := sq_nonneg _
    change 0 < pAfter idx1 ^ 2 + pAfter ⟨1, 1⟩ ^ 2
    rw [hgrad1]; linarith
  linarith

end ModuleReorganization

end Papers.arxiv_2610_05504
