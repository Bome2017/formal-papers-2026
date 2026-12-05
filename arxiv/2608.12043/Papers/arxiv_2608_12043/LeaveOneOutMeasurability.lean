module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.TrajectoryMeasurability

import Mathlib.Tactic

/-!
# Leave-One-Out Measurability and Conditional-Mean Error Orthogonality (`arXiv:2608.12043`)

Establishes measure-preservation of batch replacement, strong measurability and $L^2$-integrability
of the leave-one-out iterates $x_k^{(s)}(\omega, \mathcal{B}_s')$, uniform error variance bounds,
and conditional-mean orthogonality identities for S-Dual-OHM from Yoon and Loizou
(`arXiv:2608.12043`):

- Measure preservation of `replaceBatch`
  (`Papers.arxiv_2608_12043.measurePreserving_replaceBatch`)
  and strong measurability / $L^2$-integrability of $x_k^{(s)}(\omega, \mathcal{B}_s')$
  (`Papers.arxiv_2608_12043.sDualOHMLoo_stronglyMeasurable_and_L2`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMLoo_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMLooStepT_sq`).
- Coordinate-disintegration consequences: uniform error variance bound
  $\mathbb{E}[\|e_k\|^2] \le \sigma^2 / B$
  (`Papers.arxiv_2608_12043.integral_norm_sDualOHMError_sq_le`), orthogonality
  $\mathbb{E}[\langle \mathbb{T}(x_k), e_k \rangle] = 0$
  (`Papers.arxiv_2608_12043.integral_inner_nonexpansiveOp_sDualOHMError_eq_zero`), and
  $\mathbb{E}[\langle \mathbb{T}(x_k) - v, \mathbb{T}_{\mathcal{B}_k}(x_k) -
  \mathbb{T}(x_k) \rangle] = 0$
  (`Papers.arxiv_2608_12043.integral_inner_T_diff_stepT_error_eq_zero`).

## Main declarations

- `Papers.arxiv_2608_12043.measurePreserving_replaceBatch`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_stronglyMeasurable_and_L2`,
  `Papers.arxiv_2608_12043.sDualOHMLoo_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMLoo_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMLooStepT_sq`
- `Papers.arxiv_2608_12043.integral_norm_sDualOHMError_sq_le`,
  `Papers.arxiv_2608_12043.integral_inner_nonexpansiveOp_sDualOHMError_eq_zero`,
  `Papers.arxiv_2608_12043.integral_inner_T_diff_stepT_error_eq_zero`

## Source correspondence

- Sections 4.1, 4.2, and Appendix A (`arxiv.tex`, lines 393–417, 834–844, 916–925, 999–1016):
  leave-one-out measure preservation, variance bound, and conditional expectation identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

/-! ### Leave-One-Out Measurability and $L^2$-Integrability -/

section LeaveOneOutL2

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- The map `(ω, b') ↦ replaceBatch s ω b'` is measure-preserving from `sDualOHMLooMeasure N B ν`
to `sDualOHMMeasure N B ν`. -/
theorem measurePreserving_replaceBatch {N B : ℕ} (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (s : Fin N) :
    MeasurePreserving (fun p : (Fin N → Fin B → Ξ) × (Fin B → Ξ) ↦ replaceBatch s p.1 p.2)
      (sDualOHMLooMeasure N B ν) (sDualOHMMeasure N B ν) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos s).ne'
  let μB := miniBatchMeasure B ν
  have hmeas : Measurable (fun p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) ↦
      replaceBatch s p.1 p.2) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hjs : j = s
    · subst hjs
      simpa only [replaceBatch_apply_same] using measurable_snd
    · have hfn : (fun p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) ↦ replaceBatch s p.1 p.2 j) =
          (fun ω : Fin (n + 1) → Fin B → Ξ ↦ ω j) ∘ Prod.fst := by
        funext p
        exact replaceBatch_apply_ne s p.1 p.2 hjs
      rw [hfn]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) ↦ replaceBatch s p.1 p.2) ⁻¹'
      Set.univ.pi t =
      (Set.univ.pi (Function.update t s Set.univ)) ×ˢ (t s) := by
    ext ⟨ω, b'⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, replaceBatch_def]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h s⟩
      by_cases hjs : j = s
      · subst hjs
        simp
      · simpa [Function.update_of_ne hjs] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hjs : j = s
      · subst hjs
        simpa using h2
      · have hj := h1 j
        simpa [Function.update_of_ne hjs] using hj
  rw [hpre, sDualOHMLooMeasure_def, Measure.prod_prod, sDualOHMMeasure_def, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μB (Function.update t s Set.univ i))
      (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μB (t i)) (Finset.mem_univ s)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hne : j ≠ s := (Finset.mem_erase.mp hj).1
  rw [Function.update_of_ne hne]

/-- Strong measurability and $L^2$-integrability of the leave-one-out iterates $x_k^{(s)}$ and
their step operators on `sDualOHMLooMeasure N B ν`. -/
theorem sDualOHMLoo_stronglyMeasurable_and_L2 {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) (s : Fin N) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable (sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s k) ∧
    Integrable (fun p ↦ ‖sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s k p‖ ^ 2)
      (sDualOHMLooMeasure N B ν) ∧
    StronglyMeasurable (fun p ↦ sDualOHMStepT (N := N) (B := B) α F Fhat (replaceBatch s p.1 p.2) k
      (sDualOHMLoo α F Fhat x₀ s k p)) ∧
    Integrable
      (fun p ↦
        ‖sDualOHMStepT (N := N) (B := B) α F Fhat (replaceBatch s p.1 p.2) k
          (sDualOHMLoo α F Fhat x₀ s k p)‖ ^ 2)
      (sDualOHMLooMeasure N B ν) := by
  have ⟨hxm, hxsq, hfm, hfsq⟩ :=
    sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN
  have hmp := measurePreserving_replaceBatch (B := B) ν s
  have hT_m : StronglyMeasurable (fun ω ↦ sDualOHMStepT (N := N) (B := B) α F Fhat ω k
      (sDualOHM α F Fhat x₀ k ω)) := by
    have heq : (fun ω ↦ sDualOHMStepT (N := N) (B := B) α F Fhat ω k
        (sDualOHM α F Fhat x₀ k ω)) =
        fun ω ↦ sDualOHM α F Fhat x₀ k ω -
          α • sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω) := by
      ext ω
      exact sDualOHMStepT_eq α F Fhat ω k _
    rw [heq]
    exact hxm.sub (hfm.const_smul α)
  have hT_sq : Integrable (fun ω ↦ ‖sDualOHMStepT (N := N) (B := B) α F Fhat ω k
      (sDualOHM α F Fhat x₀ k ω)‖ ^ 2) (sDualOHMMeasure N B ν) := by
    have heq : (fun ω ↦ ‖sDualOHMStepT (N := N) (B := B) α F Fhat ω k
        (sDualOHM α F Fhat x₀ k ω)‖ ^ 2) =
        fun ω ↦ ‖sDualOHM α F Fhat x₀ k ω -
          α • sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2 := by
      ext ω
      rw [sDualOHMStepT_eq]
    rw [heq]
    refine integrable_norm_sub_sq hxm.aestronglyMeasurable (hfm.const_smul α).aestronglyMeasurable
      hxsq ?_
    have hsmul : (fun ω : Fin N → Fin B → Ξ ↦
        ‖α • sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2) =
        fun ω ↦ α ^ 2 * ‖sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsmul]
    exact hfsq.const_mul (α ^ 2)
  refine ⟨hxm.comp_measurable hmp.measurable, ?_, hT_m.comp_measurable hmp.measurable, ?_⟩
  · rw [← memLp_one_iff_integrable] at hxsq ⊢
    exact hxsq.comp_measurePreserving hmp
  · rw [← memLp_one_iff_integrable] at hT_sq ⊢
    exact hT_sq.comp_measurePreserving hmp

/-- Strong measurability of `sDualOHMLoo`. -/
theorem sDualOHMLoo_stronglyMeasurable {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) (s : Fin N) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable (sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s k) :=
  (sDualOHMLoo_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ s hkN).1

/-- Square-integrability of `sDualOHMLoo`. -/
theorem integrable_norm_sDualOHMLoo_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) (s : Fin N) {k : ℕ} (hkN : k < N) :
    Integrable (fun p ↦ ‖sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s k p‖ ^ 2)
      (sDualOHMLooMeasure N B ν) :=
  (sDualOHMLoo_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ s hkN).2.1

/-- Square-integrability of the leave-one-out step operator
$\mathbb{T}_{\mathcal{B}_k^{(s)}}(x_k^{(s)})$. -/
theorem integrable_norm_sDualOHMLooStepT_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) (s : Fin N) {k : ℕ} (hkN : k < N) :
    Integrable
      (fun p ↦
        ‖sDualOHMStepT (N := N) (B := B) α F Fhat (replaceBatch s p.1 p.2) k
          (sDualOHMLoo α F Fhat x₀ s k p)‖ ^ 2)
      (sDualOHMLooMeasure N B ν) :=
  (sDualOHMLoo_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ s hkN).2.2.2

end LeaveOneOutL2

/-! ### Error Variance Bound and Conditional-Mean Orthogonality -/

private lemma nonempty_batch_of_prob {Ξ : Type*} [MeasurableSpace Ξ] (B : ℕ)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] : Nonempty (Fin B → Ξ) := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)

section ErrorOrthogonality

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- Uniform variance bound for the S-Dual-OHM oracle error (`arxiv.tex`, line 842):
for every $k < N$, $\mathbb{E}[\|e_k\|^2] \le \frac{\sigma^2}{B}$. -/
theorem integral_norm_sDualOHMError_sq_le {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    ∫ ω, ‖sDualOHMError (N := N) (B := B) α F Fhat x₀ k ω‖ ^ 2 ∂(sDualOHMMeasure N B ν) ≤
      σ ^ 2 / (B : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hint := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ hkN
  let idx : Fin (n + 1) := ⟨k, hkN⟩
  rw [integral_sDualOHMMeasure_split_coord ν idx hint]
  obtain ⟨b₀⟩ := nonempty_batch_of_prob B ν
  have hpt : ∀ ω_rest : Fin n → Fin B → Ξ,
      ∫ b : Fin B → Ξ, ‖sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k
          (idx.insertNth b ω_rest)‖ ^ 2 ∂(miniBatchMeasure B ν) ≤ σ ^ 2 / (B : ℝ) := by
    intro ω_rest
    let z : E := sDualOHM α F Fhat x₀ k (idx.insertNth b₀ ω_rest)
    have heq : ∀ b : Fin B → Ξ,
        sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k (idx.insertNth b ω_rest) =
          miniBatchOp Fhat z b - F z := by
      intro b
      have hxz : sDualOHM α F Fhat x₀ k (idx.insertNth b ω_rest) = z :=
        sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b b₀
      rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ hkN]
      exact congrArg (fun b' ↦ miniBatchOp Fhat z b' - F z)
        (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) idx b ω_rest)
    simp_rw [heq]
    exact integral_norm_miniBatchOp_sub_sq_le hB horacle z
  have hint_outer : Integrable
      (fun ω_rest : Fin n → Fin B → Ξ ↦
        ∫ b : Fin B → Ξ, ‖sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k
            (idx.insertNth b ω_rest)‖ ^ 2 ∂(miniBatchMeasure B ν))
      (sDualOHMMeasure n B ν) := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) idx).symm
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ miniBatchMeasure B ν) idx).symm
    have hcomp : Integrable (fun p : (Fin B → Ξ) × (Fin n → Fin B → Ξ) ↦
        ‖sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k (e p)‖ ^ 2)
        ((miniBatchMeasure B ν).prod (sDualOHMMeasure n B ν)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
    exact hcomp.integral_prod_right
  have hmono := integral_mono hint_outer (integrable_const (σ ^ 2 / (B : ℝ))) hpt
  simpa [probReal_univ] using hmono

/-- Conditional-mean orthogonality for Lemma 4.3 (`arxiv.tex`, line 842):
for every $k < N$, $\mathbb{E}[\langle \mathbb{T}(x_k), e_k \rangle] = 0$. -/
theorem integral_inner_nonexpansiveOp_sDualOHMError_eq_zero {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    ∫ ω, ⟪nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω),
        sDualOHMError (N := N) (B := B) α F Fhat x₀ k ω⟫_ℝ ∂(sDualOHMMeasure N B ν) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let idx : Fin (n + 1) := ⟨k, hkN⟩
  have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hkN
  have hTm : StronglyMeasurable
      (fun ω ↦ nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)) :=
    hxm.sub (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).const_smul α)
  have hTsq : Integrable
      (fun ω ↦ ‖nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2)
      (sDualOHMMeasure (n + 1) B ν) := by
    have hFsq := integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq
    refine integrable_norm_sub_sq hxm.aestronglyMeasurable
      (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).const_smul
        α).aestronglyMeasurable
      hxsq ?_
    have heq : (fun ω ↦ ‖α • F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2) =
        fun ω ↦ α ^ 2 * ‖F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    exact hFsq.const_mul (α ^ 2)
  have hem := sDualOHMError_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hesq := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ hkN
  have hXY := integrable_inner_of_integrable_norm_sq hTm.aestronglyMeasurable
    hem.aestronglyMeasurable hTsq hesq
  obtain ⟨b₀⟩ := nonempty_batch_of_prob B ν
  refine integral_inner_eq_zero_of_coord_indep ν idx hXY ?_ ?_ ?_
  · intro ω_rest b₁ b₂
    rw [sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b₁ b₂]
  · intro ω_rest
    let z : E := sDualOHM α F Fhat x₀ k (idx.insertNth b₀ ω_rest)
    have heq : (fun b : Fin B → Ξ ↦ sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k
        (idx.insertNth b ω_rest)) = fun b ↦ miniBatchOp Fhat z b - F z := by
      ext b
      have hxz := sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b b₀
      rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ hkN]
      exact congrArg (fun b' ↦ miniBatchOp Fhat z b' - F z)
        (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) idx b ω_rest)
    rw [heq]
    exact (integrable_of_integrable_norm_sq (aestronglyMeasurable_miniBatchOp horacle z)
      (integrable_norm_sq_miniBatchOp horacle z)).sub (integrable_const (F z))
  · intro ω_rest
    let z : E := sDualOHM α F Fhat x₀ k (idx.insertNth b₀ ω_rest)
    have heq : (fun b : Fin B → Ξ ↦ sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k
        (idx.insertNth b ω_rest)) = fun b ↦ miniBatchOp Fhat z b - F z := by
      ext b
      have hxz := sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b b₀
      rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ hkN]
      exact congrArg (fun b' ↦ miniBatchOp Fhat z b' - F z)
        (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) idx b ω_rest)
    rw [heq]
    have hint := integrable_of_integrable_norm_sq
      (aestronglyMeasurable_miniBatchOp (B := B) horacle z)
      (integrable_norm_sq_miniBatchOp (B := B) horacle z)
    rw [integral_sub hint (integrable_const (F z)), integral_miniBatchOp hB horacle z,
      integral_const, probReal_univ, one_smul, sub_self]

/-- Conditional-mean orthogonality for Lemma 4.6 (`arxiv.tex`, line 1013):
for any deterministic vector $v \in E$ (such as $\mathbb{T}(y_k)$) and $k < N$,
$\mathbb{E}[\langle \mathbb{T}(x_k) - v, \mathbb{T}_{\mathcal{B}_k}(x_k) - \mathbb{T}(x_k) \rangle]
= 0$. -/
theorem integral_inner_T_diff_stepT_error_eq_zero {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ v : E) {k : ℕ} (hkN : k < N) :
    ∫ ω, ⟪nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω) - v,
        sDualOHMStepT (N := N) (B := B) α F Fhat ω k (sDualOHM α F Fhat x₀ k ω) -
          nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω)⟫_ℝ
      ∂(sDualOHMMeasure N B ν) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let idx : Fin (n + 1) := ⟨k, hkN⟩
  have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hkN
  have hTm : StronglyMeasurable
      (fun ω ↦ nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω) - v) :=
    (hxm.sub (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).const_smul α)).sub
      stronglyMeasurable_const
  have hTsq : Integrable
      (fun ω ↦ ‖nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω) - v‖ ^ 2)
      (sDualOHMMeasure (n + 1) B ν) := by
    have hFsq := integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq
    have hT0m : StronglyMeasurable
        (fun ω ↦ nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)) :=
      hxm.sub (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).const_smul α)
    have hT0sq : Integrable
        (fun ω ↦ ‖nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2)
        (sDualOHMMeasure (n + 1) B ν) := by
      refine integrable_norm_sub_sq hxm.aestronglyMeasurable
        (((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).const_smul
        α).aestronglyMeasurable
        hxsq ?_
      have heq : (fun ω ↦ ‖α • F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2) =
          fun ω ↦ α ^ 2 * ‖F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]
      exact hFsq.const_mul (α ^ 2)
    exact integrable_norm_sub_sq hT0m.aestronglyMeasurable aestronglyMeasurable_const hT0sq
      (integrable_const _)
  have hrel : ∀ ω : Fin (n + 1) → Fin B → Ξ,
      sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω k (sDualOHM α F Fhat x₀ k ω) -
        nonexpansiveOp α F (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω) =
        -(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k ω) := fun ω ↦ by
    rw [sDualOHMStepT_eq, nonexpansiveOp_apply, sDualOHMError_def, smul_sub]
    abel
  simp_rw [hrel]
  have hem := sDualOHMError_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hesq := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ hkN
  have hYm : StronglyMeasurable
      (fun ω ↦ -(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k ω)) :=
    (hem.const_smul α).neg
  have hYsq : Integrable
      (fun ω ↦ ‖-(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2)
      (sDualOHMMeasure (n + 1) B ν) := by
    have heq : (fun ω ↦ ‖-(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k ω)‖ ^ 2) =
        fun ω ↦ α ^ 2 * ‖sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k ω‖ ^ 2 := by
      ext ω
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    exact hesq.const_mul (α ^ 2)
  have hXY := integrable_inner_of_integrable_norm_sq hTm.aestronglyMeasurable
    hYm.aestronglyMeasurable hTsq hYsq
  obtain ⟨b₀⟩ := nonempty_batch_of_prob B ν
  refine integral_inner_eq_zero_of_coord_indep ν idx hXY ?_ ?_ ?_
  · intro ω_rest b₁ b₂
    rw [sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b₁ b₂]
  · intro ω_rest
    let z : E := sDualOHM α F Fhat x₀ k (idx.insertNth b₀ ω_rest)
    have heq : (fun b : Fin B → Ξ ↦
        -(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k (idx.insertNth b ω_rest))) =
        fun b ↦ -(α • (miniBatchOp Fhat z b - F z)) := by
      ext b
      have hxz := sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b b₀
      rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ hkN]
      exact congrArg (fun b' ↦ -(α • (miniBatchOp Fhat z b' - F z)))
        (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) idx b ω_rest)
    rw [heq]
    exact (((integrable_of_integrable_norm_sq (aestronglyMeasurable_miniBatchOp horacle z)
      (integrable_norm_sq_miniBatchOp horacle z)).sub (integrable_const (F z))).smul α).neg
  · intro ω_rest
    let z : E := sDualOHM α F Fhat x₀ k (idx.insertNth b₀ ω_rest)
    have heq : (fun b : Fin B → Ξ ↦
        -(α • sDualOHMError (N := n + 1) (B := B) α F Fhat x₀ k (idx.insertNth b ω_rest))) =
        fun b ↦ -(α • (miniBatchOp Fhat z b - F z)) := by
      ext b
      have hxz := sDualOHM_insertNth_indep α F Fhat x₀ idx le_rfl ω_rest b b₀
      rw [sDualOHMError_def, hxz, sDualOHMStepF_of_lt _ _ _ hkN]
      exact congrArg (fun b' ↦ -(α • (miniBatchOp Fhat z b' - F z)))
        (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) idx b ω_rest)
    rw [heq, integral_neg, integral_smul]
    have hint := integrable_of_integrable_norm_sq
      (aestronglyMeasurable_miniBatchOp (B := B) horacle z)
      (integrable_norm_sq_miniBatchOp (B := B) horacle z)
    rw [integral_sub hint (integrable_const (F z)), integral_miniBatchOp hB horacle z,
      integral_const, probReal_univ, one_smul, sub_self, smul_zero, neg_zero]

end ErrorOrthogonality

end Papers.arxiv_2608_12043
