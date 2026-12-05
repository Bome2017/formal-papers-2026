module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.LyapunovDrift
public import Papers.arxiv_2606_13234.LyapunovParams
public import Papers.arxiv_2606_13234.SwitchingIntegrators

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Symmetric Splitting Schemes, `E`-Step Semigroup Law, and `[SEBES]` Lyapunov Drift

This module formalizes the `[E, B]` and `[E, B, S]` numerical splitting kernels, the exact
Chapman–Kolmogorov semigroup law for the velocity-jump `E`-step, the phase-marginal convex
combination representation of `[SEBES]`, and the `[SEBES]` quadratic Lyapunov drift bounds from
Sections 3, 4, 5, and 6.1 of A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from
mixture distributions* (`arXiv:2606.13234v1`):

1. **Exact `E`-step Chapman–Kolmogorov semigroup law**: `eKernelPhase_comp`, `eKernel_comp`, and
   `markovStepOp` semigroup identities via ordered-simplex Lebesgue integration and velocity-jump
   concatenation.
2. **Two-stage `[EBE]` and `[BEB]` kernels**: `bebPhaseKernel`, `ebeKernel`, `bebKernel`, regime
   slice factorizations (`ebeKernel_apply_eq_ebePhaseKernel`,
   `bebKernel_apply_eq_bebPhaseKernel`), and `markovStepOp` composition formulas.
3. **Six symmetric `[E, B, S]` splitting schemes**: `sebesKernel`, `sbebsKernel`, `besebKernel`,
   `bsesbKernel`, `esbseKernel`, and `ebsbeKernel`, with 5-stage `markovStepOp` factorizations and
   exact distributional equivalences under uniformization and Gillespie SSA.
4. **`[SEBES]` phase marginal and Lyapunov drift**: `bind_sKernel_map_fst`, `sebesKernel_map_fst`,
   `integrable_sebesKernel_of_quadratic`, `lyapunov_drift_sebes`, and `lemma_lyapunov_sebes`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2606_13234

/-! ### 1. Exact `E`-Step Chapman–Kolmogorov Semigroup Law -/

section EStepSemigroup

private def piFinAddEquiv (α : Type*) [MeasurableSpace α] (n₁ n₂ : ℕ) :
    ((Fin n₁ → α) × (Fin n₂ → α)) ≃ᵐ (Fin (n₁ + n₂) → α) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ α)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ α) finSumFinEquiv)

private lemma piFinAddEquiv_castAdd {α : Type*} [MeasurableSpace α] {n₁ n₂ : ℕ}
    (x : Fin n₁ → α) (y : Fin n₂ → α) (i : Fin n₁) :
    piFinAddEquiv α n₁ n₂ (x, y) (Fin.castAdd n₂ i) = x i := by
  change Equiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ α) finSumFinEquiv
    ((Equiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ α)).symm (x, y))
    (finSumFinEquiv (Sum.inl i)) = x i
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private lemma piFinAddEquiv_natAdd {α : Type*} [MeasurableSpace α] {n₁ n₂ : ℕ}
    (x : Fin n₁ → α) (y : Fin n₂ → α) (j : Fin n₂) :
    piFinAddEquiv α n₁ n₂ (x, y) (Fin.natAdd n₁ j) = y j := by
  change Equiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ α) finSumFinEquiv
    ((Equiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ α)).symm (x, y))
    (finSumFinEquiv (Sum.inr j)) = y j
  rw [Equiv.piCongrLeft_apply_apply]; rfl

private lemma measurePreserving_piFinAdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (n₁ n₂ : ℕ) :
    MeasurePreserving (piFinAddEquiv α n₁ n₂)
      ((Measure.pi fun _ : Fin n₁ ↦ μ).prod (Measure.pi fun _ : Fin n₂ ↦ μ))
      (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n₁ ⊕ Fin n₂ ↦ μ))

private lemma eJumpNoiseMeasure_eq_pi (d n : ℕ) :
    eJumpNoiseMeasure d n = Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  rfl

private def shiftConcatEquiv (t : ℝ) (n₁ n₂ : ℕ) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ≃ᵐ (Fin (n₁ + n₂) → ℝ) :=
  ((MeasurableEquiv.refl (Fin n₁ → ℝ)).prodCongr
    (MeasurableEquiv.addLeft (fun _ : Fin n₂ ↦ t))).trans (piFinAddEquiv ℝ n₁ n₂)

private lemma shiftConcatEquiv_castAdd (t : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) (i : Fin n₁) :
    shiftConcatEquiv t n₁ n₂ (τ₁, τ₂) (Fin.castAdd n₂ i) = τ₁ i := piFinAddEquiv_castAdd τ₁ _ i

private lemma shiftConcatEquiv_natAdd (t : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) (j : Fin n₂) :
    shiftConcatEquiv t n₁ n₂ (τ₁, τ₂) (Fin.natAdd n₁ j) = t + τ₂ j := piFinAddEquiv_natAdd τ₁ _ j

private lemma measurePreserving_shiftConcatEquiv (t : ℝ) (n₁ n₂ : ℕ) :
    MeasurePreserving (shiftConcatEquiv t n₁ n₂)
      ((volume : Measure (Fin n₁ → ℝ)).prod (volume : Measure (Fin n₂ → ℝ)))
      (volume : Measure (Fin (n₁ + n₂) → ℝ)) := by
  have hshift : MeasurePreserving (MeasurableEquiv.addLeft (fun _ : Fin n₂ ↦ t))
      (volume : Measure (Fin n₂ → ℝ)) (volume : Measure (Fin n₂ → ℝ)) := by
    convert volume_preserving_pi (fun _ : Fin n₂ ↦ measurePreserving_add_left volume t) using 1
    ext a i; rfl
  exact (measurePreserving_piFinAdd (volume : Measure ℝ) n₁ n₂).comp
    ((MeasurePreserving.id _).prod hshift)

private lemma jumpBoundary_shiftConcat_le (t s : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) {i : ℕ} (hi : i ≤ n₁) :
    jumpBoundary (n₁ + n₂) (t + s) (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) i =
      jumpBoundary n₁ t τ₁ i := by
  by_cases hi0 : i = 0
  · subst hi0; rw [jumpBoundary_zero, jumpBoundary_zero]
  · let j₁ : Fin n₁ := ⟨i - 1, by omega⟩
    let j : Fin (n₁ + n₂) := Fin.castAdd n₂ j₁
    have hj : i = j.1 + 1 := by simp [j, j₁]; omega
    have hj₁ : i = j₁.1 + 1 := by simp [j₁]; omega
    rw [hj, jumpBoundary_succ_fin, shiftConcatEquiv_castAdd, ← hj, hj₁, jumpBoundary_succ_fin]

private lemma jumpBoundary_shiftConcat_add (t s : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    jumpBoundary (n₁ + n₂) (t + s) (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) (n₁ + k) =
      t + jumpBoundary n₂ s τ₂ k := by
  by_cases hkn : k ≤ n₂
  · let j₂ : Fin n₂ := ⟨k - 1, by omega⟩
    let j : Fin (n₁ + n₂) := Fin.natAdd n₁ j₂
    have hj : n₁ + k = j.1 + 1 := by simp [j, j₂]; omega
    have hj₂ : k = j₂.1 + 1 := by simp [j₂]; omega
    rw [hj, jumpBoundary_succ_fin, shiftConcatEquiv_natAdd, hj₂, jumpBoundary_succ_fin]
  · push Not at hkn; rw [jumpBoundary_of_gt _ _ (by omega), jumpBoundary_of_gt _ _ hkn]

private lemma fin_sum_add {M : Type*} [AddCommMonoid M] {n₁ n₂ : ℕ} (f : Fin (n₁ + n₂) → M) :
    (∑ j : Fin (n₁ + n₂), f j) =
      (∑ i : Fin n₁, f (Fin.castAdd n₂ i)) + ∑ j : Fin n₂, f (Fin.natAdd n₁ j) := by
  rw [← Fintype.sum_equiv finSumFinEquiv (f ∘ finSumFinEquiv) f (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma jumpVel_piFinAdd_le {d : ℕ} (φ : ℝ) {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Z₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) (Z₂ : Fin n₂ → EuclideanSpace ℝ (Fin d))
    {i : ℕ} (hi : i ≤ n₁) :
    jumpVel φ v (piFinAddEquiv _ n₁ n₂ (Z₁, Z₂)) i = jumpVel φ v Z₁ i := by
  rw [jumpVel_def, jumpVel_def]; congr 2
  rw [Finset.sum_filter, fin_sum_add, Finset.sum_filter]
  have hr : (∑ x : Fin n₂, if (Fin.natAdd n₁ x).1 < i then
      (Real.cos φ) ^ (i - ((Fin.natAdd n₁ x).1 + 1)) •
        piFinAddEquiv _ n₁ n₂ (Z₁, Z₂) (Fin.natAdd n₁ x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [Fin.val_natAdd, show ¬ n₁ + x.1 < i by omega]
  rw [hr, add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Fin.val_castAdd, piFinAddEquiv_castAdd]

private lemma jumpVel_piFinAdd_add {d : ℕ} (φ : ℝ) {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Z₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) (Z₂ : Fin n₂ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    jumpVel φ v (piFinAddEquiv _ n₁ n₂ (Z₁, Z₂)) (n₁ + k) =
      jumpVel φ (jumpVel φ v Z₁ n₁) Z₂ k := by
  rw [jumpVel_def, jumpVel_def, jumpVel_def, smul_add, smul_smul, ← pow_add, add_comm k n₁,
    Finset.sum_filter, fin_sum_add]
  have hl : (∑ x : Fin n₁, if (Fin.castAdd n₂ x).1 < n₁ + k then
      (Real.cos φ) ^ (n₁ + k - ((Fin.castAdd n₂ x).1 + 1)) •
        piFinAddEquiv _ n₁ n₂ (Z₁, Z₂) (Fin.castAdd n₂ x) else 0) =
      (Real.cos φ) ^ k • ∑ x ∈ Finset.univ.filter (fun j : Fin n₁ ↦ j.1 < n₁),
        (Real.cos φ) ^ (n₁ - (x.1 + 1)) • Z₁ x := by
    rw [Finset.smul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.val_castAdd, piFinAddEquiv_castAdd]
    simp only [x.isLt, show x.1 < n₁ + k by omega, ↓reduceIte, smul_smul, ← pow_add]
    rw [show k + (n₁ - (x.1 + 1)) = n₁ + k - (x.1 + 1) by omega]
  have hr : (∑ x : Fin n₂, if (Fin.natAdd n₁ x).1 < n₁ + k then
      (Real.cos φ) ^ (n₁ + k - ((Fin.natAdd n₁ x).1 + 1)) •
        piFinAddEquiv _ n₁ n₂ (Z₁, Z₂) (Fin.natAdd n₁ x) else 0) =
      ∑ x ∈ Finset.univ.filter (fun j : Fin n₂ ↦ j.1 < k),
        (Real.cos φ) ^ (k - (x.1 + 1)) • Z₂ x := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.val_natAdd, piFinAddEquiv_natAdd]
    by_cases hxk : x.1 < k
    · simp only [hxk, show n₁ + x.1 < n₁ + k by omega, ↓reduceIte]
      rw [show n₁ + k - (n₁ + x.1 + 1) = k - (x.1 + 1) by omega]
    · simp [hxk, show ¬ n₁ + x.1 < n₁ + k by omega]
  rw [hl, hr, smul_add, smul_comm ((Real.cos φ) ^ k) (Real.sin φ), add_assoc]

private lemma eJumpStep_shiftConcat {d : ℕ} (φ t s : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) (p : PhaseSpace d)
    (Z₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) (Z₂ : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ (t + s) (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p
        (piFinAddEquiv _ n₁ n₂ (Z₁, Z₂)) =
      eJumpStep φ s τ₂ (eJumpStep φ t τ₁ p Z₁) Z₂ := by
  let τ := shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)
  let Z := piFinAddEquiv (EuclideanSpace ℝ (Fin d)) n₁ n₂ (Z₁, Z₂)
  rw [eJumpStep_eq_sum_jumpVel, eJumpStep_eq_sum_jumpVel, eJumpStep_eq_sum_jumpVel]
  apply Prod.ext
  · dsimp only
    rw [show n₁ + n₂ + 1 = (n₁ + 1) + n₂ by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hleft : ∑ i ∈ Finset.range n₁, jumpSpacing (n₁ + n₂) (t + s) τ i • jumpVel φ p.2 Z i =
        ∑ i ∈ Finset.range n₁, jumpSpacing n₁ t τ₁ i • jumpVel φ p.2 Z₁ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [jumpSpacing_def, jumpSpacing_def, jumpBoundary_shiftConcat_le t s τ₁ τ₂ (by omega),
          jumpBoundary_shiftConcat_le t s τ₁ τ₂ (by omega),
          jumpVel_piFinAdd_le φ p.2 Z₁ Z₂ (by omega)]
    have hmid : jumpSpacing (n₁ + n₂) (t + s) τ n₁ • jumpVel φ p.2 Z n₁ =
        jumpSpacing n₁ t τ₁ n₁ • jumpVel φ p.2 Z₁ n₁ +
          jumpSpacing n₂ s τ₂ 0 • jumpVel φ (jumpVel φ p.2 Z₁ n₁) Z₂ 0 := by
      rw [jumpVel_piFinAdd_le φ p.2 Z₁ Z₂ le_rfl, jumpVel_zero, ← add_smul]; congr 1
      rw [jumpSpacing_def, jumpSpacing_def, jumpSpacing_def,
        jumpBoundary_shiftConcat_add t s τ₁ τ₂ (k := 1) le_rfl,
        jumpBoundary_shiftConcat_le t s τ₁ τ₂ le_rfl, jumpBoundary_succ_self, jumpBoundary_zero]
      ring
    have hright : ∑ k ∈ Finset.range n₂,
          jumpSpacing (n₁ + n₂) (t + s) τ (n₁ + 1 + k) • jumpVel φ p.2 Z (n₁ + 1 + k) =
        ∑ k ∈ Finset.range n₂,
          jumpSpacing n₂ s τ₂ (k + 1) • jumpVel φ (jumpVel φ p.2 Z₁ n₁) Z₂ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show n₁ + 1 + k = n₁ + (k + 1) by omega, jumpVel_piFinAdd_add φ p.2 Z₁ Z₂ (k + 1),
          jumpSpacing_def, jumpSpacing_def, show n₁ + (k + 1) + 1 = n₁ + (k + 2) by omega,
          jumpBoundary_shiftConcat_add t s τ₁ τ₂ (by omega),
          jumpBoundary_shiftConcat_add t s τ₁ τ₂ (by omega)]
        congr 1; ring
    have hcomb1 := (Finset.sum_range_succ (fun i ↦ jumpSpacing n₁ t τ₁ i • jumpVel φ p.2 Z₁ i)
      n₁).symm
    have hcomb2 : jumpSpacing n₂ s τ₂ 0 • jumpVel φ (jumpVel φ p.2 Z₁ n₁) Z₂ 0 +
        ∑ k ∈ Finset.range n₂,
          jumpSpacing n₂ s τ₂ (k + 1) • jumpVel φ (jumpVel φ p.2 Z₁ n₁) Z₂ (k + 1) =
        ∑ k ∈ Finset.range (n₂ + 1),
          jumpSpacing n₂ s τ₂ k • jumpVel φ (jumpVel φ p.2 Z₁ n₁) Z₂ k := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hleft, hmid, hright, ← hcomb1, ← hcomb2]; abel
  · exact jumpVel_piFinAdd_add φ p.2 Z₁ Z₂ n₂

private lemma lintegral_map_comp_equiv {α₁ α₂ α₁₂ β γ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₁₂]
    [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SFinite μ₂] {μ₁₂ : Measure α₁₂}
    {e : α₁ × α₂ → α₁₂} (hmp : MeasurePreserving e (μ₁.prod μ₂) μ₁₂)
    {f₁ : α₁ → β} (hf₁ : Measurable f₁) {f₂ : β × α₂ → γ} (hf₂ : Measurable f₂)
    {f₁₂ : α₁₂ → γ} (hf₁₂ : Measurable f₁₂)
    (κ₂ : Kernel β γ) (hκ₂ : ∀ b, κ₂ b = μ₂.map (f₂ ∘ Prod.mk b))
    (heq : ∀ x₁ x₂, f₁₂ (e (x₁, x₂)) = f₂ (f₁ x₁, x₂)) {A : Set γ} (hA : MeasurableSet A) :
    ∫⁻ b, κ₂ b A ∂(μ₁.map f₁) = (μ₁₂.map f₁₂) A := by
  let g : α₁ × α₂ → γ := fun x ↦ f₂ (f₁ x.1, x.2)
  have hg : Measurable g := hf₂.comp ((hf₁.comp measurable_fst).prodMk measurable_snd)
  have hpre : e ⁻¹' (f₁₂ ⁻¹' A) = g ⁻¹' A := by ext ⟨x₁, x₂⟩; simp [g, heq x₁ x₂]
  rw [lintegral_map (κ₂.measurable_coe hA) hf₁, Measure.map_apply hf₁₂ hA,
    ← hmp.measure_preimage (hA.preimage hf₁₂).nullMeasurableSet, hpre,
    Measure.prod_apply (hA.preimage hg)]
  refine lintegral_congr fun x₁ ↦ ?_
  rw [hκ₂, Measure.map_apply (hf₂.comp measurable_prodMk_left) hA]; rfl

private lemma lintegral_eJumpCondKernel_comp {d : ℕ} (φ t s : ℝ) {n₁ n₂ : ℕ}
    (τ₁ : Fin n₁ → ℝ) (τ₂ : Fin n₂ → ℝ) (p : PhaseSpace d)
    {A : Set (PhaseSpace d)} (hA : MeasurableSet A) :
    ∫⁻ q, eJumpCondKernel (d := d) φ s τ₂ q A ∂(eJumpCondKernel (d := d) φ t τ₁ p) =
      eJumpCondKernel (d := d) φ (t + s) (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p A := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmp : MeasurePreserving (piFinAddEquiv E n₁ n₂)
      ((eJumpNoiseMeasure d n₁).prod (eJumpNoiseMeasure d n₂))
      (eJumpNoiseMeasure d (n₁ + n₂)) := by
    rw [eJumpNoiseMeasure_eq_pi, eJumpNoiseMeasure_eq_pi, eJumpNoiseMeasure_eq_pi]
    exact measurePreserving_piFinAdd (stdGaussian E) n₁ n₂
  rw [eJumpCondKernel_apply (d := d) φ t τ₁ p, eJumpCondKernel_apply (d := d) φ (t + s) _ p]
  exact lintegral_map_comp_equiv hmp
    ((measurable_eJumpStep (d := d) φ t n₁).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((measurable_eJumpStep (d := d) φ s n₂).comp (measurable_const.prodMk measurable_id))
    ((measurable_eJumpStep (d := d) φ (t + s) (n₁ + n₂)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (eJumpCondKernel (d := d) φ s τ₂) (fun q ↦ eJumpCondKernel_apply φ s τ₂ q)
    (fun Z₁ Z₂ ↦ eJumpStep_shiftConcat φ t s τ₁ τ₂ p Z₁ Z₂) hA

private def orderedSimplex (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {τ : Fin n → ℝ | StrictMono τ ∧ ∀ i, τ i ∈ Ioo 0 T}

private lemma measurableSet_orderedSimplex (n : ℕ) (T : ℝ) :
    MeasurableSet (orderedSimplex n T) := TauCeti.measurableSet_strictMono_mem_Ioo n 0 T

private lemma orderStatMeasure_eq_smul_orderedSimplex (n : ℕ) {T : ℝ} (hT : 0 < T) :
    orderStatMeasure n T = (n.factorial : ℝ≥0∞) • ((ENNReal.ofReal T)⁻¹ ^ n) •
      volume.restrict (orderedSimplex n T) := by
  have _hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 T) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hT
  have _hnull : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 T) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  have hμ_eq : uniformIntervalMeasure T = TauCeti.Probability.uniformMeasure 0 T := by
    rw [uniformIntervalMeasure_def, ite_eq_left hT, TauCeti.Probability.uniformMeasure_eq_smul,
      sub_zero]
  have htuple : (orderStatTuple (n := n)) = fun x i ↦ TauCeti.orderStatistic i x := by
    funext x i; rw [orderStatTuple_apply, TauCeti.orderStatistic_def]
  have hμ_Ioo : TauCeti.Probability.uniformMeasure 0 T =
      (ENNReal.ofReal T)⁻¹ • (volume : Measure ℝ).restrict (Ioo 0 T) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, restrict_Ioo_eq_restrict_Ioc]
  have hpi : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 T) =
      ((ENNReal.ofReal T)⁻¹ ^ n) • volume.restrict (univ.pi fun _ : Fin n ↦ Ioo 0 T) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp [hμ_Ioo, Measure.pi_pi, Finset.prod_mul_distrib]
  have hinter : {τ : Fin n → ℝ | StrictMono τ} ∩ (univ.pi fun _ : Fin n ↦ Ioo 0 T) =
      orderedSimplex n T := by ext τ; simp [orderedSimplex]
  rw [orderStatMeasure_def, htuple]; simp_rw [hμ_eq]
  rw [TauCeti.Probability.map_orderStatistics_pi, hpi, Measure.restrict_smul,
    Measure.restrict_restrict' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), hinter,
    Nat.cast_smul_eq_nsmul]

private lemma lintegral_eKernelPhase_eq_tsum_simplex {d : ℕ} {lam φ T : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) (p : PhaseSpace d)
    {g : PhaseSpace d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂(eKernelPhase (d := d) lam φ T p) =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lam * T)) * lam ^ n) *
        ∫⁻ τ in orderedSimplex n T,
          (∫⁻ q, g q ∂(eJumpCondKernel (d := d) φ T τ p)) ∂volume := by
  rw [eKernelPhase_apply,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable hg.aemeasurable,
    lintegral_countable']
  refine tsum_congr fun n ↦ ?_
  rw [eCountCondKernel_apply,
    Measure.lintegral_bind (measurable_eJumpCondKernel_curried φ T n p).aemeasurable
      hg.aemeasurable,
    orderStatMeasure_eq_smul_orderedSimplex n hT, lintegral_smul_measure, lintegral_smul_measure]
  have hr : ((lam * T).toNNReal : ℝ) = lam * T := Real.coe_toNNReal _ (mul_pos hlam hT).le
  rw [poissonMeasure_singleton, hr, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_natCast n.factorial, ← ENNReal.ofReal_inv_of_pos hT,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hT.le)]
  set I := ∫⁻ τ in orderedSimplex n T, (∫⁻ q, g q ∂eJumpCondKernel (d := d) φ T τ p) ∂volume
  have hw : ENNReal.ofReal (n.factorial : ℝ) * ENNReal.ofReal ((T⁻¹) ^ n) *
      ENNReal.ofReal (Real.exp (-(lam * T)) * (lam * T) ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal (Real.exp (-(lam * T)) * lam ^ n) := by
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hT.le) n))]
    congr 1
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hT_pow : (T⁻¹) ^ n * (lam * T) ^ n = lam ^ n := by
      rw [← mul_pow, show T⁻¹ * (lam * T) = lam * (T⁻¹ * T) by ring,
        inv_mul_cancel₀ hT.ne', mul_one]
    calc (n.factorial : ℝ) * (T⁻¹) ^ n *
          (Real.exp (-(lam * T)) * (lam * T) ^ n / (n.factorial : ℝ))
        = Real.exp (-(lam * T)) * ((T⁻¹) ^ n * (lam * T) ^ n) *
            ((n.factorial : ℝ) / (n.factorial : ℝ)) := by ring
      _ = Real.exp (-(lam * T)) * lam ^ n := by rw [hT_pow, div_self hfac_ne, mul_one]
  calc ENNReal.ofReal (n.factorial : ℝ) * (ENNReal.ofReal ((T⁻¹) ^ n) * I) *
          ENNReal.ofReal (Real.exp (-(lam * T)) * (lam * T) ^ n / (n.factorial : ℝ))
      = (ENNReal.ofReal (n.factorial : ℝ) * ENNReal.ofReal ((T⁻¹) ^ n) *
          ENNReal.ofReal (Real.exp (-(lam * T)) * (lam * T) ^ n / (n.factorial : ℝ))) * I := by
        ring
    _ = ENNReal.ofReal (Real.exp (-(lam * T)) * lam ^ n) * I := by rw [hw]

private lemma eKernelPhase_apply_eq_tsum_simplex {d : ℕ} {lam φ T : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) (p : PhaseSpace d)
    {A : Set (PhaseSpace d)} (hA : MeasurableSet A) :
    eKernelPhase (d := d) lam φ T p A =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lam * T)) * lam ^ n) *
        ∫⁻ τ in orderedSimplex n T, eJumpCondKernel (d := d) φ T τ p A ∂volume := by
  have hind (μ : Measure (PhaseSpace d)) : μ A = ∫⁻ q, A.indicator 1 q ∂μ :=
    (lintegral_indicator_one hA).symm
  rw [hind (eKernelPhase (d := d) lam φ T p),
    lintegral_eKernelPhase_eq_tsum_simplex hlam hT p (measurable_one.indicator hA)]
  exact tsum_congr fun n ↦ congrArg _ (lintegral_congr fun _ ↦ (hind _).symm)

private def splitChamber (t s : ℝ) (n k : ℕ) : Set (Fin n → ℝ) :=
  {τ : Fin n → ℝ | StrictMono τ ∧
    (∀ i : Fin n, i.1 < k → τ i ∈ Ioo 0 t) ∧ (∀ i : Fin n, k ≤ i.1 → τ i ∈ Ioo t (t + s))}

private lemma measurableSet_splitChamber (t s : ℝ) (n k : ℕ) :
    MeasurableSet (splitChamber t s n k) := by
  have heq : splitChamber t s n k = {τ : Fin n → ℝ | StrictMono τ} ∩
      (⋂ i : Fin n, if i.1 < k then (fun τ : Fin n → ℝ ↦ τ i) ⁻¹' Ioo 0 t
        else (fun τ : Fin n → ℝ ↦ τ i) ⁻¹' Ioo t (t + s)) := by
    ext τ; simp only [splitChamber, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · split_ifs with hi; exacts [h1 i hi, h2 i (not_lt.mp hi)]
    · simpa [hi] using h i
    · simpa [not_lt.mpr hi] using h i
  rw [heq]
  refine TauCeti.measurableSet_setOf_strictMono.inter (MeasurableSet.iInter fun i ↦ ?_)
  split_ifs <;> exact measurableSet_Ioo.preimage (measurable_pi_apply i)

private lemma preimage_shiftConcat_splitChamber (t s : ℝ) (n₁ n₂ : ℕ) :
    shiftConcatEquiv t n₁ n₂ ⁻¹' splitChamber t s (n₁ + n₂) n₁ =
      orderedSimplex n₁ t ×ˢ orderedSimplex n₂ s := by
  ext ⟨τ₁, τ₂⟩
  simp only [Set.mem_preimage, splitChamber, Set.mem_ofPred_eq, Set.mem_prod, orderedSimplex]
  constructor
  · rintro ⟨hmono, hlt, hge⟩
    refine ⟨⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩, ⟨fun a b hab ↦ ?_, fun j ↦ ?_⟩⟩
    · have h := hmono (show Fin.castAdd n₂ a < Fin.castAdd n₂ b by
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]; exact hab)
      rwa [shiftConcatEquiv_castAdd, shiftConcatEquiv_castAdd] at h
    · simpa [shiftConcatEquiv_castAdd] using hlt (Fin.castAdd n₂ i) i.isLt
    · have h := hmono (show Fin.natAdd n₁ a < Fin.natAdd n₁ b by
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; exact Nat.add_lt_add_left hab n₁)
      rw [shiftConcatEquiv_natAdd, shiftConcatEquiv_natAdd] at h; linarith
    · have h := hge (Fin.natAdd n₁ j) (by simp)
      rw [shiftConcatEquiv_natAdd, Set.mem_Ioo] at h; exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨hm1, hi1⟩, ⟨hm2, hi2⟩⟩
    have hval_lt : ∀ idx : Fin (n₁ + n₂), idx.1 < n₁ →
        shiftConcatEquiv t n₁ n₂ (τ₁, τ₂) idx ∈ Ioo 0 t := fun idx hidx ↦ by
      rw [show idx = Fin.castAdd n₂ ⟨idx.1, hidx⟩ from Fin.ext rfl, shiftConcatEquiv_castAdd]
      exact hi1 _
    have hval_ge : ∀ idx : Fin (n₁ + n₂), n₁ ≤ idx.1 →
        shiftConcatEquiv t n₁ n₂ (τ₁, τ₂) idx ∈ Ioo t (t + s) := fun idx hidx ↦ by
      let j : Fin n₂ := ⟨idx.1 - n₁, by omega⟩
      rw [show idx = Fin.natAdd n₁ j from Fin.ext (by simp [j]; omega), shiftConcatEquiv_natAdd]
      obtain ⟨h0, hs0⟩ := hi2 j; exact ⟨by linarith, by linarith⟩
    refine ⟨fun a b hab ↦ ?_, hval_lt, hval_ge⟩
    obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
    rcases sa with ia | ja <;> rcases sb with ib | jb
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left] at hab ⊢
      rw [shiftConcatEquiv_castAdd, shiftConcatEquiv_castAdd]
      exact hm1 (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hab; exact hab)
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        shiftConcatEquiv_castAdd, shiftConcatEquiv_natAdd]
      exact (hi1 ia).2.trans (by linarith [(hi2 jb).1])
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def] at hab
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hab; omega
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right] at hab ⊢
      rw [shiftConcatEquiv_natAdd, shiftConcatEquiv_natAdd]
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hab
      linarith [hm2 (Fin.lt_def.mpr (by omega) : ja < jb)]

private lemma lintegral_shiftConcat_simplex (t s : ℝ) (n₁ n₂ : ℕ)
    {F : (Fin (n₁ + n₂) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ τ₁ in orderedSimplex n₁ t,
        (∫⁻ τ₂ in orderedSimplex n₂ s, F (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) ∂volume) ∂volume =
      ∫⁻ τ in splitChamber t s (n₁ + n₂) n₁, F τ ∂volume := by
  let S₁ := orderedSimplex n₁ t; let S₂ := orderedSimplex n₂ s
  let C := splitChamber t s (n₁ + n₂) n₁; let Φ := shiftConcatEquiv t n₁ n₂
  have hS₁ := measurableSet_orderedSimplex n₁ t; have hS₂ := measurableSet_orderedSimplex n₂ s
  have hC := measurableSet_splitChamber t s (n₁ + n₂) n₁
  let G : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ≥0∞ := (S₁ ×ˢ S₂).indicator (F ∘ Φ)
  have hG : Measurable G := (hF.comp Φ.measurable).indicator (hS₁.prod hS₂)
  have hind_eq : ∀ τ₁ : Fin n₁ → ℝ,
      S₁.indicator (fun u₁ ↦ ∫⁻ τ₂, S₂.indicator (fun u₂ ↦ F (Φ (u₁, u₂))) τ₂ ∂volume) τ₁ =
        ∫⁻ τ₂, G (τ₁, τ₂) ∂(volume : Measure (Fin n₂ → ℝ)) := fun τ₁ ↦ by
    by_cases h1 : τ₁ ∈ S₁
    · simp only [Set.indicator_of_mem h1]; refine lintegral_congr fun τ₂ ↦ ?_
      by_cases h2 : τ₂ ∈ S₂ <;> simp [G, Set.mem_prod, h1, h2]
    · simp only [Set.indicator_of_notMem h1]
      have hz : ∀ τ₂ : Fin n₂ → ℝ, G (τ₁, τ₂) = 0 := fun τ₂ ↦ by simp [G, Set.mem_prod, h1]
      simp [hz]
  rw [← lintegral_indicator hS₁]; simp_rw [← lintegral_indicator hS₂]
  rw [lintegral_congr hind_eq, ← lintegral_prod (μ := (volume : Measure (Fin n₁ → ℝ)))
    (ν := (volume : Measure (Fin n₂ → ℝ))) G hG.aemeasurable]
  have hpre : ∀ z, G z =
      (splitChamber t s (n₁ + n₂) n₁).indicator F (shiftConcatEquiv t n₁ n₂ z) := fun z ↦ by
    dsimp only [G, S₁, S₂, Φ]; rw [← preimage_shiftConcat_splitChamber t s n₁ n₂]
    by_cases hz : shiftConcatEquiv t n₁ n₂ z ∈ splitChamber t s (n₁ + n₂) n₁ <;> simp [hz]
  rw [lintegral_congr hpre, (measurePreserving_shiftConcatEquiv t n₁ n₂).lintegral_comp
    (hF.indicator hC), lintegral_indicator hC]

private lemma chamber_lintegral_eq {d : ℕ} (φ t s : ℝ) {n n₁ n₂ : ℕ} (h : n₁ + n₂ = n)
    (p : PhaseSpace d) {A : Set (PhaseSpace d)} (hA : MeasurableSet A) :
    ∫⁻ τ₁ in orderedSimplex n₁ t,
        (∫⁻ τ₂ in orderedSimplex n₂ s,
          eJumpCondKernel (d := d) φ (t + s)
            (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p A ∂volume) ∂volume =
      ∫⁻ τ in splitChamber t s n n₁, eJumpCondKernel (d := d) φ (t + s) τ p A ∂volume := by
  subst h
  exact lintegral_shiftConcat_simplex t s n₁ n₂
    ((Measure.measurable_coe hA).comp (measurable_eJumpCondKernel_curried φ (t + s) (n₁ + n₂) p))

private lemma sum_splitChamber_lintegral {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (n : ℕ)
    {F : (Fin n → ℝ) → ℝ≥0∞} :
    (∑ k : Fin (n + 1), ∫⁻ τ in splitChamber t s n k.1, F τ ∂volume) =
      ∫⁻ τ in orderedSimplex n (t + s), F τ ∂volume := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      (fun k : Fin (n + 1) ↦ splitChamber t s n k.1) := by
    intro k₁ _ k₂ _ hne; refine Set.disjoint_left.mpr fun τ h1 h2 ↦ ?_
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · linarith [(h1.2.2 ⟨k₁.1, by omega⟩ le_rfl).1, (h2.2.1 ⟨k₁.1, by omega⟩ hlt).2]
    · exact hne (Fin.ext heq)
    · linarith [(h1.2.1 ⟨k₂.1, by omega⟩ hgt).2, (h2.2.2 ⟨k₂.1, by omega⟩ le_rfl).1]
  rw [← lintegral_biUnion_finset hdisj (fun k _ ↦ measurableSet_splitChamber t s n k.1)]
  have hU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), splitChamber t s n k.1) =
      ⋃ k : Fin (n + 1), splitChamber t s n k.1 := by simp
  rw [hU_eq]; set U := ⋃ k : Fin (n + 1), splitChamber t s n k.1
  have hsub : U ⊆ orderedSimplex n (t + s) := by
    rintro τ ⟨_, ⟨k, rfl⟩, hmono, hlt, hge⟩; refine ⟨hmono, fun i ↦ ?_⟩
    by_cases hi : i.1 < k.1
    · obtain ⟨h0, hit⟩ := hlt i hi; exact ⟨h0, by linarith⟩
    · obtain ⟨hti, hits⟩ := hge i (not_lt.mp hi); exact ⟨by linarith, hits⟩
  have hdiff_sub : orderedSimplex n (t + s) \ U ⊆ ⋃ i : Fin n, {τ : Fin n → ℝ | τ i = t} := by
    rintro τ ⟨⟨hmono, hIoo⟩, hnotU⟩; rw [Set.mem_iUnion]; by_contra! hne
    let k_val : ℕ := #{j : Fin n | τ j < t}
    let k : Fin (n + 1) := ⟨k_val, Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
    have hiff : ∀ i : Fin n, i.1 < k.1 ↔ τ i < t := fun _ ↦
      Tuple.lt_card_lt_iff_apply_lt_of_monotone hmono.monotone
    refine hnotU (Set.mem_iUnion.mpr ⟨k, hmono, fun i hi ↦ ⟨(hIoo i).1, (hiff i).mp hi⟩,
      fun i hi ↦ ?_⟩)
    have hge_t : t ≤ τ i := not_lt.mp ((not_iff_not.mpr (hiff i)).mp (not_lt.mpr hi))
    have hne_i : τ i ≠ t := hne i
    exact ⟨lt_of_le_of_ne hge_t hne_i.symm, (hIoo i).2⟩
  have hnull_union : (volume : Measure (Fin n → ℝ))
      (⋃ i : Fin n, {τ : Fin n → ℝ | τ i = t}) = 0 :=
    measure_iUnion_null fun i ↦ by
      rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin n ↦ (volume : Measure ℝ)) i t
  have hae : U =ᵐ[volume] orderedSimplex n (t + s) :=
    ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub ▸ Subset.rfl) measure_empty,
      measure_mono_null hdiff_sub hnull_union⟩
  rw [Measure.restrict_congr_set hae]

private lemma eCountCondKernel_zero_count {d : ℕ} (φ u : ℝ) (p : PhaseSpace d) :
    eCountCondKernel (d := d) φ u 0 p = Measure.dirac (p.1 + u • p.2, p.2) := by
  have hord : orderStatMeasure 0 u = Measure.dirac (default : Fin 0 → ℝ) := by
    ext A hA; by_cases h : (default : Fin 0 → ℝ) ∈ A
    · have hA1 : A = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x default ▸ h
      simp [hA1]
    · have hA0 : A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hm ↦ h (Subsingleton.elim x default ▸ hm)
      simp [hA0]
  have hstep : ∀ Z : Fin 0 → EuclideanSpace ℝ (Fin d),
      eJumpStep φ u (default : Fin 0 → ℝ) p Z = (p.1 + u • p.2, p.2) := fun Z ↦ by
    rw [eJumpStep_def, coeffA_def, coeffB_def]; simp [jumpSpacing_def]
  rw [eCountCondKernel_apply, hord,
    Measure.dirac_bind (measurable_eJumpCondKernel_curried φ u 0 p), eJumpCondKernel_apply]
  simp_rw [hstep]; simp

private lemma eKernelPhase_comp_inner_n1 {d : ℕ} {lam φ s t : ℝ}
    (hlam_pos : 0 < lam) (hs_pos : 0 < s) (p : PhaseSpace d)
    {A : Set (PhaseSpace d)} (hA : MeasurableSet A) (n₁ : ℕ) :
    ENNReal.ofReal (Real.exp (-(lam * t)) * lam ^ n₁) *
        (∫⁻ τ₁ in orderedSimplex n₁ t,
          (∫⁻ q, eKernelPhase (d := d) lam φ s q A ∂eJumpCondKernel (d := d) φ t τ₁ p) ∂volume) =
      ∑' n₂ : ℕ, ENNReal.ofReal (Real.exp (-(lam * (t + s))) * lam ^ (n₁ + n₂)) *
        ∫⁻ τ₁ in orderedSimplex n₁ t,
          (∫⁻ τ₂ in orderedSimplex n₂ s,
            eJumpCondKernel (d := d) φ (t + s)
              (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p A ∂volume) ∂volume := by
  have h_tau1 (τ₁ : Fin n₁ → ℝ) :
      ∫⁻ q, eKernelPhase (d := d) lam φ s q A ∂eJumpCondKernel (d := d) φ t τ₁ p =
        ∑' n₂ : ℕ, ENNReal.ofReal (Real.exp (-(lam * s)) * lam ^ n₂) *
          ∫⁻ τ₂ in orderedSimplex n₂ s,
            eJumpCondKernel (d := d) φ (t + s)
              (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p A ∂volume := by
    simp_rw [eKernelPhase_apply_eq_tsum_simplex hlam_pos hs_pos _ hA]
    have hm_q (n₂ : ℕ) : Measurable (fun q : PhaseSpace d ↦
        ENNReal.ofReal (Real.exp (-(lam * s)) * lam ^ n₂) * ∫⁻ τ₂ in orderedSimplex n₂ s,
          eJumpCondKernel (d := d) φ s τ₂ q A ∂volume) :=
      ((measurable_eJumpCondKernel_apply (d := d) φ s n₂ hA).lintegral_prod_left').const_mul _
    rw [lintegral_tsum fun n₂ ↦ (hm_q n₂).aemeasurable]
    refine tsum_congr fun n₂ ↦ ?_
    rw [lintegral_const_mul _
      (measurable_eJumpCondKernel_apply (d := d) φ s n₂ hA).lintegral_prod_left']
    congr 1
    rw [lintegral_lintegral_swap
      (μ := eJumpCondKernel (d := d) φ t τ₁ p) (ν := volume.restrict (orderedSimplex n₂ s))
      (f := fun q τ₂ ↦ eJumpCondKernel (d := d) φ s τ₂ q A)
      ((measurable_eJumpCondKernel_apply (d := d) φ s n₂ hA).comp
        (measurable_snd.prodMk measurable_fst)).aemeasurable]
    exact lintegral_congr fun τ₂ ↦ lintegral_eJumpCondKernel_comp φ t s τ₁ τ₂ p hA
  simp_rw [h_tau1]
  have hm_int (n₂ : ℕ) : Measurable (fun τ₁ : Fin n₁ → ℝ ↦
      ∫⁻ τ₂ in orderedSimplex n₂ s,
        eJumpCondKernel (d := d) φ (t + s)
          (shiftConcatEquiv t n₁ n₂ (τ₁, τ₂)) p A ∂volume) := by
    let F : (Fin (n₁ + n₂) → ℝ) → ℝ≥0∞ := fun τ ↦ eJumpCondKernel (d := d) φ (t + s) τ p A
    have hF : Measurable F := (Measure.measurable_coe hA).comp
      (measurable_eJumpCondKernel_curried φ (t + s) (n₁ + n₂) p)
    have hjoint : Measurable (fun r : (Fin n₂ → ℝ) × (Fin n₁ → ℝ) ↦
        F (shiftConcatEquiv t n₁ n₂ (Prod.swap r))) :=
      hF.comp ((shiftConcatEquiv t n₁ n₂).measurable.comp measurable_swap)
    exact @Measurable.lintegral_prod_left' _ _ _ _
      (volume.restrict (orderedSimplex n₂ s)) _ _ hjoint
  rw [lintegral_tsum fun n₂ ↦ ((hm_int n₂).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n₂ ↦ ?_
  rw [lintegral_const_mul _ (hm_int n₂), ← mul_assoc]; congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [mul_add, neg_add, Real.exp_add, pow_add]; ring

/-- **Chapman–Kolmogorov semigroup law for `eKernelPhase`**: for `0 ≤ lam`, `0 ≤ s`, and `0 ≤ t`,
composing `eKernelPhase lam φ s` after `eKernelPhase lam φ t` equals
`eKernelPhase lam φ (s + t)`. -/
theorem eKernelPhase_comp {d : ℕ} {lam φ s t : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eKernelPhase (d := d) lam φ s ∘ₖ eKernelPhase (d := d) lam φ t =
      eKernelPhase (d := d) lam φ (s + t) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · ext p : 1
    have h0 (u : ℝ) (q : PhaseSpace d) :
        eKernelPhase (d := d) 0 φ u q = Measure.dirac (q.1 + u • q.2, q.2) := by
      rw [eKernelPhase_apply, zero_mul, Real.toNNReal_zero,
        TauCeti.Probability.poissonMeasure_zero, Measure.dirac_bind Measurable.of_discrete,
        eCountCondKernel_zero_count]
    rw [Kernel.comp_apply, h0 t p, Measure.dirac_bind (eKernelPhase 0 φ s).measurable,
      h0 s, h0 (s + t) p]
    congr 1; ext <;> simp [add_smul]; ring
  · rw [add_comm s t]; ext p A hA
    rw [Kernel.comp_apply' _ _ _ hA,
      lintegral_eKernelPhase_eq_tsum_simplex hlam_pos ht_pos p
        ((eKernelPhase lam φ s).measurable_coe hA),
      eKernelPhase_apply_eq_tsum_simplex hlam_pos (add_pos ht_pos hs_pos) p hA]
    simp_rw [eKernelPhase_comp_inner_n1 hlam_pos hs_pos p hA]
    let antiEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, k⟩ ↦ (k.1, n - k.1)
        invFun := fun ⟨n₁, n₂⟩ ↦ ⟨n₁ + n₂, ⟨n₁, by omega⟩⟩
        left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
          dsimp
          generalize hm : n - k = m
          obtain rfl : n = k + m := by omega
          rfl
        right_inv := fun ⟨n₁, n₂⟩ ↦ by ext <;> dsimp; omega }
    rw [← tsum_prod, ← antiEquiv.tsum_eq, tsum_sigma']
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    have hterm (k : Fin (n + 1)) :
        ENNReal.ofReal (Real.exp (-(lam * (t + s))) * lam ^ (k.1 + (n - k.1))) *
          (∫⁻ τ₁ in orderedSimplex k.1 t,
            (∫⁻ τ₂ in orderedSimplex (n - k.1) s,
              eJumpCondKernel (d := d) φ (t + s)
                (shiftConcatEquiv t k.1 (n - k.1) (τ₁, τ₂)) p A ∂volume) ∂volume) =
          ENNReal.ofReal (Real.exp (-(lam * (t + s))) * lam ^ n) *
            ∫⁻ τ in splitChamber t s n k.1,
              eJumpCondKernel (d := d) φ (t + s) τ p A ∂volume := by
      have hk : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)
      rw [chamber_lintegral_eq φ t s hk p hA, hk]
    refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
    rw [← Finset.mul_sum, sum_splitChamber_lintegral ht_pos hs_pos n]

/-- **Chapman–Kolmogorov semigroup law for `eKernel`** on `RegimeState d m`. -/
theorem eKernel_comp {d m : ℕ} {lam φ s t : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eKernel (d := d) (m := m) lam φ s ∘ₖ eKernel (d := d) (m := m) lam φ t =
      eKernel (d := d) (m := m) lam φ (s + t) := by
  rw [eKernel_def, eKernel_def, eKernel_def, Kernel.parallelComp_comp_parallelComp,
    eKernelPhase_comp hlam hs ht, Kernel.id_comp]

private lemma markovStepOp_comp_of_integrable {E : Type*} [MeasurableSpace E]
    (η κ : Kernel E E) {f : E → ℝ} {x : E} (hf : Integrable f ((η ∘ₖ κ) x)) :
    markovStepOp (η ∘ₖ κ) f x = markovStepOp κ (markovStepOp η f) x := by
  rw [markovStepOp_apply, Kernel.integral_comp hf]; rfl

/-- Semigroup property of `markovStepOp (eKernelPhase lam φ ·)` on `(s + t)`-integrable
observables. -/
theorem markovStepOp_eKernelPhase_add_of_integrable {d : ℕ} {lam φ s t : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) {f : PhaseSpace d → ℝ} {p : PhaseSpace d}
    (hf : Integrable f (eKernelPhase (d := d) lam φ (s + t) p)) :
    markovStepOp (eKernelPhase (d := d) lam φ (s + t)) f p =
      markovStepOp (eKernelPhase (d := d) lam φ t)
        (markovStepOp (eKernelPhase (d := d) lam φ s) f) p := by
  rw [← eKernelPhase_comp (d := d) (φ := φ) hlam hs ht] at hf ⊢
  exact markovStepOp_comp_of_integrable _ _ hf

/-- Semigroup property of `markovStepOp (eKernelPhase lam φ ·)` on bounded measurable
observables. -/
theorem markovStepOp_eKernelPhase_add {d : ℕ} {lam φ s t : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) {f : PhaseSpace d → ℝ}
    (hf : IsBoundedMeasurable f) (p : PhaseSpace d) :
    markovStepOp (eKernelPhase (d := d) lam φ (s + t)) f p =
      markovStepOp (eKernelPhase (d := d) lam φ t)
        (markovStepOp (eKernelPhase (d := d) lam φ s) f) p :=
  markovStepOp_eKernelPhase_add_of_integrable hlam hs ht hf.integrable_finite

/-- Semigroup property of `markovStepOp (eKernel lam φ ·)` on `(s + t)`-integrable observables. -/
theorem markovStepOp_eKernel_add_of_integrable {d m : ℕ} {lam φ s t : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) {f : RegimeState d m → ℝ} {z : RegimeState d m}
    (hf : Integrable f (eKernel (d := d) (m := m) lam φ (s + t) z)) :
    markovStepOp (eKernel (d := d) (m := m) lam φ (s + t)) f z =
      markovStepOp (eKernel (d := d) (m := m) lam φ t)
        (markovStepOp (eKernel (d := d) (m := m) lam φ s) f) z := by
  rw [← eKernel_comp (d := d) (m := m) (φ := φ) hlam hs ht] at hf ⊢
  exact markovStepOp_comp_of_integrable _ _ hf

/-- Semigroup property of `markovStepOp (eKernel lam φ ·)` on bounded measurable observables. -/
theorem markovStepOp_eKernel_add {d m : ℕ} {lam φ s t : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t) {f : RegimeState d m → ℝ}
    (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (eKernel (d := d) (m := m) lam φ (s + t)) f z =
      markovStepOp (eKernel (d := d) (m := m) lam φ t)
        (markovStepOp (eKernel (d := d) (m := m) lam φ s) f) z :=
  markovStepOp_eKernel_add_of_integrable hlam hs ht hf.integrable_finite

end EStepSemigroup

/-! ### 2. Two-Stage `[EBE]` and `[BEB]` Kernels -/

section TwoStageSplitting

private lemma markovStepOp_comp3_of_integrable {E : Type*} [MeasurableSpace E]
    (κ₃ κ₂ κ₁ : Kernel E E)
    {f : E → ℝ} {x : E} (hf : Integrable f ((κ₃ ∘ₖ κ₂ ∘ₖ κ₁) x)) :
    markovStepOp (κ₃ ∘ₖ κ₂ ∘ₖ κ₁) f x =
      markovStepOp κ₁ (markovStepOp κ₂ (markovStepOp κ₃ f)) x := by
  rw [markovStepOp_comp_of_integrable (κ₃ ∘ₖ κ₂) κ₁ hf]
  refine markovStepOp_congr κ₁ ?_
  filter_upwards [hf.ae_of_comp] with y hy using markovStepOp_comp_of_integrable κ₃ κ₂ hy

private lemma markovStepOp_comp5_of_integrable {E : Type*} [MeasurableSpace E]
    (κ₅ κ₄ κ₃ κ₂ κ₁ : Kernel E E)
    {f : E → ℝ} {x : E} (hf : Integrable f ((κ₅ ∘ₖ κ₄ ∘ₖ κ₃ ∘ₖ κ₂ ∘ₖ κ₁) x)) :
    markovStepOp (κ₅ ∘ₖ κ₄ ∘ₖ κ₃ ∘ₖ κ₂ ∘ₖ κ₁) f x =
      markovStepOp κ₁
        (markovStepOp κ₂ (markovStepOp κ₃ (markovStepOp κ₄ (markovStepOp κ₅ f)))) x := by
  rw [markovStepOp_comp_of_integrable (κ₅ ∘ₖ κ₄ ∘ₖ κ₃ ∘ₖ κ₂) κ₁ hf]
  refine markovStepOp_congr κ₁ ?_
  filter_upwards [hf.ae_of_comp] with x₁ hx₁
  rw [markovStepOp_comp_of_integrable (κ₅ ∘ₖ κ₄ ∘ₖ κ₃) κ₂ hx₁]
  refine markovStepOp_congr κ₂ ?_
  filter_upwards [hx₁.ae_of_comp] with x₂ hx₂ using markovStepOp_comp3_of_integrable κ₅ κ₄ κ₃ hx₂

private lemma measurableEmbedding_prodMk_regime {d m : ℕ} (i : Fin m) :
    MeasurableEmbedding (fun q : PhaseSpace d ↦ (q, i)) where
  injective _ _ hq := (Prod.ext_iff.mp hq).1
  measurable := measurable_id.prodMk measurable_const
  measurableSet_image' s hs := by
    convert hs.prod (measurableSet_singleton i); ext ⟨q, j⟩; simp [Prod.ext_iff, eq_comm]

private lemma prod_dirac_eq_map_prodMk {d m : ℕ} (μ : Measure (PhaseSpace d)) (i : Fin m) :
    μ.prod (Measure.dirac i) = μ.map (fun q : PhaseSpace d ↦ (q, i)) := by
  ext s hs
  let emb : PhaseSpace d → RegimeState d m := fun q ↦ (q, i)
  have hemb : Measurable emb := measurable_id.prodMk measurable_const
  rw [Measure.prod_apply hs, Measure.map_apply hemb hs,
    ← lintegral_indicator_one (hs.preimage hemb)]
  refine lintegral_congr fun q ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
  by_cases hq : (q, i) ∈ s <;> simp [emb, hq]

private lemma bind_prod_dirac_of_slice {d m : ℕ} (μ : Measure (PhaseSpace d)) (i : Fin m)
    (κ : Kernel (RegimeState d m) (RegimeState d m))
    (κ₀ : Kernel (PhaseSpace d) (PhaseSpace d))
    (hκ : ∀ q : PhaseSpace d, κ (q, i) = (κ₀ q).prod (Measure.dirac i)) :
    (μ.prod (Measure.dirac i)).bind κ = (μ.bind κ₀).prod (Measure.dirac i) := by
  let emb : PhaseSpace d → RegimeState d m := fun q ↦ (q, i)
  have hemb : Measurable emb := measurable_id.prodMk measurable_const
  rw [prod_dirac_eq_map_prodMk μ i, prod_dirac_eq_map_prodMk (μ.bind κ₀) i,
    Measure.bind_map hemb.aemeasurable κ.aemeasurable,
    Measure.map_bind κ₀.aemeasurable hemb.aemeasurable]
  congr 1; funext q; dsimp only [emb]; rw [hκ q, prod_dirac_eq_map_prodMk]

private lemma bKernel_apply_prod_dirac {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (q : PhaseSpace d) (i : Fin m) :
    bKernel U t (q, i) = (bKernelPhase (U i) t q).prod (Measure.dirac i) := by
  rw [bKernel_apply, bSwitchMap_apply, bKernelPhase_apply, Measure.dirac_prod_dirac]

section PhaseTwoStage

variable {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- At `h = 0`, `ebePhaseKernel` reduces to `Kernel.id`. -/
@[simp] theorem ebePhaseKernel_zero (lam φ : ℝ) : ebePhaseKernel U₀ lam φ 0 = Kernel.id := by
  simp [ebePhaseKernel_def]

/-- Three-stage operator factorization of `markovStepOp (ebePhaseKernel U₀ lam φ h)` on integrable
observables. -/
theorem markovStepOp_ebePhaseKernel_of_integrable (lam φ h : ℝ)
    {f : PhaseSpace d → ℝ} {p : PhaseSpace d} (hf : Integrable f (ebePhaseKernel U₀ lam φ h p)) :
    markovStepOp (ebePhaseKernel U₀ lam φ h) f p =
      markovStepOp (eKernelPhase lam φ (h / 2))
        (markovStepOp (bKernelPhase U₀ h) (markovStepOp (eKernelPhase lam φ (h / 2)) f)) p := by
  rw [ebePhaseKernel_def] at hf ⊢; exact markovStepOp_comp3_of_integrable _ _ _ hf

/-- Three-stage operator factorization of `markovStepOp (ebePhaseKernel U₀ lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_ebePhaseKernel (lam φ h : ℝ) {f : PhaseSpace d → ℝ}
    (hf : IsBoundedMeasurable f) (p : PhaseSpace d) :
    markovStepOp (ebePhaseKernel U₀ lam φ h) f p =
      markovStepOp (eKernelPhase lam φ (h / 2))
        (markovStepOp (bKernelPhase U₀ h) (markovStepOp (eKernelPhase lam φ (h / 2)) f)) p :=
  markovStepOp_ebePhaseKernel_of_integrable U₀ lam φ h hf.integrable_finite

/-- One-step `[BEB]` Markov kernel on `PhaseSpace d` (`B_{h/2}` → `E_h` → `B_{h/2}`). -/
def bebPhaseKernel (lam φ h : ℝ) : Kernel (PhaseSpace d) (PhaseSpace d) :=
  bKernelPhase U₀ (h / 2) ∘ₖ eKernelPhase lam φ h ∘ₖ bKernelPhase U₀ (h / 2)
/-- Definitional unfolding of `bebPhaseKernel`. -/
theorem bebPhaseKernel_def (lam φ h : ℝ) :
    bebPhaseKernel U₀ lam φ h =
      bKernelPhase U₀ (h / 2) ∘ₖ eKernelPhase lam φ h ∘ₖ bKernelPhase U₀ (h / 2) := rfl
/-- `bebPhaseKernel U₀ lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelBebPhaseKernel (lam φ h : ℝ) :
    IsMarkovKernel (bebPhaseKernel U₀ lam φ h) := by rw [bebPhaseKernel_def]; infer_instance
/-- At `h = 0`, `bebPhaseKernel` reduces to `Kernel.id`. -/
@[simp] theorem bebPhaseKernel_zero (lam φ : ℝ) : bebPhaseKernel U₀ lam φ 0 = Kernel.id := by
  simp [bebPhaseKernel_def]

/-- Three-stage operator factorization of `markovStepOp (bebPhaseKernel U₀ lam φ h)` on integrable
observables. -/
theorem markovStepOp_bebPhaseKernel_of_integrable (lam φ h : ℝ)
    {f : PhaseSpace d → ℝ} {p : PhaseSpace d} (hf : Integrable f (bebPhaseKernel U₀ lam φ h p)) :
    markovStepOp (bebPhaseKernel U₀ lam φ h) f p =
      markovStepOp (bKernelPhase U₀ (h / 2))
        (markovStepOp (eKernelPhase lam φ h) (markovStepOp (bKernelPhase U₀ (h / 2)) f)) p := by
  rw [bebPhaseKernel_def] at hf ⊢; exact markovStepOp_comp3_of_integrable _ _ _ hf

/-- Three-stage operator factorization of `markovStepOp (bebPhaseKernel U₀ lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_bebPhaseKernel (lam φ h : ℝ) {f : PhaseSpace d → ℝ}
    (hf : IsBoundedMeasurable f) (p : PhaseSpace d) :
    markovStepOp (bebPhaseKernel U₀ lam φ h) f p =
      markovStepOp (bKernelPhase U₀ (h / 2))
        (markovStepOp (eKernelPhase lam φ h) (markovStepOp (bKernelPhase U₀ (h / 2)) f)) p :=
  markovStepOp_bebPhaseKernel_of_integrable U₀ lam φ h hf.integrable_finite

end PhaseTwoStage

section RegimeTwoStage

variable {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Regime-indexed `[EBE]` Markov kernel on `RegimeState d m` (`E_{h/2}` → `B_h` → `E_{h/2}`). -/
def ebeKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ eKernel lam φ (h / 2)
/-- Definitional unfolding of `ebeKernel`. -/
theorem ebeKernel_def (lam φ h : ℝ) :
    ebeKernel U lam φ h = eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ eKernel lam φ (h / 2) := rfl
/-- `ebeKernel U lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelEbeKernel (lam φ h : ℝ) :
    IsMarkovKernel (ebeKernel U lam φ h) := by rw [ebeKernel_def]; infer_instance
/-- At `h = 0`, `ebeKernel` reduces to `Kernel.id`. -/
@[simp] theorem ebeKernel_zero (lam φ : ℝ) : ebeKernel U lam φ 0 = Kernel.id := by
  simp [ebeKernel_def]

/-- On each regime slice `(p, i)`, `ebeKernel` acts as `ebePhaseKernel (U i)` tensored with
`Measure.dirac i`. -/
theorem ebeKernel_apply_eq_ebePhaseKernel (lam φ h : ℝ) (p : PhaseSpace d) (i : Fin m) :
    ebeKernel U lam φ h (p, i) = (ebePhaseKernel (U i) lam φ h p).prod (Measure.dirac i) := by
  rw [ebeKernel_def, ebePhaseKernel_def, Kernel.comp_assoc, Kernel.comp_assoc,
    Kernel.comp_apply, Kernel.comp_apply, Kernel.comp_apply, Kernel.comp_apply, eKernel_apply,
    bind_prod_dirac_of_slice _ i (bKernel U h) (bKernelPhase (U i) h)
      (fun q ↦ bKernel_apply_prod_dirac U h q i),
    bind_prod_dirac_of_slice _ i (eKernel lam φ (h / 2)) (eKernelPhase lam φ (h / 2))
      (fun q ↦ eKernel_apply lam φ (h / 2) q i)]

/-- `markovStepOp (ebeKernel U lam φ h)` reduces slicewise to
`markovStepOp (ebePhaseKernel (U i) lam φ h)`. -/
theorem markovStepOp_ebeKernel_eq_ebePhaseKernel (lam φ h : ℝ) (f : RegimeState d m → ℝ)
    (p : PhaseSpace d) (i : Fin m) :
    markovStepOp (ebeKernel U lam φ h) f (p, i) =
      markovStepOp (ebePhaseKernel (U i) lam φ h) (fun q ↦ f (q, i)) p := by
  rw [markovStepOp_apply, markovStepOp_apply, ebeKernel_apply_eq_ebePhaseKernel,
    prod_dirac_eq_map_prodMk, (measurableEmbedding_prodMk_regime i).integral_map]

/-- Three-stage operator factorization of `markovStepOp (ebeKernel U lam φ h)` on integrable
observables. -/
theorem markovStepOp_ebeKernel_of_integrable (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} {z : RegimeState d m} (hf : Integrable f (ebeKernel U lam φ h z)) :
    markovStepOp (ebeKernel U lam φ h) f z =
      markovStepOp (eKernel lam φ (h / 2))
        (markovStepOp (bKernel U h) (markovStepOp (eKernel lam φ (h / 2)) f)) z := by
  rw [ebeKernel_def] at hf ⊢; exact markovStepOp_comp3_of_integrable _ _ _ hf

/-- Three-stage operator factorization of `markovStepOp (ebeKernel U lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_ebeKernel (lam φ h : ℝ) {f : RegimeState d m → ℝ}
    (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (ebeKernel U lam φ h) f z =
      markovStepOp (eKernel lam φ (h / 2))
        (markovStepOp (bKernel U h) (markovStepOp (eKernel lam φ (h / 2)) f)) z :=
  markovStepOp_ebeKernel_of_integrable U lam φ h hf.integrable_finite

/-- Regime-indexed `[BEB]` Markov kernel on `RegimeState d m` (`B_{h/2}` → `E_h` → `B_{h/2}`). -/
def bebKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  bKernel U (h / 2) ∘ₖ eKernel lam φ h ∘ₖ bKernel U (h / 2)
/-- Definitional unfolding of `bebKernel`. -/
theorem bebKernel_def (lam φ h : ℝ) :
    bebKernel U lam φ h = bKernel U (h / 2) ∘ₖ eKernel lam φ h ∘ₖ bKernel U (h / 2) := rfl
/-- `bebKernel U lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelBebKernel (lam φ h : ℝ) :
    IsMarkovKernel (bebKernel U lam φ h) := by rw [bebKernel_def]; infer_instance
/-- At `h = 0`, `bebKernel` reduces to `Kernel.id`. -/
@[simp] theorem bebKernel_zero (lam φ : ℝ) : bebKernel U lam φ 0 = Kernel.id := by
  simp [bebKernel_def]

/-- On each regime slice `(p, i)`, `bebKernel` acts as `bebPhaseKernel (U i)` tensored with
`Measure.dirac i`. -/
theorem bebKernel_apply_eq_bebPhaseKernel (lam φ h : ℝ) (p : PhaseSpace d) (i : Fin m) :
    bebKernel U lam φ h (p, i) = (bebPhaseKernel (U i) lam φ h p).prod (Measure.dirac i) := by
  rw [bebKernel_def, bebPhaseKernel_def, Kernel.comp_assoc, Kernel.comp_assoc,
    Kernel.comp_apply, Kernel.comp_apply, Kernel.comp_apply, Kernel.comp_apply,
    bKernel_apply_prod_dirac,
    bind_prod_dirac_of_slice _ i (eKernel lam φ h) (eKernelPhase lam φ h)
      (fun q ↦ eKernel_apply lam φ h q i),
    bind_prod_dirac_of_slice _ i (bKernel U (h / 2)) (bKernelPhase (U i) (h / 2))
      (fun q ↦ bKernel_apply_prod_dirac U (h / 2) q i)]

/-- `markovStepOp (bebKernel U lam φ h)` reduces slicewise to
`markovStepOp (bebPhaseKernel (U i) lam φ h)`. -/
theorem markovStepOp_bebKernel_eq_bebPhaseKernel (lam φ h : ℝ) (f : RegimeState d m → ℝ)
    (p : PhaseSpace d) (i : Fin m) :
    markovStepOp (bebKernel U lam φ h) f (p, i) =
      markovStepOp (bebPhaseKernel (U i) lam φ h) (fun q ↦ f (q, i)) p := by
  rw [markovStepOp_apply, markovStepOp_apply, bebKernel_apply_eq_bebPhaseKernel,
    prod_dirac_eq_map_prodMk, (measurableEmbedding_prodMk_regime i).integral_map]

/-- Three-stage operator factorization of `markovStepOp (bebKernel U lam φ h)` on integrable
observables. -/
theorem markovStepOp_bebKernel_of_integrable (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} {z : RegimeState d m} (hf : Integrable f (bebKernel U lam φ h z)) :
    markovStepOp (bebKernel U lam φ h) f z =
      markovStepOp (bKernel U (h / 2))
        (markovStepOp (eKernel lam φ h) (markovStepOp (bKernel U (h / 2)) f)) z := by
  rw [bebKernel_def] at hf ⊢; exact markovStepOp_comp3_of_integrable _ _ _ hf

/-- Three-stage operator factorization of `markovStepOp (bebKernel U lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_bebKernel (lam φ h : ℝ) {f : RegimeState d m → ℝ}
    (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (bebKernel U lam φ h) f z =
      markovStepOp (bKernel U (h / 2))
        (markovStepOp (eKernel lam φ h) (markovStepOp (bKernel U (h / 2)) f)) z :=
  markovStepOp_bebKernel_of_integrable U lam φ h hf.integrable_finite

end RegimeTwoStage

end TwoStageSplitting

/-! ### 3. All Six Symmetric `[E, B, S]` Splitting Kernels on `RegimeState d m` -/

section SymmetricSplittingSchemes

section ExplicitQ

variable {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
  (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
  (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))

/-- Symmetric `[SEBES]` kernel (`S_{h/2}` → `E_{h/2}` → `B_h` → `E_{h/2}` → `S_{h/2}`). -/
def sebesKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ
    eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm (h / 2)
/-- Definitional unfolding of `sebesKernel`. -/
theorem sebesKernel_def (lam φ h : ℝ) : sebesKernel U Q hQm lam φ h =
    sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ
      eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm (h / 2) := rfl
/-- `sebesKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelSebesKernel (lam φ h : ℝ) :
    IsMarkovKernel (sebesKernel U Q hQm lam φ h) := by rw [sebesKernel_def]; infer_instance
/-- At `h = 0`, `sebesKernel` reduces to `Kernel.id`. -/
@[simp] theorem sebesKernel_zero (lam φ : ℝ) : sebesKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [sebesKernel_def]

/-- Symmetric `[SBEBS]` kernel (`S_{h/2}` → `B_{h/2}` → `E_h` → `B_{h/2}` → `S_{h/2}`). -/
def sbebsKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  sKernel Q hQm (h / 2) ∘ₖ bKernel U (h / 2) ∘ₖ eKernel lam φ h ∘ₖ
    bKernel U (h / 2) ∘ₖ sKernel Q hQm (h / 2)
/-- Definitional unfolding of `sbebsKernel`. -/
theorem sbebsKernel_def (lam φ h : ℝ) : sbebsKernel U Q hQm lam φ h =
    sKernel Q hQm (h / 2) ∘ₖ bKernel U (h / 2) ∘ₖ eKernel lam φ h ∘ₖ
      bKernel U (h / 2) ∘ₖ sKernel Q hQm (h / 2) := rfl
/-- `sbebsKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelSbebsKernel (lam φ h : ℝ) :
    IsMarkovKernel (sbebsKernel U Q hQm lam φ h) := by rw [sbebsKernel_def]; infer_instance
/-- At `h = 0`, `sbebsKernel` reduces to `Kernel.id`. -/
@[simp] theorem sbebsKernel_zero (lam φ : ℝ) : sbebsKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [sbebsKernel_def]

/-- Symmetric `[BESEB]` kernel (`B_{h/2}` → `E_{h/2}` → `S_h` → `E_{h/2}` → `B_{h/2}`). -/
def besebKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm h ∘ₖ
    eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2)
/-- Definitional unfolding of `besebKernel`. -/
theorem besebKernel_def (lam φ h : ℝ) : besebKernel U Q hQm lam φ h =
    bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm h ∘ₖ
      eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2) := rfl
/-- `besebKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelBesebKernel (lam φ h : ℝ) :
    IsMarkovKernel (besebKernel U Q hQm lam φ h) := by rw [besebKernel_def]; infer_instance
/-- At `h = 0`, `besebKernel` reduces to `Kernel.id`. -/
@[simp] theorem besebKernel_zero (lam φ : ℝ) : besebKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [besebKernel_def]

/-- Symmetric `[BSESB]` kernel (`B_{h/2}` → `S_{h/2}` → `E_h` → `S_{h/2}` → `B_{h/2}`). -/
def bsesbKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  bKernel U (h / 2) ∘ₖ sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ h ∘ₖ
    sKernel Q hQm (h / 2) ∘ₖ bKernel U (h / 2)
/-- Definitional unfolding of `bsesbKernel`. -/
theorem bsesbKernel_def (lam φ h : ℝ) : bsesbKernel U Q hQm lam φ h =
    bKernel U (h / 2) ∘ₖ sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ h ∘ₖ
      sKernel Q hQm (h / 2) ∘ₖ bKernel U (h / 2) := rfl
/-- `bsesbKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelBsesbKernel (lam φ h : ℝ) :
    IsMarkovKernel (bsesbKernel U Q hQm lam φ h) := by rw [bsesbKernel_def]; infer_instance
/-- At `h = 0`, `bsesbKernel` reduces to `Kernel.id`. -/
@[simp] theorem bsesbKernel_zero (lam φ : ℝ) : bsesbKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [bsesbKernel_def]

/-- Symmetric `[ESBSE]` kernel (`E_{h/2}` → `S_{h/2}` → `B_h` → `S_{h/2}` → `E_{h/2}`). -/
def esbseKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm (h / 2) ∘ₖ bKernel U h ∘ₖ
    sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ (h / 2)
/-- Definitional unfolding of `esbseKernel`. -/
theorem esbseKernel_def (lam φ h : ℝ) : esbseKernel U Q hQm lam φ h =
    eKernel lam φ (h / 2) ∘ₖ sKernel Q hQm (h / 2) ∘ₖ bKernel U h ∘ₖ
      sKernel Q hQm (h / 2) ∘ₖ eKernel lam φ (h / 2) := rfl
/-- `esbseKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelEsbseKernel (lam φ h : ℝ) :
    IsMarkovKernel (esbseKernel U Q hQm lam φ h) := by rw [esbseKernel_def]; infer_instance
/-- At `h = 0`, `esbseKernel` reduces to `Kernel.id`. -/
@[simp] theorem esbseKernel_zero (lam φ : ℝ) : esbseKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [esbseKernel_def]

/-- Symmetric `[EBSBE]` kernel (`E_{h/2}` → `B_{h/2}` → `S_h` → `B_{h/2}` → `E_{h/2}`). -/
def ebsbeKernel (lam φ h : ℝ) : Kernel (RegimeState d m) (RegimeState d m) :=
  eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2) ∘ₖ sKernel Q hQm h ∘ₖ
    bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2)
/-- Definitional unfolding of `ebsbeKernel`. -/
theorem ebsbeKernel_def (lam φ h : ℝ) : ebsbeKernel U Q hQm lam φ h =
    eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2) ∘ₖ sKernel Q hQm h ∘ₖ
      bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2) := rfl
/-- `ebsbeKernel U Q hQm lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelEbsbeKernel (lam φ h : ℝ) :
    IsMarkovKernel (ebsbeKernel U Q hQm lam φ h) := by rw [ebsbeKernel_def]; infer_instance
/-- At `h = 0`, `ebsbeKernel` reduces to `Kernel.id`. -/
@[simp] theorem ebsbeKernel_zero (lam φ : ℝ) : ebsbeKernel U Q hQm lam φ 0 = Kernel.id := by
  simp [ebsbeKernel_def]

/-- Grouping of `sebesKernel` as `sKernel (h/2) ∘ₖ ebeKernel h ∘ₖ sKernel (h/2)`. -/
theorem sebesKernel_eq_sKernel_comp_ebeKernel_comp_sKernel (lam φ h : ℝ) :
    sebesKernel U Q hQm lam φ h =
      sKernel Q hQm (h / 2) ∘ₖ ebeKernel U lam φ h ∘ₖ sKernel Q hQm (h / 2) := by
  simp only [sebesKernel_def, ebeKernel_def, Kernel.comp_assoc]

/-- Grouping of `sbebsKernel` as `sKernel (h/2) ∘ₖ bebKernel h ∘ₖ sKernel (h/2)`. -/
theorem sbebsKernel_eq_sKernel_comp_bebKernel_comp_sKernel (lam φ h : ℝ) :
    sbebsKernel U Q hQm lam φ h =
      sKernel Q hQm (h / 2) ∘ₖ bebKernel U lam φ h ∘ₖ sKernel Q hQm (h / 2) := by
  simp only [sbebsKernel_def, bebKernel_def, Kernel.comp_assoc]

/-- Five-stage operator factorization of `markovStepOp (sebesKernel U Q hQm lam φ h)` on
integrable observables (`P_h = P^S_{h/2} P^E_{h/2} P^B_h P^E_{h/2} P^S_{h/2}`). -/
theorem markovStepOp_sebesKernel_of_integrable (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} {z : RegimeState d m}
    (hf : Integrable f (sebesKernel U Q hQm lam φ h z)) :
    markovStepOp (sebesKernel U Q hQm lam φ h) f z =
      markovStepOp (sKernel Q hQm (h / 2)) (markovStepOp (eKernel lam φ (h / 2))
        (markovStepOp (bKernel U h) (markovStepOp (eKernel lam φ (h / 2))
          (markovStepOp (sKernel Q hQm (h / 2)) f)))) z := by
  rw [sebesKernel_def] at hf ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hf

/-- Five-stage operator factorization of `markovStepOp (sebesKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_sebesKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (sebesKernel U Q hQm lam φ h) f z =
      markovStepOp (sKernel Q hQm (h / 2)) (markovStepOp (eKernel lam φ (h / 2))
        (markovStepOp (bKernel U h) (markovStepOp (eKernel lam φ (h / 2))
          (markovStepOp (sKernel Q hQm (h / 2)) f)))) z :=
  markovStepOp_sebesKernel_of_integrable U Q hQm lam φ h hf.integrable_finite

/-- Five-stage operator factorization of `markovStepOp (sbebsKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_sbebsKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (sbebsKernel U Q hQm lam φ h) f z =
      markovStepOp (sKernel Q hQm (h / 2)) (markovStepOp (bKernel U (h / 2))
        (markovStepOp (eKernel lam φ h) (markovStepOp (bKernel U (h / 2))
          (markovStepOp (sKernel Q hQm (h / 2)) f)))) z := by
  have hint : Integrable f (sbebsKernel U Q hQm lam φ h z) := hf.integrable_finite
  rw [sbebsKernel_def] at hint ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hint

/-- Five-stage operator factorization of `markovStepOp (besebKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_besebKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (besebKernel U Q hQm lam φ h) f z =
      markovStepOp (bKernel U (h / 2)) (markovStepOp (eKernel lam φ (h / 2))
        (markovStepOp (sKernel Q hQm h) (markovStepOp (eKernel lam φ (h / 2))
          (markovStepOp (bKernel U (h / 2)) f)))) z := by
  have hint : Integrable f (besebKernel U Q hQm lam φ h z) := hf.integrable_finite
  rw [besebKernel_def] at hint ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hint

/-- Five-stage operator factorization of `markovStepOp (bsesbKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_bsesbKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (bsesbKernel U Q hQm lam φ h) f z =
      markovStepOp (bKernel U (h / 2)) (markovStepOp (sKernel Q hQm (h / 2))
        (markovStepOp (eKernel lam φ h) (markovStepOp (sKernel Q hQm (h / 2))
          (markovStepOp (bKernel U (h / 2)) f)))) z := by
  have hint : Integrable f (bsesbKernel U Q hQm lam φ h z) := hf.integrable_finite
  rw [bsesbKernel_def] at hint ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hint

/-- Five-stage operator factorization of `markovStepOp (esbseKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_esbseKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (esbseKernel U Q hQm lam φ h) f z =
      markovStepOp (eKernel lam φ (h / 2)) (markovStepOp (sKernel Q hQm (h / 2))
        (markovStepOp (bKernel U h) (markovStepOp (sKernel Q hQm (h / 2))
          (markovStepOp (eKernel lam φ (h / 2)) f)))) z := by
  have hint : Integrable f (esbseKernel U Q hQm lam φ h z) := hf.integrable_finite
  rw [esbseKernel_def] at hint ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hint

/-- Five-stage operator factorization of `markovStepOp (ebsbeKernel U Q hQm lam φ h)` on bounded
measurable observables. -/
theorem markovStepOp_ebsbeKernel (lam φ h : ℝ)
    {f : RegimeState d m → ℝ} (hf : IsBoundedMeasurable f) (z : RegimeState d m) :
    markovStepOp (ebsbeKernel U Q hQm lam φ h) f z =
      markovStepOp (eKernel lam φ (h / 2)) (markovStepOp (bKernel U (h / 2))
        (markovStepOp (sKernel Q hQm h) (markovStepOp (bKernel U (h / 2))
          (markovStepOp (eKernel lam φ (h / 2)) f)))) z := by
  have hint : Integrable f (ebsbeKernel U Q hQm lam φ h z) := hf.integrable_finite
  rw [ebsbeKernel_def] at hint ⊢; exact markovStepOp_comp5_of_integrable _ _ _ _ _ hint

end ExplicitQ

section ImplicitQ

variable {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
  (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))

/-- Distributional equivalence of uniformized `[SEBES]` and exact `sebesKernel` whenever `Λ`
dominates all departure rates of `Q` and `0 ≤ h`. -/
theorem sebesUniformized_eq_sebesKernel (hQ : IsMarkovSwitchingMatrix Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ x i, Matrix.departureRate (Q x) i ≤ Λ) (lam φ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    sUniformizedKernel Q hQm Λ (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ
        eKernel lam φ (h / 2) ∘ₖ sUniformizedKernel Q hQm Λ (h / 2) =
      sebesKernel U Q hQm lam φ h := by
  rw [sUniformizedKernel_eq_sKernel hQm hQ hΛ hbound (div_nonneg hh zero_le_two), sebesKernel_def]

/-- Distributional equivalence of Gillespie SSA `[SEBES]` and exact `sebesKernel` for `0 ≤ h`. -/
theorem sebesGillespie_eq_sebesKernel (hQ : IsMarkovSwitchingMatrix Q) (lam φ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    sGillespieKernel Q hQm (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ bKernel U h ∘ₖ
        eKernel lam φ (h / 2) ∘ₖ sGillespieKernel Q hQm (h / 2) =
      sebesKernel U Q hQm lam φ h := by
  rw [sGillespieKernel_eq_sKernel hQm hQ (div_nonneg hh zero_le_two), sebesKernel_def]

/-- Distributional equivalence of uniformized `[BESEB]` and exact `besebKernel` whenever `Λ`
dominates all departure rates of `Q` and `0 ≤ h`. -/
theorem besebUniformized_eq_besebKernel (hQ : IsMarkovSwitchingMatrix Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ x i, Matrix.departureRate (Q x) i ≤ Λ) (lam φ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ sUniformizedKernel Q hQm Λ h ∘ₖ
        eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2) =
      besebKernel U Q hQm lam φ h := by
  rw [sUniformizedKernel_eq_sKernel hQm hQ hΛ hbound hh, besebKernel_def]

/-- Distributional equivalence of Gillespie SSA `[BESEB]` and exact `besebKernel` for `0 ≤ h`. -/
theorem besebGillespie_eq_besebKernel (hQ : IsMarkovSwitchingMatrix Q) (lam φ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    bKernel U (h / 2) ∘ₖ eKernel lam φ (h / 2) ∘ₖ sGillespieKernel Q hQm h ∘ₖ
        eKernel lam φ (h / 2) ∘ₖ bKernel U (h / 2) =
      besebKernel U Q hQm lam φ h := by
  rw [sGillespieKernel_eq_sKernel hQm hQ hh, besebKernel_def]

end ImplicitQ

end SymmetricSplittingSchemes

/-! ### 4. `[SEBES]` Phase-Space Marginal and Quadratic Lyapunov Drift -/

section SebesMarginalAndDrift

variable {d m : ℕ}

/-- Post-composing any measure `μ` on `RegimeState d m` with `sKernel Q hQm t` leaves the
phase-space marginal `Prod.fst` invariant. -/
theorem bind_sKernel_map_fst (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (μ : Measure (RegimeState d m)) :
    (μ.bind (sKernel Q hQm t)).map Prod.fst = μ.map Prod.fst := by
  rw [Measure.map_bind (sKernel Q hQm t).aemeasurable measurable_fst.aemeasurable]
  have hs_fst : ∀ z : RegimeState d m, (sKernel Q hQm t z).map Prod.fst = Measure.dirac z.1 := by
    rintro ⟨q, k⟩; rw [sKernel_apply]; exact Measure.fst_prod
  simp_rw [hs_fst]; exact Measure.bind_dirac_eq_map μ measurable_fst

/-- **Phase-space marginal of `[SEBES]` as a convex combination of `[EBE]` kernels**:
for `IsMarkovSwitchingMatrix Q` and `0 ≤ h`, `(sebesKernel U Q hQm lam φ h (p, i)).map Prod.fst`
is the convex combination of `ebePhaseKernel (U k) lam φ h p` weighted by
`exp((h / 2) • Q(p.1))_{i, k}`. -/
theorem sebesKernel_map_fst
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    (lam φ : ℝ) {h : ℝ} (hh : 0 ≤ h) (p : PhaseSpace d) (i : Fin m) :
    (sebesKernel U Q hQm lam φ h (p, i)).map Prod.fst =
      ∑ k : Fin m, ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i k) •
        ebePhaseKernel (U k) lam φ h p := by
  have h1 : (sebesKernel U Q hQm lam φ h (p, i)).map Prod.fst =
      ((ebeKernel U lam φ h ∘ₖ sKernel Q hQm (h / 2)) (p, i)).map Prod.fst := by
    rw [sebesKernel_eq_sKernel_comp_ebeKernel_comp_sKernel, Kernel.comp_assoc, Kernel.comp_apply]
    exact bind_sKernel_map_fst Q hQm (h / 2) _
  rw [h1, Kernel.comp_apply, sKernel_apply_of_isMarkov hQm hQ (div_nonneg hh zero_le_two) p i,
    ← Measure.sum_fintype]
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    Measure.bind_apply (hA.preimage measurable_fst) (ebeKernel U lam φ h).aemeasurable,
    lintegral_sum_measure, tsum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, ebeKernel_apply_eq_ebePhaseKernel, smul_apply]
  have hprod : ((ebePhaseKernel (U k) lam φ h p).prod (Measure.dirac k)) (Prod.fst ⁻¹' A) =
      ebePhaseKernel (U k) lam φ h p A := by
    rw [← Measure.map_apply measurable_fst hA]
    exact congrArg (fun ν : Measure (PhaseSpace d) ↦ ν A) Measure.fst_prod
  rw [hprod]

/-- Quadratic integrability under `sebesKernel U Q hQm lam φ h` whenever all potentials satisfy
`‖∇U_k(x)‖² ≤ L₁ ‖x‖² + L₂` and `0 ≤ lam`, `0 ≤ h ≤ 2`, `0 ≤ sin φ`. -/
theorem integrable_sebesKernel_of_quadratic
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {L₁ L₂ lam φ h : ℝ} (hlam : 0 ≤ lam) (hh0 : 0 ≤ h) (hh2 : h ≤ 2) (hsin : 0 ≤ Real.sin φ)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hgrad : ∀ k x, ‖gradient (U k) x‖ ^ 2 ≤ L₁ * ‖x‖ ^ 2 + L₂)
    (z : RegimeState d m) {f : RegimeState d m → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ z' : RegimeState d m, |f z'| ≤ C * (1 + ‖z'.1.1‖ ^ 2 + ‖z'.1.2‖ ^ 2)) :
    Integrable f (sebesKernel U Q hQm lam φ h z) := by
  rcases z with ⟨p, i⟩
  let domPhase : PhaseSpace d → ℝ := fun q ↦ |C| * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)
  have hdom_meas : Measurable domPhase := by fun_prop
  have hdom_sum : Integrable domPhase
      (∑ k : Fin m, ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i k) •
        ebePhaseKernel (U k) lam φ h p) :=
    integrable_finsetSum_measure.mpr fun k _ ↦
      (integrable_ebePhaseKernel_of_quadratic hlam hh0 hh2 hsin hL₁ hL₂ (hgrad k) p
        hdom_meas (C := |C|) fun q ↦ by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg C) (by positivity))]).smul_measure
        ENNReal.ofReal_ne_top
  have hdom_sebes : Integrable (domPhase ∘ Prod.fst) (sebesKernel U Q hQm lam φ h (p, i)) :=
    (integrable_map_measure hdom_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (sebesKernel_map_fst U hQm hQ lam φ hh0 p i ▸ hdom_sum)
  refine hdom_sebes.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z' ↦ ?_)
  rw [Real.norm_eq_abs]; exact (hf_bound z').trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- **Explicit-parameter quadratic Lyapunov drift for `[SEBES]`**:
under `IsAssumption1`, `IsAssumption2`, and `LambdaCondition`, the explicit quadratic Lyapunov
function `lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam)` satisfies the uniform one-step
drift `(1 - c₁ h) W + c₂ h`, the `K`-step drift, and the `K_ε = ⌈ε / h⌉`-step drift bounds for
`sebesKernel U Q hQm lam φ h`. -/
theorem lyapunov_drift_sebes {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) {L Lq qBound κ ℓ φ lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : LambdaCondition L κ φ lam) :
    ∃ c₁ c₂ h₀ : ℝ,
      0 < c₁ ∧ c₁ < 1 ∧ 0 ≤ c₂ ∧ 0 < h₀ ∧ h₀ < 1 ∧ c₁ * h₀ < 1 ∧
      (∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ z : RegimeState d m,
        Integrable (fun z' ↦ lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1)
          (sebesKernel U Q hQm lam φ h z) ∧
        ∫ z', lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1
            ∂(sebesKernel U Q hQm lam φ h z) ≤
          (1 - c₁ * h) * lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z.1 + c₂ * h) ∧
      (∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ (K : ℕ) (z : RegimeState d m),
        Integrable (fun z' ↦ lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1)
          ((sebesKernel U Q hQm lam φ h ^ K) z) ∧
        ∫ z', lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1
            ∂((sebesKernel U Q hQm lam φ h ^ K) z) ≤
          Real.exp (-c₁ * (K : ℝ) * h) *
            lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z.1 + c₂ / c₁) ∧
      (∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ (ε : ℝ), 0 < ε → ∀ z : RegimeState d m,
        let K_ε := Nat.ceil (ε / h)
        Integrable (fun z' ↦ lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1)
          ((sebesKernel U Q hQm lam φ h ^ K_ε) z) ∧
        ∫ z', lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1
            ∂((sebesKernel U Q hQm lam φ h ^ K_ε) z) ≤
          Real.exp (-c₁ * (K_ε : ℝ) * h) *
            lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z.1 + c₂ / c₁ ∧
        ∫ z', lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1
            ∂((sebesKernel U Q hQm lam φ h ^ K_ε) z) ≤
          Real.exp (-c₁ * ε) *
            lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z.1 + c₂ / c₁) := by
  let L₂ : ℝ := 2 * ∑ j : Fin m, ‖gradient (U j) 0‖ ^ 2
  have hL₂ : 0 ≤ L₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨c₁, c₂, h₀, hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, hsingle⟩ :=
    lyapunov_drift_ebe_single (d := d) (ℓ := ℓ) h1.L_pos h2.kappa_pos hL₂ hlam
  have ha := lyapA_pos h1.L_pos h2.kappa_pos hlam
  have hb := lyapB_pos; have hdisc := lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam
  have hone : ∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ z : RegimeState d m,
      Integrable (fun z' ↦ lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1)
        (sebesKernel U Q hQm lam φ h z) ∧
      ∫ z', lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z'.1
          ∂(sebesKernel U Q hQm lam φ h z) ≤
        (1 - c₁ * h) * lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) z.1 + c₂ * h := by
    intro h hh_pos hh_le ⟨p, i⟩
    have hst := Matrix.isStochasticMatrix_exp_smul
      (h1.isMarkovSwitchingMatrix p.1) (div_nonneg hh_pos.le zero_le_two)
    refine lyapunov_drift_of_ebe_convex (hst.nonneg i) (hst.row_sum i)
      (sebesKernel_map_fst U hQm h1.isMarkovSwitchingMatrix lam φ hh_pos.le p i) fun k ↦ ?_
    have hgrad_k : ∀ x, ‖gradient (U k) x‖ ^ 2 ≤ 2 * L ^ 2 * ‖x‖ ^ 2 + L₂ := fun x ↦ by
      have hg := norm_gradient_sq_le_of_isAssumption1 h1 k x
      have hsum := Finset.single_le_sum (f := fun j : Fin m ↦ ‖gradient (U j) 0‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      dsimp [L₂]; linarith
    exact hsingle (U k) hgrad_k (h2.dissipative k) h hh_pos hh_le p
  refine ⟨c₁, c₂, h₀, hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, hone,
    fun h hh_pos hh_le K z ↦ ?_, fun h hh_pos hh_le ε _hε z ↦ ?_⟩
  · exact lyapunov_drift_pow_le ha hb hdisc hc₁_pos hc₂ hh_pos.le
      ((mul_le_mul_of_nonneg_left hh_le hc₁_pos.le).trans_lt hc₁h₀)
      (sebesKernel U Q hQm lam φ h) (hone h hh_pos hh_le) K z
  · have hc₁h : c₁ * h < 1 := (mul_le_mul_of_nonneg_left hh_le hc₁_pos.le).trans_lt hc₁h₀
    have hK_le : ε ≤ (Nat.ceil (ε / h) : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil (ε / h))
    obtain ⟨hint, hpow1⟩ := lyapunov_drift_pow_le ha hb hdisc hc₁_pos hc₂ hh_pos.le hc₁h
      (sebesKernel U Q hQm lam φ h) (hone h hh_pos hh_le) (Nat.ceil (ε / h)) z
    obtain ⟨_, hpow2⟩ := lyapunov_drift_pow_le_exp_neg ha hb hdisc hc₁_pos hc₂ hh_pos.le hc₁h
      (sebesKernel U Q hQm lam φ h) (hone h hh_pos hh_le) hK_le z
    exact ⟨hint, hpow1, hpow2⟩

/-- **Quadratic Lyapunov drift lemma for `[SEBES]`**:
under `IsAssumption1`, `IsAssumption2`, and `LambdaCondition`, there exist quadratic Lyapunov
weights `(a, b, c)` with `0 < a`, `0 < b`, `c^2 / 4 < a * b`, and uniform constants
`c₁ ∈ (0, 1)`, `c₂ ≥ 0`, `h₀ ∈ (0, 1)` (`c₁ * h₀ < 1`) such that for all `0 < h ≤ h₀`,
`sebesKernel` satisfies both the one-step `W`-drift bound and the `K_ε = ⌈ε / h⌉`-step drift
bounds. -/
theorem lemma_lyapunov_sebes {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound κ ℓ φ lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : LambdaCondition L κ φ lam) :
    ∃ a b c c₁ c₂ h₀ : ℝ,
      0 < a ∧ 0 < b ∧ c ^ 2 / 4 < a * b ∧
      0 < c₁ ∧ c₁ < 1 ∧ 0 ≤ c₂ ∧ 0 < h₀ ∧ h₀ < 1 ∧ c₁ * h₀ < 1 ∧
      (∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ z : RegimeState d m,
        Integrable (fun z' ↦ lyapunovW a b c z'.1)
          (sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h z) ∧
        ∫ z', lyapunovW a b c z'.1
            ∂(sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h z) ≤
          (1 - c₁ * h) * lyapunovW a b c z.1 + c₂ * h) ∧
      (∀ (h : ℝ), 0 < h → h ≤ h₀ → ∀ (ε : ℝ), 0 < ε → ∀ z : RegimeState d m,
        let K_ε := Nat.ceil (ε / h)
        Integrable (fun z' ↦ lyapunovW a b c z'.1)
          ((sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h ^ K_ε) z) ∧
        ∫ z', lyapunovW a b c z'.1
            ∂((sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h ^ K_ε) z) ≤
          Real.exp (-c₁ * (K_ε : ℝ) * h) * lyapunovW a b c z.1 + c₂ / c₁ ∧
        ∫ z', lyapunovW a b c z'.1
            ∂((sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h ^ K_ε) z) ≤
          Real.exp (-c₁ * ε) * lyapunovW a b c z.1 + c₂ / c₁) := by
  obtain ⟨c₁, c₂, h₀, hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, hone, _, hceil⟩ :=
    lyapunov_drift_sebes (fun i j ↦ (h1.continuous_Q i j).measurable) h1 h2 hlam
  exact ⟨lyapA L κ φ lam, lyapB, lyapC L κ φ lam, c₁, c₂, h₀,
    lyapA_pos h1.L_pos h2.kappa_pos hlam, lyapB_pos,
    lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam,
    hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, hone, hceil⟩

end SebesMarginalAndDrift

end Papers.arxiv_2606_13234
