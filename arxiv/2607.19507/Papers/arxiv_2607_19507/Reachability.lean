module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_19507.Sylvester

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Reachability Mappings, Multi-Integral Gramian Series, and Sylvester Convergence

Formalization of the recursive reachability mappings `\bar{P}_i`, multi-integral reachability
Gramian terms `P_i`, cross-reachability terms `X_i`, partial sums `\widetilde{X}_\ell`, Sylvester
recursions, and series convergence from Section 3 of `arXiv:2607.19507` (*Bilinear Systems with
Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for Model Reduction, and
Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `reachMap`: recursive reachability mappings `\bar{P}_i` on `(Fin (i + 1) → ℝ)`, with
  continuity, exponential operator-norm decay bounds, and the error-system stacking identity
  `reachMap_err`.
* `crossReachTerm`, `reachGramianTerm`, `crossReachPartialSum`: multi-integral terms `X_i`, `P_i`
  and partial sums `\widetilde{X}_\ell`, together with their base-Sylvester recursions, generalized
  Sylvester equations, contraction rate bounds, and convergence to `crossReachGramian` and
  `reachGramian`.

## Source correspondence

* Section 3 (`\label{sec:3}`): `reachMap` (`\eqref{eq:Pbar}`), `reachGramianTerm`,
  `crossReachTerm` (`\eqref{eq:sumxi}`), `crossReachTerm_sylv_zero` and
  `crossReachTerm_sylv_succ` (`\eqref{eq:eqXi}`), `crossReachPartialSum_sylv`
  (`\eqref{eq:eqXitilde}`), `tsum_crossReachTerm_eq`, `tendsto_crossReachPartialSum`, and
  `tsum_reachGramianTerm_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix

/-! ### 1. Reachability Mappings, Continuity, Exponential Bounds, and Error Stacking -/

section ReachabilityMapping

private lemma err_Nmat_mul_one_kronecker_stackRows {n m p r c : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (X : Matrix n c ℝ) (Y : Matrix r c ℝ) :
    (S.err Shat).Nmat * ((1 : Matrix m m ℝ) ⊗ₖ stackRows X Y) =
      stackRows (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ X))
        (Shat.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ Y)) := by
  ext row ⟨k, col⟩
  cases row with
  | inl a =>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, BqoRealization.Nmat_apply,
      BqoRealization.err_N, Matrix.kroneckerMap_apply, Matrix.one_apply, stackRows_apply_inl,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  | inr a =>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, BqoRealization.Nmat_apply,
      BqoRealization.err_N, Matrix.kroneckerMap_apply, Matrix.one_apply, stackRows_apply_inr,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

private lemma smul_fromBlocks_diag {n r : Type*} (s : ℝ)
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) :
    s • Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks (s • A) 0 0 (s • B) := by
  ext i j; cases i <;> cases j <;> simp

private lemma continuous_one_kronecker {q a b : Type*} [DecidableEq q] :
    Continuous (fun X : Matrix a b ℝ ↦ (1 : Matrix q q ℝ) ⊗ₖ X) := by
  refine continuous_pi fun ik ↦ continuous_pi fun jl ↦ ?_
  change Continuous fun X : Matrix a b ℝ ↦ (1 : Matrix q q ℝ) ik.1 jl.1 * X ik.2 jl.2
  exact continuous_const.mul ((continuous_apply jl.2).comp (continuous_apply ik.2))

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Recursive `(i + 1)`-th reachability mapping `\bar{P}_{i+1}` of a BQO realization `S`. -/
def reachMap (S : BqoRealization n m p) :
    (i : ℕ) → (Fin (i + 1) → ℝ) → Matrix n (ReachCol m i) ℝ
  | 0, t => expMat (t 0 • S.A) * S.B
  | i + 1, t =>
      expMat (t (Fin.last (i + 1)) • S.A) * S.Nmat *
        ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc))

theorem reachMap_def (S : BqoRealization n m p) (i : ℕ) (t : Fin (i + 1) → ℝ) :
    reachMap S i t =
      match i with
      | 0 => expMat (t 0 • S.A) * S.B
      | k + 1 =>
          expMat (t (Fin.last (k + 1)) • S.A) * S.Nmat *
            ((1 : Matrix m m ℝ) ⊗ₖ reachMap S k (fun j ↦ t j.castSucc)) := by
  cases i <;> rfl

@[simp]
theorem reachMap_zero (S : BqoRealization n m p) (t : Fin 1 → ℝ) :
    reachMap S 0 t = expMat (t 0 • S.A) * S.B := rfl

@[simp]
theorem reachMap_succ (S : BqoRealization n m p) (i : ℕ) (t : Fin (i + 2) → ℝ) :
    reachMap S (i + 1) t =
      expMat (t (Fin.last (i + 1)) • S.A) * S.Nmat *
        ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc)) := rfl

theorem reachMap_snoc (S : BqoRealization n m p) (i : ℕ) (τ : Fin (i + 1) → ℝ) (s : ℝ) :
    reachMap S (i + 1) (Fin.snoc τ s) =
      expMat (s • S.A) * S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i τ) := by
  rw [reachMap_succ, Fin.snoc_last]
  have hcast : (fun j : Fin (i + 1) ↦ (Fin.snoc τ s : Fin (i + 2) → ℝ) j.castSucc) = τ := by
    ext j; simp
  rw [hcast]

theorem continuous_reachMap (S : BqoRealization n m p) (i : ℕ) : Continuous (reachMap S i) := by
  induction i with
  | zero =>
    change Continuous fun t : Fin 1 → ℝ ↦ expMat (t 0 • S.A) * S.B
    exact ((continuous_expMat_smul S.A).comp (continuous_apply 0)).matrix_mul continuous_const
  | succ i ih =>
    have hhead : Continuous fun t : Fin (i + 2) → ℝ ↦ expMat (t (Fin.last (i + 1)) • S.A) :=
      (continuous_expMat_smul S.A).comp (continuous_apply (Fin.last (i + 1)))
    have htail : Continuous fun t : Fin (i + 2) → ℝ ↦
        (1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc) :=
      continuous_one_kronecker.comp
        (ih.comp (continuous_pi fun j ↦ continuous_apply j.castSucc))
    change Continuous fun t : Fin (i + 2) → ℝ ↦
      expMat (t (Fin.last (i + 1)) • S.A) * S.Nmat *
        ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc))
    exact (hhead.matrix_mul continuous_const).matrix_mul htail

theorem l2OpNorm_reachMap_le {S : BqoRealization n m p} {α β : ℝ} (hA : IsExpDecay S.A α β) :
    ∀ (i : ℕ) (t : Fin (i + 1) → ℝ), (∀ j : Fin (i + 1), 0 ≤ t j) →
      l2OpNorm (reachMap S i t) ≤
        β ^ (i + 1) * l2OpNorm S.Nmat ^ i * l2OpNorm S.B *
          ∏ j : Fin (i + 1), Real.exp (-α * t j) := by
  intro i
  induction i with
  | zero =>
    intro t ht
    rw [reachMap_zero, pow_one, pow_zero, mul_one, Fin.prod_univ_one]
    calc l2OpNorm (expMat (t 0 • S.A) * S.B)
        ≤ l2OpNorm (expMat (t 0 • S.A)) * l2OpNorm S.B := l2OpNorm_mul_le _ _
      _ ≤ (β * Real.exp (-α * t 0)) * l2OpNorm S.B :=
          mul_le_mul_of_nonneg_right (hA.bound (ht 0)) (l2OpNorm_nonneg _)
      _ = β * l2OpNorm S.B * Real.exp (-α * t 0) := by ring
  | succ i ih =>
    intro t ht
    rw [reachMap_succ, Fin.prod_univ_castSucc]
    have htail := (l2OpNorm_one_kronecker_le (q := m)
      (reachMap S i fun j ↦ t j.castSucc)).trans (ih _ fun j ↦ ht j.castSucc)
    have hmid := (l2OpNorm_mul_le (expMat (t (Fin.last (i + 1)) • S.A)) S.Nmat).trans
      (mul_le_mul_of_nonneg_right (hA.bound (ht (Fin.last (i + 1)))) (l2OpNorm_nonneg _))
    have hnn1 : 0 ≤ β * Real.exp (-α * t (Fin.last (i + 1))) * l2OpNorm S.Nmat :=
      mul_nonneg (mul_nonneg hA.beta_pos.le (Real.exp_nonneg _)) (l2OpNorm_nonneg _)
    calc l2OpNorm (expMat (t (Fin.last (i + 1)) • S.A) * S.Nmat *
            ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc)))
        ≤ l2OpNorm (expMat (t (Fin.last (i + 1)) • S.A) * S.Nmat) *
            l2OpNorm ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i (fun j ↦ t j.castSucc)) :=
          l2OpNorm_mul_le _ _
      _ ≤ (β * Real.exp (-α * t (Fin.last (i + 1))) * l2OpNorm S.Nmat) *
            (β ^ (i + 1) * l2OpNorm S.Nmat ^ i * l2OpNorm S.B *
              ∏ j : Fin (i + 1), Real.exp (-α * t j.castSucc)) :=
          mul_le_mul hmid htail (l2OpNorm_nonneg _) hnn1
      _ = β ^ (i + 1 + 1) * l2OpNorm S.Nmat ^ (i + 1) * l2OpNorm S.B *
            ((∏ j : Fin (i + 1), Real.exp (-α * t j.castSucc)) *
              Real.exp (-α * t (Fin.last (i + 1)))) := by
          rw [pow_succ _ (i + 1), pow_succ _ i]; ring

theorem l2OpNorm_reachMap_mul_transpose_le {r : Type*} [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (i : ℕ) {t : Fin (i + 1) → ℝ} (ht : ∀ j : Fin (i + 1), 0 ≤ t j) :
    l2OpNorm (reachMap S i t * (reachMap Shat i t)ᵀ) ≤
      (β * βhat * l2OpNorm S.B * l2OpNorm Shat.B) *
        (β * βhat * l2OpNorm S.Nmat * l2OpNorm Shat.Nmat) ^ i *
        ∏ j : Fin (i + 1), Real.exp (-(α + αhat) * t j) := by
  have hprod : (∏ j : Fin (i + 1), Real.exp (-α * t j)) *
      (∏ j : Fin (i + 1), Real.exp (-αhat * t j)) =
      ∏ j : Fin (i + 1), Real.exp (-(α + αhat) * t j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ β ^ (i + 1) * l2OpNorm S.Nmat ^ i * l2OpNorm S.B *
      ∏ j : Fin (i + 1), Real.exp (-α * t j) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA.beta_pos.le _)
      (pow_nonneg (l2OpNorm_nonneg _) _)) (l2OpNorm_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
  calc l2OpNorm (reachMap S i t * (reachMap Shat i t)ᵀ)
      ≤ l2OpNorm (reachMap S i t) * l2OpNorm (reachMap Shat i t) := by
        simpa [l2OpNorm_transpose] using l2OpNorm_mul_le (reachMap S i t) (reachMap Shat i t)ᵀ
    _ ≤ (β ^ (i + 1) * l2OpNorm S.Nmat ^ i * l2OpNorm S.B *
            ∏ j : Fin (i + 1), Real.exp (-α * t j)) *
          (βhat ^ (i + 1) * l2OpNorm Shat.Nmat ^ i * l2OpNorm Shat.B *
            ∏ j : Fin (i + 1), Real.exp (-αhat * t j)) :=
        mul_le_mul (l2OpNorm_reachMap_le hA i t ht) (l2OpNorm_reachMap_le hAhat i t ht)
          (l2OpNorm_nonneg _) hnn
    _ = _ := by rw [← hprod, pow_succ β i, pow_succ βhat i, mul_pow, mul_pow, mul_pow]; ring

/-- Vertical stacking of reachability mappings for the error system `S.err Shat`, holding
unconditionally for all `i` and `t`. -/
theorem reachMap_err {r : Type*} [Fintype r] [DecidableEq r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) (i : ℕ) (t : Fin (i + 1) → ℝ) :
    reachMap (S.err Shat) i t = stackRows (reachMap S i t) (reachMap Shat i t) := by
  induction i with
  | zero =>
    rw [reachMap_zero, BqoRealization.err_A, BqoRealization.err_B, smul_fromBlocks_diag,
      expMat_fromBlocks_diag, fromBlocks_diag_mul_stackRows, reachMap_zero, reachMap_zero]; rfl
  | succ i ih =>
    rw [reachMap_succ, BqoRealization.err_A, smul_fromBlocks_diag, expMat_fromBlocks_diag,
      ih (fun j ↦ t j.castSucc), Matrix.mul_assoc, err_Nmat_mul_one_kronecker_stackRows,
      fromBlocks_diag_mul_stackRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← reachMap_succ, ← reachMap_succ]; rfl

end ReachabilityMapping

/-! ### 2. Multi-Integral Cross-Gramian Terms, Sylvester Recursions, and Convergence -/

section ReachabilitySeries

open scoped Matrix.Norms.L2Operator

theorem integrableOn_prod_exp_neg_nonneg {k : ℕ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : Fin k → ℝ ↦ ∏ j : Fin k, Real.exp (-c * t j))
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Ici (0 : ℝ)) := by
  have hs : MeasurableSet (Set.pi Set.univ fun _ : Fin k ↦ Set.Ici (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  rw [← integrable_indicator_iff hs]
  have h1 : Integrable (Set.indicator (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ Real.exp (-c * s))) := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  have hprod := MeasureTheory.Integrable.fin_nat_prod (n := k) (E := fun _ ↦ ℝ)
    (μ := fun _ ↦ (volume : Measure ℝ))
    (f := fun _ ↦ Set.indicator (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ Real.exp (-c * s)))
    (fun _ ↦ h1)
  refine hprod.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem ht]
    exact Finset.prod_congr rfl fun j _ ↦ Set.indicator_of_mem (ht j (Set.mem_univ j)) _
  · rw [Set.indicator_of_notMem ht]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at ht
    obtain ⟨j, hj⟩ := ht
    dsimp only
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section TwoSystem

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- Cross-reachability multi-integral term `X_{i+1}` over the nonnegative orthant. -/
def crossReachTerm (S : BqoRealization n m p) (Shat : BqoRealization r m p) (i : ℕ) :
    Matrix n r ℝ :=
  ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
    reachMap S i t * (reachMap Shat i t)ᵀ

theorem crossReachTerm_def (S : BqoRealization n m p) (Shat : BqoRealization r m p) (i : ℕ) :
    crossReachTerm S Shat i =
      ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        reachMap S i t * (reachMap Shat i t)ᵀ := rfl

/-- Partial sum `\widetilde{X}_\ell` of the first `ℓ` multi-integral terms `crossReachTerm`. -/
def crossReachPartialSum (S : BqoRealization n m p) (Shat : BqoRealization r m p) (ℓ : ℕ) :
    Matrix n r ℝ :=
  ∑ i ∈ Finset.range ℓ, crossReachTerm S Shat i

theorem crossReachPartialSum_def (S : BqoRealization n m p) (Shat : BqoRealization r m p) (ℓ : ℕ) :
    crossReachPartialSum S Shat ℓ = ∑ i ∈ Finset.range ℓ, crossReachTerm S Shat i := rfl

@[simp]
theorem crossReachPartialSum_zero (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    crossReachPartialSum S Shat 0 = 0 := by simp [crossReachPartialSum_def]

theorem crossReachPartialSum_one (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    crossReachPartialSum S Shat 1 = crossReachTerm S Shat 0 := by simp [crossReachPartialSum_def]

@[simp]
theorem crossReachPartialSum_succ (S : BqoRealization n m p) (Shat : BqoRealization r m p) (ℓ : ℕ) :
    crossReachPartialSum S Shat (ℓ + 1) =
      crossReachPartialSum S Shat ℓ + crossReachTerm S Shat ℓ := by
  simp [crossReachPartialSum_def, Finset.sum_range_succ]

theorem integrableOn_crossReachIntegrand
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    IntegrableOn (fun t : Fin (i + 1) → ℝ ↦ reachMap S i t * (reachMap Shat i t)ᵀ)
      (Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) := by
  have hcont : Continuous fun t : Fin (i + 1) → ℝ ↦ reachMap S i t * (reachMap Shat i t)ᵀ :=
    (continuous_reachMap S i).matrix_mul (continuous_reachMap Shat i).matrix_transpose
  have hdom := (integrableOn_prod_exp_neg_nonneg (k := i + 1)
    (add_pos hA.alpha_pos hAhat.alpha_pos)).const_mul
    ((β * βhat * l2OpNorm S.B * l2OpNorm Shat.B) *
      (β * βhat * l2OpNorm S.Nmat * l2OpNorm Shat.Nmat) ^ i)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)] with t ht
  exact l2OpNorm_reachMap_mul_transpose_le hA hAhat i fun j ↦ ht j (Set.mem_univ j)

theorem crossReachTerm_zero (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    crossReachTerm S Shat 0 = biquadSylvBase S.A Shat.A (S.B * Shat.Bᵀ) := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hem : MeasurePreserving e := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
    ext s; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  rw [crossReachTerm_def, ← hem.setIntegral_preimage_emb e.measurableEmbedding, hpre,
    biquadSylvBase_def]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  change (expMat (s • S.A) * S.B) * (expMat (s • Shat.A) * Shat.B)ᵀ = _
  rw [Matrix.transpose_mul, expMat_transpose, Matrix.transpose_smul]; simp only [Matrix.mul_assoc]

theorem crossReachTerm_succ
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    crossReachTerm S Shat (i + 1) =
      biquadSylvBase S.A Shat.A (∑ k : m, S.N k * crossReachTerm S Shat i * (Shat.N k)ᵀ) := by
  let e : ℝ × (Fin (i + 1) → ℝ) ≃ᵐ (Fin (i + 2) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 2) ↦ ℝ) (Fin.last (i + 1))).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (i + 2) ↦ ℝ) (Fin.last (i + 1))).symm _
  have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin (i + 2) ↦ Set.Ici (0 : ℝ)) =
      Set.Ici (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) := by
    ext ⟨s, τ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici,
      Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk]
    exact ⟨fun h ↦ ⟨by simpa using h (Fin.last (i + 1)),
        fun j ↦ by simpa [Fin.succAbove_last] using h j.castSucc⟩,
      fun ⟨hs, hτ⟩ k ↦ Fin.lastCases (by simpa using hs)
        (fun j ↦ by simpa [Fin.succAbove_last] using hτ j) k⟩
  have hint : IntegrableOn
      (fun p : ℝ × (Fin (i + 1) → ℝ) ↦
        reachMap S (i + 1) (e p) * (reachMap Shat (i + 1) (e p))ᵀ)
      (Set.Ici (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ))) := by
    rw [← hpre]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (integrableOn_crossReachIntegrand hA hAhat (i + 1))
  rw [crossReachTerm_def, ← hem.setIntegral_preimage_emb e.measurableEmbedding, hpre,
    Measure.volume_eq_prod, setIntegral_prod _ hint, biquadSylvBase_def]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  let L : Matrix n r ℝ →L[ℝ] Matrix n r ℝ :=
    { toFun := fun X ↦
        expMat (s • S.A) * (∑ k : m, S.N k * X * (Shat.N k)ᵀ) * expMat (s • Shat.Aᵀ)
      map_add' := fun X₁ X₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
      cont := ((continuous_const.matrix_mul (continuous_finsetSum Finset.univ fun k _ ↦
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).matrix_mul
          continuous_const) }
  have hinner (τ : Fin (i + 1) → ℝ) :
      reachMap S (i + 1) (e (s, τ)) * (reachMap Shat (i + 1) (e (s, τ)))ᵀ =
        L (reachMap S i τ * (reachMap Shat i τ)ᵀ) := by
    have he_eq : e (s, τ) = Fin.snoc τ s := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_last']
    rw [he_eq, reachMap_snoc, reachMap_snoc]
    change (expMat (s • S.A) * S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i τ)) *
        (expMat (s • Shat.A) * Shat.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ reachMap Shat i τ))ᵀ =
      L (reachMap S i τ * (reachMap Shat i τ)ᵀ)
    have htr : ((1 : Matrix m m ℝ) ⊗ₖ reachMap Shat i τ)ᵀ =
        (1 : Matrix m m ℝ) ⊗ₖ (reachMap Shat i τ)ᵀ := by
      simpa [Matrix.transpose_one] using
        (Matrix.kroneckerMap_transpose (· * ·) (1 : Matrix m m ℝ) (reachMap Shat i τ)).symm
    have hkron : ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i τ) *
        ((1 : Matrix m m ℝ) ⊗ₖ (reachMap Shat i τ)ᵀ) =
        (1 : Matrix m m ℝ) ⊗ₖ (reachMap S i τ * (reachMap Shat i τ)ᵀ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, htr, expMat_transpose, Matrix.transpose_smul]
    calc expMat (s • S.A) * S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ reachMap S i τ) *
          ((1 : Matrix m m ℝ) ⊗ₖ (reachMap Shat i τ)ᵀ * (Shat.Nmatᵀ * expMat (s • Shat.Aᵀ)))
        = expMat (s • S.A) * (S.Nmat * (((1 : Matrix m m ℝ) ⊗ₖ reachMap S i τ) *
            ((1 : Matrix m m ℝ) ⊗ₖ (reachMap Shat i τ)ᵀ)) * Shat.Nmatᵀ) *
            expMat (s • Shat.Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = L (reachMap S i τ * (reachMap Shat i τ)ᵀ) := by
          rw [hkron, Nmat_mul_one_kronecker_mul_transpose]; rfl
  simp_rw [hinner]; exact L.integral_comp_comm (integrableOn_crossReachIntegrand hA hAhat i)

theorem crossReachTerm_sylv_zero
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) :
    S.A * crossReachTerm S Shat 0 + crossReachTerm S Shat 0 * Shat.Aᵀ + S.B * Shat.Bᵀ = 0 := by
  rw [crossReachTerm_zero, mul_biquadSylvBase_add_mul_transpose hA hAhat, neg_add_cancel]

theorem crossReachTerm_sylv_succ
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    S.A * crossReachTerm S Shat (i + 1) + crossReachTerm S Shat (i + 1) * Shat.Aᵀ +
      ∑ k : m, S.N k * crossReachTerm S Shat i * (Shat.N k)ᵀ = 0 := by
  rw [crossReachTerm_succ hA hAhat i, mul_biquadSylvBase_add_mul_transpose hA hAhat, neg_add_cancel]

theorem crossReachPartialSum_sylv_one
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) :
    S.A * crossReachPartialSum S Shat 1 + crossReachPartialSum S Shat 1 * Shat.Aᵀ +
      S.B * Shat.Bᵀ = 0 := by simpa using crossReachTerm_sylv_zero hA hAhat

theorem crossReachPartialSum_sylv
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (ℓ : ℕ) :
    S.A * crossReachPartialSum S Shat (ℓ + 1) + crossReachPartialSum S Shat (ℓ + 1) * Shat.Aᵀ +
      ∑ k : m, S.N k * crossReachPartialSum S Shat ℓ * (Shat.N k)ᵀ + S.B * Shat.Bᵀ = 0 := by
  induction ℓ with
  | zero => simpa [Matrix.mul_zero, Matrix.zero_mul] using crossReachTerm_sylv_zero hA hAhat
  | succ ℓ ih =>
    have hs1 := crossReachPartialSum_succ S Shat (ℓ + 1)
    have hs0 := crossReachPartialSum_succ S Shat ℓ
    have hstep := crossReachTerm_sylv_succ hA hAhat ℓ
    calc S.A * crossReachPartialSum S Shat (ℓ + 2) +
          crossReachPartialSum S Shat (ℓ + 2) * Shat.Aᵀ +
          ∑ k : m, S.N k * crossReachPartialSum S Shat (ℓ + 1) * (Shat.N k)ᵀ + S.B * Shat.Bᵀ
        = (S.A * crossReachPartialSum S Shat (ℓ + 1) +
            crossReachPartialSum S Shat (ℓ + 1) * Shat.Aᵀ +
            ∑ k : m, S.N k * crossReachPartialSum S Shat ℓ * (Shat.N k)ᵀ + S.B * Shat.Bᵀ) +
          (S.A * crossReachTerm S Shat (ℓ + 1) + crossReachTerm S Shat (ℓ + 1) * Shat.Aᵀ +
            ∑ k : m, S.N k * crossReachTerm S Shat ℓ * (Shat.N k)ᵀ) := by
          conv_lhs => rw [hs1]; arg 1; arg 2; rw [hs0]
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]; abel
      _ = 0 := by rw [ih, hstep, add_zero]

theorem l2OpNorm_crossReachTerm_succ_le
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    l2OpNorm (crossReachTerm S Shat (i + 1)) ≤
      biquadContractionRate α β αhat βhat (l2OpNorm S.Nmat) (l2OpNorm Shat.Nmat) *
        l2OpNorm (crossReachTerm S Shat i) := by
  rw [crossReachTerm_succ hA hAhat i, ← Nmat_mul_one_kronecker_mul_transpose]
  have h2 : l2OpNorm (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ crossReachTerm S Shat i) * Shat.Nmatᵀ) ≤
      l2OpNorm S.Nmat * l2OpNorm Shat.Nmat * l2OpNorm (crossReachTerm S Shat i) := by
    calc l2OpNorm (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ crossReachTerm S Shat i) * Shat.Nmatᵀ)
        ≤ l2OpNorm (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ crossReachTerm S Shat i)) *
            l2OpNorm Shat.Nmat := by simpa [l2OpNorm_transpose] using l2OpNorm_mul_le _ Shat.Nmatᵀ
      _ ≤ (l2OpNorm S.Nmat * l2OpNorm (crossReachTerm S Shat i)) * l2OpNorm Shat.Nmat :=
          mul_le_mul_of_nonneg_right ((l2OpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
            (l2OpNorm_one_kronecker_le _) (l2OpNorm_nonneg _))) (l2OpNorm_nonneg _)
      _ = _ := by ring
  have hα := hA.alpha_pos; have hβ := hA.beta_pos
  have hαhat := hAhat.alpha_pos; have hβhat := hAhat.beta_pos
  calc l2OpNorm (biquadSylvBase S.A Shat.A
          (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ crossReachTerm S Shat i) * Shat.Nmatᵀ))
      ≤ (β * βhat / (α + αhat)) *
          l2OpNorm (S.Nmat * ((1 : Matrix m m ℝ) ⊗ₖ crossReachTerm S Shat i) * Shat.Nmatᵀ) :=
        l2OpNorm_biquadSylvBase_le hA hAhat _
    _ ≤ (β * βhat / (α + αhat)) *
          (l2OpNorm S.Nmat * l2OpNorm Shat.Nmat * l2OpNorm (crossReachTerm S Shat i)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [biquadContractionRate_def]; ring

theorem l2OpNorm_crossReachTerm_le
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    l2OpNorm (crossReachTerm S Shat i) ≤
      biquadContractionRate α β αhat βhat (l2OpNorm S.Nmat) (l2OpNorm Shat.Nmat) ^ i *
        l2OpNorm (crossReachTerm S Shat 0) := by
  let c := biquadContractionRate α β αhat βhat (l2OpNorm S.Nmat) (l2OpNorm Shat.Nmat)
  have hc0 : 0 ≤ c := biquadContractionRate_nonneg hA.alpha_pos hA.beta_pos hAhat.alpha_pos
    hAhat.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _)
  induction i with
  | zero => simp
  | succ i ih =>
    calc l2OpNorm (crossReachTerm S Shat (i + 1))
        ≤ c * l2OpNorm (crossReachTerm S Shat i) := l2OpNorm_crossReachTerm_succ_le hA hAhat i
      _ ≤ c * (c ^ i * l2OpNorm (crossReachTerm S Shat 0)) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (i + 1) * l2OpNorm (crossReachTerm S Shat 0) := by rw [pow_succ']; ring

theorem summable_crossReachTerm
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    Summable (crossReachTerm S Shat) := by
  let c := biquadContractionRate α β αhat βhat (l2OpNorm S.Nmat) (l2OpNorm Shat.Nmat)
  have hc0 : 0 ≤ c := biquadContractionRate_nonneg hA.alpha_pos hA.beta_pos hAhat.alpha_pos
    hAhat.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _)
  have hc1 : c < 1 := biquadContractionRate_lt_one hA.alpha_pos hA.beta_pos hAhat.alpha_pos
    hAhat.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _) hN hNhat
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hc0 hc1).mul_right (l2OpNorm (crossReachTerm S Shat 0))) fun i ↦
      (l2OpNorm_def _).symm.trans_le (l2OpNorm_crossReachTerm_le hA hAhat i)

end TwoSystem

/-- Reachability Gramian multi-integral term `P_{i+1}` over the nonnegative orthant. -/
def reachGramianTerm (S : BqoRealization n m p) (i : ℕ) : Matrix n n ℝ :=
  ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
    reachMap S i t * (reachMap S i t)ᵀ

theorem reachGramianTerm_def (S : BqoRealization n m p) (i : ℕ) :
    reachGramianTerm S i =
      ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        reachMap S i t * (reachMap S i t)ᵀ := rfl

theorem reachGramianTerm_eq_crossReachTerm (S : BqoRealization n m p) (i : ℕ) :
    reachGramianTerm S i = crossReachTerm S S i := rfl

theorem integrableOn_reachGramianIntegrand {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (i : ℕ) :
    IntegrableOn (fun t : Fin (i + 1) → ℝ ↦ reachMap S i t * (reachMap S i t)ᵀ)
      (Set.pi Set.univ fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)) :=
  integrableOn_crossReachIntegrand hA hA i

theorem reachGramianTerm_zero (S : BqoRealization n m p) :
    reachGramianTerm S 0 = biquadSylvBase S.A S.A (S.B * S.Bᵀ) := crossReachTerm_zero S S

theorem reachGramianTerm_succ {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (i : ℕ) :
    reachGramianTerm S (i + 1) =
      biquadSylvBase S.A S.A (∑ k : m, S.N k * reachGramianTerm S i * (S.N k)ᵀ) :=
  crossReachTerm_succ hA hA i

theorem reachGramianTerm_posSemidef {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (i : ℕ) : (reachGramianTerm S i).PosSemidef := by
  induction i with
  | zero =>
    rw [reachGramianTerm_zero]
    exact biquadSylvBase_posSemidef <| by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose S.B
  | succ i ih =>
    rw [reachGramianTerm_succ hA i]
    refine biquadSylvBase_posSemidef (Matrix.posSemidef_sum _ fun k _ ↦ ?_)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ih.mul_mul_conjTranspose_same (S.N k)

theorem reachGramianTerm_isSymm {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (i : ℕ) : (reachGramianTerm S i).IsSymm :=
  (reachGramianTerm_posSemidef hA i).isHermitian

theorem summable_reachGramianTerm {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    Summable (reachGramianTerm S) := summable_crossReachTerm hA hA hN hN

end ReachabilitySeries

section ReachabilityConvergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section TwoSystemConvergence

variable {r : Type*} [Fintype r] [DecidableEq r]

theorem tendsto_crossReachPartialSum_tsum
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    Tendsto (crossReachPartialSum S Shat) atTop (𝓝 (∑' i : ℕ, crossReachTerm S Shat i)) :=
  (summable_crossReachTerm hA hAhat hN hNhat).hasSum.tendsto_sum_nat

theorem tsum_crossReachTerm_eq
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    (∑' i : ℕ, crossReachTerm S Shat i) = crossReachGramian S Shat := by
  let X : Matrix n r ℝ := ∑' i : ℕ, crossReachTerm S Shat i
  have ht0 := tendsto_crossReachPartialSum_tsum hA hAhat hN hNhat
  have ht1 : Tendsto (fun ℓ : ℕ ↦ crossReachPartialSum S Shat (ℓ + 1)) atTop (𝓝 X) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht0
  have hlim : Tendsto (fun ℓ : ℕ ↦
      S.A * crossReachPartialSum S Shat (ℓ + 1) +
        crossReachPartialSum S Shat (ℓ + 1) * Shat.Aᵀ +
        ∑ k : m, S.N k * crossReachPartialSum S Shat ℓ * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)
      atTop
      (𝓝 (S.A * X + X * Shat.Aᵀ + ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ)) :=
    ((((((continuous_const.matrix_mul continuous_id).tendsto X).comp ht1).add
        (((continuous_id.matrix_mul continuous_const).tendsto X).comp ht1)).add
      (tendsto_finsetSum Finset.univ fun k _ ↦
        (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto
          X).comp ht0)).add tendsto_const_nhds)
  have hzero : S.A * X + X * Shat.Aᵀ + ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ = 0 :=
    tendsto_nhds_unique (hlim.congr fun ℓ ↦ crossReachPartialSum_sylv hA hAhat ℓ)
      tendsto_const_nhds
  exact (biquadSylvSolve_eq_of_eq_of_isUnit (isUnit_biquadSylvOp_of_bounds hA hAhat hN hNhat)
    (by simpa [biquadSylvOp_apply] using hzero)).symm

theorem tendsto_crossReachPartialSum
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    Tendsto (crossReachPartialSum S Shat) atTop (𝓝 (crossReachGramian S Shat)) := by
  rw [← tsum_crossReachTerm_eq hA hAhat hN hNhat]
  exact tendsto_crossReachPartialSum_tsum hA hAhat hN hNhat

end TwoSystemConvergence

theorem tsum_reachGramianTerm_eq {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    (∑' i : ℕ, reachGramianTerm S i) = reachGramian S := by
  simpa [reachGramianTerm_eq_crossReachTerm, crossReachGramian_self] using
    tsum_crossReachTerm_eq hA hA hN hN

end ReachabilityConvergence

end Papers.arxiv_2607_19507
