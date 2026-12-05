module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2610_13951.HankelRank

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Auxiliary Completions and Minimal Realization

Formalization under standard Lean axioms of Section 5.2 (Theorem `thm:minimal-completion`) and
Appendix A (uniqueness up to similarity) of Maxim V. Churilov, *Predictive Holonomy and Minimal
Completion of Coarse Dynamics* (`arXiv:2610.13951v1`).

## Main declarations

* `Papers.arxiv_2610_13951.LinearCompletion`: linear auxiliary completion `(A, H, B)` on `κ`
  reproducing `M.coarseProp t` for `t ≥ 0`.
* `LinearCompletion.augGen`, `LinearCompletion.obsMatrix`, `LinearCompletion.ctrlMatrix`,
  `LinearCompletion.IsControllable`, `LinearCompletion.IsObservable`,
  `LinearCompletion.reproduces_iff_forall_simplex`,
  `LinearCompletion.reproduces_iff_memoryMoment_eq`,
  `LinearCompletion.memoryMoment_eq`, `LinearCompletion.obsMatrix_mul_ctrlMatrix`,
  `LinearCompletion.obsMatrix_mul_H_mul_ctrlMatrix`.
* `CoarseMarkovChain.fineCompletion`, `CoarseMarkovChain.memoryMoment_eq_of_linearCompletion`,
  `CoarseMarkovChain.closureRank_le_card_of_linearCompletion`,
  `CoarseMarkovChain.exists_linearCompletion_card_le_rank_projQ`.
* `CoarseMarkovChain.minimalCompletion`, `CoarseMarkovChain.minimalCompletion_isControllable`,
  `CoarseMarkovChain.minimalCompletion_isObservable`,
  `CoarseMarkovChain.card_eq_closureRank_of_controllable_observable`,
  `CoarseMarkovChain.exists_similarity_of_controllable_observable`,
  `CoarseMarkovChain.exists_isUnit_similarity_of_controllable_observable`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 5.2: `LinearCompletion`,
  `fineCompletion`, `minimalCompletion`, `exists_similarity_of_controllable_observable`.
* App. A (lines 1012–1021): similarity uniqueness proof.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

public section

namespace Papers.arxiv_2610_13951
noncomputable section

/-! ### 1. Linear completions and moment characterization -/

/-- A linear auxiliary completion of `M` over hidden index type `κ`: a matrix triple `(A, H, B)`
whose augmented block generator `[K, A; B, H]` reproduces `M.coarseProp t` on `t ≥ 0`. -/
@[ext] structure LinearCompletion {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (M : CoarseMarkovChain ι α) (κ : Type*) [Fintype κ] [DecidableEq κ] where
  /-- Readout coupling `κ → α` feeding back into the coarse derivative. -/
  A : Matrix α κ ℝ
  /-- Auxiliary hidden generator on `κ`. -/
  H : Matrix κ κ ℝ
  /-- Excitation coupling `α → κ` driving the auxiliary state. -/
  B : Matrix κ α ℝ
  /-- Exact reproduction of `M.coarseProp t` for all `t ≥ 0`. -/
  reproduces : ∀ t : ℝ, 0 ≤ t →
    (NormedSpace.exp (t • Matrix.fromBlocks M.effGenK A B H)).toBlocks₁₁ = M.coarseProp t

section BlockHelpers

private lemma toBlocks₁₁_mul_fromBlocks {α κ : Type*} [Fintype α] [Fintype κ]
    {K : Matrix α α ℝ} {A : Matrix α κ ℝ} {B : Matrix κ α ℝ} {H : Matrix κ κ ℝ}
    (X : Matrix (α ⊕ κ) (α ⊕ κ) ℝ) :
    (Matrix.fromBlocks K A B H * X).toBlocks₁₁ = K * X.toBlocks₁₁ + A * X.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_multiply]; simp

private lemma toBlocks₂₁_mul_fromBlocks {α κ : Type*} [Fintype α] [Fintype κ]
    {K : Matrix α α ℝ} {A : Matrix α κ ℝ} {B : Matrix κ α ℝ} {H : Matrix κ κ ℝ}
    (X : Matrix (α ⊕ κ) (α ⊕ κ) ℝ) :
    (Matrix.fromBlocks K A B H * X).toBlocks₂₁ = B * X.toBlocks₁₁ + H * X.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_multiply]; simp

private lemma toBlocks₁₁_fromBlocks_pow_succ {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {K : Matrix α α ℝ} {A : Matrix α κ ℝ} {B : Matrix κ α ℝ}
    {H : Matrix κ κ ℝ} (n : ℕ) :
    (Matrix.fromBlocks K A B H ^ (n + 1)).toBlocks₁₁ =
      K * (Matrix.fromBlocks K A B H ^ n).toBlocks₁₁ +
        ∑ j ∈ Finset.range n,
          (A * H ^ j * B) * (Matrix.fromBlocks K A B H ^ (n - 1 - j)).toBlocks₁₁ := by
  have h21 : ∀ m : ℕ, (Matrix.fromBlocks K A B H ^ m).toBlocks₂₁ =
      ∑ j ∈ Finset.range m, H ^ j * B * (Matrix.fromBlocks K A B H ^ (m - 1 - j)).toBlocks₁₁ := by
    intro m; induction m with
    | zero => ext i b; simp [Matrix.toBlocks₂₁]
    | succ m ih =>
      rw [pow_succ', toBlocks₂₁_mul_fromBlocks, ih, Matrix.mul_sum, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, pow_zero, Matrix.one_mul, add_comm]
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_lt : j < m := Finset.mem_range.mp hj
      rw [show m - 1 - j = m - (j + 1) by omega, pow_succ']; simp only [Matrix.mul_assoc]
  rw [pow_succ', toBlocks₁₁_mul_fromBlocks, h21 n, Matrix.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mul_assoc])

private lemma hasDerivAt_matrix_iff {p q : Type*} {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ}
    {t : ℝ} : HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun u : ℝ ↦ f u i j) (f' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

private lemma hasDerivAt_mul_mat {p q r : Type*} [Fintype q] {f : ℝ → Matrix p q ℝ}
    {f' : Matrix p q ℝ} {g : ℝ → Matrix q r ℝ} {g' : Matrix q r ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u : ℝ ↦ f u * g u) (f' * g t + f t * g') t := by
  rw [hasDerivAt_matrix_iff] at hf hg ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hf i k).mul (hg k j)

private lemma contDiff_exp_smul_entry {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (i j : q) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) := by
  induction n generalizing i j with
  | zero =>
    exact contDiff_zero.mpr ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul X))
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦
      (hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t) i j).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) =
        fun t : ℝ ↦ ∑ c : q, NormedSpace.exp (t • X) i c * X c j := by
      ext t; simpa [Matrix.mul_apply] using
        (hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t) i j).deriv
    rw [hderiv]; exact ContDiff.sum fun c _ ↦ (ih i c).mul contDiff_const

private lemma iteratedDeriv_exp_smul_apply {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (i j : q) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) =
      fun t : ℝ ↦ (NormedSpace.exp (t • X) * X ^ n) i j := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    have h' := hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t)
    have hmul : HasDerivAt (fun u ↦ (NormedSpace.exp (u • X) * X ^ n) i j)
        ((NormedSpace.exp (t • X) * X * X ^ n) i j) t := by
      simpa [Matrix.mul_apply, Finset.sum_mul] using
        HasDerivAt.fun_sum fun c _ ↦ (h' i c).mul_const ((X ^ n) c j)
    simpa [Matrix.mul_assoc, pow_succ'] using hmul.deriv

private lemma iteratedDeriv_finset_sum {γ : Type*} (s : Finset γ) (f : γ → ℝ → ℝ)
    (hf : ∀ i ∈ s, ∀ m : ℕ, ContDiff ℝ m (f i)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, iteratedDeriv n (f i) t := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun u ↦ ∑ i ∈ s, f i u) = fun u ↦ ∑ i ∈ s, deriv (f i) u := by
      ext u; exact (HasDerivAt.fun_sum fun i hi ↦
        ((hf i hi 1).differentiable (by simp) u).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hd, ih (fun i u ↦ deriv (f i) u) fun i hi m ↦ by
      have hcd := hf i hi (m + 1); rw [Nat.cast_add, Nat.cast_one] at hcd
      exact (contDiff_succ_iff_deriv.mp hcd).2.2]
    simp_rw [← iteratedDeriv_succ']

private lemma iteratedDeriv_coarseProp_entry_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) (a b : α) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ M.coarseProp t a b) 0 ∧
      iteratedDeriv n (fun t : ℝ ↦ M.coarseProp t a b) 0 = M.responseMoment n a b := by
  have hsum_eq : (fun t : ℝ ↦ M.coarseProp t a b) = fun t ↦
      ∑ p : ι × ι, (M.C a p.1 * M.R p.2 b) * NormedSpace.exp (t • M.L) p.1 p.2 := by
    ext t; simp only [CoarseMarkovChain.coarseProp_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_cd : ∀ p : ι × ι, ∀ m : ℕ,
      ContDiff ℝ m (fun t ↦ (M.C a p.1 * M.R p.2 b) * NormedSpace.exp (t • M.L) p.1 p.2) :=
    fun p m ↦ contDiff_const.mul (contDiff_exp_smul_entry M.L p.1 p.2 m)
  refine ⟨by rw [hsum_eq]; exact (ContDiff.sum fun p _ ↦ hT_cd p n).contDiffAt, ?_⟩
  rw [hsum_eq, iteratedDeriv_finset_sum _ _ (fun p _ m ↦ hT_cd p m)]
  simp_rw [iteratedDeriv_const_mul _ ((contDiff_exp_smul_entry M.L _ _ n).contDiffAt),
    iteratedDeriv_exp_smul_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    Fintype.sum_prod_type, CoarseMarkovChain.responseMoment_def, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exp_series_hasSum_mul {p q r : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (X : Matrix q q ℝ) (B : Matrix q r ℝ) (a : p) (b : r) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * X ^ k * B) a b)
      ((A * NormedSpace.exp X * B) a b) := by
  have hsum : ∀ i j : q, HasSum (fun k : ℕ ↦ A a i * ((k.factorial⁻¹ : ℚ) • (X ^ k) i j) * B j b)
      (A a i * NormedSpace.exp X i j * B j b) := fun i j ↦
    ((Matrix.exp_series_hasSum_exp_apply X i j).mul_left (A a i)).mul_right (B j b)
  have hsum2 := hasSum_sum (s := Finset.univ) fun j _ ↦
    hasSum_sum (s := Finset.univ) fun i _ ↦ hsum i j
  refine (hsum2.congr_fun fun k ↦ ?_).trans_eq ?_
  · simp only [Rat.smul_def, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · simp [Matrix.mul_apply, Finset.sum_mul]

end BlockHelpers

namespace LinearCompletion
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {M : CoarseMarkovChain ι α} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The augmented block generator `[[K, A], [B, H]]` of a linear completion `S`. -/
def augGen (S : LinearCompletion M κ) : Matrix (α ⊕ κ) (α ⊕ κ) ℝ :=
  Matrix.fromBlocks M.effGenK S.A S.B S.H

/-- Definitional expansion of `LinearCompletion.augGen`. -/
theorem augGen_def (S : LinearCompletion M κ) :
    S.augGen = Matrix.fromBlocks M.effGenK S.A S.B S.H := by rfl

/-- Finite `p`-block observability matrix of a linear completion `S`. -/
def obsMatrix (S : LinearCompletion M κ) (p : ℕ) : Matrix (Fin p × α) κ ℝ :=
  Matrix.of fun x l ↦ (S.A * S.H ^ (x.1 : ℕ)) x.2 l

/-- Definitional expansion of `LinearCompletion.obsMatrix`. -/
theorem obsMatrix_def (S : LinearCompletion M κ) (p : ℕ) :
    S.obsMatrix p = Matrix.of fun x l ↦ (S.A * S.H ^ (x.1 : ℕ)) x.2 l := by rfl

/-- Entrywise formula for `LinearCompletion.obsMatrix`. -/
@[simp, grind =] theorem obsMatrix_apply (S : LinearCompletion M κ) (p : ℕ) (x : Fin p × α)
    (l : κ) : S.obsMatrix p x l = (S.A * S.H ^ (x.1 : ℕ)) x.2 l := by rfl

/-- Finite `q`-block controllability matrix of a linear completion `S`. -/
def ctrlMatrix (S : LinearCompletion M κ) (q : ℕ) : Matrix κ (Fin q × α) ℝ :=
  Matrix.of fun l y ↦ (S.H ^ (y.1 : ℕ) * S.B) l y.2

/-- Definitional expansion of `LinearCompletion.ctrlMatrix`. -/
theorem ctrlMatrix_def (S : LinearCompletion M κ) (q : ℕ) :
    S.ctrlMatrix q = Matrix.of fun l y ↦ (S.H ^ (y.1 : ℕ) * S.B) l y.2 := by rfl

/-- Entrywise formula for `LinearCompletion.ctrlMatrix`. -/
@[simp, grind =] theorem ctrlMatrix_apply (S : LinearCompletion M κ) (q : ℕ) (l : κ)
    (y : Fin q × α) : S.ctrlMatrix q l y = (S.H ^ (y.1 : ℕ) * S.B) l y.2 := by rfl

/-- A linear completion `S` is **controllable** if the ranges of `S.H ^ k * S.B` span `κ → ℝ`. -/
def IsControllable (S : LinearCompletion M κ) : Prop :=
  ⨆ k : ℕ, LinearMap.range (S.H ^ k * S.B).mulVecLin = ⊤

/-- Definitional expansion of `LinearCompletion.IsControllable`. -/
theorem isControllable_def (S : LinearCompletion M κ) :
    S.IsControllable ↔ ⨆ k : ℕ, LinearMap.range (S.H ^ k * S.B).mulVecLin = ⊤ := Iff.rfl

/-- Unfolding characterization of `LinearCompletion.IsControllable`. -/
@[simp, grind =] theorem isControllable_iff (S : LinearCompletion M κ) :
    S.IsControllable ↔ ⨆ k : ℕ, LinearMap.range (S.H ^ k * S.B).mulVecLin = ⊤ := Iff.rfl

/-- A linear completion `S` is **observable** if the common kernel of `S.A * S.H ^ k` is `⊥`. -/
def IsObservable (S : LinearCompletion M κ) : Prop :=
  ⨅ k : ℕ, LinearMap.ker (S.A * S.H ^ k).mulVecLin = ⊥

/-- Definitional expansion of `LinearCompletion.IsObservable`. -/
theorem isObservable_def (S : LinearCompletion M κ) :
    S.IsObservable ↔ ⨅ k : ℕ, LinearMap.ker (S.A * S.H ^ k).mulVecLin = ⊥ := Iff.rfl

/-- Unfolding characterization of `LinearCompletion.IsObservable`. -/
@[simp, grind =] theorem isObservable_iff (S : LinearCompletion M κ) :
    S.IsObservable ↔ ⨅ k : ℕ, LinearMap.ker (S.A * S.H ^ k).mulVecLin = ⊥ := Iff.rfl

/-- Reproduction of `M.coarseProp t` for `t ≥ 0` is equivalent to agreeing on `Δ_α`. -/
theorem reproduces_iff_forall_simplex (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) :
    (∀ t : ℝ, 0 ≤ t →
        (NormedSpace.exp (t • Matrix.fromBlocks M.effGenK A B H)).toBlocks₁₁ = M.coarseProp t) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ q₀ : α → ℝ, IsSimplexVec q₀ →
        (NormedSpace.exp (t • Matrix.fromBlocks M.effGenK A B H)).toBlocks₁₁ *ᵥ q₀ =
          M.coarseProp t *ᵥ q₀ := by
  refine ⟨fun h t ht q₀ _ ↦ by rw [h t ht], fun h t ht ↦ ?_⟩
  ext a b; simpa [Matrix.mulVec_single] using
    congrFun (h t ht (Pi.single b (1 : ℝ)) (isSimplexVec_single b)) a

/-- A triple `(A, H, B)` defines a linear completion iff `A * H ^ k * B = M_k` for all `k`. -/
theorem reproduces_iff_memoryMoment_eq (A : Matrix α κ ℝ) (H : Matrix κ κ ℝ) (B : Matrix κ α ℝ) :
    (∀ t : ℝ, 0 ≤ t →
        (NormedSpace.exp (t • Matrix.fromBlocks M.effGenK A B H)).toBlocks₁₁ = M.coarseProp t) ↔
      ∀ k : ℕ, A * H ^ k * B = M.memoryMoment k := by
  let G : Matrix (α ⊕ κ) (α ⊕ κ) ℝ := Matrix.fromBlocks M.effGenK A B H
  constructor
  · intro hrep
    have hpow : ∀ n : ℕ, (G ^ n).toBlocks₁₁ = M.responseMoment n := fun n ↦ by
      ext a b; have ⟨hT_at, h3⟩ := iteratedDeriv_coarseProp_entry_zero M a b n
      have h1 : iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • G) (Sum.inl a) (Sum.inl b)) 0 =
          (G ^ n).toBlocks₁₁ a b := by
        rw [congrFun (iteratedDeriv_exp_smul_apply G (Sum.inl a) (Sum.inl b) n) 0, zero_smul,
          NormedSpace.exp_zero, Matrix.one_mul]; rfl
      have h2 : iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • G) (Sum.inl a) (Sum.inl b)) 0 =
          iteratedDeriv n (fun t : ℝ ↦ M.coarseProp t a b) 0 := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
            (contDiff_exp_smul_entry G (Sum.inl a) (Sum.inl b) n).contDiffAt Set.self_mem_Ici,
          ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hT_at Set.self_mem_Ici]
        exact iteratedDerivWithin_congr (fun t ht ↦ congrFun (congrFun (hrep t ht) a) b)
          Set.self_mem_Ici
      rw [← h1, h2, h3]
    refine M.memoryMoment_unique_of_recurrence (fun j ↦ A * H ^ j * B) fun n _ ↦ ?_
    have hrec := toBlocks₁₁_fromBlocks_pow_succ (K := M.effGenK) (A := A) (B := B) (H := H) n
    change (G ^ (n + 1)).toBlocks₁₁ = _ at hrec; rw [hpow (n + 1), hpow n] at hrec
    exact hrec.trans (congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hpow (n - 1 - j)]))
  · intro hmom
    have hker : ∀ τ : ℝ, A * NormedSpace.exp (τ • H) * B = M.memKernel τ := fun τ ↦ by
      ext a b
      have h1 := exp_series_hasSum_mul A (τ • H) B a b
      have h2 := exp_series_hasSum_mul M.returnOpA (τ • M.hiddenGenH) M.exitOpB a b
      have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * (τ • H) ^ k * B) a b) =
          fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
            (M.returnOpA * (τ • M.hiddenGenH) ^ k * M.exitOpB) a b := by
        funext k; congr 1; rw [smul_pow, smul_pow, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hmom k, M.memoryMoment_def k]
      rw [heq] at h1; exact h1.unique h2
    let U : ℝ → Matrix α α ℝ := fun t ↦ (NormedSpace.exp (t • G)).toBlocks₁₁
    let V : ℝ → Matrix κ α ℝ := fun t ↦ (NormedSpace.exp (t • G)).toBlocks₂₁
    have hU_deriv : ∀ t : ℝ, HasDerivAt U (M.effGenK * U t + A * V t) t := fun t ↦ by
      have hd := hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul_left G t)
      rw [← toBlocks₁₁_mul_fromBlocks (NormedSpace.exp (t • G))]
      exact hasDerivAt_matrix_iff.mpr fun a b ↦ hd (Sum.inl a) (Sum.inl b)
    have hV_deriv : ∀ t : ℝ, HasDerivAt V (B * U t + H * V t) t := fun t ↦ by
      have hd := hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul_left G t)
      rw [← toBlocks₂₁_mul_fromBlocks (NormedSpace.exp (t • G))]
      exact hasDerivAt_matrix_iff.mpr fun i b ↦ hd (Sum.inr i) (Sum.inl b)
    have hU_cont : Continuous U := continuous_matrix fun a b ↦
      (continuous_apply_apply (Sum.inl a) (Sum.inl b)).comp (Matrix.continuous_exp_smul G)
    have hF_cont : ∀ t : ℝ, Continuous fun τ ↦ NormedSpace.exp ((t - τ) • H) * B * U τ := fun t ↦
      (((Matrix.continuous_exp_smul H).comp
        (continuous_const.sub continuous_id)).matrix_mul continuous_const).matrix_mul hU_cont
    have hV_int : ∀ t : ℝ, V t = Matrix.matrixIntervalIntegral
        (fun τ ↦ NormedSpace.exp ((t - τ) • H) * B * U τ) 0 t := fun t ↦ by
      have hderiv : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun τ ↦ NormedSpace.exp ((t - τ) • H) * V τ)
          (NormedSpace.exp ((t - τ) • H) * B * U τ) τ := fun τ _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • H))
            (-(NormedSpace.exp ((t - τ) • H) * H)) τ := by
          rw [hasDerivAt_matrix_iff]; intro i j
          simpa [Function.comp_def] using
            ((hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul H (t - τ))) i j).comp τ
              ((hasDerivAt_id τ).const_sub t)
        have hprod := hasDerivAt_mul_mat h1 (hV_deriv τ)
        have hsimp : -(NormedSpace.exp ((t - τ) • H) * H) * V τ +
            NormedSpace.exp ((t - τ) • H) * (B * U τ + H * V τ) =
            NormedSpace.exp ((t - τ) • H) * B * U τ := by
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        rwa [hsimp] at hprod
      have hV0 : V 0 = 0 := by ext i b; simp [V, Matrix.toBlocks₂₁]
      simpa [hV0] using (Matrix.matrixIntervalIntegral_deriv_eq_sub_of_continuousOn hderiv
        (hF_cont t).continuousOn).symm
    refine M.volterra_solution_unique_of_hasDerivAt
      (by ext a b; simp [Matrix.toBlocks₁₁, Matrix.one_apply]) fun t _ ↦ ?_
    have hconv : A * V t =
        Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * U (t - τ)) 0 t := by
      rw [hV_int t, ← Matrix.matrixIntervalIntegral_const_mul A fun k b ↦
        Matrix.intervalIntegrable_apply_of_continuousOn (hF_cont t).continuousOn k b]
      ext a b; simp only [Matrix.matrixIntervalIntegral_apply]
      have hshift : (fun τ : ℝ ↦ (A * (NormedSpace.exp ((t - τ) • H) * B * U τ)) a b) =
          fun τ ↦ (M.memKernel (t - τ) * U (t - (t - τ))) a b := by
        funext τ; simp [← hker (t - τ), Matrix.mul_assoc]
      rw [hshift]; simpa [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
        (a := 0) (b := t) (fun u ↦ (M.memKernel u * U (t - u)) a b) t
    rw [← hconv]; exact hU_deriv t

/-- Every linear completion realizes the exact memory moments `S.A * S.H ^ k * S.B = M_k`. -/
theorem memoryMoment_eq (S : LinearCompletion M κ) (k : ℕ) :
    S.A * S.H ^ k * S.B = M.memoryMoment k :=
  (reproduces_iff_memoryMoment_eq S.A S.H S.B).mp S.reproduces k

/-- Block Hankel factorization `H_{p,q} = O_p(S) * C_q(S)` through any linear completion `S`. -/
theorem obsMatrix_mul_ctrlMatrix (S : LinearCompletion M κ) (p q : ℕ) :
    S.obsMatrix p * S.ctrlMatrix q = M.blockHankel p q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, obsMatrix_apply, ctrlMatrix_apply,
    CoarseMarkovChain.blockHankel_apply]
  have h : ((S.A * S.H ^ (i : ℕ)) * (S.H ^ (j : ℕ) * S.B)) a b =
      M.memoryMoment ((i : ℕ) + (j : ℕ)) a b := by
    rw [← S.memoryMoment_eq, pow_add]; simp only [Matrix.mul_assoc]
  simpa [Matrix.mul_apply] using h

/-- Shifted Hankel factorization `H^+_{p,q} = O_p(S) * S.H * C_q(S)` through any completion `S`. -/
theorem obsMatrix_mul_H_mul_ctrlMatrix (S : LinearCompletion M κ) (p q : ℕ) :
    S.obsMatrix p * S.H * S.ctrlMatrix q = M.blockHankelShift p q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, obsMatrix_apply, ctrlMatrix_apply,
    CoarseMarkovChain.blockHankelShift_apply]
  have h : ((S.A * S.H ^ (i : ℕ)) * S.H * (S.H ^ (j : ℕ) * S.B)) a b =
      M.memoryMoment ((i : ℕ) + (j : ℕ) + 1) a b := by
    rw [← S.memoryMoment_eq, show (i : ℕ) + (j : ℕ) + 1 = (i : ℕ) + 1 + (j : ℕ) by omega,
      pow_add, pow_add, pow_one]; simp only [Matrix.mul_assoc]
  simpa [Matrix.mul_apply, Finset.sum_mul] using h

private lemma hankelOp_eq_comp_of_completion (S : LinearCompletion M κ) :
    M.hankelOp = (obsSeriesLin S.A S.H).comp (ctrlSeriesLin S.H S.B) := by
  refine LinearMap.ext fun u ↦ funext fun i ↦ funext fun a ↦ ?_
  simp only [LinearMap.comp_apply, M.hankelOp_apply, obsSeriesLin_apply, ctrlSeriesLin_def]
  rw [Matrix.mulVec_sum]; refine congrFun (Finset.sum_congr rfl fun j _ ↦ ?_) a
  rw [Matrix.mulVec_mulVec, ← S.memoryMoment_eq (i + j), pow_add]; simp only [Matrix.mul_assoc]

end LinearCompletion

/-! ### 2. Fine completion, dimension bounds, minimal completion, and similarity -/

namespace CoarseMarkovChain
section MinimalCompletion
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- Microscopic triple `(A, H, B)` as an exact linear completion of `M` over `ι`. -/
def fineCompletion : LinearCompletion M ι where
  A := M.returnOpA; H := M.hiddenGenH; B := M.exitOpB
  reproduces := by intro t _; exact (M.coarseProp_eq_fromBlocks_exp t).symm

/-- Every linear completion realizes the exact memory moments `S.A * S.H ^ k * S.B = M_k`. -/
theorem memoryMoment_eq_of_linearCompletion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : LinearCompletion M κ) (k : ℕ) : S.A * S.H ^ k * S.B = M.memoryMoment k :=
  S.memoryMoment_eq k

/-- Dimension lower bound: every linear completion has dimension at least `M.closureRank`. -/
theorem closureRank_le_card_of_linearCompletion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : LinearCompletion M κ) : M.closureRank ≤ Fintype.card κ := by
  rw [closureRank_def, S.hankelOp_eq_comp_of_completion]
  have hle : LinearMap.range ((obsSeriesLin S.A S.H).comp (ctrlSeriesLin S.H S.B)) ≤
      LinearMap.range (obsSeriesLin S.A S.H) := LinearMap.range_comp_le_range _ _
  have hfin := LinearMap.finrank_range_le (obsSeriesLin S.A S.H)
  rw [Module.finrank_fintype_fun_eq_card] at hfin; exact (Submodule.finrank_mono hle).trans hfin

/-- Existence of a linear completion of dimension at most `rank Q` by factoring `M.projQ`. -/
theorem exists_linearCompletion_card_le_rank_projQ :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
      Fintype.card κ ≤ M.projQ.rank ∧ Nonempty (LinearCompletion M κ) := by
  obtain ⟨LQ, RQ, hQ⟩ := M.projQ.exists_eq_mul_fin_rank
  let A' := M.returnOpA * LQ; let H' := RQ * M.L * LQ; let B' := RQ * M.L * M.R
  have hpow : ∀ k : ℕ, LQ * (H' ^ k * B') = M.hiddenGenH ^ k * M.exitOpB := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.one_mul]
              calc LQ * B' = (LQ * RQ) * M.L * M.R := by simp only [B', Matrix.mul_assoc]
                _ = M.exitOpB := by rw [← hQ, exitOpB_def]
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc,
        show LQ * (H' * (H' ^ k * B')) = (LQ * RQ) * M.L * (LQ * (H' ^ k * B')) by
          simp only [H', Matrix.mul_assoc], ← hQ, ih,
        ← M.projQ_mul_hiddenGenH_pow_mul_exitOpB k, hiddenGenH_def]
      simp only [Matrix.mul_assoc]
  have hmom : ∀ k : ℕ, A' * H' ^ k * B' = M.memoryMoment k := fun k ↦ by
    calc A' * H' ^ k * B'
        = M.returnOpA * (LQ * (H' ^ k * B')) := by simp only [A', Matrix.mul_assoc]
      _ = M.memoryMoment k := by rw [hpow k, memoryMoment_def, Matrix.mul_assoc]
  exact ⟨Fin M.projQ.rank, inferInstance, inferInstance, (Fintype.card_fin _).le,
    ⟨⟨A', H', B', (LinearCompletion.reproduces_iff_memoryMoment_eq A' H' B').mpr hmom⟩⟩⟩

private def hankelShiftLin : (ℕ → (α → ℝ)) →ₗ[ℝ] (ℕ → (α → ℝ)) where
  toFun f i := f (i + 1); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma hankelShiftLin_hankelOp (u : ℕ →₀ (α → ℝ)) :
    hankelShiftLin (M.hankelOp u) = M.hankelOp (u.mapDomain Nat.succ) := by
  ext i a
  have hsum := Finsupp.sum_mapDomain_index (f := Nat.succ) (s := u)
    (h := fun j w ↦ M.memoryMoment (i + j) *ᵥ w)
    (fun _ ↦ Matrix.mulVec_zero _) (fun _ _ _ ↦ Matrix.mulVec_add _ _ _)
  simp only [hankelShiftLin, LinearMap.coe_mk, AddHom.coe_mk, M.hankelOp_apply]
  change (∑ j ∈ u.support, M.memoryMoment (i + 1 + j) *ᵥ u j) a =
    ((u.mapDomain Nat.succ).sum fun j w ↦ M.memoryMoment (i + j) *ᵥ w) a
  rw [hsum]
  exact congrFun (Finset.sum_congr rfl fun j _ ↦ by rw [show i + 1 + j = i + (j + 1) by omega]) a

private def hankelRangeShift : LinearMap.range M.hankelOp →ₗ[ℝ] LinearMap.range M.hankelOp :=
  (hankelShiftLin (α := α)).restrict fun _ ⟨u, hu⟩ ↦
    ⟨u.mapDomain Nat.succ, by rw [← hu, M.hankelShiftLin_hankelOp]⟩

private def hankelRangeB : (α → ℝ) →ₗ[ℝ] LinearMap.range M.hankelOp :=
  (M.hankelOp.comp (Finsupp.lsingle 0)).codRestrict _ fun v ↦ ⟨Finsupp.single 0 v, rfl⟩

private def hankelRangeA : LinearMap.range M.hankelOp →ₗ[ℝ] (α → ℝ) where
  toFun x := (x : ℕ → (α → ℝ)) 0; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma hankelRangeShift_pow_apply (x : LinearMap.range M.hankelOp) (k i : ℕ) :
    (((M.hankelRangeShift ^ k) x : LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) i =
      (x : ℕ → (α → ℝ)) (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    change (((M.hankelRangeShift ^ k) x : LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) (i + 1) = _
    rw [ih (i + 1), show i + 1 + k = i + (k + 1) by omega]

private lemma hankelRangeA_pow_hankelRangeB (k : ℕ) (v : α → ℝ) :
    M.hankelRangeA ((M.hankelRangeShift ^ k) (M.hankelRangeB v)) = M.memoryMoment k *ᵥ v := by
  change (((M.hankelRangeShift ^ k) (M.hankelRangeB v) : LinearMap.range M.hankelOp) :
    ℕ → (α → ℝ)) 0 = _
  rw [M.hankelRangeShift_pow_apply, zero_add]
  change M.hankelOp (Finsupp.single 0 v) k = _; rw [M.hankelOp_single, add_zero]

private noncomputable def hankelRangeBasis :
    Module.Basis (Fin M.closureRank) ℝ (LinearMap.range M.hankelOp) := by
  have := M.finiteDimensional_range_hankelOp
  exact (Module.finBasis ℝ (LinearMap.range M.hankelOp)).reindex (finCongr M.closureRank_def.symm)

/-- Constructive minimal completion of dimension `M.closureRank` built from the shift operator on
`LinearMap.range M.hankelOp`. -/
def minimalCompletion : LinearCompletion M (Fin M.closureRank) :=
  let b := M.hankelRangeBasis; let e := Pi.basisFun ℝ α
  let A := LinearMap.toMatrix b e M.hankelRangeA
  let H := LinearMap.toMatrix b b M.hankelRangeShift
  let B := LinearMap.toMatrix e b M.hankelRangeB
  have hmom : ∀ k : ℕ, A * H ^ k * B = M.memoryMoment k := fun k ↦ by
    have hcomp : A * H ^ k * B = LinearMap.toMatrix e e
        (M.hankelRangeA.comp ((M.hankelRangeShift ^ k).comp M.hankelRangeB)) := by
      dsimp only [A, H, B]
      rw [LinearMap.toMatrix_pow b M.hankelRangeShift k, Matrix.mul_assoc,
        ← LinearMap.toMatrix_comp e b b, ← LinearMap.toMatrix_comp e b e]
    have hlin : M.hankelRangeA.comp ((M.hankelRangeShift ^ k).comp M.hankelRangeB) =
        (M.memoryMoment k).mulVecLin :=
      LinearMap.ext fun v ↦ funext fun i ↦ congrFun (M.hankelRangeA_pow_hankelRangeB k v) i
    rw [hcomp, hlin]; ext a c; rw [LinearMap.toMatrix_apply]
    simp [e, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVec_single]
  ⟨A, H, B, (LinearCompletion.reproduces_iff_memoryMoment_eq A H B).mpr hmom⟩

private lemma minimalCompletion_intertwines :
    let b := M.hankelRangeBasis
    (∀ v : α → ℝ, b.equivFun (M.hankelRangeB v) = M.minimalCompletion.B *ᵥ v) ∧
    (∀ x, b.equivFun (M.hankelRangeShift x) = M.minimalCompletion.H *ᵥ b.equivFun x) ∧
    (∀ x, M.minimalCompletion.A *ᵥ b.equivFun x = M.hankelRangeA x) := by
  have hpi : ∀ w : α → ℝ, ⇑((Pi.basisFun ℝ α).repr w) = w := fun w ↦
    funext fun a ↦ by simp [Pi.basisFun_repr]
  refine ⟨fun v ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := (LinearMap.toMatrix_mulVec_repr
      (Pi.basisFun ℝ α) M.hankelRangeBasis M.hankelRangeB v).symm
    rw [hpi v] at h; simpa [minimalCompletion] using h
  · simpa [minimalCompletion] using (LinearMap.toMatrix_mulVec_repr
      M.hankelRangeBasis M.hankelRangeBasis M.hankelRangeShift x).symm
  · have h := LinearMap.toMatrix_mulVec_repr M.hankelRangeBasis (Pi.basisFun ℝ α) M.hankelRangeA x
    rw [hpi] at h; simpa [minimalCompletion] using h

private lemma minimalCompletion_intertwines_pow (k : ℕ) (x : LinearMap.range M.hankelOp) :
    M.hankelRangeBasis.equivFun ((M.hankelRangeShift ^ k) x) =
      M.minimalCompletion.H ^ k *ᵥ M.hankelRangeBasis.equivFun x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      M.minimalCompletion_intertwines.2.1, ih, Matrix.mulVec_mulVec]

/-- The constructed `M.minimalCompletion` is controllable. -/
theorem minimalCompletion_isControllable : M.minimalCompletion.IsControllable := by
  rw [LinearCompletion.isControllable_iff, eq_top_iff]; intro y _
  obtain ⟨u, hu⟩ : ∃ u : ℕ →₀ (α → ℝ),
      M.hankelOp u = (M.hankelRangeBasis.equivFun.symm y : ℕ → (α → ℝ)) :=
    (M.hankelRangeBasis.equivFun.symm y).2
  have hsum_range : M.hankelRangeBasis.equivFun.symm y =
      ∑ k ∈ u.support, (M.hankelRangeShift ^ k) (M.hankelRangeB (u k)) := by
    apply Subtype.ext; rw [← hu]; ext i a
    simp only [Submodule.coe_sum, Finset.sum_apply, M.hankelOp_apply, M.hankelRangeShift_pow_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (M.memoryMoment (i + k) *ᵥ u k) a = M.hankelOp (Finsupp.single 0 (u k)) (i + k) a
    rw [M.hankelOp_single, add_zero]
  have hy : y = ∑ k ∈ u.support,
      (M.minimalCompletion.H ^ k * M.minimalCompletion.B) *ᵥ u k := by
    calc y = M.hankelRangeBasis.equivFun (M.hankelRangeBasis.equivFun.symm y) :=
          (M.hankelRangeBasis.equivFun.apply_symm_apply y).symm
      _ = ∑ k ∈ u.support, M.hankelRangeBasis.equivFun
          ((M.hankelRangeShift ^ k) (M.hankelRangeB (u k))) := by
            rw [hsum_range]; exact map_sum M.hankelRangeBasis.equivFun _ _
      _ = ∑ k ∈ u.support, (M.minimalCompletion.H ^ k * M.minimalCompletion.B) *ᵥ u k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [M.minimalCompletion_intertwines_pow, M.minimalCompletion_intertwines.1,
              Matrix.mulVec_mulVec]
  rw [hy]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k ⟨u k, rfl⟩

/-- The constructed `M.minimalCompletion` is observable. -/
theorem minimalCompletion_isObservable : M.minimalCompletion.IsObservable := by
  rw [LinearCompletion.isObservable_iff, eq_bot_iff]; intro y hy
  rw [Submodule.mem_iInf] at hy
  apply M.hankelRangeBasis.equivFun.symm.injective; rw [map_zero]; apply Subtype.ext; ext k a
  have hyk := hy k; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyk
  have h1 : M.hankelRangeA ((M.hankelRangeShift ^ k) (M.hankelRangeBasis.equivFun.symm y)) = 0 := by
    rw [← M.minimalCompletion_intertwines.2.2, M.minimalCompletion_intertwines_pow,
      Matrix.mulVec_mulVec, M.hankelRangeBasis.equivFun.apply_symm_apply y, hyk]
  have h2 := congrFun h1 a
  change (((M.hankelRangeShift ^ k) (M.hankelRangeBasis.equivFun.symm y) :
    LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) 0 a = 0 at h2
  rwa [M.hankelRangeShift_pow_apply, zero_add] at h2

/-- Any controllable and observable linear completion has dimension equal to `M.closureRank`. -/
theorem card_eq_closureRank_of_controllable_observable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : LinearCompletion M κ} (hc : S.IsControllable) (ho : S.IsObservable) :
    Fintype.card κ = M.closureRank := by
  have hsurj : LinearMap.range (ctrlSeriesLin S.H S.B) = ⊤ := by
    rw [range_ctrlSeriesLin_eq]; exact hc
  have hinj : LinearMap.ker (obsSeriesLin S.A S.H) = ⊥ := by
    rw [ker_obsSeriesLin_eq]; exact ho
  have hrange : LinearMap.range M.hankelOp = LinearMap.range (obsSeriesLin S.A S.H) := by
    rw [S.hankelOp_eq_comp_of_completion, LinearMap.range_comp, hsurj, Submodule.map_top]
  rw [closureRank_def, hrange]
  have hker := (obsSeriesLin S.A S.H).finrank_range_add_finrank_ker
  rw [hinj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hker; exact hker.symm

private noncomputable def obsEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : LinearCompletion M κ} (hc : S.IsControllable) (ho : S.IsObservable) :
    (κ → ℝ) ≃ₗ[ℝ] LinearMap.range M.hankelOp :=
  have hsurj : LinearMap.range (ctrlSeriesLin S.H S.B) = ⊤ := by
    rw [range_ctrlSeriesLin_eq]; exact hc
  have hinj : LinearMap.ker (obsSeriesLin S.A S.H) = ⊥ := by
    rw [ker_obsSeriesLin_eq]; exact ho
  have hrange : LinearMap.range (obsSeriesLin S.A S.H) = LinearMap.range M.hankelOp := by
    rw [S.hankelOp_eq_comp_of_completion, LinearMap.range_comp, hsurj, Submodule.map_top]
  LinearEquiv.ofBijective ((obsSeriesLin S.A S.H).codRestrict (LinearMap.range M.hankelOp) fun x ↦
    by rw [← hrange]; exact ⟨x, rfl⟩)
    ⟨fun x y hxy ↦ LinearMap.ker_eq_bot.mp hinj (Subtype.ext_iff.mp hxy),
      fun ⟨_, hy⟩ ↦ by rw [← hrange] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩

private lemma obsEquiv_apply_val {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : LinearCompletion M κ} (hc : S.IsControllable) (ho : S.IsObservable) (x : κ → ℝ) :
    ((M.obsEquiv hc ho x : LinearMap.range M.hankelOp) : ℕ → (α → ℝ)) = obsSeriesLin S.A S.H x :=
  rfl

/-- Uniqueness up to invertible hidden-state similarity for any two controllable and observable
linear completions `S₁` and `S₂`. -/
theorem exists_similarity_of_controllable_observable
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {S₁ : LinearCompletion M κ₁} {S₂ : LinearCompletion M κ₂}
    (hc₁ : S₁.IsControllable) (ho₁ : S₁.IsObservable)
    (hc₂ : S₂.IsControllable) (ho₂ : S₂.IsObservable) :
    Fintype.card κ₁ = M.closureRank ∧ Fintype.card κ₂ = M.closureRank ∧
      ∃ (T : Matrix κ₂ κ₁ ℝ) (Tinv : Matrix κ₁ κ₂ ℝ),
        Tinv * T = 1 ∧ T * Tinv = 1 ∧
        T * S₁.H = S₂.H * T ∧ T * S₁.B = S₂.B ∧ S₁.A = S₂.A * T := by
  refine ⟨M.card_eq_closureRank_of_controllable_observable hc₁ ho₁,
    M.card_eq_closureRank_of_controllable_observable hc₂ ho₂, ?_⟩
  let e₁ := M.obsEquiv hc₁ ho₁; let e₂ := M.obsEquiv hc₂ ho₂
  let φ : (κ₁ → ℝ) ≃ₗ[ℝ] (κ₂ → ℝ) := e₁.trans e₂.symm
  let T : Matrix κ₂ κ₁ ℝ := LinearMap.toMatrix' φ.toLinearMap
  let Tinv : Matrix κ₁ κ₂ ℝ := LinearMap.toMatrix' φ.symm.toLinearMap
  have hT_mulVec : ∀ x : κ₁ → ℝ, T *ᵥ x = φ x := fun x ↦ by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hobs : ∀ x : κ₁ → ℝ, ∀ i : ℕ,
      (S₂.A * S₂.H ^ i) *ᵥ φ x = (S₁.A * S₁.H ^ i) *ᵥ x := fun x i ↦ by
    have h := congrFun (congrArg Subtype.val (e₂.apply_symm_apply (e₁ x))) i
    dsimp only [φ, e₁, e₂, LinearEquiv.trans_apply] at h
    rwa [obsEquiv_apply_val, obsEquiv_apply_val, obsSeriesLin_apply, obsSeriesLin_apply] at h
  have hobs₂_inj : Function.Injective (obsSeriesLin S₂.A S₂.H) :=
    LinearMap.ker_eq_bot.mp (by rw [ker_obsSeriesLin_eq]; exact ho₂)
  refine ⟨T, Tinv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (φ.symm.toLinearMap.comp φ.toLinearMap) = 1; simp
  · rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (φ.toLinearMap.comp φ.symm.toLinearMap) = 1; simp
  · ext k l
    have hvec : ∀ x : κ₁ → ℝ, T *ᵥ (S₁.H *ᵥ x) = S₂.H *ᵥ (T *ᵥ x) := fun x ↦ by
      rw [hT_mulVec, hT_mulVec]; apply hobs₂_inj; ext i a
      simp only [obsSeriesLin_apply]
      rw [hobs (S₁.H *ᵥ x) i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc S₁.A, Matrix.mul_assoc S₂.A, ← pow_succ, ← pow_succ, hobs x (i + 1)]
    have h := congrFun (hvec (Pi.single l 1)) k
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, Matrix.col_apply] using h
  · ext k b
    have hvec : ∀ v : α → ℝ, T *ᵥ (S₁.B *ᵥ v) = S₂.B *ᵥ v := fun v ↦ by
      rw [hT_mulVec]; apply hobs₂_inj; ext i a
      simp only [obsSeriesLin_apply]
      rw [hobs (S₁.B *ᵥ v) i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, S₁.memoryMoment_eq,
        S₂.memoryMoment_eq]
    have h := congrFun (hvec (Pi.single b 1)) k; rw [Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, Matrix.col_apply] using h
  · ext a l; have h := (congrFun (hobs (Pi.single l 1) 0) a).symm
    rw [← hT_mulVec, Matrix.mulVec_mulVec] at h
    simpa [pow_zero, Matrix.mul_one, Matrix.mulVec_single, Matrix.col_apply] using h

/-- Same-carrier form of similarity uniqueness with `IsUnit T`. -/
theorem exists_isUnit_similarity_of_controllable_observable
    {κ : Type*} [Fintype κ] [DecidableEq κ] {S₁ S₂ : LinearCompletion M κ}
    (hc₁ : S₁.IsControllable) (ho₁ : S₁.IsObservable)
    (hc₂ : S₂.IsControllable) (ho₂ : S₂.IsObservable) :
    ∃ T : Matrix κ κ ℝ, IsUnit T ∧
      T * S₁.H = S₂.H * T ∧ T * S₁.B = S₂.B ∧ S₁.A = S₂.A * T := by
  obtain ⟨_, _, T, _, h1, _, hH, hB, hA⟩ :=
    M.exists_similarity_of_controllable_observable hc₁ ho₁ hc₂ ho₂
  exact ⟨T, (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse h1), hH, hB, hA⟩

/-- A linear completion `S : LinearCompletion M κ` is both controllable and observable if and only
if its auxiliary dimension `Fintype.card κ` equals `M.closureRank`. -/
theorem isControllable_and_isObservable_iff_card_eq_closureRank
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : LinearCompletion M κ) :
    (S.IsControllable ∧ S.IsObservable) ↔ Fintype.card κ = M.closureRank := by
  refine ⟨fun ⟨hc, ho⟩ ↦ M.card_eq_closureRank_of_controllable_observable hc ho, fun hcard ↦ ?_⟩
  have := M.finiteDimensional_range_hankelOp
  have hle_obs : LinearMap.range M.hankelOp ≤ LinearMap.range (obsSeriesLin S.A S.H) := by
    rw [S.hankelOp_eq_comp_of_completion]
    exact LinearMap.range_comp_le_range _ _
  have hcl_le : M.closureRank ≤ Module.finrank ℝ (LinearMap.range (obsSeriesLin S.A S.H)) := by
    rw [closureRank_def]
    exact Submodule.finrank_mono hle_obs
  have hkr := (obsSeriesLin S.A S.H).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hkr
  have hker_zero : Module.finrank ℝ (LinearMap.ker (obsSeriesLin S.A S.H)) = 0 := by omega
  have hker_bot : LinearMap.ker (obsSeriesLin S.A S.H) = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_zero
  have ho : S.IsObservable := by
    rw [LinearCompletion.isObservable_iff, ← ker_obsSeriesLin_eq]
    exact hker_bot
  have hmap_eq : Submodule.map (obsSeriesLin S.A S.H) (LinearMap.range (ctrlSeriesLin S.H S.B)) =
      LinearMap.range M.hankelOp := by
    rw [← LinearMap.range_comp, ← S.hankelOp_eq_comp_of_completion]
  have hcl_le_ctrl :
      M.closureRank ≤ Module.finrank ℝ (LinearMap.range (ctrlSeriesLin S.H S.B)) := by
    rw [closureRank_def, ← hmap_eq]
    exact Submodule.finrank_map_le _ _
  have hctrl_le :
      Module.finrank ℝ (LinearMap.range (ctrlSeriesLin S.H S.B)) ≤ Module.finrank ℝ (κ → ℝ) :=
    Submodule.finrank_le _
  have hctrl_finrank : Module.finrank ℝ (LinearMap.range (ctrlSeriesLin S.H S.B)) =
      Module.finrank ℝ (κ → ℝ) := by
    have hfin : Module.finrank ℝ (κ → ℝ) = Fintype.card κ := Module.finrank_fintype_fun_eq_card ℝ
    omega
  have hc : S.IsControllable := by
    rw [LinearCompletion.isControllable_iff, ← range_ctrlSeriesLin_eq]
    exact Submodule.eq_top_of_finrank_eq hctrl_finrank
  exact ⟨hc, ho⟩

/-- **Minimal completion theorem**:
(i) an exact linear auxiliary completion exists (`Nonempty (LinearCompletion M (Fin M.closureRank))`
and `Nonempty (LinearCompletion M ι)`),
(ii) the minimum auxiliary dimension among all linear completions is `M.closureRank`, and
(iii) every linear completion realizes the exact memory moments `A_* H_*^k B_* = M_k`, and any two
controllable and observable completions (equivalently, any two minimal completions of dimension
`M.closureRank`) are intertwined by an invertible hidden-state similarity. -/
theorem minimal_completion.{u} :
    Nonempty (LinearCompletion M (Fin M.closureRank)) ∧
      (∀ {κ : Type u} [Fintype κ] [DecidableEq κ],
        Nonempty (LinearCompletion M κ) → M.closureRank ≤ Fintype.card κ) ∧
      (∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (S : LinearCompletion M κ) (k : ℕ),
        S.A * S.H ^ k * S.B = M.memoryMoment k) ∧
      (∀ {κ₁ κ₂ : Type u} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
        (S₁ : LinearCompletion M κ₁) (S₂ : LinearCompletion M κ₂),
        S₁.IsControllable → S₁.IsObservable → S₂.IsControllable → S₂.IsObservable →
        Fintype.card κ₁ = M.closureRank ∧ Fintype.card κ₂ = M.closureRank ∧
          ∃ (T : Matrix κ₂ κ₁ ℝ) (Tinv : Matrix κ₁ κ₂ ℝ),
            Tinv * T = 1 ∧ T * Tinv = 1 ∧
              T * S₁.H = S₂.H * T ∧ T * S₁.B = S₂.B ∧ S₁.A = S₂.A * T) :=
  ⟨⟨M.minimalCompletion⟩,
    fun ⟨S⟩ ↦ M.closureRank_le_card_of_linearCompletion S,
    fun S k ↦ S.memoryMoment_eq k,
    fun _ _ hc₁ ho₁ hc₂ ho₂ ↦ M.exists_similarity_of_controllable_observable hc₁ ho₁ hc₂ ho₂⟩

end MinimalCompletion
end CoarseMarkovChain

end
end Papers.arxiv_2610_13951
