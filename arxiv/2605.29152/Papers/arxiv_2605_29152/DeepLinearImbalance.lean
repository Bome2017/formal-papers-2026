module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias",
arXiv:2605.29152 (v1), https://arxiv.org/abs/2605.29152v1. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29152.TwoFactorImbalance
public import TauCeti.Geometry.Neuromanifold.MLP.Linear

import PaperLib.Analysis.Matrix.KroneckerGradient

/-!
# Deep Linear Network Imbalance Dynamics (`arXiv:2605.29152`)

Formalization of the deep linear network adjacent-layer imbalance results in Appendix G of
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
*"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias"*
(`arXiv:2605.29152v1`, `arxiv.tex`).

## Main declarations

* **Deep linear products & `MLPSpec.linear` bridge**: `castMatrix`, `prefixProd*`,
  `suffixProd*`, `deepLinearProd*`, `prefixProd_eq_weightProduct`,
  `deepLinearProd_eq_weightProduct`, `realizeWeights_linear_eq_mulVec_deepLinearProd`.
* **Induced layer gradients & commutation**: `inducedLayerGrad*`,
  `hasGradientAt_deepLinearProd_update`, `gradient_deepLinearProd_update`,
  `inducedLayerGrad_mul_transpose`, `weight_mul_inducedLayerGrad_transpose`.
* **Adjacent-layer imbalance & continuous/discrete dynamics**: `adjacentImbalance*`,
  `adjacentImbalance_decay_loss_*`, `adjacentImbalance_loss_*`,
  `norm_adjacentImbalance_decay_*`, `adjacentImbalance_discrete*`.

## Source correspondence

From `arxiv.tex` (`\label{app:toy_model}`, Appendix G):
* Deep linear products and chain rule (lines 2020–2121): `prefixProd`, `suffixProd`,
  `deepLinearProd`, `*_weightProduct`, `realizeWeights_linear_eq_mulVec_deepLinearProd`,
  `suffixProd_mul_*`, `inducedLayerGrad`, `hasGradientAt_deepLinearProd_update`,
  `gradient_deepLinearProd_update`, `inducedLayerGrad_mul_transpose`,
  `weight_mul_inducedLayerGrad_transpose`.
* Proposition 6 (lines 2042–2178) & Proposition 7 (lines 2199–2308): `adjacentImbalance*`,
  `norm_adjacentImbalance_decay_*`, `adjacentImbalance_discrete*`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29152

@[expose] public section

noncomputable section

open Matrix TauCeti.Neuromanifold
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Prefix, suffix, and full deep linear products -/

/-- Reindex a real matrix along definitional index-dimension equalities. -/
abbrev castMatrix {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (hm : m₁ = m₂ := by rfl) (hn : n₁ = n₂ := by rfl) : Matrix (Fin m₂) (Fin n₂) ℝ :=
  A.reindex (finCongr hm) (finCongr hn)

private lemma castMatrix_rfl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : m = m := by rfl) (hn : n = n := by rfl) : castMatrix A hm hn = A := rfl
private lemma castMatrix_transpose {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (hm : m₁ = m₂ := by rfl) (hn : n₁ = n₂ := by rfl) :
    (castMatrix A hm hn)ᵀ = castMatrix Aᵀ hn hm := rfl
private lemma castMatrix_mul_eq {m₁ m₂ k n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n₁) ℝ) (hm : m₁ = m₂ := by rfl) (hn : n₁ = n₂ := by rfl) :
    castMatrix A hm rfl * castMatrix B rfl hn = castMatrix (A * B) hm hn := by subst hm hn; rfl
private lemma castMatrix_mul_cancel {m k₁ k₂ n : ℕ} (A : Matrix (Fin m) (Fin k₁) ℝ)
    (B : Matrix (Fin k₂) (Fin n) ℝ) (hk₁ : k₁ = k₂ := by rfl) (hk₂ : k₂ = k₁ := by rfl) :
    castMatrix A rfl hk₁ * B = A * castMatrix B hk₂ rfl := by subst hk₁; rfl
private lemma castMatrix_mul_assoc_same {m k₁ k₂ l n : ℕ} (A : Matrix (Fin m) (Fin k₁) ℝ)
    (B : Matrix (Fin k₂) (Fin l) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) (hk : k₁ = k₂ := by rfl)
    (hk' : k₂ = k₁ := by rfl) : (castMatrix A rfl hk * B) * C = A * (castMatrix B hk' rfl * C) := by
  subst hk; exact Matrix.mul_assoc A B C

section DeepNetwork

variable {L : ℕ} (d : Fin (L + 1) → ℕ)

/-- Prefix weight product `B_{k+1} = W_k * ⋯ * W_1` mapping input layer `0` to layer `k`. -/
def prefixProd (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) : (k : ℕ) → (hk : k ≤ L) →
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨k, Nat.lt_succ_of_le hk⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨0, Nat.zero_lt_succ L⟩)) ℝ
  | 0, _ => 1
  | k + 1, hk => W ⟨k, hk⟩ * castMatrix (prefixProd W k (Nat.le_of_succ_le hk))

/-- Suffix weight product `A_k = W_L * ⋯ * W_{k+1}` mapping layer `k` to output layer `L`. -/
def suffixProd (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (k : ℕ) (hk : k ≤ L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨L, Nat.lt_succ_self L⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ :=
  if hlt : k < L then castMatrix (suffixProd W (k + 1) hlt) * W ⟨k, hlt⟩
  else (Nat.le_antisymm hk (Nat.not_lt.mp hlt)) ▸
    (1 : Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨L, Nat.lt_succ_self L⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨L, Nat.lt_succ_self L⟩)) ℝ)
termination_by L - k

/-- Full end-to-end linear network matrix `F(W) = W_L * ⋯ * W_1`. -/
def deepLinearProd (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ := prefixProd d W L le_rfl

section FixedWeights

variable (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)

/-- Empty prefix product at layer `0` is the identity matrix. -/
@[simp, grind =] theorem prefixProd_zero (hk : 0 ≤ L) : prefixProd d W 0 hk = 1 := rfl

/-- Prefix product recursion at layer `k + 1`: `B_{k+2} = W_{k+1} * B_{k+1}`. -/
@[simp, grind =] theorem prefixProd_succ (k : ℕ) (hk : k + 1 ≤ L) :
    prefixProd d W (k + 1) hk = W ⟨k, hk⟩ * castMatrix (prefixProd d W k (Nat.le_of_succ_le hk)) :=
  rfl

/-- Empty suffix product at output layer `L` is the identity matrix. -/
@[simp, grind =] theorem suffixProd_self (hk : L ≤ L) : suffixProd d W L hk = 1 := by
  rw [suffixProd]; exact dite_eq_right (Nat.lt_irrefl L)

/-- Suffix product recursion for `k < L`: `A_k = A_{k+1} * W_{k+1}`. -/
@[simp] theorem suffixProd_eq_mul (k : ℕ) (hk : k ≤ L) (hlt : k < L) :
    suffixProd d W k hk = castMatrix (suffixProd d W (k + 1) hlt) * W ⟨k, hlt⟩ := by
  rw [suffixProd]; exact dite_eq_left hlt

/-- Defining formula for `deepLinearProd`. -/
theorem deepLinearProd_def : deepLinearProd d W = prefixProd d W L le_rfl := rfl

private lemma matrix_heq {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    (h : ∀ (i : Fin m₂) (j : Fin n₂),
      A ⟨i.val, hm.symm ▸ i.isLt⟩ ⟨j.val, hn.symm ▸ j.isLt⟩ = B i j) : HEq A B := by
  subst hm hn; exact heq_of_eq (Matrix.ext h)

private lemma prefixProd_zero_heq (k : ℕ) (hk : k ≤ L) (hk0 : k = 0) :
    HEq (prefixProd d W k hk) ((MLPSpec.linear d).weightProduct W 0) := by
  subst hk0; rw [prefixProd_zero, MLPSpec.weightProduct_zero]
  have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := Fin.ext (Fin.val_zero (L + 1)).symm
  exact matrix_heq (congrArg (MLPSpec.linear d).width h0) (congrArg (MLPSpec.linear d).width h0)
    fun r s ↦ by simp [Matrix.one_apply, Fin.ext_iff]

/-- `prefixProd` agrees with `TauCeti.Neuromanifold.MLPSpec.weightProduct` on `MLPSpec.linear`. -/
theorem prefixProd_eq_weightProduct (i : Fin (L + 1)) :
    prefixProd d W i.val (Nat.lt_succ_iff.mp i.isLt) = (MLPSpec.linear d).weightProduct W i := by
  induction i using Fin.induction with
  | zero => exact eq_of_heq (prefixProd_zero_heq d W _ _ (Fin.val_zero (L + 1)))
  | succ i ih =>
    rw [MLPSpec.weightProduct_succ]
    have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := Fin.ext (Fin.val_zero (L + 1)).symm
    refine eq_of_heq (matrix_heq (congrArg (MLPSpec.linear d).width
        (rfl : (⟨i.succ.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.succ.isLt)⟩ :
          Fin (L + 1)) = i.succ)) (congrArg (MLPSpec.linear d).width h0) fun r s ↦ ?_)
    simp only [Fin.val_succ, prefixProd_succ, Matrix.mul_apply, Matrix.reindex_apply, finCongr_symm]
    let e := finCongr (rfl : (MLPSpec.linear d : MLPSpec ℝ L).width
      (⟨i.val, i.isLt⟩ : Fin L).castSucc = (MLPSpec.linear d : MLPSpec ℝ L).width i.castSucc)
    refine Fintype.sum_equiv (M := ℝ) e _ _ fun k ↦ ?_
    have hw : W ⟨i.val, i.isLt⟩ ⟨r.val, _⟩ k = W i r (e k) := rfl
    rw [hw, ← ih]; rfl

/-- `deepLinearProd` agrees with the full `weightProduct` of `MLPSpec.linear`. -/
theorem deepLinearProd_eq_weightProduct :
    deepLinearProd d W = (MLPSpec.linear d).weightProduct W (Fin.last L) :=
  prefixProd_eq_weightProduct d W (Fin.last L)

/-- Bias-free realization of `MLPSpec.linear` is multiplication by `deepLinearProd`. -/
theorem realizeWeights_linear_eq_mulVec_deepLinearProd :
    (MLPSpec.linear d).realizeWeights W = (deepLinearProd d W).mulVec := by
  rw [MLPSpec.realizeWeights_linear, deepLinearProd_eq_weightProduct]

/-- Splitting the full product at any intermediate layer `k ≤ L`: `A_k * B_k = A_0`. -/
theorem suffixProd_mul_prefixProd (k : ℕ) (hk : k ≤ L) :
    suffixProd d W k hk * prefixProd d W k hk = suffixProd d W 0 (Nat.zero_le L) := by
  induction k with
  | zero => rw [prefixProd_zero, Matrix.mul_one]
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk)
    rw [suffixProd_eq_mul d W k (Nat.le_of_succ_le hk) hk] at hih
    rw [prefixProd_succ, ← hih, castMatrix_mul_assoc_same, castMatrix_mul_cancel]

/-- Full suffix product `A_0 = W_L * ⋯ * W_1` equals `deepLinearProd`. -/
@[simp, grind =] theorem suffixProd_zero :
    suffixProd d W 0 (Nat.zero_le L) = deepLinearProd d W := by
  have h := suffixProd_mul_prefixProd d W L le_rfl
  rw [suffixProd_self, Matrix.one_mul] at h; exact h.symm

/-- Splitting the full product around layer `j`: `A_j * W_j * B_j = F(W)`. -/
theorem suffixProd_mul_weight_mul_prefixProd (j : Fin L) :
    castMatrix (suffixProd d W (j.val + 1) j.isLt) * W j *
        castMatrix (prefixProd d W j.val j.isLt.le) = deepLinearProd d W := by
  have h1 : castMatrix (suffixProd d W (j.val + 1) j.isLt) * W j *
        castMatrix (prefixProd d W j.val j.isLt.le) =
      suffixProd d W (j.val + 1) j.isLt * prefixProd d W (j.val + 1) j.isLt := by
    rw [prefixProd_succ, castMatrix_mul_assoc_same, castMatrix_mul_cancel]; rfl
  exact h1.trans ((suffixProd_mul_prefixProd d W (j.val + 1) j.isLt).trans (suffixProd_zero d W))

end FixedWeights

/-! ### Induced layer gradients and commutation identities -/

section ChainRule

/-- Layer-`j` gradient `H_j = A_jᵀ * G * B_jᵀ` induced by product-space gradient `G`. -/
def inducedLayerGrad (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ) (j : Fin L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width j.succ))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width j.castSucc)) ℝ :=
  (castMatrix (suffixProd d W (j.val + 1) j.isLt))ᵀ * G *
    (castMatrix (prefixProd d W j.val j.isLt.le))ᵀ

/-- Defining formula for `inducedLayerGrad`. -/
theorem inducedLayerGrad_def (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (j : Fin L) :
    inducedLayerGrad d W G j = (castMatrix (suffixProd d W (j.val + 1) j.isLt))ᵀ * G *
      (castMatrix (prefixProd d W j.val j.isLt.le))ᵀ := rfl

section UpdateHelpers
variable (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : Fin L)
  (Wj : Matrix (Fin ((MLPSpec.linear d).width j.succ))
    (Fin ((MLPSpec.linear d).width j.castSucc)) ℝ)

private lemma prefixProd_update_of_le (k : ℕ) (hk : k ≤ L) (hkj : k ≤ j.val) :
    prefixProd d (Function.update W j Wj) k hk = prefixProd d W k hk := by
  induction k with
  | zero => ext r s; rfl
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin L) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    rw [prefixProd_succ, Function.update_of_ne hne, ih (Nat.le_of_succ_le hk) (by omega),
      prefixProd_succ]

private lemma suffixProd_update_of_le (k : ℕ) (hk : k ≤ L) (hjk : j.val + 1 ≤ k) :
    suffixProd d (Function.update W j Wj) k hk = suffixProd d W k hk := by
  suffices h : ∀ m (k : ℕ) (hk : k ≤ L), L - k = m → j.val + 1 ≤ k →
      suffixProd d (Function.update W j Wj) k hk = suffixProd d W k hk from h (L - k) k hk rfl hjk
  intro m; induction m with
  | zero =>
    intro k hk hm _
    have hkL : k = L := by omega
    subst hkL; simp
  | succ m ih =>
    intro k hk hm hjk'; have hlt : k < L := by omega
    have hne : (⟨k, hlt⟩ : Fin L) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    rw [suffixProd_eq_mul d _ k hk hlt, Function.update_of_ne hne,
      ih (k + 1) hlt (by omega) (by omega), suffixProd_eq_mul d W k hk hlt]

private lemma deepLinearProd_update :
    deepLinearProd d (Function.update W j Wj) =
      castMatrix (suffixProd d W (j.val + 1) j.isLt) * Wj *
        castMatrix (prefixProd d W j.val j.isLt.le) := by
  have h := suffixProd_mul_weight_mul_prefixProd d (Function.update W j Wj) j
  rwa [Function.update_self, suffixProd_update_of_le d W j Wj (j.val + 1) j.isLt le_rfl,
    prefixProd_update_of_le d W j Wj j.val j.isLt.le le_rfl, eq_comm] at h
end UpdateHelpers

/-- Deep linear chain rule: if `ϕ` has Frobenius gradient `G` at `F(W)`, then varying layer `j`
gives Frobenius gradient `H_j = A_jᵀ * G * B_jᵀ` at `W_j`. -/
theorem hasGradientAt_deepLinearProd_update
    {ϕ : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ → ℝ}
    {G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ}
    {W : (MLPSpec.linear d : MLPSpec ℝ L).Weights} (j : Fin L)
    (hϕ : HasGradientAt ϕ G (deepLinearProd d W)) :
    HasGradientAt (fun Wj ↦ ϕ (deepLinearProd d (Function.update W j Wj)))
      (inducedLayerGrad d W G j) (W j) := by
  have hW : castMatrix (suffixProd d W (j.val + 1) j.isLt) *
      (W j * castMatrix (prefixProd d W j.val j.isLt.le)) = deepLinearProd d W :=
    (Matrix.mul_assoc _ _ _).symm.trans (suffixProd_mul_weight_mul_prefixProd d W j)
  exact (hasGradientAt_comp_mul_left (hasGradientAt_comp_mul_right (hW ▸ hϕ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Wj ↦ by
      dsimp only; rw [deepLinearProd_update, Matrix.mul_assoc])

/-- Deep linear Frobenius `gradient` formula: if `ϕ` is differentiable at `F(W)`, then
`gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update W j Wj))) (W j)` equals
`inducedLayerGrad d W (gradient ϕ (deepLinearProd d W)) j`. -/
theorem gradient_deepLinearProd_update
    {ϕ : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ → ℝ}
    {W : (MLPSpec.linear d : MLPSpec ℝ L).Weights} (j : Fin L)
    (hϕ : DifferentiableAt ℝ ϕ (deepLinearProd d W)) :
    gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update W j Wj))) (W j) =
      inducedLayerGrad d W (gradient ϕ (deepLinearProd d W)) j :=
  (hasGradientAt_deepLinearProd_update d j (Matrix.hasGradientAt_of_differentiableAt hϕ)).gradient

end ChainRule

private lemma grad_comm_aux {dOut d₂ d₂' d₁ d₁' d₀ d₀' dIn : ℕ}
    (A₂ : Matrix (Fin dOut) (Fin d₂) ℝ) (W₂ : Matrix (Fin d₂') (Fin d₁) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (W₁ : Matrix (Fin d₁') (Fin d₀) ℝ)
    (B₀ : Matrix (Fin d₀') (Fin dIn) ℝ) (hd₂ : d₂ = d₂' := by rfl) (hd₀ : d₀' = d₀ := by rfl)
    (h₁ : d₁ = d₁' := by rfl) (h₂ : d₁' = d₁ := by rfl) :
    castMatrix (((castMatrix (castMatrix A₂ rfl hd₂ * W₂) rfl h₁)ᵀ * G *
        (castMatrix B₀ hd₀ rfl)ᵀ) * W₁ᵀ) h₂ h₂ =
      W₂ᵀ * ((castMatrix A₂ rfl hd₂)ᵀ * G * (castMatrix (W₁ * castMatrix B₀ hd₀ rfl) h₂ rfl)ᵀ) := by
  subst hd₂ hd₀ h₁; simp only [castMatrix_rfl, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Commutation identity `H_j * W_jᵀ = W_{j+1}ᵀ * H_{j+1}` for adjacent layers. -/
theorem inducedLayerGrad_mul_transpose (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    inducedLayerGrad d W G ⟨j, by omega⟩ * (W ⟨j, by omega⟩)ᵀ =
      (W ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W G ⟨j + 1, hj⟩ := by
  rw [inducedLayerGrad_def, inducedLayerGrad_def,
    suffixProd_eq_mul d W (j + 1) (by omega) hj, prefixProd_succ d W j (by omega)]
  exact grad_comm_aux _ _ _ _ _

/-- Commutation identity `W_j * H_jᵀ = H_{j+1}ᵀ * W_{j+1}` for adjacent layers. -/
theorem weight_mul_inducedLayerGrad_transpose (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    W ⟨j, by omega⟩ * (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ =
      (inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ * W ⟨j + 1, hj⟩ := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose (inducedLayerGrad_mul_transpose d W G j hj)

/-! ### Adjacent-layer imbalance and continuous-time dynamics -/

/-- Adjacent-layer imbalance matrix `D_j = W_j * W_jᵀ - W_{j+1}ᵀ * W_{j+1}` for `j + 1 < L`. -/
def adjacentImbalance (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ :=
  castMatrix (W ⟨j, by omega⟩ * (W ⟨j, by omega⟩)ᵀ) - castMatrix ((W ⟨j + 1, hj⟩)ᵀ * W ⟨j + 1, hj⟩)

/-- Defining formula for `adjacentImbalance`. -/
theorem adjacentImbalance_def (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) :
    adjacentImbalance d W j hj = castMatrix (W ⟨j, by omega⟩ * (W ⟨j, by omega⟩)ᵀ) -
      castMatrix ((W ⟨j + 1, hj⟩)ᵀ * W ⟨j + 1, hj⟩) := rfl

/-- Adjacent-layer imbalance expressed via `twoFactorImbalance` on transposed factors. -/
theorem adjacentImbalance_eq_twoFactorImbalance (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) :
    adjacentImbalance d W j hj = twoFactorImbalance (W ⟨j, by omega⟩)ᵀ (W ⟨j + 1, hj⟩)ᵀ := by
  rw [twoFactorImbalance_def, Matrix.transpose_transpose]; ext r s
  simp only [adjacentImbalance_def, Matrix.sub_apply, Matrix.reindex_apply, finCongr_symm]; rfl

/-- Adjacent-layer imbalance is symmetric. -/
@[simp, grind =] theorem adjacentImbalance_transpose
    (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    (adjacentImbalance d W j hj)ᵀ = adjacentImbalance d W j hj := by
  rw [adjacentImbalance_eq_twoFactorImbalance, twoFactorImbalance_transpose]

/-- Scaling all weight matrices by `c` scales `adjacentImbalance` by `c ^ 2`. -/
@[simp, grind =] theorem adjacentImbalance_smul (c : ℝ)
    (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    adjacentImbalance d (c • W) j hj = c ^ 2 • adjacentImbalance d W j hj := by
  rw [adjacentImbalance_eq_twoFactorImbalance, adjacentImbalance_eq_twoFactorImbalance]
  change twoFactorImbalance (c • W ⟨j, by omega⟩)ᵀ (c • W ⟨j + 1, hj⟩)ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_smul, twoFactorImbalance_smul]

private def castTransposeCLM {m₁ m₂ n₁ n₂ : ℕ}
    (hm : n₁ = m₂ := by rfl) (hn : m₁ = n₂ := by rfl) :
    Matrix (Fin m₁) (Fin n₁) ℝ →L[ℝ] Matrix (Fin m₂) (Fin n₂) ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun A ↦ castMatrix Aᵀ hm hn, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun A ↦ by
    change ‖castMatrix Aᵀ hm hn‖ ≤ 1 * ‖A‖; subst hm hn
    rw [one_mul, castMatrix_rfl, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
      Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)]
    exact le_of_eq Finset.sum_comm

private lemma hasDerivAt_castTranspose {m₁ m₂ n₁ n₂ : ℕ}
    {A : ℝ → Matrix (Fin m₁) (Fin n₁) ℝ} {A' : Matrix (Fin m₁) (Fin n₁) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hm : n₁ = m₂ := by rfl) (hn : m₁ = n₂ := by rfl) :
    HasDerivAt (fun s ↦ castMatrix (A s)ᵀ hm hn) (castMatrix A'ᵀ hm hn) t := by
  refine ((castTransposeCLM hm hn).hasFDerivAt.comp t hA.hasFDerivAt).hasDerivAt.congr_deriv ?_
  change castTransposeCLM hm hn ((1 : ℝ) • A') = castMatrix A'ᵀ hm hn; rw [one_smul]; rfl

private abbrev Wd := (MLPSpec.linear d : MLPSpec ℝ L).width

private def pairU (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin (Wd d ⟨j, by omega⟩))
      (Fin (Wd d ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ := castMatrix (W ⟨j, by omega⟩)ᵀ

private def pairV (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin (Wd d ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
      (Fin (Wd d ⟨j + 2, Nat.succ_lt_succ hj⟩)) ℝ := castMatrix (W ⟨j + 1, hj⟩)ᵀ

private def pairG (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin (Wd d (Fin.last L))) (Fin (Wd d 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin (Wd d ⟨j, by omega⟩)) (Fin (Wd d ⟨j + 2, Nat.succ_lt_succ hj⟩)) ℝ :=
  castMatrix (prefixProd d W j (by omega)) * Gᵀ * castMatrix (suffixProd d W (j + 2) hj)

private lemma pairGrad_left_aux {dOut d₂ d₂' d₁ d₁' d₀ d₀' dIn : ℕ}
    (A₂ : Matrix (Fin dOut) (Fin d₂) ℝ) (W₂ : Matrix (Fin d₂') (Fin d₁) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (B₀ : Matrix (Fin d₀') (Fin dIn) ℝ)
    (hd₂ : d₂ = d₂' := by rfl) (hd₀ : d₀' = d₀ := by rfl) (h₁ : d₁ = d₁' := by rfl) :
    castMatrix (((castMatrix (castMatrix A₂ rfl hd₂ * W₂) rfl h₁)ᵀ * G *
        (castMatrix B₀ hd₀ rfl)ᵀ)ᵀ) hd₀.symm h₁.symm =
      (B₀ * Gᵀ * A₂) * (castMatrix W₂ᵀ rfl hd₂.symm)ᵀ := by
  subst hd₂ hd₀ h₁
  simp only [castMatrix_rfl, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma pairGrad_right_aux {dOut d₂ d₂' d₁ d₁' d₀ d₀' dIn : ℕ}
    (A₂ : Matrix (Fin dOut) (Fin d₂) ℝ) (G : Matrix (Fin dOut) (Fin dIn) ℝ)
    (W₁ : Matrix (Fin d₁') (Fin d₀) ℝ) (B₀ : Matrix (Fin d₀') (Fin dIn) ℝ)
    (hd₂ : d₂ = d₂' := by rfl) (hd₀ : d₀' = d₀ := by rfl) (h₂ : d₁' = d₁ := by rfl) :
    castMatrix (((castMatrix A₂ rfl hd₂)ᵀ * G *
        (castMatrix (W₁ * castMatrix B₀ hd₀ rfl) h₂ rfl)ᵀ)ᵀ) h₂.symm hd₂.symm =
      (castMatrix W₁ᵀ rfl rfl)ᵀ * (castMatrix B₀ hd₀ rfl * Gᵀ * castMatrix A₂ rfl rfl) := by
  subst hd₂ hd₀ h₂
  simp only [castMatrix_rfl, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma pairGrad_mul_eq (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin (Wd d (Fin.last L))) (Fin (Wd d 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    castMatrix (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ = pairG d W G j hj * (pairV d W j hj)ᵀ ∧
      castMatrix (inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ = (pairU d W j hj)ᵀ * pairG d W G j hj := by
  rw [inducedLayerGrad_def, inducedLayerGrad_def]; refine ⟨?_, ?_⟩
  · rw [suffixProd_eq_mul d W (j + 1) (by omega) hj]; exact pairGrad_left_aux _ _ _ _
  · rw [prefixProd_succ d W j (by omega)]; exact pairGrad_right_aux _ _ _ _

private lemma adjacentImbalance_eq_pair (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) :
    adjacentImbalance d W j hj = twoFactorImbalance (pairU d W j hj) (pairV d W j hj) := by
  rw [twoFactorImbalance_def]; ext r s
  simp only [adjacentImbalance_def, pairU, pairV, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.reindex_apply, finCongr_symm]; rfl

section ContinuousTime

variable (W : ℝ → (MLPSpec.linear d : MLPSpec ℝ L).Weights)
  (G : ℝ → Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
    (Fin ((MLPSpec.linear d).width 0)) ℝ)

private lemma adjacentImbalance_pair_deriv (lam s : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hs : ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-inducedLayerGrad d (W s) (G s) m - lam • W s m) s) :
    HasDerivAt (fun r ↦ pairU d (W r) j hj)
      (-pairG d (W s) (G s) j hj * (pairV d (W s) j hj)ᵀ - lam • pairU d (W s) j hj) s ∧
      HasDerivAt (fun r ↦ pairV d (W r) j hj)
        (-(pairU d (W s) j hj)ᵀ * pairG d (W s) (G s) j hj - lam • pairV d (W s) j hj) s := by
  obtain ⟨hG1, hG2⟩ := pairGrad_mul_eq d (W s) (G s) j hj
  refine ⟨(hasDerivAt_castTranspose (hs ⟨j, by omega⟩)).congr_deriv ?_,
    (hasDerivAt_castTranspose (hs ⟨j + 1, hj⟩)).congr_deriv ?_⟩
  · rw [Matrix.neg_mul, ← hG1]; rfl
  · rw [Matrix.neg_mul, ← hG2]; rfl

/-- Along coupled continuous-time $L_2$ weight decay `W' = -H - lam • W`, the adjacent-layer
imbalance satisfies `D_j'(t) = (-2 * lam) • D_j(t)`. -/
theorem adjacentImbalance_decay_hasDerivAt (lam t : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ m : Fin L, HasDerivAt (fun s ↦ W s m)
      (-inducedLayerGrad d (W t) (G t) m - lam • W t m) t) :
    HasDerivAt (fun s ↦ adjacentImbalance d (W s) j hj)
      ((-2 * lam) • adjacentImbalance d (W t) j hj) t := by
  obtain ⟨hU, hV⟩ := adjacentImbalance_pair_deriv d W G lam t j hj hflow
  rw [adjacentImbalance_eq_pair d (W t) j hj]
  refine (twoFactorImbalance_decay_hasDerivAt (U := fun s ↦ pairU d (W s) j hj)
    (V := fun s ↦ pairV d (W s) j hj) (G := fun s ↦ pairG d (W s) (G s) j hj) hU hV
    ).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun s ↦ (adjacentImbalance_eq_pair d (W s) j hj).symm

/-- Along induced Euclidean gradient flow `W' = -H`, the adjacent-layer imbalance has zero
time derivative `D_j'(t) = 0`. -/
theorem adjacentImbalance_hasDerivAt_zero (t : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ m : Fin L, HasDerivAt (fun s ↦ W s m) (-inducedLayerGrad d (W t) (G t) m) t) :
    HasDerivAt (fun s ↦ adjacentImbalance d (W s) j hj) 0 t := by
  simpa using adjacentImbalance_decay_hasDerivAt d W G 0 t j hj (fun m ↦ by simpa using hflow m)

/-- Under coupled continuous-time $L_2$ weight decay on `[0, t]`, the adjacent-layer imbalance
satisfies `D_j(t) = Real.exp (-2 * lam * t) • D_j(0)`. -/
theorem adjacentImbalance_decay_eq {lam t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-inducedLayerGrad d (W s) (G s) m - lam • W s m) s) :
    adjacentImbalance d (W t) j hj =
      Real.exp (-2 * lam * t) • adjacentImbalance d (W 0) j hj := by
  rw [adjacentImbalance_eq_pair d (W t) j hj, adjacentImbalance_eq_pair d (W 0) j hj]
  exact twoFactorImbalance_decay_eq (U := fun s ↦ pairU d (W s) j hj)
    (V := fun s ↦ pairV d (W s) j hj) (G := fun s ↦ pairG d (W s) (G s) j hj) ht
    (fun s hs ↦ (adjacentImbalance_pair_deriv d W G lam s j hj (hflow s hs)).1)
    (fun s hs ↦ (adjacentImbalance_pair_deriv d W G lam s j hj (hflow s hs)).2)

/-- Global version of `adjacentImbalance_decay_eq` for all `t : ℝ`. -/
theorem adjacentImbalance_decay_eq_all (lam : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s : ℝ, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-inducedLayerGrad d (W s) (G s) m - lam • W s m) s) (t : ℝ) :
    adjacentImbalance d (W t) j hj =
      Real.exp (-2 * lam * t) • adjacentImbalance d (W 0) j hj := by
  rw [adjacentImbalance_eq_pair d (W t) j hj, adjacentImbalance_eq_pair d (W 0) j hj]
  exact twoFactorImbalance_decay_eq_all (U := fun s ↦ pairU d (W s) j hj)
    (V := fun s ↦ pairV d (W s) j hj) (G := fun s ↦ pairG d (W s) (G s) j hj)
    (fun s ↦ (adjacentImbalance_pair_deriv d W G lam s j hj (hflow s)).1)
    (fun s ↦ (adjacentImbalance_pair_deriv d W G lam s j hj (hflow s)).2) t

/-- Frobenius norm identity for adjacent-layer imbalance under continuous $L_2$ decay on
`[0, t]`. -/
theorem norm_adjacentImbalance_decay_eq {lam t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-inducedLayerGrad d (W s) (G s) m - lam • W s m) s) :
    ‖adjacentImbalance d (W t) j hj‖ =
      Real.exp (-2 * lam * t) * ‖adjacentImbalance d (W 0) j hj‖ := by
  rw [adjacentImbalance_decay_eq d W G ht j hj hflow, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Nonnegative $L_2$ decay (`0 ≤ lam`) contracts the Frobenius norm of `D_j` on `[0, t]`. -/
theorem norm_adjacentImbalance_decay_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-inducedLayerGrad d (W s) (G s) m - lam • W s m) s) :
    ‖adjacentImbalance d (W t) j hj‖ ≤ ‖adjacentImbalance d (W 0) j hj‖ := by
  rw [norm_adjacentImbalance_decay_eq d W G ht j hj hflow]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Along induced Euclidean gradient flow on `[0, t]`, `D_j(t) = D_j(0)`. -/
theorem adjacentImbalance_eq_of_gradientFlow {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L,
      HasDerivAt (fun r ↦ W r m) (-inducedLayerGrad d (W s) (G s) m) s) :
    adjacentImbalance d (W t) j hj = adjacentImbalance d (W 0) j hj := by
  simpa using adjacentImbalance_decay_eq d W G (lam := 0) ht j hj (by simpa using hflow)

/-- Global gradient flow preserves adjacent-layer imbalance for all `t : ℝ`. -/
theorem adjacentImbalance_eq_of_gradientFlow_all (j : ℕ) (hj : j + 1 < L)
    (hflow : ∀ s : ℝ, ∀ m : Fin L,
      HasDerivAt (fun r ↦ W r m) (-inducedLayerGrad d (W s) (G s) m) s) (t : ℝ) :
    adjacentImbalance d (W t) j hj = adjacentImbalance d (W 0) j hj := by
  simpa using adjacentImbalance_decay_eq_all d W G 0 j hj (by simpa using hflow) t

end ContinuousTime

section DifferentiableLoss

variable (W : ℝ → (MLPSpec.linear d : MLPSpec ℝ L).Weights)
  (ϕ : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
    (Fin ((MLPSpec.linear d).width 0)) ℝ → ℝ)

/-- Differentiable-loss form of deep linear continuous-time weight decay: if `ϕ` is
differentiable at `F(W(t))` and every layer evolves by
`W_m' = -∇_{W_m} (ϕ ∘ F) - lam • W_m`, then `D_j'(t) = (-2 * lam) • D_j(t)`. -/
theorem adjacentImbalance_decay_loss_hasDerivAt (lam t : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hϕ : DifferentiableAt ℝ ϕ (deepLinearProd d (W t)))
    (hflow : ∀ m : Fin L, HasDerivAt (fun s ↦ W s m)
      (-gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update (W t) m Wj))) (W t m) -
        lam • W t m) t) :
    HasDerivAt (fun s ↦ adjacentImbalance d (W s) j hj)
      ((-2 * lam) • adjacentImbalance d (W t) j hj) t :=
  adjacentImbalance_decay_hasDerivAt d W (fun s ↦ gradient ϕ (deepLinearProd d (W s))) lam t j hj
    fun m ↦ by
      have hm := hflow m
      rwa [gradient_deepLinearProd_update d m hϕ] at hm

/-- Differentiable-loss form of deep linear Euclidean gradient flow: if `ϕ` is differentiable at
`F(W(t))` and every layer evolves by `W_m' = -∇_{W_m} (ϕ ∘ F)`, then `D_j'(t) = 0`. -/
theorem adjacentImbalance_loss_hasDerivAt_zero (t : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hϕ : DifferentiableAt ℝ ϕ (deepLinearProd d (W t)))
    (hflow : ∀ m : Fin L, HasDerivAt (fun s ↦ W s m)
      (-gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update (W t) m Wj))) (W t m)) t) :
    HasDerivAt (fun s ↦ adjacentImbalance d (W s) j hj) 0 t := by
  simpa using adjacentImbalance_decay_loss_hasDerivAt d W ϕ 0 t j hj hϕ
    (fun m ↦ by simpa using hflow m)

/-- Differentiable-loss form of deep linear continuous-time weight decay on `[0, t]`: if `ϕ` is
differentiable along the trajectory, `D_j(t) = Real.exp (-2 * lam * t) • D_j(0)`. -/
theorem adjacentImbalance_decay_loss_eq {lam t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j + 1 < L)
    (hϕ : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ ϕ (deepLinearProd d (W s)))
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update (W s) m Wj))) (W s m) -
        lam • W s m) s) :
    adjacentImbalance d (W t) j hj =
      Real.exp (-2 * lam * t) • adjacentImbalance d (W 0) j hj :=
  adjacentImbalance_decay_eq d W (fun s ↦ gradient ϕ (deepLinearProd d (W s))) ht j hj
    fun s hs m ↦ by
      have hm := hflow s hs m
      rwa [gradient_deepLinearProd_update d m (hϕ s hs)] at hm

/-- Differentiable-loss form of deep linear Euclidean gradient flow conservation on `[0, t]`:
if `ϕ` is differentiable along the trajectory, `D_j(t) = D_j(0)`. -/
theorem adjacentImbalance_loss_eq_of_gradientFlow {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j + 1 < L)
    (hϕ : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ ϕ (deepLinearProd d (W s)))
    (hflow : ∀ s ∈ Set.Icc 0 t, ∀ m : Fin L, HasDerivAt (fun r ↦ W r m)
      (-gradient (fun Wj ↦ ϕ (deepLinearProd d (Function.update (W s) m Wj))) (W s m)) s) :
    adjacentImbalance d (W t) j hj = adjacentImbalance d (W 0) j hj := by
  simpa using adjacentImbalance_decay_loss_eq d W ϕ (lam := 0) ht j hj hϕ
    (fun s hs m ↦ by simpa using hflow s hs m)

end DifferentiableLoss

/-! ### Deep finite-step leakage and discrete weight decay -/

private lemma pairGrad_leak_eq (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin (Wd d (Fin.last L))) (Fin (Wd d 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    pairV d W j hj * (pairG d W G j hj)ᵀ * pairG d W G j hj * (pairV d W j hj)ᵀ =
      castMatrix (inducedLayerGrad d W G ⟨j, Nat.lt_of_succ_lt hj⟩ *
        (inducedLayerGrad d W G ⟨j, Nat.lt_of_succ_lt hj⟩)ᵀ) ∧
      (pairU d W j hj)ᵀ * pairG d W G j hj * (pairG d W G j hj)ᵀ * pairU d W j hj =
        castMatrix ((inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ *
          inducedLayerGrad d W G ⟨j + 1, hj⟩) := by
  obtain ⟨hG1, hG2⟩ := pairGrad_mul_eq d W G j hj
  refine ⟨?_, ?_⟩
  · have h : pairV d W j hj * (pairG d W G j hj)ᵀ * pairG d W G j hj * (pairV d W j hj)ᵀ =
        (pairG d W G j hj * (pairV d W j hj)ᵀ)ᵀ * (pairG d W G j hj * (pairV d W j hj)ᵀ) :=
      by simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h, ← hG1, castMatrix_transpose, Matrix.transpose_transpose]; exact castMatrix_mul_eq _ _
  · have h : (pairU d W j hj)ᵀ * pairG d W G j hj * (pairG d W G j hj)ᵀ * pairU d W j hj =
        ((pairU d W j hj)ᵀ * pairG d W G j hj) * ((pairU d W j hj)ᵀ * pairG d W G j hj)ᵀ :=
      by simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h, ← hG2, castMatrix_transpose, Matrix.transpose_transpose]; exact castMatrix_mul_eq _ _

/-- Coupled discrete weight decay step for deep linear networks: under
`W' m = (1 - η * lam) • W m - η • H_m`, we have
`D_j(W') = (1 - η * lam) ^ 2 • D_j(W) + η ^ 2 • (H_j * H_jᵀ - H_{j+1}ᵀ * H_{j+1})`. -/
theorem adjacentImbalance_discreteWeightDecay_step
    (W W' : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (η lam : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hW' : ∀ m : Fin L, W' m = (1 - η * lam) • W m - η • inducedLayerGrad d W G m) :
    adjacentImbalance d W' j hj =
      (1 - η * lam) ^ 2 • adjacentImbalance d W j hj +
        η ^ 2 • (castMatrix (inducedLayerGrad d W G ⟨j, by omega⟩ *
          (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ) -
          castMatrix ((inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ *
            inducedLayerGrad d W G ⟨j + 1, hj⟩)) := by
  obtain ⟨hG1, hG2⟩ := pairGrad_mul_eq d W G j hj
  obtain ⟨hl1, hl2⟩ := pairGrad_leak_eq d W G j hj
  have hs := twoFactorImbalance_discreteWeightDecay_step
    (pairU d W j hj) (pairV d W j hj) (pairG d W G j hj) η lam
  have hU' : pairU d W' j hj =
      (1 - η * lam) • pairU d W j hj - η • (pairG d W G j hj * (pairV d W j hj)ᵀ) := by
    rw [← hG1]; simp only [pairU, hW' ⟨j, Nat.lt_of_succ_lt hj⟩]; rfl
  have hV' : pairV d W' j hj =
      (1 - η * lam) • pairV d W j hj - η • ((pairU d W j hj)ᵀ * pairG d W G j hj) := by
    rw [← hG2]; simp only [pairV, hW' ⟨j + 1, hj⟩]; rfl
  rw [adjacentImbalance_eq_pair d W' j hj, adjacentImbalance_eq_pair d W j hj, hU', hV']
  rwa [hl1, hl2] at hs

/-- Single simultaneous Euclidean gradient step in a deep linear network: under
`W' m = W m - η • H_m`,
`D_j(W') - D_j(W) = η ^ 2 • (H_j * H_jᵀ - H_{j+1}ᵀ * H_{j+1})`. -/
theorem adjacentImbalance_discrete_sub_eq (W W' : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (η : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hW' : ∀ m : Fin L, W' m = W m - η • inducedLayerGrad d W G m) :
    adjacentImbalance d W' j hj - adjacentImbalance d W j hj =
      η ^ 2 • (castMatrix (inducedLayerGrad d W G ⟨j, by omega⟩ *
        (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ) -
        castMatrix ((inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ *
          inducedLayerGrad d W G ⟨j + 1, hj⟩)) := by
  have h := adjacentImbalance_discreteWeightDecay_step d W W' G η 0 j hj (by simpa using hW')
  simp only [mul_zero, sub_zero, one_pow, one_smul] at h; exact sub_eq_of_eq_add' h

private lemma mat_smul_add_smul_rollout {m : ℕ}
    (D M : ℕ → Matrix (Fin m) (Fin m) ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ k < K, D (k + 1) = a k • D k + b k • M k) :
    D K = (∏ k ∈ Finset.range K, a k) • D 0 +
      ∑ k ∈ Finset.range K, ((∏ i ∈ Finset.Ico (k + 1) K, a i) * b k) • M k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [hstep K (Nat.lt_succ_self K), ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk), smul_add,
      Finset.smul_sum, smul_smul, Finset.prod_range_succ a K,
      mul_comm (∏ k ∈ Finset.range K, a k) (a K), Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hp := (Finset.prod_Ico_succ_top (Finset.mem_range.mp hk) a).symm
    rw [Nat.succ_eq_add_one] at hp; rw [smul_smul, ← mul_assoc, mul_comm (a K), hp]

/-- Multi-step rollout over `K` coupled discrete weight-decay updates in a deep linear network. -/
theorem adjacentImbalance_discreteWeightDecay_rollout
    (W : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : ℕ → Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (η : ℕ → ℝ) (lam : ℝ) (K : ℕ) (j : ℕ)
    (hj : j + 1 < L) (hW : ∀ k < K, ∀ m : Fin L,
      W (k + 1) m = (1 - η k * lam) • W k m - η k • inducedLayerGrad d (W k) (G k) m) :
    adjacentImbalance d (W K) j hj =
      (∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2) • adjacentImbalance d (W 0) j hj +
        ∑ k ∈ Finset.range K, ((∏ i ∈ Finset.Ico (k + 1) K, (1 - η i * lam) ^ 2) * η k ^ 2) •
          (castMatrix (inducedLayerGrad d (W k) (G k) ⟨j, by omega⟩ *
            (inducedLayerGrad d (W k) (G k) ⟨j, by omega⟩)ᵀ) -
            castMatrix ((inducedLayerGrad d (W k) (G k) ⟨j + 1, hj⟩)ᵀ *
              inducedLayerGrad d (W k) (G k) ⟨j + 1, hj⟩)) :=
  mat_smul_add_smul_rollout (fun k ↦ adjacentImbalance d (W k) j hj) _ _ _ K fun k hk ↦
    adjacentImbalance_discreteWeightDecay_step d (W k) (W (k + 1)) (G k) (η k) lam j hj (hW k hk)

/-- Cumulative adjacent-layer imbalance drift over `K` simultaneous Euclidean gradient steps in a
deep linear network. -/
theorem adjacentImbalance_discrete_rollout (W : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : ℕ → Matrix (Fin ((MLPSpec.linear d).width (Fin.last L)))
      (Fin ((MLPSpec.linear d).width 0)) ℝ) (η : ℕ → ℝ) (K : ℕ) (j : ℕ) (hj : j + 1 < L)
    (hW : ∀ k < K, ∀ m : Fin L, W (k + 1) m = W k m - η k • inducedLayerGrad d (W k) (G k) m) :
    adjacentImbalance d (W K) j hj - adjacentImbalance d (W 0) j hj =
      ∑ k ∈ Finset.range K, η k ^ 2 •
        (castMatrix (inducedLayerGrad d (W k) (G k) ⟨j, by omega⟩ *
          (inducedLayerGrad d (W k) (G k) ⟨j, by omega⟩)ᵀ) -
          castMatrix ((inducedLayerGrad d (W k) (G k) ⟨j + 1, hj⟩)ᵀ *
            inducedLayerGrad d (W k) (G k) ⟨j + 1, hj⟩)) := by
  have h := adjacentImbalance_discreteWeightDecay_rollout d W G η 0 K j hj (by simpa using hW)
  simp only [mul_zero, sub_zero, one_pow, Finset.prod_const_one, one_mul, one_smul] at h
  exact sub_eq_of_eq_add' h

end DeepNetwork

end

end

end Papers.arxiv_2605_29152
