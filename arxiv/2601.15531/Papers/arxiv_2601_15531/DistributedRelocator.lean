module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.DistributedForwardBackward

/-!
# Lipschitz Estimates and Fixed-Point Relocators for Distributed Forward-Backward Methods

Formalization of Propositions `\label{l:known-e-i}` and `\label{p:FPR-Q}` of Atenas, Dao, and
Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward Splitting Methods as
Relocated Fixed-Point Iterations*), together with parameter continuity of the forward-backward
resolvent and operator:

1. **Recursive Lipschitz bounds (`fbResolventLipCoeff`,
   `eMapLipConst`)**: entrywise spectral bound
   `\eqref{e:norm-ineq}`, coordinatewise resolvent Lipschitz bound `\eqref{e:C-lip}`,
   monotonicity and continuity in $\gamma$, and global Lipschitz continuity of `eMap`.
2. **Fixed-point relocator (`fbRelocator`, `fbRelocatorLipConst`,
   `fbRelocator_isFixedPointRelocator`)**: full verification
   of `IsFixedPointRelocator` without assuming injectivity of $M$.
3. **Parameter continuity (`fbResolvent_continuousOn`,
   `fbOp_continuousOn`)**: joint strong continuity in $(\theta, \gamma)$ on
   $\mathbb{R} \times (0, \infty)$.

## Main declarations

- `fbResolventLipStep`, `fbResolventLipCoeff`,
  `fbResolventLipCoeff_eq`, `fbResolventLipCoeff_nonneg`,
  `fbResolventLipCoeff_mono_gamma`,
  `continuous_fbResolventLipCoeff`
- `abs_entry_le_opNorm_kroneckerActCLM`, `norm_fbResolvent_sub_le`
- `eMapLipConst`, `eMapLipConst_nonneg`,
  `eMapLipConst_mono_gamma`, `eMap_lipschitzWith`
- `fbRelocator`, `fbRelocator_def`,
  `fbRelocatorLipConst`, `fbRelocatorLipConst_def`,
  `fbRelocator_isFixedPointRelocator`,
  `fbRelocator_isFixedPointRelocator_of_stand`
- `fbResolvent_continuousOn`, `fbOp_continuousOn`

## Source correspondence

- Section 4: `\label{l:known-e-i}` (`fbResolventLipCoeff`, `eMapLipConst`,
  `eMap_lipschitzWith`), `\label{p:FPR-Q}` (`fbRelocator`, `fbRelocatorLipConst`,
  `fbRelocator_isFixedPointRelocator`).

## Formalization notes

- The proof of Proposition `\label{p:FPR-Q}` assumes injectivity of $\mathbf{M}$, which need not
  hold under `\ref{a:stand}`; the proposition holds unconditionally without injectivity.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section Relocator

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Causal recursion step for the coordinate Lipschitz coefficients `C_i(γ)` (`\eqref{e:C-lip}`). -/
@[expose]
noncomputable def fbResolventLipStep (m : ℕ) (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) (β γ : ℝ) (i : Fin n)
    (prev : (j : Fin n) → j < i → ℝ) : ℝ :=
  Real.sqrt m * ‖kroneckerActCLM (H := ℝ) M‖ +
    ‖kroneckerActCLM (H := ℝ) N‖ *
      ∑ j ∈ Finset.Iio i, (if h : j < i then prev j h else 0) / d j +
    γ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          (if h : t < i then prev t h else 0) / d t

/-- Recursive Lipschitz coefficients `C_i(γ)` for the coordinate resolvent maps `x_i^γ`
(`\eqref{e:C-lip}`). -/
@[expose] noncomputable def fbResolventLipCoeff
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (β γ : ℝ) : Fin n → ℝ :=
  causalEval (fbResolventLipStep m d M N P R β γ)

/-- Unfolding identity for `fbResolventLipCoeff`. -/
theorem fbResolventLipCoeff_eq
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (β γ : ℝ) (i : Fin n) :
    fbResolventLipCoeff d M N P R β γ i =
      Real.sqrt m * ‖kroneckerActCLM (H := ℝ) M‖ +
        ‖kroneckerActCLM (H := ℝ) N‖ *
          ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ j / d j +
        γ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ *
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
              fbResolventLipCoeff d M N P R β γ t / d t := by
  conv_lhs => rw [fbResolventLipCoeff, causalEval_eq]
  dsimp only [fbResolventLipStep]
  have h1 : ∑ j ∈ Finset.Iio i,
      (if h : j < i then causalEval (fbResolventLipStep m d M N P R β γ) j else 0) / d j =
      ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ j / d j :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_Iio.mp hj, ↓reduceDIte]; rfl
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          (if h : t < i then causalEval (fbResolventLipStep m d M N P R β γ) t else 0) / d t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          fbResolventLipCoeff d M N P R β γ t / d t :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t ht ↦ by
      have hlt : t < i := Fin.lt_def.mpr
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2)
      simp only [hlt, ↓reduceDIte]; rfl
  rw [h1, h2]

/-- Nonnegativity of `fbResolventLipCoeff` whenever `0 < d i`, `0 ≤ β`, `0 ≤ γ`. -/
theorem fbResolventLipCoeff_nonneg
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) :
    0 ≤ fbResolventLipCoeff d M N P R β γ i := by
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun k ↦ 0 ≤ fbResolventLipCoeff d M N P R β γ k) i fun k ih ↦ ?_
  rw [fbResolventLipCoeff_eq]
  have hN : 0 ≤ ∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ j / d j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (ih j (Finset.mem_Iio.mp hj)) (hd_pos j).le
  have hP : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
        fbResolventLipCoeff d M N P R β γ t / d t :=
    Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun t ht ↦
      div_nonneg (ih t (Fin.lt_def.mpr
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2)))
        (hd_pos t).le
  positivity

/-- Monotonicity of `fbResolventLipCoeff` in `γ ≥ 0`. -/
theorem fbResolventLipCoeff_mono_gamma
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {β γ₁ γ₂ : ℝ} (hβ : 0 ≤ β) (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (i : Fin n) :
    fbResolventLipCoeff d M N P R β γ₁ i ≤ fbResolventLipCoeff d M N P R β γ₂ i := by
  have hγ₂ : 0 ≤ γ₂ := hγ₁.trans hγ₁₂
  refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
    fbResolventLipCoeff d M N P R β γ₁ k ≤ fbResolventLipCoeff d M N P R β γ₂ k) i fun k ih ↦ ?_
  rw [fbResolventLipCoeff_eq, fbResolventLipCoeff_eq]
  have hN : ∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ₁ j / d j ≤
      ∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ₂ j / d j :=
    Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_right (ih j (Finset.mem_Iio.mp hj))
      (hd_pos j).le
  have hP : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          fbResolventLipCoeff d M N P R β γ₁ t / d t ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          fbResolventLipCoeff d M N P R β γ₂ t / d t :=
    Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun t ht ↦
      div_le_div_of_nonneg_right (ih t (Fin.lt_def.mpr
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2)))
        (hd_pos t).le
  have hP_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
        fbResolventLipCoeff d M N P R β γ₁ t / d t :=
    Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun t ht ↦
      div_nonneg (fbResolventLipCoeff_nonneg hd_pos M N P R hβ hγ₁ t) (hd_pos t).le
  have hcoef_le : γ₁ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ ≤
      γ₂ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ := by
    gcongr
  have hcoef_nn : 0 ≤ γ₂ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ := by
    positivity
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN (norm_nonneg _)))
    (mul_le_mul hcoef_le hP hP_nn hcoef_nn)

private lemma continuous_sum_of_continuous {ι α E : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `γ ↦ fbResolventLipCoeff d M N P R β γ i` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_fbResolventLipCoeff
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (β : ℝ) (i : Fin n) :
    Continuous fun γ ↦ fbResolventLipCoeff d M N P R β γ i := by
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun k ↦ Continuous fun γ ↦ fbResolventLipCoeff d M N P R β γ k) i fun k ih ↦ ?_
  have heq : (fun γ ↦ fbResolventLipCoeff d M N P R β γ k) = fun γ ↦
      Real.sqrt m * ‖kroneckerActCLM (H := ℝ) M‖ +
        ‖kroneckerActCLM (H := ℝ) N‖ *
          ∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ j / d j +
        γ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ *
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
              fbResolventLipCoeff d M N P R β γ t / d t :=
    funext fun γ ↦ fbResolventLipCoeff_eq d M N P R β γ k
  rw [heq]
  have h1 : Continuous fun γ ↦ ∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ j / d j :=
    continuous_sum_of_continuous _ fun j hj ↦ (ih j (Finset.mem_Iio.mp hj)).div_const _
  have h2 : Continuous fun γ ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
          fbResolventLipCoeff d M N P R β γ t / d t :=
    continuous_sum_of_continuous _ fun j hj ↦ continuous_sum_of_continuous _ fun t ht ↦
      (ih t (Fin.lt_def.mpr
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2))).div_const _
  exact (continuous_const.add (continuous_const.mul h1)).add
    ((((continuous_id.mul continuous_const).mul continuous_const).mul continuous_const).mul h2)

/-- Entrywise operator-norm bound `|A i j| ≤ ‖kroneckerActCLM (H := ℝ) A‖`
(`\eqref{e:norm-ineq}`). -/
theorem abs_entry_le_opNorm_kroneckerActCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A i j| ≤ ‖kroneckerActCLM (H := ℝ) A‖ := by
  classical
  let e : PiLp 2 (fun _ : κ ↦ ℝ) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e, Pi.single_apply, apply_ite (fun t : ℝ ↦ t ^ 2)]
    nlinarith [norm_nonneg e]
  have hrow : |A i j| ≤ ‖kroneckerActCLM (H := ℝ) A e‖ := by
    have hsq : |A i j| ^ 2 ≤ ‖kroneckerActCLM (H := ℝ) A e‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : |A i j| ^ 2 = ‖(kroneckerActCLM (H := ℝ) A e).ofLp i‖ ^ 2 := by
        simp [e, kroneckerActLp_apply, Real.norm_eq_abs]
      rw [hterm]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖(kroneckerActCLM (H := ℝ) A e).ofLp k‖))
        (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hop := (kroneckerActCLM (H := ℝ) A).le_opNorm e
  rw [he_norm, mul_one] at hop
  exact hrow.trans hop

/-- Coordinatewise Lipschitz bound for `fbResolvent`:
`‖fbResolvent ... γ z i - fbResolvent ... γ w i‖ ≤
  (fbResolventLipCoeff ... i / d i) * ‖z - w‖`. -/
theorem norm_fbResolvent_sub_le [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hβ : 0 ≤ β) (hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖)
    (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    ‖fbResolvent d M N P R A B γ z i - fbResolvent d M N P R A B γ w i‖ ≤
      (fbResolventLipCoeff d M N P R β γ i / d i) * ‖z - w‖ := by
  refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
    ‖fbResolvent d M N P R A B γ z k - fbResolvent d M N P R A B γ w k‖ ≤
      (fbResolventLipCoeff d M N P R β γ k / d k) * ‖z - w‖) i fun k ih ↦ ?_
  rw [fbResolvent_apply, fbResolvent_apply, fbResolventStep_def, fbResolventStep_def]
  have hres :=
    ((hA k).isFirmlyNonexpansive_resolvent (div_pos hγ (hd_pos k))).lipschitzWith_one.dist_le_mul
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
  refine (hres _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos k).le),
    div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hd_pos k).le)
  let x := fbResolvent d M N P R A B γ z
  let y := fbResolvent d M N P R A B γ w
  have hM_bound : ‖kroneckerActLp M z k - kroneckerActLp M w k‖ ≤
      Real.sqrt m * ‖kroneckerActCLM (H := ℝ) M‖ * ‖z - w‖ := by
    have htri : ‖kroneckerActLp M z k - kroneckerActLp M w k‖ ≤
        ∑ j : Fin m, |M k j| * ‖z j - w j‖ := by
      simp only [kroneckerActLp_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      refine (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h1 : ∑ j : Fin m, |M k j| * ‖z j - w j‖ ≤
        ‖kroneckerActCLM (H := ℝ) M‖ * ∑ j : Fin m, ‖z j - w j‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (abs_entry_le_opNorm_kroneckerActCLM M k j) (norm_nonneg _)
    have h2 : (∑ j : Fin m, ‖z j - w j‖) ^ 2 ≤ (m : ℝ) * ‖z - w‖ ^ 2 := by
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖z.ofLp j - w.ofLp j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs'
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hcs'
    have h2' : ∑ j : Fin m, ‖z j - w j‖ ≤ Real.sqrt m * ‖z - w‖ := by
      have hs := Real.le_sqrt_of_sq_le h2
      rwa [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg _)] at hs
    calc ‖kroneckerActLp M z k - kroneckerActLp M w k‖
        ≤ ‖kroneckerActCLM (H := ℝ) M‖ * ∑ j : Fin m, ‖z j - w j‖ := htri.trans h1
      _ ≤ ‖kroneckerActCLM (H := ℝ) M‖ * (Real.sqrt m * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left h2' (norm_nonneg _)
      _ = Real.sqrt m * ‖kroneckerActCLM (H := ℝ) M‖ * ‖z - w‖ := by ring
  have hN_bound : ‖∑ j ∈ Finset.Iio k, N k j • x j - ∑ j ∈ Finset.Iio k, N k j • y j‖ ≤
      ‖kroneckerActCLM (H := ℝ) N‖ *
        (∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.Iio k, ‖N k j • x j - N k j • y j‖
        = ∑ j ∈ Finset.Iio k, |N k j| * ‖x j - y j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ Finset.Iio k, ‖kroneckerActCLM (H := ℝ) N‖ *
            ((fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul (abs_entry_le_opNorm_kroneckerActCLM N k j)
            (ih j (Finset.mem_Iio.mp hj)) (norm_nonneg _) (norm_nonneg _)
      _ = ‖kroneckerActCLM (H := ℝ) N‖ *
            (∑ j ∈ Finset.Iio k, fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
  have hP_bound : ‖γ • fbStepP P R B k (WithLp.ofLp x) -
        γ • fbStepP P R B k (WithLp.ofLp y)‖ ≤
      γ * β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ *
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
          ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
            fbResolventLipCoeff d M N P R β γ t / d t) * ‖z - w‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le]
    simp_rw [fbStepP_def]
    rw [← Finset.sum_sub_distrib]
    have hinner : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
        ‖P k j •
            B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • x t) -
          P k j •
            B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • y t)‖ ≤
        (β * ‖kroneckerActCLM (H := ℝ) P‖ * ‖kroneckerActCLM (H := ℝ) R‖ *
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
              fbResolventLipCoeff d M N P R β γ t / d t) * ‖z - w‖ := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)), _
          = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
            |P k j| *
              ‖B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • x t) -
                B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
                  R j t • y t)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)),
              ‖kroneckerActCLM (H := ℝ) P‖ * (β * (‖kroneckerActCLM (H := ℝ) R‖ *
                ((∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
                  fbResolventLipCoeff d M N P R β γ t / d t) * ‖z - w‖))) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul
              (abs_entry_le_opNorm_kroneckerActCLM P k j) ?_ (norm_nonneg _) (norm_nonneg _)
            refine (hB_lip j _ _).trans (mul_le_mul_of_nonneg_left ?_ hβ)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
                  ‖R j t • x t - R j t • y t‖
                = ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
                    |R j t| * ‖x t - y t‖ :=
                  Finset.sum_congr rfl fun t _ ↦ by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
              _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)),
                    ‖kroneckerActCLM (H := ℝ) R‖ *
                      ((fbResolventLipCoeff d M N P R β γ t / d t) * ‖z - w‖) :=
                  Finset.sum_le_sum fun t ht ↦ mul_le_mul
                    (abs_entry_le_opNorm_kroneckerActCLM R j t)
                    (ih t (Fin.lt_def.mpr
                      (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2
                        (Finset.mem_filter.mp hj).2)))
                    (norm_nonneg _) (norm_nonneg _)
              _ = _ := by simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    calc γ * ‖∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (k : ℕ)), _‖
        ≤ γ * _ := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hinner) hγ.le
      _ = _ := by ring
  have htri3 : ∀ a b c a' b' c' : X, ‖(a + b - c) - (a' + b' - c')‖ ≤
      ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := fun a b c a' b' c' ↦ by
    calc ‖(a + b - c) - (a' + b' - c')‖
        = ‖((a - a') + (b - b')) - (c - c')‖ := by congr 1; abel
      _ ≤ ‖(a - a') + (b - b')‖ + ‖c - c'‖ := norm_sub_le _ _
      _ ≤ (‖a - a'‖ + ‖b - b'‖) + ‖c - c'‖ := by gcongr; exact norm_add_le _ _
  rw [fbResolventLipCoeff_eq]
  have hfull := htri3 (kroneckerActLp M z k) (∑ j ∈ Finset.Iio k, N k j • x j)
    (γ • fbStepP P R B k (WithLp.ofLp x)) (kroneckerActLp M w k)
    (∑ j ∈ Finset.Iio k, N k j • y j) (γ • fbStepP P R B k (WithLp.ofLp y))
  calc ‖(kroneckerActLp M z k + ∑ j ∈ Finset.Iio k, N k j • x j -
          γ • fbStepP P R B k (WithLp.ofLp x)) -
        (kroneckerActLp M w k + ∑ j ∈ Finset.Iio k, N k j • y j -
          γ • fbStepP P R B k (WithLp.ofLp y))‖
      ≤ ‖kroneckerActLp M z k - kroneckerActLp M w k‖ +
          ‖∑ j ∈ Finset.Iio k, N k j • x j - ∑ j ∈ Finset.Iio k, N k j • y j‖ +
          ‖γ • fbStepP P R B k (WithLp.ofLp x) - γ • fbStepP P R B k (WithLp.ofLp y)‖ := hfull
    _ ≤ _ := by linarith [hM_bound, hN_bound, hP_bound]

/-- Lipschitz constant of `eMap ... γ` from Proposition `\label{l:known-e-i}`
(`\eqref{e:C-lip}`). -/
@[expose] noncomputable def eMapLipConst
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (β γ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (fbResolventLipCoeff d M N P R β γ i +
    ‖kroneckerActCLM (H := ℝ) N‖ *
      ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ j / d j) ^ 2)

/-- Nonnegativity of `eMapLipConst`. -/
theorem eMapLipConst_nonneg
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ) (β γ : ℝ) :
    0 ≤ eMapLipConst d M N P R β γ :=
  Real.sqrt_nonneg _

/-- Monotonicity of `eMapLipConst` in `γ ≥ 0`. -/
theorem eMapLipConst_mono_gamma
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {β γ₁ γ₂ : ℝ} (hβ : 0 ≤ β) (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    eMapLipConst d M N P R β γ₁ ≤ eMapLipConst d M N P R β γ₂ := by
  dsimp only [eMapLipConst]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : fbResolventLipCoeff d M N P R β γ₁ i ≤ fbResolventLipCoeff d M N P R β γ₂ i :=
    fbResolventLipCoeff_mono_gamma hd_pos M N P R hβ hγ₁ hγ₁₂ i
  have h2 : ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ₁ j / d j ≤
      ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ₂ j / d j :=
    Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_right (fbResolventLipCoeff_mono_gamma hd_pos M N P R hβ hγ₁ hγ₁₂ j)
        (hd_pos j).le
  have hnn : 0 ≤ fbResolventLipCoeff d M N P R β γ₁ i + ‖kroneckerActCLM (H := ℝ) N‖ *
      ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ₁ j / d j :=
    add_nonneg (fbResolventLipCoeff_nonneg hd_pos M N P R hβ hγ₁ i)
      (mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun j _ ↦
          div_nonneg (fbResolventLipCoeff_nonneg hd_pos M N P R hβ hγ₁ j) (hd_pos j).le))
  gcongr

/-- **Proposition `\label{l:known-e-i}`**: `eMap d M N P R A B γ` is globally Lipschitz
with constant `eMapLipConst d M N P R β γ`. -/
theorem eMap_lipschitzWith [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j)) (hγ : 0 < γ) :
    LipschitzWith (Real.toNNReal (eMapLipConst d M N P R β γ))
      (eMap d M N P R A B γ) := by
  have hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖ := fun j x y ↦ by
    simpa [inv_inv] using (hB j).norm_sub_le (inv_pos.mpr hβ) x y
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.coe_toNNReal _ (eMapLipConst_nonneg _ _ _ _ _ _ _), dist_eq_norm, dist_eq_norm]
  refine (norm_eMap_sub_le d M N P R A B γ z w).trans ?_
  have hsq : ‖eMapPre d M N P R A B γ z - eMapPre d M N P R A B γ w‖ ^ 2 ≤
      (eMapLipConst d M N P R β γ * ‖z - w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, eMapLipConst,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let x := fbResolvent d M N P R A B γ z
    let y := fbResolvent d M N P R A B γ w
    have hdiff : eMapPre d M N P R A B γ z i - eMapPre d M N P R A B γ w i =
        d i • (x i - y i) - ∑ j ∈ Finset.Iio i, N i j • (x j - y j) := by
      simp only [eMapPre_apply, x, y, smul_sub, Finset.sum_sub_distrib]; abel
    have hd_bound : ‖d i • (x i - y i)‖ ≤ fbResolventLipCoeff d M N P R β γ i * ‖z - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hd_pos i).le]
      calc d i * ‖x i - y i‖
          ≤ d i * ((fbResolventLipCoeff d M N P R β γ i / d i) * ‖z - w‖) :=
            mul_le_mul_of_nonneg_left (norm_fbResolvent_sub_le hA hd_pos hβ.le hB_lip hγ z w i)
              (hd_pos i).le
        _ = fbResolventLipCoeff d M N P R β γ i * ‖z - w‖ := by
            rw [← mul_assoc, mul_div_cancel₀ _ (hd_pos i).ne']
    have hN_bound : ‖∑ j ∈ Finset.Iio i, N i j • (x j - y j)‖ ≤
        ‖kroneckerActCLM (H := ℝ) N‖ *
          (∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.Iio i, ‖N i j • (x j - y j)‖
          = ∑ j ∈ Finset.Iio i, |N i j| * ‖x j - y j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.Iio i, ‖kroneckerActCLM (H := ℝ) N‖ *
              ((fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul (abs_entry_le_opNorm_kroneckerActCLM N i j)
              (norm_fbResolvent_sub_le hA hd_pos hβ.le hB_lip hγ z w j)
              (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcoord : ‖eMapPre d M N P R A B γ z i - eMapPre d M N P R A B γ w i‖ ≤
        (fbResolventLipCoeff d M N P R β γ i + ‖kroneckerActCLM (H := ℝ) N‖ *
          ∑ j ∈ Finset.Iio i, fbResolventLipCoeff d M N P R β γ j / d j) * ‖z - w‖ := by
      rw [hdiff]
      exact (norm_sub_le _ _).trans (by linarith [hd_bound, hN_bound])
    simpa only [PiLp.sub_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  exact le_of_sq_le_sq hsq (mul_nonneg (eMapLipConst_nonneg _ _ _ _ _ _ _) (norm_nonneg _))

/-- Fixed-point relocator for distributed forward-backward methods (`\eqref{e:FPR-Q}`):
$Q_{\delta \gets \gamma}(\mathbf{z}) = \frac{\delta}{\gamma} \mathbf{z} +
\bigl(1 - \frac{\delta}{\gamma}\bigr) \mathbf{M}^\dagger \mathbf{e}^\gamma(\mathbf{z})$. -/
@[expose] noncomputable def fbRelocator
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin m ↦ X) :=
  (δ / γ) • z + (1 - δ / γ) • kroneckerActLp M.pinv (eMap d M N P R A B γ z)

/-- Definitional unfolding of `fbRelocator`. -/
theorem fbRelocator_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbRelocator d M N P R A B δ γ z =
      (δ / γ) • z + (1 - δ / γ) • kroneckerActLp M.pinv (eMap d M N P R A B γ z) :=
  rfl

/-- Lipschitz constant `Lip_{δ←γ}` for `fbRelocator` (`\eqref{e:Lip-const}`). -/
@[expose] noncomputable def fbRelocatorLipConst
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (β δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ * eMapLipConst d M N P R β γ)

/-- Unfolding of `fbRelocatorLipConst`. -/
theorem fbRelocatorLipConst_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ) (β δ γ : ℝ) :
    fbRelocatorLipConst d M N P R β δ γ =
      max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ *
        eMapLipConst d M N P R β γ) :=
  rfl

/-- **Proposition `\label{p:FPR-Q}`**: `fbRelocator` defines a fixed-point relocator for
`(fbOp ... θ γ)` on any `Γ ⊆ (0, ∞)` with Lipschitz constants `fbRelocatorLipConst`,
without requiring injectivity of `M`. -/
theorem fbRelocator_isFixedPointRelocator [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ fbOp d M N P R A B θ γ)
      (fbRelocator d M N P R A B) (fbRelocatorLipConst d M N P R β) := by
  let Q := fbRelocator d M N P R A B
  have hQ_fix : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ),
      Q δ γ z ∈ Function.fixedPoints (fbOp d M N P R A B θ δ) ∧
        eMap d M N P R A B δ (Q δ γ z) = eMap d M N P R A B γ z := by
    intro γ hγ δ hδ z hz
    have hγ_pos : 0 < γ := hΓ hγ
    have hδ_pos : 0 < δ := hΓ hδ
    obtain ⟨xBar, hx_const, he_eq⟩ := eMap_eq_of_mem_fixedPoints_fbOp hker hN hNsum hθ hz
    have hM_Q : kroneckerActLp M (Q δ γ z) =
        (δ / γ) • kroneckerActLp M z + (1 - δ / γ) • eMap d M N P R A B γ z := by
      dsimp only [Q, fbRelocator]
      rw [kroneckerActLp_add, kroneckerActLp_smul, kroneckerActLp_smul]
      obtain ⟨u, hu⟩ := eMap_mem_range d M N P R A B γ z
      rw [← hu, ← kroneckerActLp_mul, ← kroneckerActLp_mul, Matrix.mul_pinv_mul_self]
    have hx_Q : ∀ i : Fin n, fbResolvent d M N P R A B δ (Q δ γ z) i = xBar := fun i ↦ by
      refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
        fbResolvent d M N P R A B δ (Q δ γ z) k = xBar) i fun k ih ↦ ?_
      rw [fbResolvent_apply, fbResolventStep_def]
      have hMk : kroneckerActLp M (Q δ γ z) k =
          (δ / γ) • kroneckerActLp M z k +
            (1 - δ / γ) • ((d k - ∑ j ∈ Finset.Iio k, N k j) • xBar) := by
        rw [hM_Q]; simp [he_eq k]
      have hNk : ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B δ (Q δ γ z) j =
          ∑ j ∈ Finset.Iio k, N k j • xBar :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Iio.mp hj)]
      have hPk : fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B δ (Q δ γ z))) =
          fbStepP P R B k (fun _ ↦ xBar) :=
        fbStepP_congr_lt P R B k fun t ht ↦ ih t ht
      have hPk_z : fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ z)) =
          fbStepP P R B k (fun _ ↦ xBar) :=
        fbStepP_congr_lt P R B k fun t _ ↦ hx_const t
      rw [hMk, hNk, hPk]
      let u := (d k)⁻¹ • (kroneckerActLp M z k + ∑ j ∈ Finset.Iio k, N k j • xBar -
        γ • fbStepP P R B k (fun _ ↦ xBar))
      have hxBar_res : resolvent (A k) (γ / d k) u = xBar := by
        have hk := fbResolvent_apply d M N P R A B γ z k
        rw [hx_const k, fbResolventStep_def, hPk_z] at hk
        simp_rw [hx_const] at hk
        exact hk.symm
      have harg : (d k)⁻¹ • ((δ / γ) • kroneckerActLp M z k +
            (1 - δ / γ) • ((d k - ∑ j ∈ Finset.Iio k, N k j) • xBar) +
            ∑ j ∈ Finset.Iio k, N k j • xBar - δ • fbStepP P R B k (fun _ ↦ xBar)) =
          ((δ / d k) / (γ / d k)) • u + (1 - (δ / d k) / (γ / d k)) • xBar := by
        have hratio : (δ / d k) / (γ / d k) = δ / γ := by field_simp [(hd_pos k).ne']
        rw [hratio]
        have hNsum_x : ∑ j ∈ Finset.Iio k, N k j • xBar = (∑ j ∈ Finset.Iio k, N k j) • xBar :=
          (Finset.sum_smul).symm
        have h1 : (1 - δ / γ) • ((d k - ∑ j ∈ Finset.Iio k, N k j) • xBar) +
            ∑ j ∈ Finset.Iio k, N k j • xBar =
            (1 - δ / γ) • (d k • xBar) + (δ / γ) • ∑ j ∈ Finset.Iio k, N k j • xBar := by
          rw [hNsum_x, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
          congr 1; ring
        have h2 : δ • fbStepP P R B k (fun _ ↦ xBar) =
            (δ / γ) • (γ • fbStepP P R B k (fun _ ↦ xBar)) := by
          rw [smul_smul, div_mul_cancel₀ _ hγ_pos.ne']
        have h3 : (δ / γ) • kroneckerActLp M z k +
              ((1 - δ / γ) • (d k • xBar) + (δ / γ) • ∑ j ∈ Finset.Iio k, N k j • xBar) -
              (δ / γ) • (γ • fbStepP P R B k (fun _ ↦ xBar)) =
            (δ / γ) • (kroneckerActLp M z k + ∑ j ∈ Finset.Iio k, N k j • xBar -
              γ • fbStepP P R B k (fun _ ↦ xBar)) + (1 - δ / γ) • (d k • xBar) := by
          module
        rw [add_assoc, h1, h2, h3, smul_add, smul_comm (d k)⁻¹ (δ / γ),
          smul_comm (d k)⁻¹ (1 - δ / γ), smul_smul (d k)⁻¹, inv_mul_cancel₀ (hd_pos k).ne',
          one_smul]
      rw [harg, ← hxBar_res,
        (hA k).resolvent_relocate (div_pos hδ_pos (hd_pos k)) (div_pos hγ_pos (hd_pos k)) u,
        hxBar_res]
    have hfix_Q : Q δ γ z ∈ Function.fixedPoints (fbOp d M N P R A B θ δ) :=
      (mem_fixedPoints_fbOp_iff_const hker d N P R A B hθ).mpr ⟨xBar, hx_Q⟩
    have he_Q : eMap d M N P R A B δ (Q δ γ z) = eMap d M N P R A B γ z := by
      obtain ⟨xBar', hx', he'⟩ := eMap_eq_of_mem_fixedPoints_fbOp hker hN hNsum hθ hfix_Q
      have hxBar_eq : xBar' = xBar := by rw [← hx' 0, hx_Q 0]
      ext i
      rw [he' i, he_eq i, hxBar_eq]
    exact ⟨hfix_Q, he_Q⟩
  have hcomp : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ,
      ∀ z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ), Q ε δ (Q δ γ z) = Q ε γ z := by
    intro γ hγ δ hδ ε _ z hz
    have hδ_pos : 0 < δ := hΓ hδ
    have he := (hQ_fix γ hγ δ hδ z hz).2
    dsimp only [Q, fbRelocator] at he ⊢
    rw [he, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    have h1 : (ε / δ) * (δ / γ) = ε / γ := by field_simp [hδ_pos.ne']
    have h2 : (ε / δ) * (1 - δ / γ) + (1 - ε / δ) = 1 - ε / γ := by
      field_simp [hδ_pos.ne']; ring
    rw [h1, h2]
  have hself : ∀ γ ∈ Γ, ∀ z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ), Q γ γ z = z := by
    intro γ hγ z _
    dsimp only [Q, fbRelocator]
    rw [div_self (hΓ hγ).ne', one_smul, sub_self, zero_smul, add_zero]
  refine ⟨fun γ hγ δ hδ ↦ ⟨fun z hz ↦ (hQ_fix γ hγ δ hδ z hz).1, ?_, ?_⟩, ?_, hcomp, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hback := congrArg (Q γ δ) hEq
    rw [hcomp γ hγ δ hδ γ hγ z₁ hz₁, hcomp γ hγ δ hδ γ hγ z₂ hz₂,
      hself γ hγ z₁ hz₁, hself γ hγ z₂ hz₂] at hback
    exact hback
  · intro y hy
    refine ⟨Q γ δ y, (hQ_fix δ hδ γ hγ y hy).1, ?_⟩
    exact (hcomp δ hδ γ hγ δ hδ y hy).trans (hself δ hδ y hy)
  · intro γ _ z _
    have haff : Continuous (fun δ : ℝ ↦ (δ / γ) • z + (1 - δ / γ) •
        kroneckerActLp M.pinv (eMap d M N P R A B γ z)) := by fun_prop
    exact haff.continuousOn
  · intro γ hγ δ hδ
    have hγ_pos : 0 < γ := hΓ hγ
    have hδ_pos : 0 < δ := hΓ hδ
    refine ⟨le_max_left _ _, fun z w ↦ ?_⟩
    have he_lip :=
      (eMap_lipschitzWith (M := M) (N := N) (P := P) (R := R) hA hd_pos hβ hB hγ_pos).dist_le_mul
        z w
    rw [Real.coe_toNNReal _ (eMapLipConst_nonneg _ _ _ _ _ _ _), dist_eq_norm, dist_eq_norm]
      at he_lip
    have hpinv_le :
        ‖kroneckerActLp M.pinv (eMap d M N P R A B γ z - eMap d M N P R A B γ w)‖ ≤
          ‖kroneckerActCLM (H := ℝ) M.pinv‖ * (eMapLipConst d M N P R β γ * ‖z - w‖) := by
      rw [← kroneckerActCLM_apply]
      exact ((kroneckerActCLM (H := X) M.pinv).le_opNorm _).trans
        (mul_le_mul (opNorm_kroneckerActCLM_le_spectral M.pinv) he_lip (norm_nonneg _)
          (norm_nonneg _))
    have hdiff : fbRelocator d M N P R A B δ γ z - fbRelocator d M N P R A B δ γ w =
        (δ / γ) • (z - w) +
          (1 - δ / γ) •
            kroneckerActLp M.pinv (eMap d M N P R A B γ z - eMap d M N P R A B γ w) := by
      dsimp only [fbRelocator]
      rw [kroneckerActLp_sub, smul_sub, smul_sub]; abel
    rw [hdiff]
    calc ‖(δ / γ) • (z - w) +
            (1 - δ / γ) •
              kroneckerActLp M.pinv (eMap d M N P R A B γ z - eMap d M N P R A B γ w)‖
        ≤ ‖(δ / γ) • (z - w)‖ +
            ‖(1 - δ / γ) •
              kroneckerActLp M.pinv (eMap d M N P R A B γ z - eMap d M N P R A B γ w)‖ :=
          norm_add_le _ _
      _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| *
            ‖kroneckerActLp M.pinv (eMap d M N P R A B γ z - eMap d M N P R A B γ w)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hγ_pos.le),
            Real.norm_eq_abs]
      _ ≤ (δ / γ) * ‖z - w‖ + |1 - δ / γ| *
            (‖kroneckerActCLM (H := ℝ) M.pinv‖ * (eMapLipConst d M N P R β γ * ‖z - w‖)) := by
          gcongr
      _ = (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ * eMapLipConst d M N P R β γ) *
            ‖z - w‖ := by ring
      _ ≤ fbRelocatorLipConst d M N P R β δ γ * ‖z - w‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Specialization of `fbRelocator_isFixedPointRelocator` under `IsDistFBStand` (`n ≥ 2`). -/
theorem fbRelocator_isFixedPointRelocator_of_stand (hn : 2 ≤ n)
    [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ fbOp d M N P R A B θ γ)
      (fbRelocator d M N P R A B) (fbRelocatorLipConst d M N P R β) := by
  have : NeZero n := ⟨by omega⟩
  exact fbRelocator_isFixedPointRelocator hA (hStand.pos_diag hn) hβ hB hStand.ker_transpose
    hStand.sum_N_eq_sum_d hStand.strictlyLowerTriangular_N hθ hΓ

/-- Joint continuity of `γ ↦ fbResolvent ... γ z` on `(0, ∞)`. -/
theorem fbResolvent_continuousOn [CompleteSpace X]
    {d : Fin n → ℝ} (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hB_cont : ∀ j, Continuous (B j)) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    ContinuousOn (fun γ ↦ fbResolvent d M N P R A B γ z) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcoord : ∀ i : Fin n,
      Continuous fun γ : Set.Ioi (0 : ℝ) ↦ fbResolvent d M N P R A B γ.1 z i := fun i ↦ by
    refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
      Continuous fun γ : Set.Ioi (0 : ℝ) ↦ fbResolvent d M N P R A B γ.1 z k) i fun k ih ↦ ?_
    have heq : (fun γ : Set.Ioi (0 : ℝ) ↦ fbResolvent d M N P R A B γ.1 z k) =
        fun γ : Set.Ioi (0 : ℝ) ↦ resolvent (A k) (γ.1 / d k)
          ((d k)⁻¹ • (kroneckerActLp M z k +
            ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ.1 z j -
            γ.1 • fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ.1 z)))) :=
      funext fun γ ↦ by rw [fbResolvent_apply, fbResolventStep_def]
    rw [heq]
    have h1 : Continuous fun γ : Set.Ioi (0 : ℝ) ↦
        ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ.1 z j :=
      continuous_sum_of_continuous _ fun j hj ↦
        continuous_const.smul (ih j (Finset.mem_Iio.mp hj))
    have h2 : Continuous fun γ : Set.Ioi (0 : ℝ) ↦
        fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ.1 z)) := by
      simp_rw [fbStepP_def]
      exact continuous_sum_of_continuous _ fun j hj ↦ continuous_const.smul ((hB_cont j).comp
        (continuous_sum_of_continuous _ fun t ht ↦ continuous_const.smul
          (ih t (Fin.lt_def.mpr
            (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2)))))
    have harg : Continuous fun γ : Set.Ioi (0 : ℝ) ↦
        (d k)⁻¹ • (kroneckerActLp M z k +
          ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ.1 z j -
          γ.1 • fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ.1 z))) :=
      continuous_const.smul ((continuous_const.add h1).sub (continuous_subtype_val.smul h2))
    have hstep : Continuous fun γ : Set.Ioi (0 : ℝ) ↦ γ.1 / d k :=
      continuous_subtype_val.div_const _
    have hmem : ∀ γ : Set.Ioi (0 : ℝ),
        ((d k)⁻¹ • (kroneckerActLp M z k +
          ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ.1 z j -
          γ.1 • fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ.1 z))),
          γ.1 / d k) ∈ (Set.univ : Set X) ×ˢ Set.Ioi (0 : ℝ) :=
      fun γ ↦ ⟨trivial, div_pos γ.2 (hd_pos k)⟩
    exact (hA k).continuousOn_resolvent.comp_continuous (harg.prodMk hstep) hmem
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ X)).symm.continuous.comp
    (continuous_pi hcoord)

/-- Joint continuity of `(θ, γ) ↦ fbOp d M N P R A B θ γ z` on `ℝ × (0, ∞)`. -/
theorem fbOp_continuousOn [CompleteSpace X]
    {d : Fin n → ℝ} (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hB_cont : ∀ j, Continuous (B j)) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ fbOp d M N P R A B q.1 q.2 z) (Set.univ ×ˢ Set.Ioi 0) := by
  have heq : (fun q : ℝ × ℝ ↦ fbOp d M N P R A B q.1 q.2 z) =
      fun q : ℝ × ℝ ↦ z - q.1 • kroneckerActLp Mᵀ (fbResolvent d M N P R A B q.2 z) :=
    funext fun q ↦ fbOp_def d M N P R A B q.1 q.2 z
  rw [heq]
  have hres : ContinuousOn (fun q : ℝ × ℝ ↦ fbResolvent d M N P R A B q.2 z)
      (Set.univ ×ˢ Set.Ioi 0) :=
    (fbResolvent_continuousOn M N P R hA hd_pos hB_cont z).comp continuousOn_snd
      fun _ hq ↦ hq.2
  have hMres : ContinuousOn (fun q : ℝ × ℝ ↦ kroneckerActLp Mᵀ (fbResolvent d M N P R A B q.2 z))
      (Set.univ ×ˢ Set.Ioi 0) :=
    (kroneckerActCLM (H := X) Mᵀ).continuous.comp_continuousOn hres
  exact continuousOn_const.sub (continuousOn_fst.smul hMres)

end Relocator

end Papers.arxiv_2601_15531
