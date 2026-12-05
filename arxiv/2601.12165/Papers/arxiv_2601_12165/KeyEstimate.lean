module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.IMPSRepresentation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Operator-Norm Estimate and Recursive Permutation Bound

Formalization of Section 2.5 (`thm:key estimate`, `lem:simplebound`, `cor:keyest`) and the
Section 3.4 recursive permutation estimate (`(1494)--(1524)`) of Severin Schraven and Simone
Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product Representation and its
Implications"* (`arXiv:2601.12165v1`).

## Main declarations

- `coreDiagMomentumOp`, `diagMomentumOp`, `expNegMomentumOp`: diagonal multipliers of $L_0$ on
  `VirtualFockCore` and `VirtualFock`, including $e^{-c L_0}$ for $c \ge 0$.
- `modeProd_annihilMode_norm_sq_sum_le`, `tsum_modeProd_annihilMode_norm_sq_le`,
  `tsum_modeProd_annihilMode_norm_sq_le_of_mem_momentumSubspace`: annihilation-product bounds.
- `norm_inner_weightedWOp_core_le`, `boundedWeightedWOp`, `norm_boundedWeightedWOp_le`:
  contraction bound $\big\|e^{-(4q+1)L_0/2} W_m e^{-(4q+1)L_0/2}\big\| \le 1$.
- `norm_wProd_coreVac_le`, `norm_wProd_shifted_coreVac_le_gammaWeight`,
  `permSum_exp_recursive_step`, `permSum_exp_le`, `inv_occFact_sum_perm_inner_wProd_le`:
  product-norm and recursive permutation estimates.

## Source correspondence

- `thm:key estimate` (`FQHS_as_MPS_Arxiv.tex`, lines 967--1001): `norm_weightedWOp_core_le`,
  `norm_inner_weightedWOp_core_le`, `boundedWeightedWOp`, `norm_boundedWeightedWOp_le`.
- `lem:simplebound` (`FQHS_as_MPS_Arxiv.tex`, lines 1003--1030):
  `modeProd_annihilMode_norm_sq_sum_le`, `tsum_modeProd_annihilMode_norm_sq_le`,
  `tsum_modeProd_annihilMode_norm_sq_le_of_mem_momentumSubspace`.
- `cor:keyest` (`FQHS_as_MPS_Arxiv.tex`, lines 1034--1055): `norm_wProd_coreVac_le`,
  `abs_inner_fockVac_wProd_coreVac_le`, `norm_wProd_shifted_coreVac_le_gammaWeight`.
- `eq:wbest` and `recursion` (`FQHS_as_MPS_Arxiv.tex`, lines 1474--1524):
  `permSum_exp_recursive_step`, `permSum_exp_le`, `inv_occFact_sum_perm_inner_wProd_le`.

## Formalization Notes

None. Note that in the proof of `eq:wbest` (`FQHS_as_MPS_Arxiv.tex`, line 1514), the displayed
factor writes $b_k$ in place of $b_{\tau(k)}$ (with $\tau(N+1) = N+1$); keeping $b_{\sigma(k)}$
preserves both the exact change-of-variables identity and lines 1520--1523.
-/

public section

namespace Papers.arxiv_2601_12165
open scoped ComplexConjugate InnerProductSpace
noncomputable section

private lemma fockVac_eq_fockKet : fockVac = fockKet 0 := rfl
private lemma toFock_coreVac : toFock coreVac = fockVac := rfl
private lemma inner_self_re (v : VirtualFock) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
  RCLike.re_to_complex.symm.trans (inner_self_eq_norm_sq v)
private lemma norm_fockVac : ‖fockVac‖ = 1 := by
  have h : ‖fockVac‖ ^ 2 = 1 := by
    rw [← inner_self_re, fockVac_eq_fockKet, inner_fockKet]; simp
  nlinarith [norm_nonneg fockVac]

section DiagonalMomentumOperators

/-- Diagonal multiplier `f(L₀)` on `VirtualFockCore`, sending `coreKet p` to
`f (momentumWeight p) • coreKet p`. -/
def coreDiagMomentumOp (f : ℕ → ℂ) : Module.End ℂ VirtualFockCore :=
  coreBasis.constr ℂ fun p ↦ f (momentumWeight p) • coreKet p

/-- Unfolding lemma for `coreDiagMomentumOp`. -/
theorem coreDiagMomentumOp_def (f : ℕ → ℂ) :
    coreDiagMomentumOp f = coreBasis.constr ℂ fun p ↦ f (momentumWeight p) • coreKet p := by rfl

/-- Action of `coreDiagMomentumOp f` on a basis ket `coreKet p`. -/
@[simp] theorem coreDiagMomentumOp_coreKet (f : ℕ → ℂ) (p : ℕ+ →₀ ℕ) :
    coreDiagMomentumOp f (coreKet p) = f (momentumWeight p) • coreKet p := by
  simpa [coreDiagMomentumOp] using
    coreBasis.constr_basis ℂ (fun q ↦ f (momentumWeight q) • coreKet q) p

/-- Action of `coreDiagMomentumOp f` on the vacuum ket `coreVac`. -/
theorem coreDiagMomentumOp_coreVac (f : ℕ → ℂ) :
    coreDiagMomentumOp f coreVac = f 0 • coreVac := by
  rw [coreVac_def, coreDiagMomentumOp_coreKet, momentumWeight_zero]

/-- Constant-one diagonal multiplier equals the identity on `VirtualFockCore`. -/
theorem coreDiagMomentumOp_one : coreDiagMomentumOp (fun _ ↦ 1) = 1 :=
  coreBasis.ext fun _ ↦ by simp

/-- Composition of diagonal multipliers multiplies their symbol functions pointwise. -/
theorem coreDiagMomentumOp_mul (f g : ℕ → ℂ) :
    coreDiagMomentumOp f * coreDiagMomentumOp g = coreDiagMomentumOp (fun n ↦ f n * g n) :=
  coreBasis.ext fun _ ↦ by
    simp only [coreBasis_apply, mul_apply_eq_comp, coreDiagMomentumOp_coreKet, map_smul,
      smul_smul, mul_comm]

/-- `coreDiagMomentumOp` with symbol `n ↦ (n : ℂ)` coincides with `totalMomentumOp`. -/
theorem coreDiagMomentumOp_natCast_eq :
    coreDiagMomentumOp (fun n ↦ (n : ℂ)) = totalMomentumOp :=
  coreBasis.ext fun _ ↦ by simp

/-- On `momentumSubspace M`, `coreDiagMomentumOp f` acts as scalar multiplication by `f M`. -/
theorem coreDiagMomentumOp_mem_momentumSubspace (f : ℕ → ℂ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) : coreDiagMomentumOp f x = f M • x := by
  rw [mem_momentumSubspace_iff] at hx
  conv_lhs => rw [← sum_coreBasis_repr x, map_sum]
  conv_rhs => rw [← sum_coreBasis_repr x, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [map_smul, coreDiagMomentumOp_coreKet, hx p (Finsupp.mem_support_iff.mp hp), smul_comm]

/-- `coreDiagMomentumOp f` preserves each momentum eigenspace `momentumSubspace M`. -/
theorem coreDiagMomentumOp_mem_momentumSubspace_self (f : ℕ → ℂ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) :
    toFock (coreDiagMomentumOp f x) ∈ momentumSubspace M := by
  rw [coreDiagMomentumOp_mem_momentumSubspace f M hx, map_smul]
  exact Submodule.smul_mem _ _ hx

private lemma inner_toFock_ext_pair {A B : Module.End ℂ VirtualFockCore}
    (h : ∀ p q : ℕ+ →₀ ℕ, ⟪toFock (A (coreKet p)), toFock (coreKet q)⟫_ℂ =
      ⟪toFock (coreKet p), toFock (B (coreKet q))⟫_ℂ)
    (x y : VirtualFockCore) : ⟪toFock (A x), toFock y⟫_ℂ = ⟪toFock x, toFock (B y)⟫_ℂ := by
  conv_lhs => rw [← sum_coreBasis_repr x, ← sum_coreBasis_repr y]
  conv_rhs => rw [← sum_coreBasis_repr x, ← sum_coreBasis_repr y]
  simp only [map_sum, map_smul, toFock_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  exact Finset.sum_congr rfl fun q _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun p _ ↦ congrArg _ (by simpa only [toFock_apply] using h p q)

/-- Adjoint relation for `coreDiagMomentumOp` on `VirtualFockCore`. -/
theorem inner_coreDiagMomentumOp_left (f : ℕ → ℂ) (x y : VirtualFockCore) :
    ⟪toFock (coreDiagMomentumOp f x), toFock y⟫_ℂ =
      ⟪toFock x, toFock (coreDiagMomentumOp (fun n ↦ starRingEnd ℂ (f n)) y)⟫_ℂ :=
  inner_toFock_ext_pair (fun p q ↦ by
    simp only [coreDiagMomentumOp_coreKet, map_smul, inner_smul_left, inner_smul_right,
      inner_coreKet]
    split_ifs with hpq <;> [subst hpq; skip] <;> simp) x y

private lemma memℓp_diagMomentumFun (f : ℕ → ℂ) {B : ℝ} (hfB : ∀ n, ‖f n‖ ≤ B)
    (x : VirtualFock) : Memℓp (fun p : ℕ+ →₀ ℕ ↦ f (momentumWeight p) * x p) 2 := by
  refine ((lp.memℓp x).norm.const_mul B).mono fun p ↦ ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfB (momentumWeight p)) (norm_nonneg _)

/-- Bounded diagonal multiplier `f(L₀)` on `VirtualFock` whenever `n ↦ ‖f n‖` is bounded. -/
def diagMomentumOp (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) :
    VirtualFock →L[ℂ] VirtualFock :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun p ↦ f (momentumWeight p) * x p, memℓp_diagMomentumFun f hf.choose_spec x⟩
      map_add' := fun x y ↦ by ext p; exact mul_add _ (x p) (y p)
      map_smul' := fun c x ↦ by
        ext p; change f (momentumWeight p) * (c * x p) = c * (f (momentumWeight p) * x p); ring }
    hf.choose fun x ↦ by
      have hB : 0 ≤ hf.choose := (norm_nonneg _).trans (hf.choose_spec 0)
      have hmono :
          ‖(⟨fun p ↦ f (momentumWeight p) * x p,
              memℓp_diagMomentumFun f hf.choose_spec x⟩ : VirtualFock)‖ ≤
            ‖(hf.choose : ℂ) • x‖ := by
        refine lp.norm_mono (p := 2) (by norm_num) fun p ↦ ?_
        change ‖f (momentumWeight p) * x p‖ ≤ ‖((hf.choose : ℂ) • x) p‖
        rw [norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hf.choose_spec (momentumWeight p)) (norm_nonneg _)
      exact hmono.trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB])

/-- Coordinate evaluation of `diagMomentumOp f hf`. -/
@[simp] theorem diagMomentumOp_apply (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B)
    (x : VirtualFock) (p : ℕ+ →₀ ℕ) :
    diagMomentumOp f hf x p = f (momentumWeight p) * x p := by rfl

/-- Operator-norm bound `‖diagMomentumOp f hf‖ ≤ B` for any uniform upper bound `B` on `‖f‖`. -/
theorem norm_diagMomentumOp_le (f : ℕ → ℂ) (hf : ∃ B₀ : ℝ, ∀ n, ‖f n‖ ≤ B₀)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ n, ‖f n‖ ≤ B) : ‖diagMomentumOp f hf‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  have hmono : ‖diagMomentumOp f hf x‖ ≤ ‖(B : ℂ) • x‖ := by
    refine lp.norm_mono (p := 2) (by norm_num) fun p ↦ ?_
    rw [diagMomentumOp_apply, norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hfB (momentumWeight p)) (norm_nonneg _)
  exact hmono.trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB])

private lemma fockKet_apply (p q : ℕ+ →₀ ℕ) :
    fockKet p q = if q = p then 1 else 0 := by
  change (lp.single 2 p (1 : ℂ) : VirtualFock) q = if q = p then 1 else 0
  simp [lp.single_apply, Pi.single_apply]

/-- Action of `diagMomentumOp f hf` on a Fock ket `fockKet p`. -/
theorem diagMomentumOp_fockKet (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) (p : ℕ+ →₀ ℕ) :
    diagMomentumOp f hf (fockKet p) = f (momentumWeight p) • fockKet p := by
  ext q
  simp only [diagMomentumOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply]
  split_ifs with h <;> [subst h; skip] <;> simp

/-- Compatibility of `diagMomentumOp` and `coreDiagMomentumOp` along `toFock`. -/
theorem diagMomentumOp_toFock (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B)
    (x : VirtualFockCore) :
    diagMomentumOp f hf (toFock x) = toFock (coreDiagMomentumOp f x) := by
  conv_lhs => rw [← sum_coreBasis_repr x, map_sum, map_sum]
  conv_rhs => rw [← sum_coreBasis_repr x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, map_smul, map_smul, map_smul, toFock_coreKet, diagMomentumOp_fockKet,
      coreDiagMomentumOp_coreKet, map_smul, toFock_coreKet]

/-- Composition of bounded diagonal momentum multipliers multiplies their symbols pointwise. -/
theorem diagMomentumOp_comp (f g : ℕ → ℂ) (hf : ∃ B₁ : ℝ, ∀ n, ‖f n‖ ≤ B₁)
    (hg : ∃ B₂ : ℝ, ∀ n, ‖g n‖ ≤ B₂) (hfg : ∃ B : ℝ, ∀ n, ‖f n * g n‖ ≤ B) :
    (diagMomentumOp f hf).comp (diagMomentumOp g hg) =
      diagMomentumOp (fun n ↦ f n * g n) hfg := by
  ext1 x; ext p; simp only [ContinuousLinearMap.comp_apply, diagMomentumOp_apply, mul_assoc]

/-- On `momentumSubspace M`, `diagMomentumOp f hf` acts by scalar multiplication by `f M`. -/
theorem diagMomentumOp_mem_momentumSubspace (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B)
    (M : ℕ) {v : VirtualFock} (hv : v ∈ momentumSubspace M) :
    diagMomentumOp f hf v = f M • v := by
  change v ∈ Submodule.span ℂ (fockKet '' {p | momentumWeight p = M}) at hv
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero, smul_zero]
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul _ _ _ ha => rw [map_smul, ha, smul_comm]
  | mem _ hp => rcases hp with ⟨p, hp, rfl⟩; rw [diagMomentumOp_fockKet, hp]

/-- Adjoint relation for `diagMomentumOp` on `VirtualFock`. -/
theorem inner_diagMomentumOp_left (f : ℕ → ℂ) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B)
    (hf' : ∃ B : ℝ, ∀ n, ‖starRingEnd ℂ (f n)‖ ≤ B) (x y : VirtualFock) :
    ⟪diagMomentumOp f hf x, y⟫_ℂ =
      ⟪x, diagMomentumOp (fun n ↦ starRingEnd ℂ (f n)) hf' y⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  change ⟪f (momentumWeight p) • x p, y p⟫_ℂ =
    ⟪x p, starRingEnd ℂ (f (momentumWeight p)) • y p⟫_ℂ
  rw [inner_smul_left, inner_smul_right]

private lemma norm_expNeg_le_one (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ‖(Real.exp (-c * (n : ℝ)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [show (0 : ℝ) ≤ n by positivity]

/-- Exponential damping operator $e^{-c L_0} : \mathcal{H} \to \mathcal{H}$ for $c \ge 0$. -/
def expNegMomentumOp (c : ℝ) (hc : 0 ≤ c) : VirtualFock →L[ℂ] VirtualFock :=
  diagMomentumOp (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) ⟨1, norm_expNeg_le_one c hc⟩

/-- Unfolding characterization of `expNegMomentumOp` as a `diagMomentumOp`. -/
theorem expNegMomentumOp_def (c : ℝ) (hc : 0 ≤ c)
    (h : ∃ B : ℝ, ∀ n : ℕ, ‖(Real.exp (-c * (n : ℝ)) : ℂ)‖ ≤ B) :
    expNegMomentumOp c hc = diagMomentumOp (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) h := by
  ext1 x; ext p; rfl

/-- Coordinate evaluation of `expNegMomentumOp c hc`. -/
@[simp] theorem expNegMomentumOp_apply (c : ℝ) (hc : 0 ≤ c) (x : VirtualFock) (p : ℕ+ →₀ ℕ) :
    expNegMomentumOp c hc x p = (Real.exp (-c * (momentumWeight p : ℝ)) : ℂ) * x p := by rfl

/-- Contraction bound `‖e^{-c L_0}‖ ≤ 1` for `c ≥ 0`. -/
theorem norm_expNegMomentumOp_le (c : ℝ) (hc : 0 ≤ c) : ‖expNegMomentumOp c hc‖ ≤ 1 :=
  norm_diagMomentumOp_le _ _ zero_le_one (norm_expNeg_le_one c hc)

/-- At `c = 0`, `expNegMomentumOp 0 le_rfl` is the identity operator. -/
@[simp] theorem expNegMomentumOp_zero :
    expNegMomentumOp 0 le_rfl = ContinuousLinearMap.id ℂ VirtualFock := by
  ext1 x; ext p; simp

/-- Semigroup law `e^{-c₁ L₀} ∘ e^{-c₂ L₀} = e^{-(c₁ + c₂) L₀}` for `c₁, c₂ ≥ 0`. -/
theorem expNegMomentumOp_add (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (expNegMomentumOp c₁ h₁).comp (expNegMomentumOp c₂ h₂) =
      expNegMomentumOp (c₁ + c₂) (add_nonneg h₁ h₂) := by
  ext1 x; ext p
  simp only [ContinuousLinearMap.comp_apply, expNegMomentumOp_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -c₁ * (momentumWeight p : ℝ) + -c₂ * (momentumWeight p : ℝ) =
    -(c₁ + c₂) * (momentumWeight p : ℝ) by ring]

/-- Action of `expNegMomentumOp c hc` on `fockKet p`. -/
theorem expNegMomentumOp_fockKet (c : ℝ) (hc : 0 ≤ c) (p : ℕ+ →₀ ℕ) :
    expNegMomentumOp c hc (fockKet p) =
      (Real.exp (-c * (momentumWeight p : ℝ)) : ℂ) • fockKet p :=
  diagMomentumOp_fockKet _ _ p

/-- The vacuum vector `fockVac` is fixed by `expNegMomentumOp c hc`. -/
@[simp] theorem expNegMomentumOp_fockVac (c : ℝ) (hc : 0 ≤ c) :
    expNegMomentumOp c hc fockVac = fockVac := by
  rw [fockVac_eq_fockKet, expNegMomentumOp_fockKet, momentumWeight_zero]; simp

/-- On `momentumSubspace M`, `expNegMomentumOp c hc` acts as `e^{-c M} • ·`. -/
theorem expNegMomentumOp_mem_momentumSubspace (c : ℝ) (hc : 0 ≤ c) (M : ℕ) {v : VirtualFock}
    (hv : v ∈ momentumSubspace M) :
    expNegMomentumOp c hc v = (Real.exp (-c * (M : ℝ)) : ℂ) • v :=
  diagMomentumOp_mem_momentumSubspace _ _ M hv

/-- Self-adjointness of `expNegMomentumOp c hc` on `VirtualFock`. -/
theorem inner_expNegMomentumOp_left (c : ℝ) (hc : 0 ≤ c) (x y : VirtualFock) :
    ⟪expNegMomentumOp c hc x, y⟫_ℂ = ⟪x, expNegMomentumOp c hc y⟫_ℂ := by
  simpa only [expNegMomentumOp, Complex.conj_ofReal] using
    inner_diagMomentumOp_left (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ))
      ⟨1, norm_expNeg_le_one c hc⟩ ⟨1, fun n ↦ by
        simpa only [Complex.conj_ofReal] using norm_expNeg_le_one c hc n⟩ x y

/-- Compatibility of `expNegMomentumOp` and `coreDiagMomentumOp` along `toFock`. -/
theorem expNegMomentumOp_toFock (c : ℝ) (hc : 0 ≤ c) (x : VirtualFockCore) :
    expNegMomentumOp c hc (toFock x) =
      toFock (coreDiagMomentumOp (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) x) :=
  diagMomentumOp_toFock _ _ x

end DiagonalMomentumOperators

section SimpleBound

private lemma modeSupport_coreKet_subset (p : ℕ+ →₀ ℕ) :
    modeSupport (coreKet p) ⊆ p.support := fun n hn ↦ by
  rcases Finset.mem_biUnion.mp hn with ⟨q, hq, hnq⟩
  rw [← coreBasis_apply, coreBasis.repr_self] at hq
  have hqp := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
  exact hqp ▸ hnq

private lemma modeSupport_sum_subset {ι : Type*} (s : Finset ι) (f : ι → VirtualFockCore) :
    modeSupport (∑ i ∈ s, f i) ⊆ s.biUnion fun i ↦ modeSupport (f i) := fun n hn ↦ by
  rcases Finset.mem_biUnion.mp hn with ⟨p, hp, hnp⟩
  have hp' : ∑ i ∈ s, coreBasis.repr (f i) p ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply] using hp
  obtain ⟨i, hi, hip⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr hip,
    hnp⟩⟩

private lemma modeSupport_lin_subset (T : Module.End ℂ VirtualFockCore)
    (hT : ∀ p : ℕ+ →₀ ℕ, modeSupport (T (coreKet p)) ⊆ p.support) (x : VirtualFockCore) :
    modeSupport (T x) ⊆ modeSupport x := by
  conv_lhs => rw [← sum_coreBasis_repr x, map_sum]
  refine (modeSupport_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun p hp ↦ ?_)
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨q, hq, hnq⟩
  rw [map_smul, map_smul] at hq
  have hq' :=
    Finsupp.support_smul (b := coreBasis.repr x p) (g := coreBasis.repr (T (coreKet p))) hq
  exact Finset.subset_biUnion_of_mem Finsupp.support hp
    (hT p (Finset.mem_biUnion.mpr ⟨q, hq', hnq⟩))

private lemma modeSupport_zero : modeSupport 0 = ∅ := by
  change (coreBasis.repr (0 : VirtualFockCore)).support.biUnion Finsupp.support = ∅
  simp

private lemma modeSupport_annihilMode_subset (n : ℕ+) (x : VirtualFockCore) :
    modeSupport (annihilMode n x) ⊆ modeSupport x :=
  modeSupport_lin_subset (annihilMode n) (fun p ↦ by
    rw [annihilMode_coreKet]; split_ifs
    · rw [modeSupport_zero]; exact Finset.empty_subset _
    · intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨q, hq, hkq⟩
      rw [map_smul] at hq
      have hq' := Finsupp.support_smul (b := (Real.sqrt ((n : ℕ) * p n) : ℂ))
        (g := coreBasis.repr (coreKet (p - Finsupp.single n 1))) hq
      have hk1 := modeSupport_coreKet_subset _ (Finset.mem_biUnion.mpr ⟨q, hq', hkq⟩)
      simp only [Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply] at hk1 ⊢; omega) x

private lemma modeSupport_totalMomentumOp_subset (x : VirtualFockCore) :
    modeSupport (totalMomentumOp x) ⊆ modeSupport x :=
  modeSupport_lin_subset totalMomentumOp (fun p k hk ↦ by
    rcases Finset.mem_biUnion.mp hk with ⟨q, hq, hkq⟩
    rw [totalMomentumOp_coreKet, map_smul] at hq
    have hq' := Finsupp.support_smul (b := (momentumWeight p : ℂ))
      (g := coreBasis.repr (coreKet p)) hq
    exact modeSupport_coreKet_subset p (Finset.mem_biUnion.mpr ⟨q, hq', hkq⟩)) x

private lemma modeSupport_modeProd_annihilMode_subset {x : VirtualFockCore} {S : Finset ℕ+}
    (hS : modeSupport x ⊆ S) : ∀ {r : ℕ} (j : Fin r → ℕ+),
      modeSupport (modeProd annihilMode j x) ⊆ S
  | 0, _ => by simpa [modeProd_zero] using hS
  | r + 1, j => by
    rw [modeProd_succ, mul_apply_eq_comp]
    exact (modeSupport_annihilMode_subset _ _).trans
      (modeSupport_modeProd_annihilMode_subset hS (fun t ↦ j t.succ))

private lemma annihilMode_eq_zero_of_notMem_modeSupport {x : VirtualFockCore} {n : ℕ+}
    (hn : n ∉ modeSupport x) : annihilMode n x = 0 := by
  rw [← sum_coreBasis_repr x, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp0 : p n = 0 := by
    by_contra hne; exact hn (Finset.mem_biUnion.mpr ⟨p, hp, Finsupp.mem_support_iff.mpr hne⟩)
  rw [map_smul, annihilMode_coreKet, hp0]; simp

private lemma modeProd_annihilMode_eq_zero_of_exists_notMem :
    ∀ {m : ℕ} {j : Fin m → ℕ+} {x : VirtualFockCore} {S : Finset ℕ+},
      modeSupport x ⊆ S → (∃ t : Fin m, j t ∉ S) → modeProd annihilMode j x = 0
  | 0, _, _, _, _, ⟨t, _⟩ => Fin.elim0 t
  | m + 1, j, x, S, hS, ⟨t, ht⟩ => by
    rw [modeProd_succ', mul_apply_eq_comp]
    by_cases hlast : j (Fin.last m) ∈ S
    · obtain ⟨t', rfl⟩ : ∃ t' : Fin m, t = t'.castSucc :=
        ⟨⟨t.1, by have := t.isLt; by_contra hge; exact ht ((Fin.ext (by
          simp only [Fin.val_last]; omega) : t = Fin.last m) ▸ hlast)⟩, Fin.ext rfl⟩
      exact modeProd_annihilMode_eq_zero_of_exists_notMem
        ((modeSupport_annihilMode_subset _ _).trans hS) ⟨t', ht⟩
    · rw [annihilMode_eq_zero_of_notMem_modeSupport fun h ↦ hlast (hS h), map_zero]

private lemma totalMomentumOp_modeProd_annihilMode :
    ∀ {m : ℕ} (j : Fin m → ℕ+) (x : VirtualFockCore),
      (totalMomentumOp + ((∑ t : Fin m, (j t : ℕ) : ℕ) : ℂ) • 1)
          (modeProd annihilMode j x) =
        modeProd annihilMode j (totalMomentumOp x)
  | 0, _, x => by simp
  | m + 1, j, x => by
    have h1 : totalMomentumOp * annihilMode (j 0) + ((j 0 : ℕ) : ℂ) • annihilMode (j 0) =
        annihilMode (j 0) * totalMomentumOp := by
      rw [totalMomentumOp_annihilMode (j 0)]
      ext1 y
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, sub_add_cancel]
    have ih := totalMomentumOp_modeProd_annihilMode (fun t : Fin m ↦ j t.succ) x
    rw [modeProd_succ, mul_apply_eq_comp, mul_apply_eq_comp, Fin.sum_univ_succ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Nat.cast_add,
      add_smul]
    have hstep := congrArg (· (modeProd annihilMode (fun t : Fin m ↦ j t.succ) x)) h1
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hstep
    rw [← add_assoc, hstep, ← map_smul, ← map_add]
    exact congrArg (annihilMode (j 0)) ih

private lemma norm_sq_totalMomentumOp_le_add_nat_smul (y : VirtualFockCore) (c : ℕ) :
    ‖toFock (totalMomentumOp y)‖ ^ 2 ≤ ‖toFock ((totalMomentumOp + (c : ℂ) • 1) y)‖ ^ 2 := by
  have h1 : toFock ((totalMomentumOp + (c : ℂ) • 1) y) =
      toFock (totalMomentumOp y) + (c : ℂ) • toFock y := by
    simp [LinearMap.add_apply, LinearMap.smul_apply]
  rw [h1, @norm_add_sq ℂ VirtualFock]
  have hre : 0 ≤ RCLike.re (⟪toFock (totalMomentumOp y), (c : ℂ) • toFock y⟫_ℂ) := by
    rw [inner_smul_right, totalMomentumOp_symmetric]
    change 0 ≤ ((c : ℂ) * ⟪toFock y, toFock (totalMomentumOp y)⟫_ℂ).re
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    exact mul_nonneg (Nat.cast_nonneg c) (totalMomentumOp_nonneg y)
  nlinarith [sq_nonneg ‖(c : ℂ) • toFock y‖]

private lemma sum_annihilMode_norm_sq_eq (x : VirtualFockCore) {S : Finset ℕ+}
    (hS : modeSupport x ⊆ S) :
    ∑ n ∈ S, ‖toFock (annihilMode n x)‖ ^ 2 = (⟪toFock x, toFock (totalMomentumOp x)⟫_ℂ).re := by
  rw [totalMomentumOp_eq_sum x hS, map_sum, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← inner_annihilMode_left, inner_self_re]

/-- Exact single-mode norm-square identity
`∑ n ∈ S, ‖a_n x‖² = Re ⟨x, L₀ x⟩` whenever `modeSupport x ⊆ S`. -/
theorem modeProd_annihilMode_norm_sq_sum_eq_one (x : VirtualFockCore) {S : Finset ℕ+}
    (hS : modeSupport x ⊆ S) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S), ‖toFock (modeProd annihilMode j x)‖ ^ 2 =
      (⟪toFock x, toFock (totalMomentumOp x)⟫_ℂ).re := by
  have heq : ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S),
      ‖toFock (modeProd annihilMode j x)‖ ^ 2 = ∑ n ∈ S, ‖toFock (annihilMode n x)‖ ^ 2 :=
    Finset.sum_bij' (fun j _ ↦ j 0) (fun n _ _ ↦ n)
      (fun j hj ↦ Fintype.mem_piFinset.mp hj 0)
      (fun n hn ↦ Fintype.mem_piFinset.mpr fun _ ↦ hn)
      (fun _ _ ↦ funext fun t ↦ by rw [Fin.eq_zero t]) (fun _ _ ↦ rfl)
      (fun j _ ↦ by rw [modeProd_succ, modeProd_zero, mul_one])
  exact heq.trans (sum_annihilMode_norm_sq_eq x hS)

private lemma modeProd_annihilMode_norm_sq_sum_two (x : VirtualFockCore) {S : Finset ℕ+}
    (hS : modeSupport x ⊆ S) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
      (⟪toFock x, toFock ((totalMomentumOp ^ 2) x)⟫_ℂ).re := by
  have heq : ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S),
      ‖toFock (modeProd annihilMode j x)‖ ^ 2 =
      ∑ b ∈ S, ∑ a ∈ S, ‖toFock (annihilMode a (annihilMode b x))‖ ^ 2 := by
    have hbij : ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S),
        ‖toFock (modeProd annihilMode j x)‖ ^ 2 =
        ∑ p ∈ S ×ˢ S, ‖toFock (annihilMode p.2 (annihilMode p.1 x))‖ ^ 2 :=
      Finset.sum_bij' (fun j _ ↦ (j 1, j 0)) (fun p _ ↦ ![p.2, p.1])
        (fun j hj ↦ Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hj 1, Fintype.mem_piFinset.mp hj 0⟩)
        (fun p hp ↦ Fintype.mem_piFinset.mpr fun t ↦ by
          fin_cases t
          · exact (Finset.mem_product.mp hp).2
          · exact (Finset.mem_product.mp hp).1)
        (fun _ _ ↦ funext fun t ↦ by fin_cases t <;> rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ by
          rw [modeProd_succ, modeProd_succ, modeProd_zero, mul_one, mul_apply_eq_comp]; rfl)
    rw [hbij, Finset.sum_product]
  rw [heq]
  have hinner (b : ℕ+) : ∑ a ∈ S, ‖toFock (annihilMode a (annihilMode b x))‖ ^ 2 ≤
      (⟪toFock x, toFock (createMode b (annihilMode b (totalMomentumOp x)))⟫_ℂ).re := by
    rw [sum_annihilMode_norm_sq_eq (annihilMode b x)
      ((modeSupport_annihilMode_subset b x).trans hS)]
    have hcomm := congrArg (· x) (totalMomentumOp_annihilMode b)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hcomm
    rw [hcomm, map_sub, map_smul, map_sub, map_smul, inner_sub_right, inner_smul_right,
      Complex.sub_re, ← inner_annihilMode_left, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      inner_self_re]
    linarith [mul_nonneg (Nat.cast_nonneg (b : ℕ)) (sq_nonneg ‖toFock (annihilMode b x)‖)]
  refine (Finset.sum_le_sum fun b _ ↦ hinner b).trans_eq ?_
  rw [← Complex.re_sum, ← inner_sum, ← map_sum, ← totalMomentumOp_eq_sum (totalMomentumOp x)
    ((modeSupport_totalMomentumOp_subset x).trans hS), pow_two, mul_apply_eq_comp]

private lemma modeProd_annihilMode_norm_sq_sum_step {m : ℕ}
    (ih : ∀ (y : VirtualFockCore) {S : Finset ℕ+}, modeSupport y ⊆ S →
      ∑ j ∈ Fintype.piFinset (fun _ : Fin m ↦ S), ‖toFock (modeProd annihilMode j y)‖ ^ 2 ≤
        (⟪toFock y, toFock ((totalMomentumOp ^ m) y)⟫_ℂ).re)
    (x : VirtualFockCore) {S : Finset ℕ+} (hS : modeSupport x ⊆ S) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin (m + 2) ↦ S), ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
      (⟪toFock x, toFock ((totalMomentumOp ^ (m + 2)) x)⟫_ℂ).re := by
  let splitEquiv : (Fin (m + 2) → ℕ+) ≃ (Fin 2 → ℕ+) × (Fin m → ℕ+) :=
    { toFun := fun j ↦ (fun t : Fin 2 ↦ j ⟨t.1, by omega⟩, fun t : Fin m ↦ j t.succ.succ)
      invFun := fun p t ↦ if h : t.1 < 2 then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - 2, by omega⟩
      left_inv := fun j ↦ funext fun ⟨t, _⟩ ↦ by rcases t with _ | _ | t <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun t ↦ by fin_cases t <;> rfl)
        (funext fun _ ↦ by simp) }
  have hpi : ∑ j ∈ Fintype.piFinset (fun _ : Fin (m + 2) ↦ S),
      ‖toFock (modeProd annihilMode j x)‖ ^ 2 =
      ∑ j' ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
        ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S),
          ‖toFock (modeProd annihilMode a (modeProd annihilMode j' x))‖ ^ 2 := by
    have hbij : ∑ j ∈ Fintype.piFinset (fun _ : Fin (m + 2) ↦ S),
        ‖toFock (modeProd annihilMode j x)‖ ^ 2 =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin m ↦ S),
          ‖toFock (modeProd annihilMode p.1 (modeProd annihilMode p.2 x))‖ ^ 2 :=
      Finset.sum_bij' (fun j _ ↦ splitEquiv j) (fun p _ ↦ splitEquiv.symm p)
        (fun _ hj ↦ Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun t ↦ Fintype.mem_piFinset.mp hj ⟨t.1, by omega⟩,
           Fintype.mem_piFinset.mpr fun t ↦ Fintype.mem_piFinset.mp hj t.succ.succ⟩)
        (fun _ hp ↦ Fintype.mem_piFinset.mpr fun t ↦ by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; dsimp [splitEquiv]; split_ifs
          · exact Fintype.mem_piFinset.mp hp1 _
          · exact Fintype.mem_piFinset.mp hp2 _)
        (fun j _ ↦ splitEquiv.left_inv j) (fun p _ ↦ splitEquiv.right_inv p)
        (fun _ _ ↦ by
          rw [modeProd_succ, modeProd_succ, modeProd_succ, modeProd_succ, modeProd_zero, mul_one,
            mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]; rfl)
    exact hbij.trans (Finset.sum_product_right _ _ _)
  have hterm (j' : Fin m → ℕ+) :
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S),
        ‖toFock (modeProd annihilMode a (modeProd annihilMode j' x))‖ ^ 2 ≤
        ‖toFock (modeProd annihilMode j' (totalMomentumOp x))‖ ^ 2 := by
    refine (modeProd_annihilMode_norm_sq_sum_two (modeProd annihilMode j' x)
      (modeSupport_modeProd_annihilMode_subset hS j')).trans ?_
    rw [pow_two, mul_apply_eq_comp, ← totalMomentumOp_symmetric, inner_self_re,
      ← totalMomentumOp_modeProd_annihilMode j' x]
    exact norm_sq_totalMomentumOp_le_add_nat_smul _ _
  rw [hpi]
  refine (Finset.sum_le_sum fun j' _ ↦ hterm j').trans ?_
  refine (ih (totalMomentumOp x) ((modeSupport_totalMomentumOp_subset x).trans hS)).trans_eq ?_
  rw [totalMomentumOp_symmetric, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ',
    ← pow_succ]

/-- Finite-sum bound on annihilation-operator products: for any `m : ℕ`, `x : VirtualFockCore`,
and finite mode set `S` containing `modeSupport x`,
`∑ j ∈ piFinset (Fin m ↦ S), ‖a_{j_0} ⋯ a_{j_{m-1}} x‖² ≤ Re ⟨x, L₀^m x⟩`. -/
theorem modeProd_annihilMode_norm_sq_sum_le :
    ∀ (m : ℕ) (x : VirtualFockCore) {S : Finset ℕ+}, modeSupport x ⊆ S →
      ∑ j ∈ Fintype.piFinset (fun _ : Fin m ↦ S), ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
        (⟪toFock x, toFock ((totalMomentumOp ^ m) x)⟫_ℂ).re
  | 0, x, S, _ => by
    have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ S) = {fun t ↦ Fin.elim0 t} := by
      ext j; simp [funext_iff]
    rw [hpi, Finset.sum_singleton, modeProd_zero, pow_zero, one_apply_eq_self, inner_self_re]
  | 1, x, S, hS => by simpa only [pow_one] using (modeProd_annihilMode_norm_sq_sum_eq_one x hS).le
  | m + 2, x, S, hS =>
    modeProd_annihilMode_norm_sq_sum_step
      (fun y {T} hT ↦ modeProd_annihilMode_norm_sq_sum_le m y hT) x hS

/-- Summability of `‖a_{j_0} ⋯ a_{j_{m-1}} x‖²` over all `j : Fin m → ℕ+`. -/
theorem summable_modeProd_annihilMode_norm_sq (m : ℕ) (x : VirtualFockCore) :
    Summable fun j : Fin m → ℕ+ ↦ ‖toFock (modeProd annihilMode j x)‖ ^ 2 := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset (fun _ : Fin m ↦ modeSupport x)) ?_
  intro j hj; rw [Fintype.mem_piFinset, not_forall] at hj
  rw [modeProd_annihilMode_eq_zero_of_exists_notMem Finset.Subset.rfl hj, map_zero, norm_zero,
    sq, mul_zero]

/-- Series bound `∑' j : Fin m → ℕ+, ‖a_{j_0} ⋯ a_{j_{m-1}} x‖² ≤ Re ⟨x, L₀^m x⟩` for any core
vector `x : VirtualFockCore`. -/
theorem tsum_modeProd_annihilMode_norm_sq_le (m : ℕ) (x : VirtualFockCore) :
    ∑' j : Fin m → ℕ+, ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
      (⟪toFock x, toFock ((totalMomentumOp ^ m) x)⟫_ℂ).re := by
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin m ↦ modeSupport x)) fun j hj ↦ by
    rw [Fintype.mem_piFinset, not_forall] at hj
    rw [modeProd_annihilMode_eq_zero_of_exists_notMem Finset.Subset.rfl hj, map_zero, norm_zero,
      sq, mul_zero]]
  exact modeProd_annihilMode_norm_sq_sum_le m x Finset.Subset.rfl

private lemma inner_totalMomentumOp_pow_mem_momentumSubspace (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) (m : ℕ) :
    (⟪toFock x, toFock ((totalMomentumOp ^ m) x)⟫_ℂ).re = (M : ℝ) ^ m * ‖toFock x‖ ^ 2 := by
  have hpow : ∀ n : ℕ, (totalMomentumOp ^ n) x = ((M : ℂ) ^ n) • x := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← coreDiagMomentumOp_natCast_eq,
        coreDiagMomentumOp_mem_momentumSubspace _ M hx, smul_smul, pow_succ]
  rw [hpow m, map_smul, inner_smul_right, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, inner_self_re]

/-- Specialization of `tsum_modeProd_annihilMode_norm_sq_le` to a fixed-momentum subspace
`momentumSubspace M`. -/
theorem tsum_modeProd_annihilMode_norm_sq_le_of_mem_momentumSubspace (m M : ℕ)
    {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspace M) :
    ∑' j : Fin m → ℕ+, ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
      (M : ℝ) ^ m * ‖toFock x‖ ^ 2 :=
  (tsum_modeProd_annihilMode_norm_sq_le m x).trans_eq
    (inner_totalMomentumOp_pow_mem_momentumSubspace M hx m)

/-- Finite-sum specialization of `modeProd_annihilMode_norm_sq_sum_le` to `momentumSubspace M`. -/
theorem sum_modeProd_annihilMode_norm_sq_le_of_mem_momentumSubspace (m M : ℕ)
    {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspace M) {S : Finset ℕ+}
    (hS : modeSupport x ⊆ S) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin m ↦ S), ‖toFock (modeProd annihilMode j x)‖ ^ 2 ≤
      (M : ℝ) ^ m * ‖toFock x‖ ^ 2 :=
  (modeProd_annihilMode_norm_sq_sum_le m x hS).trans_eq
    (inner_totalMomentumOp_pow_mem_momentumSubspace M hx m)

end SimpleBound

section KeyEstimate

private lemma maxMomentum_le_of_mem_momentumSubspace {M : ℕ} {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) : maxMomentum x ≤ M := by
  rw [mem_momentumSubspace_iff] at hx
  exact Finset.sup_le fun p hp ↦ (hx p (Finsupp.mem_support_iff.mp hp)).le

private lemma sum_one_div_pnat_sq_lt_two (S : Finset ℕ+) :
    ∑ n ∈ S, (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2 < 2 := by
  have himg : ∑ n ∈ S, (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2 =
      ∑ m ∈ S.image PNat.val, (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_image]; intro a _ b _ hab; exact PNat.coe_inj.mp hab
  have htsum := Summable.sum_le_tsum (S.image PNat.val) (fun _ _ ↦ by positivity)
    hasSum_zeta_two.summable
  rw [hasSum_zeta_two.tsum_eq] at htsum
  have hpi : Real.pi ^ 2 / 6 < 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  exact (himg ▸ htsum).trans_lt hpi

private lemma sum_dExpInt_annihilMode_norm_le (q N : ℕ) (α : ℂ) (hα : ‖α‖ = Real.sqrt q)
    {z : VirtualFockCore} (hz : toFock z ∈ momentumSubspace N) :
    ∑ ℓ ∈ Finset.range (N + 1), ‖toFock (dExpInt annihilMode α (ℓ : ℤ) z)‖ ≤
      Real.exp ((q : ℝ) + (N : ℝ) / 2) * ‖toFock z‖ := by
  have hterm (ℓ : ℕ) (hℓN : ℓ ≤ N) :
      ‖toFock (dExpInt annihilMode α (ℓ : ℤ) z)‖ ≤
        ∑ k ∈ Finset.range (N + 1), (Real.sqrt q ^ k / (k.factorial : ℝ)) *
          ∑ j ∈ momentumComps k ℓ,
            (∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ)) * ‖toFock (modeProd annihilMode j z)‖ := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simpa [dExpInt_def] using Finset.single_le_sum (f := fun k : ℕ ↦
        (Real.sqrt q ^ k / (k.factorial : ℝ)) * ∑ j ∈ momentumComps k 0,
          (∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ)) * ‖toFock (modeProd annihilMode j z)‖)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos N))
    · rw [dExpInt_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg ℓ) h,
        Int.toNat_natCast, dExpSeries_of_ne_zero _ _ hℓ0]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hℓN))) fun _ _ _ ↦ by positivity))
      rw [norm_smul, norm_div, norm_pow, hα, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        (by positivity)
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_right (le_of_eq (Finset.prod_congr rfl fun s _ ↦ by
        rw [norm_div, norm_one, Complex.norm_natCast])) (norm_nonneg _)
  have hsum_k : ∑ ℓ ∈ Finset.range (N + 1), ‖toFock (dExpInt annihilMode α (ℓ : ℤ) z)‖ ≤
      ∑ k ∈ Finset.range (N + 1), (Real.sqrt q ^ k / (k.factorial : ℝ)) *
        (Real.sqrt 2 ^ k * Real.sqrt N ^ k * ‖toFock z‖) := by
    refine (Finset.sum_le_sum fun ℓ hℓ ↦
      hterm ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set S := modeSupport z; set P := Fintype.piFinset (fun _ : Fin k ↦ S)
    let g : (Fin k → ℕ+) → ℝ := fun j ↦
      (∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ)) * ‖toFock (modeProd annihilMode j z)‖
    have hsub : ∑ ℓ ∈ Finset.range (N + 1), ∑ j ∈ momentumComps k ℓ, g j ≤ ∑ j ∈ P, g j := by
      rw [Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_filter_of_ne (p := fun j ↦ j ∈ P)
        fun j _ hne ↦ by
          by_contra hnot; apply hne
          rw [Fintype.mem_piFinset, not_forall] at hnot
          simp [g, modeProd_annihilMode_eq_zero_of_exists_notMem Finset.Subset.rfl hnot]).symm]
      have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint
          fun ℓ ↦ (momentumComps k ℓ).filter (· ∈ P) := fun _ _ _ _ hne ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j hj1 hj2
        exact hne ((mem_momentumComps_iff.mp (Finset.mem_filter.mp hj1).1).2.symm.trans
          (mem_momentumComps_iff.mp (Finset.mem_filter.mp hj2).1).2)
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ by positivity
      rcases Finset.mem_biUnion.mp hj with ⟨ℓ, _, hℓj⟩; exact (Finset.mem_filter.mp hℓj).2
    refine hsub.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun j ↦ ∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ))
      (fun j ↦ ‖toFock (modeProd annihilMode j z)‖)
    have hfac1 : ∑ j ∈ P, (∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ)) ^ 2 ≤ 2 ^ k := by
      have hsq (j : Fin k → ℕ+) : (∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ)) ^ 2 =
          ∏ s : Fin k, (1 : ℝ) / ((j s : ℕ) : ℝ) ^ 2 := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun s _ ↦ by rw [div_pow, one_pow]
      simp_rw [hsq]; rw [(Finset.sum_pow' S (fun n : ℕ+ ↦ (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) k).symm]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_one_div_pnat_sq_lt_two S).le k
    have hfac2 :
        ∑ j ∈ P, ‖toFock (modeProd annihilMode j z)‖ ^ 2 ≤ (N : ℝ) ^ k * ‖toFock z‖ ^ 2 :=
      sum_modeProd_annihilMode_norm_sq_le_of_mem_momentumSubspace k N hz Finset.Subset.rfl
    have hsq_le : (∑ j ∈ P, g j) ^ 2 ≤ (Real.sqrt 2 ^ k * Real.sqrt N ^ k * ‖toFock z‖) ^ 2 := by
      refine hcs.trans ((mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [mul_pow, mul_pow, pow_right_comm _ k 2, Real.sq_sqrt (by norm_num),
        pow_right_comm _ k 2, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    have hnn : 0 ≤ Real.sqrt 2 ^ k * Real.sqrt N ^ k * ‖toFock z‖ := by positivity
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_le
  have hcomb : ∑ k ∈ Finset.range (N + 1), (Real.sqrt q ^ k / (k.factorial : ℝ)) *
        (Real.sqrt 2 ^ k * Real.sqrt N ^ k * ‖toFock z‖) =
      (∑ k ∈ Finset.range (N + 1),
        (Real.sqrt q * Real.sqrt 2 * Real.sqrt N) ^ k / (k.factorial : ℝ)) * ‖toFock z‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_pow]; ring
  have hamgm : Real.sqrt q * Real.sqrt 2 * Real.sqrt N ≤ (q : ℝ) + (N : ℝ) / 2 := by
    have h1 := two_mul_le_add_sq (Real.sqrt q * Real.sqrt 2) (Real.sqrt N)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Nat.cast_nonneg N)] at h1; linarith
  exact hsum_k.trans ((hcomb ▸ mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (by positivity) (N + 1)) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hamgm) (norm_nonneg _)))

private lemma norm_inner_wOp_le_of_mem_momentumSubspace (q M K : ℕ) (m : ℤ)
    (hK : (K : ℤ) = (M : ℤ) + m) {x y : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace K) (hy : toFock y ∈ momentumSubspace M) :
    ‖⟪toFock x, toFock (WOp q m y)⟫_ℂ‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * ((K : ℝ) + (M : ℝ)) / 2) * ‖toFock x‖ * ‖toFock y‖ := by
  have hmax : maxMomentum y ≤ M := maxMomentum_le_of_mem_momentumSubspace hy
  rcases eq_or_ne (K + M) 0 with hKM0 | hKMpos
  · have hK0 : K = 0 := by omega
    have hM0 : M = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hK0; subst hM0; subst hm0
    rw [wOp_apply_eq_sum q 0 y (hmax.trans (le_refl 0))]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
      dPlus_zero, dMinus_zero, one_apply_eq_self, mul_zero, zero_div, Real.exp_zero, one_mul]
    exact norm_inner_le_norm (toFock x) (toFock y)
  · rw [wOp_apply_eq_sum q m y hmax, map_sum, inner_sum]
    have htri : ‖∑ ℓ ∈ Finset.range (M + 1),
        ⟪toFock x, toFock (DMinus q (m + ℓ) (DPlus q ℓ y))⟫_ℂ‖ ≤
        ∑ ℓ ∈ Finset.range (M + 1), ‖toFock (dMinusAdj q (m + ℓ) x)‖ * ‖toFock (DPlus q ℓ y)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ by
        rw [← inner_dMinusAdj_left]; exact norm_inner_le_norm _ _)
    have hterm (ℓ : ℕ) : ‖toFock (dMinusAdj q (m + ℓ) x)‖ ≤
        ∑ ℓ' ∈ Finset.range (K + 1),
          ‖toFock (dExpInt annihilMode (Real.sqrt q : ℂ) (ℓ' : ℤ) x)‖ := by
      by_cases h0 : 0 ≤ m + (ℓ : ℤ)
      · by_cases hle : m + (ℓ : ℤ) ≤ K
        · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
          rw [dMinusAdj_def, hr]
          exact Finset.single_le_sum
            (f := fun ℓ' : ℕ ↦ ‖toFock (dExpInt annihilMode (Real.sqrt q : ℂ) (ℓ' : ℤ) x)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))
        · have hmbot := dMinusAdj_mem_momentumSubspace q (m + ℓ) K hx
          rw [momentumSubspaceInt_of_neg (by omega), Submodule.mem_bot] at hmbot
          rw [hmbot, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      · rw [dMinusAdj_of_neg q (not_le.mp h0), LinearMap.zero_apply, map_zero, norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hprod : ∑ ℓ ∈ Finset.range (M + 1),
          ‖toFock (dMinusAdj q (m + ℓ) x)‖ * ‖toFock (DPlus q ℓ y)‖ ≤
        (∑ ℓ' ∈ Finset.range (K + 1),
          ‖toFock (dExpInt annihilMode (Real.sqrt q : ℂ) (ℓ' : ℤ) x)‖) *
        (∑ ℓ ∈ Finset.range (M + 1),
          ‖toFock (dExpInt annihilMode (-(Real.sqrt q : ℂ)) (ℓ : ℤ) y)‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hterm ℓ) (norm_nonneg _)
    have hbdx := sum_dExpInt_annihilMode_norm_le q K (Real.sqrt q : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]) hx
    have hbdy := sum_dExpInt_annihilMode_norm_le q M (-(Real.sqrt q : ℂ))
      (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]) hy
    have hKM : (1 : ℝ) ≤ (K : ℝ) + (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hKMpos
    have hexp : 2 * (q : ℝ) + ((K : ℝ) + (M : ℝ)) / 2 ≤
        (4 * (q : ℝ) + 1) * ((K : ℝ) + (M : ℝ)) / 2 := by
      nlinarith [show (0 : ℝ) ≤ q by positivity]
    refine htri.trans (hprod.trans ((mul_le_mul hbdx hbdy
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans ?_))
    rw [show (Real.exp ((q : ℝ) + (K : ℝ) / 2) * ‖toFock x‖) *
        (Real.exp ((q : ℝ) + (M : ℝ) / 2) * ‖toFock y‖) =
        (Real.exp ((q : ℝ) + (K : ℝ) / 2) * Real.exp ((q : ℝ) + (M : ℝ) / 2)) *
          ‖toFock x‖ * ‖toFock y‖ by ring, ← Real.exp_add,
      show (q : ℝ) + (K : ℝ) / 2 + ((q : ℝ) + (M : ℝ) / 2) =
        2 * (q : ℝ) + ((K : ℝ) + (M : ℝ)) / 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp)
      (norm_nonneg _)) (norm_nonneg _)

private abbrev coreExp (c : ℝ) : Module.End ℂ VirtualFockCore :=
  coreDiagMomentumOp (fun n ↦ (Real.exp (c * (n : ℝ)) : ℂ))

private lemma coreProj_sum_eq (z : VirtualFockCore) :
    ∑ M ∈ Finset.range (maxMomentum z + 1),
      coreDiagMomentumOp (fun n ↦ if n = M then (1 : ℂ) else 0) z = z := by
  have hz := sum_coreBasis_repr z
  conv_lhs => arg 2; ext M; rw [← hz, map_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [← hz]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp_rw [map_smul, coreDiagMomentumOp_coreKet, ite_smul, one_smul, zero_smul, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.mem_range]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le (Finset.le_sup hp)) h

private lemma coreProj_mem_momentumSubspace (M : ℕ) (z : VirtualFockCore) :
    toFock (coreDiagMomentumOp (fun n ↦ if n = M then (1 : ℂ) else 0) z) ∈
      momentumSubspace M := by
  rw [← sum_coreBasis_repr z, map_sum, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [map_smul, coreDiagMomentumOp_coreKet, map_smul, map_smul]
  by_cases hp : momentumWeight p = M
  · simpa [hp] using Submodule.smul_mem _ _ (hp ▸ coreKet_mem_momentumSubspace p)
  · simp [hp]

private lemma norm_sq_sum_orthogonal (f : ℕ → VirtualFock) (s : Finset ℕ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  rw [← inner_self_re, sum_inner]; simp_rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j hj hji ↦ by rw [horth i hi j hj hji.symm, Complex.zero_re])
    (fun h ↦ absurd hi h), inner_self_re]

private lemma mem_momentumSubspaceInt_natCast_iff (K : ℕ) (x : VirtualFockCore) :
    toFock x ∈ momentumSubspaceInt (K : ℤ) ↔ toFock x ∈ momentumSubspace K := by
  rw [mem_momentumSubspaceInt_iff, mem_momentumSubspace_iff]
  exact ⟨fun h p hp ↦ by have := h p hp; omega, fun h p hp ↦ by have := h p hp; omega⟩

private lemma norm_weightedWOp_block_le (q M : ℕ) (m : ℤ) {y : VirtualFockCore}
    (hy : toFock y ∈ momentumSubspace M) :
    ‖toFock (coreExp (-((4 * (q : ℝ) + 1) / 2))
      (WOp q m (coreExp (-((4 * (q : ℝ) + 1) / 2)) y)))‖ ≤ ‖toFock y‖ := by
  set c : ℝ := (4 * (q : ℝ) + 1) / 2
  set w := coreExp (-c) (WOp q m (coreExp (-c) y))
  have hw0 := wOp_mem_momentumSubspace q m M
    (coreDiagMomentumOp_mem_momentumSubspace_self (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) M hy)
  by_cases h0 : 0 ≤ (M : ℤ) + m
  · obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le h0
    have hw_sub : toFock w ∈ momentumSubspace K := by
      rw [hK, mem_momentumSubspaceInt_natCast_iff] at hw0
      exact coreDiagMomentumOp_mem_momentumSubspace_self
        (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) K hw0
    have hinner := norm_inner_wOp_le_of_mem_momentumSubspace q M K m hK.symm hw_sub hy
    have hadj : ⟪toFock w, toFock w⟫_ℂ =
        ((Real.exp (-c * (K : ℝ)) * Real.exp (-c * (M : ℝ))) : ℂ) *
          ⟪toFock (WOp q m y), toFock w⟫_ℂ := by
      change ⟪toFock (coreExp (-c) (WOp q m (coreExp (-c) y))), toFock w⟫_ℂ = _
      rw [inner_coreDiagMomentumOp_left]
      rw [show (fun n : ℕ ↦ starRingEnd ℂ (Real.exp (-c * (n : ℝ)) : ℂ)) =
          fun n : ℕ ↦ (Real.exp (-c * (n : ℝ)) : ℂ) from funext fun _ ↦ Complex.conj_ofReal _]
      rw [coreDiagMomentumOp_mem_momentumSubspace _ K hw_sub,
        coreDiagMomentumOp_mem_momentumSubspace _ M hy, map_smul, map_smul, map_smul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring
    have hlhs : ‖⟪toFock w, toFock w⟫_ℂ‖ ≤ ‖toFock w‖ * ‖toFock y‖ := by
      rw [hadj, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ← inner_conj_symm (toFock (WOp q m y)) (toFock w), RCLike.norm_conj]
      refine (mul_le_mul_of_nonneg_left hinner
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show -c * (K : ℝ) + -c * (M : ℝ) + (4 * (q : ℝ) + 1) * ((K : ℝ) + (M : ℝ)) / 2 = 0 by
          dsimp [c]; ring,
        Real.exp_zero, one_mul]
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hlhs
    rcases eq_or_lt_of_le (norm_nonneg (toFock w)) with hzero | hpos
    · rw [← hzero]; exact norm_nonneg _
    · rw [sq] at hlhs; exact le_of_mul_le_mul_left hlhs hpos
  · rw [momentumSubspaceInt_of_neg (not_le.mp h0), Submodule.mem_bot] at hw0
    have hz : WOp q m (coreExp (-c) y) = 0 := toFock.injective (hw0.trans (map_zero toFock).symm)
    simp [w, hz]

/-- Core vector norm bound
`‖e^{-(4q+1)L₀/2} W_m e^{-(4q+1)L₀/2} y‖ ≤ ‖y‖` for every `y : VirtualFockCore`. -/
theorem norm_weightedWOp_core_le (q : ℕ) (m : ℤ) (y : VirtualFockCore) :
    ‖toFock (coreDiagMomentumOp (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ))
      (WOp q m (coreDiagMomentumOp
        (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) y)))‖ ≤
      ‖toFock y‖ := by
  set c : ℝ := (4 * (q : ℝ) + 1) / 2
  set T : Module.End ℂ VirtualFockCore := coreExp (-c) * WOp q m * coreExp (-c)
  let yM : ℕ → VirtualFockCore := fun M ↦
    coreDiagMomentumOp (fun n ↦ if n = M then (1 : ℂ) else 0) y
  have hy_sum : y = ∑ M ∈ Finset.range (maxMomentum y + 1), yM M := (coreProj_sum_eq y).symm
  have hsq_y : ‖toFock y‖ ^ 2 = ∑ M ∈ Finset.range (maxMomentum y + 1), ‖toFock (yM M)‖ ^ 2 := by
    conv_lhs => rw [hy_sum, map_sum]
    exact norm_sq_sum_orthogonal _ _ fun M₁ _ M₂ _ hne ↦ inner_eq_zero_of_mem_momentumSubspace hne
      (coreProj_mem_momentumSubspace M₁ y) (coreProj_mem_momentumSubspace M₂ y)
  have hT_mem (M : ℕ) : toFock (T (yM M)) ∈ momentumSubspaceInt ((M : ℤ) + m) := by
    have hw := wOp_mem_momentumSubspace q m M
      (coreDiagMomentumOp_mem_momentumSubspace_self (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) M
        (coreProj_mem_momentumSubspace M y))
    by_cases h0 : 0 ≤ (M : ℤ) + m
    · obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hK, mem_momentumSubspaceInt_natCast_iff] at hw ⊢
      change toFock (coreExp (-c) (WOp q m (coreExp (-c) (yM M)))) ∈ momentumSubspace K
      exact coreDiagMomentumOp_mem_momentumSubspace_self
        (fun n ↦ (Real.exp (-c * (n : ℝ)) : ℂ)) K hw
    · rw [momentumSubspaceInt_of_neg (not_le.mp h0), Submodule.mem_bot] at hw ⊢
      have hz : WOp q m (coreExp (-c) (yM M)) = 0 :=
        toFock.injective (hw.trans (map_zero toFock).symm)
      change toFock (coreExp (-c) (WOp q m (coreExp (-c) (yM M)))) = 0
      rw [hz, map_zero, map_zero]
  have hsq_Ty : ‖toFock (T y)‖ ^ 2 =
      ∑ M ∈ Finset.range (maxMomentum y + 1), ‖toFock (T (yM M))‖ ^ 2 := by
    conv_lhs => rw [hy_sum, map_sum, map_sum]
    refine norm_sq_sum_orthogonal _ _ fun M₁ _ M₂ _ hne ↦ ?_
    have hm1 := hT_mem M₁; have hm2 := hT_mem M₂
    by_cases h1 : 0 ≤ (M₁ : ℤ) + m <;> by_cases h2 : 0 ≤ (M₂ : ℤ) + m
    · obtain ⟨K₁, hK₁⟩ := Int.eq_ofNat_of_zero_le h1
      obtain ⟨K₂, hK₂⟩ := Int.eq_ofNat_of_zero_le h2
      rw [hK₁, mem_momentumSubspaceInt_natCast_iff] at hm1
      rw [hK₂, mem_momentumSubspaceInt_natCast_iff] at hm2
      exact inner_eq_zero_of_mem_momentumSubspace (by omega) hm1 hm2
    · rw [momentumSubspaceInt_of_neg (not_le.mp h2), Submodule.mem_bot] at hm2
      rw [hm2, inner_zero_right]
    · rw [momentumSubspaceInt_of_neg (not_le.mp h1), Submodule.mem_bot] at hm1
      rw [hm1, inner_zero_left]
    · rw [momentumSubspaceInt_of_neg (not_le.mp h1), Submodule.mem_bot] at hm1
      rw [hm1, inner_zero_left]
  have hle_sq : ‖toFock (T y)‖ ^ 2 ≤ ‖toFock y‖ ^ 2 := by
    rw [hsq_Ty, hsq_y]
    exact Finset.sum_le_sum fun M _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_weightedWOp_block_le q M m (coreProj_mem_momentumSubspace M y)) 2
  change ‖toFock (T y)‖ ≤ ‖toFock y‖
  rw [← Real.sqrt_sq (norm_nonneg (toFock (T y))), ← Real.sqrt_sq (norm_nonneg (toFock y))]
  exact Real.sqrt_le_sqrt hle_sq

/-- Core inner-product bound
`‖⟨x, e^{-(4q+1)L₀/2} W_m e^{-(4q+1)L₀/2} y⟩‖ ≤ ‖x‖ * ‖y‖` for all `x, y : VirtualFockCore`. -/
theorem norm_inner_weightedWOp_core_le (q : ℕ) (m : ℤ) (x y : VirtualFockCore) :
    ‖⟪toFock x,
        toFock (coreDiagMomentumOp
          (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ))
          (WOp q m (coreDiagMomentumOp
            (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) y)))⟫_ℂ‖ ≤
      ‖toFock x‖ * ‖toFock y‖ :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_weightedWOp_core_le q m y) (norm_nonneg _))

private def coreWeightedWOpCLM (q : ℕ) (m : ℤ) : VirtualFockCore →L[ℂ] VirtualFock :=
  LinearMap.mkContinuous
    (toFock.toLinearMap.comp
      (coreDiagMomentumOp (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) *
        WOp q m *
        coreDiagMomentumOp (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ))))
    1 fun y ↦ by
      simpa only [one_mul, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
        mul_apply_eq_comp, toFock.norm_map] using norm_weightedWOp_core_le q m y

/-- Unique bounded linear extension of $e^{-(4q+1)L_0/2} W_m e^{-(4q+1)L_0/2}$ to
`VirtualFock`. -/
def boundedWeightedWOp (q : ℕ) (m : ℤ) : VirtualFock →L[ℂ] VirtualFock :=
  (coreWeightedWOpCLM q m).extend toFock.toContinuousLinearMap

/-- Evaluation of `boundedWeightedWOp q m` on core vectors `toFock y`. -/
@[simp] theorem boundedWeightedWOp_toFock (q : ℕ) (m : ℤ) (y : VirtualFockCore) :
    boundedWeightedWOp q m (toFock y) =
      expNegMomentumOp ((4 * (q : ℝ) + 1) / 2) (by positivity)
        (toFock (WOp q m (coreDiagMomentumOp
          (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) y))) := by
  have hext := ContinuousLinearMap.extend_eq (coreWeightedWOpCLM q m)
    (e := toFock.toContinuousLinearMap) (by simpa using denseRange_toFock)
    (by simpa using toFock.isometry.isUniformInducing) y
  change boundedWeightedWOp q m (toFock y) = _ at hext
  rw [hext]
  change toFock (coreDiagMomentumOp
    (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ))
      (WOp q m (coreDiagMomentumOp
        (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) y))) = _
  rw [← expNegMomentumOp_toFock]

/-- Uniqueness of the bounded extension `boundedWeightedWOp q m`. -/
theorem boundedWeightedWOp_unique (q : ℕ) (m : ℤ) (G : VirtualFock →L[ℂ] VirtualFock)
    (hG : ∀ y : VirtualFockCore, G (toFock y) =
      expNegMomentumOp ((4 * (q : ℝ) + 1) / 2) (by positivity)
        (toFock (WOp q m (coreDiagMomentumOp
          (fun n ↦ (Real.exp (-((4 * (q : ℝ) + 1) / 2) * (n : ℝ)) : ℂ)) y)))) :
    G = boundedWeightedWOp q m := by
  refine (ContinuousLinearMap.extend_unique (coreWeightedWOpCLM q m)
    (e := toFock.toContinuousLinearMap) (by simpa using denseRange_toFock)
    (by simpa using toFock.isometry.isUniformInducing) G ?_).symm
  ext1 y; rw [ContinuousLinearMap.comp_apply]
  change G (toFock y) = _; rw [hG y, expNegMomentumOp_toFock]; rfl

/-- Operator-norm bound
$\big\| e^{-(4q+1)L_0/2} W_m e^{-(4q+1)L_0/2} \big\| \le 1$ on `VirtualFock`. -/
theorem norm_boundedWeightedWOp_le (q : ℕ) (m : ℤ) : ‖boundedWeightedWOp q m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  refine denseRange_toFock.induction_on v
    (isClosed_le (continuous_norm.comp (boundedWeightedWOp q m).continuous)
      (continuous_const.mul continuous_norm)) fun y ↦ ?_
  rw [boundedWeightedWOp_toFock, expNegMomentumOp_toFock, one_mul]
  exact norm_weightedWOp_core_le q m y

/-- Hilbert-space inner-product bound for `boundedWeightedWOp q m`. -/
theorem norm_inner_boundedWeightedWOp_le (q : ℕ) (m : ℤ) (x y : VirtualFock) :
    ‖⟪x, boundedWeightedWOp q m y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm x (boundedWeightedWOp q m y)).trans <| mul_le_mul_of_nonneg_left
    ((boundedWeightedWOp q m).le_opNorm y |>.trans
      (mul_le_of_le_one_left (norm_nonneg y) (norm_boundedWeightedWOp_le q m))) (norm_nonneg x)

end KeyEstimate

section WProdKeyEstimate

private lemma wOp_coreExp_shift_coreKet (q : ℕ) (m : ℤ) (a b : ℝ) (p : ℕ+ →₀ ℕ) :
    WOp q m (coreExp (-(a + b)) (coreKet p)) =
      (Real.exp (a * (m : ℝ)) : ℂ) •
        coreExp (-(a - b)) (coreExp (-b) (WOp q m (coreExp (-b) (coreKet p)))) := by
  simp only [coreDiagMomentumOp_coreKet, map_smul]
  set M := momentumWeight p
  have hw := wOp_mem_momentumSubspace q m M (coreKet_mem_momentumSubspace p)
  by_cases h0 : 0 ≤ (M : ℤ) + m
  · obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le h0
    have hwK : toFock (WOp q m (coreKet p)) ∈ momentumSubspace K := by
      rwa [hK, mem_momentumSubspaceInt_natCast_iff] at hw
    rw [coreDiagMomentumOp_mem_momentumSubspace _ K hwK, map_smul,
      coreDiagMomentumOp_mem_momentumSubspace _ K hwK, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    have hKreal : (K : ℝ) = (M : ℝ) + (m : ℝ) := by exact_mod_cast hK.symm
    congr 2; rw [hKreal]; ring
  · rw [momentumSubspaceInt_of_neg (not_le.mp h0), Submodule.mem_bot] at hw
    have hz : WOp q m (coreKet p) = 0 := toFock.injective (hw.trans (map_zero toFock).symm)
    simp [hz]

private lemma wOp_coreExp_shift (q : ℕ) (m : ℤ) (a b : ℝ) (x : VirtualFockCore) :
    WOp q m (coreExp (-(a + b)) x) =
      (Real.exp (a * (m : ℝ)) : ℂ) •
        coreExp (-(a - b)) (coreExp (-b) (WOp q m (coreExp (-b) x))) := by
  conv_lhs => rw [← sum_coreBasis_repr x, map_sum, map_sum]
  conv_rhs => rw [← sum_coreBasis_repr x, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    wOp_coreExp_shift_coreKet q m a b p, smul_comm]

private lemma wProd_prefix_factor_bound (q N : ℕ) (k : Fin N → ℤ) :
    ∀ (n : ℕ) (hn : n ≤ N),
      ∃ x : VirtualFockCore, ‖toFock x‖ ≤ 1 ∧
        wProd q (fun j : Fin n ↦ k ⟨j.1, j.isLt.trans_le hn⟩) coreVac =
          (Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin n,
            ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) *
              ((k ⟨j.1, j.isLt.trans_le hn⟩ : ℝ) - (q : ℝ) * (j.1 : ℝ))) : ℂ) •
            coreExp (-(4 * (q : ℝ) + 1) * ((N : ℝ) - (n : ℝ))) x
  | 0, _ => ⟨coreVac, by rw [toFock_coreVac, norm_fockVac],
      by simp [Finset.univ_eq_empty]⟩
  | n + 1, hn => by
    obtain ⟨x, hxnorm, hxeq⟩ := wProd_prefix_factor_bound q N k n (Nat.le_of_succ_le hn)
    set c : ℝ := 4 * (q : ℝ) + 1
    set a : ℝ := c * ((N : ℝ) - 1 / 2 - (n : ℝ))
    set b : ℝ := c / 2
    set mn : ℤ := k ⟨n, hn⟩ - (q : ℤ) * (n : ℤ)
    refine ⟨coreExp (-b) (WOp q mn (coreExp (-b) x)),
      (norm_weightedWOp_core_le q mn x).trans hxnorm, ?_⟩
    rw [wProd_succ', mul_apply_eq_comp]
    have hcast : (fun j : Fin n ↦ k ⟨(j.castSucc : Fin (n + 1)).1,
        (j.castSucc).isLt.trans_le hn⟩) =
        fun j : Fin n ↦ k ⟨j.1, j.isLt.trans_le (Nat.le_of_succ_le hn)⟩ := rfl
    have hmn_eq : (fun j : Fin (n + 1) ↦ k ⟨j.1, j.isLt.trans_le hn⟩) (Fin.last n) -
        (q : ℤ) * n = mn := rfl
    rw [hcast, hxeq, map_smul, hmn_eq, show -c * ((N : ℝ) - (n : ℝ)) = -(a + b) by
        dsimp [a, b]; ring,
      wOp_coreExp_shift q mn a b x, show -(a - b) = -c * ((N : ℝ) - ((n + 1 : ℕ) : ℝ)) by
        dsimp [a, b]; push_cast; ring,
      smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; rw [Fin.sum_univ_castSucc, mul_add]
    have hmnR : (mn : ℝ) = (k ⟨n, hn⟩ : ℝ) - (q : ℝ) * (n : ℝ) := by
      dsimp [mn]; push_cast; ring
    have hlast : a * (mn : ℝ) =
        c * (((N : ℝ) - 1 / 2 - ((Fin.last n).1 : ℝ)) *
          ((k ⟨(Fin.last n).1, (Fin.last n).isLt.trans_le hn⟩ : ℝ) -
            (q : ℝ) * ((Fin.last n).1 : ℝ))) := by
      simp only [Fin.val_last]; rw [hmnR]; dsimp [a, c]; ring
    rw [hlast]
    exact congrArg (· + _) (congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ rfl))

/-- Exponential norm bound on shifted vertex-operator products applied to the vacuum:
`‖W(k) |0⟩‖ ≤ exp((4q + 1) ∑_{j=0}^{N-1} (N - 1/2 - j)(k_j - q j))`. -/
theorem norm_wProd_coreVac_le (q N : ℕ) (k : Fin N → ℤ) :
    ‖toFock (wProd q k coreVac)‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin N,
        ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((k j : ℝ) - (q : ℝ) * (j.1 : ℝ))) := by
  obtain ⟨x, hxnorm, hxeq⟩ := wProd_prefix_factor_bound q N k N le_rfl
  rw [show (fun j : Fin N ↦ k ⟨j.1, j.isLt.trans_le le_rfl⟩) = k from
    funext fun j ↦ congrArg k (Fin.ext rfl)] at hxeq
  have h1 : coreExp (-(4 * (q : ℝ) + 1) * ((N : ℝ) - (N : ℝ))) = 1 :=
    coreBasis.ext fun p ↦ by simp [coreExp]
  rw [hxeq, h1, one_apply_eq_self, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hxnorm

/-- Vacuum matrix-element bound
`|⟨0 | W(k) | 0⟩| ≤ exp((4q + 1) ∑_{j=0}^{N-1} (N - 1/2 - j)(k_j - q j))`. -/
theorem abs_inner_fockVac_wProd_coreVac_le (q N : ℕ) (k : Fin N → ℤ) :
    ‖⟪fockVac, toFock (wProd q k coreVac)⟫_ℂ‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin N,
        ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((k j : ℝ) - (q : ℝ) * (j.1 : ℝ))) :=
  (norm_inner_le_norm _ _).trans
    (by rw [norm_fockVac, one_mul]; exact norm_wProd_coreVac_le q N k)

/-- Shift identity `Γ_{b_τ}(λ) = Γ_b(λ) + ∑ j, j (b_{τ(j)} - b_j)`. -/
theorem gammaWeight_perm_shift_eq (q : ℕ) {N : ℕ} (b lam : OrdPartition N)
    (τ : Equiv.Perm (Fin N)) :
    ∑ j : Fin N, ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) *
        ((((lam j : ℤ) - (b (τ j) : ℤ) : ℤ) : ℝ) - (q : ℝ) * (j.1 : ℝ)) =
      gammaWeight q b lam + ∑ j : Fin N, (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)) := by
  have hsum0 : ∑ j : Fin N, ((b (τ j) : ℝ) - (b j : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ (fun j : Fin N ↦ (b j : ℝ)), sub_self]
  have hdiff : ∀ j : Fin N,
      ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) *
          ((((lam j : ℤ) - (b (τ j) : ℤ) : ℤ) : ℝ) - (q : ℝ) * (j.1 : ℝ)) =
        ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((lam j : ℝ) - (rootPart q N b j : ℝ)) -
          ((N : ℝ) - 1 / 2) * ((b (τ j) : ℝ) - (b j : ℝ)) +
          (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)) := fun j ↦ by
    simp only [rootPart_apply, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]; ring
  simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0,
    mul_zero, sub_zero]; rfl

/-- Exponential norm bound for `wProd` at permuted root-shifted indices `k_j = λ_j - b_{τ(j)}` in
terms of `gammaWeight`. -/
theorem norm_wProd_shifted_coreVac_le_gammaWeight (q : ℕ) {N : ℕ} (b lam : OrdPartition N)
    (τ : Equiv.Perm (Fin N)) :
    ‖toFock (wProd q (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ)) coreVac)‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) *
        (gammaWeight q b lam + ∑ j : Fin N, (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)))) := by
  simpa only [gammaWeight_perm_shift_eq] using
    norm_wProd_coreVac_le q N (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ))

end WProdKeyEstimate

section PermSumRecursiveEstimate

/-- Prefix ordered partition obtained by restricting `b : OrdPartition (N + 1)` to `Fin N`. -/
def ordPartitionInit {N : ℕ} (b : OrdPartition (N + 1)) : OrdPartition N where
  toFun j := b j.castSucc
  monotone' _ _ hij := b.monotone (Fin.castSucc_le_castSucc_iff.mpr hij)

/-- Unfolding lemma for `ordPartitionInit`. -/
theorem ordPartitionInit_def {N : ℕ} (b : OrdPartition (N + 1)) :
    ordPartitionInit b = ⟨fun j ↦ b j.castSucc, fun _ _ hij ↦ b.monotone hij⟩ := by rfl

/-- Evaluation of `ordPartitionInit b` on `j : Fin N`. -/
@[simp] theorem ordPartitionInit_apply {N : ℕ} (b : OrdPartition (N + 1)) (j : Fin N) :
    ordPartitionInit b j = b j.castSucc := by rfl

private def lastEqFinset {N : ℕ} (b : OrdPartition (N + 1)) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k : Fin (N + 1) ↦ b k = b (Fin.last N)

private lemma lastEqFinset_pos {N : ℕ} (b : OrdPartition (N + 1)) : 1 ≤ (lastEqFinset b).card :=
  Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma occFact_succ_eq_card_mul_occFact_init {N : ℕ} (b : OrdPartition (N + 1)) :
    b.occFact = (lastEqFinset b).card * (ordPartitionInit b).occFact := by
  let M : ℕ := b (Fin.last N)
  have hbM (k : Fin (N + 1)) : b k ≤ M := b.monotone (Fin.le_last k)
  rw [b.occFact_eq_prod_of_le hbM, (ordPartitionInit b).occFact_eq_prod_of_le (fun j ↦ hbM _)]
  have hMmem : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
  rw [← Finset.mul_prod_erase (Finset.range (M + 1)) _ hMmem,
    ← Finset.mul_prod_erase (Finset.range (M + 1)) _ hMmem]
  have hocc_ne (j : ℕ) (hj : j ∈ (Finset.range (M + 1)).erase M) :
      b.occ j = (ordPartitionInit b).occ j := by
    have hjM : j ≠ M := (Finset.mem_erase.mp hj).1
    refine Finset.card_bij' (fun k hk ↦ ⟨k.1, by
      have hlt := k.isLt; have hlast : (Fin.last N).1 = N := rfl
      have hne : k ≠ Fin.last N := fun h ↦
        hjM ((Finset.mem_filter.mp hk).2.symm.trans (congrArg b h))
      have : k.1 ≠ N := fun h ↦ hne (Fin.ext (h.trans hlast.symm)); omega⟩) (fun i _ ↦ i.castSucc)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
  have hocc_last : (lastEqFinset b).card = (ordPartitionInit b).occ M + 1 := by
    have hsplit : (Finset.univ.filter fun k : Fin (N + 1) ↦ b k = M) =
        insert (Fin.last N) ((Finset.univ.filter fun i : Fin N ↦ ordPartitionInit b i = M).map
          Fin.castSuccEmb) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply, ordPartitionInit_apply]
      refine ⟨fun hk ↦ ?_, by rintro (rfl | ⟨i, hi, rfl⟩) <;> [rfl; exact hi]⟩
      by_cases hlast : k = Fin.last N
      · exact Or.inl hlast
      · refine Or.inr ⟨⟨k.1, by
          have := k.isLt; have hl : (Fin.last N).1 = N := rfl
          have : k.1 ≠ N := fun h ↦ hlast (Fin.ext (h.trans hl.symm)); omega⟩, hk, Fin.ext rfl⟩
    have hnot : Fin.last N ∉ (Finset.univ.filter fun i : Fin N ↦ ordPartitionInit b i = M).map
        Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_filter, Fin.castSuccEmb_apply, not_exists, not_and]
      intro i _ h; exact (Fin.castSucc_lt_last i).ne h
    change (Finset.univ.filter fun k : Fin (N + 1) ↦ b k = M).card =
      (Finset.univ.filter fun i : Fin N ↦ ordPartitionInit b i = M).card + 1
    rw [hsplit, Finset.card_insert_of_notMem hnot, Finset.card_map]
  rw [show b.occ M = (lastEqFinset b).card from rfl, hocc_last, Nat.factorial_succ, mul_assoc,
    ← hocc_last]
  exact congrArg (HMul.hMul (lastEqFinset b).card) (congrArg (HMul.hMul _)
    (Finset.prod_congr rfl fun j hj ↦ congrArg Nat.factorial (hocc_ne j hj)))

private def extendPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.lastCases (Fin.last N) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last N) (fun i ↦ (σ.symm i).castSucc)
  left_inv x := by induction x using Fin.lastCases with | last => simp | cast _ => simp
  right_inv x := by induction x using Fin.lastCases with | last => simp | cast _ => simp

@[simp] private lemma extendPerm_last {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    extendPerm σ (Fin.last N) = Fin.last N := by simp [extendPerm]

@[simp] private lemma extendPerm_castSucc {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    extendPerm σ i.castSucc = (σ i).castSucc := by simp [extendPerm]

private def restrictPerm {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (h : τ (Fin.last N) = Fin.last N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(τ i.castSucc).1, by
    have hlt := (τ i.castSucc).isLt; have hlast : (Fin.last N).1 = N := rfl
    have hne : τ i.castSucc ≠ Fin.last N := fun h' ↦
      (Fin.castSucc_lt_last i).ne (τ.injective (h'.trans h.symm))
    have : (τ i.castSucc).1 ≠ N := fun h' ↦ hne (Fin.ext (h'.trans hlast.symm)); omega⟩
  invFun i := ⟨(τ.symm i.castSucc).1, by
    have hlt := (τ.symm i.castSucc).isLt; have hlast : (Fin.last N).1 = N := rfl
    have hne : τ.symm i.castSucc ≠ Fin.last N := fun h' ↦
      (Fin.castSucc_lt_last i).ne (τ.symm.injective (h'.trans (τ.symm_apply_eq.mpr h.symm).symm))
    have : (τ.symm i.castSucc).1 ≠ N := fun h' ↦ hne (Fin.ext (h'.trans hlast.symm)); omega⟩
  left_inv i := Fin.ext (by simp [Fin.castSucc_mk])
  right_inv i := Fin.ext (by simp [Fin.castSucc_mk])

@[simp] private lemma restrictPerm_apply_castSucc {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (h : τ (Fin.last N) = Fin.last N) (i : Fin N) :
    (restrictPerm τ h i).castSucc = τ i.castSucc := Fin.ext rfl

private lemma extendPerm_restrictPerm {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (h : τ (Fin.last N) = Fin.last N) : extendPerm (restrictPerm τ h) = τ := by
  ext x; induction x using Fin.lastCases with | last => simp [h] | cast _ => simp

private def permSuccEquiv (N : ℕ) :
    Equiv.Perm (Fin (N + 1)) ≃ Fin (N + 1) × Equiv.Perm (Fin N) where
  toFun τ :=
    let k := τ.symm (Fin.last N)
    ⟨k, restrictPerm (τ * Equiv.swap (Fin.last N) k)
      (by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, k, Equiv.apply_symm_apply])⟩
  invFun p := extendPerm p.2 * Equiv.swap (Fin.last N) p.1
  left_inv τ := by
    dsimp only; rw [extendPerm_restrictPerm, mul_assoc, Equiv.swap_mul_self, mul_one]
  right_inv p := by
    rcases p with ⟨k, σ⟩; dsimp only
    have hk : (extendPerm σ * Equiv.swap (Fin.last N) k).symm (Fin.last N) = k := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, extendPerm_last]
    refine Prod.ext hk ?_
    have hmul : (extendPerm σ * Equiv.swap (Fin.last N) k) * Equiv.swap (Fin.last N)
        ((extendPerm σ * Equiv.swap (Fin.last N) k).symm (Fin.last N)) = extendPerm σ := by
      rw [hk, mul_assoc, Equiv.swap_mul_self, mul_one]
    ext i
    change ((extendPerm σ * Equiv.swap (Fin.last N) k * Equiv.swap (Fin.last N)
      ((extendPerm σ * Equiv.swap (Fin.last N) k).symm (Fin.last N))) i.castSucc).1 = (σ i).1
    rw [hmul, extendPerm_castSucc]; rfl

private lemma permSum_succ_eq {N : ℕ} (b : OrdPartition (N + 1)) (k : Fin (N + 1))
    (σ : Equiv.Perm (Fin N)) :
    ∑ j : Fin (N + 1),
        (j.1 : ℝ) * ((b ((extendPerm σ * Equiv.swap (Fin.last N) k) j) : ℝ) - (b j : ℝ)) =
      (∑ j : Fin N, (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ))) -
        ((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (extendPerm σ k) : ℝ)) := by
  let τ : Equiv.Perm (Fin (N + 1)) := extendPerm σ * Equiv.swap (Fin.last N) k
  let σ' : Equiv.Perm (Fin (N + 1)) := extendPerm σ
  have hσ'_sum : ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (σ' j) : ℝ) - (b j : ℝ)) =
      ∑ j : Fin N, (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ)) := by
    rw [Fin.sum_univ_castSucc]; simp [σ', extendPerm_last, ordPartitionInit_apply]
  rw [← hσ'_sum]
  by_cases hk : k = Fin.last N
  · subst hk; simp [σ']
  · have hsum_diff : ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)) -
        ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (σ' j) : ℝ) - (b j : ℝ)) =
        -((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (j : Fin (N + 1)) :
          (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)) - (j.1 : ℝ) * ((b (σ' j) : ℝ) - (b j : ℝ)) =
            (j.1 : ℝ) * ((b (τ j) : ℝ) - (b (σ' j) : ℝ)) := by ring
      simp_rw [hterm]
      have hout : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), j ∉ ({k, Fin.last N} : Finset _) →
          (j.1 : ℝ) * ((b (τ j) : ℝ) - (b (σ' j) : ℝ)) = 0 := fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [show τ j = σ' j by
          change (extendPerm σ * Equiv.swap (Fin.last N) k) j = extendPerm σ j
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.2 hj.1], sub_self, mul_zero]
      rw [← Finset.sum_subset (s₁ := ({k, Fin.last N} : Finset (Fin (N + 1))))
        (Finset.subset_univ _) hout, Finset.sum_pair hk]
      have hτk : τ k = Fin.last N := by
        change (extendPerm σ * Equiv.swap (Fin.last N) k) k = Fin.last N
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, extendPerm_last]
      have hτl : τ (Fin.last N) = σ' k := by
        change (extendPerm σ * Equiv.swap (Fin.last N) k) (Fin.last N) = extendPerm σ k
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      rw [hτk, hτl, extendPerm_last]; simp only [Fin.val_last]; ring
    linarith

private lemma sum_exp_shift_last_le {N : ℕ} (b : OrdPartition (N + 1)) (σ : Equiv.Perm (Fin N))
    {c : ℝ} (hc : 0 < c) :
    ∑ k : Fin (N + 1), Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) *
        ((b (Fin.last N) : ℝ) - (b (extendPerm σ k) : ℝ))) ≤
      ((lastEqFinset b).card : ℝ) / (1 - Real.exp (-c)) := by
  let σ' := extendPerm σ
  let A := Finset.univ.filter fun k : Fin (N + 1) ↦ b (σ' k) = b (Fin.last N)
  let B := Finset.univ.filter fun k : Fin (N + 1) ↦ b (σ' k) ≠ b (Fin.last N)
  have hsplit : (∑ k : Fin (N + 1),
      Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ)))) =
      (∑ k ∈ A, Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ)))) +
      ∑ k ∈ B, Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (N + 1) ↦ b (σ' k) = b (Fin.last N)) _).symm
  have hAcard : A.card = (lastEqFinset b).card := Finset.card_bij (fun k _ ↦ σ' k)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ σ'.injective h)
    (fun y hy ↦ ⟨σ'.symm y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, σ'.apply_symm_apply y⟩)
  have hA : ∑ k ∈ A, Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) *
      ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ))) = ((lastEqFinset b).card : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, sub_self, mul_zero,
      Real.exp_zero], Finset.sum_const, nsmul_eq_mul, mul_one, hAcard]
  have hB : ∑ k ∈ B, Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) *
      ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ))) ≤ Real.exp (-c) / (1 - Real.exp (-c)) := by
    have hBterm (k : Fin (N + 1)) (hk : k ∈ B) :
        Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) * ((b (Fin.last N) : ℝ) - (b (σ' k) : ℝ))) ≤
          Real.exp (-c * ((N : ℝ) - (k.1 : ℝ))) := by
      have hne := (Finset.mem_filter.mp hk).2
      have hle := b.monotone (Fin.le_last (σ' k))
      have hdiff1 : (1 : ℝ) ≤ (b (Fin.last N) : ℝ) - (b (σ' k) : ℝ) := by
        exact_mod_cast show (1 : ℤ) ≤ (b (Fin.last N) : ℤ) - (b (σ' k) : ℤ) by omega
      have hNk : (0 : ℝ) ≤ (N : ℝ) - (k.1 : ℝ) := by
        have := k.isLt; exact_mod_cast show (0 : ℤ) ≤ (N : ℤ) - (k.1 : ℤ) by omega
      have hpos : 0 ≤ c * ((N : ℝ) - (k.1 : ℝ)) := mul_nonneg hc.le hNk
      rw [Real.exp_le_exp]; nlinarith
    have hBsub : B ⊆ (Finset.univ : Finset (Fin (N + 1))).erase (Fin.last N) := fun k hk ↦
      Finset.mem_erase.mpr ⟨by rintro rfl; exact (Finset.mem_filter.mp hk).2 (by simp [σ']),
        Finset.mem_univ _⟩
    have hreidx : ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase (Fin.last N),
          Real.exp (-c * ((N : ℝ) - (k.1 : ℝ))) =
          ∑ d ∈ Finset.range N, Real.exp (-c) ^ (d + 1) := by
      refine Finset.sum_bij' (fun k _ ↦ N - 1 - k.1)
        (fun d hd ↦ ⟨N - 1 - d, by rw [Finset.mem_range] at hd; omega⟩)
        (fun k hk ↦ Finset.mem_range.mpr (by
          have hk' := (Finset.mem_erase.mp hk).1; have hlt := k.isLt
          have hne : k.1 ≠ N := fun h ↦ hk' (Fin.ext (by simp [h])); omega))
        (fun d hd ↦ Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by
          rw [Finset.mem_range] at hd; simp only [Fin.val_last]; omega), Finset.mem_univ _⟩)
        (fun k hk ↦ Fin.ext (by
          have hk' := (Finset.mem_erase.mp hk).1; have hlt := k.isLt
          have hne : k.1 ≠ N := fun h ↦ hk' (Fin.ext (by simp [h])); dsimp only; omega))
        (fun d hd ↦ by rw [Finset.mem_range] at hd; dsimp only; omega) (fun k hk ↦ ?_)
      have hk' := (Finset.mem_erase.mp hk).1; have hlt := k.isLt
      have hne : k.1 ≠ N := fun h ↦ hk' (Fin.ext (by simp [h]))
      have hnat : ((N - 1 - k.1 : ℕ) : ℝ) + 1 = (N : ℝ) - (k.1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, hnat, mul_comm, mul_neg]
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    have hsum_geom : Summable (fun d : ℕ ↦ Real.exp (-c) ^ (d + 1)) := by
      simpa only [pow_succ'] using
        ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt1).summable).mul_left (Real.exp (-c))
    have hgeom : ∑ d ∈ Finset.range N, Real.exp (-c) ^ (d + 1) ≤
        Real.exp (-c) / (1 - Real.exp (-c)) := by
      refine (hsum_geom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq ?_
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1, div_eq_mul_inv]
    exact ((Finset.sum_le_sum hBterm).trans (Finset.sum_le_sum_of_subset_of_nonneg hBsub
      fun _ _ _ ↦ (Real.exp_pos _).le)).trans (hreidx ▸ hgeom)
  have h1c : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hcard1 : (1 : ℝ) ≤ ((lastEqFinset b).card : ℝ) := by exact_mod_cast lastEqFinset_pos b
  have hrhs_ge : (lastEqFinset b).card + Real.exp (-c) / (1 - Real.exp (-c)) ≤
      ((lastEqFinset b).card : ℝ) / (1 - Real.exp (-c)) := by
    have hmul : Real.exp (-c) / (1 - Real.exp (-c)) ≤
        ((lastEqFinset b).card : ℝ) * (Real.exp (-c) / (1 - Real.exp (-c))) :=
      le_mul_of_one_le_left (div_nonneg (Real.exp_pos _).le h1c.le) hcard1
    have hid : ((lastEqFinset b).card : ℝ) +
        ((lastEqFinset b).card : ℝ) * (Real.exp (-c) / (1 - Real.exp (-c))) =
        ((lastEqFinset b).card : ℝ) / (1 - Real.exp (-c)) := by field_simp [h1c.ne']; ring
    linarith
  exact ((hsplit ▸ add_le_add_right hB _).trans_eq (by rw [hA])).trans hrhs_ge

/-- Recursive step reducing the normalized exponential permutation sum on `Fin (N + 1)` to `Fin N`
with factor `(1 - e^{-(4q+1)})⁻¹`. -/
theorem permSum_exp_recursive_step (q N : ℕ) (b : OrdPartition (N + 1)) :
    (1 / (b.occFact : ℝ)) * ∑ τ : Equiv.Perm (Fin (N + 1)), Real.exp ((4 * (q : ℝ) + 1) *
        ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ))) ≤
      (1 / (1 - Real.exp (-(4 * (q : ℝ) + 1)))) *
        ((1 / ((ordPartitionInit b).occFact : ℝ)) *
          ∑ σ : Equiv.Perm (Fin N),
            Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin N,
              (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ)))) := by
  set c : ℝ := 4 * (q : ℝ) + 1
  have hc : 0 < c := by positivity
  have hrew : ∑ τ : Equiv.Perm (Fin (N + 1)),
      Real.exp (c * ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ))) =
      ∑ σ : Equiv.Perm (Fin N),
        Real.exp (c * ∑ j : Fin N,
          (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ))) *
          ∑ k : Fin (N + 1), Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) *
            ((b (Fin.last N) : ℝ) - (b (extendPerm σ k) : ℝ))) := by
    rw [Fintype.sum_equiv (permSuccEquiv N) _
      (fun p ↦ Real.exp (c * ∑ j : Fin (N + 1),
        (j.1 : ℝ) * ((b ((extendPerm p.2 * Equiv.swap (Fin.last N) p.1) j) : ℝ) - (b j : ℝ))))
      (fun τ ↦ congrArg (fun τ' : Equiv.Perm (Fin (N + 1)) ↦
        Real.exp (c * ∑ j : Fin (N + 1), (j.1 : ℝ) * ((b (τ' j) : ℝ) - (b j : ℝ))))
        ((permSuccEquiv N).left_inv τ).symm)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permSum_succ_eq b k σ, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  have hsum_le : ∑ σ : Equiv.Perm (Fin N),
        Real.exp (c * ∑ j : Fin N,
          (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ))) *
          ∑ k : Fin (N + 1), Real.exp (-c * ((N : ℝ) - (k.1 : ℝ)) *
            ((b (Fin.last N) : ℝ) - (b (extendPerm σ k) : ℝ))) ≤
      (((lastEqFinset b).card : ℝ) / (1 - Real.exp (-c))) *
        ∑ σ : Equiv.Perm (Fin N), Real.exp (c * ∑ j : Fin N,
          (j.1 : ℝ) * ((ordPartitionInit b (σ j) : ℝ) - (ordPartitionInit b j : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [mul_comm (((lastEqFinset b).card : ℝ) / (1 - Real.exp (-c))) _]
    exact mul_le_mul_of_nonneg_left (sum_exp_shift_last_le b σ hc) (Real.exp_pos _).le
  have hocc :
      (b.occFact : ℝ) = ((lastEqFinset b).card : ℝ) * ((ordPartitionInit b).occFact : ℝ) := by
    exact_mod_cast occFact_succ_eq_card_mul_occFact_init b
  have hcard_ne : ((lastEqFinset b).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := lastEqFinset_pos b; omega)
  refine (mul_le_mul_of_nonneg_left (hrew ▸ hsum_le)
    (by positivity : 0 ≤ 1 / (b.occFact : ℝ))).trans_eq ?_
  rw [hocc]; field_simp [hcard_ne]

/-- Closed-form inductive bound for the normalized exponential permutation sum (`N ≥ 1`). -/
theorem permSum_exp_le (q : ℕ) :
    ∀ {N : ℕ}, 1 ≤ N → ∀ (b : OrdPartition N),
      (1 / (b.occFact : ℝ)) *
          ∑ τ : Equiv.Perm (Fin N),
            Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin N, (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ))) ≤
        1 / (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (N - 1)
  | 0, hN, _ => by omega
  | 1, _, b => by
    have hocc1 : b.occFact = 1 := by
      rw [b.occFact_eq_prod_of_le (M := b 0) fun j ↦ by rw [Fin.eq_zero j]]
      refine Finset.prod_eq_one fun m _ ↦ ?_
      have hcard : b.occ m ≤ 1 := Finset.card_le_one.mpr fun i _ j _ ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h <;> simp [h]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext τ; simp [Subsingleton.elim τ 1]
    rw [hocc1, hperm]; simp
  | N + 2, _, b => by
    have hrec := permSum_exp_recursive_step q (N + 1) b
    have hih := permSum_exp_le q (Nat.succ_pos N) (ordPartitionInit b)
    have hden : 0 < 1 - Real.exp (-(4 * (q : ℝ) + 1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    refine hrec.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq ?_)
    rw [show N + 2 - 1 = N + 1 by omega, show N + 1 - 1 = N by omega,
      div_mul_div_comm, one_mul, ← pow_succ']

/-- Normalized permutation-sum bound for shifted `wProd` vacuum matrix elements (`1 ≤ N`):
`(1 / M(b)!) ∑_{τ ∈ S_N} |⟨0 | W(λ - b_τ) | 0⟩| ≤ exp((4q + 1) Γ_b(λ)) / (1 - e^{-(4q+1)})^{N-1}`.
-/
theorem inv_occFact_sum_perm_inner_wProd_le (q : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (b lam : OrdPartition N) :
    (1 / (b.occFact : ℝ)) *
        ∑ τ : Equiv.Perm (Fin N),
          ‖⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ)) coreVac)⟫_ℂ‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * gammaWeight q b lam) /
        (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (N - 1) := by
  have hterm (τ : Equiv.Perm (Fin N)) :
      ‖⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ)) coreVac)⟫_ℂ‖ ≤
        Real.exp ((4 * (q : ℝ) + 1) * gammaWeight q b lam) * Real.exp ((4 * (q : ℝ) + 1) *
          ∑ j : Fin N, (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ))) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_fockVac, one_mul]
    refine (norm_wProd_shifted_coreVac_le_gammaWeight q b lam τ).trans_eq ?_
    rw [mul_add, Real.exp_add]
  have hsum : (1 / (b.occFact : ℝ)) *
      ∑ τ : Equiv.Perm (Fin N),
        ‖⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ)) coreVac)⟫_ℂ‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * gammaWeight q b lam) *
        ((1 / (b.occFact : ℝ)) *
          ∑ τ : Equiv.Perm (Fin N),
            Real.exp ((4 * (q : ℝ) + 1) * ∑ j : Fin N,
              (j.1 : ℝ) * ((b (τ j) : ℝ) - (b j : ℝ)))) :=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun τ _ ↦ hterm τ).trans_eq
      (Eq.symm (Finset.mul_sum _ _ _))) (by positivity)).trans_eq (by ring)
  exact hsum.trans ((mul_le_mul_of_nonneg_left (permSum_exp_le q hN b)
    (Real.exp_pos _).le).trans_eq (mul_one_div _ _))

end PermSumRecursiveEstimate

end

end Papers.arxiv_2601_12165
