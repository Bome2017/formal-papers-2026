module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2609_06023.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Group-Additive Diameter vs. Elementary Lie-Additive Diameter

This module formalizes Section 2.2 (exponential power-series remainder) and Section 4
(`\label{thm:rightineq}` and Remark 4.2) of Ernesto Ingrosso, "A Note on Additive Diameter"
(`arXiv:2609.06023v1`), proving that for every finite-dimensional representation
$\rho : G \to \mathrm{GL}(V)$ of a complex algebraic group $G$ with Lie algebra
$\mathfrak{g} = \mathrm{Lie}(G)$ and exponential map $\exp_G : \mathfrak{g} \to G$,
and every subspace $U \le V$,
$$
  \mathrm{diam}^{G}_{+}(V, U) \le \mathrm{diam}^{\mathfrak{g}}_{+}(V, U).
$$

## Main declarations

* `expRemainderOp`, `exp_sub_one_eq_add_sq_smul_expRemainderOp`, `rho_exp_sub_id_apply_eq`,
  `expShiftVec`, `smul_expShiftVec_eq`, `expShiftVec_zero`, `continuousAt_expShiftVec_zero`:
  quadratic exponential remainder $R_X(t) = \sum_{m \ge 2} \frac{t^{m-2}}{m!} X^m$ and shifted
  exponential series $\tilde{w}_X(t, v) = \sum_{m \ge 0} \frac{t^m}{(m+1)!} X^{m+1} v$.
* `groupAddDiam_le_lieAddDiam`: proof of `\label{thm:rightineq}`
  (`diam^G_+(V, U) ≤ diam^{𝔤}_+(V, U)`) for any finite-dimensional complex representation with
  exponential compatibility $\rho(\exp_G(tx)) = \exp(t\,d\rho(x))$.
* `gl_groupAddDiam_le_lieAddDiam`: concrete instantiation of `\label{thm:rightineq}` for
  $\mathrm{GL}(V)$ acting on a finite-dimensional complex normed space $V$.
* `reducible_torus_groupAddDiam_le_lieAddDiam`: Remark 4.2 witness applying `\label{thm:rightineq}`
  to a reducible two-dimensional complex representation.

## Source correspondence

* Section 2.2: `expRemainderOp`, `exp_sub_one_eq_add_sq_smul_expRemainderOp`,
  `rho_exp_sub_id_apply_eq`, `expShiftVec`, `smul_expShiftVec_eq`, `expShiftVec_zero`,
  `continuousAt_expShiftVec_zero`.
* Section 4, `\label{thm:rightineq}` & Remark 4.2: `groupAddDiam_le_lieAddDiam`,
  `gl_groupAddDiam_le_lieAddDiam`, `reducible_torus_groupAddDiam_le_lieAddDiam`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open Filter NormedSpace Topology

attribute [local instance 100] LieRing.ofAssociativeRing

section ExponentialRemainder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private lemma norm_pow_succ_apply_le (X : V →L[ℂ] V) (v : V) :
    ∀ m : ℕ, ‖(X ^ (m + 1)) v‖ ≤ ‖X‖ ^ m * (‖X‖ * ‖v‖)
  | 0 => by
    simp only [zero_add, pow_one, pow_zero, one_mul]
    exact X.le_opNorm v
  | m + 1 => by
    have hmul : (X ^ (m + 2)) v = X ((X ^ (m + 1)) v) := by
      rw [pow_succ']
      rfl
    rw [hmul]
    calc
      ‖X ((X ^ (m + 1)) v)‖ ≤ ‖X‖ * ‖(X ^ (m + 1)) v‖ := X.le_opNorm _
      _ ≤ ‖X‖ * (‖X‖ ^ m * (‖X‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (norm_pow_succ_apply_le X v m) (norm_nonneg X)
      _ = ‖X‖ ^ (m + 1) * (‖X‖ * ‖v‖) := by
        rw [pow_succ']
        ring

omit [CompleteSpace V] in
private lemma norm_pow_add_two_le (X : V →L[ℂ] V) :
    ∀ m : ℕ, ‖X ^ (m + 2)‖ ≤ ‖X‖ ^ m * ‖X‖ ^ 2
  | 0 => by
    simp only [zero_add, pow_zero, one_mul, sq]
    exact X.opNorm_comp_le X
  | m + 1 => by
    have hmul : X ^ (m + 3) = X * X ^ (m + 2) := pow_succ' X (m + 2)
    rw [hmul]
    calc
      ‖X * X ^ (m + 2)‖ ≤ ‖X‖ * ‖X ^ (m + 2)‖ := X.opNorm_comp_le _
      _ ≤ ‖X‖ * (‖X‖ ^ m * ‖X‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_pow_add_two_le X m) (norm_nonneg X)
      _ = ‖X‖ ^ (m + 1) * ‖X‖ ^ 2 := by
        rw [pow_succ']
        ring

omit [CompleteSpace V] in
private lemma norm_expShiftTerm_le (X : V →L[ℂ] V) (v : V) (t : ℂ) (m : ℕ) :
    ‖(((m + 1).factorial : ℂ)⁻¹ * t ^ m) • (X ^ (m + 1)) v‖ ≤
      ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖) := by
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hinv_le : (((m + 1).factorial : ℝ))⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
    inv_anti₀ hfac_pos hfac_le
  have hpow_le : ‖(X ^ (m + 1)) v‖ ≤ ‖X‖ ^ m * (‖X‖ * ‖v‖) :=
    norm_pow_succ_apply_le X v m
  have hcoeff_nonneg : 0 ≤ (((m + 1).factorial : ℝ))⁻¹ * ‖t‖ ^ m := by positivity
  calc
    (((m + 1).factorial : ℝ))⁻¹ * ‖t‖ ^ m * ‖(X ^ (m + 1)) v‖
        ≤ (((m + 1).factorial : ℝ))⁻¹ * ‖t‖ ^ m * (‖X‖ ^ m * (‖X‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
    _ ≤ (m.factorial : ℝ)⁻¹ * ‖t‖ ^ m * (‖X‖ ^ m * (‖X‖ * ‖v‖)) := by
          gcongr
    _ = ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖) := by
          rw [mul_pow, div_eq_inv_mul]
          ring

private lemma summable_expShiftTerm (X : V →L[ℂ] V) (v : V) (t : ℂ) :
    Summable fun m : ℕ ↦ (((m + 1).factorial : ℂ)⁻¹ * t ^ m) • (X ^ (m + 1)) v := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦
    ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖)) ?_ (norm_expShiftTerm_le X v t)
  exact (Real.summable_pow_div_factorial (‖t‖ * ‖X‖)).mul_right (‖X‖ * ‖v‖)

private lemma summable_expRemainderTerm (X : V →L[ℂ] V) (t : ℂ) :
    Summable fun m : ℕ ↦ (((m + 2).factorial : ℂ)⁻¹ * t ^ m) • X ^ (m + 2) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦
    ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * ‖X‖ ^ 2) ?_ ?_
  · exact (Real.summable_pow_div_factorial (‖t‖ * ‖X‖)).mul_right (‖X‖ ^ 2)
  · intro m
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac_le : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hinv_le : (((m + 2).factorial : ℝ))⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos hfac_le
    have hpow_le := norm_pow_add_two_le X m
    have hcoeff_nonneg : 0 ≤ (((m + 2).factorial : ℝ))⁻¹ * ‖t‖ ^ m := by positivity
    calc
      (((m + 2).factorial : ℝ))⁻¹ * ‖t‖ ^ m * ‖X ^ (m + 2)‖
          ≤ (((m + 2).factorial : ℝ))⁻¹ * ‖t‖ ^ m * (‖X‖ ^ m * ‖X‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
      _ ≤ (m.factorial : ℝ)⁻¹ * ‖t‖ ^ m * (‖X‖ ^ m * ‖X‖ ^ 2) := by
            gcongr
      _ = ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * ‖X‖ ^ 2 := by
            rw [mul_pow, div_eq_inv_mul]
            ring

/-- The quadratic exponential remainder operator
`R_X(t) = ∑_{m ≥ 0} (t^m / (m + 2)!) • X^{m + 2}` on `V →L[ℂ] V`. -/
noncomputable def expRemainderOp (X : V →L[ℂ] V) (t : ℂ) : V →L[ℂ] V :=
  ∑' m : ℕ, (((m + 2).factorial : ℂ)⁻¹ * t ^ m) • X ^ (m + 2)

/-- Section 2.2 operator power-series expansion:
`exp(t • X) - 1 = t • X + t ^ 2 • R_X(t)`. -/
theorem exp_sub_one_eq_add_sq_smul_expRemainderOp (X : V →L[ℂ] V) (t : ℂ) :
    NormedSpace.exp (t • X) - 1 = t • X + (t ^ 2) • expRemainderOp X t := by
  have hexp_hasSum :
      HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (t • X) ^ n) (NormedSpace.exp (t • X)) :=
    expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) (t • X)
      ((expSeries_radius_eq_top ℂ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)
  have hs0 := hexp_hasSum.summable
  have hs1 : Summable (fun m : ℕ ↦ ((m + 1).factorial : ℂ)⁻¹ • (t • X) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hexp_split :
      NormedSpace.exp (t • X) =
        1 + (t • X + ∑' m : ℕ, ((m + 2).factorial : ℂ)⁻¹ • (t • X) ^ (m + 2)) := by
    rw [← hexp_hasSum.tsum_eq, hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp
  rw [hexp_split, add_sub_cancel_left]
  congr 1
  rw [expRemainderOp, ← (summable_expRemainderTerm X t).tsum_const_smul]
  refine tsum_congr fun m ↦ ?_
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  ring

/-- The shifted exponential vector series
`wtilde_X(t, v) = ∑_{m ≥ 0} (t^m / (m + 1)!) • X^{m + 1} v`, satisfying
`t • wtilde_X(t, v) = (exp(tX) - 1) v`. -/
noncomputable def expShiftVec (X : V →L[ℂ] V) (v : V) (t : ℂ) : V :=
  ∑' m : ℕ, (((m + 1).factorial : ℂ)⁻¹ * t ^ m) • (X ^ (m + 1)) v

/-- For all `t : ℂ`, `t • expShiftVec X v t = (NormedSpace.exp (t • X) - 1) v`. -/
theorem smul_expShiftVec_eq (X : V →L[ℂ] V) (v : V) (t : ℂ) :
    t • expShiftVec X v t = (NormedSpace.exp (t • X) - 1) v := by
  have hexp_hasSum :
      HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (t • X) ^ n) (NormedSpace.exp (t • X)) :=
    expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) (t • X)
      ((expSeries_radius_eq_top ℂ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)
  have hexp_ev :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (t • X) ^ n) v) (NormedSpace.exp (t • X) v) :=
    hexp_hasSum.map (ContinuousLinearMap.apply ℂ V v) (ContinuousLinearMap.continuous _)
  have hexp_split :
      NormedSpace.exp (t • X) v =
        v + ∑' m : ℕ, (((m + 1).factorial : ℂ)⁻¹ • (t • X) ^ (m + 1)) v := by
    rw [← hexp_ev.tsum_eq, hexp_ev.summable.tsum_eq_zero_add]
    simp
  rw [sub_apply, one_apply_eq_self, hexp_split, add_sub_cancel_left]
  rw [expShiftVec, ← (summable_expShiftTerm X v t).tsum_const_smul]
  refine tsum_congr fun m ↦ ?_
  rw [smul_smul, smul_apply, smul_pow, smul_apply, smul_smul, pow_succ]
  ring_nf

/-- At `t = 0`, `expShiftVec X v 0 = X v`. -/
@[simp]
theorem expShiftVec_zero (X : V →L[ℂ] V) (v : V) :
    expShiftVec X v 0 = X v := by
  rw [expShiftVec, (summable_expShiftTerm X v 0).tsum_eq_zero_add]
  have hrest :
      (∑' m : ℕ, (((m + 1 + 1).factorial : ℂ)⁻¹ * (0 : ℂ) ^ (m + 1)) • (X ^ (m + 1 + 1)) v) =
        0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hrest, add_zero]
  simp

/-- The map `t ↦ expShiftVec X v t` is continuous at `0 : ℂ`. -/
theorem continuousAt_expShiftVec_zero (X : V →L[ℂ] V) (v : V) :
    ContinuousAt (expShiftVec X v) 0 := by
  have hcontOn : ContinuousOn (expShiftVec X v) (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum
      (u := fun m : ℕ ↦ (‖X‖ ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖))
      (fun m ↦ Continuous.continuousOn (by fun_prop))
      ((Real.summable_pow_div_factorial ‖X‖).mul_right (‖X‖ * ‖v‖)) ?_
    intro m t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    have hle := norm_expShiftTerm_le X v t m
    have hmul : (‖t‖ * ‖X‖) ^ m ≤ ‖X‖ ^ m := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg X) m) (pow_le_one₀ (norm_nonneg t) ht)
    have hdiv :
        ((‖t‖ * ‖X‖) ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖) ≤
          (‖X‖ ^ m / (m.factorial : ℝ)) * (‖X‖ * ‖v‖) := by
      gcongr
    exact hle.trans hdiv
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)

end ExponentialRemainder

section MainTheorem

variable {G : Type*} [Group G]
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Section 2.2 vector remainder identity `(ρ(exp_G(tx)) - I) v = t dρ(x) v + t^2 z_{x, v}(t)`
with `z_{x, v}(t) = R_{dρ(x)}(t) v`. -/
theorem rho_exp_sub_id_apply_eq
    (ρ : Representation ℂ G V) (dρ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (expG : 𝔤 → G)
    (hexp : ∀ (x : 𝔤) (t : ℂ),
      ρ (expG (t • x)) =
        (NormedSpace.exp (t • LinearMap.toContinuousLinearMap (dρ x))).toLinearMap)
    (x : 𝔤) (v : V) (t : ℂ) :
    let X : V →L[ℂ] V := LinearMap.toContinuousLinearMap (dρ x)
    ρ (expG (t • x)) v - v = t • (dρ x) v + (t ^ 2) • expRemainderOp X t v := by
  intro X
  have hop := exp_sub_one_eq_add_sq_smul_expRemainderOp X t
  have hev := DFunLike.congr_fun hop v
  have h1 := DFunLike.congr_fun (hexp x t) v
  rw [h1]
  simpa [X, sub_apply, smul_apply] using hev

private lemma continuousAt_finset_sum_complex {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) {x₀ : ℂ} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun t ↦ ∑ a ∈ s, f a t) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) x₀)
  | insert a s ha ih =>
    have hfa : ContinuousAt (f a) x₀ := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousAt (fun t ↦ ∑ b ∈ s, f b t) x₀ :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t
      exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

private lemma continuousAt_finset_prod_complex {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) {x₀ : ℂ} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun t ↦ ∏ a ∈ s, f a t) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (1 : ℂ)) x₀)
  | insert a s ha ih =>
    have hfa : ContinuousAt (f a) x₀ := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousAt (fun t ↦ ∏ b ∈ s, f b t) x₀ :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun t ↦ ∏ b ∈ insert a s, f b t) = fun t ↦ f a t * ∏ b ∈ s, f b t := by
      ext t
      exact Finset.prod_insert ha
    rw [hfun]
    exact hfa.mul hfs

private theorem groupAddDiam_le_of_basis_in_exp_span
    (ρ : Representation ℂ G V) (dρ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (expG : 𝔤 → G)
    (hexp : ∀ (x : 𝔤) (t : ℂ),
      ρ (expG (t • x)) =
        (NormedSpace.exp (t • LinearMap.toContinuousLinearMap (dρ x))).toLinearMap)
    (U : Submodule ℂ V) {d : ℕ} (x : Fin d → 𝔤)
    {r : ℕ} (bU : Module.Basis (Fin r) ℂ U)
    {ι : Type*} [Finite ι] (e : Module.Basis ι ℂ V)
    (hmem_t₀ : ∀ a : ι,
      e a ∈ (Set.range fun k : Fin r ↦ (bU k : V)) ∪
        ⋃ i : Fin d, (fun u : U ↦ (dρ (x i)) u.1) '' Set.univ) :
    groupAddDiam ρ U ≤ (d + 1 : ℕ) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  let s₀ : Set V := Set.range fun k : Fin r ↦ (bU k : V)
  have hnot_s₀ : ∀ a : ι, e a ∉ s₀ → ∃ i : Fin d, ∃ u : U, (dρ (x i)) u.1 = e a := by
    intro a ha
    rcases hmem_t₀ a with h1 | h2
    · exact absurd h1 ha
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h2
      rcases hi with ⟨u, _, heq⟩
      exact ⟨i, u, heq⟩
  choose idx vec hvec using hnot_s₀
  let X (i : Fin d) : V →L[ℂ] V := LinearMap.toContinuousLinearMap (dρ (x i))
  let wtilde (a : ι) (t : ℂ) : V :=
    if h : e a ∈ s₀ then e a else expShiftVec (X (idx a h)) (vec a h).1 t
  let w (a : ι) (t : ℂ) : V :=
    if h : e a ∈ s₀ then e a
    else (NormedSpace.exp (t • X (idx a h)) - 1) (vec a h).1
  let Mtilde (t : ℂ) : Matrix ι ι ℂ := fun b a ↦ e.repr (wtilde a t) b
  let M (t : ℂ) : Matrix ι ι ℂ := fun b a ↦ e.repr (w a t) b
  have hM_col : ∀ (t : ℂ) (b a : ι),
      M t b a = (if e a ∈ s₀ then (1 : ℂ) else t) * Mtilde t b a := by
    intro t b a
    dsimp only [M, Mtilde, w, wtilde]
    split_ifs with h
    · simp
    · rw [← smul_expShiftVec_eq (X (idx a h)) (vec a h).1 t, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
  have hM_det : ∀ t : ℂ,
      (M t).det = (∏ a : ι, if e a ∈ s₀ then (1 : ℂ) else t) * (Mtilde t).det := by
    intro t
    have hmat : M t =
        Mtilde t * Matrix.diagonal (fun a : ι ↦ if e a ∈ s₀ then (1 : ℂ) else t) := by
      ext b a
      rw [Matrix.mul_diagonal, hM_col t b a, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  have hMtilde_zero : Mtilde 0 = 1 := by
    ext b a
    have hw0 : wtilde a 0 = e a := by
      dsimp only [wtilde]
      split_ifs with h
      · rfl
      · rw [expShiftVec_zero]
        exact hvec a h
    simp [Mtilde, hw0, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hMtilde_cont : ContinuousAt (fun t : ℂ ↦ (Mtilde t).det) 0 := by
    have hentry : ∀ b a : ι, ContinuousAt (fun t : ℂ ↦ Mtilde t b a) 0 := by
      intro b a
      have hwcont : ContinuousAt (wtilde a) 0 := by
        dsimp only [wtilde]
        split_ifs with h
        · exact continuousAt_const
        · exact continuousAt_expShiftVec_zero (X (idx a h)) (vec a h).1
      have hcoord : Continuous fun v : V ↦ e.repr v b :=
        (Finsupp.lapply b).comp e.repr.toLinearMap |>.continuous_of_finiteDimensional
      exact hcoord.continuousAt.comp hwcont
    have hdet_eq : (fun t : ℂ ↦ (Mtilde t).det) =
        fun t : ℂ ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ a : ι, Mtilde t (σ a) a := by
      ext t
      rw [Matrix.det_apply]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    refine continuousAt_finset_sum_complex Finset.univ
      (fun σ t ↦ (Equiv.Perm.sign σ : ℂ) * ∏ a : ι, Mtilde t (σ a) a) fun σ _ ↦
      continuousAt_const.mul
        (continuousAt_finset_prod_complex Finset.univ (fun a t ↦ Mtilde t (σ a) a)
          fun a _ ↦ hentry (σ a) a)
  have hdet0 : (Mtilde 0).det = 1 := by simp [hMtilde_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), (Mtilde t).det ≠ 0 := by
    refine hMtilde_cont.eventually_ne ?_
    simp [hdet0]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℂ := ((δ / 2 : ℝ) : ℂ)
  have ht_ne : t ≠ 0 := by
    dsimp [t]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have ht_det : (Mtilde t).det ≠ 0 := by
    apply hδ_ball
    rw [dist_zero_right]
    dsimp [t]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hprod_ne : (∏ a : ι, if e a ∈ s₀ then (1 : ℂ) else t) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a _
    split_ifs
    · exact one_ne_zero
    · exact ht_ne
  have hMt_det : (M t).det ≠ 0 := by
    rw [hM_det]
    exact mul_ne_zero hprod_ne ht_det
  have hw_li : LinearIndependent ℂ (fun a : ι ↦ w a t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a₀
    let C : Matrix ι Unit ℂ := fun a _ ↦ c a
    have hmul0 : M t * C = 0 := by
      ext b _
      let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
      have hcoord : lb (∑ a : ι, c a • w a t) = 0 := by
        rw [hc, map_zero]
      rw [map_sum] at hcoord
      simp only [lb, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        map_smul, smul_eq_mul] at hcoord
      rw [Matrix.mul_apply]
      simpa [M, C, mul_comm] using hcoord
    have hadj : ((M t).adjugate * M t) * C = 0 := by
      rw [Matrix.mul_assoc, hmul0, Matrix.mul_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
    have hca : (M t).det * c a₀ = 0 := congrFun (congrFun hadj a₀) ()
    exact (mul_eq_zero.mp hca).resolve_left hMt_det
  have hw_span : Submodule.span ℂ (Set.range fun a : ι ↦ w a t) = ⊤ := by
    rcases isEmpty_or_nonempty ι with h_emp | h_ne
    · have htop_eq : (⊤ : Submodule ℂ V) = Submodule.span ℂ (Set.range e) := e.span_eq.symm
      have hrng_e : Set.range e = (∅ : Set V) := by
        ext z
        simp
      have hrng_w : Set.range (fun a : ι ↦ w a t) = (∅ : Set V) := by
        ext z
        simp
      rw [hrng_w]
      rw [hrng_e] at htop_eq
      exact htop_eq.symm
    · exact hw_li.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis e).symm
  let g : Fin (d + 1) → G := Fin.cases 1 fun i ↦ expG (t • x i)
  have hw_mem : ∀ a : ι, w a t ∈ ⨆ j : Fin (d + 1), groupTranslate ρ U (g j) := by
    intro a
    dsimp only [w]
    split_ifs with h
    · rcases h with ⟨k, hk⟩
      rw [← hk]
      have h0 : (bU k : V) ∈ groupTranslate ρ U (g 0) := by
        simp [g, groupTranslate_def]
      exact Submodule.mem_iSup_of_mem 0 h0
    · let i : Fin d := idx a h
      let u : U := vec a h
      have hexp_eq :
          (NormedSpace.exp (t • X i) - 1) u.1 = ρ (expG (t • x i)) u.1 - u.1 := by
        have h1 := DFunLike.congr_fun (hexp (x i) t) u.1
        rw [sub_apply, one_apply_eq_self]
        exact congrArg (fun z ↦ z - u.1) h1.symm
      rw [hexp_eq]
      have h1 : ρ (expG (t • x i)) u.1 ∈ groupTranslate ρ U (g i.succ) := by
        simp only [g, Fin.cases_succ, groupTranslate_def]
        exact Submodule.mem_map_of_mem u.2
      have h2 : u.1 ∈ groupTranslate ρ U (g 0) := by
        simp [g, groupTranslate_def]
      exact Submodule.sub_mem _
        (Submodule.mem_iSup_of_mem i.succ h1) (Submodule.mem_iSup_of_mem 0 h2)
  have htop_le : (⊤ : Submodule ℂ V) ≤ ⨆ j : Fin (d + 1), groupTranslate ρ U (g j) := by
    rw [← hw_span, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hw_mem a
  exact groupAddDiam_le_of_iSup_eq_top (by omega) (top_le_iff.mp htop_le)

/-- **Theorem 4.1**: For every finite-dimensional complex representation
`ρ : G → GL(V)` with differentiated Lie algebra representation `dρ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V` and
exponential map `expG : 𝔤 → G` satisfying `ρ (expG (t • x)) = exp (t • dρ x)` for all `x ∈ 𝔤`
and `t ∈ ℂ`, every subspace `U ≤ V` satisfies
`diam^G_+(V, U) ≤ diam^{𝔤}_+(V, U)`. -/
theorem groupAddDiam_le_lieAddDiam
    (ρ : Representation ℂ G V) (dρ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (expG : 𝔤 → G)
    (hexp : ∀ (x : 𝔤) (t : ℂ),
      ρ (expG (t • x)) =
        (NormedSpace.exp (t • LinearMap.toContinuousLinearMap (dρ x))).toLinearMap)
    (U : Submodule ℂ V) :
    groupAddDiam ρ U ≤ lieAddDiam dρ U := by
  refine le_sInf ?_
  rintro y ⟨d, rfl, x, hspan⟩
  let r : ℕ := Module.finrank ℂ U
  let bU : Module.Basis (Fin r) ℂ U := Module.finBasis ℂ U
  let s₀ : Set V := Set.range fun a : Fin r ↦ (bU a : V)
  let t₀ : Set V := s₀ ∪ ⋃ i : Fin d, (fun u : U ↦ (dρ (x i)) u.1) '' Set.univ
  have hs₀_lin : LinearIndepOn ℂ id s₀ := by
    have hli : LinearIndependent ℂ (fun a : Fin r ↦ (bU a : V)) :=
      bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact linearIndepOn_id_range_iff hli.injective |>.mpr hli
  have hs₀_sub : s₀ ⊆ t₀ := Set.subset_union_left
  have ht₀_span : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ t₀ := by
    rw [← hspan]
    refine sup_le ?_ ?_
    · have hU_span : U ≤ Submodule.span ℂ s₀ := by
        intro u hu
        have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℂ (Set.range bU) := by
          rw [bU.span_eq]
          trivial
        have hmap : U.subtype ⟨u, hu⟩ ∈ (Submodule.span ℂ (Set.range bU)).map U.subtype :=
          Submodule.mem_map_of_mem hmem
        rw [Submodule.map_span, ← Set.range_comp] at hmap
        exact hmap
      exact hU_span.trans (Submodule.span_mono hs₀_sub)
    · refine iSup_le fun i ↦ ?_
      rintro _ ⟨u, hu, rfl⟩
      refine Submodule.subset_span (Set.mem_union_right _ ?_)
      exact Set.mem_iUnion.mpr ⟨i, ⟨u, hu⟩, trivial, rfl⟩
  let e : Module.Basis (hs₀_lin.extend hs₀_sub) ℂ V :=
    Module.Basis.extendLe hs₀_lin hs₀_sub ht₀_span
  have hmem_t₀ : ∀ a : hs₀_lin.extend hs₀_sub, e a ∈ t₀ := fun a ↦ by
    have ha : (a : V) ∈ hs₀_lin.extend hs₀_sub := a.2
    have hea : e a = (a : V) := Module.Basis.extendLe_apply_self hs₀_lin hs₀_sub ht₀_span a
    rw [hea]
    exact hs₀_lin.extend_subset hs₀_sub ha
  exact @groupAddDiam_le_of_basis_in_exp_span G _ 𝔤 _ _ V _ _ _ ρ dρ expG hexp U d x r bU
    (hs₀_lin.extend hs₀_sub) (FiniteDimensional.fintypeBasisIndex e).finite e hmem_t₀

/-- Concrete specialization of `\label{thm:rightineq}` to `GL(V)` acting on a finite-dimensional
complex normed space `V`, with Lie algebra `Module.End ℂ V` and exponential map
`NormedSpace.exp`. -/
theorem gl_groupAddDiam_le_lieAddDiam (U : Submodule ℂ V) :
    groupAddDiam
      { toFun := fun g : V ≃ₗ[ℂ] V ↦ g.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } U ≤
    lieAddDiam (LieHom.id : Module.End ℂ V →ₗ⁅ℂ⁆ Module.End ℂ V) U := by
  let expGL : Module.End ℂ V → (V ≃ₗ[ℂ] V) := fun X ↦
    let Xc : V →L[ℂ] V := LinearMap.toContinuousLinearMap X
    { toLinearMap := (NormedSpace.exp Xc).toLinearMap
      invFun := fun v ↦ (NormedSpace.exp (-Xc)) v
      left_inv := fun v ↦ by
        have hcomm : Commute (-Xc) Xc := (Commute.refl Xc).neg_left
        have hrad := expSeries_radius_eq_top ℂ (V →L[ℂ] V)
        have hmul := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
          (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _)
        rw [neg_add_cancel, NormedSpace.exp_zero] at hmul
        exact (DFunLike.congr_fun hmul v).symm
      right_inv := fun v ↦ by
        have hcomm : Commute Xc (-Xc) := (Commute.refl Xc).neg_right
        have hrad := expSeries_radius_eq_top ℂ (V →L[ℂ] V)
        have hmul := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
          (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _)
        rw [add_neg_cancel, NormedSpace.exp_zero] at hmul
        exact (DFunLike.congr_fun hmul v).symm }
  refine groupAddDiam_le_lieAddDiam _ _ expGL (fun _ _ ↦ ?_) U
  rfl

/-- **Remark 4.2 witness**: `groupAddDiam_le_lieAddDiam` applies without irreducibility, illustrated
on the reducible diagonal representation of `ℂˣ` on `ℂ × ℂ` (where `ℂ × {0}` is a nontrivial
proper invariant subspace) with `U = span {(1, 1)}`. -/
theorem reducible_torus_groupAddDiam_le_lieAddDiam :
    let ρ : Representation ℂ ℂˣ (ℂ × ℂ) :=
      { toFun := fun g ↦
          { toFun := fun v ↦ ((g : ℂ) * v.1, v.2)
            map_add' := fun u v ↦ by simp [mul_add]
            map_smul' := fun c v ↦ by simp [mul_left_comm] }
        map_one' := LinearMap.ext fun v ↦ Prod.ext (by simp) rfl
        map_mul' := fun g h ↦ LinearMap.ext fun v ↦ Prod.ext (by simp [mul_assoc]) rfl }
    let dρ : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (ℂ × ℂ) :=
      { toFun := fun x ↦
          { toFun := fun v ↦ (x * v.1, 0)
            map_add' := fun u v ↦ by simp [mul_add]
            map_smul' := fun c v ↦ by simp [mul_left_comm] }
        map_add' := fun x y ↦ LinearMap.ext fun v ↦ Prod.ext (by simp [add_mul]) (by simp)
        map_smul' := fun c x ↦ LinearMap.ext fun v ↦ Prod.ext (by simp [mul_assoc]) (by simp)
        map_lie' := fun {x y} ↦ by
          have hxy : ⁅x, y⁆ = (0 : ℂ) := by
            rw [Ring.lie_def, mul_comm, sub_self]
          rw [hxy, Ring.lie_def]
          refine LinearMap.ext fun v ↦ Prod.ext ?_ (by simp)
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, zero_mul]
          dsimp
          ring }
    let W_inv : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
    let U : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {(1, 1)}
    (W_inv ≠ ⊥ ∧ W_inv ≠ ⊤ ∧ ∀ g : ℂˣ, groupTranslate ρ W_inv g ≤ W_inv) ∧
      groupAddDiam ρ U ≤ lieAddDiam dρ U ∧ lieAddDiam dρ U ≤ 2 := by
  intro ρ dρ W_inv U
  let expC : ℂ → ℂˣ := fun z ↦
    Units.mk0 (NormedSpace.exp z) (Complex.exp_eq_exp_ℂ ▸ Complex.exp_ne_zero z)
  have hexp : ∀ (x : ℂ) (t : ℂ),
      ρ (expC (t • x)) =
        (NormedSpace.exp (t • LinearMap.toContinuousLinearMap (dρ x))).toLinearMap := by
    intro x t
    let D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := LinearMap.toContinuousLinearMap (dρ x)
    let proj₁ : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
    let incl₁ : ℂ →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.inl ℂ ℂ ℂ
    let proj₂ : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
    have hD_apply : ∀ u : ℂ × ℂ, D u = (x * u.1, 0) := fun _ ↦ rfl
    have hpow : ∀ m : ℕ, ((t • D) ^ (m + 1)) = ((t * x) ^ (m + 1)) • (incl₁.comp proj₁) := by
      intro m
      induction m with
      | zero =>
        refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_
        · simp only [zero_add, pow_one, smul_apply, hD_apply, ContinuousLinearMap.comp_apply,
            proj₁, ContinuousLinearMap.coe_fst', incl₁, ContinuousLinearMap.inl_apply,
            Prod.smul_mk, smul_eq_mul]
          ring
        · simp [hD_apply, incl₁, proj₁]
      | succ m ih =>
        rw [pow_succ', ih]
        refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_
        · simp only [mul_apply_eq_comp, smul_apply, hD_apply,
            ContinuousLinearMap.comp_apply, proj₁, ContinuousLinearMap.coe_fst', incl₁,
            ContinuousLinearMap.inl_apply, Prod.smul_mk, smul_eq_mul, pow_succ']
          ring
        · simp [mul_apply_eq_comp, hD_apply, incl₁, proj₁]
    refine LinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_
    · have hexp_op :
          HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (t • D) ^ n) (NormedSpace.exp (t • D)) :=
        expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) (t • D)
          ((expSeries_radius_eq_top ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))).symm ▸ edist_lt_top _ _)
      have hev1 :
          HasSum (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ • (t • D) ^ n) (v₁, v₂)).1)
            ((NormedSpace.exp (t • D) (v₁, v₂)).1) :=
        hexp_op.map (proj₁.comp (ContinuousLinearMap.apply ℂ (ℂ × ℂ) (v₁, v₂)))
          (ContinuousLinearMap.continuous _)
      have hexp_sc :
          HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (t * x) ^ n) * v₁)
            (NormedSpace.exp (t * x) * v₁) := by
        have h0 := expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) (t * x)
          ((expSeries_radius_eq_top ℂ ℂ).symm ▸ edist_lt_top _ _)
        simpa [smul_eq_mul] using h0.mul_right v₁
      have hterm : (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ • (t • D) ^ n) (v₁, v₂)).1) =
          fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (t * x) ^ n) * v₁ := by
        ext n
        rcases n with _ | m
        · simp
        · rw [hpow m]
          simp [incl₁, proj₁, mul_assoc]
      rw [hterm] at hev1
      have heq := hev1.unique hexp_sc
      change (expC (t • x) : ℂ) * v₁ = (NormedSpace.exp (t • D) (v₁, v₂)).1
      simpa [expC, smul_eq_mul] using heq.symm
    · have hexp_op :
          HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (t • D) ^ n) (NormedSpace.exp (t • D)) :=
        expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) (t • D)
          ((expSeries_radius_eq_top ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))).symm ▸ edist_lt_top _ _)
      have hev2 :
          HasSum (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ • (t • D) ^ n) (v₁, v₂)).2)
            ((NormedSpace.exp (t • D) (v₁, v₂)).2) :=
        hexp_op.map (proj₂.comp (ContinuousLinearMap.apply ℂ (ℂ × ℂ) (v₁, v₂)))
          (ContinuousLinearMap.continuous _)
      have h0_sum : (NormedSpace.exp (t • D) (v₁, v₂)).2 = v₂ := by
        rw [← hev2.tsum_eq, hev2.summable.tsum_eq_zero_add]
        have htail :
            (∑' m : ℕ, (((((m + 1).factorial : ℂ)⁻¹ • (t • D) ^ (m + 1)) (v₁, v₂)).2)) = 0 := by
          simp_rw [hpow]
          simp [incl₁, proj₁]
        rw [htail, add_zero]
        simp
      exact h0_sum.symm
  refine ⟨⟨?_, ?_, ?_⟩, groupAddDiam_le_lieAddDiam ρ dρ expC hexp U, ?_⟩
  · intro hbot
    have hm : ((1 : ℂ), (0 : ℂ)) ∈ W_inv := by simp [W_inv]
    rw [hbot] at hm
    exact one_ne_zero (congrArg Prod.fst hm)
  · intro htop
    have hm : ((0 : ℂ), (1 : ℂ)) ∈ W_inv := htop.symm ▸ Submodule.mem_top
    exact one_ne_zero hm
  · rintro g _ ⟨v, hv, rfl⟩
    change (ρ g v).2 = 0
    exact hv
  · refine sInf_le ⟨1, rfl, fun _ ↦ 1, ?_⟩
    apply top_le_iff.mp
    intro ⟨a, b⟩ _
    have hu : ((1 : ℂ), (1 : ℂ)) ∈ U := Submodule.subset_span rfl
    have h10 : ((1 : ℂ), (0 : ℂ)) ∈ U.map (dρ 1) := by
      refine ⟨(1, 1), hu, ?_⟩
      change ((1 : ℂ) * 1, (0 : ℂ)) = (1, 0)
      simp
    have hdecomp : (a, b) = b • ((1 : ℂ), (1 : ℂ)) + (a - b) • ((1 : ℂ), (0 : ℂ)) := by
      ext
      · simp
      · simp
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.mem_sup_left hu)) ?_
    exact Submodule.smul_mem _ (a - b)
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (0 : Fin 1) h10))

end MainTheorem

end Papers.arxiv_2609_06023
