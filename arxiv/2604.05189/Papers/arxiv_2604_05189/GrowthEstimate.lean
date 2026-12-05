module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2604_05189.DefectCoefficients
public import Papers.arxiv_2604_05189.DerivativeNumerators
public import Papers.arxiv_2604_05189.VoronoiDiagram

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Growth Estimates and Open-Cell Asymptotics for Differential Iterates

This module establishes the Cauchy upper bounds, principal-part formulas, sharp residue-exponential
asymptotics on open Voronoi cells, and normalized $n$-th root and logarithmic growth limits for
iterates $P(D)^n(h)$ of monic constant-coefficient differential operators on rational functions with
simple poles, together with the analogous exponential-rational growth estimates for
$(A/B)e^T$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05189.poleSet`, `Papers.arxiv_2604_05189.simplePoleResidue`: finite pole
  set $S = \mathrm{roots}(B)$ and simple-pole residues $A(w)/B'(w)$ of a reduced rational function
  $h = A/B$ with monic separable denominator $B$.
* `Papers.arxiv_2604_05189.exists_cauchy_bound_iteratedDeriv_of_cthickening_subset`,
  `Papers.arxiv_2604_05189.exists_cauchy_bound_diffOp_iterate_of_cthickening_subset`, and
  `Papers.arxiv_2604_05189.exists_uniform_bound_diffOp_iterate_ratEval_on_compact`: uniform
  Cauchy estimates on compact sets away from poles via the exponential defect majorant.
* `Papers.arxiv_2604_05189.iteratedDeriv_sub_inv`,
  `Papers.arxiv_2604_05189.diffOp_iterate_sub_inv_div_factorial`, and
  `Papers.arxiv_2604_05189.tendsto_signed_pow_mul_diffOp_iterate_sub_inv`: principal-part
  identities for $P(D)^n((w - w_0)^{-1})$ and its limit $\exp(-(c_{m-1}/m)(z - w_0))$.
* `Papers.arxiv_2604_05189.limsup_norm_diffOp_iterate_ratEval_rpow_le`,
  `Papers.arxiv_2604_05189.tendsto_signed_pow_mul_diffOp_iterate_ratEval`,
  `Papers.arxiv_2604_05189.tendsto_norm_diffOp_iterate_ratEval_rpow`, and
  `Papers.arxiv_2604_05189.tendsto_log_norm_diffOp_iterate_ratEval_div_nat`: global $\limsup$
  growth bound off $S$, residue-exponential limit on open Voronoi cells, and exact $n$-th root and
  logarithmic asymptotics off $V_S \cup S$.
* `Papers.arxiv_2604_05189.tendsto_signed_pow_mul_iteratedDeriv_ratEval_mul_exp`,
  `Papers.arxiv_2604_05189.tendsto_log_norm_iteratedDeriv_ratEval_mul_exp_div_nat`, and
  `Papers.arxiv_2604_05189.eventually_expDerivNum_eval_ne_zero`: exponential-rational residue
  and growth limits for $(A/B) e^T$.

## Source correspondence

* `arXiv:2604.05189v1`, Section 4.3, Lemma 11 (`\label{lem_growth_m}`) and `\eqref{eqPm_upper0}`:
  `exists_cauchy_bound_diffOp_iterate_of_cthickening_subset`, `iteratedDeriv_sub_inv`,
  `diffOp_iterate_sub_inv_div_factorial`, `tendsto_signed_pow_mul_diffOp_iterate_sub_inv`,
  `isBoundedUnder_norm_diffOp_iterate_ratEval_rpow`,
  `limsup_norm_diffOp_iterate_ratEval_rpow_le`,
  `tendsto_signed_pow_mul_diffOp_iterate_ratEval`,
  `tendsto_norm_diffOp_iterate_ratEval_rpow`, `eventually_diffOp_iterate_ratEval_ne_zero`,
  `eventually_iterNum_eval_ne_zero`, and `tendsto_log_norm_diffOp_iterate_ratEval_div_nat`.
* `arXiv:2604.05189v1`, Section 4.4, Theorem 13 (`\label{thr5:mainm}`), Step 2:
  `exists_uniform_bound_diffOp_iterate_ratEval_on_compact`.
* `arXiv:2604.05189v1`, Section 3.1, Theorem 7 (`\label{thr2}`) growth and residue asymptotics:
  `exists_uniform_bound_iteratedDeriv_ratEval_mul_exp_on_compact`,
  `tendsto_signed_pow_mul_iteratedDeriv_ratEval_mul_exp`,
  `tendsto_norm_iteratedDeriv_ratEval_mul_exp_rpow`,
  `eventually_iteratedDeriv_ratEval_mul_exp_ne_zero`,
  `eventually_expDerivNum_eval_ne_zero`, and
  `tendsto_log_norm_iteratedDeriv_ratEval_mul_exp_div_nat`.

-/

@[expose] public section

namespace Papers.arxiv_2604_05189

open Filter Polynomial Set
open scoped Topology

/-! ### Simple pole sets and residues -/

section PoleSet

/-- The finite set of distinct roots of a complex polynomial $B \in \mathbb{C}[X]$. -/
noncomputable def poleSet (B : Polynomial ℂ) : Finset ℂ :=
  B.roots.toFinset

/-- Definitional equality for `poleSet`. -/
theorem poleSet_def (B : Polynomial ℂ) : poleSet B = B.roots.toFinset :=
  rfl

/-- For a nonzero complex polynomial $B$, membership in `poleSet B` characterizes the roots of
$B$. -/
@[simp, grind =]
theorem mem_poleSet_iff {B : Polynomial ℂ} (hB : B ≠ 0) {w : ℂ} :
    w ∈ poleSet B ↔ B.eval w = 0 := by
  rw [poleSet_def, Multiset.mem_toFinset, Polynomial.mem_roots hB, Polynomial.IsRoot]

/-- The complement of the finite pole set `(poleSet B : Set ℂ)` coincides with the nonvanishing
locus `{w : ℂ | B.eval w ≠ 0}` whenever $B \neq 0$. -/
theorem coe_poleSet_compl_eq {B : Polynomial ℂ} (hB : B ≠ 0) :
    (poleSet B : Set ℂ)ᶜ = {w : ℂ | B.eval w ≠ 0} := by
  ext w
  simp only [Set.mem_compl_iff, Finset.mem_coe, mem_poleSet_iff hB, Set.mem_ofPred_eq]

/-- For a monic separable complex polynomial $B$, the cardinality of `poleSet B` equals
`B.natDegree`. -/
theorem card_poleSet_eq_natDegree {B : Polynomial ℂ} (hmonic : B.Monic) (hsep : B.Separable) :
    (poleSet B).card = B.natDegree := by
  have hnodup : B.roots.Nodup := Polynomial.nodup_roots hsep
  have hsplits : B.Splits := IsAlgClosed.splits B
  have hprod : B = (B.roots.map fun w ↦ Polynomial.X - Polynomial.C w).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  rw [poleSet_def, Multiset.toFinset_card_of_nodup hnodup]
  calc
    B.roots.card = (B.roots.map fun w ↦ Polynomial.X - Polynomial.C w).prod.natDegree :=
      (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card B.roots).symm
    _ = B.natDegree := by rw [← hprod]

/-- A monic separable complex polynomial of degree at least $1$ has a nonempty `poleSet`. -/
theorem poleSet_nonempty {B : Polynomial ℂ} (hmonic : B.Monic) (hsep : B.Separable)
    (hB : 1 ≤ B.natDegree) : (poleSet B).Nonempty := by
  rw [← Finset.card_pos, card_poleSet_eq_natDegree hmonic hsep]
  exact hB

/-- Factorization of a monic separable complex polynomial into distinct linear factors over its
`poleSet`. -/
theorem eq_prod_poleSet {B : Polynomial ℂ} (hmonic : B.Monic) (hsep : B.Separable) :
    B = ∏ w ∈ poleSet B, (Polynomial.X - Polynomial.C w) := by
  have hsplits : B.Splits := IsAlgClosed.splits B
  have hnodup : B.roots.Nodup := Polynomial.nodup_roots hsep
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic hmonic]
  rw [poleSet_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]

/-- The simple-pole residue $A(w) / B'(w)$ of a rational function $A/B$ at a simple root $w$ of
$B$. -/
noncomputable def simplePoleResidue (A B : Polynomial ℂ) (w : ℂ) : ℂ :=
  A.eval w / B.derivative.eval w

/-- Definitional equality for `simplePoleResidue`. -/
theorem simplePoleResidue_def (A B : Polynomial ℂ) (w : ℂ) :
    simplePoleResidue A B w = A.eval w / B.derivative.eval w :=
  rfl

/-- Explicit formula for `simplePoleResidue`. -/
@[simp, grind =]
theorem simplePoleResidue_apply (A B : Polynomial ℂ) (w : ℂ) :
    simplePoleResidue A B w = A.eval w / B.derivative.eval w :=
  rfl

/-- If $\gcd(A, B) = 1$, $B$ is separable, and $B(w) = 0$, then `simplePoleResidue A B w ≠ 0`. -/
theorem simplePoleResidue_ne_zero {A B : Polynomial ℂ} (hcop : IsCoprime A B) (hsep : B.Separable)
    {w : ℂ} (hw : B.eval w = 0) : simplePoleResidue A B w ≠ 0 := by
  rw [simplePoleResidue_apply]
  have hA : A.eval w ≠ 0 := by
    intro hAw
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (Polynomial.eval w) huv
    simp [hAw, hw] at h1
  have hB' : B.derivative.eval w ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hw)
  exact div_ne_zero hA hB'

end PoleSet

/-! ### Cauchy estimates and uniform compact bounds -/

section CauchyBounds

/-- Uniform Cauchy derivative bound on any compact subset $K$ whose closed $\sigma$-thickening
lies in a domain of holomorphy $U$: there exists $M \ge 0$ such that
$\|f^{(k)}(z)\| \le k!\, M / \sigma^k$ for all $k \in \mathbb{N}$ and $z \in K$. -/
theorem exists_cauchy_bound_iteratedDeriv_of_cthickening_subset {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {K : Set ℂ} (hK : IsCompact K) {σ : ℝ}
    (hσ : 0 < σ) (hKU : Metric.cthickening σ K ⊆ U) :
    ∃ M ≥ 0, ∀ k : ℕ, ∀ z ∈ K, ‖iteratedDeriv k f z‖ ≤ k.factorial * M / σ ^ k := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ _ hz ↦ False.elim hz⟩
  · set L : Set ℂ := Metric.cthickening σ K
    have hL_compact : IsCompact L := hK.cthickening
    have hL_ne : L.Nonempty := hKne.mono (Metric.self_subset_cthickening K)
    have hL_cont : ContinuousOn (fun w : ℂ ↦ ‖f w‖) L := (hf.continuousOn.mono hKU).norm
    obtain ⟨w₀, hw₀L, hw₀_max⟩ := hL_compact.exists_isMaxOn hL_ne hL_cont
    refine ⟨‖f w₀‖, norm_nonneg _, fun k z hz ↦ ?_⟩
    have hcb_sub_L : Metric.closedBall z σ ⊆ L := Metric.closedBall_subset_cthickening hz σ
    have hdiff_ball : DiffContOnCl ℂ f (Metric.ball z σ) :=
      (hf.mono (Metric.closure_ball_subset_closedBall.trans (hcb_sub_L.trans hKU))).diffContOnCl
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hσ hdiff_ball
      fun w hw ↦ ?_
    exact hw₀_max (hcb_sub_L (Metric.sphere_subset_closedBall hw))

/-- Uniform Cauchy growth bound for $P(D)^n(f)(z) / (mn)!$ on a compact set $K$ whose closed
$\sigma$-thickening lies in an open domain of holomorphy $U$. -/
theorem exists_cauchy_bound_diffOp_iterate_of_cthickening_subset {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {K : Set ℂ} (hK : IsCompact K) {σ : ℝ} (hσ : 0 < σ)
    (hKU : Metric.cthickening σ K ⊆ U) :
    ∃ M ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ K,
      ‖((diffOp q)^[n] f) z / ((q.natDegree * n).factorial : ℂ)‖ ≤
        M * σ ^ (-(q.natDegree * n : ℤ)) * defectMajorantFun q σ := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_iteratedDeriv_of_cthickening_subset hf hK hσ hKU
  refine ⟨M, hM0, fun n hn z hz ↦ ?_⟩
  have hzU : z ∈ U := hKU (Metric.self_subset_cthickening K hz)
  have hdeg : (q ^ n).natDegree ≤ q.natDegree * n := by
    rw [mul_comm]
    exact Polynomial.natDegree_pow_le
  rw [diffOp_iterate_eq q hU hf n hzU, diffOp_eq_sum_range hdeg, Finset.sum_div]
  have hfac_pos : (0 : ℝ) < ((q.natDegree * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsum_le :
      ‖∑ k ∈ Finset.range (q.natDegree * n + 1),
          (q ^ n).coeff k * iteratedDeriv k f z / ((q.natDegree * n).factorial : ℂ)‖ ≤
        ∑ k ∈ Finset.range (q.natDegree * n + 1),
          ‖(q ^ n).coeff k‖ * (k.factorial * M / σ ^ k) / ((q.natDegree * n).factorial : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_div, norm_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM k z hz) (norm_nonneg _)) hfac_pos.le
  refine hsum_le.trans ?_
  rw [← Finset.sum_range_reflect (fun k ↦
      ‖(q ^ n).coeff k‖ * (k.factorial * M / σ ^ k) / ((q.natDegree * n).factorial : ℝ))
    (q.natDegree * n + 1)]
  have hreindex :
      (∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
          ‖(q ^ n).coeff (q.natDegree * n + 1 - 1 - ℓ)‖ *
            (((q.natDegree * n + 1 - 1 - ℓ).factorial : ℝ) * M /
              σ ^ (q.natDegree * n + 1 - 1 - ℓ)) /
            ((q.natDegree * n).factorial : ℝ)) =
        (M * σ ^ (-(q.natDegree * n : ℤ))) *
          ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
            ‖(q ^ n).coeff (q.natDegree * n - ℓ)‖ *
              (((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)) *
              σ ^ ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ q.natDegree * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hsub : q.natDegree * n + 1 - 1 - ℓ = q.natDegree * n - ℓ := by omega
    have hzpow : σ ^ (-(q.natDegree * n : ℤ)) * σ ^ ℓ = (σ ^ (q.natDegree * n - ℓ))⁻¹ := by
      rw [← zpow_natCast σ ℓ, ← zpow_add₀ hσ.ne',
        show -(q.natDegree * n : ℤ) + (ℓ : ℤ) = -((q.natDegree * n - ℓ : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
    rw [hsub]
    simp only [div_eq_mul_inv]
    rw [← hzpow]
    ring
  rw [hreindex]
  exact mul_le_mul_of_nonneg_left
    (sum_norm_pow_coeff_defect_le_defectMajorantFun hq hm hn hσ.le)
    (mul_nonneg hM0 (zpow_nonneg hσ.le _))

/-- Specialization of the uniform compact Cauchy bound to $h = A/B$ on any compact subset $K$
avoiding the pole set `poleSet B`. -/
theorem exists_uniform_bound_diffOp_iterate_ratEval_on_compact (A : Polynomial ℂ)
    {B q : Polynomial ℂ} (hB : B ≠ 0) (hq : q.Monic) (hm : 1 ≤ q.natDegree) {K : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ (poleSet B : Set ℂ)ᶜ) :
    ∃ C > 0, ∃ σ > 0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ K,
      ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ≤
        C * σ ^ (-(q.natDegree * n : ℤ)) := by
  set U : Set ℂ := {w : ℂ | B.eval w ≠ 0}
  have hU : IsOpen U := isOpen_compl_singleton.preimage B.continuous
  have hKU : K ⊆ U := by
    change K ⊆ {w : ℂ | B.eval w ≠ 0}
    rw [← coe_poleSet_compl_eq hB]
    exact hKS
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  set σ : ℝ := δ / 2
  have hσ : 0 < σ := half_pos hδ
  have hcthick : Metric.cthickening σ K ⊆ U :=
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hthick
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_diffOp_iterate_of_cthickening_subset hq hm hU (differentiableOn_ratEval A B)
      hK hσ hcthick
  refine ⟨(M + 1) * defectMajorantFun q σ,
    mul_pos (by linarith) (defectMajorantFun_pos q σ), σ, hσ, fun n hn z hz ↦ ?_⟩
  have h1 := hM n hn z hz
  have h2 : M * σ ^ (-(q.natDegree * n : ℤ)) * defectMajorantFun q σ ≤
      (M + 1) * defectMajorantFun q σ * σ ^ (-(q.natDegree * n : ℤ)) := by
    rw [mul_right_comm M _ (defectMajorantFun q σ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (defectMajorantFun_nonneg q σ))
      (zpow_nonneg hσ.le _)
  exact h1.trans h2

end CauchyBounds

/-! ### Principal-part identity for simple poles -/

section PrincipalPart

/-- For every $k \in \mathbb{N}$ and $z \neq w_0$, the $k$-th derivative of
$w \mapsto (w - w_0)^{-1}$ at $z$ equals $(-1)^k k!\, (z - w_0)^{-(k + 1)}$. -/
theorem iteratedDeriv_sub_inv (k : ℕ) {z w₀ : ℂ} (hzw : z ≠ w₀) :
    iteratedDeriv k (fun w : ℂ ↦ (w - w₀)⁻¹) z =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (z - w₀) ^ (-(k + 1 : ℤ)) := by
  induction k generalizing z with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℂ ↦ (w - w₀)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((w - w₀) ^ (k + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hzw] with w hw
      rw [ih hw, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
    have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw
    have hpow_ne : (z - w₀) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hne
    have hpow_deriv :
        HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (z - w₀) ^ k) z := by
      simpa only [Nat.add_sub_cancel, mul_one] using
        ((hasDerivAt_id' z).sub_const w₀).fun_pow (k + 1)
    have hinv_deriv :
        HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((w - w₀) ^ (k + 1))⁻¹)
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
            (-(((k + 1 : ℕ) : ℂ) * (z - w₀) ^ k) / ((z - w₀) ^ (k + 1)) ^ 2)) z :=
      (hpow_deriv.inv hpow_ne).const_mul _
    rw [heq.deriv_eq, hinv_deriv.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ) k,
      show -(((k + 1 : ℕ) : ℤ) + 1) = -((k + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    field_simp [hne]
    ring

/-- Principal-part identity expressing $(mn)!^{-1} P(D)^n((w - w_0)^{-1})$ at $z \neq w_0$ in
terms of the principal-part polynomial `defectSum q n (z - w₀)`. -/
theorem diffOp_iterate_sub_inv_div_factorial (q : Polynomial ℂ) (n : ℕ) {z w₀ : ℂ}
    (hzw : z ≠ w₀) :
    ((diffOp q)^[n] (fun w : ℂ ↦ (w - w₀)⁻¹)) z / ((q.natDegree * n).factorial : ℂ) =
      (-1 : ℂ) ^ (q.natDegree * n) * ((z - w₀) ^ (q.natDegree * n + 1))⁻¹ *
        defectSum q n (z - w₀) := by
  have hU : IsOpen ({w₀} : Set ℂ)ᶜ := isOpen_compl_singleton
  have hf : DifferentiableOn ℂ (fun w : ℂ ↦ (w - w₀)⁻¹) ({w₀} : Set ℂ)ᶜ :=
    (differentiableOn_id.sub_const w₀).inv fun _ hw ↦ sub_ne_zero.mpr hw
  have hdeg : (q ^ n).natDegree ≤ q.natDegree * n := by
    rw [mul_comm]
    exact Polynomial.natDegree_pow_le
  rw [diffOp_iterate_eq q hU hf n hzw, diffOp_eq_sum_range hdeg, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k ↦
      (q ^ n).coeff k * iteratedDeriv k (fun w : ℂ ↦ (w - w₀)⁻¹) z /
        ((q.natDegree * n).factorial : ℂ))
    (q.natDegree * n + 1)]
  rw [defectSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ q.natDegree * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  have hsub : q.natDegree * n + 1 - 1 - ℓ = q.natDegree * n - ℓ := by omega
  have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw
  have hsign : (-1 : ℂ) ^ (q.natDegree * n - ℓ) =
      (-1 : ℂ) ^ (q.natDegree * n) * (-1 : ℂ) ^ ℓ := by
    have hsplit : q.natDegree * n + ℓ = (q.natDegree * n - ℓ) + 2 * ℓ := by omega
    calc
      (-1 : ℂ) ^ (q.natDegree * n - ℓ)
        = (-1 : ℂ) ^ (q.natDegree * n - ℓ) * ((-1 : ℂ) ^ 2) ^ ℓ := by norm_num
      _ = (-1 : ℂ) ^ ((q.natDegree * n - ℓ) + 2 * ℓ) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℂ) ^ (q.natDegree * n + ℓ) := by rw [hsplit]
      _ = (-1 : ℂ) ^ (q.natDegree * n) * (-1 : ℂ) ^ ℓ := pow_add _ _ _
  have hzpow : (z - w₀) ^ (-((q.natDegree * n - ℓ : ℕ) + 1 : ℤ)) =
      ((z - w₀) ^ (q.natDegree * n + 1))⁻¹ * (z - w₀) ^ ℓ := by
    rw [← zpow_natCast (z - w₀) (q.natDegree * n + 1), ← zpow_neg, ← zpow_natCast (z - w₀) ℓ,
      ← zpow_add₀ hne]
    congr 1
    omega
  rw [hsub, iteratedDeriv_sub_inv (q.natDegree * n - ℓ) hzw, hsign, hzpow]
  ring

/-- Pointwise principal-part asymptotic: for monic $q$ of degree $m \ge 1$ and $z \neq w_0$,
$(-1)^{mn}(z - w_0)^{mn + 1} (mn)!^{-1} P(D)^n((w - w_0)^{-1})(z) \to \exp(-(c_{m-1}/m)(z - w_0))$
as $n \to \infty$. -/
theorem tendsto_signed_pow_mul_diffOp_iterate_sub_inv {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z w₀ : ℂ} (hzw : z ≠ w₀) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
          (((diffOp q)^[n] (fun w : ℂ ↦ (w - w₀)⁻¹)) z / ((q.natDegree * n).factorial : ℂ)))
      Filter.atTop
      (nhds (Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * (z - w₀)))) := by
  have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw
  have hcongr :
      (fun n : ℕ ↦
        (-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
          (((diffOp q)^[n] (fun w : ℂ ↦ (w - w₀)⁻¹)) z / ((q.natDegree * n).factorial : ℂ))) =
        fun n : ℕ ↦ defectSum q n (z - w₀) := by
    ext n
    rw [diffOp_iterate_sub_inv_div_factorial q n hzw]
    have hsign : (-1 : ℂ) ^ (q.natDegree * n) * (-1 : ℂ) ^ (q.natDegree * n) = 1 := by
      rw [← mul_pow]; norm_num
    have hpow_ne : (z - w₀) ^ (q.natDegree * n + 1) ≠ 0 := pow_ne_zero _ hne
    calc
      (-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
          ((-1 : ℂ) ^ (q.natDegree * n) * ((z - w₀) ^ (q.natDegree * n + 1))⁻¹ *
            defectSum q n (z - w₀))
        = ((-1 : ℂ) ^ (q.natDegree * n) * (-1 : ℂ) ^ (q.natDegree * n)) *
            ((z - w₀) ^ (q.natDegree * n + 1) * ((z - w₀) ^ (q.natDegree * n + 1))⁻¹) *
            defectSum q n (z - w₀) := by ring
      _ = defectSum q n (z - w₀) := by rw [hsign, mul_inv_cancel₀ hpow_ne, one_mul, one_mul]
  rw [hcongr]
  exact tendsto_defectPoly_exp hq hm (z - w₀)

end PrincipalPart

/-! ### Growth bounds and Voronoi asymptotics for $P(D)^n(h)$ -/

section GrowthEstimate

private lemma exists_ratEval_simplePole_decomp (A : Polynomial ℂ) {B : Polynomial ℂ}
    (hB_monic : B.Monic) (hB_sep : B.Separable) {w₀ : ℂ} (hw₀ : w₀ ∈ poleSet B) :
    ∃ G H : Polynomial ℂ,
      G.eval w₀ ≠ 0 ∧
      (∀ w : ℂ, G.eval w ≠ 0 ↔ w ∉ (poleSet B).erase w₀) ∧
      (∀ w ∉ poleSet B,
        ratEval A B w =
          simplePoleResidue A B w₀ * (w - w₀)⁻¹ + H.eval w / (G.eval w₀ * G.eval w)) := by
  set S : Finset ℂ := poleSet B
  set G : Polynomial ℂ := ∏ w ∈ S.erase w₀, (Polynomial.X - Polynomial.C w)
  have hB_prod : B = (Polynomial.X - Polynomial.C w₀) * G := by
    rw [eq_prod_poleSet hB_monic hB_sep]
    exact (Finset.mul_prod_erase S (fun w ↦ Polynomial.X - Polynomial.C w) hw₀).symm
  have hB'_eval : B.derivative.eval w₀ = G.eval w₀ := by
    have hderiv : B.derivative = G + (Polynomial.X - Polynomial.C w₀) * G.derivative := by
      rw [hB_prod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hw₀_root : B.eval w₀ = 0 := (mem_poleSet_iff hB_monic.ne_zero).1 hw₀
  have hG_w₀_ne : G.eval w₀ ≠ 0 := by
    rw [← hB'_eval]
    exact hB_sep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hw₀_root)
  set Pnum : Polynomial ℂ := A * Polynomial.C (G.eval w₀) - Polynomial.C (A.eval w₀) * G
  have hPnum_root : Pnum.IsRoot w₀ := by
    simp [Pnum, Polynomial.IsRoot]
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hPnum_root
  refine ⟨G, H, hG_w₀_ne, ?_, ?_⟩
  · intro w
    have hG_eval : G.eval w = ∏ u ∈ S.erase w₀, (w - u) := by
      rw [← Polynomial.coe_evalRingHom, map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      simp
    rw [not_iff_not, hG_eval, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  · intro w hwS
    have hw_ne_w₀ : w - w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hwS (h ▸ hw₀)
    have hw_erase : w ∉ S.erase w₀ := fun h ↦ hwS (Finset.erase_subset w₀ S h)
    have hG_w_ne : G.eval w ≠ 0 := by
      intro h0
      have hmem : ∃ u ∈ S.erase w₀, w - u = 0 := by
        rw [← Finset.prod_eq_zero_iff]
        rw [← Polynomial.coe_evalRingHom, map_prod] at h0
        simpa using h0
      rcases hmem with ⟨u, hu, hwu⟩
      exact hw_erase (sub_eq_zero.mp hwu ▸ hu)
    have hB_w : B.eval w = (w - w₀) * G.eval w := by
      rw [hB_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hH_w : (w - w₀) * H.eval w = A.eval w * G.eval w₀ - A.eval w₀ * G.eval w := by
      have h1 := congr_arg (Polynomial.eval w) hH
      simp only [Pnum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at h1
      exact h1.symm
    rw [ratEval_apply, simplePoleResidue_apply, hB'_eval, hB_w]
    field_simp [hG_w₀_ne, hG_w_ne, hw_ne_w₀]
    linear_combination -hH_w

private lemma exists_pos_closedBall_subset_compl_erase {S : Finset ℂ} {w₀ z : ℂ} (hw₀ : w₀ ∈ S)
    (hz : z ∈ Metric.openVoronoiCell (S : Set ℂ) w₀) :
    ∃ η > 0, Metric.closedBall z (poleDist S z + η) ⊆ (((S.erase w₀ : Finset ℂ) : Set ℂ)ᶜ) := by
  rcases (S.erase w₀).eq_empty_or_nonempty with hemp | herase
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [hemp]
  · set δ : ℝ := (S.erase w₀).inf' herase fun w' ↦ ‖z - w'‖
    have hlt : poleDist S z < δ := by
      rw [Finset.lt_inf'_iff]
      intro w' hw'
      obtain ⟨hne, hw'S⟩ := Finset.mem_erase.mp hw'
      rw [poleDist_eq_of_mem_openVoronoiCell hw₀ hz]
      simpa only [dist_eq_norm] using
        (Metric.mem_openVoronoiCell_iff.mp hz) w' (Finset.mem_coe.2 hw'S) hne
    set η : ℝ := (δ - poleDist S z) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hlt)
    refine ⟨η, hη, fun w hw hw_mem ↦ ?_⟩
    rw [Finset.mem_coe] at hw_mem
    have h1 : ‖z - w‖ ≤ poleDist S z + (δ - poleDist S z) / 2 := by
      simpa only [η, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have h2 : δ ≤ ‖z - w‖ := Finset.inf'_le (fun w' ↦ ‖z - w'‖) hw_mem
    linarith

private lemma notMem_poleSet_of_mem_openVoronoiCell_ne {S : Finset ℂ} {w₀ z : ℂ}
    (hz : z ∈ Metric.openVoronoiCell (S : Set ℂ) w₀) (hzw : z ≠ w₀) : z ∉ S := by
  intro hwz
  by_cases heq : z = w₀
  · exact hzw heq
  · exact mem_openVoronoiCell_imp_ne hz hwz heq rfl

private lemma tendsto_const_rpow_inv_nat {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_zero, Function.comp_def] using
    (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv

private lemma rpow_inv_nat_of_nonneg_le {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) {m n : ℕ}
    (hn : 1 ≤ n) :
    (C * σ ^ (-(m * n : ℤ))) ^ ((n : ℝ)⁻¹) = C ^ ((n : ℝ)⁻¹) * σ ^ (-(m : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.mul_rpow hC (zpow_nonneg hσ.le _), ← Real.rpow_intCast σ (-(m * n : ℤ)),
    ← Real.rpow_mul hσ.le]
  congr 2
  push_cast
  field_simp [hn_ne]

private lemma asymp_extract_root_and_log {v : ℕ → ℂ} {z w₀ L : ℂ} {m : ℕ} {r : ℝ}
    (hr : 0 < r) (hr_eq : r = ‖z - w₀‖) (hL : L ≠ 0)
    (htend : Filter.Tendsto
      (fun n : ℕ ↦ (-1 : ℂ) ^ (m * n) * (z - w₀) ^ (m * n + 1) * v n) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ ↦ ‖v n‖ ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (r ^ (-(m : ℝ)))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, v n ≠ 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log ‖v n‖ / (n : ℝ)) Filter.atTop
        (nhds (-(m : ℝ) * Real.log r)) := by
  let u : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (m * n) * (z - w₀) ^ (m * n + 1) * v n
  have hnorm_u : Filter.Tendsto (fun n : ℕ ↦ ‖u n‖) Filter.atTop (nhds ‖L‖) := htend.norm
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_un_rpow : Filter.Tendsto (fun n : ℕ ↦ ‖u n‖ ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    simpa only [Real.rpow_zero] using (hnorm_u.rpow hinv (Or.inl hL_pos.ne'))
  have h_r_rpow : Filter.Tendsto (fun n : ℕ ↦ r ^ (-(m : ℝ) - (n : ℝ)⁻¹)) Filter.atTop
      (nhds (r ^ (-(m : ℝ)))) := by
    have hexp : Filter.Tendsto (fun n : ℕ ↦ -(m : ℝ) - (n : ℝ)⁻¹) Filter.atTop
        (nhds (-(m : ℝ))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    exact (Real.continuousAt_const_rpow hr.ne').tendsto.comp hexp
  have hmul :
      Filter.Tendsto (fun n : ℕ ↦ ‖u n‖ ^ ((n : ℝ)⁻¹) * r ^ (-(m : ℝ) - (n : ℝ)⁻¹)) Filter.atTop
        (nhds (r ^ (-(m : ℝ)))) := by
    simpa only [one_mul] using h_un_rpow.mul h_r_rpow
  have hrpow_lim :
      Filter.Tendsto (fun n : ℕ ↦ ‖v n‖ ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (r ^ (-(m : ℝ)))) := by
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnorm_eq : ‖u n‖ = r ^ (m * n + 1) * ‖v n‖ := by
      simp only [u, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hr_eq]
    have hv_eq : ‖v n‖ = ‖u n‖ * r ^ (-(m * n + 1 : ℤ)) := by
      rw [hnorm_eq, show -(m * n + 1 : ℤ) = -((m * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, mul_comm (r ^ (m * n + 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
    rw [hv_eq, Real.mul_rpow (norm_nonneg _) (zpow_nonneg hr.le _),
      ← Real.rpow_intCast r (-(m * n + 1 : ℤ)), ← Real.rpow_mul hr.le]
    congr 2
    push_cast
    field_simp [hn_ne]
    ring
  have hev_u : ∀ᶠ n : ℕ in Filter.atTop, u n ≠ 0 := htend.eventually_ne hL
  have hev_v : ∀ᶠ n : ℕ in Filter.atTop, v n ≠ 0 := by
    filter_upwards [hev_u] with n hn hv0
    exact hn (by simp [u, hv0])
  have hlog_lim :
      Filter.Tendsto (fun n : ℕ ↦ Real.log ‖v n‖ / (n : ℝ)) Filter.atTop
        (nhds (-(m : ℝ) * Real.log r)) := by
    have hr_pow_pos : 0 < r ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hr _
    have hlog_rpow := (Real.continuousAt_log hr_pow_pos.ne').tendsto.comp hrpow_lim
    rw [Function.comp_def, Real.log_rpow hr] at hlog_rpow
    refine hlog_rpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hev_v] with n _ hvn
    rw [Real.log_rpow (norm_pos_iff.mpr hvn), div_eq_inv_mul]
  exact ⟨hrpow_lim, hev_v, hlog_lim⟩

/-- Off the pole set $S = \mathrm{poleSet}(B)$, the normalized $n$-th roots
$\|P(D)^n(h)(z) / (mn)!\|^{1/n}$ are eventually bounded above. -/
theorem isBoundedUnder_norm_diffOp_iterate_ratEval_rpow (A : Polynomial ℂ) {B q : Polynomial ℂ}
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z : ℂ} (hz : z ∉ (poleSet B : Set ℂ)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ^
        ((n : ℝ)⁻¹)) := by
  set S : Finset ℂ := poleSet B
  have hS : S.Nonempty := poleSet_nonempty hB_monic hB_sep hB_deg
  have hzS : z ∉ S := by simpa only [Finset.mem_coe] using hz
  have hpsi_pos : 0 < poleDist S z := (poleDist_pos_iff hS).2 hzS
  set σ : ℝ := poleDist S z / 2
  have hσ : 0 < σ := half_pos hpsi_pos
  have hU : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
  have hcthick : Metric.cthickening σ ({z} : Set ℂ) ⊆ {w : ℂ | B.eval w ≠ 0} := by
    rw [Metric.cthickening_singleton z hσ.le, ← coe_poleSet_compl_eq hB_monic.ne_zero]
    intro w hw hwS
    rw [Finset.mem_coe] at hwS
    have h1 : ‖z - w‖ ≤ poleDist S z / 2 := by
      simpa only [σ, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have h2 : poleDist S z ≤ ‖z - w‖ := poleDist_le_norm_sub hwS
    linarith
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_diffOp_iterate_of_cthickening_subset hq hm hU (differentiableOn_ratEval A B)
      isCompact_singleton hσ hcthick
  set C : ℝ := (M + 1) * defectMajorantFun q σ
  have hC : 0 < C := mul_pos (by linarith) (defectMajorantFun_pos q σ)
  have hbound_lim :
      Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * σ ^ (-(q.natDegree : ℝ))) Filter.atTop
        (nhds (1 * σ ^ (-(q.natDegree : ℝ)))) :=
    (tendsto_const_rpow_inv_nat hC).mul tendsto_const_nhds
  refine ⟨1 * σ ^ (-(q.natDegree : ℝ)) + 1, ?_⟩
  have hlt : 1 * σ ^ (-(q.natDegree : ℝ)) < 1 * σ ^ (-(q.natDegree : ℝ)) + 1 := by linarith
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hbound_lim.eventually_le_const hlt)
  refine Filter.eventually_atTop.2 ⟨max K 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
  have hMn := hM n hn1 z (Set.mem_singleton z)
  have hle_C :
      ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ≤
        C * σ ^ (-(q.natDegree * n : ℤ)) :=
    hMn.trans (by
      rw [mul_right_comm M _ (defectMajorantFun q σ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (defectMajorantFun_nonneg q σ))
        (zpow_nonneg hσ.le _))
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle_C (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [rpow_inv_nat_of_nonneg_le hC.le hσ hn1] at hrpow
  exact hrpow.trans (hK n ((le_max_left K 1).trans hn))

/-- Pointwise $\limsup$ upper bound off $S$: for every $z \notin S = \mathrm{poleSet}(B)$,
$\limsup_{n \to \infty} \|P(D)^n(h)(z) / (mn)!\|^{1/n} \le \psi_S(z)^{-m}$. -/
theorem limsup_norm_diffOp_iterate_ratEval_rpow_le (A : Polynomial ℂ) {B q : Polynomial ℂ}
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z : ℂ} (hz : z ∉ (poleSet B : Set ℂ)) :
    Filter.limsup
      (fun n : ℕ ↦ ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ^
        ((n : ℝ)⁻¹)) Filter.atTop ≤
      (poleDist (poleSet B) z) ^ (-(q.natDegree : ℝ)) := by
  set S : Finset ℂ := poleSet B
  have hS : S.Nonempty := poleSet_nonempty hB_monic hB_sep hB_deg
  have hzS : z ∉ S := by simpa only [Finset.mem_coe] using hz
  have hpsi_pos : 0 < poleDist S z := (poleDist_pos_iff hS).2 hzS
  set u : ℕ → ℝ := fun n ↦
    ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ^ ((n : ℝ)⁻¹)
  have hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _⟩
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    hu_bdd_below.isCoboundedUnder_le
  have hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    isBoundedUnder_norm_diffOp_iterate_ratEval_rpow A hB_monic hB_sep hB_deg hq hm hz
  have hσ_le : ∀ σ : ℝ, 0 < σ → σ < poleDist S z →
      Filter.limsup u Filter.atTop ≤ σ ^ (-(q.natDegree : ℝ)) := by
    intro σ hσ hσ_lt
    have hU : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
    have hcthick : Metric.cthickening σ ({z} : Set ℂ) ⊆ {w : ℂ | B.eval w ≠ 0} := by
      rw [Metric.cthickening_singleton z hσ.le, ← coe_poleSet_compl_eq hB_monic.ne_zero]
      intro w hw hwS
      rw [Finset.mem_coe] at hwS
      have h1 : ‖z - w‖ ≤ σ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
      have h2 : poleDist S z ≤ ‖z - w‖ := poleDist_le_norm_sub hwS
      linarith
    obtain ⟨M, _, hM⟩ :=
      exists_cauchy_bound_diffOp_iterate_of_cthickening_subset hq hm hU
        (differentiableOn_ratEval A B) isCompact_singleton hσ hcthick
    set C : ℝ := (M + 1) * defectMajorantFun q σ
    have hC : 0 < C := mul_pos (by linarith) (defectMajorantFun_pos q σ)
    have hbound_lim :
        Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * σ ^ (-(q.natDegree : ℝ))) Filter.atTop
          (nhds (σ ^ (-(q.natDegree : ℝ)))) := by
      simpa only [one_mul] using (tendsto_const_rpow_inv_nat hC).mul tendsto_const_nhds
    refine (Filter.limsup_le_iff' hu_cobdd hu_bdd_above).2 fun y hy ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hbound_lim.eventually_le_const hy] with n hn hny
    have hle_C :
        ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ≤
          C * σ ^ (-(q.natDegree * n : ℤ)) :=
      (hM n hn z (Set.mem_singleton z)).trans (by
        rw [mul_right_comm M _ (defectMajorantFun q σ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (defectMajorantFun_nonneg q σ))
          (zpow_nonneg hσ.le _))
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle_C (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [rpow_inv_nat_of_nonneg_le hC.le hσ hn] at hrpow
    exact hrpow.trans hny
  have hcont : Filter.Tendsto (fun σ : ℝ ↦ σ ^ (-(q.natDegree : ℝ))) (𝓝[<] (poleDist S z))
      (nhds ((poleDist S z) ^ (-(q.natDegree : ℝ)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hpsi_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hpsi_pos] with σ hσ
  exact hσ_le σ hσ.1 hσ.2

/-- Sharp residue-exponential asymptotic on each open Voronoi cell: if $w_0 \in S$,
$z \in V_{w_0}^\circ$, and $z \neq w_0$, then
$(-1)^{mn}(z - w_0)^{mn + 1} (mn)!^{-1} P(D)^n(h)(z) \to \mathrm{Res}(h, w_0)
\exp(-(c_{m-1}/m)(z - w_0))$ as $n \to \infty$. -/
theorem tendsto_signed_pow_mul_diffOp_iterate_ratEval (A : Polynomial ℂ) {B q : Polynomial ℂ}
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    {w₀ z : ℂ} (hw₀ : w₀ ∈ poleSet B) (hz : z ∈ Metric.openVoronoiCell (poleSet B : Set ℂ) w₀)
    (hzw : z ≠ w₀) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
          (((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)))
      Filter.atTop
      (nhds (simplePoleResidue A B w₀ *
        Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * (z - w₀)))) := by
  set S : Finset ℂ := poleSet B
  obtain ⟨G, H, hGw₀, hG_iff, hdecomp⟩ :=
    exists_ratEval_simplePole_decomp A hB_monic hB_sep hw₀
  obtain ⟨η, hη, hball⟩ := exists_pos_closedBall_subset_compl_erase hw₀ hz
  have hz_not_mem : z ∉ S := notMem_poleSet_of_mem_openVoronoiCell_ne hz hzw
  set U : Set ℂ := ((S.erase w₀ : Finset ℂ) : Set ℂ)ᶜ
  set V : Set ℂ := (S : Set ℂ)ᶜ
  have hU_open : IsOpen U := (S.erase w₀).finite_toSet.isClosed.isOpen_compl
  have hV_open : IsOpen V := S.finite_toSet.isClosed.isOpen_compl
  have hzV : z ∈ V := by simpa only [V, Set.mem_compl_iff, Finset.mem_coe] using hz_not_mem
  have hV_eq : V = {w : ℂ | B.eval w ≠ 0} := coe_poleSet_compl_eq hB_monic.ne_zero
  set g : ℂ → ℂ := fun w ↦ H.eval w / (G.eval w₀ * G.eval w)
  have hg_diff : DifferentiableOn ℂ g U := by
    refine H.differentiableOn.div (DifferentiableOn.const_mul G.differentiableOn _) fun w hw ↦ ?_
    refine mul_ne_zero hGw₀ ((hG_iff w).2 ?_)
    simpa only [U, Set.mem_compl_iff, Finset.mem_coe] using hw
  have hVU : V ⊆ U := by
    intro w hw hw'
    rw [Finset.mem_coe] at hw'
    exact hw (Finset.mem_coe.2 (Finset.erase_subset w₀ S hw'))
  have hVw₀ : V ⊆ ({w₀} : Set ℂ)ᶜ := fun w hw hw' ↦ hw (Finset.mem_coe.2 (hw' ▸ hw₀))
  have hinv_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (w - w₀)⁻¹) ({w₀} : Set ℂ)ᶜ :=
    (differentiableOn_id.sub_const w₀).inv fun _ hw ↦ sub_ne_zero.mpr hw
  have hprin_diff :
      DifferentiableOn ℂ (fun w : ℂ ↦ simplePoleResidue A B w₀ * (w - w₀)⁻¹) ({w₀} : Set ℂ)ᶜ :=
    hinv_diff.const_mul _
  have hlin : ∀ n : ℕ,
      ((diffOp q)^[n] (ratEval A B)) z =
        simplePoleResidue A B w₀ * ((diffOp q)^[n] (fun w : ℂ ↦ (w - w₀)⁻¹)) z +
          ((diffOp q)^[n] g) z := by
    intro n
    have heq_V : Set.EqOn (ratEval A B)
        ((fun w : ℂ ↦ simplePoleResidue A B w₀ * (w - w₀)⁻¹) + g) V := fun w hw ↦
      hdecomp w (by simpa only [V, Set.mem_compl_iff, Finset.mem_coe] using hw)
    rw [diffOp_iterate_eq q hV_open (hV_eq ▸ differentiableOn_ratEval A B) n hzV,
      diffOp_congr_nhds (heq_V.eventuallyEq_of_mem (hV_open.mem_nhds hzV)),
      diffOp_add (q ^ n) hV_open (hprin_diff.mono hVw₀) (hg_diff.mono hVU) hzV,
      show (fun w : ℂ ↦ simplePoleResidue A B w₀ * (w - w₀)⁻¹) =
          simplePoleResidue A B w₀ • (fun w : ℂ ↦ (w - w₀)⁻¹) from rfl, diffOp_smul,
      ← diffOp_iterate_eq q isOpen_compl_singleton hinv_diff n hzw,
      ← diffOp_iterate_eq q hU_open hg_diff n (hVU hzV)]
  set σ : ℝ := poleDist S z + η
  have hdist_eq : poleDist S z = ‖z - w₀‖ := poleDist_eq_of_mem_openVoronoiCell hw₀ hz
  have hnorm_pos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hσ_pos : 0 < σ := by linarith [poleDist_nonneg S z]
  have hcthick : Metric.cthickening σ ({z} : Set ℂ) ⊆ U := by
    rw [Metric.cthickening_singleton z hσ_pos.le]
    exact hball
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_diffOp_iterate_of_cthickening_subset hq hm hU_open hg_diff
      isCompact_singleton hσ_pos hcthick
  have hmain :
      Filter.Tendsto
        (fun n : ℕ ↦
          simplePoleResidue A B w₀ *
            ((-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
              (((diffOp q)^[n] (fun w : ℂ ↦ (w - w₀)⁻¹)) z /
                ((q.natDegree * n).factorial : ℂ))))
        Filter.atTop
        (nhds (simplePoleResidue A B w₀ *
          Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * (z - w₀)))) :=
    tendsto_const_nhds.mul (tendsto_signed_pow_mul_diffOp_iterate_sub_inv hq hm hzw)
  have herr :
      Filter.Tendsto
        (fun n : ℕ ↦
          (-1 : ℂ) ^ (q.natDegree * n) * (z - w₀) ^ (q.natDegree * n + 1) *
            (((diffOp q)^[n] g) z / ((q.natDegree * n).factorial : ℂ)))
        Filter.atTop (nhds 0) := by
    set r : ℝ := ‖z - w₀‖ / σ
    have hr_nn : 0 ≤ r := div_nonneg hnorm_pos.le hσ_pos.le
    have hr_lt : r < 1 := (div_lt_one hσ_pos).2 (by linarith)
    have hrm_nn : 0 ≤ r ^ q.natDegree := pow_nonneg hr_nn _
    have hrm_lt : r ^ q.natDegree < 1 := pow_lt_one₀ hr_nn hr_lt (by omega)
    have h_geo :
        Filter.Tendsto (fun n : ℕ ↦ (‖z - w₀‖ * M * defectMajorantFun q σ) *
          (r ^ q.natDegree) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hrm_nn hrm_lt)
    refine squeeze_zero_norm' ?_ h_geo
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hMn := hM n hn z (Set.mem_singleton z)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc
      ‖z - w₀‖ ^ (q.natDegree * n + 1) *
          ‖((diffOp q)^[n] g) z / ((q.natDegree * n).factorial : ℂ)‖
        ≤ ‖z - w₀‖ ^ (q.natDegree * n + 1) *
            (M * σ ^ (-(q.natDegree * n : ℤ)) * defectMajorantFun q σ) :=
          mul_le_mul_of_nonneg_left hMn (by positivity)
      _ = (‖z - w₀‖ * M * defectMajorantFun q σ) * (r ^ q.natDegree) ^ n := by
          rw [show -(q.natDegree * n : ℤ) = -((q.natDegree * n : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, pow_succ', ← pow_mul r q.natDegree n, div_pow]
          field_simp [hσ_pos.ne']
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [hlin n, add_div, mul_div_assoc, mul_add]
  ring

private lemma openVoronoiCell_witness_of_notMem_union {B : Polynomial ℂ} (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    ∃ w₀ ∈ poleSet B,
      z ∈ Metric.openVoronoiCell (poleSet B : Set ℂ) w₀ ∧ z ≠ w₀ ∧
        0 < poleDist (poleSet B) z ∧ poleDist (poleSet B) z = ‖z - w₀‖ := by
  rw [Set.mem_union, not_or] at hz
  obtain ⟨hzV, hzS⟩ := hz
  have hS : (poleSet B).Nonempty := poleSet_nonempty hB_monic hB_sep hB_deg
  obtain ⟨w₀, ⟨hw₀, hz_cell⟩, _⟩ := (notMem_voronoiDiagram_iff_existsUnique hS).1 hzV
  have hzw : z ≠ w₀ := fun h ↦ hzS (Finset.mem_coe.2 (h ▸ hw₀))
  have hdist_eq : poleDist (poleSet B) z = ‖z - w₀‖ :=
    poleDist_eq_of_mem_openVoronoiCell hw₀ hz_cell
  have hdist_pos : 0 < poleDist (poleSet B) z :=
    (poleDist_pos_iff hS).2 (by simpa only [Finset.mem_coe] using hzS)
  exact ⟨w₀, hw₀, hz_cell, hzw, hdist_pos, hdist_eq⟩

private lemma diffOp_iterate_ratEval_asymp_of_notMem_union {A B q : Polynomial ℂ}
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree)
    (hq : q.Monic) (hm : 1 ≤ q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
        (fun n : ℕ ↦
          ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ^
            ((n : ℝ)⁻¹))
        Filter.atTop (nhds ((poleDist (poleSet B) z) ^ (-(q.natDegree : ℝ)))) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ) ≠ 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          Real.log ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ /
            (n : ℝ))
        Filter.atTop (nhds (-(q.natDegree : ℝ) * Real.log (poleDist (poleSet B) z))) := by
  obtain ⟨w₀, hw₀, hz_cell, hzw, hdist_pos, hdist_eq⟩ :=
    openVoronoiCell_witness_of_notMem_union hB_monic hB_sep hB_deg hz
  have hres_ne : simplePoleResidue A B w₀ ≠ 0 :=
    simplePoleResidue_ne_zero hcop hB_sep ((mem_poleSet_iff hB_monic.ne_zero).1 hw₀)
  have hL_ne : simplePoleResidue A B w₀ *
      Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * (z - w₀)) ≠ 0 :=
    mul_ne_zero hres_ne (Complex.exp_ne_zero _)
  exact asymp_extract_root_and_log hdist_pos hdist_eq hL_ne
    (tendsto_signed_pow_mul_diffOp_iterate_ratEval A hB_monic hB_sep hq hm hw₀ hz_cell hzw)

/-- Exact $n$-th root limit off $V_S \cup S$: for every $z \notin V_S \cup S$,
$\|P(D)^n(h)(z) / (mn)!\|^{1/n} \to \psi_S(z)^{-m}$ as $n \to \infty$. -/
theorem tendsto_norm_diffOp_iterate_ratEval_rpow {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ ^
        ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((poleDist (poleSet B) z) ^ (-(q.natDegree : ℝ)))) :=
  (diffOp_iterate_ratEval_asymp_of_notMem_union hcop hB_monic hB_sep hB_deg hq hm hz).1

/-- Eventual nonvanishing of $P(D)^n(h)(z)$ at every point $z \notin V_S \cup S$. -/
theorem eventually_diffOp_iterate_ratEval_ne_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    ∀ᶠ n : ℕ in Filter.atTop, ((diffOp q)^[n] (ratEval A B)) z ≠ 0 := by
  have hev :=
    (diffOp_iterate_ratEval_asymp_of_notMem_union hcop hB_monic hB_sep hB_deg hq hm hz).2.1
  filter_upwards [hev] with n hn h0
  rw [h0, zero_div] at hn
  exact hn rfl

/-- Eventual nonvanishing of the iterate numerator $\widetilde{A}_n(z)$ at every point
$z \notin V_S \cup S$. -/
theorem eventually_iterNum_eval_ne_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    ∀ᶠ n : ℕ in Filter.atTop, (iterNum q A B n).eval z ≠ 0 := by
  have hzB : B.eval z ≠ 0 := by
    rw [ne_eq, ← mem_poleSet_iff hB_monic.ne_zero]
    intro hmem
    exact hz (Set.mem_union_right _ (Finset.mem_coe.2 hmem))
  filter_upwards
    [eventually_diffOp_iterate_ratEval_ne_zero hcop hB_monic hB_sep hB_deg hq hm hz] with n hn
  rw [diffOp_iterate_ratEval q A B n hzB] at hn
  intro h0
  rw [h0, zero_div] at hn
  exact hn rfl

/-- Logarithmic growth limit off $V_S \cup S$: for every $z \notin V_S \cup S$,
$n^{-1} \log \|P(D)^n(h)(z) / (mn)!\| \to -m \log \psi_S(z)$ as $n \to \infty$. -/
theorem tendsto_log_norm_diffOp_iterate_ratEval_div_nat {A B q : Polynomial ℂ}
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree)
    (hq : q.Monic) (hm : 1 ≤ q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log ‖((diffOp q)^[n] (ratEval A B)) z / ((q.natDegree * n).factorial : ℂ)‖ /
          (n : ℝ))
      Filter.atTop (nhds (-(q.natDegree : ℝ) * Real.log (poleDist (poleSet B) z))) :=
  (diffOp_iterate_ratEval_asymp_of_notMem_union hcop hB_monic hB_sep hB_deg hq hm hz).2.2

end GrowthEstimate

/-! ### Exponential-rational Cauchy bounds and residue asymptotics -/

section ExpRatGrowth

/-- Uniform Cauchy derivative bound for $(A/B) e^T$ on any compact subset $K$ avoiding
`poleSet B`: there exist $C > 0$ and $\sigma > 0$ such that
$\|D^n((A/B) e^T)(z) / n!\| \le C\, \sigma^{-n}$ for all $n \in \mathbb{N}$ and $z \in K$. -/
theorem exists_uniform_bound_iteratedDeriv_ratEval_mul_exp_on_compact (A : Polynomial ℂ)
    {B : Polynomial ℂ} (T : Polynomial ℂ) (hB : B ≠ 0) {K : Set ℂ} (hK : IsCompact K)
    (hKS : K ⊆ (poleSet B : Set ℂ)ᶜ) :
    ∃ C > 0, ∃ σ > 0, ∀ n : ℕ, ∀ z ∈ K,
      ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z / (n.factorial : ℂ)‖ ≤
        C * σ ^ (-(n : ℤ)) := by
  set U : Set ℂ := {w : ℂ | B.eval w ≠ 0}
  have hU : IsOpen U := isOpen_compl_singleton.preimage B.continuous
  have hKU : K ⊆ U := by
    change K ⊆ {w : ℂ | B.eval w ≠ 0}
    rw [← coe_poleSet_compl_eq hB]
    exact hKS
  have hf_diff : DifferentiableOn ℂ (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) U :=
    (differentiableOn_ratEval A B).mul T.differentiableOn.cexp
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  set σ : ℝ := δ / 2
  have hσ : 0 < σ := half_pos hδ
  have hcthick : Metric.cthickening σ K ⊆ U :=
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hthick
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_iteratedDeriv_of_cthickening_subset hf_diff hK hσ hcthick
  refine ⟨M + 1, by linarith, σ, hσ, fun n z hz ↦ ?_⟩
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac_pos]
  calc
    ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z‖
      ≤ n.factorial * M / σ ^ n := hM n z hz
    _ = M * σ ^ (-(n : ℤ)) * n.factorial := by
        rw [zpow_neg, zpow_natCast]; ring
    _ ≤ (M + 1) * σ ^ (-(n : ℤ)) * n.factorial := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hσ.le _)) hfac_pos.le

/-- Sharp residue asymptotic for $(A/B) e^T$ on open Voronoi cells: if $w_0 \in S$,
$z \in V_{w_0}^\circ$, and $z \neq w_0$, then
$(-1)^n (z - w_0)^{n + 1} (n!)^{-1} D^n((A/B) e^T)(z) \to \mathrm{Res}(A/B, w_0) e^{T(w_0)}$
as $n \to \infty$. -/
theorem tendsto_signed_pow_mul_iteratedDeriv_ratEval_mul_exp (A : Polynomial ℂ) {B : Polynomial ℂ}
    (T : Polynomial ℂ) (hB_monic : B.Monic) (hB_sep : B.Separable) {w₀ z : ℂ}
    (hw₀ : w₀ ∈ poleSet B) (hz : z ∈ Metric.openVoronoiCell (poleSet B : Set ℂ) w₀)
    (hzw : z ≠ w₀) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (z - w₀) ^ (n + 1) *
          (iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
            (n.factorial : ℂ)))
      Filter.atTop (nhds (simplePoleResidue A B w₀ * Complex.exp (T.eval w₀))) := by
  set S : Finset ℂ := poleSet B
  obtain ⟨G, H, hGw₀, hG_iff, hdecomp⟩ :=
    exists_ratEval_simplePole_decomp A hB_monic hB_sep hw₀
  obtain ⟨η, hη, hball⟩ := exists_pos_closedBall_subset_compl_erase hw₀ hz
  have hz_not_mem : z ∉ S := notMem_poleSet_of_mem_openVoronoiCell_ne hz hzw
  set U : Set ℂ := ((S.erase w₀ : Finset ℂ) : Set ℂ)ᶜ
  set V : Set ℂ := (S : Set ℂ)ᶜ
  have hU_open : IsOpen U := (S.erase w₀).finite_toSet.isClosed.isOpen_compl
  have hV_open : IsOpen V := S.finite_toSet.isClosed.isOpen_compl
  have hzV : z ∈ V := by simpa only [V, Set.mem_compl_iff, Finset.mem_coe] using hz_not_mem
  have hVU : V ⊆ U := by
    intro w hw hw'
    rw [Finset.mem_coe] at hw'
    exact hw (Finset.mem_coe.2 (Finset.erase_subset w₀ S hw'))
  have hVw₀ : V ⊆ ({w₀} : Set ℂ)ᶜ := fun w hw hw' ↦ hw (Finset.mem_coe.2 (hw' ▸ hw₀))
  set expT : ℂ → ℂ := fun w ↦ Complex.exp (T.eval w)
  have hexpT_diff : Differentiable ℂ expT := T.differentiable.cexp
  have hdslope_diff : Differentiable ℂ (dslope expT w₀) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hexpT_diff.differentiableOn)
  set g : ℂ → ℂ := fun w ↦
    simplePoleResidue A B w₀ * dslope expT w₀ w + (H.eval w / (G.eval w₀ * G.eval w)) * expT w
  have hg_diff : DifferentiableOn ℂ g U := by
    refine (hdslope_diff.differentiableOn.const_mul _).add ?_
    refine DifferentiableOn.mul ?_ hexpT_diff.differentiableOn
    refine H.differentiableOn.div (DifferentiableOn.const_mul G.differentiableOn _) fun w hw ↦ ?_
    refine mul_ne_zero hGw₀ ((hG_iff w).2 ?_)
    simpa only [U, Set.mem_compl_iff, Finset.mem_coe] using hw
  have hprin_diff :
      DifferentiableOn ℂ (fun w : ℂ ↦ simplePoleResidue A B w₀ * expT w₀ * (w - w₀)⁻¹)
        ({w₀} : Set ℂ)ᶜ :=
    ((differentiableOn_id.sub_const w₀).inv fun _ hw ↦ sub_ne_zero.mpr hw).const_mul _
  have heq_V : Set.EqOn (fun w ↦ ratEval A B w * expT w)
      ((fun w : ℂ ↦ simplePoleResidue A B w₀ * expT w₀ * (w - w₀)⁻¹) + g) V := by
    intro w hw
    have hwS : w ∉ S := by simpa only [V, Set.mem_compl_iff, Finset.mem_coe] using hw
    have hw_ne : w ≠ w₀ := fun h ↦ hwS (h ▸ hw₀)
    simp only [Pi.add_apply, g, dslope_of_ne _ hw_ne, slope_def_field]
    rw [hdecomp w hwS]
    have hsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hw_ne
    field_simp [hsub_ne]
    ring
  have hlin : ∀ n : ℕ,
      iteratedDeriv n (fun w ↦ ratEval A B w * expT w) z =
        simplePoleResidue A B w₀ * expT w₀ *
            iteratedDeriv n (fun w : ℂ ↦ (w - w₀)⁻¹) z +
          iteratedDeriv n g z := by
    intro n
    have hprin_at :
        ContDiffAt ℂ n (fun w : ℂ ↦ simplePoleResidue A B w₀ * expT w₀ * (w - w₀)⁻¹) z :=
      ((hprin_diff.contDiffOn isOpen_compl_singleton).contDiffWithinAt (hVw₀ hzV)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hzw)
    have hg_at : ContDiffAt ℂ n g z :=
      ((hg_diff.contDiffOn hU_open).contDiffWithinAt (hVU hzV)).contDiffAt
        (hU_open.mem_nhds (hVU hzV))
    rw [(heq_V.eventuallyEq_of_mem (hV_open.mem_nhds hzV)).iteratedDeriv_eq n,
      iteratedDeriv_add hprin_at hg_at, iteratedDeriv_const_mul_field]
  set σ : ℝ := poleDist S z + η
  have hdist_eq : poleDist S z = ‖z - w₀‖ := poleDist_eq_of_mem_openVoronoiCell hw₀ hz
  have hnorm_pos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hσ_pos : 0 < σ := by linarith [poleDist_nonneg S z]
  have hcthick : Metric.cthickening σ ({z} : Set ℂ) ⊆ U := by
    rw [Metric.cthickening_singleton z hσ_pos.le]
    exact hball
  obtain ⟨M, hM0, hM⟩ :=
    exists_cauchy_bound_iteratedDeriv_of_cthickening_subset hg_diff isCompact_singleton
      hσ_pos hcthick
  have hmain_const : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (z - w₀) ^ (n + 1) *
          (simplePoleResidue A B w₀ * expT w₀ *
            iteratedDeriv n (fun w : ℂ ↦ (w - w₀)⁻¹) z / (n.factorial : ℂ)) =
        simplePoleResidue A B w₀ * expT w₀ := by
    intro n
    rw [iteratedDeriv_sub_inv n hzw,
      show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw
    have hpow_ne : (z - w₀) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hne
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℂ) ^ n * (z - w₀) ^ (n + 1) *
          (simplePoleResidue A B w₀ * expT w₀ *
            ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ((z - w₀) ^ (n + 1))⁻¹) / (n.factorial : ℂ))
        = (simplePoleResidue A B w₀ * expT w₀) *
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            ((z - w₀) ^ (n + 1) * ((z - w₀) ^ (n + 1))⁻¹) *
            ((n.factorial : ℂ) / (n.factorial : ℂ)) := by ring
      _ = simplePoleResidue A B w₀ * expT w₀ := by
          rw [hsign, mul_inv_cancel₀ hpow_ne, div_self hfac_ne, mul_one, mul_one, mul_one]
  have herr :
      Filter.Tendsto
        (fun n : ℕ ↦
          (-1 : ℂ) ^ n * (z - w₀) ^ (n + 1) * (iteratedDeriv n g z / (n.factorial : ℂ)))
        Filter.atTop (nhds 0) := by
    set r : ℝ := ‖z - w₀‖ / σ
    have hr_nn : 0 ≤ r := div_nonneg hnorm_pos.le hσ_pos.le
    have hr_lt : r < 1 := (div_lt_one hσ_pos).2 (by linarith)
    have h_geo : Filter.Tendsto (fun n : ℕ ↦ (‖z - w₀‖ * M) * r ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
    refine squeeze_zero_norm' ?_ h_geo
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hMn := hM n z (Set.mem_singleton z)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_natCast]
    calc
      ‖z - w₀‖ ^ (n + 1) * (‖iteratedDeriv n g z‖ / (n.factorial : ℝ))
        ≤ ‖z - w₀‖ ^ (n + 1) * ((n.factorial * M / σ ^ n) / (n.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMn hfac_pos.le)
            (by positivity)
      _ = (‖z - w₀‖ * M) * r ^ n := by
          rw [pow_succ', div_pow]
          field_simp [hσ_pos.ne', hfac_pos.ne']
  have hsum := (tendsto_const_nhds (x := simplePoleResidue A B w₀ * expT w₀)).add herr
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [hlin n, add_div, mul_add, hmain_const n]

private lemma iteratedDeriv_ratEval_mul_exp_asymp_of_notMem_union {A B : Polynomial ℂ}
    (T : Polynomial ℂ) (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable)
    (hB_deg : 1 ≤ B.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
        (fun n : ℕ ↦
          ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
            (n.factorial : ℂ)‖ ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds ((poleDist (poleSet B) z)⁻¹)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
          (n.factorial : ℂ) ≠ 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          Real.log
            ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
              (n.factorial : ℂ)‖ /
            (n : ℝ))
        Filter.atTop (nhds (-Real.log (poleDist (poleSet B) z))) := by
  obtain ⟨w₀, hw₀, hz_cell, hzw, hdist_pos, hdist_eq⟩ :=
    openVoronoiCell_witness_of_notMem_union hB_monic hB_sep hB_deg hz
  have hres_ne : simplePoleResidue A B w₀ ≠ 0 :=
    simplePoleResidue_ne_zero hcop hB_sep ((mem_poleSet_iff hB_monic.ne_zero).1 hw₀)
  have hL_ne : simplePoleResidue A B w₀ * Complex.exp (T.eval w₀) ≠ 0 :=
    mul_ne_zero hres_ne (Complex.exp_ne_zero _)
  have htend :
      Filter.Tendsto
        (fun n : ℕ ↦
          (-1 : ℂ) ^ (1 * n) * (z - w₀) ^ (1 * n + 1) *
            (iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
              (n.factorial : ℂ)))
        Filter.atTop (nhds (simplePoleResidue A B w₀ * Complex.exp (T.eval w₀))) := by
    simpa only [one_mul] using
      tendsto_signed_pow_mul_iteratedDeriv_ratEval_mul_exp A T hB_monic hB_sep hw₀ hz_cell hzw
  have h_all := asymp_extract_root_and_log hdist_pos hdist_eq hL_ne htend
  refine ⟨?_, h_all.2.1, ?_⟩
  · simpa only [Nat.cast_one, Real.rpow_neg_one] using h_all.1
  · simpa only [Nat.cast_one, neg_mul, one_mul] using h_all.2.2

/-- Exact $n$-th root limit for $(A/B) e^T$ off $V_S \cup S$:
$\|D^n((A/B) e^T)(z) / n!\|^{1/n} \to \psi_S(z)^{-1}$ as $n \to \infty$. -/
theorem tendsto_norm_iteratedDeriv_ratEval_mul_exp_rpow {A B : Polynomial ℂ} (T : Polynomial ℂ)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z / (n.factorial : ℂ)‖ ^
          ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((poleDist (poleSet B) z)⁻¹)) :=
  (iteratedDeriv_ratEval_mul_exp_asymp_of_notMem_union T hcop hB_monic hB_sep hB_deg hz).1

/-- Eventual nonvanishing of $D^n((A/B) e^T)(z)$ at every point $z \notin V_S \cup S$. -/
theorem eventually_iteratedDeriv_ratEval_mul_exp_ne_zero {A B : Polynomial ℂ} (T : Polynomial ℂ)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z ≠ 0 := by
  have hev :=
    (iteratedDeriv_ratEval_mul_exp_asymp_of_notMem_union T hcop hB_monic hB_sep hB_deg hz).2.1
  filter_upwards [hev] with n hn h0
  rw [h0, zero_div] at hn
  exact hn rfl

/-- Eventual nonvanishing of the exponential-rational derivative numerator $E_n(z)$ at every point
$z \notin V_S \cup S$. -/
theorem eventually_expDerivNum_eval_ne_zero {A B : Polynomial ℂ} (T : Polynomial ℂ)
    (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 1 ≤ B.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    ∀ᶠ n : ℕ in Filter.atTop, (expDerivNum A B T n).eval z ≠ 0 := by
  have hzB : B.eval z ≠ 0 := by
    rw [ne_eq, ← mem_poleSet_iff hB_monic.ne_zero]
    intro hmem
    exact hz (Set.mem_union_right _ (Finset.mem_coe.2 hmem))
  filter_upwards
    [eventually_iteratedDeriv_ratEval_mul_exp_ne_zero T hcop hB_monic hB_sep hB_deg hz] with n hn
  rw [iteratedDeriv_ratEval_mul_exp A B T n hzB] at hn
  intro h0
  rw [h0, zero_div, zero_mul] at hn
  exact hn rfl

/-- Logarithmic growth limit for $(A/B) e^T$ off $V_S \cup S$:
$n^{-1} \log \|D^n((A/B) e^T)(z) / n!\| \to -\log \psi_S(z)$ as $n \to \infty$. -/
theorem tendsto_log_norm_iteratedDeriv_ratEval_mul_exp_div_nat {A B : Polynomial ℂ}
    (T : Polynomial ℂ) (hcop : IsCoprime A B) (hB_monic : B.Monic) (hB_sep : B.Separable)
    (hB_deg : 1 ≤ B.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log
          ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
            (n.factorial : ℂ)‖ /
          (n : ℝ))
      Filter.atTop (nhds (-Real.log (poleDist (poleSet B) z))) :=
  (iteratedDeriv_ratEval_mul_exp_asymp_of_notMem_union T hcop hB_monic hB_sep hB_deg hz).2.2

end ExpRatGrowth

end Papers.arxiv_2604_05189

end
