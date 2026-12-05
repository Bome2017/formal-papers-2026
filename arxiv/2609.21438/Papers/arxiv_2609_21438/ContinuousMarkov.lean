module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_21438.DirichletMarkov
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Continuous-Time Dirichlet Markov Process and Theorem 1

Subsection 2.2 of J. Fransson and A. P. Sowa (`arXiv:2609.21438v1`, lines 230–316):
`\label{Markov_t}`, global uniqueness, repaired `\label{bound_S_N_t_expl}` + counterexample
(`erratum_partialSum_unshifted_bound`), and **Theorem 1**.
-/

@[expose] public section
open Filter InformationTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_21438

section ContinuousProcess
private theorem one_sub_exp_neg_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
private theorem one_sub_exp_neg_lt (t : ℝ) : 1 - Real.exp (-t) < 1 :=
  sub_lt_self 1 (Real.exp_pos (-t))
private theorem pmf_toReal_le_one {α : Type*} (P : PMF α) (a : α) : (P a).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one a)
private theorem neg_log_pmf_nn {α : Type*} (P : PMF α) (a : α) : 0 ≤ -Real.log (P a).toReal :=
  neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg (pmf_toReal_le_one P a))
private theorem summable_succ_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k :=
  ((hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).summable.add
    (summable_geometric_of_lt_one hq0 hq1)).congr fun k ↦ by push_cast; ring
private theorem hasSum_geomWeight {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ Real.exp (-t) * (1 - Real.exp (-t)) ^ k) 1 := by
  simpa [sub_sub_cancel, mul_inv_cancel₀ (Real.exp_pos (-t)).ne'] using (hasSum_geometric_of_lt_one
    (one_sub_exp_neg_nn ht) (one_sub_exp_neg_lt t)).mul_left (Real.exp (-t))
/-- Geometric distribution on $\mathbb{N}$ with weights $w_k(t) = e^{-t} (1 - e^{-t})^k$. -/
noncomputable def geomPMF (t : ℝ) (ht : 0 ≤ t) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (Real.exp (-t) * (1 - Real.exp (-t)) ^ k), (show ∑' k, ENNReal.ofReal
      (Real.exp (-t) * (1 - Real.exp (-t)) ^ k) = 1 by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.exp_pos (-t)).le
        (pow_nonneg (one_sub_exp_neg_nn ht) k)) (hasSum_geomWeight ht).summable,
      (hasSum_geomWeight ht).tsum_eq, ENNReal.ofReal_one]) ▸ CompleteLattice.summable.hasSum⟩
@[simp] theorem geomPMF_apply {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    geomPMF t ht k = ENNReal.ofReal (Real.exp (-t) * (1 - Real.exp (-t)) ^ k) := rfl
theorem geomPMF_apply_toReal {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (geomPMF t ht k).toReal = Real.exp (-t) * (1 - Real.exp (-t)) ^ k :=
  ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos (-t)).le (pow_nonneg (one_sub_exp_neg_nn ht) k))
theorem geomPMF_zero : geomPMF 0 le_rfl = PMF.pure 0 := by ext k; cases k <;> simp
/-- Explicit global solution $P(t)$ of `\label{Markov_t}` (geometric mixture for $t \ge 0$). -/
noncomputable def contProcess (P₀ : PMF ℕ+) (t : ℝ) : PMF ℕ+ :=
  if ht : 0 ≤ t then (geomPMF t ht).bind fun k ↦ discreteIterate P₀ (k + 1) else P₀
theorem contProcess_of_nonneg (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    contProcess P₀ t = (geomPMF t ht).bind fun k ↦ discreteIterate P₀ (k + 1) := dite_eq_left ht
@[simp] theorem contProcess_zero (P₀ : PMF ℕ+) : contProcess P₀ 0 = P₀ := by
  rw [contProcess_of_nonneg P₀ le_rfl, geomPMF_zero, PMF.pure_bind, discreteIterate_one]
private theorem hasSum_pmf_toReal_local (P : PMF ℕ+) : HasSum (fun n : ℕ+ ↦ (P n).toReal) 1 :=
  (show ∑' n : ℕ+, (P n).toReal = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun n ↦ P.apply_ne_top n), P.tsum_coe, ENNReal.toReal_one]) ▸
    (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum
/-- Total probability mass conservation: $\sum_{n \ge 1} p_n(t) = 1$. -/
theorem tsum_contProcess_toReal (P₀ : PMF ℕ+) (t : ℝ) :
    ∑' n : ℕ+, (contProcess P₀ t n).toReal = 1 := (hasSum_pmf_toReal_local _).tsum_eq
private theorem summable_geom_iter (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    Summable fun k : ℕ ↦ (1 - Real.exp (-t)) ^ k * (discreteIterate P₀ (k + 1) n).toReal :=
  .of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (one_sub_exp_neg_nn ht) k) ENNReal.toReal_nonneg)
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg (one_sub_exp_neg_nn ht) k) (pmf_toReal_le_one _ n))
    (summable_geometric_of_lt_one (one_sub_exp_neg_nn ht) (one_sub_exp_neg_lt t))
/-- Series representation of `contProcess P₀ t` for $t \ge 0$. -/
theorem contProcess_apply_toReal (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    (contProcess P₀ t n).toReal = Real.exp (-t) *
      ∑' k : ℕ, (1 - Real.exp (-t)) ^ k * (discreteIterate P₀ (k + 1) n).toReal := by
  rw [contProcess_of_nonneg P₀ ht, PMF.bind_apply,
    ENNReal.tsum_toReal_eq fun k ↦ ENNReal.mul_ne_top ((geomPMF t ht).apply_ne_top k)
      ((discreteIterate P₀ (k + 1)).apply_ne_top n), ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [ENNReal.toReal_mul, geomPMF_apply_toReal ht k, mul_assoc]
private def antidiagEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun z := ⟨z.1 + z.2, ⟨z.1, Nat.lt_succ_of_le (Nat.le_add_right z.1 z.2)⟩⟩
  left_inv := fun ⟨_, ⟨_, hj⟩⟩ ↦ Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj))
    ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv := fun ⟨j, k⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left j k)
/-- Series representation of the self-convolution $(P(t) \star P(t))_n$ for $t \ge 0$. -/
theorem dirichletConv_contProcess_self_toReal (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    (dirichletConv (contProcess P₀ t) (contProcess P₀ t) n).toReal =
      Real.exp (-t) * Real.exp (-t) * ∑' k : ℕ,
        ((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ k * (discreteIterate P₀ (k + 2) n).toReal := by
  have hr_nn := one_sub_exp_neg_nn ht; let G := geomPMF t ht; let I := discreteIterate P₀
  have hanti : dirichletConv (contProcess P₀ t) (contProcess P₀ t) n =
      ∑' m : ℕ, ENNReal.ofReal (Real.exp (-t) * Real.exp (-t) *
        ((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m) * I (m + 2) n := by
    have hbind : dirichletConv (contProcess P₀ t) (contProcess P₀ t) n =
        ∑' z : ℕ × ℕ, G z.1 * G z.2 * I (z.1 + z.2 + 2) n := by
      rw [dirichletConv_apply, contProcess_of_nonneg P₀ ht, Finset.sum_congr rfl fun d _ ↦ (by
          rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right, tsum_prod']
          exact tsum_congr fun j ↦ by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring :
          (G.bind fun k ↦ I (k + 1)) d.toPNat' * (G.bind fun k ↦ I (k + 1)) ((n : ℕ) / d).toPNat' =
          ∑' z : ℕ × ℕ, G z.1 * G z.2 *
            (I (z.1 + 1) d.toPNat' * I (z.2 + 1) ((n : ℕ) / d).toPNat')),
        ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      exact tsum_congr fun ⟨j, k⟩ ↦ by rw [← Finset.mul_sum, ← dirichletConv_apply,
        ← discreteIterate_add, show j + 1 + (k + 1) = j + k + 2 by omega]
    rw [hbind, ← antidiagEquiv.tsum_eq, tsum_sigma']
    refine tsum_congr fun m ↦ ?_; rw [tsum_fintype]
    have hterm : ∀ j : Fin (m + 1), G j.1 * G (m - j.1) * I (j.1 + (m - j.1) + 2) n =
        ENNReal.ofReal (Real.exp (-t) * Real.exp (-t) * (1 - Real.exp (-t)) ^ m) *
          I (m + 2) n := fun j ↦ by
      have hjm := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)
      rw [hjm, show G j.1 = _ from rfl, show G (m - j.1) = _ from rfl, geomPMF_apply,
        geomPMF_apply, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; rw [show (1 - Real.exp (-t)) ^ m = (1 - Real.exp (-t)) ^ j.1 *
        (1 - Real.exp (-t)) ^ (m - j.1) by rw [← pow_add, hjm]]; ring
    simp_rw [antidiagEquiv, Equiv.coe_fn_mk, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1; rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  rw [hanti, ENNReal.tsum_toReal_eq fun m ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((I (m + 2)).apply_ne_top n), ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
private theorem hasDerivAt_powerSeries_unit {a : ℕ → ℝ} (ha : ∀ k, ‖a k‖ ≤ 1)
    {x : ℝ} (hx : |x| < 1) : HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, y ^ k * a k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k * a (k + 1)) x := by
  let R : ℝ := (1 + |x|) / 2
  have hR : 0 ≤ R ∧ R < 1 ∧ |x| < R := ⟨by dsimp [R]; positivity, by dsimp [R]; linarith,
    by dsimp [R]; linarith⟩
  have hxmem : x ∈ Metric.ball (0 : ℝ) R := by simpa [Metric.mem_ball, Real.dist_eq] using hR.2.2
  have hu : Summable fun k : ℕ ↦ (k : ℝ) * R ^ (k - 1) :=
    (summable_nat_add_iff 1).mp (summable_succ_mul_pow hR.1 hR.2.1)
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖(k : ℝ) * y ^ (k - 1) * a k‖ ≤ (k : ℝ) * R ^ (k - 1) := fun k y hy ↦ by
    rw [norm_mul, norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ha k) (by positivity)).trans <| by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hy : |y| < R).le _) (Nat.cast_nonneg _)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (y₀ := (0 : ℝ)) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun k y _ ↦ (hasDerivAt_pow k y).mul_const (a k))
    hg' (Metric.mem_ball_self (lt_of_le_of_lt (abs_nonneg x) hR.2.2))
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; rw [zero_pow hk, zero_mul]) hxmem
  rwa [(Summable.of_norm_bounded hu fun k ↦ hg' k x hxmem).tsum_eq_zero_add,
    Nat.cast_zero, zero_mul, zero_mul, zero_add] at hderiv
/-- Domain ODE valid on $[0, \infty)$ including $t = 0$. -/
theorem hasDerivWithinAt_contProcess (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    HasDerivWithinAt (fun s ↦ (contProcess P₀ s n).toReal)
      ((dirichletConv (contProcess P₀ t) (contProcess P₀ t) n).toReal -
        (contProcess P₀ t n).toReal) (Set.Ici 0) t := by
  have hF := hasDerivAt_powerSeries_unit (a := fun k ↦ (discreteIterate P₀ (k + 1) n).toReal)
    (fun k ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact pmf_toReal_le_one _ n)
    (by rw [abs_of_nonneg (one_sub_exp_neg_nn ht)]; exact one_sub_exp_neg_lt t)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hu : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
  convert ((hexp.fun_mul (hF.comp t hu)).hasDerivWithinAt (s := Set.Ici 0)).congr
    (fun s hs ↦ contProcess_apply_toReal P₀ hs n) (contProcess_apply_toReal P₀ ht n) using 1
  rw [contProcess_apply_toReal P₀ ht n, dirichletConv_contProcess_self_toReal P₀ ht n]
  dsimp only [Function.comp_apply]; ring
/-- Continuous-time Markov ODE:
$\frac{d}{dt} p_n(t) = (P(t)\star P(t))_n - p_n(t)$ for $t > 0$. -/
theorem hasDerivAt_contProcess (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t) (n : ℕ+) :
    HasDerivAt (fun s ↦ (contProcess P₀ s n).toReal)
      ((dirichletConv (contProcess P₀ t) (contProcess P₀ t) n).toReal -
        (contProcess P₀ t n).toReal) t :=
  (hasDerivWithinAt_contProcess P₀ ht.le n).hasDerivAt (Ici_mem_nhds ht)
/-- Lower-triangular finite truncation ODE. -/
theorem hasDerivAt_contProcess_truncation (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t)
    (N : ℕ) (n : ℕ+) (hn : (n : ℕ) ≤ N) :
    HasDerivAt (fun s ↦ (contProcess P₀ s n).toReal)
      ((∑ j ∈ Finset.range N, dirichletMatrix (contProcess P₀ t) n j.succPNat *
          (contProcess P₀ t j.succPNat).toReal) - (contProcess P₀ t n).toReal) t := by
  simpa [dirichletConv_toReal_truncation (contProcess P₀ t) (contProcess P₀ t) N n hn] using
    hasDerivAt_contProcess P₀ ht n
private theorem eq_zero_of_hasDerivWithinAt_mul {T M : ℝ} (hT : 0 ≤ T) {D a : ℝ → ℝ}
    (hD0 : D 0 = 0) (hD : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt D (a t * D t) (Set.Ici 0) t)
    (ha : ∀ t ∈ Set.Icc 0 T, a t ≤ M) : ∀ t ∈ Set.Icc 0 T, D t = 0 := by
  have hDc : ContinuousOn D (Set.Icc 0 T) := fun t ht ↦
    (hD t ht).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (f := fun t ↦ Real.exp (-2 * M * t) * D t ^ 2)
    (f' := fun t ↦ Real.exp (-2 * M * t) * (2 * (a t - M) * D t ^ 2))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hDc.pow 2))
    (fun t ht ↦ by
      have hD' : HasDerivWithinAt D (a t * D t) (interior (Set.Icc 0 T)) t :=
        (hD t (interior_subset ht)).mono (interior_subset.trans Set.Icc_subset_Ici_self)
      have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-2 * M * s))
          ((-2 * M) * Real.exp (-2 * M * t)) (interior (Set.Icc 0 T)) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-2 * M)).exp).hasDerivWithinAt
      convert hexp.fun_mul (by simpa [pow_one] using hD'.fun_pow 2) using 1; ring)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [ha t (interior_subset ht)]) (sq_nonneg _)))
  intro t ht; exact sq_eq_zero_iff.mp <| (mul_eq_zero.mp (le_antisymm
    (by simpa [hD0] using hg_anti ⟨le_rfl, hT⟩ ht ht.1)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))).resolve_left (Real.exp_pos _).ne'
/-- **Global uniqueness for `\label{Markov_t}`**: any solution $Q(t, n)$ on $[0, \infty)$ with
$Q(0, n) = P_0(n)$ agrees identically with `contProcess P₀` on $[0, \infty)$. -/
theorem eq_contProcess_of_ode (P₀ : PMF ℕ+) (Q : ℝ → ℕ+ → ℝ)
    (hQ0 : ∀ n : ℕ+, Q 0 n = (P₀ n).toReal)
    (hQode : ∀ t ≥ 0, ∀ n : ℕ+, HasDerivWithinAt (fun s ↦ Q s n)
      ((∑ d ∈ (n : ℕ).divisors, Q t d.toPNat' * Q t ((n : ℕ) / d).toPNat') - Q t n)
      (Set.Ici 0) t) : ∀ t ≥ 0, ∀ n : ℕ+, Q t n = (contProcess P₀ t n).toReal := by
  intro t ht n
  induction hnm : (n : ℕ) using Nat.strong_induction_on generalizing n t with
  | ind m ih =>
    let P : ℝ → ℕ+ → ℝ := fun s k ↦ (contProcess P₀ s k).toReal
    have hD0 : Q 0 n - P 0 n = 0 := by simp [P, hQ0]
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (((show ContinuousOn
          (fun s ↦ Q s 1) (Set.Icc 0 t) from fun s hs ↦ (hQode s hs.1 1).continuousWithinAt.mono
          Set.Icc_subset_Ici_self).add (fun s hs ↦ (hasDerivWithinAt_contProcess P₀
          hs.1 1).continuousWithinAt.mono Set.Icc_subset_Ici_self)).sub continuousOn_const)
      refine sub_eq_zero.mp (eq_zero_of_hasDerivWithinAt_mul (D := fun s ↦ Q s 1 - P s 1)
        (a := fun s ↦ Q s 1 + P s 1 - 1) ht hD0 (fun s hs ↦ ?_)
        (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
        t ⟨ht, le_rfl⟩)
      have hQs := hQode s hs.1 1; have hPs := hasDerivWithinAt_contProcess P₀ hs.1 1
      rw [dirichletConv_apply_toReal] at hPs
      simp only [PNat.val_ofNat, show (1 : ℕ).divisors = {1} by decide, Finset.sum_singleton,
        Nat.div_one, show Nat.toPNat' 1 = 1 from rfl] at hQs hPs
      convert hQs.sub hPs using 1; ring
    · have hn_gt : 1 < (n : ℕ) := lt_of_le_of_ne n.pos (fun h ↦ hn1 (PNat.eq h.symm))
      refine sub_eq_zero.mp (eq_zero_of_hasDerivWithinAt_mul (D := fun s ↦ Q s n - P s n)
        (a := fun s ↦ 2 * P s 1 - 1) ht hD0 (fun s hs ↦ ?_) (M := 1)
        (fun s _ ↦ by linarith [pmf_toReal_le_one (contProcess P₀ s) 1]) t ⟨ht, le_rfl⟩)
      have hQs := hQode s hs.1 n; have hPs := hasDerivWithinAt_contProcess P₀ hs.1 n
      rw [dirichletConv_apply_toReal] at hPs
      have hsum_diff : (∑ d ∈ (n : ℕ).divisors, Q s d.toPNat' * Q s ((n : ℕ) / d).toPNat') -
          (∑ d ∈ (n : ℕ).divisors, P s d.toPNat' * P s ((n : ℕ) / d).toPNat') =
          2 * P s 1 * (Q s n - P s n) := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr n.ne_zero),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hn_gt.ne.symm, Nat.mem_divisors_self _ n.ne_zero⟩),
          Finset.sum_eq_zero fun d hd ↦ ?_, add_zero, Nat.div_one, Nat.div_self n.pos,
          PNat.coe_toPNat', show Nat.toPNat' 1 = 1 from rfl, ih 1 (hnm ▸ hn_gt) s hs.1 1 rfl]
        · ring
        · have ⟨hdn, hd'⟩ := Finset.mem_erase.mp hd; have ⟨hd1, hdm⟩ := Finset.mem_erase.mp hd'
          have hdvd := Nat.dvd_of_mem_divisors hdm; have hd_p := Nat.pos_of_mem_divisors hdm
          rw [ih d (hnm ▸ lt_of_le_of_ne (Nat.le_of_dvd n.pos hdvd) hdn) s hs.1 d.toPNat'
              (PNat.toPNat'_coe hd_p),
            ih ((n : ℕ) / d) (hnm ▸ Nat.div_lt_self n.pos (lt_of_le_of_ne hd_p (Ne.symm hd1)))
              s hs.1 ((n : ℕ) / d).toPNat'
              (PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) hd_p)), sub_self]
      convert hQs.sub hPs using 1; linarith
end ContinuousProcess

section LogisticAndPartialSums
/-- Reversed-time logistic ODE: $\frac{d}{dt} p_1 = p_1^2 - p_1$. -/
theorem hasDerivAt_contProcess_one (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (contProcess P₀ s 1).toReal)
      ((contProcess P₀ t 1).toReal ^ 2 - (contProcess P₀ t 1).toReal) t := by
  simpa [dirichletConv_apply_one, ENNReal.toReal_mul, sq] using hasDerivAt_contProcess P₀ ht 1
/-- Stationary vacuum solution: if $P_0(1) = 1$, then $P(t) = \delta_1$ for all $t$. -/
theorem contProcess_one_eq_one {P₀ : PMF ℕ+} (h1 : P₀ 1 = 1) (t : ℝ) :
    contProcess P₀ t = PMF.pure 1 := by
  have hP0 : P₀ = PMF.pure 1 := by
    ext m; by_cases hm : m = 1
    · subst hm; simp [h1]
    · simp [(P₀.apply_eq_zero_iff m).mpr (by simp [(P₀.apply_eq_one_iff 1).mp h1, hm]), hm]
  have hiter : ∀ k : ℕ, discreteIterate P₀ k = PMF.pure 1 := fun k ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [discreteIterate_succ, ih, hP0, dirichletConv_pure_one_left]
  by_cases ht : 0 ≤ t
  · rw [contProcess_of_nonneg P₀ ht]; simp_rw [hiter]; exact PMF.bind_const _ _
  · rw [contProcess, dite_eq_right ht, hP0]
private theorem discreteIterate_apply_one (P₀ : PMF ℕ+) (k : ℕ) :
    (discreteIterate P₀ k 1).toReal = (P₀ 1).toReal ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [discreteIterate_succ, dirichletConv_apply_one, ENNReal.toReal_mul, ih, pow_succ']
/-- Explicit logistic solution: $p_1(t) = (1 + (p_1(0)^{-1} - 1) e^t)^{-1}$. -/
theorem contProcess_one_of_pos {P₀ : PMF ℕ+} (h0 : 0 < (P₀ 1).toReal) {t : ℝ} (ht : 0 ≤ t) :
    (contProcess P₀ t 1).toReal = 1 / (1 + ((P₀ 1).toReal⁻¹ - 1) * Real.exp t) := by
  set p := (P₀ 1).toReal; have hp1 := pmf_toReal_le_one P₀ 1
  have hrp_lt : (1 - Real.exp (-t)) * p < 1 :=
    (mul_le_of_le_one_right (one_sub_exp_neg_nn ht) hp1).trans_lt (one_sub_exp_neg_lt t)
  rw [contProcess_apply_toReal P₀ ht 1,
    show (fun k : ℕ ↦ (1 - Real.exp (-t)) ^ k * (discreteIterate P₀ (k + 1) 1).toReal) =
      fun k : ℕ ↦ p * ((1 - Real.exp (-t)) * p) ^ k from funext fun k ↦ by
        rw [discreteIterate_apply_one, pow_succ', mul_pow]; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (one_sub_exp_neg_nn ht) h0.le) hrp_lt,
    eq_div_iff (by have := (one_le_inv₀ h0).mpr hp1; nlinarith [Real.exp_pos t] :
      1 + (p⁻¹ - 1) * Real.exp t ≠ 0),
    show Real.exp (-t) * (p * (1 - (1 - Real.exp (-t)) * p)⁻¹) * (1 + (p⁻¹ - 1) * Real.exp t) =
      (Real.exp (-t) * p * (1 + (p⁻¹ - 1) * Real.exp t)) / (1 - (1 - Real.exp (-t)) * p) by
        rw [div_eq_mul_inv]; ring, div_eq_one_iff_eq (sub_pos.mpr hrp_lt).ne', Real.exp_neg]
  field_simp [h0.ne', (Real.exp_pos t).ne']; ring
/-- Exponential lower bound: $p_k(t) \ge p_k(0) e^{-t}$ for $t \ge 0$. -/
theorem contProcess_ge_mul_exp_neg (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (k : ℕ+) :
    (P₀ k).toReal * Real.exp (-t) ≤ (contProcess P₀ t k).toReal := by
  rw [contProcess_apply_toReal P₀ ht k, mul_comm (P₀ k).toReal]
  have hle := (summable_geom_iter P₀ ht k).le_tsum 0 fun m _ ↦
    mul_nonneg (pow_nonneg (one_sub_exp_neg_nn ht) m) ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_left (by simpa using hle) (Real.exp_pos (-t)).le
/-- Strict positivity propagates to all $t \ge 0$. -/
theorem contProcess_pos_of_pos {P₀ : PMF ℕ+} (hpos : ∀ n : ℕ+, 0 < (P₀ n).toReal)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) : 0 < (contProcess P₀ t n).toReal :=
  lt_of_lt_of_le (mul_pos (hpos n) (Real.exp_pos (-t))) (contProcess_ge_mul_exp_neg P₀ ht n)
/-- Derivative of the partial sum $S_N(t)$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_partialSum_contProcess (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    HasDerivWithinAt (fun s ↦ partialSum (contProcess P₀ s) N)
      (partialSum (dirichletConv (contProcess P₀ t) (contProcess P₀ t)) N -
        partialSum (contProcess P₀ t) N) (Set.Ici 0) t := by
  simp_rw [partialSum_def, ← Finset.sum_sub_distrib]
  exact HasDerivWithinAt.fun_sum fun j _ ↦ hasDerivWithinAt_contProcess P₀ ht j.succPNat
/-- Derivative of the partial sum $S_N(t)$ for $t > 0$. -/
theorem hasDerivAt_partialSum_contProcess (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    HasDerivAt (fun s ↦ partialSum (contProcess P₀ s) N)
      (partialSum (dirichletConv (contProcess P₀ t) (contProcess P₀ t)) N -
        partialSum (contProcess P₀ t) N) t :=
  (hasDerivWithinAt_partialSum_contProcess P₀ ht.le N).hasDerivAt (Ici_mem_nhds ht)
/-- Differential inequality: $\frac{d}{dt} S_N(t) \le S_N(t)^2 - S_N(t)$. -/
theorem hasDerivAt_partialSum_contProcess_le (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ partialSum (contProcess P₀ s) N) d t ∧
      d ≤ partialSum (contProcess P₀ t) N ^ 2 - partialSum (contProcess P₀ t) N :=
  ⟨_, hasDerivAt_partialSum_contProcess P₀ ht N, by
    have := partialSum_dirichletConv_le (contProcess P₀ t) (contProcess P₀ t) N
    rw [← sq] at this; linarith⟩
/-- Derivative-value form of `\label{bound_S_N_t}`. -/
theorem deriv_partialSum_contProcess_le (P₀ : PMF ℕ+) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    deriv (fun s ↦ partialSum (contProcess P₀ s) N) t ≤
      partialSum (contProcess P₀ t) N ^ 2 - partialSum (contProcess P₀ t) N := by
  obtain ⟨_, hd, hle⟩ := hasDerivAt_partialSum_contProcess_le P₀ ht N; rwa [hd.deriv]
private theorem discreteIterate_pow_ge (P₀ : PMF ℕ+) (m : ℕ+) (k : ℕ) :
    (P₀ m) ^ k ≤ discreteIterate P₀ k (m ^ k) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', pow_succ', discreteIterate_succ, dirichletConv_apply_eq_tsum]
    exact (mul_le_mul_of_nonneg_left ih zero_le).trans (by simpa using le_tsum (fun z : ℕ+ × ℕ+ ↦
      if z.1 * z.2 = m * m ^ k then P₀ z.1 * discreteIterate P₀ k z.2 else 0) (m, m ^ k))
/-- Whenever $p_1(0) < 1$, for every $t > 0$ the distribution $P(t)$ has infinite support. -/
theorem contProcess_support_infinite {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1)
    {t : ℝ} (ht : 0 < t) : (contProcess P₀ t).support.Infinite := by
  obtain ⟨m, hm_gt, hm_ne⟩ : ∃ m : ℕ+, 1 < (m : ℕ) ∧ P₀ m ≠ 0 := by
    by_contra hall; push Not at hall
    have h1eq : P₀ 1 = 1 := (tsum_eq_single 1 fun m hm ↦
      hall m (lt_of_le_of_ne m.pos (fun h ↦ hm (PNat.eq h.symm)))).symm.trans P₀.tsum_coe
    simp [h1eq] at h1
  refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ m ^ (k + 1)) fun i j hij ↦
    Nat.succ.inj <| Nat.pow_right_injective hm_gt (by
      simpa [PNat.pow_coe] using congrArg PNat.val hij)).mono ?_
  rintro _ ⟨k, rfl⟩; change contProcess P₀ t (m ^ (k + 1)) ≠ 0
  rw [contProcess_of_nonneg P₀ ht.le, PMF.bind_apply]
  have hw := ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos (-t))
    (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) k))
  have hp := lt_of_lt_of_le (ENNReal.pow_pos (pos_iff_ne_zero.mpr hm_ne) (k + 1))
    (discreteIterate_pow_ge P₀ m (k + 1))
  exact ne_of_gt <| lt_of_lt_of_le (ENNReal.mul_pos hw.ne' hp.ne')
    (le_tsum (fun j ↦ geomPMF t ht.le j * discreteIterate P₀ (j + 1) (m ^ (k + 1))) k)
/-- Instantaneous infinite support (Sec. 2.2, line 290): $S_N(t) < 1$ for $t > 0$. -/
theorem partialSum_contProcess_lt_one {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1)
    {t : ℝ} (ht : 0 < t) (N : ℕ) : partialSum (contProcess P₀ t) N < 1 :=
  partialSum_lt_one_of_infinite_support (contProcess P₀ t) (contProcess_support_infinite h1 ht) N
/-- Zero-mass persistence: if $S_N(\varepsilon) = 0$ ($\varepsilon > 0$), then $S_N(t) = 0$. -/
theorem partialSum_contProcess_eq_zero_of_eq_zero {P₀ : PMF ℕ+} {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (h0 : partialSum (contProcess P₀ ε) N = 0) {t : ℝ} (ht : 0 ≤ t) :
    partialSum (contProcess P₀ t) N = 0 := by
  have hzero_P0 : partialSum P₀ N = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by
    rw [← h0, partialSum_def, partialSum_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ contProcess_ge_mul_exp_neg P₀ hε.le j.succPNat)
    (Real.exp_pos (-ε))) (partialSum_nonneg P₀ N)
  refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [contProcess_apply_toReal P₀ ht j.succPNat]
  have hterm : ∀ k : ℕ, (discreteIterate P₀ (k + 1) j.succPNat).toReal = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      (le_antisymm ((partialSum_discreteIterate_le P₀ N (k + 1)).trans (by rw [hzero_P0]; simp))
        (partialSum_nonneg _ N)) j hj
  simp [hterm]
/-- **Repaired explicit partial-sum bound** (repairing `\label{bound_S_N_t_expl}`, line 293,
`arXiv:2609.21438v1`): for $0 < \varepsilon \le t$ and $S_N(\varepsilon) > 0$,
$S_N(t) \le \frac{1}{1 + (S_N(\varepsilon)^{-1} - 1) e^{t - \varepsilon}}$. -/
theorem partialSum_contProcess_le_shifted {P₀ : PMF ℕ+} {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t)
    (N : ℕ) (hSε : 0 < partialSum (contProcess P₀ ε) N) :
    partialSum (contProcess P₀ t) N ≤
      1 / (1 + ((partialSum (contProcess P₀ ε) N)⁻¹ - 1) * Real.exp (t - ε)) := by
  let S s := partialSum (contProcess P₀ s) N
  let R s := partialSum (dirichletConv (contProcess P₀ s) (contProcess P₀ s)) N
  have hS_c : ContinuousOn S (Set.Icc ε t) := fun u hu ↦
    (hasDerivAt_partialSum_contProcess P₀ (hε.trans_le hu.1) N).continuousAt.continuousWithinAt
  have hS_pos : ∀ s ∈ Set.Icc ε t, 0 < S s := fun s hs ↦ pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (Real.exp_pos ε) hSε) <|
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ε t) (f' := fun u ↦ Real.exp u * R u)
        (Real.continuous_exp.continuousOn.mul hS_c) (fun u hu ↦ by
          convert ((Real.hasDerivAt_exp u).fun_mul (hasDerivAt_partialSum_contProcess P₀
            (hε.trans_le (interior_subset hu).1) N)).hasDerivWithinAt using 1; dsimp [S, R]; ring)
        (fun u _ ↦ mul_nonneg (Real.exp_pos u).le (partialSum_nonneg _ N)))
        ⟨le_rfl, hεt⟩ hs hs.1) (Real.exp_pos s).le
  have hh_mono : MonotoneOn (fun s ↦ Real.exp (-s) * ((S s)⁻¹ - 1)) (Set.Icc ε t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ε t)
      (f' := fun u ↦ Real.exp (-u) / S u ^ 2 * (S u ^ 2 - R u))
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((hS_c.inv₀ fun u hu ↦ (hS_pos u hu).ne').sub continuousOn_const))
      (fun u hu ↦ by
        have huI := interior_subset hu
        have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_neg u).exp
        have hi : HasDerivAt (fun s ↦ (S s)⁻¹ - 1) (-(R u - S u) / S u ^ 2) u := by
          simpa using ((hasDerivAt_partialSum_contProcess P₀
            (hε.trans_le huI.1) N).inv (hS_pos u huI).ne').sub_const (1 : ℝ)
        convert (he.mul hi).hasDerivWithinAt using 1; field_simp [(hS_pos u huI).ne']; ring)
      (fun u _ ↦ mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) <| sub_nonneg.mpr <| by
        rw [sq]; exact partialSum_dirichletConv_le (contProcess P₀ u) (contProcess P₀ u) N)
  have h1 := mul_le_mul_of_nonneg_left (hh_mono ⟨le_rfl, hεt⟩ ⟨hεt, le_rfl⟩ hεt) (Real.exp_pos t).le
  rw [show Real.exp t * (Real.exp (-ε) * ((S ε)⁻¹ - 1)) = ((S ε)⁻¹ - 1) * Real.exp (t - ε) by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring,
    show Real.exp t * (Real.exp (-t) * ((S t)⁻¹ - 1)) = (S t)⁻¹ - 1 by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]] at h1
  rw [one_div, le_inv_comm₀ (hS_pos t ⟨hεt, le_rfl⟩) (by
    have := sub_nonneg.mpr ((one_le_inv₀ hSε).mpr (partialSum_le_one _ N)); positivity)]; linarith
/-- **Counterexample to unshifted `\label{bound_S_N_t_expl}`** (Sec. 2.2, line 293,
`arXiv:2609.21438v1`): for $P_0 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, $N = 1$,
$\varepsilon = 1$, $t = 1$, $1 / (1 + (S_1(1)^{-1} - 1) e^1) < S_1(1)$. -/
theorem erratum_partialSum_unshifted_bound :
    ∃ P₀ : PMF ℕ+, ¬ IsPointMass P₀ ∧ (P₀ 1).toReal < 1 ∧ 0 < (P₀ 1).toReal ∧
      1 / (1 + ((partialSum (contProcess P₀ 1) 1)⁻¹ - 1) * Real.exp 1) <
        partialSum (contProcess P₀ 1) 1 := by
  let f : ℕ+ → ℝ≥0∞ := fun m ↦ if m = 1 ∨ m = 2 then 2⁻¹ else 0
  let P₀ : PMF ℕ+ := ⟨f, (show ∑ m ∈ ({1, 2} : Finset ℕ+), f m = 1 by
      rw [Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2)]; simp [f, ENNReal.inv_two_add_inv_two]) ▸
    hasSum_sum_of_ne_finset_zero (s := ({1, 2} : Finset ℕ+)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [f, hm.1, hm.2]⟩
  have hP1 : (P₀ 1).toReal = 1 / 2 := by change (f 1).toReal = 1 / 2; simp [f]
  have hS1 : 0 < partialSum (contProcess P₀ 1) 1 :=
    (show partialSum (contProcess P₀ 1) 1 = (contProcess P₀ 1 1).toReal by
      simp [partialSum_def]; rfl) ▸ lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos (-1)))
      (contProcess_ge_mul_exp_neg P₀ zero_le_one 1)
  have hc := sub_pos.mpr ((one_lt_inv₀ hS1).mpr (partialSum_contProcess_lt_one (by linarith)
    zero_lt_one 1))
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨P₀, fun ⟨k, hk⟩ ↦ (not_le_of_gt (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)))
    (hk ▸ (show f k ≤ 2⁻¹ by dsimp [f]; split_ifs <;> simp)), by linarith, by linarith, ?_⟩
  rw [one_div, inv_lt_comm₀ (by positivity) hS1]; nlinarith
end LogisticAndPartialSums

section Theorem1Entropy
private theorem negMulLog_pmf_nn {α : Type*} (P : PMF α) (a : α) :
    0 ≤ -(P a).toReal * Real.log (P a).toReal := by
  nlinarith [ENNReal.toReal_nonneg (a := P a), neg_log_pmf_nn P a]
private theorem ofReal_negMulLog_eq_mul {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ENNReal.ofReal (-a.toReal * Real.log a.toReal) = a * ENNReal.ofReal (-Real.log a.toReal) := by
  rw [show -a.toReal * Real.log a.toReal = a.toReal * (-Real.log a.toReal) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]
private theorem pmf_bind_ge_term (G : PMF ℕ) (Q : ℕ → PMF ℕ+) (k : ℕ) (n : ℕ+) :
    (G k).toReal * (Q k n).toReal ≤ (G.bind Q n).toReal :=
  ENNReal.toReal_mul.symm ▸ ENNReal.toReal_mono ((G.bind Q).apply_ne_top n)
    (le_tsum (fun j ↦ G j * Q j n) k)
/-- Finiteness of Shannon entropy for `geomPMF t ht`. -/
theorem pmfShannonEntropy_geomPMF_ne_top {t : ℝ} (ht : 0 ≤ t) :
    pmfShannonEntropy (geomPMF t ht) ≠ ⊤ := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [geomPMF_zero, pmfShannonEntropy_pure]; exact ENNReal.zero_ne_top
  · set r := 1 - Real.exp (-t)
    have hr_pos : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
    have hs : Summable fun k : ℕ ↦ -(geomPMF t ht k).toReal * Real.log (geomPMF t ht k).toReal :=
      (((hasSum_geomWeight ht).summable.mul_left t).add
        (((hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by
          rw [Real.norm_of_nonneg hr_pos.le]; exact one_sub_exp_neg_lt t)).summable.mul_left
          (Real.exp (-t))).mul_left (-Real.log r))).congr fun k ↦ by
        rw [geomPMF_apply_toReal ht k, Real.log_mul (Real.exp_pos (-t)).ne' (pow_pos hr_pos k).ne',
          Real.log_pow, Real.log_exp]; ring
    rw [pmfShannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ negMulLog_pmf_nn _ k) hs]
    exact ENNReal.ofReal_ne_top
private theorem pmfShannonEntropy_discreteIterate_le (P₀ : PMF ℕ+) (m : ℕ) :
    pmfShannonEntropy (discreteIterate P₀ m) ≤ (m : ℝ≥0∞) * pmfShannonEntropy P₀ := by
  induction m with | zero => simp | succ m ih =>
    exact (pmfShannonEntropy_dirichletConv_le_add P₀ _).trans <|
      (add_le_add_right ih _).trans_eq (by push_cast; ring)
private theorem shannonEntropyReal_discreteIterate_le {P₀ : PMF ℕ+}
    (hfin : pmfShannonEntropy P₀ ≠ ⊤) (m : ℕ) :
    shannonEntropyReal (discreteIterate P₀ m) ≤ (m : ℝ) * shannonEntropyReal P₀ := by
  simpa [shannonEntropyReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hfin)
      (pmfShannonEntropy_discreteIterate_le P₀ m)
private theorem pmfShannonEntropy_bind_le (G : PMF ℕ) (Q : ℕ → PMF ℕ+) :
    pmfShannonEntropy (G.bind Q) ≤
      pmfShannonEntropy G + ∑' k : ℕ, G k * pmfShannonEntropy (Q k) := by
  let P := G.bind Q; rw [pmfShannonEntropy_def]
  have hpt : ∀ n : ℕ+, ENNReal.ofReal (-(P n).toReal * Real.log (P n).toReal) ≤
      ∑' k : ℕ, (Q k n * ENNReal.ofReal (-(G k).toReal * Real.log (G k).toReal) +
        G k * ENNReal.ofReal (-(Q k n).toReal * Real.log (Q k n).toReal)) := fun n ↦ by
    by_cases hPn : P n = 0; · simp [hPn]
    rw [ofReal_negMulLog_eq_mul (P.apply_ne_top n)]
    conv_lhs => arg 1; change ∑' k : ℕ, G k * Q k n
    rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun k ↦ ?_
    by_cases hG : G k = 0; · simp [hG]
    by_cases hQ : Q k n = 0; · simp [hQ]
    have hGp := ENNReal.toReal_pos hG (G.apply_ne_top k)
    have hQp := ENNReal.toReal_pos hQ ((Q k).apply_ne_top n)
    have hlog := Real.log_le_log (mul_pos hGp hQp) (pmf_bind_ge_term G Q k n)
    rw [Real.log_mul hGp.ne' hQp.ne'] at hlog
    have hle : ENNReal.ofReal (-Real.log (P n).toReal) ≤
        ENNReal.ofReal (-Real.log (G k).toReal) + ENNReal.ofReal (-Real.log (Q k n).toReal) := by
      rw [← ENNReal.ofReal_add (neg_log_pmf_nn G k) (neg_log_pmf_nn (Q k) n)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq <| by
      rw [ofReal_negMulLog_eq_mul (G.apply_ne_top k),
        ofReal_negMulLog_eq_mul ((Q k).apply_ne_top n)]; ring
  exact (tsum_le_tsum hpt).trans_eq <| tsum_comm.trans <| by
    simp_rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, (Q _).tsum_coe, one_mul,
      ← pmfShannonEntropy_def]
/-- Finiteness of Shannon entropy along the continuous-time process for all $t \ge 0$. -/
theorem pmfShannonEntropy_contProcess_ne_top {P₀ : PMF ℕ+}
    (hfin : pmfShannonEntropy P₀ ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    pmfShannonEntropy (contProcess P₀ t) ≠ ⊤ := by
  rw [contProcess_of_nonneg P₀ ht]; have hr := one_sub_exp_neg_nn ht
  have hs := (summable_succ_mul_pow hr (one_sub_exp_neg_lt t)).mul_left (Real.exp (-t))
  have hmean : ∑' k : ℕ, geomPMF t ht k * ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    rw [show (∑' k : ℕ, geomPMF t ht k * ((k + 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal
      (∑' k : ℕ, Real.exp (-t) * (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ k)) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
      exact tsum_congr fun k ↦ by rw [geomPMF_apply, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨pmfShannonEntropy_geomPMF_ne_top ht,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hmean hfin) (by
      rw [← ENNReal.tsum_mul_right]; exact tsum_le_tsum fun k ↦ by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pmfShannonEntropy_discreteIterate_le P₀ (k + 1)) zero_le)⟩)
    (pmfShannonEntropy_bind_le (geomPMF t ht) fun k ↦ discreteIterate P₀ (k + 1))
private theorem pmfShannonEntropy_bind_ge (G : PMF ℕ) (Q : ℕ → PMF ℕ+)
    (hQfin : ∀ k, pmfShannonEntropy (Q k) ≠ ⊤) (hfin : pmfShannonEntropy (G.bind Q) ≠ ⊤) :
    ∑' k : ℕ, G k * pmfShannonEntropy (Q k) ≤ pmfShannonEntropy (G.bind Q) := by
  let P := G.bind Q; have hsP := (pmfShannonEntropy_ne_top_iff_summable P).mp hfin
  refine (tsum_le_tsum fun k : ℕ ↦ ?_).trans_eq <| tsum_comm.trans <| by
    rw [pmfShannonEntropy_def]; exact tsum_congr fun n ↦ by
      rw [ENNReal.tsum_mul_right]; exact (ofReal_negMulLog_eq_mul (P.apply_ne_top n)).symm
  by_cases hGk : G k = 0; · simp [hGk]
  have hGp := ENNReal.toReal_pos hGk (G.apply_ne_top k)
  have hnn_c : ∀ n : ℕ+, 0 ≤ -(Q k n).toReal * Real.log (P n).toReal := fun n ↦ by
    nlinarith [ENNReal.toReal_nonneg (a := Q k n), neg_log_pmf_nn P n]
  have hs_c : Summable fun n : ℕ+ ↦ -(Q k n).toReal * Real.log (P n).toReal :=
    .of_nonneg_of_le hnn_c (fun n ↦ by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pmf_bind_ge_term G Q k n) (neg_log_pmf_nn P n)) (inv_nonneg.mpr hGp.le)
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hGp.ne', one_mul] at h2
      rw [Real.negMulLog]; linarith) (hsP.mul_left (G k).toReal⁻¹)
  have hle : pmfShannonEntropy (Q k) ≤
      ∑' n : ℕ+, Q k n * ENNReal.ofReal (-Real.log (P n).toReal) := by
    rw [← ENNReal.ofReal_toReal (hQfin k), ← shannonEntropyReal_def,
      shannonEntropy_eq_tsum_negMulLog (hQfin k)]
    refine (ENNReal.ofReal_le_ofReal <| gibbs_inequality (Q k) (fun n ↦ (P n).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (hasSum_pmf_toReal_local P).summable
      (hasSum_pmf_toReal_local P).tsum_eq.le (fun n hQn ↦ ENNReal.toReal_pos (ne_of_gt <|
        lt_of_lt_of_le (ENNReal.mul_pos hGk hQn) (le_tsum (fun j ↦ G j * Q j n) k))
        (P.apply_ne_top n)) hs_c).trans_eq <| (ENNReal.ofReal_tsum_of_nonneg hnn_c hs_c).trans <|
      tsum_congr fun n ↦ by
        rw [show -(Q k n).toReal * Real.log (P n).toReal =
          (Q k n).toReal * (-Real.log (P n).toReal) by ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((Q k).apply_ne_top n)]
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq <| by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
/-- For any non-point-mass finite-entropy $P_0$, $E(P(t)) > E(P_0)$ for all $t > 0$. -/
theorem shannonEntropyReal_contProcess_gt_initial {P₀ : PMF ℕ+}
    (hnm : ¬ IsPointMass P₀) (hfin : pmfShannonEntropy P₀ ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    shannonEntropyReal P₀ < shannonEntropyReal (contProcess P₀ t) := by
  have hle_iter : ∀ k : ℕ, pmfShannonEntropy P₀ ≤ pmfShannonEntropy (discreteIterate P₀ (k + 1)) :=
    fun k ↦ by induction k with | zero => simp | succ k ih =>
      exact ih.trans ((le_max_right _ _).trans (pmfShannonEntropy_dirichletConv_ge_max P₀ _))
  have hlt2 : pmfShannonEntropy P₀ < pmfShannonEntropy (discreteIterate P₀ 2) := by
    simpa [discreteIterate_succ, discreteIterate_one] using lt_of_le_of_ne
      ((le_max_left _ _).trans (pmfShannonEntropy_dirichletConv_ge_max P₀ P₀))
      (fun heq ↦ ((pmfShannonEntropy_dirichletConv_eq_max_iff P₀ P₀ hfin hfin).mp
        (by simpa using heq.symm)).elim hnm hnm)
  have hE : pmfShannonEntropy P₀ = ∑' k : ℕ, geomPMF t ht.le k * pmfShannonEntropy P₀ := by
    rw [ENNReal.tsum_mul_right, (geomPMF t ht.le).tsum_coe, one_mul]
  have hfin_t := pmfShannonEntropy_contProcess_ne_top hfin ht.le
  refine ENNReal.toReal_strict_mono hfin_t ?_; rw [contProcess_of_nonneg P₀ ht.le] at hfin_t ⊢
  refine lt_of_lt_of_le ?_ (pmfShannonEntropy_bind_ge (geomPMF t ht.le) _
    (fun k ↦ pmfShannonEntropy_discreteIterate_ne_top hfin (k + 1)) hfin_t)
  conv_lhs => rw [hE]
  exact ENNReal.tsum_lt_tsum (i := 1) (hE ▸ hfin)
    (fun k ↦ mul_le_mul_of_nonneg_left (hle_iter k) zero_le)
    (by simpa [mul_comm] using ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (mul_pos
      (Real.exp_pos (-t)) (by simpa using sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr ht))))).ne' ((geomPMF t ht.le).apply_ne_top 1) hlt2)
private theorem summable_majorant {P₀ : PMF ℕ+} (hfin : pmfShannonEntropy P₀ ≠ ⊤)
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hc_sum : Summable fun k ↦ c k * ((α + β * k) + ((k + 1 : ℕ) : ℝ) * shannonEntropyReal P₀)) :
    ∃ U : ℕ+ → ℝ, Summable U ∧ ∀ n : ℕ+, HasSum (fun k ↦ c k *
      ((α + β * k) * (discreteIterate P₀ (k + 1) n).toReal +
        Real.negMulLog (discreteIterate P₀ (k + 1) n).toReal)) (U n) := by
  let f n k := c k * ((α + β * k) * (discreteIterate P₀ (k + 1) n).toReal +
    Real.negMulLog (discreteIterate P₀ (k + 1) n).toReal)
  have hf_nn : ∀ n k, 0 ≤ f n k := fun n k ↦ mul_nonneg (hc_nn k) (add_nonneg
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (negMulLog_pmf_nn _ n))
  let V : ℕ+ → ℝ≥0∞ := fun n ↦ ∑' k : ℕ, ENNReal.ofReal (f n k)
  have hV_sum : ∑' n : ℕ+, V n ≠ ⊤ := by
    rw [show ∑' n : ℕ+, V n = ∑' k : ℕ, ∑' n : ℕ+, ENNReal.ofReal (f n k) from tsum_comm]
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| (tsum_le_tsum fun k ↦ ?_).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc_nn k) (add_nonneg (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))) hc_sum).symm
    have hfk := pmfShannonEntropy_discreteIterate_ne_top hfin (k + 1)
    have hs1 := (hasSum_pmf_toReal_local (discreteIterate P₀ (k + 1))).summable.mul_left (α + β * k)
    have hs2 := (pmfShannonEntropy_ne_top_iff_summable (discreteIterate P₀ (k + 1))).mp hfk
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n k) ((hs1.add hs2).mul_left (c k))]
    exact ENNReal.ofReal_le_ofReal <| (show ∑' n : ℕ+, f n k = c k * ((α + β * k) +
      shannonEntropyReal (discreteIterate P₀ (k + 1))) by
      change ∑' n : ℕ+, c k * _ = _; rw [tsum_mul_left, hs1.tsum_add hs2, tsum_mul_left,
        (hasSum_pmf_toReal_local _).tsum_eq, mul_one, ← shannonEntropy_eq_tsum_negMulLog hfk]) ▸
      mul_le_mul_of_nonneg_left (add_le_add_right (shannonEntropyReal_discreteIterate_le hfin _) _)
        (hc_nn k)
  refine ⟨fun n ↦ (V n).toReal, ENNReal.summable_toReal hV_sum, fun n ↦ ?_⟩
  have hs_n : Summable (f n) := (ENNReal.summable_toReal (ne_top_of_le_ne_top hV_sum
    (le_tsum V n))).congr fun k ↦ ENNReal.toReal_ofReal (hf_nn n k)
  dsimp only; rw [show (V n).toReal = ∑' k, f n k by
    change (∑' k, ENNReal.ofReal (f n k)).toReal = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (hf_nn n) hs_n,
      ENNReal.toReal_ofReal (tsum_nonneg (hf_nn n))]]; exact hs_n.hasSum
private theorem term_log_bound {p₀ p b q₀ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 < q₀) (m : ℕ)
    (hle : Real.exp (-b) * q₀ ^ m * p₀ ≤ p) :
    p₀ * (-Real.log p) ≤ (b + (m : ℝ) * (-Real.log q₀)) * p₀ + Real.negMulLog p₀ := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_pos; · simp [Real.negMulLog]
  have hlog := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos (-b)) (pow_pos hq₀ m)) hp₀_pos) hle
  rw [Real.log_mul (mul_pos (Real.exp_pos (-b)) (pow_pos hq₀ m)).ne' hp₀_pos.ne',
    Real.log_mul (Real.exp_pos (-b)).ne' (pow_pos hq₀ m).ne', Real.log_exp, Real.log_pow] at hlog
  rw [Real.negMulLog]; nlinarith
/-- Dominated term-by-term derivative of Shannon entropy. -/
theorem hasDerivAt_shannonEntropyReal_contProcess {P₀ : PMF ℕ+}
    (hpos : ∀ n : ℕ+, 0 < (P₀ n).toReal) (hfin : pmfShannonEntropy P₀ ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ shannonEntropyReal (contProcess P₀ s))
      (∑' k : ℕ+, -((dirichletConv (contProcess P₀ t) (contProcess P₀ t) k).toReal -
          (contProcess P₀ t k).toReal) * Real.log (contProcess P₀ t k).toReal) t ∧
    Summable (fun k : ℕ+ ↦ -(dirichletConv (contProcess P₀ t) (contProcess P₀ t) k).toReal *
      Real.log (contProcess P₀ t k).toReal) := by
  let P s := contProcess P₀ s; let R s := dirichletConv (P s) (P s)
  let p s n := (P s n).toReal; let r s n := (R s n).toReal
  let I m n := (discreteIterate P₀ (m + 1) n).toReal
  let a := t / 2; let b := 3 * t / 2; let q₀ := 1 - Real.exp (-a); let q₁ := 1 - Real.exp (-b)
  have ha_pos : 0 < a := half_pos ht; have hab : a < b := by dsimp [a, b]; linarith
  have ht_mem : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hq₀_p : 0 < q₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos))
  have hq₁_p : 0 < q₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha_pos.trans hab)))
  have hnq₁ : ‖q₁‖ < 1 := by rw [Real.norm_of_nonneg hq₁_p.le]; exact one_sub_exp_neg_lt b
  have hlq₀ : 0 ≤ -Real.log q₀ :=
    neg_nonneg.mpr (Real.log_nonpos hq₀_p.le (one_sub_exp_neg_lt a).le)
  obtain ⟨U, hU_sum, hU_spec⟩ := summable_majorant hfin (c := fun k ↦ ((k + 1 : ℕ) : ℝ) * q₁ ^ k)
    (fun k ↦ by positivity) (by positivity : 0 ≤ b + 1) hlq₀ <|
    (((summable_geometric_of_lt_one hq₁_p.le (one_sub_exp_neg_lt b)).mul_left
        (b + 1 + shannonEntropyReal P₀)).add
      (((hasSum_coe_mul_geometric_of_norm_lt_one hnq₁).summable.mul_left
          (b + 1 + (-Real.log q₀) + 2 * shannonEntropyReal P₀)).add
        ((summable_pow_mul_geometric_of_norm_lt_one 2 hnq₁).mul_left
          (-Real.log q₀ + shannonEntropyReal P₀)))).congr fun k ↦ by push_cast; ring
  have hpow_le : ∀ s ∈ Set.Ioo a b, ∀ m : ℕ, (1 - Real.exp (-s)) ^ m ≤ q₁ ^ m := fun s hs m ↦
    pow_le_pow_left₀ (one_sub_exp_neg_nn (ha_pos.trans hs.1).le)
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hs.2.le)) 1) m
  let A n := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) * q₁ ^ m) * I m n
  have hA_sum : ∀ n : ℕ+, Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) * q₁ ^ m) * I m n := fun n ↦
    .of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun m ↦ mul_le_of_le_one_right (by positivity) (pmf_toReal_le_one _ n))
      (summable_succ_mul_pow hq₁_p.le (one_sub_exp_neg_lt b))
  have hA_maj : ∀ n : ℕ+, ∀ s ∈ Set.Ioo a b, A n * (-Real.log (p s n) + 1) ≤ U n := fun n s hs ↦ by
    have hs_p := ha_pos.trans hs.1
    rw [show A n * _ = ∑' m, _ from tsum_mul_right.symm, ← (hU_spec n).tsum_eq]
    refine ((hA_sum n).mul_right _).tsum_le_tsum (fun m ↦ ?_) (hU_spec n).summable
    have hlow : Real.exp (-b) * q₀ ^ m * I m n ≤ p s n := by
      dsimp only [p, P, I]; rw [contProcess_apply_toReal P₀ hs_p.le n]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hs.2.le))
        (pow_le_pow_left₀ hq₀_p.le (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hs.1.le)) 1) m)
        (pow_nonneg hq₀_p.le m) (Real.exp_pos (-s)).le) ENNReal.toReal_nonneg).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((summable_geom_iter P₀ hs_p.le n).le_tsum m
          fun k _ ↦ mul_nonneg (pow_nonneg (one_sub_exp_neg_nn hs_p.le) k) ENNReal.toReal_nonneg)
          (Real.exp_pos (-s)).le
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (by linarith [term_log_bound ENNReal.toReal_nonneg hq₀_p m hlow]) (by positivity)
  have hp_le : ∀ n : ℕ+, ∀ s ∈ Set.Ioo a b, p s n ≤ A n := fun n s hs ↦ by
    have hs_p := ha_pos.trans hs.1; dsimp only [p, P, A, I]
    rw [contProcess_apply_toReal P₀ hs_p.le n, ← tsum_mul_left]
    refine ((summable_geom_iter P₀ hs_p.le n).mul_left _).tsum_le_tsum (fun m ↦ ?_) (hA_sum n)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_p.le)) (hpow_le s hs m)
      (pow_nonneg (one_sub_exp_neg_nn hs_p.le) m) zero_le_one).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (pow_nonneg hq₁_p.le m)))
      ENNReal.toReal_nonneg
  have hr_le : ∀ n : ℕ+, ∀ s ∈ Set.Ioo a b, r s n ≤ q₁⁻¹ * A n := fun n s hs ↦ by
    have hs_p := ha_pos.trans hs.1; have hr_nn := one_sub_exp_neg_nn hs_p.le
    dsimp only [r, R, P, A, I]
    rw [dirichletConv_contProcess_self_toReal P₀ hs_p.le n, ← tsum_mul_left, ← tsum_mul_left]
    have hsl : Summable fun k : ℕ ↦ Real.exp (-s) * Real.exp (-s) *
        (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-s)) ^ k * I (k + 1) n) :=
      (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (fun k ↦ mul_le_of_le_one_right (by positivity) (pmf_toReal_le_one _ n))
        (summable_succ_mul_pow hr_nn (one_sub_exp_neg_lt s))).mul_left _
    refine (hsl.tsum_le_tsum (fun k ↦ ?_)
      (((hA_sum n).mul_left q₁⁻¹).comp_injective Nat.succ_injective)).trans (by
        rw [((hA_sum n).mul_left q₁⁻¹).tsum_eq_zero_add]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) ENNReal.toReal_nonneg)))
    have hc : Real.exp (-s) * Real.exp (-s) * (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-s)) ^ k) ≤
        q₁⁻¹ * (((k + 1 + 1 : ℕ) : ℝ) * q₁ ^ (k + 1)) := by
      rw [show q₁⁻¹ * (((k + 1 + 1 : ℕ) : ℝ) * q₁ ^ (k + 1)) = ((k + 1 + 1 : ℕ) : ℝ) * q₁ ^ k by
        rw [pow_succ']; field_simp [hq₁_p.ne']]
      exact (mul_le_of_le_one_left (by positivity) (by
        have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_p.le); nlinarith [Real.exp_pos (-s)])
        ).trans (mul_le_mul (by exact_mod_cast Nat.le_succ (k + 1)) (hpow_le s hs k) (by positivity)
          (Nat.cast_nonneg _))
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, mul_assoc] using
      mul_le_mul_of_nonneg_right hc (ENNReal.toReal_nonneg (a := discreteIterate P₀ (k + 2) n))
  let g n s := -p s n * Real.log (p s n)
  let g' n s := -(r s n - p s n) * Real.log (p s n) - (r s n - p s n)
  have hg : ∀ n s, s ∈ Set.Ioo a b → HasDerivAt (g n) (g' n s) s := fun n s hs ↦ by
    have hpp := contProcess_pos_of_pos hpos (ha_pos.trans hs.1).le n
    convert ((hasDerivAt_contProcess P₀ (ha_pos.trans hs.1) n).fun_neg).fun_mul
      ((hasDerivAt_contProcess P₀ (ha_pos.trans hs.1) n).log hpp.ne') using 1
    dsimp only [g', p, r, P, R]; field_simp [hpp.ne']; ring
  have hg' : ∀ n s, s ∈ Set.Ioo a b → ‖g' n s‖ ≤ (1 + q₁⁻¹) * U n := fun n s hs ↦ by
    rw [show g' n s = (r s n - p s n) * (-Real.log (p s n) - 1) by dsimp only [g']; ring,
      Real.norm_eq_abs, abs_mul]
    have h1 : |r s n - p s n| ≤ (1 + q₁⁻¹) * A n := by
      have := (abs_sub (r s n) (p s n)).trans_eq (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
      linarith [hp_le n s hs, hr_le n s hs]
    exact (mul_le_mul h1 ((abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (neg_log_pmf_nn (P s) n), abs_one])) (abs_nonneg _)
      (mul_nonneg (by positivity) (tsum_nonneg fun m ↦
        mul_nonneg (by positivity) ENNReal.toReal_nonneg))).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hA_maj n s hs) (by positivity)
  have hg0 : Summable fun n : ℕ+ ↦ g n t :=
    (pmfShannonEntropy_ne_top_iff_summable _).mp (pmfShannonEntropy_contProcess_ne_top hfin ht.le)
  have hderiv_E := (hasDerivAt_tsum_of_isPreconnected (hU_sum.mul_left (1 + q₁⁻¹)) isOpen_Ioo
    isPreconnected_Ioo hg hg' ht_mem hg0 ht_mem).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      exact shannonEntropy_eq_tsum_negMulLog
        (pmfShannonEntropy_contProcess_ne_top hfin (ha_pos.trans hs.1).le)
  have hsum_rlog : Summable fun k : ℕ+ ↦ -r t k * Real.log (p t k) := .of_nonneg_of_le (fun k ↦ by
      nlinarith [ENNReal.toReal_nonneg (a := R t k), neg_log_pmf_nn (P t) k]) (fun k ↦ by
      have := mul_le_mul_of_nonneg_right (hr_le k t ht_mem)
        (show 0 ≤ -Real.log (p t k) + 1 by linarith [neg_log_pmf_nn (P t) k])
      have := mul_le_mul_of_nonneg_left (hA_maj k t ht_mem) (inv_nonneg.mpr hq₁_p.le)
      linarith [ENNReal.toReal_nonneg (a := R t k)]) (hU_sum.mul_left q₁⁻¹)
  rw [show ∑' k : ℕ+, g' k t = ∑' k : ℕ+, -(r t k - p t k) * Real.log (p t k) by
    rw [show (fun k ↦ g' k t) = _ from rfl, ((hsum_rlog.sub hg0).congr fun k ↦ by
        dsimp only [g]; ring).tsum_sub ((hasSum_pmf_toReal_local (R t)).summable.sub
        (hasSum_pmf_toReal_local (P t)).summable),
      (hasSum_pmf_toReal_local _).summable.tsum_sub (hasSum_pmf_toReal_local _).summable,
      (hasSum_pmf_toReal_local _).tsum_eq, (hasSum_pmf_toReal_local _).tsum_eq,
      sub_self, sub_zero]] at hderiv_E
  exact ⟨hderiv_E, hsum_rlog⟩
/-- **Theorem 1**: for a generic strictly positive initial distribution
$P_0$ with finite Shannon entropy, $E(P(t))$ has a strictly positive derivative at every $t > 0$
and is strictly increasing on $[0, \infty)$. -/
theorem theorem_entropy_strictly_increasing {P₀ : PMF ℕ+}
    (hpos : ∀ n : ℕ+, 0 < (P₀ n).toReal) (hfin : pmfShannonEntropy P₀ ≠ ⊤) :
    (∀ t > 0, ∃ d : ℝ, HasDerivAt (fun s ↦ shannonEntropyReal (contProcess P₀ s)) d t ∧ 0 < d) ∧
    (∀ t > 0, 0 < deriv (fun s ↦ shannonEntropyReal (contProcess P₀ s)) t) ∧
    StrictMonoOn (fun s ↦ shannonEntropyReal (contProcess P₀ s)) (Set.Ici 0) := by
  have hnot_pm : ∀ Q : PMF ℕ+, (∀ n : ℕ+, 0 < (Q n).toReal) → ¬ IsPointMass Q := fun Q hQp hpm ↦ by
    obtain ⟨k, hQeq⟩ := (isPointMass_iff_eq_pure Q).mp hpm
    have hne : k + 1 ≠ k := fun h ↦ by have := congrArg PNat.val h; simp at this
    linarith [hQp (k + 1), show (Q (k + 1)).toReal = 0 by simp [hQeq, PMF.pure_apply, hne]]
  have hderiv_pos : ∀ t > 0, ∃ d : ℝ,
      HasDerivAt (fun s ↦ shannonEntropyReal (contProcess P₀ s)) d t ∧ 0 < d := fun t ht ↦ by
    obtain ⟨hd, hsum_rlog⟩ := hasDerivAt_shannonEntropyReal_contProcess hpos hfin ht
    let Pt := contProcess P₀ t; let Rt := dirichletConv Pt Pt
    have hPt_fin := pmfShannonEntropy_contProcess_ne_top hfin ht.le
    have hRt_fin := pmfShannonEntropy_dirichletConv_ne_top hPt_fin hPt_fin
    have hPt_nm := hnot_pm Pt (fun n ↦ contProcess_pos_of_pos hpos ht.le n)
    have hd_eq : (∑' k : ℕ+, -((Rt k).toReal - (Pt k).toReal) * Real.log (Pt k).toReal) =
        (∑' k : ℕ+, -(Rt k).toReal * Real.log (Pt k).toReal) - shannonEntropyReal Pt :=
      ((shannonEntropy_eq_tsum_negMulLog hPt_fin).symm ▸ hsum_rlog.tsum_sub
        ((pmfShannonEntropy_ne_top_iff_summable Pt).mp hPt_fin)) ▸
        tsum_congr fun k ↦ by rw [Real.negMulLog]; ring
    have hgibbs : shannonEntropyReal Rt ≤ ∑' k : ℕ+, -(Rt k).toReal * Real.log (Pt k).toReal :=
      (shannonEntropy_eq_tsum_negMulLog hRt_fin) ▸ gibbs_inequality Rt (fun k ↦ (Pt k).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg) (hasSum_pmf_toReal_local Pt).summable
        (hasSum_pmf_toReal_local Pt).tsum_eq.le (fun k _ ↦ contProcess_pos_of_pos hpos ht.le k)
        hsum_rlog
    have hstrict : shannonEntropyReal Pt < shannonEntropyReal Rt := by
      simpa using lt_of_le_of_ne ((le_max_left _ _).trans
        (shannonEntropyReal_dirichletConv_ge_max Pt Pt hPt_fin hPt_fin))
        (fun heq ↦ ((shannonEntropyReal_dirichletConv_eq_max_iff Pt Pt hPt_fin hPt_fin).mp
          (by simpa using heq.symm)).elim hPt_nm hPt_nm)
    exact ⟨_, hd, by linarith⟩
  have hdv : ∀ t > 0, 0 < deriv (fun s ↦ shannonEntropyReal (contProcess P₀ s)) t :=
    fun t ht ↦ let ⟨_, hd, hpos_d⟩ := hderiv_pos t ht; hd.deriv.symm ▸ hpos_d
  refine ⟨hderiv_pos, hdv, fun s hs t ht hst ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hsp
  · exact show shannonEntropyReal (contProcess P₀ 0) < _ by
      rw [contProcess_zero]; exact shannonEntropyReal_contProcess_gt_initial
        (hnot_pm P₀ hpos) hfin hst
  · exact (strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun u hu ↦ let ⟨_, hd, _⟩ := hderiv_pos u hu;
      hd.continuousAt.continuousWithinAt) (fun u hu ↦ hdv u (by simpa [interior_Ioi] using hu)))
      hsp (hsp.trans hst) hst
end Theorem1Entropy
end Papers.arxiv_2609_21438
