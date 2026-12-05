module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Integer-Multiplicity Support Bounds and Variational Constant for $k = 2$

This module formalizes the piecewise-linear integer-multiplicity envelope $\vartheta$, the
variational profile $\widetilde{\mathcal{C}}$ and constant $\widetilde{c}_2$, the integer-valued
support and sunflower union inequalities for subspace families over finite fields, and the rigorous
numerical bounds $0.5278 < \widetilde{c}_2 < 0.59$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_18818.vartheta`: the piecewise-linear envelope
  $\vartheta(u) = \sup_{h \ge 1} \frac{2h - u}{h(h + 1)}$, together with attainment
  (`isGreatest_vartheta_of_mem_Icc`, `isGreatest_vartheta_floor_add_one`), piecewise formula
  (`vartheta_eq_of_mem_Icc`), monotonicity (`antitoneOn_vartheta`), continuity
  (`continuousOn_vartheta`), and Cauchy--Schwarz comparison (`inv_one_add_le_vartheta`,
  `inv_one_add_lt_vartheta`).
* `Papers.arxiv_2608_18818.aTilde`, `Papers.arxiv_2608_18818.bTilde`,
  `Papers.arxiv_2608_18818.cTilde`, `Papers.arxiv_2608_18818.c2Tilde`: the refined overlap
  envelopes $\widetilde{a}$, $\widetilde{b}_\lambda$, variational functional
  $\widetilde{\mathcal{C}}(\lambda)$ continuously extended to $[0, 1]$ (`continuousOn_cTilde`),
  and minimum $\widetilde{c}_2 = \min_{0 \le \lambda \le 1} \widetilde{\mathcal{C}}(\lambda)$
  (`isLeast_c2Tilde`).
* `Papers.arxiv_2608_18818.indicator_pos_ge_linear_quad`,
  `Papers.arxiv_2608_18818.mul_vartheta_div_le_card_filter_pos`: the pointwise quadratic-linear
  minorant for $\mathbf{1}_{\{z > 0\}}$ on nonnegative integers and the resulting support size
  lower bound.
* `Papers.arxiv_2608_18818.IsSubspaceSunflower`,
  `Papers.arxiv_2608_18818.subspace_union_ncard_ge`,
  `Papers.arxiv_2608_18818.subspace_sunflower_union_ncard_ge`: subspace sunflower predicate and
  lower bounds on unions of codimension-two subspaces with bounded pairwise intersections and
  sunflower prefixes over a finite field.
* `Papers.arxiv_2608_18818.c2Tilde_gt`, `Papers.arxiv_2608_18818.cTilde_two_fifths`,
  `Papers.arxiv_2608_18818.c2Tilde_lt_59_div_100`: the rigorous bounds
  $0.5278 < \widetilde{c}_2$ and $\widetilde{c}_2 \le \widetilde{\mathcal{C}}(2/5) = 52481/90000
  < 0.59 \le 1$.

## Source correspondence

* , : `vartheta`,
  `isGreatest_vartheta_floor_add_one`, `vartheta_eq_of_mem_Icc`.
* , , ,
  : `aTilde`, `bTilde`, `cTilde`, `continuousOn_cTilde`, `c2Tilde`,
  `isLeast_c2Tilde`.
* : `inv_one_add_le_vartheta`, `inv_one_add_lt_vartheta`.
* , :
  `indicator_pos_ge_linear_quad`.
* :
  `mul_vartheta_div_le_card_filter_pos`.
* : `subspace_union_ncard_ge`,
  `subspace_union_ncard_ge_of_card_eq`, `subspace_union_finset_card_ge`.
* : `IsSubspaceSunflower`,
  `subspace_sunflower_union_ncard_ge`, `subspace_sunflower_union_ncard_ge_of_card_eq`,
  `subspace_sunflower_union_finset_card_ge`.
* : `c2Tilde_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18818

/-! ### The piecewise-linear envelope $\vartheta$ -/

private noncomputable def varthetaTerm (u : ℝ) (h : ℕ) : ℝ :=
  (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1))

private lemma varthetaTerm_sub_succ (u : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    varthetaTerm u h - varthetaTerm u (h + 1) =
      2 * ((h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) + 2)) := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [varthetaTerm]; push_cast; field_simp; ring

private lemma varthetaTerm_le_of_le_left {u : ℝ} {m h : ℕ} (hm : 1 ≤ m) (hmh : m ≤ h)
    (hlo : (h : ℝ) - 1 ≤ u) : varthetaTerm u m ≤ varthetaTerm u h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmh
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : 1 ≤ m + k := by omega
    have hstep_le : ((m + k : ℕ) : ℝ) ≤ u :=
      (by push_cast; linarith : ((m + k : ℕ) : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) - 1).trans hlo
    have hdiff : varthetaTerm u (m + k) - varthetaTerm u (m + k + 1) ≤ 0 := by
      rw [varthetaTerm_sub_succ u hmk]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hih : varthetaTerm u m ≤ varthetaTerm u (m + k) :=
      ih (by omega) ((by push_cast; linarith :
        ((m + k : ℕ) : ℝ) - 1 ≤ ((m + (k + 1) : ℕ) : ℝ) - 1).trans hlo)
    rw [show m + (k + 1) = m + k + 1 by omega]; linarith

private lemma varthetaTerm_le_of_le_right {u : ℝ} {h m : ℕ} (hh : 1 ≤ h) (hhm : h ≤ m)
    (hhi : u ≤ (h : ℝ)) : varthetaTerm u m ≤ varthetaTerm u h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hhm
  induction k with
  | zero => simp
  | succ k ih =>
    have hhk : 1 ≤ h + k := by omega
    have hstep : u ≤ ((h + k : ℕ) : ℝ) := hhi.trans (by exact_mod_cast Nat.le_add_right h k)
    have hdiff : 0 ≤ varthetaTerm u (h + k) - varthetaTerm u (h + k + 1) := by
      rw [varthetaTerm_sub_succ u hhk]
      exact div_nonneg (by linarith) (by positivity)
    have hih := ih (Nat.le_add_right h k)
    rw [show h + (k + 1) = h + k + 1 by omega]; linarith

/-- The piecewise-linear integer-multiplicity envelope
$\vartheta(u) = \sup_{h \ge 1} \frac{2h - u}{h(h + 1)}$. -/
noncomputable def vartheta (u : ℝ) : ℝ :=
  sSup ((fun h : ℕ ↦ (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1))) '' {h : ℕ | 1 ≤ h})

/-- Unfolding identity for `vartheta`. -/
theorem vartheta_def (u : ℝ) :
    vartheta u =
      sSup ((fun h : ℕ ↦ (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1))) '' {h : ℕ | 1 ≤ h}) := by
  rfl

/-- Whenever $1 \le h$ and $h - 1 \le u \le h$, the supremum defining $\vartheta(u)$ is attained as
a maximum at $h$. -/
theorem isGreatest_vartheta_of_mem_Icc {u : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hlo : (h : ℝ) - 1 ≤ u) (hhi : u ≤ (h : ℝ)) :
    IsGreatest
      ((fun m : ℕ ↦ (2 * (m : ℝ) - u) / ((m : ℝ) * ((m : ℝ) + 1))) '' {m : ℕ | 1 ≤ m})
      ((2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1))) := by
  refine ⟨⟨h, hh, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  rcases le_total m h with hmh | hhm
  · exact varthetaTerm_le_of_le_left hm hmh hlo
  · exact varthetaTerm_le_of_le_right hh hhm hhi

/-- For every $u \ge 0$, the supremum defining $\vartheta(u)$ is attained as a maximum at
$h = \lfloor u \rfloor + 1$. -/
theorem isGreatest_vartheta_floor_add_one {u : ℝ} (hu : 0 ≤ u) :
    IsGreatest
      ((fun m : ℕ ↦ (2 * (m : ℝ) - u) / ((m : ℝ) * ((m : ℝ) + 1))) '' {m : ℕ | 1 ≤ m})
      ((2 * ((Nat.floor u + 1 : ℕ) : ℝ) - u) /
        (((Nat.floor u + 1 : ℕ) : ℝ) * (((Nat.floor u + 1 : ℕ) : ℝ) + 1))) :=
  isGreatest_vartheta_of_mem_Icc (by omega)
    (by push_cast; linarith [Nat.floor_le hu]) (by push_cast; exact (Nat.lt_floor_add_one u).le)

/-- Piecewise-linear evaluation of $\vartheta$: if $1 \le h$ and $h - 1 \le u \le h$, then
$\vartheta(u) = \frac{2h - u}{h(h + 1)}$. -/
theorem vartheta_eq_of_mem_Icc {u : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hlo : (h : ℝ) - 1 ≤ u) (hhi : u ≤ (h : ℝ)) :
    vartheta u = (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1)) :=
  (isGreatest_vartheta_of_mem_Icc hh hlo hhi).csSup_eq

/-- Explicit evaluation of $\vartheta(u)$ at $h = \lfloor u \rfloor + 1$ for $u \ge 0$. -/
theorem vartheta_eq_floor_add_one {u : ℝ} (hu : 0 ≤ u) :
    vartheta u =
      (2 * ((Nat.floor u + 1 : ℕ) : ℝ) - u) /
        (((Nat.floor u + 1 : ℕ) : ℝ) * (((Nat.floor u + 1 : ℕ) : ℝ) + 1)) :=
  (isGreatest_vartheta_floor_add_one hu).csSup_eq

/-- For $u \ge 0$ and every integer $h \ge 1$, the $h$-th branch lies below $\vartheta(u)$. -/
theorem le_vartheta_of_pos {u : ℝ} (hu : 0 ≤ u) {h : ℕ} (hh : 1 ≤ h) :
    (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1)) ≤ vartheta u := by
  rw [vartheta_eq_floor_add_one hu]
  exact (isGreatest_vartheta_floor_add_one hu).2 ⟨h, hh, rfl⟩

/-- At $u = 0$, the envelope $\vartheta$ takes the value $1$. -/
@[simp, grind =]
theorem vartheta_zero : vartheta 0 = 1 := by
  rw [vartheta_eq_of_mem_Icc (h := 1) le_rfl (by norm_num) (by norm_num)]; norm_num

/-- At every natural number $n$, $\vartheta(n) = (1 + n)^{-1}$, confirming that $\vartheta$
interpolates $u \mapsto (1 + u)^{-1}$ at the nonnegative integers. -/
theorem vartheta_natCast (n : ℕ) : vartheta (n : ℝ) = (1 + (n : ℝ))⁻¹ := by
  rw [vartheta_eq_of_mem_Icc (h := n + 1) (by omega)
    (by push_cast; linarith) (by push_cast; linarith)]
  push_cast; field_simp; ring

/-- For $u \ge 0$, $\vartheta(u)$ is strictly positive. -/
theorem vartheta_pos {u : ℝ} (hu : 0 ≤ u) : 0 < vartheta u := by
  rw [vartheta_eq_floor_add_one hu]
  have hlt : u < ((Nat.floor u + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one u
  have hpos : (0 : ℝ) < ((Nat.floor u + 1 : ℕ) : ℝ) := by positivity
  exact div_pos (by linarith) (by positivity)

/-- For $u \ge 0$, $\vartheta(u)$ is nonnegative. -/
theorem vartheta_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ vartheta u :=
  (vartheta_pos hu).le

/-- For $u \ge 0$, $\vartheta(u) \le 1$. -/
theorem vartheta_le_one {u : ℝ} (hu : 0 ≤ u) : vartheta u ≤ 1 := by
  rw [vartheta_eq_floor_add_one hu]
  set h : ℝ := ((Nat.floor u + 1 : ℕ) : ℝ)
  have hh1 : 1 ≤ h := Nat.one_le_cast.mpr (Nat.succ_pos _)
  rw [div_le_one (by positivity)]; nlinarith

/-- The envelope $\vartheta$ is antitone (nonincreasing) on $[0, \infty)$. -/
theorem antitoneOn_vartheta : AntitoneOn vartheta (Set.Ici 0) := by
  intro u hu v hv huv
  change 0 ≤ u at hu; change 0 ≤ v at hv
  set h : ℕ := Nat.floor v + 1
  calc
    vartheta v = (2 * (h : ℝ) - v) / ((h : ℝ) * ((h : ℝ) + 1)) := vartheta_eq_floor_add_one hv
    _ ≤ (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ vartheta u := le_vartheta_of_pos hu (Nat.succ_pos _)

/-- The envelope $\vartheta$ is continuous on $[0, \infty)$. -/
theorem continuousOn_vartheta : ContinuousOn vartheta (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε, hε, fun v hv huv ↦ ?_⟩
  change 0 ≤ u at hu; change 0 ≤ v at hv
  rw [Real.dist_eq] at huv ⊢
  have half_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → vartheta a - vartheta b ≤ |a - b| := by
    intro a b ha hb
    set h : ℕ := Nat.floor a + 1
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.floor a)
    have hden : (2 : ℝ) ≤ (h : ℝ) * ((h : ℝ) + 1) := by nlinarith
    have hv_lb := le_vartheta_of_pos hb (Nat.succ_pos (Nat.floor a))
    rw [vartheta_eq_floor_add_one ha]
    calc
      (2 * (h : ℝ) - a) / ((h : ℝ) * ((h : ℝ) + 1)) - vartheta b
        ≤ (b - a) / ((h : ℝ) * ((h : ℝ) + 1)) := by linarith [show
            (2 * (h : ℝ) - a) / ((h : ℝ) * ((h : ℝ) + 1)) -
              (2 * (h : ℝ) - b) / ((h : ℝ) * ((h : ℝ) + 1)) =
              (b - a) / ((h : ℝ) * ((h : ℝ) + 1)) by ring]
      _ ≤ |a - b| / ((h : ℝ) * ((h : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        rw [abs_sub_comm]; exact le_abs_self (b - a)
      _ ≤ |a - b| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)
      _ = |a - b| := div_one _
  have h1 := half_lip hv hu
  have h2 := half_lip hu hv
  rw [abs_sub_comm] at h2
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans_lt huv

/-- For $u \ge 0$, the product $u \vartheta(u)$ is nonnegative. -/
theorem mul_vartheta_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u * vartheta u :=
  mul_nonneg hu (vartheta_nonneg hu)

/-- For $u \ge 0$, the product $u \vartheta(u)$ is strictly less than $1$. -/
theorem mul_vartheta_lt_one {u : ℝ} (hu : 0 ≤ u) : u * vartheta u < 1 := by
  rw [vartheta_eq_floor_add_one hu]
  set h : ℝ := ((Nat.floor u + 1 : ℕ) : ℝ)
  have hh1 : 1 ≤ h := Nat.one_le_cast.mpr (Nat.succ_pos _)
  rw [mul_div_assoc', div_lt_one (by positivity)]
  nlinarith [sq_nonneg (h - u)]

/-- Comparison between $\vartheta$ and the Cauchy--Schwarz kernel: for every $u \ge 0$,
$(1 + u)^{-1} \le \vartheta(u)$. -/
theorem inv_one_add_le_vartheta {u : ℝ} (hu : 0 ≤ u) : (1 + u)⁻¹ ≤ vartheta u := by
  set h : ℕ := Nat.floor u + 1
  have hlo : (h : ℝ) - 1 ≤ u := by dsimp [h]; push_cast; linarith [Nat.floor_le hu]
  have hhi : u ≤ (h : ℝ) := by dsimp [h]; push_cast; exact (Nat.lt_floor_add_one u).le
  rw [vartheta_eq_of_mem_Icc (Nat.succ_pos _) hlo hhi]
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.floor u)
  have hdiff : (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1)) - (1 + u)⁻¹ =
      ((h : ℝ) - u) * (u - ((h : ℝ) - 1)) / ((h : ℝ) * ((h : ℝ) + 1) * (1 + u)) := by
    field_simp; ring
  have hnonneg : 0 ≤ ((h : ℝ) - u) * (u - ((h : ℝ) - 1)) /
      ((h : ℝ) * ((h : ℝ) + 1) * (1 + u)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- Strict comparison between $\vartheta$ and $(1 + u)^{-1}$ away from natural numbers: if
$u \ge 0$ is not a natural number, then $(1 + u)^{-1} < \vartheta(u)$. -/
theorem inv_one_add_lt_vartheta {u : ℝ} (hu : 0 ≤ u) (hnotint : ∀ n : ℕ, u ≠ (n : ℝ)) :
    (1 + u)⁻¹ < vartheta u := by
  set m : ℕ := Nat.floor u
  set h : ℕ := m + 1
  have hlo_lt : (m : ℝ) < u := lt_of_le_of_ne (Nat.floor_le hu) (hnotint m).symm
  have hhi_lt : u < (h : ℝ) := by dsimp [h]; push_cast; exact Nat.lt_floor_add_one u
  have hm_eq : (h : ℝ) - 1 = (m : ℝ) := by dsimp [h]; push_cast; ring
  rw [vartheta_eq_of_mem_Icc (Nat.succ_pos _) (by linarith) hhi_lt.le]
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hdiff : (2 * (h : ℝ) - u) / ((h : ℝ) * ((h : ℝ) + 1)) - (1 + u)⁻¹ =
      ((h : ℝ) - u) * (u - (m : ℝ)) / ((h : ℝ) * ((h : ℝ) + 1) * (1 + u)) := by
    rw [← hm_eq]; field_simp; ring
  have hpos : 0 < ((h : ℝ) - u) * (u - (m : ℝ)) /
      ((h : ℝ) * ((h : ℝ) + 1) * (1 + u)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-! ### Overlap envelopes $\widetilde{a}$, $\widetilde{b}_\lambda$, variational profile
$\widetilde{\mathcal{C}}$, and constant $\widetilde{c}_2$ -/

/-- Basic overlap envelope $\widetilde{a}(x) = x \vartheta(x)$. -/
noncomputable def aTilde (x : ℝ) : ℝ := x * vartheta x

/-- Unfolding identity for `aTilde`. -/
theorem aTilde_def (x : ℝ) : aTilde x = x * vartheta x := by rfl

/-- At $x = 0$, $\widetilde{a}(0) = 0$. -/
@[simp, grind =]
theorem aTilde_zero : aTilde 0 = 0 := by simp [aTilde]

/-- For $x \ge 0$, $\widetilde{a}(x) \ge 0$. -/
theorem aTilde_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ aTilde x := mul_vartheta_nonneg hx

/-- For $x \ge 0$, $\widetilde{a}(x) < 1$. -/
theorem aTilde_lt_one {x : ℝ} (hx : 0 ≤ x) : aTilde x < 1 := mul_vartheta_lt_one hx

/-- For $x \ge 0$, $\widetilde{a}(x) \le 1$. -/
theorem aTilde_le_one {x : ℝ} (hx : 0 ≤ x) : aTilde x ≤ 1 := (aTilde_lt_one hx).le

/-- Lower bound $\frac{x}{1 + x} \le \widetilde{a}(x)$ for $x \ge 0$. -/
theorem div_one_add_le_aTilde {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ aTilde x := by
  rw [div_eq_mul_inv, aTilde]
  exact mul_le_mul_of_nonneg_left (inv_one_add_le_vartheta hx) hx

/-- Continuity of $\widetilde{a}$ on $[0, \infty)$. -/
theorem continuousOn_aTilde : ContinuousOn aTilde (Set.Ici 0) :=
  continuousOn_id.mul continuousOn_vartheta

/-- Sunflower overlap envelope
$\widetilde{b}_\lambda(x) = \lambda + (x - \lambda)(1 - \lambda)\vartheta\bigl(\frac{x - \lambda}
{1 - \lambda}\bigr)$. -/
noncomputable def bTilde (lam x : ℝ) : ℝ :=
  lam + (x - lam) * (1 - lam) * vartheta ((x - lam) / (1 - lam))

/-- Unfolding identity for `bTilde`. -/
theorem bTilde_def (lam x : ℝ) :
    bTilde lam x = lam + (x - lam) * (1 - lam) * vartheta ((x - lam) / (1 - lam)) := by rfl

/-- At $x = \lambda$, $\widetilde{b}_\lambda(\lambda) = \lambda$. -/
@[simp, grind =]
theorem bTilde_self (lam : ℝ) : bTilde lam lam = lam := by simp [bTilde]

/-- For $0 \le \lambda < 1$ and $x \ge \lambda$, $\widetilde{b}_\lambda(x) \ge 0$. -/
theorem bTilde_nonneg {lam x : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hx : lam ≤ x) :
    0 ≤ bTilde lam x := by
  dsimp [bTilde]
  have h1 : 0 < 1 - lam := by linarith
  have hu : 0 ≤ (x - lam) / (1 - lam) := div_nonneg (by linarith) h1.le
  exact add_nonneg hlam0 (mul_nonneg (mul_nonneg (by linarith) h1.le) (vartheta_nonneg hu))

/-- For $\lambda < 1$ and $x \ge \lambda$, $\widetilde{b}_\lambda(x) \le \lambda + (1 - \lambda)^2$.
-/
theorem bTilde_le_add_sq {lam x : ℝ} (hlam1 : lam < 1) (hx : lam ≤ x) :
    bTilde lam x ≤ lam + (1 - lam) ^ 2 := by
  dsimp [bTilde]
  have h1 : 0 < 1 - lam := by linarith
  set u : ℝ := (x - lam) / (1 - lam)
  have hu : 0 ≤ u := div_nonneg (by linarith) h1.le
  have hrewrite : (x - lam) * (1 - lam) * vartheta u = (1 - lam) ^ 2 * (u * vartheta u) := by
    dsimp [u]; field_simp
  rw [hrewrite]
  nlinarith [(mul_vartheta_lt_one hu).le, sq_nonneg (1 - lam)]

/-- For $0 \le \lambda < 1$ and $x \ge \lambda$, $\widetilde{b}_\lambda(x) \le 1$. -/
theorem bTilde_le_one {lam x : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hx : lam ≤ x) :
    bTilde lam x ≤ 1 :=
  (bTilde_le_add_sq hlam1 hx).trans (by nlinarith)

/-- Continuity of $x \mapsto \widetilde{b}_\lambda(x)$ on $[\lambda, \infty)$ when $\lambda < 1$. -/
theorem continuousOn_bTilde {lam : ℝ} (hlam1 : lam < 1) :
    ContinuousOn (bTilde lam) (Set.Ici lam) := by
  have hpos : 0 < 1 - lam := by linarith
  have harg : ContinuousOn (fun x : ℝ ↦ (x - lam) / (1 - lam)) (Set.Ici lam) :=
    (continuousOn_id.sub continuousOn_const).div_const (1 - lam)
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (x - lam) / (1 - lam)) (Set.Ici lam) (Set.Ici 0) :=
    fun x hx ↦ div_nonneg (by change lam ≤ x at hx; linarith) hpos.le
  exact continuousOn_const.add (((continuousOn_id.sub continuousOn_const).mul
    continuousOn_const).mul (continuousOn_vartheta.comp harg hmaps))

private lemma continuousOn_max {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ max (f x) (g x)) s :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

/-- For $0 < \lambda < 1$, the integrand $x \mapsto \max(\widetilde{a}(x),
\widetilde{b}_\lambda(x))$ is interval-integrable on $[\lambda, 1 / \lambda]$. -/
theorem intervalIntegrable_max_aTilde_bTilde {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IntervalIntegrable (fun x ↦ max (aTilde x) (bTilde lam x)) MeasureTheory.volume
      lam (1 / lam) := by
  have hle : lam ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; nlinarith
  apply ContinuousOn.intervalIntegrable_of_Icc hle
  exact continuousOn_max (continuousOn_aTilde.mono fun x hx ↦ hlam0.le.trans hx.1)
    ((continuousOn_bTilde hlam1).mono fun x hx ↦ hx.1)

/-- The variational covering-loss functional $\widetilde{\mathcal{C}}(\lambda)$, defined on
$(0, 1)$ by $\lambda^3 + \lambda \int_\lambda^{1/\lambda} \max(\widetilde{a}(x),
\widetilde{b}_\lambda(x))\,dx$ and continuously extended by $\widetilde{\mathcal{C}}(0) =
\widetilde{\mathcal{C}}(1) = 1$. -/
noncomputable def cTilde (lam : ℝ) : ℝ :=
  if 0 < lam ∧ lam < 1 then
    lam ^ 3 + lam * ∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)
  else
    1

/-- Unfolding identity for `cTilde`. -/
theorem cTilde_def (lam : ℝ) :
    cTilde lam =
      if 0 < lam ∧ lam < 1 then
        lam ^ 3 + lam * ∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)
      else
        1 := by
  rfl

/-- Endpoint value $\widetilde{\mathcal{C}}(0) = 1$. -/
@[simp, grind =]
theorem cTilde_zero : cTilde 0 = 1 := by simp [cTilde]

/-- Endpoint value $\widetilde{\mathcal{C}}(1) = 1$. -/
@[simp, grind =]
theorem cTilde_one : cTilde 1 = 1 := by simp [cTilde]

/-- Formula for $\widetilde{\mathcal{C}}(\lambda)$ on the open interval $(0, 1)$. -/
theorem cTilde_of_mem_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    cTilde lam = lam ^ 3 + lam * ∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x) := by
  rw [cTilde_def, ite_eq_left_iff]
  exact fun hnot ↦ False.elim (hnot ⟨h0, h1⟩)

private lemma integral_div_one_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (∫ x in lam..(1 / lam), x / (1 + x)) = 1 / lam - lam + Real.log lam := by
  have hle : lam ≤ 1 / lam := by rw [le_div_iff₀ h0]; nlinarith
  have hderiv : ∀ x ∈ Set.uIcc lam (1 / lam),
      HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (x / (1 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hd := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hx1)
    convert hd using 1
    field_simp; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x / (1 + x)) MeasureTheory.volume
      lam (1 / lam) :=
    (continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by change 1 + x ≠ 0; linarith [hx.1]).intervalIntegrable_of_Icc hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog_eq : Real.log (1 + 1 / lam) = Real.log (1 + lam) - Real.log lam := by
    rw [show 1 + 1 / lam = (1 + lam) / lam by field_simp; ring,
      Real.log_div (by positivity) h0.ne']
  linarith

/-- Elementary Cauchy--Schwarz lower bound
$1 - \lambda^2 + \lambda^3 + \lambda \log \lambda \le \widetilde{\mathcal{C}}(\lambda)$ valid for
all $\lambda \in [0, 1]$. -/
theorem cTilde_lower_elementary {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    1 - lam ^ 2 + lam ^ 3 + lam * Real.log lam ≤ cTilde lam := by
  rcases eq_or_lt_of_le hlam.1 with rfl | h0
  · simp
  rcases eq_or_lt_of_le hlam.2 with rfl | h1
  · simp
  rw [cTilde_of_mem_Ioo h0 h1]
  have hle : lam ≤ 1 / lam := by rw [le_div_iff₀ h0]; nlinarith
  have hint_lo : IntervalIntegrable (fun x : ℝ ↦ x / (1 + x)) MeasureTheory.volume
      lam (1 / lam) :=
    (continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by change 1 + x ≠ 0; linarith [hx.1]).intervalIntegrable_of_Icc hle
  have hmono : (∫ x in lam..(1 / lam), x / (1 + x)) ≤
      ∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x) :=
    intervalIntegral.integral_mono_on hle hint_lo (intervalIntegrable_max_aTilde_bTilde h0 h1)
      fun x hx ↦ (div_one_add_le_aTilde (h0.le.trans hx.1)).trans (le_max_left _ _)
  rw [integral_div_one_add h0 h1] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono h0.le
  have hexpand : lam ^ 3 + lam * (1 / lam - lam + Real.log lam) =
      1 - lam ^ 2 + lam ^ 3 + lam * Real.log lam := by field_simp; ring
  linarith

/-- Elementary upper bound $\widetilde{\mathcal{C}}(\lambda) \le 1 - \lambda^2 + \lambda^3$ valid
for all $\lambda \in [0, 1]$. -/
theorem cTilde_upper_elementary {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    cTilde lam ≤ 1 - lam ^ 2 + lam ^ 3 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | h0
  · simp
  rcases eq_or_lt_of_le hlam.2 with rfl | h1
  · simp
  rw [cTilde_of_mem_Ioo h0 h1]
  have hle : lam ≤ 1 / lam := by rw [le_div_iff₀ h0]; nlinarith
  have hmono : (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) ≤
      ∫ _ in lam..(1 / lam), (1 : ℝ) :=
    intervalIntegral.integral_mono_on hle (intervalIntegrable_max_aTilde_bTilde h0 h1)
      intervalIntegrable_const fun x hx ↦
      max_le (aTilde_le_one (h0.le.trans hx.1)) (bTilde_le_one h0.le h1 hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono h0.le
  have hexpand : lam ^ 3 + lam * (1 / lam - lam) = 1 - lam ^ 2 + lam ^ 3 := by field_simp; ring
  linarith

/-- For every $\lambda \in [0, 1]$, $\widetilde{\mathcal{C}}(\lambda) \le 1$. -/
theorem cTilde_le_one {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) : cTilde lam ≤ 1 :=
  (cTilde_upper_elementary hlam).trans (by nlinarith [hlam.1, hlam.2, sq_nonneg lam])

private lemma continuousOn_cTilde_Ioo : ContinuousOn cTilde (Set.Ioo 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let θ₀ : ℝ → ℝ := fun u ↦ vartheta (max u 0)
  have hθ₀ : Continuous θ₀ :=
    continuousOn_vartheta.comp_continuous (continuous_id.max continuous_const)
      fun u ↦ le_max_right u 0
  let f : Set.Ioo (0 : ℝ) 1 → ℝ → ℝ := fun lam x ↦
    max (x * θ₀ x) (lam.1 + (x - lam.1) * (1 - lam.1) * θ₀ ((x - lam.1) / (1 - lam.1)))
  have hf : Continuous f.uncurry := by
    have hlam : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ ↦ p.2) := continuous_snd
    have h1sub : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ ↦ 1 - p.1.1) :=
      continuous_const.sub hlam
    have hdiv : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ ↦ (p.2 - p.1.1) / (1 - p.1.1)) :=
      (hx.sub hlam).div h1sub fun p ↦ by linarith [p.1.2.2]
    exact (hx.mul (hθ₀.comp hx)).max
      (hlam.add (((hx.sub hlam).mul h1sub).mul (hθ₀.comp hdiv)))
  have hinv_cont : Continuous (fun lam : Set.Ioo (0 : ℝ) 1 ↦ 1 / lam.1) :=
    continuous_const.div continuous_subtype_val fun lam ↦ lam.2.1.ne'
  have hg₁ : Continuous (fun lam : Set.Ioo (0 : ℝ) 1 ↦ ∫ x in (1 : ℝ)..(1 / lam.1), f lam x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hinv_cont
  have hg₂ : Continuous (fun lam : Set.Ioo (0 : ℝ) 1 ↦ ∫ x in (1 : ℝ)..lam.1, f lam x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_subtype_val
  have heq : (Set.Ioo (0 : ℝ) 1).domRestrict cTilde =
      fun lam : Set.Ioo (0 : ℝ) 1 ↦
        lam.1 ^ 3 + lam.1 *
          ((∫ x in (1 : ℝ)..(1 / lam.1), f lam x) - (∫ x in (1 : ℝ)..lam.1, f lam x)) := by
    ext lam
    rw [Set.domRestrict_apply, cTilde_of_mem_Ioo lam.2.1 lam.2.2]
    congr 2
    have hf_lam : Continuous (f lam) := hf.comp (continuous_const.prodMk continuous_id)
    have hsplit : (∫ x in lam.1..(1 / lam.1), f lam x) =
        (∫ x in (1 : ℝ)..(1 / lam.1), f lam x) - (∫ x in (1 : ℝ)..lam.1, f lam x) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf_lam.intervalIntegrable (μ := MeasureTheory.volume) lam.1 1)
        (hf_lam.intervalIntegrable (μ := MeasureTheory.volume) 1 (1 / lam.1))
      rw [← hadd, intervalIntegral.integral_symm 1 lam.1]; ring
    rw [← hsplit]
    have hle : lam.1 ≤ 1 / lam.1 := by rw [le_div_iff₀ lam.2.1]; nlinarith [lam.2.1, lam.2.2]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : 0 ≤ x := lam.2.1.le.trans hx.1
    have hu0 : 0 ≤ (x - lam.1) / (1 - lam.1) :=
      div_nonneg (by linarith [hx.1]) (by linarith [lam.2.2])
    simp only [f, θ₀, aTilde, bTilde, max_eq_left hx0, max_eq_left hu0]
  rw [heq]
  exact (continuous_subtype_val.pow 3).add (continuous_subtype_val.mul (hg₁.sub hg₂))

/-- Continuity of $\widetilde{\mathcal{C}}$ on the full closed interval $[0, 1]$, confirming that
$\widetilde{\mathcal{C}}(0) = 1$ and $\widetilde{\mathcal{C}}(1) = 1$ continuously extend the
integral formula from $(0, 1)$. -/
theorem continuousOn_cTilde : ContinuousOn cTilde (Set.Icc 0 1) := by
  intro lam₀ hlam₀
  let f_lo : ℝ → ℝ := fun t ↦ 1 - t ^ 2 + t ^ 3 + t * Real.log t
  let f_hi : ℝ → ℝ := fun t ↦ 1 - t ^ 2 + t ^ 3
  have hlo_cont : Continuous f_lo :=
    ((continuous_const.sub (continuous_id.pow 2)).add (continuous_id.pow 3)).add
      Real.continuous_mul_log
  have hhi_cont : Continuous f_hi :=
    (continuous_const.sub (continuous_id.pow 2)).add (continuous_id.pow 3)
  rcases eq_or_lt_of_le hlam₀.1 with rfl | h0
  · rw [ContinuousWithinAt, cTilde_zero]
    have hlo0 : ContinuousWithinAt f_lo (Set.Icc 0 1) 0 := hlo_cont.continuousAt.continuousWithinAt
    have hhi0 : ContinuousWithinAt f_hi (Set.Icc 0 1) 0 := hhi_cont.continuousAt.continuousWithinAt
    rw [ContinuousWithinAt, show f_lo 0 = 1 by simp [f_lo]] at hlo0
    rw [ContinuousWithinAt, show f_hi 0 = 1 by simp [f_hi]] at hhi0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo0 hhi0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using cTilde_lower_elementary ht
    · filter_upwards [self_mem_nhdsWithin] with t ht using cTilde_upper_elementary ht
  rcases eq_or_lt_of_le hlam₀.2 with rfl | h1
  · rw [ContinuousWithinAt, cTilde_one]
    have hlo1 : ContinuousWithinAt f_lo (Set.Icc 0 1) 1 := hlo_cont.continuousAt.continuousWithinAt
    have hhi1 : ContinuousWithinAt f_hi (Set.Icc 0 1) 1 := hhi_cont.continuousAt.continuousWithinAt
    rw [ContinuousWithinAt, show f_lo 1 = 1 by simp [f_lo]] at hlo1
    rw [ContinuousWithinAt, show f_hi 1 = 1 by simp [f_hi]] at hhi1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo1 hhi1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using cTilde_lower_elementary ht
    · filter_upwards [self_mem_nhdsWithin] with t ht using cTilde_upper_elementary ht
  · exact (continuousOn_cTilde_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)).continuousWithinAt

/-- The variational constant $\widetilde{c}_2 = \min_{0 \le \lambda \le 1} \widetilde{\mathcal{C}}
(\lambda)$, defined as $\inf_{\lambda \in [0, 1]} \widetilde{\mathcal{C}}(\lambda)$. -/
noncomputable def c2Tilde : ℝ := sInf (cTilde '' Set.Icc 0 1)

/-- Unfolding identity for `c2Tilde`. -/
theorem c2Tilde_def : c2Tilde = sInf (cTilde '' Set.Icc 0 1) := by rfl

/-- Compactness of $[0, 1]$ and continuity of $\widetilde{\mathcal{C}}$ ensure that `c2Tilde` is
the least element (attained minimum) of $\widetilde{\mathcal{C}}([0, 1])$. -/
theorem isLeast_c2Tilde : IsLeast (cTilde '' Set.Icc 0 1) c2Tilde :=
  (isCompact_Icc.image_of_continuousOn continuousOn_cTilde).isLeast_sInf
    ((Set.nonempty_Icc.mpr zero_le_one).image cTilde)

/-- Existence of a minimizer $\lambda \in [0, 1]$ with
$\widetilde{\mathcal{C}}(\lambda) = \widetilde{c}_2$. -/
theorem exists_mem_Icc_cTilde_eq_c2Tilde : ∃ lam ∈ Set.Icc (0 : ℝ) 1, cTilde lam = c2Tilde :=
  isLeast_c2Tilde.1

/-- For every $\lambda \in [0, 1]$, $\widetilde{c}_2 \le \widetilde{\mathcal{C}}(\lambda)$. -/
theorem c2Tilde_le_cTilde {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : c2Tilde ≤ cTilde lam :=
  isLeast_c2Tilde.2 ⟨lam, ⟨h0, h1⟩, rfl⟩

/-! ### Integer-multiplicity support inequality and subspace sunflower union bounds -/

/-- Pointwise quadratic-linear minorant for the positive-integer indicator: for every $z \in
\mathbb{N}$ and every integer $h \ge 1$,
$\frac{2z}{h + 1} - \frac{z(z - 1)}{h(h + 1)} \le \mathbf{1}_{\{z > 0\}}$. -/
theorem indicator_pos_ge_linear_quad {z h : ℕ} (hh : 1 ≤ h) :
    (2 * (z : ℝ)) / ((h : ℝ) + 1) - (z : ℝ) * ((z : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) + 1)) ≤
      if 0 < z then 1 else 0 := by
  split_ifs with hz
  · have hh0 : (h : ℝ) ≠ 0 := by positivity
    have hdiff : 1 - ((2 * (z : ℝ)) / ((h : ℝ) + 1) -
        (z : ℝ) * ((z : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) + 1))) =
        ((z : ℝ) - (h : ℝ)) * ((z : ℝ) - (h : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) + 1)) := by
      field_simp; ring
    have hnum : 0 ≤ ((z : ℝ) - (h : ℝ)) * ((z : ℝ) - (h : ℝ) - 1) := by
      rcases le_or_gt z h with hzh | hzh
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by linarith [Nat.cast_le (α := ℝ).mpr hzh])
          (by linarith [Nat.cast_le (α := ℝ).mpr hzh])
      · have h1 : (h : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzh
        exact mul_nonneg (by linarith) (by linarith)
    have hquot : 0 ≤ ((z : ℝ) - (h : ℝ)) * ((z : ℝ) - (h : ℝ) - 1) /
        ((h : ℝ) * ((h : ℝ) + 1)) := div_nonneg hnum (by positivity)
    linarith
  · obtain rfl : z = 0 := by omega
    simp

/-- Support lower bound from first-moment lower bound $A \le \sum_{x \in X} Z(x)$ and second
factorial moment upper bound $\sum_{x \in X} Z(x)(Z(x) - 1) \le B$. -/
theorem mul_vartheta_div_le_card_filter_pos_of_bounds {α : Type*} (X : Finset α) (Z : α → ℕ)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ ∑ x ∈ X, (Z x : ℝ))
    (hB : ∑ x ∈ X, (Z x : ℝ) * ((Z x : ℝ) - 1) ≤ B) :
    A * vartheta (B / A) ≤ ((X.filter (fun x ↦ 0 < Z x)).card : ℝ) := by
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · simp
  have hu : 0 ≤ B / A := div_nonneg hB0 hApos.le
  set h : ℕ := Nat.floor (B / A) + 1
  have hh : 1 ≤ h := Nat.succ_pos _
  have hsum_ind :
      ∑ x ∈ X, ((2 * (Z x : ℝ)) / ((h : ℝ) + 1) -
          (Z x : ℝ) * ((Z x : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) + 1))) ≤
        ∑ x ∈ X, (if 0 < Z x then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun x _ ↦ indicator_pos_ge_linear_quad hh
  have hrhs : (∑ x ∈ X, (if 0 < Z x then (1 : ℝ) else 0)) =
      ((X.filter (fun x ↦ 0 < Z x)).card : ℝ) := by rw [← Finset.sum_filter]; simp
  have hlhs :
      ∑ x ∈ X, ((2 * (Z x : ℝ)) / ((h : ℝ) + 1) -
          (Z x : ℝ) * ((Z x : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) + 1))) =
        2 * (∑ x ∈ X, (Z x : ℝ)) / ((h : ℝ) + 1) -
          (∑ x ∈ X, (Z x : ℝ) * ((Z x : ℝ) - 1)) / ((h : ℝ) * ((h : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  have hmono1 : 2 * A / ((h : ℝ) + 1) ≤ 2 * (∑ x ∈ X, (Z x : ℝ)) / ((h : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmono2 :
      (∑ x ∈ X, (Z x : ℝ) * ((Z x : ℝ) - 1)) / ((h : ℝ) * ((h : ℝ) + 1)) ≤
        B / ((h : ℝ) * ((h : ℝ) + 1)) :=
    div_le_div_of_nonneg_right hB (by positivity)
  have halg :
      A * vartheta (B / A) = 2 * A / ((h : ℝ) + 1) - B / ((h : ℝ) * ((h : ℝ) + 1)) := by
    rw [vartheta_eq_floor_add_one hu]
    change A * ((2 * (h : ℝ) - B / A) / ((h : ℝ) * ((h : ℝ) + 1))) = _
    have hAne : A ≠ 0 := hApos.ne'
    have hh0 : (h : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- Integer-valued support inequality: for a finite set $X$ and $Z : X \to \mathbb{N}$ with
$M_1 = \sum_{x \in X} Z(x) > 0$ and $M_2 = \sum_{x \in X} Z(x)(Z(x) - 1)$, one has
$M_1 \vartheta(M_2 / M_1) \le |\{x \in X : Z(x) > 0\}|$. -/
theorem mul_vartheta_div_le_card_filter_pos {α : Type*} (X : Finset α) (Z : α → ℕ)
    (hM₁ : 0 < ∑ x ∈ X, (Z x : ℝ)) :
    (∑ x ∈ X, (Z x : ℝ)) *
        vartheta ((∑ x ∈ X, (Z x : ℝ) * ((Z x : ℝ) - 1)) / (∑ x ∈ X, (Z x : ℝ))) ≤
      ((X.filter (fun x ↦ 0 < Z x)).card : ℝ) := by
  refine mul_vartheta_div_le_card_filter_pos_of_bounds X Z hM₁.le ?_ le_rfl le_rfl
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rcases Nat.eq_zero_or_pos (Z x) with hz | hz
  · simp [hz]
  · have hz1 : (1 : ℝ) ≤ (Z x : ℝ) := by exact_mod_cast hz
    exact mul_nonneg (by positivity) (by linarith)

private lemma finset_biUnion_card_ge_vartheta {α : Type*} [DecidableEq α] {m : ℕ}
    (P : Fin m → Finset α) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcard : ∀ i, c ≤ ((P i).card : ℝ))
    (hinter : ∀ i j, i ≠ j → ((P i ∩ P j).card : ℝ) ≤ d) :
    (m : ℝ) * c * vartheta (((m : ℝ) - 1) * d / c) ≤ ((Finset.univ.biUnion P).card : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  let X : Finset α := Finset.univ.biUnion P
  let Z : α → ℕ := fun x ↦ (Finset.univ.filter (fun i : Fin m ↦ x ∈ P i)).card
  have hfilter_eq : X.filter (fun x ↦ 0 < Z x) = X := by
    ext x
    simp only [Finset.mem_filter, X, Z, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
    exact ⟨fun h ↦ h.1, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩, ⟨i, hi⟩⟩⟩
  have hM₁ : (m : ℝ) * c ≤ ∑ x ∈ X, (Z x : ℝ) := by
    have hswap : (∑ x ∈ X, (Z x : ℝ)) = ∑ i : Fin m, ((P i).card : ℝ) := by
      have h1 : ∀ x : α, (Z x : ℝ) = ∑ i : Fin m, (if x ∈ P i then (1 : ℝ) else 0) :=
        fun x ↦ by dsimp [Z]; rw [← Finset.sum_filter]; simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hsub : X.filter (fun x ↦ x ∈ P i) = P i := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp, X, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact fun hx ↦ ⟨i, hx⟩
      rw [hsub]; simp
    rw [hswap]
    exact (by simp : (m : ℝ) * c = ∑ _ : Fin m, c).trans_le
      (Finset.sum_le_sum fun i _ ↦ hcard i)
  have hM₂ : ∑ x ∈ X, (Z x : ℝ) * ((Z x : ℝ) - 1) ≤ (m : ℝ) * ((m : ℝ) - 1) * d := by
    have hpoint : ∀ x : α, (Z x : ℝ) * ((Z x : ℝ) - 1) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (if x ∈ P i ∧ x ∈ P j then (1 : ℝ) else 0) := by
      intro x
      set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ x ∈ P i)
      have hsplit :
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (if x ∈ P i ∧ x ∈ P j then (1 : ℝ) else 0) =
            ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, (if x ∈ P j then (1 : ℝ) else 0) := by
        rw [show S = Finset.univ.filter (fun i : Fin m ↦ x ∈ P i) from rfl,
          ← Finset.sum_filter_of_ne (p := fun i : Fin m ↦ x ∈ P i)]
        · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
        · intro i _ hsum_ne
          by_contra hni
          exact hsum_ne (by simp [hni])
      rw [hsplit]
      have hinner : ∀ i ∈ S,
          (∑ j ∈ Finset.univ.erase i, (if x ∈ P j then (1 : ℝ) else 0)) = (S.card : ℝ) - 1 := by
        intro i hi
        rw [← Finset.sum_filter]
        have herase : (Finset.univ.erase i).filter (fun j ↦ x ∈ P j) = S.erase i := by
          ext j; simp [S, Finset.mem_erase, Finset.mem_filter]
        rw [herase, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩)]
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hpoint]; rw [Finset.sum_comm]
    have hpair :
        (∑ i : Fin m, ∑ x ∈ X, ∑ j ∈ Finset.univ.erase i,
            (if x ∈ P i ∧ x ∈ P j then (1 : ℝ) else 0)) =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((P i ∩ P j).card : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      have hinter_eq : X.filter (fun x ↦ x ∈ P i ∧ x ∈ P j) = P i ∩ P j := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, and_iff_right_iff_imp, X,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact fun h ↦ ⟨i, h.1⟩
      rw [hinter_eq]; simp
    rw [hpair]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      hinter i j (Finset.ne_of_mem_erase hj).symm).trans_eq ?_
    simp [Finset.card_erase_of_mem, Nat.cast_sub hm, mul_assoc]
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hA0 : 0 ≤ (m : ℝ) * c := mul_nonneg (by positivity) hc
  have hB0 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * d :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hd
  have hmain := mul_vartheta_div_le_card_filter_pos_of_bounds X Z hA0 hB0 hM₁ hM₂
  rw [hfilter_eq] at hmain
  have hdiv : (m : ℝ) * ((m : ℝ) - 1) * d / ((m : ℝ) * c) = ((m : ℝ) - 1) * d / c := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp
  rwa [hdiv] at hmain

private lemma submodule_toFinset_card {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    (U : Submodule R W) [Fintype (U : Set W)] :
    (U : Set W).toFinset.card = Nat.card U := by
  rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]; rfl

/-- A family of submodules $(V_i)_{i \in \iota}$ of an $R$-module $W$ is a *sunflower* with common
core $L$ if every pair of distinct indices meets in $L$: $V_i \cap V_j = L$ for all $i \ne j$. -/
def IsSubspaceSunflower {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W] {ι : Type*}
    (V : ι → Submodule R W) (L : Submodule R W) : Prop :=
  ∀ i j, i ≠ j → V i ⊓ V j = L

/-- Unfolding identity for `IsSubspaceSunflower`. -/
theorem isSubspaceSunflower_def {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    {ι : Type*} (V : ι → Submodule R W) (L : Submodule R W) :
    IsSubspaceSunflower V L = (∀ i j, i ≠ j → V i ⊓ V j = L) := by
  rfl

/-- Equivalence characterizing `IsSubspaceSunflower`. -/
@[simp, grind =]
theorem isSubspaceSunflower_iff {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    {ι : Type*} {V : ι → Submodule R W} {L : Submodule R W} :
    IsSubspaceSunflower V L ↔ ∀ i j, i ≠ j → V i ⊓ V j = L :=
  Iff.rfl

/-- Lower bound on the union of $t$ subspaces of a finite-dimensional $\mathbb{F}_q$-vector space
when each subspace has cardinality $q^{D - 2}$ and each pairwise intersection has cardinality at
most $q^{D - 3}$ (parameterized by an arbitrary exponent $D \in \mathbb{N}$). -/
theorem subspace_union_ncard_ge_of_card_eq {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {D t : ℕ} (V : Fin t → Submodule F W)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (t : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) *
        vartheta (((t : ℝ) - 1) / (Fintype.card F : ℝ)) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) := by
  classical
  have _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  let P : Fin t → Finset W := fun i ↦ (V i : Set W).toFinset
  have hP_card : ∀ i, q ^ ((D : ℤ) - 2) ≤ ((P i).card : ℝ) := fun i ↦ by
    dsimp [P]; rw [submodule_toFinset_card, hcard i]
  have hP_inter : ∀ i j, i ≠ j → ((P i ∩ P j).card : ℝ) ≤ q ^ ((D : ℤ) - 3) := fun i j hij ↦ by
    have heq_set : P i ∩ P j = ((V i ⊓ V j : Submodule F W) : Set W).toFinset := by ext x; simp [P]
    rw [heq_set, submodule_toFinset_card]
    exact hinter i j hij
  have hbiUnion : ((Finset.univ.biUnion P).card : ℝ) =
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) := by
    congr 1; rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [P]
  have hmain := finset_biUnion_card_ge_vartheta P (by positivity) (by positivity) hP_card hP_inter
  rw [hbiUnion] at hmain
  have hratio : ((t : ℝ) - 1) * q ^ ((D : ℤ) - 3) / q ^ ((D : ℤ) - 2) = ((t : ℝ) - 1) / q := by
    rw [show (D : ℤ) - 2 = 1 + ((D : ℤ) - 3) by ring, zpow_add₀ hq.ne', zpow_one]
    have hq3 : q ^ ((D : ℤ) - 3) ≠ 0 := zpow_ne_zero _ hq.ne'
    field_simp
  rwa [hratio] at hmain

/-- Lower bound on the union of $t$ subspaces of a $D$-dimensional $\mathbb{F}_q$-vector space $W$
($D = \mathrm{finrank}_{\mathbb{F}_q} W$) when $|V_i| = q^{D - 2}$ and $|V_i \cap V_j| \le
q^{D - 3}$ for $i \ne j$. -/
theorem subspace_union_ncard_ge {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {t : ℕ} (V : Fin t → Submodule F W)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) =
      (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j → (Nat.card ↥(V i ⊓ V j) : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 3)) :
    (t : ℝ) * (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 2) *
        vartheta (((t : ℝ) - 1) / (Fintype.card F : ℝ)) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) :=
  subspace_union_ncard_ge_of_card_eq V hcard hinter

/-- Variant of `subspace_union_ncard_ge_of_card_eq` phrased with pairwise distinct subspaces
(`Function.Injective V`) and pairwise intersection bound on distinct subspaces $V_i \ne V_j$. -/
theorem subspace_union_ncard_ge_of_injective {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {D t : ℕ} (V : Fin t → Submodule F W)
    (hinj : Function.Injective V)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, V i ≠ V j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (t : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) *
        vartheta (((t : ℝ) - 1) / (Fintype.card F : ℝ)) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) :=
  subspace_union_ncard_ge_of_card_eq V hcard fun i j hij ↦ hinter i j (hinj.ne hij)

/-- `Finset.card` version of the basic subspace union bound on a finite $\mathbb{F}_q$-vector space
`[Fintype W]`. -/
theorem subspace_union_finset_card_ge {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {D t : ℕ} (V : Fin t → Submodule F W)
    [DecidablePred fun w : W ↦ ∃ i : Fin t, w ∈ V i]
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (t : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) *
        vartheta (((t : ℝ) - 1) / (Fintype.card F : ℝ)) ≤
      ((Finset.univ.filter (fun w : W ↦ ∃ i : Fin t, w ∈ V i)).card : ℝ) := by
  have hmain := subspace_union_ncard_ge_of_card_eq V hcard hinter
  have heq : Set.ncard (⋃ i : Fin t, (V i : Set W)) =
      (Finset.univ.filter (fun w : W ↦ ∃ i : Fin t, w ∈ V i)).card := by
    rw [Set.ncard_eq_toFinset_card _]; congr 1; ext w; simp
  rwa [heq] at hmain

/-- Exact union cardinality of a nonempty finite sunflower of submodules: if $r \ge 1$ and
$U_0, \ldots, U_{r-1}$ form a sunflower with core $L$, then
$\bigl|\bigcup_{i=0}^{r-1} U_i\bigr| = \sum_{i=0}^{r-1} |U_i| - (r - 1) |L|$. -/
theorem sunflower_union_ncard_eq {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [Finite W] {r : ℕ} (hr : 1 ≤ r) (U : Fin r → Submodule R W) (L : Submodule R W)
    (hsun : IsSubspaceSunflower U L) :
    (Set.ncard (⋃ i : Fin r, (U i : Set W)) : ℝ) =
      (∑ i : Fin r, (Nat.card (U i) : ℝ)) - ((r : ℝ) - 1) * (Nat.card L : ℝ) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hunion : (⋃ i : Fin 1, (U i : Set W)) = (U 0 : Set W) := by ext x; simp
    rw [hunion, ← Nat.card_coe_set_eq]
    change (Nat.card (U 0) : ℝ) = _
    rw [Fin.sum_univ_one]; norm_num
  · have hL_le : ∀ i : Fin r, L ≤ U i := by
      intro i
      let j : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      have hij : i ≠ j := by
        intro heq
        have hval := congrArg Fin.val heq; dsimp [j] at hval
        rcases Nat.lt_or_ge (i.1 + 1) r with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i.1 + 1 = r by omega, Nat.mod_self] at hval; omega
      rw [← hsun i j hij]; exact inf_le_left
    let core : Finset W := (L : Set W).toFinset
    let petal : Fin r → Finset W := fun i ↦ (U i : Set W).toFinset \ core
    have hdisj_petals : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) petal := by
      intro i _ j _ hij
      change Disjoint (petal i) (petal j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [petal, core, Finset.mem_sdiff, Set.mem_toFinset, SetLike.mem_coe] at hxi hxj
      exact hxi.2 (by rw [← hsun i j hij]; exact ⟨hxi.1, hxj.1⟩)
    have hdisj_core : Disjoint core (Finset.univ.biUnion petal) := by
      rw [Finset.disjoint_left]
      intro x hxcore hxpet
      rcases Finset.mem_biUnion.mp hxpet with ⟨i, _, hxi⟩
      exact (Finset.mem_sdiff.mp hxi).2 hxcore
    have hdecomp : (⋃ i : Fin r, (U i : Set W)).toFinset =
        core ∪ Finset.univ.biUnion petal := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_iUnion, SetLike.mem_coe, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, core, petal, Finset.mem_sdiff]
      exact ⟨fun ⟨i, hxi⟩ ↦ if hxL : x ∈ L then Or.inl hxL else Or.inr ⟨i, hxi, hxL⟩,
        fun h ↦ h.elim (fun hxL ↦ ⟨⟨0, by omega⟩, hL_le ⟨0, by omega⟩ hxL⟩)
          fun ⟨i, hxi, _⟩ ↦ ⟨i, hxi⟩⟩
    have hpetal_card : ∀ i : Fin r, ((petal i).card : ℝ) =
        (Nat.card (U i) : ℝ) - (Nat.card L : ℝ) := by
      intro i
      have hsub : core ⊆ (U i : Set W).toFinset := fun x hx ↦
        Set.mem_toFinset.mpr (hL_le i (Set.mem_toFinset.mp hx))
      dsimp [petal]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.cast_sub (Finset.card_le_card hsub), submodule_toFinset_card,
        show core.card = Nat.card L from submodule_toFinset_card L]
    rw [Set.ncard_eq_toFinset_card', hdecomp, Finset.card_union_of_disjoint hdisj_core,
      Finset.card_biUnion hdisj_petals, Nat.cast_add, Nat.cast_sum,
      show core.card = Nat.card L from submodule_toFinset_card L]
    simp_rw [hpetal_card, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Sunflower-prefix subspace union lower bound (parameterized by exponent $D \in \mathbb{N}$):
if $V_0, \ldots, V_{t-1}$ have size $q^{D - 2}$, pairwise intersections of size at most $q^{D - 3}$,
and the first $r$ subspaces ($1 \le r \le \min(q, t)$) form a sunflower with core $L$ of size at
most $q^{D - 3}$, then
$\bigl|\bigcup_{i=0}^{t-1} V_i\bigr| \ge r q^{D - 2} - (r - 1) q^{D - 3} +
(t - r)(q - r) q^{D - 3} \vartheta\bigl(\frac{t - r - 1}{q - r}\bigr)$ (with the tail term equal
to $0$ when $t = r$ or $r = q$). -/
theorem subspace_sunflower_union_ncard_ge_of_card_eq {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {D r t : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F) (hrt : r ≤ t)
    (V : Fin t → Submodule F W) (L : Submodule F W)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3))
    (hsun : IsSubspaceSunflower (fun i : Fin r ↦ V (Fin.castLE hrt i)) L)
    (hL : (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (r : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) -
        ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) +
        (if t = r ∨ r = Fintype.card F then 0
         else ((t : ℝ) - r) * ((Fintype.card F : ℝ) - r) *
           (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) *
           vartheta (((t : ℝ) - r - 1) / ((Fintype.card F : ℝ) - r))) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) := by
  classical
  have _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  let U : Fin r → Submodule F W := fun i ↦ V (Fin.castLE hrt i)
  let A : Set W := ⋃ i : Fin r, (U i : Set W)
  have hA_lb : (r : ℝ) * q ^ ((D : ℤ) - 2) - ((r : ℝ) - 1) * q ^ ((D : ℤ) - 3) ≤
      (Set.ncard A : ℝ) := by
    rw [sunflower_union_ncard_eq hr1 U L hsun]
    have hsum : (∑ i : Fin r, (Nat.card (U i) : ℝ)) = (r : ℝ) * q ^ ((D : ℤ) - 2) := by
      simp_rw [U, hcard]; simp
    rw [hsum]
    have hr_nonneg : 0 ≤ (r : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]
    linarith [mul_le_mul_of_nonneg_left hL hr_nonneg]
  split_ifs with hdeg
  · rw [add_zero]
    refine hA_lb.trans ?_
    exact_mod_cast Set.ncard_le_ncard (s := A) (t := ⋃ i : Fin t, (V i : Set W))
      fun x hx ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨Fin.castLE hrt i, hxi⟩
  · push Not at hdeg
    have hrt_lt : r < t := lt_of_le_of_ne hrt hdeg.1.symm
    have hrq_lt : r < Fintype.card F := lt_of_le_of_ne hrq hdeg.2
    set s : ℕ := t - r
    let idx : Fin s → Fin t := fun j ↦ ⟨r + j.1, by omega⟩
    let B : Fin s → Finset W := fun j ↦ (V (idx j) : Set W).toFinset \ A.toFinset
    have hq_pow : q ^ ((D : ℤ) - 2) = q * q ^ ((D : ℤ) - 3) := by
      rw [show (D : ℤ) - 2 = 1 + ((D : ℤ) - 3) by ring, zpow_add₀ hq.ne', zpow_one]
    have hB_card : ∀ j : Fin s, (q - r) * q ^ ((D : ℤ) - 3) ≤ ((B j).card : ℝ) := by
      intro j
      let Vj : Finset W := (V (idx j) : Set W).toFinset
      let Ij : Fin r → Finset W :=
        fun i ↦ ((V (idx j) ⊓ U i : Submodule F W) : Set W).toFinset
      have hcov : Vj ⊆ B j ∪ Finset.univ.biUnion Ij := by
        intro x hx
        by_cases hxA : x ∈ A.toFinset
        · rcases Set.mem_iUnion.mp (Set.mem_toFinset.mp hxA) with ⟨i, hxi⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hx, hxi⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
      have hcard_le : (Vj.card : ℝ) ≤ ((B j).card : ℝ) + ∑ i : Fin r, ((Ij i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hVj : (Vj.card : ℝ) = q * q ^ ((D : ℤ) - 3) := by
        dsimp [Vj]; rw [submodule_toFinset_card, hcard (idx j), hq_pow]
      have hIj_ub : (∑ i : Fin r, ((Ij i).card : ℝ)) ≤ (r : ℝ) * q ^ ((D : ℤ) - 3) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ q ^ ((D : ℤ) - 3)) fun i _ ↦ ?_).trans_eq (by simp)
        rw [show (Ij i).card = Nat.card ↥(V (idx j) ⊓ U i) from
          submodule_toFinset_card (V (idx j) ⊓ U i)]
        exact hinter (idx j) (Fin.castLE hrt i) fun hsame ↦ by
          have hval := congrArg Fin.val hsame; dsimp [idx] at hval; omega
      linarith
    have hB_inter : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ →
        ((B j₁ ∩ B j₂).card : ℝ) ≤ q ^ ((D : ℤ) - 3) := by
      intro j₁ j₂ hne
      have hsub : B j₁ ∩ B j₂ ⊆ ((V (idx j₁) ⊓ V (idx j₂) : Submodule F W) : Set W).toFinset := by
        intro x hx
        simp only [B, Finset.mem_inter, Finset.mem_sdiff, Set.mem_toFinset] at hx ⊢
        exact ⟨hx.1.1, hx.2.1⟩
      have hle_nat : (B j₁ ∩ B j₂).card ≤ Nat.card ↥(V (idx j₁) ⊓ V (idx j₂)) :=
        (Finset.card_le_card hsub).trans_eq (submodule_toFinset_card _)
      refine (Nat.cast_le.mpr hle_nat).trans (hinter (idx j₁) (idx j₂) fun hsame ↦ hne ?_)
      ext; have hval := congrArg Fin.val hsame; dsimp [idx] at hval; omega
    have hqr_pos : 0 < q - r := sub_pos.mpr (Nat.cast_lt.mpr hrq_lt)
    have hB_union := finset_biUnion_card_ge_vartheta B (by positivity) (by positivity)
      hB_card hB_inter
    have hs_cast : (s : ℝ) = (t : ℝ) - r := Nat.cast_sub hrt
    have hratio : ((s : ℝ) - 1) * q ^ ((D : ℤ) - 3) / ((q - r) * q ^ ((D : ℤ) - 3)) =
        ((t : ℝ) - r - 1) / (q - r) := by
      rw [hs_cast]
      have hq3 : q ^ ((D : ℤ) - 3) ≠ 0 := zpow_ne_zero _ hq.ne'
      have hqr_ne : q - r ≠ 0 := hqr_pos.ne'
      field_simp
    rw [hratio, hs_cast] at hB_union
    have hdisj : Disjoint A.toFinset (Finset.univ.biUnion B) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_biUnion.mp hxB with ⟨j, _, hxj⟩
      exact (Finset.mem_sdiff.mp hxj).2 hxA
    have htotal : (⋃ i : Fin t, (V i : Set W)).toFinset =
        A.toFinset ∪ Finset.univ.biUnion B := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_iUnion, SetLike.mem_coe, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, hxi⟩
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · refine Or.inr ⟨⟨i.1 - r, by omega⟩, ?_, hxA⟩
          have hi_ge : r ≤ i.1 := by
            by_contra hlt; push Not at hlt
            exact hxA (Set.mem_iUnion.mpr ⟨⟨i.1, hlt⟩, by simpa [U, Fin.castLE] using hxi⟩)
          rwa [show idx ⟨i.1 - r, by omega⟩ = i by ext; dsimp [idx]; omega]
      · rintro (hxA | ⟨j, hxj, _⟩)
        · rcases Set.mem_iUnion.mp hxA with ⟨i, hxi⟩
          exact ⟨Fin.castLE hrt i, hxi⟩
        · exact ⟨idx j, hxj⟩
    have hncard_split : (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) =
        (Set.ncard A : ℝ) + ((Finset.univ.biUnion B).card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', htotal,
        Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    rw [hncard_split]
    linarith [show ((t : ℝ) - r) * (q - r) * q ^ ((D : ℤ) - 3) *
        vartheta (((t : ℝ) - r - 1) / (q - r)) =
        ((t : ℝ) - r) * ((q - r) * q ^ ((D : ℤ) - 3)) *
        vartheta (((t : ℝ) - r - 1) / (q - r)) by ring]

/-- Sunflower-prefix subspace union lower bound in a $D$-dimensional $\mathbb{F}_q$-vector space
($D = \mathrm{finrank}_{\mathbb{F}_q} W$). -/
theorem subspace_sunflower_union_ncard_ge {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {r t : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F) (hrt : r ≤ t)
    (V : Fin t → Submodule F W) (L : Submodule F W)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) =
      (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j → (Nat.card ↥(V i ⊓ V j) : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 3))
    (hsun : IsSubspaceSunflower (fun i : Fin r ↦ V (Fin.castLE hrt i)) L)
    (hL : (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 3)) :
    (r : ℝ) * (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 2) -
        ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 3) +
        (if t = r ∨ r = Fintype.card F then 0
         else ((t : ℝ) - r) * ((Fintype.card F : ℝ) - r) *
           (Fintype.card F : ℝ) ^ ((Module.finrank F W : ℤ) - 3) *
           vartheta (((t : ℝ) - r - 1) / ((Fintype.card F : ℝ) - r))) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) :=
  subspace_sunflower_union_ncard_ge_of_card_eq hr1 hrq hrt V L hcard hinter hsun hL

/-- Variant of `subspace_sunflower_union_ncard_ge_of_card_eq` phrased with pairwise distinct
subspaces (`Function.Injective V`) and intersection bound on distinct subspaces $V_i \ne V_j$. -/
theorem subspace_sunflower_union_ncard_ge_of_injective {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {D r t : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F) (hrt : r ≤ t)
    (V : Fin t → Submodule F W) (L : Submodule F W)
    (hinj : Function.Injective V)
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, V i ≠ V j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3))
    (hsun : IsSubspaceSunflower (fun i : Fin r ↦ V (Fin.castLE hrt i)) L)
    (hL : (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (r : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) -
        ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) +
        (if t = r ∨ r = Fintype.card F then 0
         else ((t : ℝ) - r) * ((Fintype.card F : ℝ) - r) *
           (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) *
           vartheta (((t : ℝ) - r - 1) / ((Fintype.card F : ℝ) - r))) ≤
      (Set.ncard (⋃ i : Fin t, (V i : Set W)) : ℝ) :=
  subspace_sunflower_union_ncard_ge_of_card_eq hr1 hrq hrt V L hcard
    (fun i j hij ↦ hinter i j (hinj.ne hij)) hsun hL

/-- `Finset.card` version of the sunflower-prefix subspace union lower bound on `[Fintype W]`. -/
theorem subspace_sunflower_union_finset_card_ge {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {D r t : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F) (hrt : r ≤ t)
    (V : Fin t → Submodule F W) (L : Submodule F W)
    [DecidablePred fun w : W ↦ ∃ i : Fin t, w ∈ V i]
    (hcard : ∀ i, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hinter : ∀ i j, i ≠ j →
      (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3))
    (hsun : IsSubspaceSunflower (fun i : Fin r ↦ V (Fin.castLE hrt i)) L)
    (hL : (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) :
    (r : ℝ) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) -
        ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) +
        (if t = r ∨ r = Fintype.card F then 0
         else ((t : ℝ) - r) * ((Fintype.card F : ℝ) - r) *
           (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) *
           vartheta (((t : ℝ) - r - 1) / ((Fintype.card F : ℝ) - r))) ≤
      ((Finset.univ.filter (fun w : W ↦ ∃ i : Fin t, w ∈ V i)).card : ℝ) := by
  have hmain := subspace_sunflower_union_ncard_ge_of_card_eq hr1 hrq hrt V L hcard hinter hsun hL
  have heq : Set.ncard (⋃ i : Fin t, (V i : Set W)) =
      (Finset.univ.filter (fun w : W ↦ ∃ i : Fin t, w ∈ V i)).card := by
    rw [Set.ncard_eq_toFinset_card _]; congr 1; ext w; simp
  rwa [heq] at hmain

/-- Algebraic consistency of the `if`-guarded sunflower tail term: because the factors
$(t - r)$ and $(q - r)$ vanish at $t = r$ and $r = q$ respectively, the guarded tail term agrees
identically with the unguarded product in $\mathbb{R}$. -/
theorem sunflower_tail_term_eq_unguarded (t r q : ℕ) (P : ℝ) :
    (if t = r ∨ r = q then (0 : ℝ)
     else ((t : ℝ) - r) * ((q : ℝ) - r) * P *
       vartheta (((t : ℝ) - r - 1) / ((q : ℝ) - r))) =
      ((t : ℝ) - r) * ((q : ℝ) - r) * P *
        vartheta (((t : ℝ) - r - 1) / ((q : ℝ) - r)) := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · rfl

/-- Non-vacuity witness for `IsSubspaceSunflower` and the codimension-two subspace hypotheses:
for any field $F$ and any injective family $a : \iota \to F$, the lines spanned by $(1, a_i, 0)$
in $F^3$ form a sunflower with core $\perp$. -/
theorem isSubspaceSunflower_span_lines_fin3 {F ι : Type*} [Field F] {a : ι → F}
    (ha : Function.Injective a) :
    IsSubspaceSunflower
      (fun i : ι ↦ Submodule.span F ({![1, a i, 0]} : Set (Fin 3 → F))) ⊥ := by
  intro i j hij
  rw [eq_bot_iff]
  rintro v ⟨hvi, hvj⟩
  dsimp only at hvi hvj
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvi hvj
  rcases hvi with ⟨c₁, rfl⟩
  rcases hvj with ⟨c₂, hc⟩
  have h0 : c₂ * 1 = c₁ * 1 := congrFun hc 0
  have h1 : c₂ * a j = c₁ * a i := congrFun hc 1
  simp only [mul_one] at h0; rw [h0] at h1
  have hc₁ : c₁ = 0 := by
    by_contra hne
    exact hij (ha (mul_left_cancel₀ hne h1.symm))
  simp [hc₁]

/-! ### Rigorous bounds on the variational constant $\widetilde{c}_2$ -/

private lemma hasDerivAt_atanh_poly (c₇ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + c₇ * x ^ 7))
      (2 * (1 + t ^ 2 + t ^ 4 + 7 * c₇ * t ^ 6)) t := by
  have h := ((((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3)).add
    ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).const_mul c₇)).const_mul 2
  convert h using 1; push_cast; ring

private lemma log_twelve_div_twenty_five_bounds :
    -(734 : ℝ) / 1000 < Real.log (12 / 25) ∧ Real.log (12 / 25) < -(7339 : ℝ) / 10000 := by
  set u : ℝ := 13 / 37
  have hu_pos : 0 < u := by norm_num [u]
  have hu_lt : u < 1 := by norm_num [u]
  have hlog_inv : Real.log ((1 + u) / (1 - u)) = -Real.log (12 / 25) := by
    rw [show (1 + u) / (1 - u) = (12 / 25 : ℝ)⁻¹ by norm_num [u], Real.log_inv]
  have hderiv_atanh : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2, hu_lt]
    have hd1 := ((hasDerivAt_id' t).const_add 1).log ht1
    have hd2 := ((hasDerivAt_id' t).const_sub 1).log ht2
    have hcongr : (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
        fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x) := by
      have hopen : IsOpen {x : ℝ | 0 < 1 + x ∧ 0 < 1 - x} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt continuous_const (continuous_const.sub continuous_id))
      filter_upwards [hopen.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2, hu_lt]⟩] with x hx
      exact Real.log_div hx.1.ne' hx.2.ne'
    convert (hd1.sub hd2).congr_of_eventuallyEq hcongr using 1
    have : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [this]; field_simp; ring
  let P_lo : ℝ → ℝ := fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + (1 / 7 : ℝ) * t ^ 7)
  let g_lo : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - P_lo t
  have hg_lo_mono : MonotoneOn g_lo (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ ((hderiv_atanh t ht).continuousAt.sub (by fun_prop)).continuousWithinAt)
      (f' := fun t ↦ 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + 7 * (1 / 7 : ℝ) * t ^ 6)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact ((hderiv_atanh t ⟨ht.1.le, ht.2.le⟩).sub
        (hasDerivAt_atanh_poly (1 / 7) t)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu_lt]
      rw [show 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + 7 * (1 / 7 : ℝ) * t ^ 6) =
          2 * t ^ 8 / (1 - t ^ 2) by field_simp; ring]
      positivity
  have hlo_ineq : P_lo u ≤ Real.log ((1 + u) / (1 - u)) := by
    have h0u := hg_lo_mono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
    rw [show g_lo 0 = 0 by simp [g_lo, P_lo]] at h0u; dsimp [g_lo] at h0u; linarith
  let c_rem : ℝ := 1 - u ^ 2
  have hc_rem : 0 < c_rem := by norm_num [c_rem, u]
  let P_hi : ℝ → ℝ := fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + (1 / (7 * c_rem)) * t ^ 7)
  let g_hi : ℝ → ℝ := fun t ↦ P_hi t - Real.log ((1 + t) / (1 - t))
  have hg_hi_mono : MonotoneOn g_hi (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ ((Continuous.continuousAt (by fun_prop)).sub
        (hderiv_atanh t ht).continuousAt).continuousWithinAt)
      (f' := fun t ↦ 2 * (1 + t ^ 2 + t ^ 4 + 7 * (1 / (7 * c_rem)) * t ^ 6) -
        2 / (1 - t ^ 2)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact ((hasDerivAt_atanh_poly (1 / (7 * c_rem)) t).sub
        (hderiv_atanh t ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu_lt]
      have hc_ne : c_rem ≠ 0 := hc_rem.ne'
      have hid : 2 * (1 + t ^ 2 + t ^ 4 + 7 * (1 / (7 * c_rem)) * t ^ 6) - 2 / (1 - t ^ 2) =
          2 * t ^ 6 * (u ^ 2 - t ^ 2) / (c_rem * (1 - t ^ 2)) := by
        have hcr : c_rem = 1 - u ^ 2 := rfl
        field_simp; rw [hcr]; ring
      rw [hid]
      apply div_nonneg (mul_nonneg (by positivity) _) (by positivity)
      linarith [sq_le_sq' (by linarith [ht.1, hu_pos]) ht.2.le]
  have hhi_ineq : Real.log ((1 + u) / (1 - u)) ≤ P_hi u := by
    have h0u := hg_hi_mono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
    rw [show g_hi 0 = 0 by simp [g_hi, P_hi]] at h0u; dsimp [g_hi] at h0u; linarith
  rw [hlog_inv] at hlo_ineq hhi_ineq
  have hnum_lo : (7339 : ℝ) / 10000 < P_lo u := by norm_num [P_lo, u]
  have hnum_hi : P_hi u < (734 : ℝ) / 1000 := by norm_num [P_hi, c_rem, u]
  constructor <;> linarith

/-- Rigorous lower bound $\widetilde{c}_2 > 0.5278$ on the variational constant. -/
theorem c2Tilde_gt : (5278 : ℝ) / 10000 < c2Tilde := by
  obtain ⟨lam, hlam, hmin⟩ := exists_mem_Icc_cTilde_eq_c2Tilde
  rw [← hmin]
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · rw [cTilde_zero]; norm_num
  set Fb : ℝ → ℝ := fun t ↦ 1 - t ^ 2 + t ^ 3 + t * Real.log t
  set Fbp : ℝ → ℝ := fun t ↦ 1 - 2 * t + 3 * t ^ 2 + Real.log t
  set lam₀ : ℝ := 12 / 25
  have hlam₀_pos : 0 < lam₀ := by norm_num [lam₀]
  have hFb_deriv : ∀ t : ℝ, 0 < t → HasDerivAt Fb (Fbp t) t := by
    intro t ht; dsimp [Fb, Fbp]
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).add
      (hasDerivAt_pow 3 t)).add ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne'))
    convert hd using 1; have : t ≠ 0 := ht.ne'; push_cast; field_simp; ring
  let H : ℝ → ℝ := fun t ↦
    Fb t - (Fb lam₀ + Fbp lam₀ * (t - lam₀) + (289 : ℝ) / 200 * (t - lam₀) ^ 2)
  let Hp : ℝ → ℝ := fun t ↦ Fbp t - Fbp lam₀ - (289 : ℝ) / 100 * (t - lam₀)
  have hH_deriv : ∀ t : ℝ, 0 < t → HasDerivAt H (Hp t) t := by
    intro t ht; dsimp [H, Hp]
    have hq := ((((hasDerivAt_id' t).sub_const lam₀).const_mul (Fbp lam₀)).const_add
      (Fb lam₀)).add ((((hasDerivAt_id' t).sub_const lam₀).pow 2).const_mul ((289 : ℝ) / 200))
    convert (hFb_deriv t ht).sub hq using 1; push_cast; ring
  have hHp_deriv : ∀ t : ℝ, 0 < t → HasDerivAt Hp (6 * t + t⁻¹ - (489 : ℝ) / 100) t := by
    intro t ht; dsimp [Hp, Fbp]
    have hp := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).add
      ((hasDerivAt_pow 2 t).const_mul 3)).add (Real.hasDerivAt_log ht.ne')).sub_const
      (Fbp lam₀)).sub (((hasDerivAt_id' t).sub_const lam₀).const_mul ((289 : ℝ) / 100))
    convert hp using 1; push_cast; ring
  have hHp_mono : MonotoneOn Hp (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hHp_deriv t ht).continuousAt.continuousWithinAt)
      (f' := fun t ↦ 6 * t + t⁻¹ - (489 : ℝ) / 100)
      (fun t ht ↦ by rw [interior_Ioi] at ht; exact (hHp_deriv t ht).hasDerivWithinAt) ?_
    intro t ht; rw [interior_Ioi] at ht; change 0 < t at ht
    rw [show 6 * t + t⁻¹ - (489 : ℝ) / 100 = (6 * t ^ 2 - (489 : ℝ) / 100 * t + 1) / t by
      have : t ≠ 0 := ht.ne'; field_simp; ring]
    exact div_nonneg (by nlinarith [sq_nonneg (t - 489 / 1200)]) ht.le
  have hH_nonneg : 0 ≤ H lam := by
    have hHp0 : Hp lam₀ = 0 := by simp [Hp]
    have hH0 : H lam₀ = 0 := by simp [H]
    rcases le_total lam lam₀ with hle | hge
    · have hanti : AntitoneOn H (Set.Icc lam lam₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc lam lam₀)
          (fun t ht ↦ (hH_deriv t (lt_of_lt_of_le hlam0 ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht; exact (hH_deriv t (hlam0.trans ht.1)).hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            simpa [hHp0] using hHp_mono (hlam0.trans ht.1) hlam₀_pos ht.2.le
      linarith [hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle]
    · have hmono : MonotoneOn H (Set.Icc lam₀ lam) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lam₀ lam)
          (fun t ht ↦ (hH_deriv t (lt_of_lt_of_le hlam₀_pos ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht; exact (hH_deriv t (hlam₀_pos.trans ht.1)).hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            simpa [hHp0] using hHp_mono hlam₀_pos (hlam₀_pos.trans ht.1) ht.1.le
      linarith [hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge]
  obtain ⟨hlog_lo, hlog_hi⟩ := log_twelve_div_twenty_five_bounds
  have hFb_lam₀ : (527872 : ℝ) / 1000000 < Fb lam₀ := by dsimp [Fb, lam₀]; linarith
  have hFbp_sq : Fbp lam₀ ^ 2 < (784 : ℝ) / 100000000 := by
    have hlo : -(28 : ℝ) / 10000 < Fbp lam₀ := by dsimp [Fbp, lam₀]; linarith
    have hhi : Fbp lam₀ < (28 : ℝ) / 10000 := by dsimp [Fbp, lam₀]; linarith
    nlinarith
  have hvertex : Fb lam₀ - (100 : ℝ) / 578 * Fbp lam₀ ^ 2 ≤ Fb lam := by
    dsimp [H] at hH_nonneg
    have hsq : 0 ≤ (289 : ℝ) / 200 * (lam - lam₀ + (100 : ℝ) / 289 * Fbp lam₀) ^ 2 := by positivity
    linarith [show (289 : ℝ) / 200 * (lam - lam₀ + (100 : ℝ) / 289 * Fbp lam₀) ^ 2 =
      Fbp lam₀ * (lam - lam₀) + (289 : ℝ) / 200 * (lam - lam₀) ^ 2 +
        (100 : ℝ) / 578 * Fbp lam₀ ^ 2 by ring]
  have hFb_gt : (5278 : ℝ) / 10000 < Fb lam := by linarith
  exact hFb_gt.trans_le (cTilde_lower_elementary hlam)

private lemma integral_quad_piece (c₀ c₁ c₂ a b : ℝ) :
    (∫ x in a..b, c₀ + c₁ * x + c₂ * x ^ 2) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3) := by
  have hcont : Continuous (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2) := by fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ c₀ * t + c₁ * t ^ 2 / 2 + c₂ * t ^ 3 / 3) (fun x _ ↦ ?_)
    (hcont.intervalIntegrable a b)
  have hd := (((hasDerivAt_id' x).const_mul c₀).add
    (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)).add
    (((hasDerivAt_pow 3 x).const_mul c₂).div_const 3)
  convert hd using 1; push_cast; ring

/-- Exact rational value $\widetilde{\mathcal{C}}(2 / 5) = 52481 / 90000 = 0.5831222\ldots$ at the
test parameter $\lambda = 2 / 5$. -/
theorem cTilde_two_fifths : cTilde (2 / 5) = 52481 / 90000 := by
  rw [cTilde_of_mem_Ioo (by norm_num) (by norm_num), show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
  let g : ℝ → ℝ := fun x ↦ max (aTilde x) (bTilde (2 / 5) x)
  have hg_cont : ContinuousOn g (Set.Icc (2 / 5) (5 / 2)) :=
    continuousOn_max
      (continuousOn_aTilde.mono fun x hx ↦ by change 0 ≤ x; linarith [hx.1])
      ((continuousOn_bTilde (by norm_num : (2 / 5 : ℝ) < 1)).mono fun x hx ↦ hx.1)
  have hint : ∀ a b : ℝ, 2 / 5 ≤ a → a ≤ b → b ≤ 5 / 2 →
      IntervalIntegrable g MeasureTheory.volume a b := fun a b ha hab hb ↦
    (hg_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint (2 / 5) 1 le_rfl (by norm_num) (by norm_num))
    (hint 1 (5 / 2) (by norm_num) (by norm_num) le_rfl)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 1 (8 / 5) (by norm_num) (by norm_num) (by norm_num))
    (hint (8 / 5) (5 / 2) (by norm_num) (by norm_num) le_rfl)).symm
  have hsplit3 := (intervalIntegral.integral_add_adjacent_intervals
    (hint (8 / 5) 2 (by norm_num) (by norm_num) (by norm_num))
    (hint 2 (5 / 2) (by norm_num) (by norm_num) le_rfl)).symm
  have hI1 : (∫ x in (2 / 5 : ℝ)..1, g x) =
      ∫ x in (2 / 5 : ℝ)..1, (2 / 25 : ℝ) + 1 * x + (-1 / 2) * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have ha : aTilde x = x - x ^ 2 / 2 := by
      rw [aTilde, vartheta_eq_of_mem_Icc (h := 1) le_rfl (by norm_num; linarith [hx.1])
        (by norm_num; exact hx.2)]; ring
    have hb : bTilde (2 / 5) x = (2 / 25 : ℝ) + 1 * x + (-1 / 2) * x ^ 2 := by
      rw [bTilde, vartheta_eq_of_mem_Icc (h := 1) le_rfl (by norm_num; linarith [hx.1])
        (by norm_num; linarith [hx.2])]; ring
    dsimp [g]; rw [ha, hb, max_eq_right (by linarith)]
  have hI2 : (∫ x in (1 : ℝ)..(8 / 5), g x) =
      ∫ x in (1 : ℝ)..(8 / 5), (16 / 75 : ℝ) + (8 / 15) * x + (-1 / 6) * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have ha : aTilde x = (2 / 3 : ℝ) * x - x ^ 2 / 6 := by
      rw [aTilde, vartheta_eq_of_mem_Icc (h := 2) (by omega) (by norm_num; exact hx.1)
        (by norm_num; linarith [hx.2])]; ring
    have hb : bTilde (2 / 5) x = (16 / 75 : ℝ) + (8 / 15) * x + (-1 / 6) * x ^ 2 := by
      rw [bTilde, vartheta_eq_of_mem_Icc (h := 2) (by omega) (by norm_num; linarith [hx.1])
        (by norm_num; linarith [hx.2])]; ring
    dsimp [g]; rw [ha, hb, max_eq_right (by linarith [hx.2])]
  have hI3 : (∫ x in (8 / 5 : ℝ)..2, g x) =
      ∫ x in (8 / 5 : ℝ)..2, (0 : ℝ) + (2 / 3) * x + (-1 / 6) * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have ha : aTilde x = (0 : ℝ) + (2 / 3) * x + (-1 / 6) * x ^ 2 := by
      rw [aTilde, vartheta_eq_of_mem_Icc (h := 2) (by omega) (by norm_num; linarith [hx.1])
        (by norm_num; exact hx.2)]; ring
    have hb : bTilde (2 / 5) x = (4 / 15 : ℝ) + (11 / 30) * x + (-1 / 12) * x ^ 2 := by
      rw [bTilde, vartheta_eq_of_mem_Icc (h := 3) (by omega) (by norm_num; linarith [hx.1])
        (by norm_num; linarith [hx.2])]; ring
    dsimp [g]; rw [ha, hb, max_eq_left (by nlinarith [hx.1, hx.2])]
  have hI4 : (∫ x in (2 : ℝ)..(5 / 2), g x) =
      ∫ x in (2 : ℝ)..(5 / 2), (0 : ℝ) + (1 / 2) * x + (-1 / 12) * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have ha : aTilde x = (0 : ℝ) + (1 / 2) * x + (-1 / 12) * x ^ 2 := by
      rw [aTilde, vartheta_eq_of_mem_Icc (h := 3) (by omega) (by norm_num; exact hx.1)
        (by norm_num; linarith [hx.2])]; ring
    dsimp [g]
    rcases le_total x (11 / 5) with hx11 | hx11
    · have hb : bTilde (2 / 5) x = (4 / 15 : ℝ) + (11 / 30) * x + (-1 / 12) * x ^ 2 := by
        rw [bTilde, vartheta_eq_of_mem_Icc (h := 3) (by omega) (by norm_num; linarith [hx.1])
          (by norm_num; linarith)]; ring
      rw [ha, hb, max_eq_left (by linarith [hx.1])]
    · have hb : bTilde (2 / 5) x = (37 / 125 : ℝ) + (7 / 25) * x + (-1 / 20) * x ^ 2 := by
        rw [bTilde, vartheta_eq_of_mem_Icc (h := 4) (by omega) (by norm_num; linarith)
          (by norm_num; linarith [hx.2])]; ring
      rw [ha, hb, max_eq_left (by nlinarith [hx.2])]
  change (2 / 5 : ℝ) ^ 3 + (2 / 5) * ∫ x in (2 / 5 : ℝ)..(5 / 2), g x = 52481 / 90000
  rw [hsplit1, hsplit2, hsplit3, hI1, hI2, hI3, hI4,
    integral_quad_piece, integral_quad_piece, integral_quad_piece, integral_quad_piece]
  norm_num

/-- Upper bound $\widetilde{c}_2 \le 52481 / 90000$ obtained by evaluating
$\widetilde{\mathcal{C}}$ at $\lambda = 2 / 5$. -/
theorem c2Tilde_le_cTilde_two_fifths : c2Tilde ≤ 52481 / 90000 :=
  (c2Tilde_le_cTilde (by norm_num) (by norm_num)).trans_eq cTilde_two_fifths

/-- Explicit rational upper bound $\widetilde{c}_2 < 0.59$. -/
theorem c2Tilde_lt_59_div_100 : c2Tilde < 59 / 100 :=
  c2Tilde_le_cTilde_two_fifths.trans_lt (by norm_num)

/-- Strict upper bound $\widetilde{c}_2 < 1$. -/
theorem c2Tilde_lt_one : c2Tilde < 1 :=
  c2Tilde_lt_59_div_100.trans (by norm_num)

/-- Upper bound $\widetilde{c}_2 \le 1$. -/
theorem c2Tilde_le_one : c2Tilde ≤ 1 :=
  c2Tilde_lt_one.le

end Papers.arxiv_2608_18818
