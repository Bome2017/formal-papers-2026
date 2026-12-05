module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import Papers.arxiv_2608_22561.AnalyticTools
public import Papers.arxiv_2608_22561.Defs

import PaperLib.NumberTheory.MultipleZeta.Basic
import PaperLib.NumberTheory.MultipleZeta.EulerSum
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multiple Zeta Values and the Excess Grading

Abel-regulated infinite product and multiple-zeta expansions for fixed-excess diagonal constants
and partition blocks, formalizing Section 7 of `arXiv:2608.22561v1`, *Young-lattice diagonals and
a doubly graded multiple-zeta decomposition of $e^\gamma$* by Ricardo Gómez-Aíza, under standard
Lean axioms.

## Main declarations

* `mzv_eq_tsum_strictMono`, `summable_mzv_strictMono`, `summable_mzv_strictMono_of_two_le`
* `Hcal_t_one`, `C_nu_reg_one`, `hasSum_regulated_geom`, `regulated_geom_eq_tsum`,
  `summable_regulated_triple`, `summable_regulated_iterated`, `tsum_regulated_triple_eq_iterated`
* `summable_mzvReg_majorant`, `summable_norm_mzvReg_on_compact`, `Hcal_t_eq_mzv_expansion`,
  `Hcal_t_eq_mzv_expansion_two_le`
* `tendstoUniformlyOn_Hcal_t`, `tendstoLocallyUniformlyOn_Hcal_t`, `tendsto_Hcal_t_taylorCoeff`,
  `Hcal_t_taylorCoeff_eq_mzv`, `tendsto_C_const_mzv`, `tendsto_C_const_mzv_twoLeTuple`
* `C_nu_reg_eq_mzv`, `mzv_depth_of_permTuple`, `tendsto_C_nu_reg`, `tendsto_C_nu_mzv`,
  `Hcal_t_taylorCoeff_eq_sum_C_nu_reg`, `C_nu_reg_indiscrete_eq_tsum_mzv`

## Source correspondence

Corresponds to Section 7 (`\label{sec:mzv}`, lines 1937–2360) of
`GomezYoungLattice.tex` (`arXiv:2608.22561v1`), including
`\label{eq:mzv-convention}`, Lemma 7.1, Theorem 7.2, Lemma 7.3, Corollary 7.4, and Theorem 7.5.

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set
open scoped BigOperators ComplexConjugate Nat Topology

namespace Papers.arxiv_2608_22561

private def equivStrictAntiReverseStrictMono {d : ℕ} (s : Fin d → ℕ) :
    {n : Fin (List.ofFn s).reverse.length → ℕ // StrictAnti n} ≃
      {q : Fin d → ℕ // StrictMono q} where
  toFun n :=
    have hlen : (List.ofFn s).reverse.length = d := by simp
    ⟨fun j ↦ n.1 (j.rev.cast hlen.symm), fun _ _ hj ↦ n.2 (by
      rw [Fin.lt_def, Fin.val_cast, Fin.val_cast, Fin.val_rev, Fin.val_rev]
      rw [Fin.lt_def] at hj; omega)⟩
  invFun q :=
    have hlen : (List.ofFn s).reverse.length = d := by simp
    ⟨fun i ↦ q.1 ((i.cast hlen).rev), fun _ _ hi ↦ q.2 (by
      rw [Fin.lt_def, Fin.val_rev, Fin.val_rev, Fin.val_cast, Fin.val_cast]
      rw [Fin.lt_def] at hi; omega)⟩
  left_inv n := Subtype.ext <| funext fun _ ↦ congrArg n.1 (Fin.ext (by simp))
  right_inv q := Subtype.ext <| funext fun _ ↦ congrArg q.1 (Fin.ext (by simp))
private lemma prod_reverse_equivStrictAnti_eq {d : ℕ} (s : Fin d → ℕ)
    (q : {q : Fin d → ℕ // StrictMono q}) :
    (∏ i : Fin (List.ofFn s).reverse.length,
        1 / (((((equivStrictAntiReverseStrictMono s).symm q).1 i : ℝ) + 1) ^
          (List.ofFn s).reverse[i])) = ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ s j) := by
  have hlen : (List.ofFn s).reverse.length = d := by simp
  let revIdx : Fin (List.ofFn s).reverse.length ≃ Fin d :=
    (finCongr hlen).trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hprod : (∏ i : Fin (List.ofFn s).reverse.length,
        1 / (((((equivStrictAntiReverseStrictMono s).symm q).1 i : ℝ) + 1) ^
          (List.ofFn s).reverse[i])) =
      ∏ i : Fin (List.ofFn s).reverse.length,
        1 / (((q.1 (revIdx i) : ℝ) + 1) ^ s (revIdx i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hget : (List.ofFn s).reverse[i] = s (revIdx i) := by
      change (List.ofFn s).reverse[i.1] = s (revIdx i); rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]; exact congrArg s (Fin.ext (by
        have hi : i.1 < d := by simpa using i.2
        simp only [revIdx, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, Fin.val_rev,
          Fin.val_cast]; omega))
    rw [hget]; rfl
  rw [hprod]; exact Equiv.prod_comp revIdx fun j ↦ 1 / (((q.1 j : ℝ) + 1) ^ s j)

/-- Ascending-index series representation of `MultipleZeta.mzv (List.ofFn s)`. -/
theorem mzv_eq_tsum_strictMono {d : ℕ} (s : Fin d → ℕ) :
    MultipleZeta.mzv (List.ofFn s) =
      ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ s j) := by
  rw [MultipleZeta.mzv_def, MultipleZeta.multipleZeta_def,
    ← (equivStrictAntiReverseStrictMono s).symm.tsum_eq]
  exact tsum_congr (prod_reverse_equivStrictAnti_eq s)

/-- Summability of the ascending-index MZV series when $s_j \ge 1$ and $s_d \ge 2$. -/
theorem summable_mzv_strictMono {d : ℕ} {s : Fin d → ℕ} (hs : ∀ j : Fin d, 1 ≤ s j)
    (hlast : ∀ h : 0 < d, 2 ≤ s ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩) :
    Summable fun q : {q : Fin d → ℕ // StrictMono q} ↦
      ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ s j) := by
  have hs_rev : ∀ c ∈ (List.ofFn s).reverse, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_ofFn.mp (List.mem_reverse.mp hc) with ⟨j, rfl⟩; exact hs j
  have hhead_rev : ∀ hne : (List.ofFn s).reverse ≠ [], 2 ≤ ((List.ofFn s).reverse).head hne :=
    fun hne ↦ by
      have hd : 0 < d := by simpa using List.length_pos_iff.mpr hne
      rw [List.head_eq_getElem_zero hne]; simp only [List.getElem_reverse, List.length_ofFn,
        Nat.sub_zero, List.getElem_ofFn]; exact hlast hd
  have hsum := MultipleZeta.summable_multipleZeta hs_rev hhead_rev
  rw [← (equivStrictAntiReverseStrictMono s).symm.summable_iff] at hsum
  exact hsum.congr (prod_reverse_equivStrictAnti_eq s)

/-- Summability of the ascending-index MZV series whenever $s_j \ge 2$ for every $j$. -/
theorem summable_mzv_strictMono_of_two_le {d : ℕ} {s : Fin d → ℕ} (hs : ∀ j : Fin d, 2 ≤ s j) :
    Summable fun q : {q : Fin d → ℕ // StrictMono q} ↦
      ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ s j) :=
  summable_mzv_strictMono (fun j ↦ (hs j).trans' (by omega)) (fun _ ↦ hs _)

/-- Nonnegativity of `MultipleZeta.mzv (List.ofFn s)`. -/
theorem mzv_ofFn_nonneg {d : ℕ} (s : Fin d → ℕ) : 0 ≤ MultipleZeta.mzv (List.ofFn s) := by
  rw [mzv_eq_tsum_strictMono]; exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
private lemma summable_inv_nat_add_one_sq :
    Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ 2 :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
    fun _ ↦ by push_cast; ring_nf
private lemma tsum_pow_div_factorial_succ_le_exp (R : ℝ) :
    (∑' a : ℕ, R ^ (a + 1) / ((a + 1).factorial : ℝ)) ≤ Real.exp R := by
  have hfull := (Real.summable_pow_div_factorial R).tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hfull
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only; linarith
private lemma summable_phi_series (q : ℕ) (u : ℂ) :
    Summable fun k : ℕ ↦ u ^ k / (((k + 1).factorial : ℂ) * ((q + 1 : ℕ) : ℂ) ^ (k + 1)) := by
  apply Summable.of_norm
  refine (Real.summable_pow_div_factorial ‖u‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (k + 1) :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) k)
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by nlinarith)

/-- At the endpoint $t = 1$, the Abel-regulated product coincides with $\mathcal{H}(u)$. -/
theorem Hcal_t_one (u : ℂ) : Hcal_t 1 u = Hcal u := by
  rw [Hcal_t_def, Hcal_def]; refine tprod_congr fun q ↦ ?_
  rw [phi_def, (summable_phi_series q u).tsum_eq_zero_add]
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hq2 : ((q : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q + 1)
  have h0 : u ^ 0 / (((0 + 1).factorial : ℂ) * ((q + 1 : ℕ) : ℂ) ^ (0 + 1)) =
      1 / ((q : ℂ) + 1) := by simp [Nat.cast_add, Nat.cast_one]
  have hlead : (((q : ℂ) + 1) / ((q : ℂ) + 2)) * (1 + 1 / ((q : ℂ) + 1)) = 1 := by
    field_simp [hq1, hq2]; ring
  rw [h0, ← add_assoc, mul_add, hlead, ← tsum_mul_left]; congr 1; refine tsum_congr fun a ↦ ?_
  have hcast : ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 := by push_cast; rfl
  have h12 : ((q : ℂ) + 1) + ((1 : ℝ) : ℂ) = (q : ℂ) + 2 := by push_cast; ring
  rw [hcast, h12, pow_succ' ((q : ℂ) + 1) (a + 1)]; field_simp [hq1, hq2]

/-- At the endpoint $t = 1$, the regulated partition contribution $C_\nu(1)$ equals $C_\nu$. -/
theorem C_nu_reg_one {m : ℕ} (ν : m.Partition) : C_nu_reg ν 1 = C_nu ν := by
  rw [C_nu_reg_def, C_nu_def]; dsimp only; congr 1
  refine tsum_congr fun q ↦ Finset.prod_congr rfl fun s _ ↦ ?_; rw [a_coeff_def]; push_cast; ring_nf

/-- Regulated geometric `HasSum`: $\sum_{m \ge 0} (-t)^m / q^{a+m} = (q^{a-1}(q+t))^{-1}$. -/
theorem hasSum_regulated_geom {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) {t : ℝ} (ht : |t| < (q : ℝ)) :
    HasSum (fun m : ℕ ↦ (-t) ^ m / (q : ℝ) ^ (a + m))
      (1 / ((q : ℝ) ^ (a - 1) * ((q : ℝ) + t))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖-t / (q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hq_pos, div_lt_one hq_pos]; exact ht
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (1 / (q : ℝ) ^ a)
  have hlim : (1 / (q : ℝ) ^ a) * (1 - (-t / (q : ℝ)))⁻¹ =
      1 / ((q : ℝ) ^ (a - 1) * ((q : ℝ) + t)) := by
    have hqt : (q : ℝ) + t ≠ 0 := by linarith [neg_lt_of_abs_lt ht]
    conv_lhs => rw [(Nat.sub_add_cancel ha).symm, pow_succ]
    field_simp [hq_pos.ne', hqt]; ring
  rw [hlim] at hgeom
  exact hgeom.congr_fun fun _ ↦ by rw [div_pow, pow_add]; field_simp [hq_pos.ne']

/-- Regulated geometric `tsum` expansion for $q \ge 1$, $a \ge 1$, and $0 \le t < 1$. -/
theorem regulated_geom_eq_tsum {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 / ((q : ℝ) ^ (a - 1) * ((q : ℝ) + t)) = ∑' m : ℕ, (-t) ^ m / (q : ℝ) ^ (a + m) := by
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact (hasSum_regulated_geom hq ha (by rw [abs_of_nonneg ht0]; linarith)).tsum_eq.symm
private lemma hasSum_regulated_abs_m (q a : ℕ) {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m : ℕ ↦
        R ^ (a + 1) * t ^ m / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m)))
      (R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) *
        ((q : ℝ) + 1 - t))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqt_pos : 0 < (q : ℝ) + 1 - t := by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hnorm : ‖t / ((q : ℝ) + 1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 hq_pos.le), div_lt_one hq_pos]
    linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
    (R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2)))
  have hlim : (R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2))) *
        (1 - t / ((q : ℝ) + 1))⁻¹ =
      R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 1 - t)) := by
    rw [pow_succ ((q : ℝ) + 1) (a + 1)]; field_simp [hq_pos.ne', hqt_pos.ne']
  rw [hlim] at hgeom; exact hgeom.congr_fun fun m ↦ by
    rw [div_pow, pow_add ((q : ℝ) + 1) (a + 2) m]; field_simp [hq_pos.ne']
private lemma summable_regulated_abs_a (q : ℕ) {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 ≤ R) :
    Summable (fun a : ℕ ↦
      R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 1 - t))) ∧
    (∑' a : ℕ, R ^ (a + 1) /
        (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 1 - t))) ≤
      ((1 - t)⁻¹ * Real.exp R) * (1 / ((q : ℝ) + 1) ^ 2) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hq1_ge : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hqt_ge : (1 - t) * ((q : ℝ) + 1) ≤ (q : ℝ) + 1 - t := by
    nlinarith [mul_nonneg ht0 (show (0 : ℝ) ≤ q from Nat.cast_nonneg q)]
  have hterm_le : ∀ a : ℕ,
      R ^ (a + 1) / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 1 - t)) ≤
        ((1 - t)⁻¹ * (1 / ((q : ℝ) + 1) ^ 2)) * (R ^ (a + 1) / ((a + 1).factorial : ℝ)) :=
    fun a ↦ by
      have hfac : ((a + 1).factorial : ℝ) ≤ ((a + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ (a + 1))
      have hpow : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ (a + 1) := by
        simpa using pow_le_pow_right₀ hq1_ge (Nat.succ_pos a)
      have hden_ge : ((a + 1).factorial : ℝ) * ((1 - t) * ((q : ℝ) + 1) ^ 2) ≤
          ((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 1 - t) :=
        (show ((a + 1).factorial : ℝ) * ((1 - t) * ((q : ℝ) + 1) ^ 2) =
            ((a + 1).factorial : ℝ) * ((q : ℝ) + 1) * ((1 - t) * ((q : ℝ) + 1)) by ring).trans_le
          (mul_le_mul (mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _))
            hqt_ge (by positivity) (by positivity))
      rw [show ((1 - t)⁻¹ * (1 / ((q : ℝ) + 1) ^ 2)) * (R ^ (a + 1) / ((a + 1).factorial : ℝ)) =
          R ^ (a + 1) / (((a + 1).factorial : ℝ) * ((1 - t) * ((q : ℝ) + 1) ^ 2)) by
        field_simp [h1t.ne']]
      exact div_le_div_of_nonneg_left (pow_nonneg hR (a + 1))
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) hden_ge
  have hmaj := ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial R)).mul_left
    ((1 - t)⁻¹ * (1 / ((q : ℝ) + 1) ^ 2))
  have hqt_pos : 0 < (q : ℝ) + 1 - t := lt_of_lt_of_le (by positivity) hqt_ge
  have hsum_a := hmaj.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  refine ⟨hsum_a, (hsum_a.tsum_le_tsum hterm_le hmaj).trans ?_⟩; rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (tsum_pow_div_factorial_succ_le_exp R)
    (by positivity)).trans_eq (by ring)

/-- Absolute summability of $(q, a, m) \mapsto \frac{R^{a-1} t^m}{a!\, q^{a+m}}$ ($0 \le t < 1$). -/
theorem summable_regulated_triple {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 ≤ R) :
    Summable fun x : ℕ × ℕ × ℕ ↦ R ^ (x.2.1 + 1) * t ^ x.2.2 /
      (((x.2.1 + 2).factorial : ℝ) * ((x.1 : ℝ) + 1) ^ (x.2.1 + 2 + x.2.2)) := by
  rw [summable_prod_of_nonneg fun _ ↦ by positivity]
  have hinner : ∀ q : ℕ, Summable fun am : ℕ × ℕ ↦ R ^ (am.1 + 1) * t ^ am.2 /
      (((am.1 + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (am.1 + 2 + am.2)) :=
    fun q ↦ (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun a ↦ (hasSum_regulated_abs_m q a ht0 ht1).summable,
        (summable_regulated_abs_a q ht0 ht1 hR).1.congr fun a ↦
          (hasSum_regulated_abs_m q a ht0 ht1).tsum_eq.symm⟩
  refine ⟨hinner, (summable_inv_nat_add_one_sq.mul_left ((1 - t)⁻¹ * Real.exp R)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun q ↦ ?_⟩
  rw [(hinner q).tsum_prod' fun a ↦ (hasSum_regulated_abs_m q a ht0 ht1).summable]
  have htsum : (∑' a : ℕ, ∑' m : ℕ, R ^ (a + 1) * t ^ m /
      (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m))) = _ :=
    tsum_congr fun a ↦ (hasSum_regulated_abs_m q a ht0 ht1).tsum_eq
  exact htsum.trans_le (summable_regulated_abs_a q ht0 ht1 hR).2

/-- Iterated summability of $\sum_q \sum_a \sum_m \frac{R^{a-1} t^m}{a!\, q^{a+m}}$. -/
theorem summable_regulated_iterated {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 < R) :
    (∀ q a : ℕ, Summable fun m : ℕ ↦
      R ^ (a + 1) * t ^ m / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m))) ∧
    (∀ q : ℕ, Summable fun a : ℕ ↦ ∑' m : ℕ,
      R ^ (a + 1) * t ^ m / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m))) ∧
    Summable fun q : ℕ ↦ ∑' a : ℕ, ∑' m : ℕ,
      R ^ (a + 1) * t ^ m / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m)) := by
  have htrip := summable_regulated_triple ht0 ht1 hR.le
  rcases (summable_prod_of_nonneg (f := fun x : ℕ × ℕ × ℕ ↦ R ^ (x.2.1 + 1) * t ^ x.2.2 /
    (((x.2.1 + 2).factorial : ℝ) * ((x.1 : ℝ) + 1) ^ (x.2.1 + 2 + x.2.2)))
    fun _ ↦ by positivity).mp htrip with ⟨hqa, hq⟩
  have hqa' := fun q ↦ (summable_prod_of_nonneg fun _ ↦ by positivity).mp (hqa q)
  exact ⟨fun q a ↦ (hqa' q).1 a, fun q ↦ (hqa' q).2,
    hq.congr fun q ↦ (hqa q).tsum_prod' fun a ↦ (hqa' q).1 a⟩

/-- Equality between the joint triple `tsum` and the iterated triple `tsum` ($0 \le t < 1$). -/
theorem tsum_regulated_triple_eq_iterated {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 ≤ R) :
    (∑' x : ℕ × ℕ × ℕ, R ^ (x.2.1 + 1) * t ^ x.2.2 /
        (((x.2.1 + 2).factorial : ℝ) * ((x.1 : ℝ) + 1) ^ (x.2.1 + 2 + x.2.2))) =
      ∑' q : ℕ, ∑' a : ℕ, ∑' m : ℕ,
        R ^ (a + 1) * t ^ m / (((a + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (a + 2 + m)) := by
  have htrip := summable_regulated_triple ht0 ht1 hR
  rcases (summable_prod_of_nonneg (f := fun x : ℕ × ℕ × ℕ ↦ R ^ (x.2.1 + 1) * t ^ x.2.2 /
    (((x.2.1 + 2).factorial : ℝ) * ((x.1 : ℝ) + 1) ^ (x.2.1 + 2 + x.2.2)))
    fun _ ↦ by positivity).mp htrip with ⟨hqa, _⟩
  rw [htrip.tsum_prod' hqa]; exact tsum_congr fun q ↦ (hqa q).tsum_prod'
    ((summable_prod_of_nonneg fun _ ↦ by positivity).mp (hqa q)).1
private noncomputable def regFactor (t : ℝ) (k q : ℕ) : ℝ :=
  1 / (((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ k * (((q : ℝ) + 1) + t))
private lemma summable_regFactor_pow {t : ℝ} (ht0 : 0 ≤ t) (q : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k : ℕ ↦ |regFactor t (k + 1) q| * r ^ (k + 1)) ∧
      (∑' k : ℕ, |regFactor t (k + 1) q| * r ^ (k + 1)) ≤ Real.exp r / ((q : ℝ) + 1) ^ 2 := by
  have hq1_ge : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hqt_ge : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) + t := by linarith
  have hle : ∀ k : ℕ, |regFactor t (k + 1) q| * r ^ (k + 1) ≤
      (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) := fun k ↦ by
    rw [abs_of_nonneg (by dsimp only [regFactor]; positivity)]; dsimp only [regFactor]
    have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (k + 1))
    have hpow : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ hq1_ge (Nat.succ_pos k)
    have hden : ((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ 2 ≤
        ((k + 2).factorial : ℝ) * ((q : ℝ) + 1) ^ (k + 1) * (((q : ℝ) + 1) + t) :=
      (show ((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ 2 =
          ((k + 1).factorial : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) + 1) by ring).trans_le
        (mul_le_mul (mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _))
          hqt_ge (by positivity) (by positivity))
    rw [one_div_mul_eq_div, show (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      r ^ (k + 1) / (((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ 2) by field_simp]
    exact div_le_div_of_nonneg_left (pow_nonneg hr (k + 1))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) hden
  have hmaj := ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial r)).mul_left
    (1 / ((q : ℝ) + 1) ^ 2)
  have hsum := hmaj.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmaj).trans ?_⟩; rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (tsum_pow_div_factorial_succ_le_exp r)
    (by positivity)).trans_eq (by ring)
private lemma norm_tsum_regFactor_pow_le {t R : ℝ} (ht0 : 0 ≤ t) (hR : 0 ≤ R) (q : ℕ)
    {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1)‖ ≤ Real.exp R / ((q : ℝ) + 1) ^ 2 := by
  have hterm : ∀ k : ℕ, ‖(regFactor t (k + 1) q : ℂ) * u ^ (k + 1)‖ ≤
      |regFactor t (k + 1) q| * R ^ (k + 1) := fun _ ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (abs_nonneg _)
  have hnorm_sum := (summable_regFactor_pow ht0 q R hR).1.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm (summable_regFactor_pow ht0 q R hR).1).trans
      (summable_regFactor_pow ht0 q R hR).2)
private lemma Hcal_t_eq_tprod_regFactor (t : ℝ) (u : ℂ) :
    Hcal_t t u = ∏' q : ℕ, (1 + ∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1)) := by
  rw [Hcal_t_def]; refine tprod_congr fun _ ↦ ?_; congr 1
  exact tsum_congr fun _ ↦ by dsimp only [regFactor]; push_cast; ring

/-- At $u = 0$, the regulated generating function satisfies $\mathcal{H}_t(0) = 1$. -/
@[simp] theorem Hcal_t_zero (t : ℝ) : Hcal_t t 0 = 1 := by rw [Hcal_t_def]; simp

/-- For every $t \ge 0$, the regulated generating function $\mathcal{H}_t$ is entire. -/
theorem differentiable_Hcal_t {t : ℝ} (ht0 : 0 ≤ t) : Differentiable ℂ (Hcal_t t) := by
  rw [← differentiableOn_univ, show Hcal_t t = fun u ↦
    ∏' q : ℕ, (1 + ∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1)) from
      funext (Hcal_t_eq_tprod_regFactor t)]
  refine differentiableOn_tprod_one_add_of_compact_bound isOpen_univ (fun q ↦ ?_) ?_
  · refine (differentiable_tsum_pow_of_summable (c := fun k ↦
      if k = 0 then 0 else (regFactor t k q : ℂ)) fun r hr ↦ ?_).differentiableOn.congr fun u _ ↦ ?_
    · rw [← summable_nat_add_iff 1]; exact (summable_regFactor_pow ht0 q r hr.le).1.congr fun _ ↦ by
        simp [Complex.norm_real, Real.norm_eq_abs]
    · have hsum_u : Summable fun k : ℕ ↦
          (if k = 0 then (0 : ℂ) else (regFactor t k q : ℂ)) * u ^ k := by
        rw [← summable_nat_add_iff 1]; apply Summable.of_norm
        refine (summable_regFactor_pow ht0 q ‖u‖ (norm_nonneg u)).1.congr fun _ ↦ ?_
        simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [hsum_u.tsum_eq_zero_add]; simp
  · intro K _ hK; obtain ⟨R, hR_pos, hR⟩ := hK.isBounded.exists_pos_norm_le
    exact ⟨fun q ↦ Real.exp R / ((q : ℝ) + 1) ^ 2,
      (summable_inv_nat_add_one_sq.mul_left (Real.exp R)).congr (fun _ ↦ by ring),
      Eventually.of_forall fun q u hu ↦ norm_tsum_regFactor_pow_le ht0 hR_pos.le q (hR u hu)⟩
private def finSuccPiEquiv (α : Type*) (d : ℕ) : (Fin (d + 1) → α) ≃ α × (Fin d → α) where
  toFun p := (p 0, fun j ↦ p j.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv p := by ext i; cases i using Fin.cases <;> rfl
  right_inv q := by ext <;> rfl
private lemma prod_tsum_eq_tsum_pi {d : ℕ} (g : Fin d → ℕ → ℝ)
    (hg : ∀ j : Fin d, Summable fun m : ℕ ↦ ‖g j m‖) :
    (∏ j : Fin d, ∑' m : ℕ, g j m) = ∑' m : Fin d → ℕ, ∏ j : Fin d, g j (m j) := by
  induction d with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨Fin.elim0⟩, fun x ↦ funext fun i ↦ i.elim0⟩; simp [tsum_fintype]
  | succ d ih =>
    rw [Fin.prod_univ_succ, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]
    have hgd : Summable fun m' : Fin d → ℕ ↦ ‖∏ j : Fin d, g j.succ (m' j)‖ :=
      (summable_norm_finProd (c := fun j m ↦ (g j.succ m : ℂ)) fun j ↦ by
        simpa [Complex.norm_real] using hg j.succ).congr fun _ ↦ by
          rw [← Complex.ofReal_prod, Complex.norm_real]
    rw [tsum_mul_tsum_of_summable_norm (hg 0) hgd, ← (finSuccPiEquiv ℕ d).symm.tsum_eq]
    exact tsum_congr fun p ↦ (Fin.prod_univ_succ fun j ↦ g j ((finSuccPiEquiv ℕ d).symm p j)).symm
private lemma summable_fin_pi_prod_nonneg {α : Type*} {d : ℕ} {f : Fin d → α → ℝ}
    (hf0 : ∀ j x, 0 ≤ f j x) (hf : ∀ j : Fin d, Summable (f j)) :
    Summable fun p : Fin d → α ↦ ∏ j : Fin d, f j (p j) := by
  induction d with
  | zero =>
    have : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun x ↦ funext fun i ↦ i.elim0⟩
    exact hasSum_fintype _ |>.summable
  | succ d ih =>
    rw [← (finSuccPiEquiv α d).symm.summable_iff]
    exact ((hf 0).mul_of_nonneg (ih (fun j ↦ hf0 j.succ) (fun j ↦ hf j.succ))
      (hf0 0) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hf0 j.succ _)).congr fun q ↦ by
        dsimp only [Function.comp_def, finSuccPiEquiv]; rw [Fin.prod_univ_succ]; rfl
private lemma summable_pi_prod_nonneg_pow {α : Type*} {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Summable g) (d : ℕ) :
    Summable (fun p : Fin d → α ↦ ∏ j : Fin d, g (p j)) ∧
      (∑' p : Fin d → α, ∏ j : Fin d, g (p j)) = (∑' x : α, g x) ^ d := by
  refine ⟨summable_fin_pi_prod_nonneg (fun _ ↦ hg0) (fun _ ↦ hg), ?_⟩
  induction d with
  | zero =>
    have : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun x ↦ funext fun i ↦ i.elim0⟩; simp [tsum_fintype]
  | succ d ih =>
    have hd := summable_fin_pi_prod_nonneg (d := d) (fun _ ↦ hg0) (fun _ ↦ hg)
    have hprod : Summable fun q : α × (Fin d → α) ↦ g q.1 * ∏ j : Fin d, g (q.2 j) :=
      hg.mul_of_nonneg hd hg0 fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _
    rw [← (finSuccPiEquiv α d).symm.tsum_eq,
      show (∑' q : α × (Fin d → α), ∏ j : Fin (d + 1), g ((finSuccPiEquiv α d).symm q j)) =
        ∑' q : α × (Fin d → α), g q.1 * ∏ j : Fin d, g (q.2 j) from
          tsum_congr fun q ↦ Fin.prod_univ_succ fun j ↦ g ((finSuccPiEquiv α d).symm q j),
      hprod.tsum_prod' fun x ↦ hd.mul_left (g x), pow_succ']
    simp_rw [tsum_mul_left, ih, ← tsum_mul_right]
private lemma tsum_comp_le_of_inj {α β : Type*} {f : β → ℝ} (hf0 : ∀ b, 0 ≤ f b)
    (hf : Summable f) {i : α → β} (hi : Function.Injective i) :
    (∑' a : α, f (i a)) ≤ ∑' b : β, f b := by
  classical
  refine le_of_tendsto (hf.comp_injective hi).hasSum (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_def]; rw [← Finset.sum_image fun _ _ _ _ h ↦ hi h]
  exact hf.sum_le_tsum (s.image i) fun b _ ↦ hf0 b
private lemma summable_strictMono_m_joint {d : ℕ} {k : Fin d → ℕ} (hk : ∀ j, 1 ≤ k j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun qm : {q : Fin d → ℕ // StrictMono q} × (Fin d → ℕ) ↦
      t ^ (∑ j, qm.2 j) * ∏ j : Fin d, 1 / (((qm.1.1 j : ℝ) + 1) ^ (k j + 1 + qm.2 j)) := by
  have hpair : ∀ j : Fin d, Summable fun x : ℕ × ℕ ↦
      t ^ x.2 / (((x.1 : ℝ) + 1) ^ (k j + 1 + x.2)) := fun j ↦ by
    rw [summable_prod_of_nonneg fun _ ↦ by positivity]
    have hm : ∀ q : ℕ, HasSum (fun m : ℕ ↦ t ^ m / (((q : ℝ) + 1) ^ (k j + 1 + m)))
        (1 / (((q : ℝ) + 1) ^ k j * ((q : ℝ) + 1 - t))) := fun q ↦ by
      have hq_ge : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.succ_pos q
      have hrg := hasSum_regulated_geom (q := q + 1) (a := k j + 1) (t := -t)
        (Nat.succ_pos q) (Nat.succ_pos _) (by rw [abs_neg, abs_of_nonneg ht0]; linarith)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← sub_eq_add_neg] at hrg
      exact hrg.congr_fun fun _ ↦ by rw [neg_neg]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨fun q ↦ (hm q).summable,
      (summable_inv_nat_add_one_sq.mul_left (1 - t)⁻¹).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun q ↦ ?_⟩
    rw [(hm q).tsum_eq, show (1 - t)⁻¹ * (1 / ((q : ℝ) + 1) ^ 2) =
      1 / ((1 - t) * ((q : ℝ) + 1) ^ 2) by field_simp [h1t.ne']]
    have hq1_ge : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
    have hqt_ge : (1 - t) * ((q : ℝ) + 1) ≤ (q : ℝ) + 1 - t := by
      nlinarith [mul_nonneg ht0 (show (0 : ℝ) ≤ q from Nat.cast_nonneg q)]
    have hpow : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ k j := by
      simpa using pow_le_pow_right₀ hq1_ge (hk j)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      ((show (1 - t) * ((q : ℝ) + 1) ^ 2 = ((q : ℝ) + 1) * ((1 - t) * ((q : ℝ) + 1)) by
        ring).trans_le (mul_le_mul hpow hqt_ge (by positivity) (by positivity)))
  have hpi := summable_fin_pi_prod_nonneg
    (f := fun j (x : ℕ × ℕ) ↦ t ^ x.2 / (((x.1 : ℝ) + 1) ^ (k j + 1 + x.2)))
    (fun _ _ ↦ by positivity) hpair
  have hinj : Function.Injective
      (fun qm : {q : Fin d → ℕ // StrictMono q} × (Fin d → ℕ) ↦ fun j ↦ (qm.1.1 j, qm.2 j)) :=
    fun _ _ hxy ↦ Prod.ext (Subtype.ext (funext fun j ↦ (Prod.mk.inj (congrFun hxy j)).1))
      (funext fun j ↦ (Prod.mk.inj (congrFun hxy j)).2)
  refine (hpi.comp_injective hinj).congr fun _ ↦ ?_; dsimp only [Function.comp_def]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib,
    prod_const_one, div_eq_mul_one_div]
private lemma strictMono_regFactor_eq_tsum_mzv {d : ℕ} {k : Fin d → ℕ} (hk : ∀ j, 1 ≤ k j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ j : Fin d, regFactor t (k j) (q.1 j)) =
      (∏ j : Fin d, ((k j + 1).factorial : ℝ))⁻¹ *
        ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) *
          MultipleZeta.mzv (List.ofFn fun j ↦ k j + 1 + m j) := by
  have hgeom_q : ∀ (q : {q : Fin d → ℕ // StrictMono q}),
      (∏ j : Fin d, regFactor t (k j) (q.1 j)) =
        (∏ j : Fin d, ((k j + 1).factorial : ℝ))⁻¹ *
          ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) *
            ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ (k j + 1 + m j)) := fun q ↦ by
    have hfactor : ∀ j : Fin d, regFactor t (k j) (q.1 j) =
        (((k j + 1).factorial : ℝ))⁻¹ *
          ∑' m : ℕ, (-t) ^ m / (((q.1 j : ℝ) + 1) ^ (k j + 1 + m)) := fun j ↦ by
      dsimp only [regFactor]
      have hrg := regulated_geom_eq_tsum (q := q.1 j + 1) (a := k j + 1)
        (Nat.succ_pos _) (Nat.succ_pos _) ht0 ht1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hrg
      rw [← hrg]; simp only [one_div, mul_inv]; exact mul_assoc _ _ _
    simp_rw [hfactor]; rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]; congr 1
    have hsum_j : ∀ j : Fin d,
        Summable fun m : ℕ ↦ ‖(-t) ^ m / (((q.1 j : ℝ) + 1) ^ (k j + 1 + m))‖ := fun j ↦ by
      have hq_pos : (0 : ℝ) < (q.1 j : ℝ) + 1 := by positivity
      have hnorm : ‖t / ((q.1 j : ℝ) + 1)‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 hq_pos.le), div_lt_one hq_pos]
        linarith [show (0 : ℝ) ≤ q.1 j from Nat.cast_nonneg _]
      refine ((hasSum_geometric_of_norm_lt_one hnorm).summable.mul_left
        (1 / (((q.1 j : ℝ) + 1) ^ (k j + 1)))).congr fun _ ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht0,
        abs_of_pos (pow_pos hq_pos _), div_pow, pow_add]; field_simp [hq_pos.ne']; ring
    rw [prod_tsum_eq_tsum_pi _ hsum_j]
    exact tsum_congr fun _ ↦ by
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib,
        prod_const_one, div_eq_mul_one_div]
  simp_rw [hgeom_q, tsum_mul_left]; congr 1
  have hjoint : Summable (Function.uncurry
      fun (q : {q : Fin d → ℕ // StrictMono q}) (m : Fin d → ℕ) ↦
        (-t) ^ (∑ j, m j) * ∏ j : Fin d, 1 / (((q.1 j : ℝ) + 1) ^ (k j + 1 + m j))) :=
    (summable_strictMono_m_joint hk ht0 ht1).of_norm_bounded fun _ ↦ by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg ht0,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  rw [← hjoint.tsum_comm]; exact tsum_congr fun _ ↦ by rw [tsum_mul_left, mzv_eq_tsum_strictMono]
private lemma summable_mzvReg_layer {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 ≤ R) (d : ℕ) :
    let g : ℕ × ℕ × ℕ → ℝ := fun y ↦ R ^ (y.2.1 + 1) * t ^ y.2.2 /
      (((y.2.1 + 2).factorial : ℝ) * ((y.1 : ℝ) + 1) ^ (y.2.1 + 2 + y.2.2))
    Summable (fun am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) ↦
      (t ^ (∑ j, am.2 j) / ∏ j, ((am.1 j + 2).factorial : ℝ)) *
        MultipleZeta.mzv (List.ofFn fun j ↦ am.1 j + 2 + am.2 j) * R ^ (∑ j, (am.1 j + 1))) ∧
    (∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ),
      (t ^ (∑ j, am.2 j) / ∏ j, ((am.1 j + 2).factorial : ℝ)) *
        MultipleZeta.mzv (List.ofFn fun j ↦ am.1 j + 2 + am.2 j) * R ^ (∑ j, (am.1 j + 1))) ≤
      (∑' y, g y) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  intro g; have hg0 : ∀ y, 0 ≤ g y := fun _ ↦ by dsimp only [g]; positivity
  let k := d + 1
  have hpi := summable_pi_prod_nonneg_pow hg0 (summable_regulated_triple ht0 ht1 hR) k
  let QAM := {q : Fin k → ℕ // StrictMono q} × ((Fin k → ℕ) × (Fin k → ℕ))
  let Φ : Equiv.Perm (Fin k) × QAM → (Fin k → ℕ × ℕ × ℕ) :=
    fun p j ↦ (p.2.1.1 (p.1 j), p.2.2.1 (p.1 j), p.2.2.2 (p.1 j))
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨σ₁, q₁, a₁, m₁⟩ ⟨σ₂, q₂, a₂, m₂⟩ hp
    have hsymm : (equivInjectiveToPermStrictMono k).symm (σ₁, q₁) =
        (equivInjectiveToPermStrictMono k).symm (σ₂, q₂) := Subtype.ext (by
      rw [equivInjectiveToPermStrictMono_symm_apply, equivInjectiveToPermStrictMono_symm_apply]
      exact funext fun j ↦ (Prod.mk.inj (congrFun hp j)).1)
    rcases Prod.mk.inj ((equivInjectiveToPermStrictMono k).symm.injective hsymm) with ⟨rfl, rfl⟩
    have ha : a₁ = a₂ := funext fun i ↦ by
      simpa using (Prod.mk.inj (Prod.mk.inj (congrFun hp (σ₁.symm i))).2).1
    have hm : m₁ = m₂ := funext fun i ↦ by
      simpa using (Prod.mk.inj (Prod.mk.inj (congrFun hp (σ₁.symm i))).2).2
    subst ha hm; rfl
  have hcomp_sum : Summable fun p : Equiv.Perm (Fin k) × QAM ↦ ∏ j : Fin k, g (Φ p j) :=
    hpi.1.comp_injective hΦ_inj
  have hcomp_le : (∑' p : Equiv.Perm (Fin k) × QAM, ∏ j : Fin k, g (Φ p j)) ≤ (∑' y, g y) ^ k :=
    (tsum_comp_le_of_inj (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _) hpi.1 hΦ_inj).trans hpi.2.le
  have hperm_inv : ∀ p : Equiv.Perm (Fin k) × QAM,
      (∏ j : Fin k, g (Φ p j)) = ∏ j : Fin k, g (p.2.1.1 j, p.2.2.1 j, p.2.2.2 j) :=
    fun p ↦ Equiv.prod_comp p.1 fun j ↦ g (p.2.1.1 j, p.2.2.1 j, p.2.2.2 j)
  simp_rw [hperm_inv] at hcomp_sum hcomp_le
  rcases (summable_prod_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _).mp hcomp_sum with
    ⟨hqam_fn, _⟩
  rw [hcomp_sum.tsum_prod' hqam_fn, tsum_fintype] at hcomp_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hcomp_le
  have hqam_le : (∑' qam : QAM, ∏ j : Fin k, g (qam.1.1 j, qam.2.1 j, qam.2.2 j)) ≤
      (∑' y, g y) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr hcomp_le
  let swapEquiv : QAM ≃ (((Fin k → ℕ) × (Fin k → ℕ)) × {q : Fin k → ℕ // StrictMono q}) :=
    Equiv.prodComm _ _
  have hswapped_sum : Summable fun amq : ((Fin k → ℕ) × (Fin k → ℕ)) ×
      {q : Fin k → ℕ // StrictMono q} ↦ ∏ j : Fin k, g (amq.2.1 j, amq.1.1 j, amq.1.2 j) :=
    swapEquiv.symm.summable_iff.mpr (hqam_fn 1)
  rcases (summable_prod_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _).mp hswapped_sum
    with ⟨hq_for_am, ham_sum⟩
  have hterm_id : ∀ am : (Fin k → ℕ) × (Fin k → ℕ),
      (∑' q : {q : Fin k → ℕ // StrictMono q}, ∏ j : Fin k, g (q.1 j, am.1 j, am.2 j)) =
        (t ^ (∑ j, am.2 j) / ∏ j, ((am.1 j + 2).factorial : ℝ)) *
          MultipleZeta.mzv (List.ofFn fun j ↦ am.1 j + 2 + am.2 j) *
          R ^ (∑ j, (am.1 j + 1)) := fun am ↦ by
    rw [mzv_eq_tsum_strictMono]
    have hpull : ∀ q : {q : Fin k → ℕ // StrictMono q},
        (∏ j : Fin k, g (q.1 j, am.1 j, am.2 j)) =
          ((t ^ (∑ j, am.2 j) / ∏ j, ((am.1 j + 2).factorial : ℝ)) * R ^ (∑ j, (am.1 j + 1))) *
            ∏ j : Fin k, 1 / (((q.1 j : ℝ) + 1) ^ (am.1 j + 2 + am.2 j)) := fun _ ↦ by
      dsimp only [g]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib,
        prod_const_one]; ring
    simp_rw [hpull, tsum_mul_left]; ring
  refine ⟨ham_sum.congr hterm_id, ?_⟩
  have htsum_id : (∑' am : (Fin k → ℕ) × (Fin k → ℕ),
      ∑' q : {q : Fin k → ℕ // StrictMono q}, ∏ j : Fin k, g (q.1 j, am.1 j, am.2 j)) = _ :=
    tsum_congr hterm_id
  rw [← htsum_id, ← hswapped_sum.tsum_prod' hq_for_am]
  change (∑' c : ((Fin k → ℕ) × (Fin k → ℕ)) × {q : Fin k → ℕ // StrictMono q},
      ∏ j : Fin k, g ((swapEquiv.symm c).1.1 j, (swapEquiv.symm c).2.1 j,
        (swapEquiv.symm c).2.2 j)) ≤ _
  rw [swapEquiv.symm.tsum_eq fun qam ↦ ∏ j : Fin k, g (qam.1.1 j, qam.2.1 j, qam.2.2 j)]
  exact hqam_le

/-- Summability of the majorant of the regulated MZV expansion of $\mathcal{H}_t(u)$. -/
theorem summable_mzvReg_majorant {t R : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hR : 0 ≤ R) :
    Summable fun x : Σ d : ℕ, (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) ↦
      (t ^ (∑ j, x.2.2 j) / ∏ j, ((x.2.1 j + 2).factorial : ℝ)) *
        MultipleZeta.mzv (List.ofFn fun j ↦ x.2.1 j + 2 + x.2.2 j) *
        R ^ (∑ j, (x.2.1 j + 1)) := by
  rw [summable_sigma_of_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by positivity)
    (mzv_ofFn_nonneg _)) (pow_nonneg hR _)]
  let S : ℝ := ∑' y : ℕ × ℕ × ℕ, R ^ (y.2.1 + 1) * t ^ y.2.2 /
    (((y.2.1 + 2).factorial : ℝ) * ((y.1 : ℝ) + 1) ^ (y.2.1 + 2 + y.2.2))
  exact ⟨fun d ↦ (summable_mzvReg_layer ht0 ht1 hR d).1,
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial S)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (mzv_ofFn_nonneg _))
        (pow_nonneg hR _)) fun d ↦ (summable_mzvReg_layer ht0 ht1 hR d).2⟩
private noncomputable def mzvRegTerm (t : ℝ) (u : ℂ) (d : ℕ) (a' m : Fin (d + 1) → ℕ) : ℂ :=
  ((-t : ℂ) ^ (∑ j, m j) / ∏ j, ((a' j + 2).factorial : ℂ)) *
    (MultipleZeta.mzv (List.ofFn fun j ↦ a' j + 2 + m j) : ℂ) * u ^ (∑ j, (a' j + 1))
private lemma norm_mzvRegTerm {t : ℝ} (ht0 : 0 ≤ t) (u : ℂ) (d : ℕ) (a' m : Fin (d + 1) → ℕ) :
    ‖mzvRegTerm t u d a' m‖ = (t ^ (∑ j, m j) / ∏ j, ((a' j + 2).factorial : ℝ)) *
      MultipleZeta.mzv (List.ofFn fun j ↦ a' j + 2 + m j) * ‖u‖ ^ (∑ j, (a' j + 1)) := by
  dsimp only [mzvRegTerm]; rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, norm_prod, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mzv_ofFn_nonneg _), norm_pow,
    show (∏ j : Fin (d + 1), ‖((a' j + 2).factorial : ℂ)‖) =
      ∏ j : Fin (d + 1), ((a' j + 2).factorial : ℝ) from
        Finset.prod_congr rfl fun _ _ ↦ Complex.norm_natCast _]

/-- Uniform norm-summable domination of the regulated MZV series on compact $K$. -/
theorem summable_norm_mzvReg_on_compact {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : (Σ d : ℕ, (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ)) → ℝ, Summable B ∧
      ∀ u ∈ K, ∀ x : Σ d : ℕ, (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ),
        ‖((-t : ℂ) ^ (∑ j, x.2.2 j) / ∏ j, ((x.2.1 j + 2).factorial : ℂ)) *
            (MultipleZeta.mzv (List.ofFn fun j ↦ x.2.1 j + 2 + x.2.2 j) : ℂ) *
            u ^ (∑ j, (x.2.1 j + 1))‖ ≤ B x := by
  obtain ⟨R, hR_pos, hR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨fun x ↦ (t ^ (∑ j, x.2.2 j) / ∏ j, ((x.2.1 j + 2).factorial : ℝ)) *
      MultipleZeta.mzv (List.ofFn fun j ↦ x.2.1 j + 2 + x.2.2 j) * R ^ (∑ j, (x.2.1 j + 1)),
    summable_mzvReg_majorant ht0 ht1 hR_pos.le, fun u hu x ↦ ?_⟩
  change ‖mzvRegTerm t u x.1 x.2.1 x.2.2‖ ≤ _; rw [norm_mzvRegTerm ht0 u x.1 x.2.1 x.2.2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (hR u hu) _)
    (mul_nonneg (by positivity) (mzv_ofFn_nonneg _))

/-- Complex Taylor coefficient extraction for $[u^{r-1}]\mathcal{H}_t(u)$ in terms of MZVs. -/
theorem Hcal_t_taylorCoeff_eq_mzv_complex {r : ℕ} (hr : 2 ≤ r) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    iteratedDeriv (r - 1) (Hcal_t t) 0 / ((r - 1).factorial : ℂ) =
      (((∑ d ∈ Finset.Icc 1 (r - 1), ∑ k ∈ posTupleFinset (r - 1) d,
          (∏ j : Fin d, ((k j + 1).factorial : ℝ))⁻¹ *
            ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) *
              MultipleZeta.mzv (List.ofFn fun j ↦ k j + 1 + m j)) : ℝ) : ℂ) := by
  have hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦
      ‖(regFactor t (k + 1) q : ℂ)‖ * (1 : ℝ) ^ (k + 1) := fun q ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      (summable_regFactor_pow ht0 q 1 zero_le_one).1
  have hc_le : ∀ q : ℕ, (∑' k : ℕ, ‖(regFactor t (k + 1) q : ℂ)‖ * (1 : ℝ) ^ (k + 1)) ≤
      Real.exp 1 / ((q : ℝ) + 1) ^ 2 := fun q ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      (summable_regFactor_pow ht0 q 1 zero_le_one).2
  have hw : Summable fun q : ℕ ↦ Real.exp 1 / ((q : ℝ) + 1) ^ 2 :=
    (summable_inv_nat_add_one_sq.mul_left (Real.exp 1)).congr fun _ ↦ by ring
  rw [show Hcal_t t = fun u ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1))
      from funext (Hcal_t_eq_tprod_regFactor t),
    iteratedDeriv_tprod_one_add_tsum_pow (c := fun q k ↦ (regFactor t k q : ℂ))
      zero_lt_one hw hc_sum hc_le (r - 1),
    show (∑ d ∈ Finset.range (r - 1 + 1), ∑ k ∈ posTupleFinset (r - 1) d,
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, (regFactor t (k i) (q.1 i) : ℂ)) =
      (((∑ d ∈ Finset.range (r - 1 + 1), ∑ k ∈ posTupleFinset (r - 1) d,
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, regFactor t (k i) (q.1 i)) : ℝ) : ℂ)
      by push_cast; rfl]; congr 1
  have hd0 : posTupleFinset (r - 1) 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    have hsum := ((mem_posTupleFinset (r - 1) 0 k).mp hk).2; simp at hsum; omega
  have hrange : Finset.range (r - 1 + 1) = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hd0, Finset.sum_empty, zero_add]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k hk ↦
    strictMono_regFactor_eq_tsum_mzv ((mem_posTupleFinset (r - 1) d k).mp hk).1 ht0 ht1

/-- Real-part Taylor coefficient formula for $[u^{r-1}]\mathcal{H}_t(u)$ ($r \ge 2$). -/
theorem Hcal_t_taylorCoeff_eq_mzv {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (iteratedDeriv (r - 1) (Hcal_t t) 0 / ((r - 1).factorial : ℂ)).re =
      ∑ d ∈ Finset.Icc 1 (r - 1), ∑ k ∈ posTupleFinset (r - 1) d,
        (∏ j : Fin d, ((k j + 1).factorial : ℝ))⁻¹ *
          ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) *
            MultipleZeta.mzv (List.ofFn fun j ↦ k j + 1 + m j) := by
  rw [Hcal_t_taylorCoeff_eq_mzv_complex hr ht0 ht1, Complex.ofReal_re]
private def shiftedTupleFinset (n d : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range (n + 1)).filter
    fun a' ↦ ∑ j : Fin (d + 1), (a' j + 1) = n + 1
private lemma mem_shiftedTupleFinset (n d : ℕ) (a' : Fin (d + 1) → ℕ) :
    a' ∈ shiftedTupleFinset n d ↔ ∑ j : Fin (d + 1), (a' j + 1) = n + 1 := by
  rw [shiftedTupleFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have := Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a' i + 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
private noncomputable def mzvRegBlock (t : ℝ) (u : ℂ) (d n : ℕ) : ℂ :=
  ∑ a' ∈ shiftedTupleFinset n d, ∑' m : Fin (d + 1) → ℕ, mzvRegTerm t u d a' m
private lemma Hcal_t_eq_one_add_tsum_taylor {t : ℝ} (ht0 : 0 ≤ t) (u : ℂ) :
    Hcal_t t u = 1 + ∑' n : ℕ,
      (iteratedDeriv (n + 1) (Hcal_t t) 0 / ((n + 1).factorial : ℂ)) * u ^ (n + 1) := by
  have hhas : HasSum (fun n : ℕ ↦ (iteratedDeriv n (Hcal_t t) 0 / (n.factorial : ℂ)) * u ^ n)
      (Hcal_t t u) :=
    (Complex.hasSum_taylorSeries_of_entire (differentiable_Hcal_t ht0) 0 u).congr_fun fun _ ↦ by
      simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  rw [← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add]; simp
private lemma hasSum_shiftedTupleFinset {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {d : ℕ} {f : (Fin (d + 1) → ℕ) → E} (hf : Summable f) :
    HasSum (fun n : ℕ ↦ ∑ a' ∈ shiftedTupleFinset n d, f a') (∑' a' : Fin (d + 1) → ℕ, f a') := by
  let deg : (Fin (d + 1) → ℕ) → ℕ := fun a' ↦ (∑ j : Fin (d + 1), (a' j + 1)) - 1
  have hdeg : ∀ (n : ℕ) (a' : Fin (d + 1) → ℕ), deg a' = n ↔ a' ∈ shiftedTupleFinset n d := by
    intro n a'; dsimp only [deg]; rw [mem_shiftedTupleFinset]
    have := Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a' i + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (d + 1))); omega
  have hsigma : HasSum (fun p : Σ n : ℕ, {a' : Fin (d + 1) → ℕ // deg a' = n} ↦ f p.2.1)
      (∑' a' : Fin (d + 1) → ℕ, f a') := (Equiv.sigmaFiberEquiv deg).hasSum_iff.mpr hf.hasSum
  refine (hsigma.sigma fun n ↦ (hf.comp_injective Subtype.val_injective).hasSum).congr_fun
    fun n ↦ ?_
  have heq : (∑' a' : {a' : Fin (d + 1) → ℕ // deg a' = n}, f a'.1) =
      ∑ a' ∈ shiftedTupleFinset n d, f a' := by
    rw [← (Equiv.subtypeEquivRight (hdeg n)).symm.tsum_eq]
    change (∑' x : shiftedTupleFinset n d, f x.1) = ∑ a' ∈ shiftedTupleFinset n d, f a'
    rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach]
  exact heq.symm
private lemma taylor_term_eq_sum_shiftedTuple {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) (n : ℕ) :
    (iteratedDeriv (n + 1) (Hcal_t t) 0 / ((n + 1).factorial : ℂ)) * u ^ (n + 1) =
      ∑ d ∈ Finset.range (n + 1), ∑ a' ∈ shiftedTupleFinset n d,
        ∑' m : Fin (d + 1) → ℕ, mzvRegTerm t u d a' m := by
  have hcoeff := Hcal_t_taylorCoeff_eq_mzv_complex (r := n + 2) (by omega) ht0 ht1
  rw [show n + 2 - 1 = n + 1 from rfl] at hcoeff
  have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨d - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  rw [hcoeff, Complex.ofReal_sum, Finset.sum_mul, hIcc,
    Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_bij' (fun k _ j ↦ k j - 1) (fun a' _ j ↦ a' j + 1)
    (fun k hk ↦ by
      rcases (mem_posTupleFinset (n + 1) (d + 1) k).mp hk with ⟨hk1, hksum⟩
      have heq : (∑ j : Fin (d + 1), (k j - 1 + 1)) = ∑ j : Fin (d + 1), k j :=
        Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hk1 j)
      rw [mem_shiftedTupleFinset]; omega)
    (fun a' ha' ↦ (mem_posTupleFinset _ _ _).mpr
      ⟨fun j ↦ Nat.succ_pos (a' j), (mem_shiftedTupleFinset _ _ _).mp ha'⟩)
    (fun k hk ↦ funext fun j ↦ Nat.sub_add_cancel (((mem_posTupleFinset _ _ k).mp hk).1 j))
    (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ 1) (fun k hk ↦ ?_)
  rcases (mem_posTupleFinset (n + 1) (d + 1) k).mp hk with ⟨hk1, hksum⟩
  have hk_add : ∀ j : Fin (d + 1), k j - 1 + 2 = k j + 1 := fun j ↦ by have := hk1 j; omega
  have hk_add1 : ∀ j : Fin (d + 1), k j - 1 + 1 = k j := fun j ↦ Nat.sub_add_cancel (hk1 j)
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_; dsimp only [mzvRegTerm]
  have hsum_eq : (∑ j : Fin (d + 1), (k j - 1 + 1)) = n + 1 := by simp_rw [hk_add1]; exact hksum
  have hlist_eq : (List.ofFn fun j : Fin (d + 1) ↦ k j - 1 + 2 + m j) =
      List.ofFn fun j : Fin (d + 1) ↦ k j + 1 + m j := by congr 1; ext j; rw [hk_add j]
  have hprod_eq : (∏ j : Fin (d + 1), (((k j - 1 + 2).factorial : ℂ))) =
      (((∏ j : Fin (d + 1), ((k j + 1).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast; exact Finset.prod_congr rfl fun j _ ↦ by rw [hk_add j]
  rw [hsum_eq, hlist_eq, hprod_eq, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, div_eq_mul_inv]; ring
private lemma summable_mzvRegTerm_layer_norm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) (d : ℕ) :
    Summable fun am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) ↦ ‖mzvRegTerm t u d am.1 am.2‖ :=
  (summable_mzvReg_layer ht0 ht1 (norm_nonneg u) d).1.congr fun am ↦
    (norm_mzvRegTerm ht0 u d am.1 am.2).symm
private lemma tsum_n_mzvRegBlock {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) (d : ℕ) :
    (∑' n : ℕ, mzvRegBlock t u d n) =
      ∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ), mzvRegTerm t u d am.1 am.2 := by
  have hnorm := summable_mzvRegTerm_layer_norm ht0 ht1 u d
  rcases (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm with ⟨hm_norm, ha_norm⟩
  have hm : ∀ a', Summable fun m ↦ mzvRegTerm t u d a' m := fun a' ↦ (hm_norm a').of_norm
  have ha : Summable fun a' ↦ ∑' m, mzvRegTerm t u d a' m := by
    apply Summable.of_norm; exact ha_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun a' ↦ norm_tsum_le_tsum_norm (hm_norm a')
  exact (hasSum_shiftedTupleFinset ha).tsum_eq.trans (hnorm.of_norm.tsum_prod' hm).symm
private lemma tsum_d_mzvRegBlock {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) (n : ℕ) :
    (∑' d : ℕ, mzvRegBlock t u d n) =
      (iteratedDeriv (n + 1) (Hcal_t t) 0 / ((n + 1).factorial : ℂ)) * u ^ (n + 1) := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun d hd ↦ ?_]
  · exact (taylor_term_eq_sum_shiftedTuple ht0 ht1 u n).symm
  · rw [Finset.mem_range] at hd
    have hempty : shiftedTupleFinset n d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a' ha' ↦
      have hsum := (mem_shiftedTupleFinset n d a').mp ha'
      have hge : d + 1 ≤ ∑ j : Fin (d + 1), (a' j + 1) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin (d + 1) ↦ 1)
          (g := fun j ↦ a' j + 1) fun j _ ↦ Nat.succ_pos (a' j)
      by omega
    simp [mzvRegBlock, hempty]
private lemma summable_mzvRegBlock_uncurry {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) :
    Summable (Function.uncurry (mzvRegBlock t u)) := by
  let B : ℕ → ℕ → ℝ := fun d n ↦
    ∑ a' ∈ shiftedTupleFinset n d, ∑' m : Fin (d + 1) → ℕ, ‖mzvRegTerm t u d a' m‖
  have hB_sum : Summable (Function.uncurry B) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry B) fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _]
    have hrow : ∀ d : ℕ, HasSum (B d)
        (∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ), ‖mzvRegTerm t u d am.1 am.2‖) :=
      fun d ↦ by
        have hnorm := summable_mzvRegTerm_layer_norm ht0 ht1 u d
        rcases (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm with ⟨hm_norm, ha_norm⟩
        rw [hnorm.tsum_prod' hm_norm]; exact hasSum_shiftedTupleFinset ha_norm
    let S : ℝ := ∑' y : ℕ × ℕ × ℕ, ‖u‖ ^ (y.2.1 + 1) * t ^ y.2.2 /
      (((y.2.1 + 2).factorial : ℝ) * ((y.1 : ℝ) + 1) ^ (y.2.1 + 2 + y.2.2))
    refine ⟨fun d ↦ (hrow d).summable,
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial S)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          tsum_nonneg fun _ ↦ norm_nonneg _) fun d ↦ ?_⟩
    dsimp only [Function.uncurry]; rw [(hrow d).tsum_eq]
    have htsum_eq : (∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ),
        ‖mzvRegTerm t u d am.1 am.2‖) = _ :=
      tsum_congr fun am ↦ norm_mzvRegTerm ht0 u d am.1 am.2
    exact htsum_eq.trans_le (summable_mzvReg_layer ht0 ht1 (norm_nonneg u) d).2
  apply Summable.of_norm; refine hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun dn ↦ ?_
  dsimp only [Function.uncurry, mzvRegBlock, B]
  rcases (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_mzvRegTerm_layer_norm ht0 ht1 u dn.1) with ⟨hm_norm, _⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ norm_tsum_le_tsum_norm (hm_norm a'))

/-- Regulated excess-graded MZV expansion of $\mathcal{H}_t(u)$ for $0 \le t < 1$. -/
theorem Hcal_t_eq_mzv_expansion {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) :
    Hcal_t t u = 1 + ∑' d : ℕ, ∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ),
      ((-t : ℂ) ^ (∑ j, am.2 j) / ∏ j, ((am.1 j + 2).factorial : ℂ)) *
        (MultipleZeta.mzv (List.ofFn fun j ↦ am.1 j + 2 + am.2 j) : ℂ) *
        u ^ (∑ j, (am.1 j + 1)) := by
  rw [Hcal_t_eq_one_add_tsum_taylor ht0 u]; congr 1; simp_rw [← tsum_d_mzvRegBlock ht0 ht1 u]
  rw [(summable_mzvRegBlock_uncurry ht0 ht1 u).tsum_comm]
  exact tsum_congr fun d ↦ tsum_n_mzvRegBlock ht0 ht1 u d

/-- Subtype-indexed excess-graded MZV expansion of $\mathcal{H}_t(u)$ ($0 \le t < 1$). -/
theorem Hcal_t_eq_mzv_expansion_two_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : ℂ) :
    Hcal_t t u = 1 + ∑' d : {d : ℕ // 1 ≤ d},
      ∑' am : {a : Fin d.1 → ℕ // ∀ j, 2 ≤ a j} × (Fin d.1 → ℕ),
        ((-t : ℂ) ^ (∑ j, am.2 j) / ∏ j, ((am.1.1 j).factorial : ℂ)) *
          (MultipleZeta.mzv (List.ofFn fun j ↦ am.1.1 j + am.2 j) : ℂ) *
          u ^ (∑ j, (am.1.1 j - 1)) := by
  rw [Hcal_t_eq_mzv_expansion ht0 ht1 u]; congr 1
  let ed : ℕ ≃ {d : ℕ // 1 ≤ d} :=
    ⟨fun d ↦ ⟨d + 1, Nat.succ_pos d⟩, fun d ↦ d.1 - 1,
      fun d ↦ Nat.add_sub_cancel d 1, fun d ↦ Subtype.ext (Nat.sub_add_cancel d.2)⟩
  rw [← ed.tsum_eq]; refine tsum_congr fun d ↦ ?_
  change (∑' am : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ), _) =
    ∑' am : {a : Fin (d + 1) → ℕ // ∀ j, 2 ≤ a j} × (Fin (d + 1) → ℕ),
      ((-t : ℂ) ^ (∑ j, am.2 j) / ∏ j, ((am.1.1 j).factorial : ℂ)) *
        (MultipleZeta.mzv (List.ofFn fun j ↦ am.1.1 j + am.2 j) : ℂ) * u ^ (∑ j, (am.1.1 j - 1))
  let ea : ((Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ)) ≃
      ({a : Fin (d + 1) → ℕ // ∀ j, 2 ≤ a j} × (Fin (d + 1) → ℕ)) :=
    ⟨fun am ↦ (⟨fun j ↦ am.1 j + 2, fun j ↦ Nat.le_add_left 2 (am.1 j)⟩, am.2),
      fun am ↦ (fun j ↦ am.1.1 j - 2, am.2),
      fun am ↦ Prod.ext (funext fun j ↦ Nat.add_sub_cancel (am.1 j) 2) rfl,
      fun am ↦ Prod.ext (Subtype.ext (funext fun j ↦ Nat.sub_add_cancel (am.1.2 j))) rfl⟩
  rw [← ea.tsum_eq]; exact tsum_congr fun _ ↦ rfl

private noncomputable def seriesWithoutReg (q : ℕ) (u : ℂ) : ℂ :=
  ∑' a : ℕ, u ^ (a + 1) / (((a + 2).factorial : ℂ) * ((q : ℂ) + 1) ^ (a + 1))
private lemma norm_seriesWithoutReg_le (q : ℕ) {u : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hu : ‖u‖ ≤ R) :
    ‖seriesWithoutReg q u‖ ≤ Real.exp R := by
  have hterm : ∀ a : ℕ,
      ‖u ^ (a + 1) / (((a + 2).factorial : ℂ) * ((q : ℂ) + 1) ^ (a + 1))‖ ≤
        R ^ (a + 1) / ((a + 1).factorial : ℝ) := fun a ↦ by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      show ((q : ℂ) + 1) = (((q : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)]
    have hfac : ((a + 1).factorial : ℝ) ≤ ((a + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (a + 1))
    have hpow : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ (a + 1) :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q])
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu _)
      (by positivity)).trans (div_le_div_of_nonneg_left (pow_nonneg hR0 _)
        (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by nlinarith))
  have hexp_shift := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial R)
  have hsum_norm := hexp_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hexp_shift).trans (tsum_pow_div_factorial_succ_le_exp R))

/-- Uniform convergence $\mathcal{H}_t(u) \to \mathcal{H}(u)$ as $t \to 1^-$ on compact $K$. -/
theorem tendstoUniformlyOn_Hcal_t {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (t : ℝ) (u : ℂ) ↦ Hcal_t t u) Hcal (𝓝[Set.Ico (0 : ℝ) 1] 1) K := by
  obtain ⟨R, hR_pos, hR⟩ := hK.isBounded.exists_pos_norm_le
  let g : ℝ → ℕ → ℂ → ℂ := fun t q u ↦ (((q : ℂ) + 1) + (t : ℂ))⁻¹ * seriesWithoutReg q u
  have hg_eq : ∀ (t : ℝ) (u : ℂ), Hcal_t t u = ∏' q : ℕ, (1 + g t q u) := fun t u ↦ by
    rw [Hcal_t_def]; refine tprod_congr fun _ ↦ ?_; congr 1
    dsimp only [g, seriesWithoutReg]; rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  rw [show (fun (t : ℝ) (u : ℂ) ↦ Hcal_t t u) = fun t u ↦ ∏' q : ℕ, (1 + g t q u) from
      funext₂ hg_eq,
    show Hcal = fun u ↦ ∏' q : ℕ, (1 + g 1 q u) from
      funext fun u ↦ (Hcal_t_one u).symm.trans (hg_eq 1 u)]
  refine tendstoUniformlyOn_tprod_one_add_of_dominated
    (w := fun q ↦ Real.exp R / ((q : ℝ) + 1) ^ 2)
    ((summable_inv_nat_add_one_sq.mul_left (Real.exp R)).congr fun _ ↦ by ring) (fun q ↦ ?_) ?_
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hq2_ne : ((q : ℂ) + 1) + ((1 : ℝ) : ℂ) ≠ 0 := by
      rw [show ((q : ℂ) + 1) + ((1 : ℝ) : ℂ) = (q : ℂ) + 2 by push_cast; ring]
      exact_mod_cast Nat.succ_ne_zero (q + 1)
    have hlim : Tendsto (fun t : ℝ ↦ (((q : ℂ) + 1) + (t : ℂ))⁻¹)
        (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 ((((q : ℂ) + 1) + ((1 : ℝ) : ℂ))⁻¹)) :=
      (((continuous_const.add Complex.continuous_ofReal).continuousAt).inv₀
        hq2_ne).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / (Real.exp R + 1)) (by positivity)]
      with t ht u hu
    rw [dist_eq_norm] at ht ⊢; rw [show g 1 q u - g t q u =
        ((((q : ℂ) + 1) + ((1 : ℝ) : ℂ))⁻¹ - (((q : ℂ) + 1) + (t : ℂ))⁻¹) *
          seriesWithoutReg q u by dsimp only [g]; ring, norm_mul, norm_sub_rev]
    have hS := norm_seriesWithoutReg_le q hR_pos.le (hR u hu)
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖seriesWithoutReg q u‖ ≤ Real.exp R + 1)
      (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right ht (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  · filter_upwards [self_mem_nhdsWithin] with t ht q u hu
    rw [show g t q u = ∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1) by
      dsimp only [g, seriesWithoutReg, regFactor]; rw [← tsum_mul_left]
      exact tsum_congr fun _ ↦ by push_cast; simp only [div_eq_mul_inv, mul_inv]; ring]
    exact norm_tsum_regFactor_pow_le ht.1 hR_pos.le q (hR u hu)

/-- Locally uniform convergence $\mathcal{H}_t(u) \to \mathcal{H}(u)$ on $\mathbb{C}$. -/
theorem tendstoLocallyUniformlyOn_Hcal_t :
    TendstoLocallyUniformlyOn (fun (t : ℝ) (u : ℂ) ↦ Hcal_t t u) Hcal
      (𝓝[Set.Ico (0 : ℝ) 1] 1) Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  exact fun _ _ hK ↦ tendstoUniformlyOn_Hcal_t hK

/-- Complex Taylor coefficient convergence $[u^m]\mathcal{H}_t(u) \to [u^m]\mathcal{H}(u)$. -/
theorem tendsto_Hcal_t_taylorCoeff_complex (m : ℕ) :
    Tendsto (fun t : ℝ ↦ iteratedDeriv m (Hcal_t t) 0 / (m.factorial : ℂ))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (iteratedDeriv m Hcal 0 / (m.factorial : ℂ))) := by
  refine tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn isOpen_univ (Set.mem_univ 0)
    tendstoLocallyUniformlyOn_Hcal_t ?_ m
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (differentiable_Hcal_t ht.1).differentiableOn

/-- Real Taylor coefficient convergence $[u^{r-1}]\mathcal{H}_t(u) \to C_r$ as $t \uparrow 1$. -/
theorem tendsto_Hcal_t_taylorCoeff (r : ℕ) :
    Tendsto (fun t : ℝ ↦ (iteratedDeriv (r - 1) (Hcal_t t) 0 / ((r - 1).factorial : ℂ)).re)
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (C_const r)) := by
  rw [C_const_def]; exact (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_Hcal_t_taylorCoeff_complex (r - 1))

/-- Abel-regulated MZV expansion of $C_r$ ($r \ge 2$) over `posTupleFinset (r - 1) d`. -/
theorem tendsto_C_const_mzv {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun t : ℝ ↦ ∑ d ∈ Finset.Icc 1 (r - 1), ∑ a ∈ posTupleFinset (r - 1) d,
        (∏ j : Fin d, ((a j + 1).factorial : ℝ))⁻¹ *
          ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) *
            MultipleZeta.mzv (List.ofFn fun j ↦ a j + 1 + m j))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (C_const r)) := by
  refine (tendsto_Hcal_t_taylorCoeff r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; exact Hcal_t_taylorCoeff_eq_mzv hr ht.1 ht.2

/-- Finite set of $d$-tuples $a$ with $a_j \ge 2$ and $\sum_{j=1}^d (a_j - 1) = n$. -/
def twoLeTupleFinset (n d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 2 (n + 1)).filter
    fun a ↦ ∑ j : Fin d, (a j - 1) = n
/-- Equational unfolding lemma for `twoLeTupleFinset`. -/
theorem twoLeTupleFinset_def (n d : ℕ) :
    twoLeTupleFinset n d = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 2 (n + 1)).filter
      fun a ↦ ∑ j : Fin d, (a j - 1) = n := by rw [twoLeTupleFinset]
@[simp] theorem mem_twoLeTupleFinset (n d : ℕ) (a : Fin d → ℕ) :
    a ∈ twoLeTupleFinset n d ↔ (∀ j : Fin d, 2 ≤ a j) ∧ ∑ j : Fin d, (a j - 1) = n := by
  rw [twoLeTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun j ↦ (Finset.mem_Icc.mp (h.1 j)).1, h.2⟩,
    fun h ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨h.1 j, ?_⟩, h.2⟩⟩
  have hle := Finset.single_le_sum (f := fun i : Fin d ↦ a i - 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 := h.1 j; omega

/-- Regulated MZV expansion of $C_r$ ($r \ge 2$) over tuples $a_j \ge 2$. -/
theorem tendsto_C_const_mzv_twoLeTuple {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun t : ℝ ↦ ∑ d ∈ Finset.Icc 1 (r - 1), ∑ a ∈ twoLeTupleFinset (r - 1) d,
        (∏ j : Fin d, ((a j).factorial : ℝ))⁻¹ *
          ∑' m : Fin d → ℕ, (-t) ^ (∑ j, m j) * MultipleZeta.mzv (List.ofFn fun j ↦ a j + m j))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (C_const r)) := by
  refine (tendsto_C_const_mzv hr).congr fun _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact Finset.sum_bij' (fun k _ j ↦ k j + 1) (fun a _ j ↦ a j - 1)
    (fun k hk ↦ by
      rcases (mem_posTupleFinset (r - 1) d k).mp hk with ⟨hk1, hksum⟩
      exact (mem_twoLeTupleFinset _ _ _).mpr ⟨fun j ↦ by have := hk1 j; omega, hksum⟩)
    (fun a ha ↦ by
      rcases (mem_twoLeTupleFinset (r - 1) d a).mp ha with ⟨ha2, hasum⟩
      exact (mem_posTupleFinset _ _ _).mpr ⟨fun j ↦ by have := ha2 j; omega, hasum⟩)
    (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ 1)
    (fun a ha ↦ funext fun j ↦ Nat.sub_add_cancel
      (((mem_twoLeTupleFinset (r - 1) d a).mp ha).1 j |>.trans' (by omega)))
    (fun _ _ ↦ rfl)
private lemma summable_C_nu_reg_bound {n : ℕ} (ν : n.Partition) :
    Summable (fun q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q} ↦
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, (1 : ℝ) / ((q.1 s : ℝ) + 1) ^ 2) :=
  (summable_fin_pi_prod_nonneg (fun _ _ ↦ by positivity)
    (fun _ ↦ summable_inv_nat_add_one_sq)).comp_injective Subtype.val_injective
private lemma C_nu_reg_term_le_bound {n : ℕ} (ν : n.Partition) {t : ℝ} (ht0 : 0 ≤ t)
    (q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q}) :
    (∏ s : Fin (ν.parts.sort (· ≥ ·)).length, regFactor t (ν.parts.sort (· ≥ ·))[s] (q.1 s)) ≤
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, (1 : ℝ) / ((q.1 s : ℝ) + 1) ^ 2 := by
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp only [regFactor]; positivity) fun s _ ↦ ?_
  dsimp only [regFactor]; have hpos : 1 ≤ (ν.parts.sort (· ≥ ·))[s] :=
    ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
  have hq1_ge : (1 : ℝ) ≤ (q.1 s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (q.1 s)]
  have hfac : (1 : ℝ) ≤ (((ν.parts.sort (· ≥ ·))[s] + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hpow : (q.1 s : ℝ) + 1 ≤ ((q.1 s : ℝ) + 1) ^ (ν.parts.sort (· ≥ ·))[s] := by
    simpa using pow_le_pow_right₀ hq1_ge hpos
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    ((show ((q.1 s : ℝ) + 1) ^ 2 = 1 * ((q.1 s : ℝ) + 1) * ((q.1 s : ℝ) + 1) by ring).trans_le
      (mul_le_mul (mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _))
        (by linarith : (q.1 s : ℝ) + 1 ≤ ((q.1 s : ℝ) + 1) + t) (by positivity) (by positivity)))
private lemma summable_C_nu_reg_inj {n : ℕ} (ν : n.Partition) {t : ℝ} (ht0 : 0 ≤ t) :
    Summable (fun q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q} ↦
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, regFactor t (ν.parts.sort (· ≥ ·))[s] (q.1 s)) :=
  (summable_C_nu_reg_bound ν).of_nonneg_of_le
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by dsimp only [regFactor]; positivity)
    (C_nu_reg_term_le_bound ν ht0)
private lemma prod_factorial_succ_of_mem_permTuple {n : ℕ} (ν : n.Partition)
    {k : Fin (ν.parts.sort (· ≥ ·)).length → ℕ} (hk : k ∈ permTupleFinset ν) :
    (∏ j : Fin (ν.parts.sort (· ≥ ·)).length, ((k j + 1).factorial : ℝ)) =
      ((ν.parts.map fun x ↦ (x + 1).factorial).prod : ℝ) := by
  have h := congrArg (fun m : Multiset ℕ ↦ (m.map fun x : ℕ ↦ ((x + 1).factorial : ℝ)).prod)
    ((mem_permTupleFinset ν k).mp hk)
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Function.comp_def,
    List.prod_ofFn] at h; exact h

/-- Exact MZV representation of the regulated partition block $C_\nu(t)$ for $0 \le t < 1$. -/
theorem C_nu_reg_eq_mzv {n : ℕ} (ν : n.Partition) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    C_nu_reg ν t = ((ν.parts.map fun x ↦ (x + 1).factorial).prod : ℝ)⁻¹ *
      ∑ k ∈ permTupleFinset ν, ∑' m : Fin (ν.parts.sort (· ≥ ·)).length → ℕ,
        (-t) ^ (∑ j, m j) * MultipleZeta.mzv (List.ofFn fun j ↦ k j + 1 + m j) := by
  rw [C_nu_reg_def]; change ((partMultProd ν : ℝ))⁻¹ *
      (∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q},
        ∏ s : Fin (ν.parts.sort (· ≥ ·)).length,
          regFactor t (ν.parts.sort (· ≥ ·))[s] (q.1 s)) = _
  rw [tsum_injective_div_partMultProd_eq_sum_permTuple ν (regFactor t)
    (summable_C_nu_reg_inj ν ht0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : ∀ j : Fin (ν.parts.sort (· ≥ ·)).length, 1 ≤ k j := fun j ↦ ν.parts_pos (by
    rw [← (mem_permTupleFinset ν k).mp hk]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  rw [strictMono_regFactor_eq_tsum_mzv hk_pos ht0 ht1, prod_factorial_succ_of_mem_permTuple ν hk]

/-- Every MZV in the partition block of $\nu$ has depth $\ell(\nu) = \mathrm{card}(\nu)$. -/
theorem mzv_depth_of_permTuple {n : ℕ} (ν : n.Partition)
    (k m : Fin (ν.parts.sort (· ≥ ·)).length → ℕ) :
    (List.ofFn fun j ↦ k j + 1 + m j).length = ν.parts.card := by simp
private lemma tendsto_finset_prod_aux {ι α : Type*} {flt : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) flt (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) flt (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Abel limit $C_\nu(t) \to C_\nu$ as $t \uparrow 1$ via dominated convergence. -/
theorem tendsto_C_nu_reg {n : ℕ} (ν : n.Partition) :
    Tendsto (C_nu_reg ν) (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (C_nu ν)) := by
  rw [← C_nu_reg_one ν, show C_nu_reg ν = fun t : ℝ ↦ ((partMultProd ν : ℝ))⁻¹ *
    ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q},
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, regFactor t (ν.parts.sort (· ≥ ·))[s] (q.1 s)
    from funext (C_nu_reg_def ν)]
  refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence
    (summable_C_nu_reg_bound ν) (fun q ↦ ?_) ?_)
  · refine tendsto_finset_prod_aux Finset.univ fun s _ ↦ ?_; dsimp only [regFactor]
    have hfac_pos : (0 : ℝ) < (((ν.parts.sort (· ≥ ·))[s] + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (mul_pos (mul_pos hfac_pos (by positivity))
        (by change 0 < ((q.1 s : ℝ) + 1) + 1; positivity)).ne').tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht q
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by
      dsimp only [regFactor]; have := ht.1; positivity)]; exact C_nu_reg_term_le_bound ν ht.1 q

/-- Partition--MZV correspondence: $C_\nu$ is the $t \uparrow 1$ limit of its MZV block. -/
theorem tendsto_C_nu_mzv {n : ℕ} (ν : n.Partition) :
    Tendsto (fun t : ℝ ↦ ((ν.parts.map fun x ↦ (x + 1).factorial).prod : ℝ)⁻¹ *
        ∑ k ∈ permTupleFinset ν, ∑' m : Fin (ν.parts.sort (· ≥ ·)).length → ℕ,
          (-t) ^ (∑ j, m j) * MultipleZeta.mzv (List.ofFn fun j ↦ k j + 1 + m j))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (C_nu ν)) := by
  refine (tendsto_C_nu_reg ν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; exact C_nu_reg_eq_mzv ν ht.1 ht.2

/-- Partition decomposition $[u^n]\mathcal{H}_t(u) = \sum_{\nu \vdash n} C_\nu(t)$ ($t \ge 0$). -/
theorem Hcal_t_taylorCoeff_eq_sum_C_nu_reg (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    (iteratedDeriv n (Hcal_t t) 0 / (n.factorial : ℂ)).re = ∑ ν : n.Partition, C_nu_reg ν t := by
  rw [show Hcal_t t = fun u ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, (regFactor t (k + 1) q : ℂ) * u ^ (k + 1))
      from funext (Hcal_t_eq_tprod_regFactor t),
    iteratedDeriv_tprod_one_add_ofReal_tsum_pow zero_lt_one
      ((summable_inv_nat_add_one_sq.mul_left (Real.exp 1)).congr fun _ ↦ by ring)
      (fun q ↦ (summable_regFactor_pow ht0 q 1 zero_le_one).1)
      (fun q ↦ (summable_regFactor_pow ht0 q 1 zero_le_one).2) n, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_; symm; rw [C_nu_reg_def]
  exact tsum_injective_div_partMultProd_eq_sum_permTuple ν (regFactor t)
    (summable_C_nu_reg_inj ν ht0)

/-- Single-row ($d = 1$) block $C_{(r-1)}(t) = \frac{1}{r!} \sum_{m \ge 0} (-t)^m \zeta(r + m)$. -/
theorem C_nu_reg_indiscrete_eq_tsum_mzv {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    C_nu_reg (Nat.Partition.indiscrete (r - 1)) t =
      (r.factorial : ℝ)⁻¹ * ∑' m : ℕ, (-t) ^ m * MultipleZeta.mzv [r + m] := by
  let ν := Nat.Partition.indiscrete (r - 1)
  have hparts : ν.parts = {r - 1} := Nat.Partition.indiscrete_parts (by omega)
  rw [C_nu_reg_eq_mzv ν ht0 ht1, show ((ν.parts.map fun x ↦ (x + 1).factorial).prod : ℝ) =
    (r.factorial : ℝ) by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
        congrArg (fun m : Multiset ℕ ↦ ((m.map fun x ↦ (x + 1).factorial).prod : ℝ)) hparts]
  congr 1
  have hl1 : (ν.parts.sort (· ≥ ·)).length = 1 := by simpa using congrArg Multiset.card hparts
  let k₀ : Fin (ν.parts.sort (· ≥ ·)).length → ℕ := fun _ ↦ r - 1
  have hperm_eq : permTupleFinset ν = {k₀} := by
    ext k; rw [mem_permTupleFinset, Finset.mem_singleton]
    refine ⟨fun hk ↦ funext fun j ↦ ?_, fun hk ↦ ?_⟩
    · simpa [k₀] using Multiset.mem_singleton.mp (show k j ∈ ({r - 1} : Multiset ℕ) by
        rw [← hparts, ← hk]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
    · subst hk; exact (congrArg (fun l : List ℕ ↦ (l : Multiset ℕ))
        (List.ext_getElem (by simp [hl1]) fun _ _ _ ↦ by simp [k₀])).trans
          ((Multiset.coe_singleton (r - 1)).trans hparts.symm)
  rw [hperm_eq, Finset.sum_singleton]
  let em : (Fin (ν.parts.sort (· ≥ ·)).length → ℕ) ≃ ℕ :=
    (Equiv.arrowCongr (finCongr hl1) (Equiv.refl ℕ)).trans (Equiv.funUnique (Fin 1) ℕ)
  rw [← em.symm.tsum_eq]; refine tsum_congr fun m ↦ ?_
  have hsum_m : (∑ j : Fin (ν.parts.sort (· ≥ ·)).length, em.symm m j) = m := by
    have : ∀ j, em.symm m j = m := fun _ ↦ rfl; simp [this, hl1]
  have hlist_m : (List.ofFn fun j : Fin (ν.parts.sort (· ≥ ·)).length ↦
      k₀ j + 1 + em.symm m j) = [r + m] :=
    List.ext_getElem (by simp [hl1]) fun i hi1 _ ↦ by
      have : em.symm m ⟨i, by simpa using hi1⟩ = m := rfl
      simp only [List.getElem_ofFn, k₀, this, List.getElem_singleton]; omega
  rw [hsum_m, hlist_m]

end Papers.arxiv_2608_22561
