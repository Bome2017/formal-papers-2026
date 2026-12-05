module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Least Possible Largest Atom Under a Rényi Entropy Budget

Exact characterization of the minimum possible maximum-atom weight $m_\beta(D)$ of a discrete
probability distribution $p$ satisfying $H_\beta(p) \le D$ ($\beta > 0$, $D > 0$), together with
the extremal greedy distribution $v_m$ from Jae Oh Woo, "Rényi stability of $B_h$ sets: a
two-order phase diagram and sharp deletion principles" (`arXiv:2609.23922`).

## Main declarations

- `Papers.arxiv_2609_23922.greedyEntropyVal`, `greedyMaxAtomPMF`,
  `pmfRenyiEntropy_greedyMaxAtomPMF`: the greedy distribution $v_m$ on $\mathbb{N}$ and its Rényi
  entropy $H_\beta(v_m)$.
- `Papers.arxiv_2609_23922.finRenyiEntropy`, `greedyVec`, `greedyEntropyVal_le_finRenyiEntropy`,
  `greedyEntropyVal_lt_finRenyiEntropy_of_not_perm`, `greedyEntropyVal_le_of_forall_le`,
  `greedyEntropyVal_lt_of_not_rearrangement`, `greedyEntropyVal_strictAntiOn`: minimality of $v_m$
  over finite and arbitrary discrete distributions and strict antotonicity of
  $m \mapsto H_\beta(v_m)$.
- `Papers.arxiv_2609_23922.greedyEntropyVal_continuousOn`, `greedyEntropyVal_one`,
  `tendsto_greedyEntropyVal_atTop`, `leastMaxAtom`, `leastMaxAtom_mem_Ioo`,
  `greedyEntropyVal_leastMaxAtom`, `eq_leastMaxAtom_of_greedyEntropyVal_eq`,
  `exists_atom_ge_leastMaxAtom_of_pmfRenyiEntropy_le`, `exists_pmf_attaining_leastMaxAtom`,
  `leastMaxAtom_continuousOn`, `leastMaxAtom_strictAntiOn`, `leastMaxAtom_lt_of_lt_log_two`,
  `leastMaxAtom_log_two`: continuity, boundary limits, and characterization of $m_\beta(D)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Greedy Entropy Value and Extremal Distribution -/

section GreedyDefinitions

/-- Rényi entropy $H_\beta(v_m)$ of the extremal greedy distribution $v_m$ with maximum atom
weight $m \in (0, 1]$, where $n = \lfloor 1 / m \rfloor$ atoms carry weight $m$ and one atom
carries the remainder weight $1 - n m$. -/
def greedyEntropyVal (β m : ℝ) : ℝ :=
  let n : ℕ := Nat.floor (1 / m);
  if β = 1 then -(n : ℝ) * m * Real.log m - (1 - (n : ℝ) * m) * Real.log (1 - (n : ℝ) * m)
  else (1 - β)⁻¹ * Real.log ((n : ℝ) * m ^ β + (1 - (n : ℝ) * m) ^ β)

/-- Definitional unfolding of `greedyEntropyVal`. -/
lemma greedyEntropyVal_def (β m : ℝ) :
    greedyEntropyVal β m =
      let n : ℕ := Nat.floor (1 / m);
      if β = 1 then -(n : ℝ) * m * Real.log m - (1 - (n : ℝ) * m) * Real.log (1 - (n : ℝ) * m)
      else (1 - β)⁻¹ * Real.log ((n : ℝ) * m ^ β + (1 - (n : ℝ) * m) ^ β) := rfl

/-- Specialization of `greedyEntropyVal` at Shannon order $\beta = 1$. -/
@[simp]
lemma greedyEntropyVal_one_order (m : ℝ) :
    greedyEntropyVal 1 m =
      let n : ℕ := Nat.floor (1 / m);
      -(n : ℝ) * m * Real.log m - (1 - (n : ℝ) * m) * Real.log (1 - (n : ℝ) * m) := by
  simp [greedyEntropyVal_def]

/-- Evaluation of `greedyEntropyVal` away from $\beta = 1$. -/
lemma greedyEntropyVal_ne_one {β : ℝ} (hβ : β ≠ 1) (m : ℝ) :
    greedyEntropyVal β m =
      let n : ℕ := Nat.floor (1 / m);
      (1 - β)⁻¹ * Real.log ((n : ℝ) * m ^ β + (1 - (n : ℝ) * m) ^ β) := by
  simp [greedyEntropyVal_def, hβ]

private lemma floor_inv_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) : 0 < Nat.floor (1 / m) :=
  (Nat.le_floor_iff (div_nonneg zero_le_one hm0.le)).mpr (by simpa using one_le_one_div hm0 hm1)

private lemma floor_inv_mul_le {m : ℝ} (hm0 : 0 < m) : (Nat.floor (1 / m) : ℝ) * m ≤ 1 :=
  (le_div_iff₀ hm0).mp (Nat.floor_le (div_nonneg zero_le_one hm0.le))

private lemma one_lt_floor_inv_succ_mul {m : ℝ} (hm0 : 0 < m) :
    1 < ((Nat.floor (1 / m) : ℝ) + 1) * m :=
  (div_lt_iff₀ hm0).mp (Nat.lt_floor_add_one (1 / m))

private lemma one_sub_floor_inv_mul_nonneg {m : ℝ} (hm0 : 0 < m) :
    0 ≤ 1 - (Nat.floor (1 / m) : ℝ) * m :=
  sub_nonneg.mpr (floor_inv_mul_le hm0)

private lemma one_sub_floor_inv_mul_lt {m : ℝ} (hm0 : 0 < m) :
    1 - (Nat.floor (1 / m) : ℝ) * m < m := by
  linarith [one_lt_floor_inv_succ_mul hm0]

/-- Nonnegativity $0 \le H_\beta(v_m)$ for all $\beta > 0$ and $m \in (0, 1]$. -/
theorem greedyEntropyVal_nonneg {β m : ℝ} (hβ : 0 < β) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    0 ≤ greedyEntropyVal β m := by
  set n : ℕ := Nat.floor (1 / m)
  have hrem0 : 0 ≤ 1 - (n : ℝ) * m := one_sub_floor_inv_mul_nonneg hm0
  have hrem1 : 1 - (n : ℝ) * m ≤ 1 := (one_sub_floor_inv_mul_lt hm0).le.trans hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (floor_inv_pos hm0 hm1)
  rcases lt_trichotomy β 1 with hβ1 | rfl | hβ1
  · rw [greedyEntropyVal_ne_one hβ1.ne]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hβ1.le)) (Real.log_nonneg (by
      linarith [mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hm0.le hm1 hβ1.le) hn_pos.le,
        Real.self_le_rpow_of_le_one hrem0 hrem1 hβ1.le]))
  · rw [greedyEntropyVal_one_order, show -(n : ℝ) * m * Real.log m -
        (1 - (n : ℝ) * m) * Real.log (1 - (n : ℝ) * m) =
        (n : ℝ) * Real.negMulLog m + Real.negMulLog (1 - (n : ℝ) * m) by
      simp [Real.negMulLog]; ring]
    exact add_nonneg (mul_nonneg hn_pos.le (Real.negMulLog_nonneg hm0.le hm1))
      (Real.negMulLog_nonneg hrem0 hrem1)
  · rw [greedyEntropyVal_ne_one hβ1.ne']
    have h1 : (n : ℝ) * m ^ β ≤ (n : ℝ) * m :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hm0.le hm1 hβ1.le) hn_pos.le
    have h2 : (1 - (n : ℝ) * m) ^ β ≤ 1 - (n : ℝ) * m :=
      Real.rpow_le_self_of_le_one hrem0 hrem1 hβ1.le
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hβ1.le))
      (Real.log_nonpos (add_pos_of_pos_of_nonneg
        (mul_pos hn_pos (Real.rpow_pos_of_pos hm0 β)) (Real.rpow_nonneg hrem0 β)).le (by linarith))

/-- The extremal greedy distribution $v_m$ on $\mathbb{N}$ with maximum atom weight $m \in (0, 1]$,
assigning mass $m$ to $0, \dots, \lfloor 1 / m \rfloor - 1$, remainder $1 - \lfloor 1 / m \rfloor m$
to $\lfloor 1 / m \rfloor$, and $0$ beyond. -/
def greedyMaxAtomPMF (m : ℝ) (hm0 : 0 < m) (_hm1 : m ≤ 1) : PMF ℕ :=
  ⟨fun i ↦
    let n : ℕ := Nat.floor (1 / m);
    if i < n then ENNReal.ofReal m else if i = n then ENNReal.ofReal (1 - (n : ℝ) * m) else 0, by
    set n : ℕ := Nat.floor (1 / m)
    let f : ℕ → ℝ≥0∞ := fun i ↦
      if i < n then ENNReal.ofReal m else if i = n then ENNReal.ofReal (1 - (n : ℝ) * m) else 0
    have hzero : ∀ i ∉ Finset.range (n + 1), f i = 0 := fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi; dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr (Nat.le_of_succ_le hi) h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_gt hi h))]
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), f i = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_range.mp hi))),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        show f n = ENNReal.ofReal (1 - (n : ℝ) * m) by
          dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.lt_irrefl n h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))],
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hm0.le)
          (one_sub_floor_inv_mul_nonneg hm0), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hzero⟩

/-- Evaluation of `greedyMaxAtomPMF` on the first $\lfloor 1 / m \rfloor$ atoms. -/
@[grind =]
lemma greedyMaxAtomPMF_apply_lt {m : ℝ} (hm0 : 0 < m) (_hm1 : m ≤ 1) {i : ℕ}
    (hi : i < Nat.floor (1 / m)) : greedyMaxAtomPMF m hm0 _hm1 i = ENNReal.ofReal m :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)

/-- Evaluation of `greedyMaxAtomPMF` at the remainder index $\lfloor 1 / m \rfloor$. -/
@[grind =]
lemma greedyMaxAtomPMF_apply_eq {m : ℝ} (hm0 : 0 < m) (_hm1 : m ≤ 1) :
    greedyMaxAtomPMF m hm0 _hm1 (Nat.floor (1 / m)) =
      ENNReal.ofReal (1 - (Nat.floor (1 / m) : ℝ) * m) := by
  change (if Nat.floor (1 / m) < Nat.floor (1 / m) then ENNReal.ofReal m
    else if Nat.floor (1 / m) = Nat.floor (1 / m) then
      ENNReal.ofReal (1 - (Nat.floor (1 / m) : ℝ) * m) else 0) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.lt_irrefl _ h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

/-- Vanishing of `greedyMaxAtomPMF` strictly past $\lfloor 1 / m \rfloor$. -/
@[grind =]
lemma greedyMaxAtomPMF_apply_gt {m : ℝ} (hm0 : 0 < m) (_hm1 : m ≤ 1) {i : ℕ}
    (hi : Nat.floor (1 / m) < i) : greedyMaxAtomPMF m hm0 _hm1 i = 0 := by
  change (if i < Nat.floor (1 / m) then ENNReal.ofReal m
    else if i = Nat.floor (1 / m) then ENNReal.ofReal (1 - (Nat.floor (1 / m) : ℝ) * m)
    else 0) = 0
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.lt_asymm hi h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hi.ne' h))]

/-- Every atom of `greedyMaxAtomPMF m hm0 hm1` has real weight at most $m$. -/
theorem greedyMaxAtomPMF_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (i : ℕ) :
    (greedyMaxAtomPMF m hm0 hm1 i).toReal ≤ m := by
  rcases lt_trichotomy i (Nat.floor (1 / m)) with hi | rfl | hi
  · rw [greedyMaxAtomPMF_apply_lt hm0 hm1 hi, ENNReal.toReal_ofReal hm0.le]
  · rw [greedyMaxAtomPMF_apply_eq hm0 hm1, ENNReal.toReal_ofReal (one_sub_floor_inv_mul_nonneg hm0)]
    exact (one_sub_floor_inv_mul_lt hm0).le
  · rw [greedyMaxAtomPMF_apply_gt hm0 hm1 hi, ENNReal.toReal_zero]; exact hm0.le

/-- Support of `greedyMaxAtomPMF` when $\lfloor 1 / m \rfloor m < 1$: the set
$\{0, \dots, \lfloor 1 / m \rfloor\}$. -/
theorem support_greedyMaxAtomPMF_of_lt {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hlt : (Nat.floor (1 / m) : ℝ) * m < 1) :
    (greedyMaxAtomPMF m hm0 hm1).support = Finset.range (Nat.floor (1 / m) + 1) := by
  ext i; rw [PMF.mem_support_iff, Finset.mem_coe, Finset.mem_range]
  rcases lt_trichotomy i (Nat.floor (1 / m)) with hi | rfl | hi
  · rw [greedyMaxAtomPMF_apply_lt hm0 hm1 hi]
    exact ⟨fun _ ↦ Nat.lt_succ_of_lt hi, fun _ ↦ (ENNReal.ofReal_pos.mpr hm0).ne'⟩
  · rw [greedyMaxAtomPMF_apply_eq hm0 hm1]
    exact ⟨fun _ ↦ Nat.lt_succ_self _, fun _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'⟩
  · rw [greedyMaxAtomPMF_apply_gt hm0 hm1 hi]
    exact ⟨fun h ↦ False.elim (h rfl),
      fun h ↦ False.elim (Nat.not_lt.mpr (Nat.lt_succ_iff.mp h) hi)⟩

/-- Cardinality of the support of `greedyMaxAtomPMF` when $\lfloor 1 / m \rfloor m < 1$. -/
theorem encard_support_greedyMaxAtomPMF_of_lt {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hlt : (Nat.floor (1 / m) : ℝ) * m < 1) :
    (greedyMaxAtomPMF m hm0 hm1).support.encard = Nat.floor (1 / m) + 1 := by
  rw [support_greedyMaxAtomPMF_of_lt hm0 hm1 hlt, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_range, Nat.cast_add, Nat.cast_one]

/-- Support of `greedyMaxAtomPMF` when $\lfloor 1 / m \rfloor m = 1$: the set
$\{0, \dots, \lfloor 1 / m \rfloor - 1\}$. -/
theorem support_greedyMaxAtomPMF_of_eq {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (heq : (Nat.floor (1 / m) : ℝ) * m = 1) :
    (greedyMaxAtomPMF m hm0 hm1).support = Finset.range (Nat.floor (1 / m)) := by
  ext i; rw [PMF.mem_support_iff, Finset.mem_coe, Finset.mem_range]
  rcases lt_trichotomy i (Nat.floor (1 / m)) with hi | rfl | hi
  · rw [greedyMaxAtomPMF_apply_lt hm0 hm1 hi]
    exact ⟨fun _ ↦ hi, fun _ ↦ (ENNReal.ofReal_pos.mpr hm0).ne'⟩
  · rw [greedyMaxAtomPMF_apply_eq hm0 hm1, heq, sub_self, ENNReal.ofReal_zero]
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (Nat.lt_irrefl _ h)⟩
  · rw [greedyMaxAtomPMF_apply_gt hm0 hm1 hi]
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (Nat.lt_asymm hi h)⟩

/-- Exact Rényi entropy of `greedyMaxAtomPMF` for every order $\beta > 0$ and $m \in (0, 1]$. -/
theorem pmfRenyiEntropy_greedyMaxAtomPMF {β m : ℝ} (hβ : 0 < β) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) (greedyMaxAtomPMF m hm0 hm1) =
      ENNReal.ofReal (greedyEntropyVal β m) := by
  set n : ℕ := Nat.floor (1 / m); set p : PMF ℕ := greedyMaxAtomPMF m hm0 hm1
  have hrem0 : 0 ≤ 1 - (n : ℝ) * m := one_sub_floor_inv_mul_nonneg hm0
  rcases eq_or_ne β 1 with rfl | hβ1
  · rw [ENNReal.ofReal_one, InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfShannonEntropy_def, greedyEntropyVal_one_order]; dsimp only
    have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ -(p i).toReal * Real.log (p i).toReal := fun i _ ↦
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)))
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun i hi ↦ by
        rw [Finset.mem_range, not_lt] at hi; simp [p, greedyMaxAtomPMF_apply_gt hm0 hm1 hi]),
      ← ENNReal.ofReal_sum_of_nonneg hnn]; congr 1
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi ↦ by
        rw [greedyMaxAtomPMF_apply_lt hm0 hm1 (Finset.mem_range.mp hi),
          ENNReal.toReal_ofReal hm0.le]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      greedyMaxAtomPMF_apply_eq hm0 hm1, ENNReal.toReal_ofReal hrem0]; ring
  · have h0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
    have h1 : ENNReal.ofReal β ≠ 1 := fun h ↦
      hβ1 (by simpa [hβ.le] using congrArg ENNReal.toReal h)
    rw [InformationTheory.pmfRenyiEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ.le, greedyEntropyVal_ne_one hβ1]; dsimp only
    have htsum : ∑' i, p i ^ β = ENNReal.ofReal ((n : ℝ) * m ^ β + (1 - (n : ℝ) * m) ^ β) := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun i hi ↦ by
          rw [Finset.mem_range, not_lt] at hi
          simp [p, greedyMaxAtomPMF_apply_gt hm0 hm1 hi, ENNReal.zero_rpow_of_pos hβ]),
        Finset.sum_range_succ, Finset.sum_congr rfl (fun i hi ↦ by
          rw [greedyMaxAtomPMF_apply_lt hm0 hm1 (Finset.mem_range.mp hi),
            ENNReal.ofReal_rpow_of_nonneg hm0.le hβ.le]),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        greedyMaxAtomPMF_apply_eq hm0 hm1, ENNReal.ofReal_rpow_of_nonneg hrem0 hβ.le,
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hm0.le β))
          (Real.rpow_nonneg hrem0 β)]
    have hsum_pos : 0 < (n : ℝ) * m ^ β + (1 - (n : ℝ) * m) ^ β := add_pos_of_pos_of_nonneg
      (mul_pos (Nat.cast_pos.mpr (floor_inv_pos hm0 hm1)) (Real.rpow_pos_of_pos hm0 β))
      (Real.rpow_nonneg hrem0 β)
    rw [htsum, ENNReal.log_ofReal_of_pos hsum_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal]

end GreedyDefinitions

/-! ### Robin Hood Concave Transfers and Minimality Over All Discrete Distributions -/

section MajorizationAndMinimality

/-- Real-valued Rényi entropy of a finite weight vector $w : \mathrm{Fin}\, N \to \mathbb{R}$ of
order $\beta > 0$. -/
def finRenyiEntropy (β : ℝ) {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  if β = 1 then ∑ i : Fin N, -w i * Real.log (w i)
  else (1 - β)⁻¹ * Real.log (∑ i : Fin N, w i ^ β)

/-- Definitional unfolding of `finRenyiEntropy`. -/
lemma finRenyiEntropy_def (β : ℝ) {N : ℕ} (w : Fin N → ℝ) :
    finRenyiEntropy β w =
      if β = 1 then ∑ i : Fin N, -w i * Real.log (w i)
      else (1 - β)⁻¹ * Real.log (∑ i : Fin N, w i ^ β) := rfl

/-- The greedy vector $v_m$ truncated/padded to length $N$. -/
def greedyVec (m : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  let n : ℕ := Nat.floor (1 / m);
  if i.val < n then m else if i.val = n then 1 - (n : ℝ) * m else 0

/-- Definitional unfolding of `greedyVec`. -/
lemma greedyVec_def (m : ℝ) (N : ℕ) (i : Fin N) :
    greedyVec m N i =
      let n : ℕ := Nat.floor (1 / m);
      if i.val < n then m else if i.val = n then 1 - (n : ℝ) * m else 0 := rfl

private lemma finset_card_lt_eq {N n : ℕ} (hnN : n ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val < n)).card = n := by
  have hbij : Finset.univ.filter (fun i : Fin N ↦ i.val < n) =
      (Finset.univ : Finset (Fin n)).map ⟨Fin.castLE hnN, Fin.castLE_injective hnN⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_greedyVec_fn (m : ℝ) {N : ℕ}
    (hN : Nat.floor (1 / m) + 1 ≤ N ∨
      (Nat.floor (1 / m) ≤ N ∧ (Nat.floor (1 / m) : ℝ) * m = 1))
    (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    ∑ i : Fin N, g (greedyVec m N i) =
      (Nat.floor (1 / m) : ℝ) * g m + g (1 - (Nat.floor (1 / m) : ℝ) * m) := by
  classical
  set n : ℕ := Nat.floor (1 / m)
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.val < n)
  have hS_card : S.card = n := finset_card_lt_eq (hN.elim Nat.le_of_succ_le And.left)
  rcases hN with hn1 | ⟨_, heq1⟩
  · let j₀ : Fin N := ⟨n, hn1⟩
    have hj₀ : j₀ ∉ S := by simp [S, j₀]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g (greedyVec m N i)) (Finset.mem_univ j₀)]
    have herase : ∑ i ∈ Finset.univ.erase j₀, g (greedyVec m N i) = (n : ℝ) * g m := by
      rw [← Finset.sum_sdiff (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hj₀⟩),
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hi
          rw [greedyVec_def]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi.2 ⟨Finset.mem_univ i, h⟩)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hi.1.1 (Fin.ext h))), hg0]),
        zero_add]
      trans ∑ _i ∈ S, g m
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [greedyVec_def]; dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2)]
      · rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    have hj₀_val : greedyVec m N j₀ = 1 - (n : ℝ) * m := by
      rw [greedyVec_def]; dsimp only [j₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.lt_irrefl n h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    rw [hj₀_val, herase, add_comm]
  · have hsub0 : 1 - (n : ℝ) * m = 0 := sub_eq_zero.mpr heq1.symm
    have hcongr : ∀ i : Fin N, g (greedyVec m N i) = if i ∈ S then g m else 0 := fun i ↦ by
      rw [greedyVec_def]; dsimp only; by_cases hi : i.val < n
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hiS))]
      · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mp h).2
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hiS h))]
        by_cases hieq : i.val = n
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hieq)), hsub0, hg0]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hieq h)), hg0]
    simp_rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card,
      nsmul_eq_mul, hsub0, hg0, add_zero]

private def entropyKernel (β t : ℝ) : ℝ :=
  if β = 1 then Real.negMulLog t else if β < 1 then t ^ β else -(t ^ β)

private lemma entropyKernel_zero {β : ℝ} (hβ : 0 < β) : entropyKernel β 0 = 0 := by
  dsimp only [entropyKernel]; split_ifs <;> simp [Real.zero_rpow hβ.ne']

private lemma strictConcaveOn_entropyKernel {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ici 0) (entropyKernel β) := by
  by_cases h1 : β = 1
  · subst h1
    exact (funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl) :
      entropyKernel 1 = Real.negMulLog) ▸ Real.strictConcaveOn_negMulLog
  · by_cases hlt : β < 1
    · exact (funext fun t ↦ by
        dsimp only [entropyKernel]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))] :
        entropyKernel β = fun t ↦ t ^ β) ▸ Real.strictConcaveOn_rpow hβ hlt
    · have hgt : 1 < β := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      exact (funext fun t ↦ by
        dsimp only [entropyKernel]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hgt.le h))] :
        entropyKernel β = fun t ↦ -(t ^ β)) ▸ (strictConvexOn_rpow hgt).neg

private lemma robinHood_strict_lt {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    {a b δ : ℝ} (hba : b ≤ a) (hδ0 : 0 < δ) (hbδ : 0 ≤ b - δ) :
    f (a + δ) + f (b - δ) < f a + f b := by
  let x : ℝ := a + δ; let y : ℝ := b - δ
  have hyx : y < x := by change b - δ < a + δ; linarith
  have hL : 0 < x - y := sub_pos.mpr hyx
  let t : ℝ := δ / (x - y)
  have ht0 : 0 < t := div_pos hδ0 hL
  have h1t0 : 0 < 1 - t := by rw [sub_pos, div_lt_one hL]; change δ < (a + δ) - (b - δ); linarith
  have hcomb : (1 - t) * x + t * y = a ∧ t * x + (1 - t) * y = b := by
    dsimp only [t]; field_simp [hL.ne']; constructor <;> · dsimp only [x, y]; ring
  have h1 := hf.2 (by change 0 ≤ a + δ; linarith) hbδ hyx.ne' h1t0 ht0 (sub_add_cancel 1 t)
  have h2 := hf.2 (by change 0 ≤ a + δ; linarith) hbδ hyx.ne' ht0 h1t0 (add_sub_cancel t 1)
  simp only [smul_eq_mul] at h1 h2; rw [hcomb.1] at h1; rw [hcomb.2] at h2; linarith

private lemma finVec_sum_rpow_pos {β : ℝ} {N : ℕ} {w : Fin N → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : 0 < ∑ i : Fin N, w i ^ β := by
  have hex : ∃ i₀ : Fin N, w i₀ ≠ 0 := by
    by_contra! hzero; linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hzero i]
  obtain ⟨i₀, hi₀⟩ := hex
  exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hw0 i₀) (Ne.symm hi₀)) β).trans_le
    (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hw0 i) β) (Finset.mem_univ i₀))

private lemma finRenyiEntropy_le_of_sum_kernel_le {β : ℝ} (hβ : 0 < β) {N : ℕ}
    {w₁ w₂ : Fin N → ℝ} (hw₁0 : ∀ i, 0 ≤ w₁ i) (hw₁1 : ∑ i, w₁ i = 1)
    (hw₂0 : ∀ i, 0 ≤ w₂ i) (hw₂1 : ∑ i, w₂ i = 1)
    (hk : ∑ i, entropyKernel β (w₁ i) ≤ ∑ i, entropyKernel β (w₂ i)) :
    finRenyiEntropy β w₁ ≤ finRenyiEntropy β w₂ := by
  by_cases h1 : β = 1
  · subst h1; simpa [finRenyiEntropy, entropyKernel, Real.negMulLog] using hk
  · rw [finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    by_cases hlt : β < 1
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (finVec_sum_rpow_pos hw₁0 hw₁1)
          (by simpa [entropyKernel, h1, hlt] using hk))
        (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
    · have hgt : 1 < β := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      exact mul_le_mul_of_nonpos_left (Real.log_le_log (finVec_sum_rpow_pos hw₂0 hw₂1) (by
          linarith [show -(∑ i, w₁ i ^ β) ≤ -(∑ i, w₂ i ^ β) by
            simpa [entropyKernel, h1, hlt, Finset.sum_neg_distrib] using hk]))
        (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))

private lemma finRenyiEntropy_lt_of_sum_kernel_lt {β : ℝ} (hβ : 0 < β) {N : ℕ}
    {w₁ w₂ : Fin N → ℝ} (hw₁0 : ∀ i, 0 ≤ w₁ i) (hw₁1 : ∑ i, w₁ i = 1)
    (hw₂0 : ∀ i, 0 ≤ w₂ i) (hw₂1 : ∑ i, w₂ i = 1)
    (hk : ∑ i, entropyKernel β (w₁ i) < ∑ i, entropyKernel β (w₂ i)) :
    finRenyiEntropy β w₁ < finRenyiEntropy β w₂ := by
  by_cases h1 : β = 1
  · subst h1; simpa [finRenyiEntropy, entropyKernel, Real.negMulLog] using hk
  · rw [finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    by_cases hlt : β < 1
    · exact mul_lt_mul_of_pos_left
        (Real.log_lt_log (finVec_sum_rpow_pos hw₁0 hw₁1)
          (by simpa [entropyKernel, h1, hlt] using hk))
        (inv_pos.mpr (sub_pos.mpr hlt))
    · have hgt : 1 < β := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      exact mul_lt_mul_of_neg_left (Real.log_lt_log (finVec_sum_rpow_pos hw₂0 hw₂1) (by
          linarith [show -(∑ i, w₁ i ^ β) < -(∑ i, w₂ i ^ β) by
            simpa [entropyKernel, h1, hlt, Finset.sum_neg_distrib] using hk]))
        (inv_neg''.mpr (sub_neg.mpr hgt))

private lemma greedyVec_nonneg {m : ℝ} (hm0 : 0 < m) (N : ℕ) (i : Fin N) : 0 ≤ greedyVec m N i := by
  rw [greedyVec_def]; dsimp only
  split_ifs <;> first | exact hm0.le | exact one_sub_floor_inv_mul_nonneg hm0 | exact le_rfl

private lemma greedyVec_le {m : ℝ} (hm0 : 0 < m) (N : ℕ) (i : Fin N) : greedyVec m N i ≤ m := by
  rw [greedyVec_def]; dsimp only
  split_ifs <;> first | exact le_rfl | exact (one_sub_floor_inv_mul_lt hm0).le | exact hm0.le

private lemma greedyVec_sum_eq_one (m : ℝ) {N : ℕ}
    (hN : Nat.floor (1 / m) + 1 ≤ N ∨
      (Nat.floor (1 / m) ≤ N ∧ (Nat.floor (1 / m) : ℝ) * m = 1)) :
    ∑ i : Fin N, greedyVec m N i = 1 := by
  simpa using sum_greedyVec_fn m hN id rfl

private lemma finRenyiEntropy_greedyVec {β m : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : Nat.floor (1 / m) + 1 ≤ N ∨
      (Nat.floor (1 / m) ≤ N ∧ (Nat.floor (1 / m) : ℝ) * m = 1)) :
    finRenyiEntropy β (greedyVec m N) = greedyEntropyVal β m := by
  by_cases h1 : β = 1
  · subst h1
    rw [finRenyiEntropy_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      greedyEntropyVal_one_order]
    dsimp only; rw [sum_greedyVec_fn m hN (fun t ↦ -t * Real.log t) (by simp)]; ring
  · rw [finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      greedyEntropyVal_ne_one h1]
    dsimp only; rw [sum_greedyVec_fn m hN (fun t ↦ t ^ β) (Real.zero_rpow hβ.ne')]

private lemma perm_of_finset_card_eq {N n : ℕ} (S : Finset (Fin N)) (hS : S.card = n) :
    ∃ τ : Equiv.Perm (Fin N), ∀ i : Fin N, (τ i).val < n ↔ i ∈ S := by
  classical
  let T : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.val < n)
  have hT : T.card = n := finset_card_lt_eq (hS ▸ by simpa using S.card_le_univ)
  let e1 : S ≃ T := (S.equivFinOfCardEq hS).trans (T.equivFinOfCardEq hT).symm
  let e2 : (Sᶜ : Finset (Fin N)) ≃ (Tᶜ : Finset (Fin N)) :=
    (Sᶜ.equivFinOfCardEq (by rw [Finset.card_compl, Fintype.card_fin, hS])).trans
      (Tᶜ.equivFinOfCardEq (by rw [Finset.card_compl, Fintype.card_fin, hT])).symm
  let eC : {i : Fin N // i ∉ S} ≃ {i : Fin N // i ∉ T} :=
    ⟨fun x ↦ ⟨(e2 ⟨x.1, Finset.mem_compl.mpr x.2⟩).1,
        Finset.mem_compl.mp (e2 ⟨x.1, Finset.mem_compl.mpr x.2⟩).2⟩,
     fun y ↦ ⟨(e2.symm ⟨y.1, Finset.mem_compl.mpr y.2⟩).1,
        Finset.mem_compl.mp (e2.symm ⟨y.1, Finset.mem_compl.mpr y.2⟩).2⟩,
     fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩
  let τ : Equiv.Perm (Fin N) := (Equiv.Set.sumCompl (S : Set (Fin N))).symm.trans
    ((e1.sumCongr eC).trans (Equiv.Set.sumCompl (T : Set (Fin N))))
  refine ⟨τ, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · simpa [T, hi] using (by
      simp only [τ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi,
        Equiv.sumCongr_apply, Sum.map_inl]; exact (e1 ⟨i, hi⟩).2 : τ i ∈ T)
  · simpa [T, hi] using (by
      simp only [τ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi,
        Equiv.sumCongr_apply, Sum.map_inr]; exact (eC ⟨i, hi⟩).2 : τ i ∉ T)

private lemma robinHood_step_ordered {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    {m : ℝ} {N : ℕ} (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwm : ∀ i, w i ≤ m) {a b : Fin N} (hab : a ≠ b) (hwa0 : 0 < w a) (hwam : w a < m)
    (hwb0 : 0 < w b) (hwbm : w b < m) (hba : w b ≤ w a) :
    ∃ w' : Fin N → ℝ, (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧ (∀ i, w' i ≤ m) ∧
      ∑ i, f (w' i) < ∑ i, f (w i) ∧
      (Finset.univ.filter (fun i : Fin N ↦ 0 < w' i ∧ w' i < m)).card <
        (Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)).card := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)
  let δ : ℝ := min (m - w a) (w b)
  have hδ0 : 0 < δ := lt_min (sub_pos.mpr hwam) hwb0
  have hδ1 : δ ≤ m - w a := min_le_left _ _; have hδ2 : δ ≤ w b := min_le_right _ _
  let w' : Fin N → ℝ := fun i ↦ if i = a then w a + δ else if i = b then w b - δ else w i
  refine ⟨w', fun i ↦ by dsimp only [w']; split_ifs <;> first | linarith | exact hw0 i, ?_,
    fun i ↦ by dsimp only [w']; split_ifs <;> first | linarith | exact hwm i, ?_, ?_⟩
  · have hpt : ∀ i, w' i = w i + (if i = a then δ else 0) - (if i = b then δ else 0) := fun i ↦ by
      dsimp only [w']; split_ifs with h1 h2 <;> simp_all
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h trivial)), hw1]; ring
  · have hpt : ∀ i, f (w' i) - f (w i) = (if i = a then f (w a + δ) - f (w a) else 0) +
        (if i = b then f (w b - δ) - f (w b) else 0) := fun i ↦ by
      dsimp only [w']; split_ifs with h1 h2 <;> simp_all
    rw [← sub_lt_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ ↦ hpt i),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    linarith [robinHood_strict_lt hf hba hδ0 (sub_nonneg.mpr hδ2)]
  · have hsub : Finset.univ.filter (fun i : Fin N ↦ 0 < w' i ∧ w' i < m) ⊆ U := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
      dsimp only [w'] at hi; split_ifs at hi with hia hib
      · subst hia; exact ⟨hwa0, by linarith⟩
      · subst hib; exact ⟨by linarith, by linarith⟩
      · exact hi.2
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ?_)
    rcases min_cases (m - w a) (w b) with ⟨hδeq, _⟩ | ⟨hδeq, _⟩
    · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hwa0, hwam⟩, fun ha' ↦
        lt_irrefl m (show w' a = m by
          dsimp only [w', δ]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hδeq]; ring
        ▸ (Finset.mem_filter.mp ha').2.2)⟩
    · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hwb0, hwbm⟩, fun hb' ↦
        lt_irrefl 0 (show w' b = 0 by
          dsimp only [w', δ]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab.symm h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hδeq, sub_self]
        ▸ (Finset.mem_filter.mp hb').2.1)⟩

private lemma finVec_majorization_base {f : ℝ → ℝ} (hf0 : f 0 = 0) {m : ℝ} (hm0 : 0 < m)
    {N : ℕ} (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwm : ∀ i, w i ≤ m)
    (hk1 : (Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)).card ≤ 1) :
    (Nat.floor (1 / m) : ℝ) * f m + f (1 - (Nat.floor (1 / m) : ℝ) * m) ≤ ∑ i, f (w i) ∧
      ∃ σ : Equiv.Perm (Fin N), ∀ i, w (σ i) = greedyVec m N i := by
  classical
  set n : ℕ := Nat.floor (1 / m)
  let U : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ w i = m)
  have htrich : ∀ i : Fin N, i ∈ S ∨ i ∈ U ∨ w i = 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hw0 i) with hi0 | hi0
    · exact Or.inr (Or.inr hi0.symm)
    · rcases eq_or_lt_of_le (hwm i) with him | him
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, him⟩))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with hk0 | hk1'
  · have hcases : ∀ i : Fin N, w i = if i ∈ S then m else 0 := fun i ↦ by
      rcases htrich i with hiS | hiU | hi0
      · simp [hiS, (Finset.mem_filter.mp hiS).2]
      · have hU0 : U = ∅ := Finset.card_eq_zero.mp hk0
        rw [hU0] at hiU; exact absurd hiU (Finset.notMem_empty i)
      · simp [show i ∉ S from fun h ↦ by linarith [(Finset.mem_filter.mp h).2], hi0]
    have hS_mul : (S.card : ℝ) * m = 1 := by
      simpa [hcases, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul] using hw1
    have hS_eq : S.card = n := by
      rw [← Nat.floor_natCast (R := ℝ) S.card, ← (eq_div_of_mul_eq hm0.ne' hS_mul).symm]
    have hrem0 : 1 - (n : ℝ) * m = 0 := by rw [hS_eq] at hS_mul; linarith
    obtain ⟨τ, hτ⟩ := perm_of_finset_card_eq S hS_eq
    refine ⟨le_of_eq (by
      simp_rw [show ∀ i : Fin N, f (w i) = if i ∈ S then f m else 0 from
          fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, hcases i, hf0],
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hS_eq, hrem0, hf0, add_zero]), τ.symm, fun i ↦ ?_⟩
    have hiff : i.val < n ↔ τ.symm i ∈ S := by simpa using hτ (τ.symm i)
    rw [greedyVec_def]; by_cases hi : i.val < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)),
        hcases (τ.symm i), ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mp hi)))]
    · have hnmem : τ.symm i ∉ S := fun h ↦ hi (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
        hcases (τ.symm i), ite_eq_right_iff.mpr (fun h ↦ False.elim (hnmem h))]
      by_cases hin : i.val = n
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hin)), hrem0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hin h))]
  · obtain ⟨j, hjU⟩ := Finset.card_eq_one.mp hk1'
    have hjprops := (Finset.mem_filter.mp (hjU ▸ Finset.mem_singleton_self j)).2
    have hjS : j ∉ S := fun h ↦ by linarith [(Finset.mem_filter.mp h).2, hjprops.2]
    have hother : ∀ i : Fin N, i ≠ j → w i = if i ∈ S then m else 0 := fun i hij ↦ by
      rcases htrich i with hiS | hiU | hi0
      · simp [hiS, (Finset.mem_filter.mp hiS).2]
      · exact absurd (Finset.mem_singleton.mp (hjU ▸ hiU)) hij
      · simp [show i ∉ S from fun h ↦ by linarith [(Finset.mem_filter.mp h).2], hi0]
    have hw_sum : ∑ i : Fin N, w i = (S.card : ℝ) * m + w j := by
      rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j), add_comm,
        Finset.sum_congr rfl (fun i hi ↦ hother i (Finset.mem_erase.mp hi).1),
        Finset.sum_ite_mem, Finset.erase_inter, Finset.univ_inter,
        Finset.erase_eq_of_notMem hjS, Finset.sum_const, nsmul_eq_mul]
    have hS_eq : S.card = n := ((Nat.floor_eq_iff (div_nonneg zero_le_one hm0.le)).mpr
      ⟨(le_div_iff₀ hm0).mpr (by linarith [hjprops.1]),
       (div_lt_iff₀ hm0).mpr (by linarith [hjprops.2])⟩).symm
    have hwj_eq : w j = 1 - (n : ℝ) * m := by rw [hS_eq] at hw_sum; linarith
    have hf_eq : ∑ i : Fin N, f (w i) = (n : ℝ) * f m + f (1 - (n : ℝ) * m) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f (w i)) (Finset.mem_univ j), add_comm]
      congr 1
      · trans ∑ i ∈ Finset.univ.erase j, if i ∈ S then f m else 0
        · exact Finset.sum_congr rfl fun i hi ↦ by
            by_cases hiS : i ∈ S <;> simp [hiS, hother i (Finset.mem_erase.mp hi).1, hf0]
        · rw [Finset.sum_ite_mem, Finset.erase_inter, Finset.univ_inter,
            Finset.erase_eq_of_notMem hjS, Finset.sum_const, nsmul_eq_mul, hS_eq]
      · rw [hwj_eq]
    obtain ⟨τ, hτ⟩ := perm_of_finset_card_eq S hS_eq
    have hn_le_τj : n ≤ (τ j).val := by by_contra! hlt; exact hjS ((hτ j).mp hlt)
    let idxN : Fin N := ⟨n, hn_le_τj.trans_lt (τ j).isLt⟩
    let τ' : Equiv.Perm (Fin N) := τ.trans (Equiv.swap (τ j) idxN)
    refine ⟨hf_eq.ge, τ'.symm, fun i ↦ ?_⟩
    have hτ'j : τ' j = idxN := by simp [τ']
    have hτ'S : ∀ x, (τ' x).val < n ↔ x ∈ S := fun x ↦ by
      dsimp only [τ', Equiv.trans_apply]; by_cases hx1 : τ x = τ j
      · obtain ⟨rfl⟩ := τ.injective hx1; simp [Equiv.swap_apply_left, idxN, hjS]
      · by_cases hx2 : τ x = idxN
        · have hxS : x ∉ S := fun h ↦ by
            have hlt := (hτ x).mpr h; rw [hx2] at hlt; exact Nat.lt_irrefl n hlt
          rw [hx2, Equiv.swap_apply_right]
          exact ⟨fun h ↦ False.elim (not_lt.mpr hn_le_τj h), fun h ↦ False.elim (hxS h)⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact hτ x
    rw [greedyVec_def]; by_cases hi : i.val < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)),
        (Finset.mem_filter.mp ((hτ'S (τ'.symm i)).mp (by simpa using hi))).2]
    · have hnmem : τ'.symm i ∉ S := fun h ↦ hi (by simpa using (hτ'S (τ'.symm i)).mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]
      by_cases hin : i.val = n
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hin)),
          show τ'.symm i = j from τ'.injective (by simpa [hτ'j] using Fin.ext hin), hwj_eq]
      · have hne_j : τ'.symm i ≠ j := fun h ↦
          hin (congrArg Fin.val (by simpa [hτ'j] using congrArg τ' h : i = idxN))
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hin h)),
          hother (τ'.symm i) hne_j, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnmem h))]

private lemma finVec_majorization_core {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) {m : ℝ} (hm0 : 0 < m) :
    ∀ (k : ℕ) {N : ℕ} (w : Fin N → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, w i ≤ m) →
      (Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)).card = k →
      (Nat.floor (1 / m) : ℝ) * f m + f (1 - (Nat.floor (1 / m) : ℝ) * m) ≤ ∑ i, f (w i) ∧
      (2 ≤ k →
        (Nat.floor (1 / m) : ℝ) * f m + f (1 - (Nat.floor (1 / m) : ℝ) * m) < ∑ i, f (w i)) ∧
      (k ≤ 1 → ∃ σ : Equiv.Perm (Fin N), ∀ i, w (σ i) = greedyVec m N i) := by
  classical
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro N w hw0 hw1 hwm hk
    let U : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)
    change U.card = k at hk
    by_cases hk2 : 2 ≤ k
    · obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp (hk ▸ hk2)
      rw [Finset.mem_filter] at haU hbU
      obtain ⟨w', hw'0, hw'1, hw'm, hf_lt, hcard_lt⟩ := (le_total (w b) (w a)).elim
        (robinHood_step_ordered hf w hw0 hw1 hwm hab haU.2.1 haU.2.2 hbU.2.1 hbU.2.2)
        (robinHood_step_ordered hf w hw0 hw1 hwm hab.symm hbU.2.1 hbU.2.2 haU.2.1 haU.2.2)
      obtain ⟨hle', _, _⟩ := ih _ (hk ▸ hcard_lt) w' hw'0 hw'1 hw'm rfl
      exact ⟨hle'.trans hf_lt.le, fun _ ↦ hle'.trans_lt hf_lt, fun hk1 ↦ absurd hk2 (by omega)⟩
    · obtain ⟨hle, hperm⟩ := finVec_majorization_base hf0 hm0 w hw0 hw1 hwm (hk ▸ by omega)
      exact ⟨hle, fun h2 ↦ absurd h2 (by omega), fun _ ↦ hperm⟩

private lemma finVec_length_cond {m : ℝ} (hm0 : 0 < m) {N : ℕ} (w : Fin N → ℝ)
    (hw1 : ∑ i, w i = 1) (hwm : ∀ i, w i ≤ m) :
    Nat.floor (1 / m) + 1 ≤ N ∨
      (Nat.floor (1 / m) ≤ N ∧ (Nat.floor (1 / m) : ℝ) * m = 1) := by
  set n : ℕ := Nat.floor (1 / m)
  have hNm : 1 ≤ (N : ℝ) * m := by
    calc (1 : ℝ) = ∑ i : Fin N, w i := hw1.symm
      _ ≤ ∑ _i : Fin N, m := Finset.sum_le_sum fun i _ ↦ hwm i
      _ = (N : ℝ) * m := by simp
  have hnN : n ≤ N := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (div_nonneg zero_le_one hm0.le)).trans ((div_le_iff₀ hm0).mpr hNm)
  rcases eq_or_lt_of_le hnN with rfl | hlt
  · exact Or.inr ⟨le_rfl, le_antisymm (floor_inv_mul_le hm0) hNm⟩
  · exact Or.inl hlt

private lemma sum_kernel_greedyVec {β m : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : Nat.floor (1 / m) + 1 ≤ N ∨
      (Nat.floor (1 / m) ≤ N ∧ (Nat.floor (1 / m) : ℝ) * m = 1)) :
    ∑ i : Fin N, entropyKernel β (greedyVec m N i) =
      (Nat.floor (1 / m) : ℝ) * entropyKernel β m +
        entropyKernel β (1 - (Nat.floor (1 / m) : ℝ) * m) :=
  sum_greedyVec_fn m hN (entropyKernel β) (entropyKernel_zero hβ)

/-- Finite-vector majorization inequality: among all probability vectors $w : \mathrm{Fin}\, N \to
\mathbb{R}$ with $\max_i w_i \le m$, the greedy profile minimizes Rényi entropy $H_\beta(w)$ for
every order $\beta > 0$. -/
theorem greedyEntropyVal_le_finRenyiEntropy {β m : ℝ} (hβ : 0 < β) (hm0 : 0 < m) (_hm1 : m ≤ 1)
    {N : ℕ} (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwm : ∀ i, w i ≤ m) :
    greedyEntropyVal β m ≤ finRenyiEntropy β w := by
  have hN := finVec_length_cond hm0 w hw1 hwm
  have hcore := (finVec_majorization_core (strictConcaveOn_entropyKernel hβ)
    (entropyKernel_zero hβ) hm0 _ w hw0 hw1 hwm rfl).1
  rw [← finRenyiEntropy_greedyVec hβ hN]
  exact finRenyiEntropy_le_of_sum_kernel_le hβ (greedyVec_nonneg hm0 N)
    (greedyVec_sum_eq_one m hN) hw0 hw1 (sum_kernel_greedyVec hβ hN ▸ hcore)

/-- Strict finite-vector majorization inequality: if a probability vector
$w : \mathrm{Fin}\, N \to \mathbb{R}$ with $\max_i w_i \le m$ is not a coordinate permutation of
the greedy profile $v_m$, then $H_\beta(v_m) < H_\beta(w)$ strictly for every $\beta > 0$. -/
theorem greedyEntropyVal_lt_finRenyiEntropy_of_not_perm {β m : ℝ} (hβ : 0 < β)
    (hm0 : 0 < m) (_hm1 : m ≤ 1) {N : ℕ} (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hwm : ∀ i, w i ≤ m)
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin N), ∀ i, w (σ i) = greedyVec m N i) :
    greedyEntropyVal β m < finRenyiEntropy β w := by
  have hN := finVec_length_cond hm0 w hw1 hwm
  have hcore := finVec_majorization_core (strictConcaveOn_entropyKernel hβ)
    (entropyKernel_zero hβ) hm0 _ w hw0 hw1 hwm rfl
  have hk2 : 2 ≤ (Finset.univ.filter (fun i : Fin N ↦ 0 < w i ∧ w i < m)).card := by
    by_contra! hlt; exact hperm (hcore.2.2 (Nat.lt_succ_iff.mp hlt))
  rw [← finRenyiEntropy_greedyVec hβ hN]
  exact finRenyiEntropy_lt_of_sum_kernel_lt hβ (greedyVec_nonneg hm0 N)
    (greedyVec_sum_eq_one m hN) hw0 hw1 (sum_kernel_greedyVec hβ hN ▸ hcore.2.1 hk2)

/-- Strict antotonicity of $m \mapsto H_\beta(v_m)$ on $(0, 1]$ for every order $\beta > 0$. -/
theorem greedyEntropyVal_strictAntiOn {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (greedyEntropyVal β) (Set.Ioc 0 1) := by
  intro m₁ hm₁ m₂ hm₂ hm
  set N : ℕ := Nat.floor (1 / m₁) + 1
  have hperm : ¬ ∃ σ : Equiv.Perm (Fin N), ∀ i, greedyVec m₁ N (σ i) = greedyVec m₂ N i := by
    rintro ⟨σ, hσ⟩
    let i₀ : Fin N := ⟨0, Nat.succ_pos _⟩
    have hi₀ : greedyVec m₂ N i₀ = m₂ := by
      rw [greedyVec_def]; dsimp only [i₀]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (floor_inv_pos hm₂.1 hm₂.2))
    linarith [hσ i₀, greedyVec_le hm₁.1 N (σ i₀)]
  rw [← finRenyiEntropy_greedyVec hβ (m := m₁) (N := N) (Or.inl le_rfl)]
  exact greedyEntropyVal_lt_finRenyiEntropy_of_not_perm hβ hm₂.1 hm₂.2 _
    (greedyVec_nonneg hm₁.1 N) (greedyVec_sum_eq_one m₁ (Or.inl le_rfl))
    (fun i ↦ (greedyVec_le hm₁.1 N i).trans hm.le) hperm

private def truncRem {X : Type*} (p : PMF X) (S : Finset X) : ℝ≥0∞ :=
  ∑' y : ↥(S : Set X)ᶜ, p y

private lemma truncRem_le_one {X : Type*} (p : PMF X) (S : Finset X) : truncRem p S ≤ 1 :=
  ((sum_add_tsum_compl S p).trans p.tsum_coe) ▸ le_add_self

private lemma truncRem_ne_top {X : Type*} (p : PMF X) (S : Finset X) : truncRem p S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (truncRem_le_one p S)

private def truncVec {X : Type*} (p : PMF X) (S : Finset X) : Fin (S.card + 1) → ℝ :=
  Fin.cases (truncRem p S).toReal (fun i ↦ (p (S.equivFin.symm i).1).toReal)

private lemma truncVec_nonneg {X : Type*} (p : PMF X) (S : Finset X) (i : Fin (S.card + 1)) :
    0 ≤ truncVec p S i := by
  induction i using Fin.cases <;> exact ENNReal.toReal_nonneg

private lemma sum_truncVec_fn {X : Type*} (p : PMF X) (S : Finset X) (g : ℝ → ℝ) :
    ∑ i : Fin (S.card + 1), g (truncVec p S i) =
      g (truncRem p S).toReal + ∑ x ∈ S, g (p x).toReal := by
  rw [Fin.sum_univ_succ]; congr 1
  exact (Fintype.sum_equiv S.equivFin.symm _ (fun x ↦ g (p x.1).toReal) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort S fun x ↦ g (p x).toReal)

private lemma truncVec_sum_eq_one {X : Type*} (p : PMF X) (S : Finset X) :
    ∑ i : Fin (S.card + 1), truncVec p S i = 1 := by
  have hid := sum_truncVec_fn p S id
  have hsum : ∑ x ∈ S, p x + truncRem p S = 1 := (sum_add_tsum_compl S p).trans p.tsum_coe
  have hc := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add))
      (truncRem_ne_top p S), ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x),
    ENNReal.toReal_one] at hc
  dsimp only [id_eq] at hid; linarith

private lemma shannon_tail_le {X : Type*} (p : PMF X) (S : Finset X) :
    ENNReal.ofReal (-(truncRem p S).toReal * Real.log (truncRem p S).toReal) ≤
      ∑' y : ↥(S : Set X)ᶜ, ENNReal.ofReal (-(p y.1).toReal * Real.log (p y.1).toReal) := by
  set R : ℝ≥0∞ := truncRem p S; set r : ℝ := R.toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := R)) with hr0 | hr_pos
  · change ENNReal.ofReal (-R.toReal * Real.log R.toReal) ≤ _; rw [← hr0]; simp
  · have hpt : ∀ y : ↥(S : Set X)ᶜ, p y.1 * ENNReal.ofReal (-Real.log r) ≤
        ENNReal.ofReal (-(p y.1).toReal * Real.log (p y.1).toReal) := fun y ↦ by
      by_cases hy0 : p y.1 = 0
      · simp [hy0]
      · have hy_pos : 0 < (p y.1).toReal := ENNReal.toReal_pos hy0 (p.apply_ne_top y.1)
        have hy_le : (p y.1).toReal ≤ r :=
          ENNReal.toReal_mono (truncRem_ne_top p S) (le_tsum (fun z : ↥(S : Set X)ᶜ ↦ p z.1) y)
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal (p.apply_ne_top y.1),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.log_le_log hy_pos hy_le])
    calc ENNReal.ofReal (-r * Real.log r) = ENNReal.ofReal (r * (-Real.log r)) := by ring_nf
      _ = R * ENNReal.ofReal (-Real.log r) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (truncRem_ne_top p S)]
      _ = ∑' y : ↥(S : Set X)ᶜ, p y.1 * ENNReal.ofReal (-Real.log r) :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' y : ↥(S : Set X)ᶜ, ENNReal.ofReal (-(p y.1).toReal * Real.log (p y.1).toReal) :=
          tsum_le_tsum hpt

private lemma rpow_div_mul_rpow {a R : ℝ≥0∞} {β : ℝ} (hβ0 : 0 < β) (hR0 : R ≠ 0) (hR_top : R ≠ ∞) :
    (a / R) ^ β * R ^ β = a ^ β := by
  rw [ENNReal.div_rpow_of_nonneg _ _ hβ0.le,
    ENNReal.div_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hR0) hR_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hβ0.le hR_top)]

private lemma rpow_tail_le_of_le_one {X : Type*} (p : PMF X) (S : Finset X) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (truncRem p S) ^ β ≤ ∑' y : ↥(S : Set X)ᶜ, p y.1 ^ β := by
  let R : ℝ≥0∞ := truncRem p S; by_cases hR0 : R = 0
  · simp [show truncRem p S = 0 from hR0, ENNReal.zero_rpow_of_pos hβ0]
  · have hR_top : R ≠ ∞ := truncRem_ne_top p S
    calc R ^ β = (R * R⁻¹) * R ^ β := by rw [ENNReal.mul_inv_cancel hR0 hR_top, one_mul]
      _ = ∑' y : ↥(S : Set X)ᶜ, p y.1 * R⁻¹ * R ^ β := by
          change ((∑' y : ↥(S : Set X)ᶜ, p y.1) * R⁻¹) * R ^ β = _
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
      _ ≤ ∑' y : ↥(S : Set X)ᶜ, p y.1 ^ β := tsum_le_tsum fun y ↦ by
          have hy_le : p y.1 ≤ truncRem p S := le_tsum (fun z : ↥(S : Set X)ᶜ ↦ p z.1) y
          have hdiv_le : p y.1 / R ≤ 1 := ENNReal.div_le_of_le_mul (by simpa [R] using hy_le)
          calc p y.1 * R⁻¹ * R ^ β = (p y.1 / R) * R ^ β := by rw [div_eq_mul_inv]
            _ ≤ (p y.1 / R) ^ β * R ^ β := mul_le_mul_of_nonneg_right
                (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hdiv_le hβ1) zero_le
            _ = p y.1 ^ β := rpow_div_mul_rpow hβ0 hR0 hR_top

private lemma rpow_tail_ge_of_one_le {X : Type*} (p : PMF X) (S : Finset X) {β : ℝ}
    (hβ1 : 1 ≤ β) : ∑' y : ↥(S : Set X)ᶜ, p y.1 ^ β ≤ (truncRem p S) ^ β := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1; let R : ℝ≥0∞ := truncRem p S
  by_cases hR0 : R = 0
  · have hzero : ∀ y : ↥(S : Set X)ᶜ, p y.1 ^ β = 0 := fun y ↦ by
      have hy_le : p y.1 ≤ truncRem p S := le_tsum (fun z : ↥(S : Set X)ᶜ ↦ p z.1) y
      have hy0 : p y.1 = 0 := le_antisymm (hy_le.trans_eq hR0) zero_le
      simp [hy0, ENNReal.zero_rpow_of_pos hβ0]
    simp [hzero, show truncRem p S = 0 from hR0, ENNReal.zero_rpow_of_pos hβ0]
  · have hR_top : R ≠ ∞ := truncRem_ne_top p S
    calc ∑' y : ↥(S : Set X)ᶜ, p y.1 ^ β ≤ ∑' y : ↥(S : Set X)ᶜ, p y.1 * R⁻¹ * R ^ β :=
        tsum_le_tsum fun y ↦ by
          have hy_le : p y.1 ≤ truncRem p S := le_tsum (fun z : ↥(S : Set X)ᶜ ↦ p z.1) y
          have hdiv_le : p y.1 / R ≤ 1 := ENNReal.div_le_of_le_mul (by simpa [R] using hy_le)
          calc p y.1 ^ β = (p y.1 / R) ^ β * R ^ β := (rpow_div_mul_rpow hβ0 hR0 hR_top).symm
            _ ≤ (p y.1 / R) * R ^ β := mul_le_mul_of_nonneg_right
                (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hdiv_le hβ1) zero_le
            _ = p y.1 * R⁻¹ * R ^ β := by rw [div_eq_mul_inv]
      _ = (R * R⁻¹) * R ^ β := by
          change _ = ((∑' y : ↥(S : Set X)ᶜ, p y.1) * R⁻¹) * R ^ β
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
      _ = R ^ β := by rw [ENNReal.mul_inv_cancel hR0 hR_top, one_mul]

private lemma truncVec_entropy_le {X : Type*} (p : PMF X) (S : Finset X) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (finRenyiEntropy β (truncVec p S)) ≤
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p := by
  by_cases h1 : β = 1
  · subst h1
    rw [ENNReal.ofReal_one, InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfShannonEntropy_def, finRenyiEntropy_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hnn : ∀ {a : ℝ≥0∞}, a ≤ 1 → 0 ≤ -a.toReal * Real.log a.toReal := fun ha ↦
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top ha))
    rw [show ∑ i : Fin (S.card + 1), -(truncVec p S i) * Real.log (truncVec p S i) =
        -(truncRem p S).toReal * Real.log (truncRem p S).toReal +
          ∑ x ∈ S, -(p x).toReal * Real.log (p x).toReal by
        simpa [neg_mul] using sum_truncVec_fn p S (fun t ↦ -t * Real.log t),
      ENNReal.ofReal_add (hnn (truncRem_le_one p S))
        (Finset.sum_nonneg fun x _ ↦ hnn (p.coe_le_one x)),
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn (p.coe_le_one x)), add_comm,
      ← sum_add_tsum_compl S (fun x ↦ ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal))]
    gcongr; exact shannon_tail_le p S
  · have h0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
    have h1' : ENNReal.ofReal β ≠ 1 := fun h ↦
      h1 (by simpa [hβ.le] using congrArg ENNReal.toReal h)
    rw [InformationTheory.pmfRenyiEntropy_of_ne h0 h1' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ.le, finRenyiEntropy_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    set T : ℝ := ∑ i : Fin (S.card + 1), truncVec p S i ^ β
    have hT_pos : 0 < T := finVec_sum_rpow_pos (truncVec_nonneg p S) (truncVec_sum_eq_one p S)
    have hT_ofReal : ENNReal.ofReal T = ∑ x ∈ S, p x ^ β + (truncRem p S) ^ β := by
      have hS_eq : ENNReal.ofReal (∑ x ∈ S, (p x).toReal ^ β) = ∑ x ∈ S, p x ^ β := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
            ENNReal.ofReal_toReal (p.apply_ne_top x)]
      dsimp only [T]
      rw [sum_truncVec_fn p S (fun t ↦ t ^ β),
        ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
        ENNReal.ofReal_toReal (truncRem_ne_top p S), hS_eq, add_comm]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hle_tsum : ENNReal.ofReal T ≤ ∑' x : X, p x ^ β :=
        hT_ofReal ▸ (sum_add_tsum_compl S (fun x ↦ p x ^ β)).symm ▸
          add_le_add_right (rpow_tail_le_of_le_one p S hβ hlt.le) _
      have hmul := mul_le_mul_of_nonneg_left
        (by simpa [ENNReal.log_ofReal_of_pos hT_pos] using ENNReal.log_monotone hle_tsum)
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)))
      rw [← EReal.coe_mul] at hmul; exact EReal.toENNReal_le_toENNReal hmul
    · have htsum_le : ∑' x : X, p x ^ β ≤ ENNReal.ofReal T :=
        hT_ofReal ▸ (sum_add_tsum_compl S (fun x ↦ p x ^ β)).symm ▸
          add_le_add_right (rpow_tail_ge_of_one_le p S hgt.le) _
      have htsum_pos : 0 < ∑' x : X, p x ^ β := by
        obtain ⟨a, ha⟩ := p.support_nonempty
        exact (ENNReal.rpow_pos ((p.apply_pos_iff a).mpr ha) (p.apply_ne_top a)).trans_le
          (le_tsum (fun x ↦ p x ^ β) a)
      have htsum_top : ∑' x : X, p x ^ β ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
      have hlog := Real.log_le_log (ENNReal.toReal_pos htsum_pos.ne' htsum_top)
        (ENNReal.toReal_le_of_le_ofReal hT_pos.le htsum_le)
      rw [ENNReal.log_pos_real htsum_pos.ne' htsum_top, ← EReal.coe_mul, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr (sub_nonpos.mpr hgt.le)))

private lemma exists_finset_truncRem_le {X : Type*} (p : PMF X) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m ≤ 1) : ∃ S : Finset X, (truncRem p S).toReal ≤ m := by
  rcases eq_or_lt_of_le hm1 with rfl | _
  · exact ⟨∅, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using truncRem_le_one p ∅)⟩
  · have hsup : 1 - ENNReal.ofReal m < ⨆ S : Finset X, ∑ x ∈ S, p x := by
      rw [← tsum_eq_iSup_sum, p.tsum_coe]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hm0).ne'
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp hsup
    refine ⟨S, ENNReal.toReal_le_of_le_ofReal hm0.le ?_⟩
    have hsum : ∑ x ∈ S, p x + truncRem p S = 1 := (sum_add_tsum_compl S p).trans p.tsum_coe
    exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top
      (hsum ▸ le_self_add))).mp (hsum.symm ▸ tsub_le_iff_right.mp hS.le)

/-- Global majorization lower bound: for any type $X$, any discrete distribution
$p : \mathrm{PMF}\, X$ with $\sup_x p(x) \le m \in (0, 1]$, and any order $\beta > 0$,
$$H_\beta(v_m) \le H_\beta(p).$$ -/
theorem greedyEntropyVal_le_of_forall_le {X : Type*} (p : PMF X) {β m : ℝ}
    (hβ : 0 < β) (hm0 : 0 < m) (hm1 : m ≤ 1) (hp : ∀ x : X, (p x).toReal ≤ m) :
    ENNReal.ofReal (greedyEntropyVal β m) ≤
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p := by
  obtain ⟨S, hS⟩ := exists_finset_truncRem_le p hm0 hm1
  exact (ENNReal.ofReal_le_ofReal (greedyEntropyVal_le_finRenyiEntropy hβ hm0 hm1 (truncVec p S)
    (truncVec_nonneg p S) (truncVec_sum_eq_one p S) fun i ↦ by
      induction i using Fin.cases with | zero => exact hS | succ i => exact hp _)).trans
    (truncVec_entropy_le p S hβ)

private lemma pmfRenyiEntropy_map_of_injective {α γ : Type*} {s : Finset α} (hs : ∀ a, a ∈ s)
    {f : α → γ} (hf : Function.Injective f) (q : PMF α) {β : ℝ} (hβ : 0 < β) :
    InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) (q.map f) =
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) q := by
  classical
  have happly : ∀ i : α, (q.map f) (f i) = q i := fun i ↦ by
    rw [PMF.map_apply]
    exact (tsum_eq_single i (f := fun j ↦ if f i = f j then q j else 0) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hj (hf h.symm))).trans
      (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl))
  have hsupp : ∀ y ∉ s.image f, (q.map f) y = 0 := fun y hy ↦ by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    exact fun i ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hy (Finset.mem_image.mpr ⟨i, hs i, h.symm⟩))
  by_cases h1 : β = 1
  · subst h1
    rw [ENNReal.ofReal_one, InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfShannonEntropy_def,
      InformationTheory.pmfShannonEntropy_def, tsum_eq_sum (fun y hy ↦ by simp [hsupp y hy]),
      Finset.sum_image (fun a _ b _ h ↦ hf h), tsum_eq_sum (fun i hi ↦ False.elim (hi (hs i)))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [happly i]
  · have h0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
    have h1' : ENNReal.ofReal β ≠ 1 := fun h ↦
      h1 (by simpa [hβ.le] using congrArg ENNReal.toReal h)
    rw [InformationTheory.pmfRenyiEntropy_of_ne h0 h1' ENNReal.ofReal_ne_top,
      InformationTheory.pmfRenyiEntropy_of_ne h0 h1' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ.le,
      tsum_eq_sum (fun y hy ↦ by simp [hsupp y hy, ENNReal.zero_rpow_of_pos hβ]),
      Finset.sum_image (f := fun y ↦ (q.map f) y ^ β) (fun a _ b _ h ↦ hf h),
      tsum_eq_sum (fun i hi ↦ False.elim (hi (hs i))),
      Finset.sum_congr rfl fun i _ ↦ by rw [happly i]]

private lemma pmf_ofFintype_renyiEntropy {N : ℕ} (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {β : ℝ} (hβ : 0 < β) :
    InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β)
      (PMF.ofFintype (fun i : Fin N ↦ ENNReal.ofReal (w i))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i), hw1, ENNReal.ofReal_one])) =
      ENNReal.ofReal (finRenyiEntropy β w) := by
  let q : PMF (Fin N) := PMF.ofFintype (fun i : Fin N ↦ ENNReal.ofReal (w i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i), hw1, ENNReal.ofReal_one])
  have htoReal : ∀ i, (q i).toReal = w i := fun i ↦ ENNReal.toReal_ofReal (hw0 i)
  by_cases h1 : β = 1
  · subst h1
    rw [show InformationTheory.pmfRenyiEntropy (ENNReal.ofReal 1) q =
        InformationTheory.pmfRenyiEntropy 1 q from congrArg (fun x ↦
        InformationTheory.pmfRenyiEntropy x q) ENNReal.ofReal_one,
      InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfShannonEntropy_fintype,
      finRenyiEntropy_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    simp only [htoReal, neg_mul]
  · change InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) q =
      ENNReal.ofReal (finRenyiEntropy β w)
    rw [InformationTheory.pmfRenyiEntropy_fintype (ENNReal.ofReal_pos.mpr hβ).ne'
        (fun h ↦ h1 (by simpa [hβ.le] using congrArg ENNReal.toReal h)) ENNReal.ofReal_ne_top,
      finRenyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    simp only [htoReal, ENNReal.toReal_ofReal hβ.le]

private lemma exists_support_equiv_greedy {X : Type*} (p : PMF X) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hfin : p.support.Finite) (σ : Equiv.Perm (Fin hfin.toFinset.card))
    (hσ : ∀ i, (p (hfin.toFinset.equivFin.symm (σ i)).1).toReal =
      greedyVec m hfin.toFinset.card i)
    {M : ℕ} (hcard : hfin.toFinset.card = M)
    (hsupp : (greedyMaxAtomPMF m hm0 hm1).support = Finset.range M) :
    ∃ e : p.support ≃ (greedyMaxAtomPMF m hm0 hm1).support,
      ∀ x : p.support, p x.1 = greedyMaxAtomPMF m hm0 hm1 (e x).1 := by
  refine ⟨⟨fun x ↦ ⟨(finCongr hcard (σ.symm (hfin.toFinset.equivFin
        ⟨x.1, hfin.mem_toFinset.mpr x.2⟩))).val,
        hsupp ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr (finCongr hcard _).isLt)⟩,
     fun k ↦ ⟨(hfin.toFinset.equivFin.symm (σ ((finCongr hcard).symm
        ⟨k.1, Finset.mem_range.mp (Finset.mem_coe.mp (hsupp ▸ k.2))⟩))).1,
        hfin.mem_toFinset.mp (hfin.toFinset.equivFin.symm _).2⟩,
     fun x ↦ by ext; simp, fun k ↦ by ext; simp⟩, fun x ↦ ?_⟩
  let i : Fin hfin.toFinset.card := σ.symm (hfin.toFinset.equivFin ⟨x.1, hfin.mem_toFinset.mpr x.2⟩)
  rw [show x.1 = (hfin.toFinset.equivFin.symm (σ i)).1 by simp [i],
    ← ENNReal.ofReal_toReal (p.apply_ne_top _), hσ i, greedyVec_def]
  change _ = greedyMaxAtomPMF m hm0 hm1 i.val
  rcases lt_trichotomy i.val (Nat.floor (1 / m)) with hlt | heq | hgt
  · rw [greedyMaxAtomPMF_apply_lt hm0 hm1 hlt]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
  · rw [heq, greedyMaxAtomPMF_apply_eq hm0 hm1]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.lt_irrefl _ h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  · rw [greedyMaxAtomPMF_apply_gt hm0 hm1 hgt]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.not_gt h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.ne' h), ENNReal.ofReal_zero]

private lemma finSupport_entropy_eq {X : Type*} (p : PMF X) {β m : ℝ} (hβ : 0 < β)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hp : ∀ x : X, (p x).toReal ≤ m) (hfin : p.support.Finite)
    (heq : ENNReal.ofReal (greedyEntropyVal β m) =
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p) :
    ∃ e : p.support ≃ (greedyMaxAtomPMF m hm0 hm1).support,
      ∀ x : p.support, p x.1 = greedyMaxAtomPMF m hm0 hm1 (e x).1 := by
  classical
  set S : Finset X := hfin.toFinset
  have hR0 : truncRem p S = 0 := (tsum_eq_zero_iff).mpr fun y ↦
    (p.apply_eq_zero_iff y.1).mpr (by simpa [S] using y.2)
  let w : Fin S.card → ℝ := fun i ↦ (p (S.equivFin.symm i).1).toReal
  have hsum_S : ∑ x ∈ S, p x = 1 := by
    have hsp := (sum_add_tsum_compl S p).trans p.tsum_coe
    change ∑ x ∈ S, p x + truncRem p S = 1 at hsp; simpa [hR0] using hsp
  have hw1 : ∑ i, w i = 1 := by
    rw [(Fintype.sum_equiv S.equivFin.symm _ (fun x ↦ (p x.1).toReal) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S fun x ↦ (p x).toReal),
      ← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), hsum_S, ENNReal.toReal_one]
  have hent_w : ENNReal.ofReal (finRenyiEntropy β w) =
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p := by
    have hsum_eq : ∀ g : ℝ → ℝ, ∑ i : Fin S.card, g (w i) = ∑ x ∈ S, g (p x).toReal := fun g ↦
      (Fintype.sum_equiv S.equivFin.symm _ _ fun _ ↦ rfl).trans
        (Finset.sum_coe_sort S fun x ↦ g (p x).toReal)
    have htrunc : finRenyiEntropy β (truncVec p S) = finRenyiEntropy β w := by
      by_cases h1 : β = 1
      · subst h1; simp only [finRenyiEntropy_def, ite_true]
        rw [show ∑ i : Fin (S.card + 1), -truncVec p S i * Real.log (truncVec p S i) =
            -(truncRem p S).toReal * Real.log (truncRem p S).toReal +
              ∑ x ∈ S, -(p x).toReal * Real.log (p x).toReal by
            simpa [neg_mul] using sum_truncVec_fn p S (fun t ↦ -t * Real.log t),
          show ∑ i : Fin S.card, -w i * Real.log (w i) =
            ∑ x ∈ S, -(p x).toReal * Real.log (p x).toReal from hsum_eq fun t ↦ -t * Real.log t,
          hR0]; simp
      · simp [finRenyiEntropy_def, h1, hR0, Real.zero_rpow hβ.ne',
          sum_truncVec_fn p S (fun t ↦ t ^ β), hsum_eq (fun t ↦ t ^ β)]
    let q : PMF (Fin S.card) := PMF.ofFintype (fun i : Fin S.card ↦ ENNReal.ofReal (w i))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
        hw1, ENNReal.ofReal_one])
    have hp_eq : p = q.map (fun i ↦ (S.equivFin.symm i).1) := by
      ext x; rw [PMF.map_apply]; by_cases hx : x ∈ S
      · let i₀ : Fin S.card := S.equivFin ⟨x, hx⟩
        rw [(tsum_eq_single i₀ (f := fun i ↦ if x = (S.equivFin.symm i).1 then q i else 0)
            fun i hi ↦ ite_eq_right_iff.mpr fun hxeq ↦ False.elim (hi (S.equivFin.symm.injective
              (by ext; simpa [i₀] using hxeq)).symm)).trans
            (ite_eq_left_iff.mpr fun h ↦ False.elim (h (by simp [i₀])))]
        simp [q, w, i₀, ENNReal.ofReal_toReal (p.apply_ne_top x)]
      · rw [(p.apply_eq_zero_iff x).mpr (by simpa [S] using hx), eq_comm, tsum_eq_zero_iff]
        intro i; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx (h ▸ (S.equivFin.symm i).2))
    refine le_antisymm (htrunc ▸ truncVec_entropy_le p S hβ) ?_
    rw [hp_eq, pmfRenyiEntropy_map_of_injective (s := Finset.univ)
      (f := fun i : Fin S.card ↦ (S.equivFin.symm i).1) Finset.mem_univ
      (Subtype.coe_injective.comp S.equivFin.symm.injective) q hβ]
    exact (pmf_ofFintype_renyiEntropy w (fun _ ↦ ENNReal.toReal_nonneg) hw1 hβ).le
  have hval_eq : finRenyiEntropy β w = greedyEntropyVal β m := (ENNReal.ofReal_eq_ofReal_iff
    ((greedyEntropyVal_nonneg hβ hm0 hm1).trans (greedyEntropyVal_le_finRenyiEntropy hβ hm0 hm1 w
      (fun _ ↦ ENNReal.toReal_nonneg) hw1 fun _ ↦ hp _))
    (greedyEntropyVal_nonneg hβ hm0 hm1)).mp (hent_w.trans heq.symm)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin S.card), ∀ i, w (σ i) = greedyVec m S.card i := by
    by_contra hnp
    exact (greedyEntropyVal_lt_finRenyiEntropy_of_not_perm hβ hm0 hm1 w
      (fun _ ↦ ENNReal.toReal_nonneg) hw1 (fun _ ↦ hp _) hnp).ne' hval_eq
  set n : ℕ := Nat.floor (1 / m)
  have hN := finVec_length_cond hm0 w hw1 fun _ ↦ hp _
  have hw_pos : ∀ i : Fin S.card, 0 < w i := fun i ↦
    ENNReal.toReal_pos ((p.mem_support_iff _).mp (hfin.mem_toFinset.mp (S.equivFin.symm i).2))
      (p.apply_ne_top _)
  rcases eq_or_lt_of_le (floor_inv_mul_le hm0) with heq1 | hlt1
  · exact exists_support_equiv_greedy p hm0 hm1 hfin σ hσ (le_antisymm (by
      by_contra! hn_lt; let i₀ : Fin S.card := ⟨n, hn_lt⟩
      have hpos := hσ i₀ ▸ hw_pos (σ i₀)
      rw [greedyVec_def] at hpos; dsimp only [i₀] at hpos
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.lt_irrefl n h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), heq1, sub_self] at hpos
      exact lt_irrefl 0 hpos) (hN.elim Nat.le_of_succ_le And.left))
      (support_greedyMaxAtomPMF_of_eq hm0 hm1 heq1)
  · exact exists_support_equiv_greedy p hm0 hm1 hfin σ hσ (le_antisymm (by
      by_contra! hn1_lt; let i₀ : Fin S.card := ⟨n + 1, hn1_lt⟩
      have hpos := hσ i₀ ▸ hw_pos (σ i₀)
      rw [greedyVec_def] at hpos; dsimp only [i₀] at hpos
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((Nat.lt_succ_self n).not_gt h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.succ_ne_self n h)] at hpos
      exact lt_irrefl 0 hpos) (hN.elim id fun ⟨_, h⟩ ↦ absurd h hlt1.ne))
      (support_greedyMaxAtomPMF_of_lt hm0 hm1 hlt1)

/-- Strict global majorization lower bound: for any type $X$ and any discrete distribution
$p : \mathrm{PMF}\, X$ with $\sup_x p(x) \le m \in (0, 1]$, if $p$ is not a weight-preserving
rearrangement of $v_m$, then $H_\beta(v_m) < H_\beta(p)$ strictly for every $\beta > 0$. -/
theorem greedyEntropyVal_lt_of_not_rearrangement {X : Type*} (p : PMF X) {β m : ℝ}
    (hβ : 0 < β) (hm0 : 0 < m) (hm1 : m ≤ 1) (hp : ∀ x : X, (p x).toReal ≤ m)
    (hne : ¬ ∃ e : p.support ≃ (greedyMaxAtomPMF m hm0 hm1).support,
      ∀ x : p.support, p x.1 = greedyMaxAtomPMF m hm0 hm1 (e x).1) :
    ENNReal.ofReal (greedyEntropyVal β m) <
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p := by
  classical
  refine lt_of_le_of_ne (greedyEntropyVal_le_of_forall_le p hβ hm0 hm1 hp) ?_
  intro heq; by_cases hfin : p.support.Finite
  · exact hne (finSupport_entropy_eq p hβ hm0 hm1 hp hfin heq)
  · obtain ⟨S₀, hS₀⟩ := exists_finset_truncRem_le p hm0 hm1
    set n : ℕ := Nat.floor (1 / m)
    obtain ⟨T, hT_sub, hT_card⟩ :=
      (Set.Infinite.sdiff hfin S₀.finite_toSet).exists_subset_card_eq (n + 2)
    let S : Finset X := S₀ ∪ T
    have hR_le : (truncRem p S).toReal ≤ m := by
      have hsum₀ : ∑ x ∈ S₀, p x + truncRem p S₀ = 1 := (sum_add_tsum_compl S₀ p).trans p.tsum_coe
      have hsum : ∑ x ∈ S, p x + truncRem p S = 1 := (sum_add_tsum_compl S p).trans p.tsum_coe
      exact (ENNReal.toReal_mono (truncRem_ne_top p S₀) ((ENNReal.add_le_add_iff_left
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum₀ ▸ le_self_add))).mp
        ((add_le_add_left (Finset.sum_le_sum_of_subset Finset.subset_union_left)
          (truncRem p S)).trans_eq (hsum.trans hsum₀.symm)))).trans hS₀
    let T_lt : Finset X := T.filter (fun x ↦ (p x).toReal < m)
    let T_eq : Finset X := T.filter (fun x ↦ (p x).toReal = m)
    have hTeq_le : T_eq.card ≤ n := by
      by_contra! hn_lt; have hn1 : ((n : ℝ) + 1) ≤ T_eq.card := by exact_mod_cast hn_lt
      have hsum_Teq : ∑ x ∈ T_eq, p x = (T_eq.card : ℝ≥0∞) * ENNReal.ofReal m := by
        rw [Finset.sum_congr rfl (fun x hx ↦ by
            rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), (Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hsum_Teq ▸ p.tsum_coe ▸ sum_le_tsum T_eq)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hm0.le,
        ENNReal.toReal_one] at h1
      nlinarith [one_lt_floor_inv_succ_mul hm0]
    have hT_split : T_lt.card + T_eq.card = T.card := by
      rw [show T_eq = T.filter (fun x ↦ ¬ (p x).toReal < m) by
        ext x; simp only [T_eq, Finset.mem_filter, not_lt]
        exact ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, heq.ge⟩, fun ⟨hx, hge⟩ ↦ ⟨hx, le_antisymm (hp x) hge⟩⟩]
      exact Finset.card_filter_add_card_filter_not (fun x ↦ (p x).toReal < m)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ T_lt.card)
    let mkIdx : ∀ x ∈ T_lt, Fin (S.card + 1) := fun x hx ↦
      (S.equivFin ⟨x, Finset.mem_union_right S₀ (Finset.mem_filter.mp hx).1⟩).succ
    have hmemU : ∀ x (hx : x ∈ T_lt), mkIdx x hx ∈ Finset.univ.filter
        (fun i : Fin (S.card + 1) ↦ 0 < truncVec p S i ∧ truncVec p S i < m) := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only [mkIdx, truncVec]; rw [Fin.cases_succ, Equiv.symm_apply_apply]
           exact ENNReal.toReal_pos
             ((p.mem_support_iff x).mp (hT_sub (Finset.mem_filter.mp hx).1).1) (p.apply_ne_top x),
        by dsimp only [mkIdx, truncVec]; rw [Fin.cases_succ, Equiv.symm_apply_apply]
           exact (Finset.mem_filter.mp hx).2⟩
    have hwm_trunc : ∀ i, truncVec p S i ≤ m := fun i ↦ by
      induction i using Fin.cases with | zero => exact hR_le | succ i => exact hp _
    have hN := finVec_length_cond hm0 (truncVec p S) (truncVec_sum_eq_one p S) hwm_trunc
    have hlt_real : greedyEntropyVal β m < finRenyiEntropy β (truncVec p S) := by
      rw [← finRenyiEntropy_greedyVec hβ hN]
      exact finRenyiEntropy_lt_of_sum_kernel_lt hβ (greedyVec_nonneg hm0 _)
        (greedyVec_sum_eq_one m hN) (truncVec_nonneg p S) (truncVec_sum_eq_one p S)
        (sum_kernel_greedyVec hβ hN ▸ (finVec_majorization_core (strictConcaveOn_entropyKernel hβ)
          (entropyKernel_zero hβ) hm0 _ (truncVec p S) (truncVec_nonneg p S)
          (truncVec_sum_eq_one p S) hwm_trunc rfl).2.1 (Finset.one_lt_card.mpr
          ⟨mkIdx a ha, hmemU a ha, mkIdx b hb, hmemU b hb, fun h ↦
            hab (congrArg Subtype.val (S.equivFin.injective (Fin.succ_injective _ h)))⟩))
    exact lt_irrefl _ (((ENNReal.ofReal_lt_ofReal_iff
      ((greedyEntropyVal_nonneg hβ hm0 hm1).trans_lt hlt_real)).mpr hlt_real).trans_le
      (truncVec_entropy_le p S hβ) |>.trans_eq heq.symm)

end MajorizationAndMinimality

/-! ### Continuity, Boundary Limits, and the Least Possible Largest Atom -/

section LeastMaxAtom

private def greedyPiece (k : ℕ) (β m : ℝ) : ℝ :=
  if β = 1 then -(k : ℝ) * m * Real.log m - (1 - (k : ℝ) * m) * Real.log (1 - (k : ℝ) * m)
  else (1 - β)⁻¹ * Real.log ((k : ℝ) * m ^ β + (1 - (k : ℝ) * m) ^ β)

private lemma greedyPiece_continuousOn (k : ℕ) (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (greedyPiece k β) (Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) := by
  by_cases h1 : β = 1
  · subst h1
    rw [show greedyPiece k 1 =
        fun m ↦ (k : ℝ) * Real.negMulLog m + Real.negMulLog (1 - (k : ℝ) * m) by
      ext m; simp [greedyPiece, Real.negMulLog]; ring]
    exact (continuous_const.mul Real.continuous_negMulLog).continuousOn.add
      (Real.continuous_negMulLog.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  · rw [show greedyPiece k β =
        fun m ↦ (1 - β)⁻¹ * Real.log ((k : ℝ) * m ^ β + (1 - (k : ℝ) * m) ^ β) by
      ext m; simp [greedyPiece, h1]]
    refine ContinuousOn.const_smul (ContinuousOn.log
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)).add
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun _ _ ↦ Or.inr hβ.le)) fun m hm ↦ ?_) (1 - β)⁻¹
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact (add_pos_of_pos_of_nonneg
      (mul_pos hk_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hm.1) β))
      (Real.rpow_nonneg (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hk_pos).mp hm.2))
        β)).ne'

private lemma greedyEntropyVal_eq_greedyPiece {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) {m : ℝ}
    (hm : m ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    greedyEntropyVal β m = greedyPiece k β m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm.1
  rcases eq_or_lt_of_le hm.1 with rfl | hlt
  · have hfloor : Nat.floor (1 / (1 / ((k : ℝ) + 1))) = k + 1 := by
      rw [one_div_one_div, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast]
    have hrem1 : 1 - ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 0 := by
      push_cast; rw [mul_one_div_cancel (by positivity), sub_self]
    have hrem2 : 1 - (k : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    by_cases h1 : β = 1
    · subst h1; rw [greedyEntropyVal_one_order]; dsimp only; rw [hfloor, hrem1]
      simp only [greedyPiece, ite_true, hrem2]; push_cast; ring
    · rw [greedyEntropyVal_ne_one h1]; dsimp only; rw [hfloor, hrem1, Real.zero_rpow hβ.ne']
      simp only [greedyPiece, h1, ite_false, hrem2]; push_cast; ring_nf
  · rw [greedyEntropyVal_def]; dsimp only
    rw [(Nat.floor_eq_iff (div_nonneg zero_le_one hm_pos.le)).mpr
      ⟨(le_div_iff₀ hm_pos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hk_pos).mp hm.2),
       (div_lt_iff₀ hm_pos).mpr
         (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hlt)⟩]; rfl

/-- Continuity of $m \mapsto H_\beta(v_m)$ on $(0, 1]$ for every order $\beta > 0$. -/
theorem greedyEntropyVal_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (greedyEntropyVal β) (Set.Ioc 0 1) := by
  intro m₀ hm₀; set k : ℕ := Nat.floor (1 / m₀)
  have hk1 : 1 ≤ k := floor_inv_pos hm₀.1 hm₀.2
  have hm₀_le : m₀ ≤ 1 / (k : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hk1)).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hm₀.1).mp (Nat.floor_le (div_nonneg zero_le_one hm₀.1.le)))
  have hpiece : ∀ m : ℕ, 1 ≤ m → ContinuousOn (greedyEntropyVal β)
      (Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) := fun m hm ↦
    (greedyPiece_continuousOn m hm hβ).congr fun x hx ↦ greedyEntropyVal_eq_greedyPiece hm hβ hx
  rcases eq_or_lt_of_le hm₀_le with hm₀_eq | hm₀_lt
  · rw [hm₀_eq]; rcases Nat.eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
    · rw [← hk_eq1]; norm_num
      exact (continuousWithinAt_inter (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mp
        (((hpiece 1 le_rfl) 1 (by norm_num)).mono
          fun x hx ↦ ⟨by norm_num; exact hx.2.le, by norm_num; exact hx.1⟩)
    · set j : ℕ := k - 1; have hj1 : 1 ≤ j := Nat.le_sub_one_of_lt hk_gt1
      have hjk : (j : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk1
      have hunion : Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) ∪
          Set.Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ)) =
          Set.Icc (1 / ((k : ℝ) + 1)) (1 / (j : ℝ)) := by
        rw [show 1 / (k : ℝ) = 1 / ((j : ℝ) + 1) by rw [hjk]]
        exact Set.Icc_union_Icc_eq_Icc (one_div_le_one_div_of_le (by positivity) (by linarith))
          (one_div_le_one_div_of_le (Nat.cast_pos.mpr hj1) (by linarith))
      exact ((hunion ▸ (hpiece k hk1).union_of_isClosed (hpiece j hj1)
        isClosed_Icc isClosed_Icc).continuousAt (Icc_mem_nhds
        (one_div_lt_one_div_of_lt (by positivity) (by linarith))
        (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hj1) (by linarith)))).continuousWithinAt
  · exact ((hpiece k hk1).continuousAt (Icc_mem_nhds
      ((one_div_lt hm₀.1 (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
        (Nat.lt_floor_add_one (1 / m₀))) hm₀_lt)).continuousWithinAt

/-- Boundary value $H_\beta(v_1) = 0$ for every order $\beta > 0$. -/
@[simp]
theorem greedyEntropyVal_one {β : ℝ} (hβ : 0 < β) : greedyEntropyVal β 1 = 0 := by
  by_cases h1 : β = 1
  · subst h1; rw [greedyEntropyVal_one_order]; dsimp only; norm_num
  · rw [greedyEntropyVal_ne_one h1]; simp [Real.zero_rpow hβ.ne']

/-- Boundary divergence $H_\beta(v_m) \to +\infty$ as $m \downarrow 0$ for every $\beta > 0$. -/
theorem tendsto_greedyEntropyVal_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (greedyEntropyVal β) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine tendsto_atTop_mono' _ ?_ (Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with m hm
  have hmin_le := InformationTheory.pmfRenyiEntropy_anti (greedyMaxAtomPMF m hm.1 hm.2.le)
    (le_top : ENNReal.ofReal β ≤ ⊤)
  dsimp only at hmin_le
  rw [InformationTheory.pmfRenyiEntropy_top, InformationTheory.pmfMinEntropy_def,
    show (⨆ i : ℕ, greedyMaxAtomPMF m hm.1 hm.2.le i) = ENNReal.ofReal m from
      le_antisymm (iSup_le fun i ↦ by
          rw [← ENNReal.ofReal_toReal ((greedyMaxAtomPMF m hm.1 hm.2.le).apply_ne_top i)]
          exact ENNReal.ofReal_le_ofReal (greedyMaxAtomPMF_le hm.1 hm.2.le i))
        (by simpa [greedyMaxAtomPMF_apply_lt hm.1 hm.2.le (floor_inv_pos hm.1 hm.2.le)] using
          le_iSup (fun i : ℕ ↦ greedyMaxAtomPMF m hm.1 hm.2.le i) 0),
    ENNReal.log_ofReal_of_pos hm.1, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    pmfRenyiEntropy_greedyMaxAtomPMF hβ hm.1 hm.2.le] at hmin_le
  exact (ENNReal.ofReal_le_ofReal_iff (greedyEntropyVal_nonneg hβ hm.1 hm.2.le)).mp hmin_le

/-- Least possible largest atom $m_\beta(D) = \inf \{ m \in (0, 1] : H_\beta(v_m) \le D \}$. -/
def leastMaxAtom (β D : ℝ) : ℝ :=
  sInf { m : ℝ | m ∈ Set.Ioc 0 1 ∧ greedyEntropyVal β m ≤ D }

/-- Definitional unfolding of `leastMaxAtom`. -/
lemma leastMaxAtom_def (β D : ℝ) :
    leastMaxAtom β D = sInf { m : ℝ | m ∈ Set.Ioc 0 1 ∧ greedyEntropyVal β m ≤ D } := rfl

private lemma exists_greedyEntropyVal_eq {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, greedyEntropyVal β m = D := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((tendsto_atTop.mp (tendsto_greedyEntropyVal_atTop hβ)) (D + 1))
  let a : ℝ := min (δ / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) (by norm_num)
  have hDa : D < greedyEntropyVal β a := by
    have ha_mem : a ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos), ha_pos⟩
    linarith [show D + 1 ≤ greedyEntropyVal β a from hδ_sub ha_mem]
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Ioo' ((min_le_right _ _).trans (by norm_num))
    ((greedyEntropyVal_continuousOn hβ).mono fun x hx ↦ ⟨ha_pos.trans_le hx.1, hx.2⟩)
    (by rw [greedyEntropyVal_one hβ]; exact ⟨hD, hDa⟩)
  exact ⟨m, ⟨ha_pos.trans hm_mem.1, hm_mem.2⟩, hm_eq⟩

private lemma leastMaxAtom_eq_of_mem_Ioo_eq {β D m : ℝ} (hβ : 0 < β)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hval : greedyEntropyVal β m = D) :
    leastMaxAtom β D = m := by
  rw [leastMaxAtom_def]
  have hm_mem : m ∈ { x : ℝ | x ∈ Set.Ioc 0 1 ∧ greedyEntropyVal β x ≤ D } :=
    ⟨⟨hm.1, hm.2.le⟩, hval.le⟩
  refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1.1.le⟩ hm_mem)
    (le_csInf ⟨m, hm_mem⟩ fun x hx ↦ ?_)
  by_contra! hxm; linarith [greedyEntropyVal_strictAntiOn hβ hx.1 ⟨hm.1, hm.2.le⟩ hxm, hx.2, hval]

/-- For $\beta > 0$ and $D > 0$, $m_\beta(D)$ lies strictly inside $(0, 1)$. -/
theorem leastMaxAtom_mem_Ioo {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    leastMaxAtom β D ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨m, hm, hval⟩ := exists_greedyEntropyVal_eq hβ hD
  simpa [leastMaxAtom_eq_of_mem_Ioo_eq hβ hm hval] using hm

/-- Attainment of the entropy budget: $H_\beta(v_{m_\beta(D)}) = D$ for all $\beta > 0$ and
$D > 0$. -/
theorem greedyEntropyVal_leastMaxAtom {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    greedyEntropyVal β (leastMaxAtom β D) = D := by
  obtain ⟨m, hm, hval⟩ := exists_greedyEntropyVal_eq hβ hD
  simpa [leastMaxAtom_eq_of_mem_Ioo_eq hβ hm hval] using hval

/-- Uniqueness of the solution to $H_\beta(v_m) = D$ on $(0, 1]$. -/
theorem eq_leastMaxAtom_of_greedyEntropyVal_eq {β D m : ℝ} (hβ : 0 < β)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hval : greedyEntropyVal β m = D) :
    m = leastMaxAtom β D := by
  rcases eq_or_lt_of_le hm.2 with rfl | hm_lt
  · obtain rfl : D = 0 := hval.symm.trans (greedyEntropyVal_one hβ); rw [leastMaxAtom_def]
    have hset : { x : ℝ | x ∈ Set.Ioc 0 1 ∧ greedyEntropyVal β x ≤ 0 } = {1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, hx0⟩ ↦ ?_, fun h ↦ by simp [h, greedyEntropyVal_one hβ]⟩
      by_contra hx1
      linarith [greedyEntropyVal_strictAntiOn hβ hx ⟨zero_lt_one, le_rfl⟩
        (lt_of_le_of_ne hx.2 hx1), greedyEntropyVal_one hβ]
    rw [hset, csInf_singleton]
  · exact (leastMaxAtom_eq_of_mem_Ioo_eq hβ ⟨hm.1, hm_lt⟩ hval).symm

/-- Universal lower bound on the largest atom: for any type $X$ and any discrete distribution
$p : \mathrm{PMF}\, X$ with $H_\beta(p) \le D$ ($\beta > 0$, $D > 0$), there exists $x \in X$
with $m_\beta(D) \le p(x)$. -/
theorem exists_atom_ge_leastMaxAtom_of_pmfRenyiEntropy_le {X : Type*} (p : PMF X) {β D : ℝ}
    (hβ : 0 < β) (hD : 0 < D)
    (hp : InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p ≤ ENNReal.ofReal D) :
    ∃ x : X, leastMaxAtom β D ≤ (p x).toReal := by
  classical
  set m₀ : ℝ := leastMaxAtom β D
  have hm₀ : m₀ ∈ Set.Ioo (0 : ℝ) 1 := leastMaxAtom_mem_Ioo hβ hD
  by_contra! hlt
  have hfin : { x : X | ENNReal.ofReal (m₀ / 2) ≤ p x }.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (p.tsum_coe ▸ ENNReal.one_ne_top)
      (ENNReal.ofReal_pos.mpr (half_pos hm₀.1)).ne'
  set F : Finset X := hfin.toFinset
  have hnot_F : ∀ x ∉ F, (p x).toReal ≤ m₀ / 2 := fun x hx ↦ ENNReal.toReal_le_of_le_ofReal
    (half_pos hm₀.1).le (lt_of_not_ge fun h ↦ hx (hfin.mem_toFinset.mpr h)).le
  obtain ⟨m, hm_pos, hm_lt, hpm⟩ : ∃ m : ℝ, 0 < m ∧ m < m₀ ∧ ∀ x : X, (p x).toReal ≤ m := by
    by_cases hF : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hF
      have hx₀_ge : m₀ / 2 ≤ (p x₀).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal (p.apply_ne_top x₀)).mp (hfin.mem_toFinset.mp hx₀)
      refine ⟨F.sup' ⟨x₀, hx₀⟩ fun x ↦ (p x).toReal,
        (half_pos hm₀.1).trans_le (hx₀_ge.trans (Finset.le_sup' (fun x ↦ (p x).toReal) hx₀)),
        (Finset.sup'_lt_iff ⟨x₀, hx₀⟩).mpr fun x _ ↦ hlt x, fun x ↦ by
          by_cases hx : x ∈ F
          · exact Finset.le_sup' (fun y ↦ (p y).toReal) hx
          · exact (hnot_F x hx).trans (hx₀_ge.trans (Finset.le_sup' (fun y ↦ (p y).toReal) hx₀))⟩
    · exact ⟨m₀ / 2, half_pos hm₀.1, half_lt_self hm₀.1,
        fun x ↦ hnot_F x (Finset.not_nonempty_iff_eq_empty.mp hF ▸ Finset.notMem_empty x)⟩
  linarith [greedyEntropyVal_strictAntiOn hβ ⟨hm_pos, hm_lt.le.trans hm₀.2.le⟩
    ⟨hm₀.1, hm₀.2.le⟩ hm_lt, greedyEntropyVal_leastMaxAtom hβ hD,
    (ENNReal.ofReal_le_ofReal_iff hD.le).mp
      ((greedyEntropyVal_le_of_forall_le p hβ hm_pos (hm_lt.le.trans hm₀.2.le) hpm).trans hp)]

/-- Attainment of the budget floor: for every $\beta > 0$ and $D > 0$, the greedy distribution
$v_{m_\beta(D)}$ has Rényi entropy $D$ and maximum atom weight $m_\beta(D)$. -/
theorem exists_pmf_attaining_leastMaxAtom {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    ∃ p : PMF ℕ,
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal β) p = ENNReal.ofReal D ∧
      (∀ i : ℕ, (p i).toReal ≤ leastMaxAtom β D) ∧
      (p 0).toReal = leastMaxAtom β D := by
  have hm := leastMaxAtom_mem_Ioo hβ hD
  exact ⟨greedyMaxAtomPMF (leastMaxAtom β D) hm.1 hm.2.le,
    by rw [pmfRenyiEntropy_greedyMaxAtomPMF hβ hm.1 hm.2.le, greedyEntropyVal_leastMaxAtom hβ hD],
    greedyMaxAtomPMF_le hm.1 hm.2.le,
    by rw [greedyMaxAtomPMF_apply_lt hm.1 hm.2.le (floor_inv_pos hm.1 hm.2.le),
      ENNReal.toReal_ofReal hm.1.le]⟩

/-- Strict antotonicity of $D \mapsto m_\beta(D)$ on $(0, \infty)$ for every $\beta > 0$. -/
theorem leastMaxAtom_strictAntiOn {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (leastMaxAtom β) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hD
  have hm₁ := leastMaxAtom_mem_Ioo hβ hD₁; have hm₂ := leastMaxAtom_mem_Ioo hβ hD₂
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 := greedyEntropyVal_leastMaxAtom hβ hD₁
    rw [heq] at h1; linarith [greedyEntropyVal_leastMaxAtom hβ hD₂]
  · linarith [greedyEntropyVal_strictAntiOn hβ ⟨hm₁.1, hm₁.2.le⟩ ⟨hm₂.1, hm₂.2.le⟩ hlt,
      greedyEntropyVal_leastMaxAtom hβ hD₁, greedyEntropyVal_leastMaxAtom hβ hD₂]

/-- Continuity of $D \mapsto m_\beta(D)$ on $(0, \infty)$ for every $\beta > 0$. -/
theorem leastMaxAtom_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (leastMaxAtom β) (Set.Ioi 0) := by
  intro D₀ hD₀; refine ContinuousAt.continuousWithinAt ?_; rw [Metric.continuousAt_iff]
  intro ε hε; set m₀ : ℝ := leastMaxAtom β D₀
  have hm₀ : m₀ ∈ Set.Ioo (0 : ℝ) 1 := leastMaxAtom_mem_Ioo hβ hD₀
  let ε' : ℝ := min ε (min (m₀ / 2) ((1 - m₀) / 2))
  have hε'0 : 0 < ε' := lt_min hε (lt_min (half_pos hm₀.1) (half_pos (sub_pos.mpr hm₀.2)))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_m₀ : ε' ≤ m₀ / 2 := (min_le_right ε _).trans (min_le_left _ _)
  have hε'_1m₀ : ε' ≤ (1 - m₀) / 2 := (min_le_right ε _).trans (min_le_right _ _)
  have hm_lo : m₀ - ε' ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hm₀.1], by linarith [hm₀.2]⟩
  have hm_hi : m₀ + ε' ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hm₀.1], by linarith [hm₀.2]⟩
  let D_lo : ℝ := greedyEntropyVal β (m₀ + ε'); let D_hi : ℝ := greedyEntropyVal β (m₀ - ε')
  have hD_lo_pos : 0 < D_lo := by
    simpa [D_lo, greedyEntropyVal_one hβ] using
      greedyEntropyVal_strictAntiOn hβ hm_hi ⟨zero_lt_one, le_rfl⟩ (by linarith [hm₀.2])
  refine ⟨min (D₀ - D_lo) (D_hi - D₀), lt_min
    (sub_pos.mpr (by simpa [D_lo, m₀, greedyEntropyVal_leastMaxAtom hβ hD₀] using
      greedyEntropyVal_strictAntiOn hβ ⟨hm₀.1, hm₀.2.le⟩ hm_hi (lt_add_of_pos_right m₀ hε'0)))
    (sub_pos.mpr (by simpa [D_hi, m₀, greedyEntropyVal_leastMaxAtom hβ hD₀] using
      greedyEntropyVal_strictAntiOn hβ hm_lo ⟨hm₀.1, hm₀.2.le⟩ (sub_lt_self m₀ hε'0))),
    fun {D} hD_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hD_dist ⊢
  have h1 := min_le_left (D₀ - D_lo) (D_hi - D₀)
  have h2 := min_le_right (D₀ - D_lo) (D_hi - D₀)
  have hD_lo_D : D_lo < D := by linarith
  have hD_D_hi : D < D_hi := by linarith
  constructor <;> linarith
    [eq_leastMaxAtom_of_greedyEntropyVal_eq hβ hm_lo rfl ▸ leastMaxAtom_strictAntiOn hβ
      (hD_lo_pos.trans hD_lo_D) ((hD_lo_pos.trans hD_lo_D).trans hD_D_hi) hD_D_hi,
     eq_leastMaxAtom_of_greedyEntropyVal_eq hβ hm_hi rfl ▸
      leastMaxAtom_strictAntiOn hβ hD_lo_pos (hD_lo_pos.trans hD_lo_D) hD_lo_D]

/-- Exact value $m_\beta(\log 2) = 1 / 2$ for every order $\beta > 0$. -/
@[simp]
theorem leastMaxAtom_log_two {β : ℝ} (hβ : 0 < β) :
    leastMaxAtom β (Real.log 2) = 1 / 2 := by
  refine (eq_leastMaxAtom_of_greedyEntropyVal_eq hβ ⟨by norm_num, by norm_num⟩ ?_).symm
  have hfloor : Nat.floor (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  by_cases h1 : β = 1
  · subst h1; rw [greedyEntropyVal_one_order]; dsimp only; rw [hfloor]; norm_num
    rw [← Real.log_inv]; norm_num
  · rw [greedyEntropyVal_ne_one h1]; dsimp only; rw [hfloor]; norm_num [Real.zero_rpow hβ.ne']
    rw [show (2 : ℝ) * (1 / 2 : ℝ) ^ β = (2 : ℝ) ^ (1 + -β) by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_one_add' zero_le_two (by intro h; apply h1; linarith)],
      Real.log_rpow zero_lt_two (1 + -β), show (1 : ℝ) + -β = 1 - β by ring,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm h1))]

/-- For $0 < D < \log 2$ and $\beta > 0$, one has $m_\beta(D) \in (1 / 2, 1)$,
$\lfloor 1 / m_\beta(D) \rfloor = 1$, and $H_\beta(v_{m_\beta(D)})$ reduces to the binary Rényi
entropy of $(m_\beta(D), 1 - m_\beta(D))$. -/
theorem leastMaxAtom_lt_of_lt_log_two {β D : ℝ} (hβ : 0 < β) (hD0 : 0 < D)
    (hD2 : D < Real.log 2) :
    leastMaxAtom β D ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      Nat.floor (1 / leastMaxAtom β D) = 1 ∧
      greedyEntropyVal β (leastMaxAtom β D) =
        if β = 1 then Real.binEntropy (leastMaxAtom β D)
        else (1 - β)⁻¹ * Real.log (leastMaxAtom β D ^ β + (1 - leastMaxAtom β D) ^ β) := by
  have hm := leastMaxAtom_mem_Ioo hβ hD0
  have hhalf : 1 / 2 < leastMaxAtom β D := by
    simpa [leastMaxAtom_log_two hβ] using
      leastMaxAtom_strictAntiOn hβ hD0 (Real.log_pos (by norm_num)) hD2
  have hfloor : Nat.floor (1 / leastMaxAtom β D) = 1 :=
    (Nat.floor_eq_iff (div_nonneg zero_le_one hm.1.le)).mpr
      ⟨by simpa using one_le_one_div hm.1 hm.2.le, by rw [div_lt_iff₀ hm.1]; push_cast; linarith⟩
  refine ⟨⟨hhalf, hm.2⟩, hfloor, ?_⟩
  by_cases h1 : β = 1
  · subst h1; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), greedyEntropyVal_one_order]
    dsimp only; rw [hfloor, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Real.negMulLog]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)), greedyEntropyVal_ne_one h1]
    dsimp only; rw [hfloor]; simp

end LeastMaxAtom
end Papers.arxiv_2609_23922
end
