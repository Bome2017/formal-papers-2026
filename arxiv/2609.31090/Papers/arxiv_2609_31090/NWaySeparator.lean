module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# `N`-Way Residue-Class Moment-Matching Separator

Formalizes the `N`-way residue-class moment-matching separator of `arXiv:2609.31090v3` under
standard Lean axioms (`nwayExp`, `nwayFinitePoly`, `nwayFiniteGen`, `nwayFiniteCoeff`,
`nwayCoeff`, `nwayGen`, `nwayResidueSum`, `nwayNormalizer`, `nwayWeight`, `nwayMeasure`,
`nway_separator`, `nway_separator_extended`, and `isStieltjesTypeClass_nwayMeasure`).

## Source correspondence
* `sections/impossibility.tex` and
  `sections/proofs.tex` in `arXiv:2609.31090v3`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Polynomial

/-! ### Quadratic Exponent `nwayExp` and Integer Gap Bounds -/

/-- The quadratic decay exponent `e(j) := (N - 1) L (L - 1) / 2 + L b`, with `L = j / (N - 1)` and
`b = j % (N - 1)`. -/
def nwayExp (N j : ℕ) : ℕ :=
  let L := j / (N - 1); let b := j % (N - 1); (N - 1) * L * (L - 1) / 2 + L * b
theorem nwayExp_def (N j : ℕ) : nwayExp N j =
    (N - 1) * (j / (N - 1)) * (j / (N - 1) - 1) / 2 + (j / (N - 1)) * (j % (N - 1)) := by rfl
private theorem two_dvd_pred_mul (d L : ℕ) : 2 ∣ d * L * (L - 1) := by
  rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨d * k * (k + k - 1), by ring⟩
  · exact ⟨d * (2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
private theorem two_mul_nwayExp (N j : ℕ) : 2 * nwayExp N j =
    (N - 1) * (j / (N - 1)) * (j / (N - 1) - 1) + 2 * (j / (N - 1)) * (j % (N - 1)) := by
  rw [nwayExp_def, Nat.mul_add, Nat.mul_div_cancel' (two_dvd_pred_mul _ _), ← mul_assoc 2]
/-- Exact real-cast formula for `nwayExp N j` when `1 ≤ N`. -/
theorem nwayExp_cast_real {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : (nwayExp N j : ℝ) =
    ((N : ℝ) - 1) * ((j / (N - 1) : ℕ) : ℝ) * (((j / (N - 1) : ℕ) : ℝ) - 1) / 2 +
      ((j / (N - 1) : ℕ) : ℝ) * ((j % (N - 1) : ℕ) : ℝ) := by
  have hR := congrArg (Nat.cast (R := ℝ)) (two_mul_nwayExp N j); push_cast at hR
  set L := j / (N - 1); rw [Nat.cast_sub hN, Nat.cast_one] at hR
  rcases eq_or_ne L 0 with hL | hL; · simp [hL] at hR ⊢; linarith
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hL), Nat.cast_one] at hR; linarith
/-- `nwayExp N 0 = 0` for every `N`. -/
@[simp, grind =] theorem nwayExp_zero (N : ℕ) : nwayExp N 0 = 0 := by simp [nwayExp_def]
/-- `nwayExp N j = 0` for all `j < N` when `2 ≤ N`. -/
theorem nwayExp_eq_zero_of_lt {N j : ℕ} (hN : 2 ≤ N) (hj : j < N) : nwayExp N j = 0 := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | rfl
  · simp [nwayExp_def, Nat.div_eq_of_lt hlt]
  · simp [nwayExp_def, Nat.div_self (by omega : 0 < N - 1), Nat.mod_self]
private theorem sum_div_pred_eq_nwayExp {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    ∑ i ∈ Finset.range j, (i / (N - 1)) = nwayExp N j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]; set d := N - 1; have hd : 1 ≤ d := by omega
    have hjb := Nat.div_add_mod j d; have hblt := Nat.mod_lt j hd
    refine Nat.mul_left_cancel zero_lt_two ?_; rw [Nat.mul_add, two_mul_nwayExp, two_mul_nwayExp]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hblt) with hb1 | hb1
    · rw [show j + 1 = j % d + 1 + d * (j / d) by omega, Nat.add_mul_div_left _ _ hd,
        Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hb1, Nat.mod_eq_of_lt hb1]; simp; ring
    · rw [show j + 1 = d * (j / d + 1) by nlinarith, Nat.mul_div_right _ hd, Nat.mul_mod_right]
      rcases hL : j / d with _ | k; · simp
      rw [show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega,
        show j % (N - 1) = d - 1 by change (j % d).succ = d at hb1; change j % d = d - 1; omega,
        show N - 1 = (d - 1) + 1 by omega]; simp; ring
private theorem nwayExp_gap_dichotomy {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (j ∈ Finset.Icc (N - 1) (2 * N - 2) ∧ (j : ℤ) - (nwayExp N j : ℤ) = (N : ℤ) - 1) ∨
      (j ∉ Finset.Icc (N - 1) (2 * N - 2) ∧ (j : ℤ) - (nwayExp N j : ℤ) ≤ (N : ℤ) - 2) := by
  have h2 := two_mul_nwayExp N j; set L := j / (N - 1); set b := j % (N - 1)
  have hjb : (N - 1) * L + b = j := Nat.div_add_mod j (N - 1)
  have hblt : b < N - 1 := Nat.mod_lt j (by omega); clear_value L b; rw [Finset.mem_Icc]
  rcases L with _ | _ | _ | k
  · right; omega
  · left; omega
  · rcases b with _ | b' <;> [left; right] <;> omega
  · right; rw [show k + 3 - 1 = k + 2 by omega] at h2
    have := (by nlinarith : 2 * j ≤ 2 * nwayExp N j)
    have := (by nlinarith : (N - 1) * 3 ≤ j); omega
/-- Upper bound `j - e(j) ≤ N - 1` on the integer gap for all `j : ℕ` when `2 ≤ N`. -/
theorem nwayExp_sub_le {N : ℕ} (hN : 2 ≤ N) (j : ℕ) : (j : ℤ) - (nwayExp N j : ℤ) ≤ (N : ℤ) - 1 :=
  (nwayExp_gap_dichotomy hN j).elim (fun h ↦ le_of_eq h.2) (fun h ↦ h.2.trans (by omega))
/-- Equality `j - e(j) = N - 1` holds if and only if `j ∈ {N - 1, ..., 2N - 2}`. -/
theorem nwayExp_sub_eq_iff {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (j : ℤ) - (nwayExp N j : ℤ) = (N : ℤ) - 1 ↔ j ∈ Finset.Icc (N - 1) (2 * N - 2) :=
  (nwayExp_gap_dichotomy hN j).elim (fun ⟨hm, he⟩ ↦ ⟨fun _ ↦ hm, fun _ ↦ he⟩)
    fun ⟨hm, _⟩ ↦ ⟨fun _ ↦ False.elim (by omega), fun h ↦ False.elim (hm h)⟩
/-- Outside `{N - 1, ..., 2N - 2}`, the integer gap satisfies `j - e(j) ≤ N - 2`. -/
theorem nwayExp_sub_le_of_notMem {N j : ℕ} (hN : 2 ≤ N)
    (hj : j ∉ Finset.Icc (N - 1) (2 * N - 2)) : (j : ℤ) - (nwayExp N j : ℤ) ≤ (N : ℤ) - 2 :=
  (nwayExp_gap_dichotomy hN j).elim (fun h ↦ False.elim (hj h.1)) And.right

/-! ### Generating Polynomials, Combinatorial Coefficients, and Decay Bounds -/

/-- The finite-product generating polynomial `∏_{m=0}^M ∑_{u=0}^{N-1} (B^{-m} X)^u` over `ℝ`. -/
noncomputable def nwayFinitePoly (B N M : ℕ) : Polynomial ℝ := ∏ m ∈ Finset.range (M + 1),
  ∑ u ∈ Finset.range N, (Polynomial.C ((B : ℝ)⁻¹ ^ m) * Polynomial.X) ^ u
theorem nwayFinitePoly_def (B N M : ℕ) : nwayFinitePoly B N M = ∏ m ∈ Finset.range (M + 1),
    ∑ u ∈ Finset.range N, (Polynomial.C ((B : ℝ)⁻¹ ^ m) * Polynomial.X) ^ u := by rfl
/-- The finite-product holomorphic function `∏_{m=0}^M ∑_{u=0}^{N-1} (z B^{-m})^u` on `ℂ`. -/
noncomputable def nwayFiniteGen (B N M : ℕ) (z : ℂ) : ℂ :=
  ∏ m ∈ Finset.range (M + 1), ∑ u ∈ Finset.range N, (z * ((B : ℂ)⁻¹ ^ m)) ^ u
theorem nwayFiniteGen_def (B N M : ℕ) : nwayFiniteGen B N M =
    fun z ↦ ∏ m ∈ Finset.range (M + 1), ∑ u ∈ Finset.range N, (z * ((B : ℂ)⁻¹ ^ m)) ^ u := by rfl
@[simp, grind =] theorem nwayFiniteGen_apply (B N M : ℕ) (z : ℂ) : nwayFiniteGen B N M z =
    ∏ m ∈ Finset.range (M + 1), ∑ u ∈ Finset.range N, (z * ((B : ℂ)⁻¹ ^ m)) ^ u := by rfl
/-- The degree-`j` Taylor coefficient `w_j^{(M)}` of `nwayFinitePoly B N M`. -/
noncomputable def nwayFiniteCoeff (B N M j : ℕ) : ℝ := (nwayFinitePoly B N M).coeff j
theorem nwayFiniteCoeff_def (B N M j : ℕ) :
    nwayFiniteCoeff B N M j = (nwayFinitePoly B N M).coeff j := by rfl
/-- The limiting combinatorial Taylor coefficient `w_j := ∑_{(c_m)} B^{- ∑ m c_m}`. -/
noncomputable def nwayCoeff (B N j : ℕ) : ℝ :=
  ∑' c : {c : ℕ →₀ ℕ // (∀ m, c m < N) ∧ (c.sum fun _ u ↦ u) = j},
    ((B : ℝ) ^ (c.1.sum fun m u ↦ m * u))⁻¹
theorem nwayCoeff_def (B N j : ℕ) : nwayCoeff B N j =
    ∑' c : {c : ℕ →₀ ℕ // (∀ m, c m < N) ∧ (c.sum fun _ u ↦ u) = j},
      ((B : ℝ) ^ (c.1.sum fun m u ↦ m * u))⁻¹ := by rfl
/-- The entire generating function `G_N(z) := ∑_{j=0}^∞ w_j z^j` on `ℂ`. -/
noncomputable def nwayGen (B N : ℕ) (z : ℂ) : ℂ := ∑' j : ℕ, (nwayCoeff B N j : ℂ) * z ^ j
theorem nwayGen_def (B N : ℕ) :
    nwayGen B N = fun z ↦ ∑' j : ℕ, (nwayCoeff B N j : ℂ) * z ^ j := by rfl
@[simp, grind =] theorem nwayGen_apply (B N : ℕ) (z : ℂ) :
    nwayGen B N z = ∑' j : ℕ, (nwayCoeff B N j : ℂ) * z ^ j := by rfl
/-- Every coefficient `nwayCoeff B N j` is nonnegative. -/
theorem nwayCoeff_nonneg (B N j : ℕ) : 0 ≤ nwayCoeff B N j := tsum_nonneg fun _ ↦ by positivity
private abbrev AdmissibleSeq (N j : ℕ) :=
  {c : ℕ →₀ ℕ // (∀ m, c m < N) ∧ (c.sum fun _ u ↦ u) = j}
/-- At `j = 0`, `nwayCoeff B N 0 = 1` whenever `1 ≤ N`. -/
theorem nwayCoeff_zero {N : ℕ} (B : ℕ) (hN : 1 ≤ N) : nwayCoeff B N 0 = 1 := by
  refine nwayCoeff_def B N 0 ▸ (tsum_eq_single ⟨0, fun _ ↦ by simp; omega, by simp⟩
    fun ⟨c, _, hc2⟩ hne ↦ False.elim (hne (Subtype.ext (Finsupp.ext fun m ↦ ?_)))).trans (by simp)
  change c m = 0; by_contra hcm
  have hle := Finset.single_le_sum (f := fun k ↦ c k) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hcm)
  rw [show ∑ x ∈ c.support, c x = c.sum (fun _ u ↦ u) from rfl, hc2] at hle; omega
private noncomputable def nwayList (c : ℕ →₀ ℕ) : List ℕ :=
  (List.range (c.support.sup id + 1)).flatMap fun m ↦ List.replicate (c m) m
private theorem nwayList_aux {N : ℕ} {c : ℕ →₀ ℕ} (hcN : ∀ m, c m < N) (K : ℕ) :
    let L := (List.range K).flatMap fun m ↦ List.replicate (c m) m
    L.length = ∑ m ∈ Finset.range K, c m ∧ L.sum = ∑ m ∈ Finset.range K, m * c m ∧
      (∀ r, L.count r = if r < K then c r else 0) ∧
      (∀ k (hk : k < L.length), k / (N - 1) ≤ L[k]) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases ih with ⟨hlen, hsum, hcnt, hdiv⟩
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, mul_comm (c K), List.count_append, List.count_replicate]
    refine ⟨by rw [Finset.sum_range_succ, hlen], by rw [Finset.sum_range_succ, hsum],
      fun r ↦ by rw [hcnt]; by_cases hr : r < K <;> [simp [hr, show r < K + 1 by omega,
        show K ≠ r by omega]; by_cases hEq : K = r <;> simp [hr, hEq, show r < K + 1 ↔ K = r by
          omega]],
      fun k hk ↦ ?_⟩
    by_cases hk1 : k < ((List.range K).flatMap fun m ↦ List.replicate (c m) m).length
    · rw [List.getElem_append_left hk1]; exact hdiv k hk1
    · rw [List.getElem_append_right (not_lt.mp hk1), List.getElem_replicate]
      have hsum_le : ∑ m ∈ Finset.range K, c m ≤ K * (N - 1) :=
        (Finset.sum_le_sum fun m _ ↦ Nat.le_sub_one_of_lt (hcN m)).trans_eq (by simp)
      have := hcN K; have hklt : k < (K + 1) * (N - 1) := by rw [add_mul, one_mul]; omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
private theorem finset_sum_nwayCoeff_le {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (j : ℕ)
    (u : Finset (AdmissibleSeq N j)) : ∑ c ∈ u, ((B : ℝ) ^ (c.1.sum fun m u ↦ m * u))⁻¹ ≤
      (2 : ℝ) ^ j * ((B : ℝ) ^ nwayExp N j)⁻¹ := by
  classical let q : ℝ := (B : ℝ)⁻¹; have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 :=
    (one_div (2 : ℝ)).symm ▸ inv_anti₀ (by positivity) (by exact_mod_cast hB)
  have hsupp (c : ℕ →₀ ℕ) : c.support ⊆ Finset.range (c.support.sup id + 1) := fun _ hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  have hlen (c : AdmissibleSeq N j) : (nwayList c.1).length = j := (nwayList_aux c.2.1 _).1.trans
    ((Finset.sum_subset (hsupp _) fun _ _ hm ↦ Finsupp.notMem_support_iff.mp hm).symm.trans c.2.2)
  have hwsum (c : AdmissibleSeq N j) : (nwayList c.1).sum = c.1.sum (fun m u ↦ m * u) :=
    (nwayList_aux c.2.1 _).2.1.trans ((Finset.sum_subset (hsupp _) fun _ _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, mul_zero]).symm)
  let delta (c : AdmissibleSeq N j) (i : Fin j) : ℕ :=
    (nwayList c.1)[i.1]'(by rw [hlen c]; exact i.2) - i.1 / (N - 1)
  have hinj : Function.Injective delta := fun c₁ c₂ h ↦ Subtype.ext <| Finsupp.ext fun r ↦ by
    have hL : nwayList c₁.1 = nwayList c₂.1 :=
      List.ext_getElem (by rw [hlen, hlen]) fun k hk1 hk2 ↦ (Nat.sub_add_cancel
        ((nwayList_aux c₁.2.1 _).2.2.2 k hk1)).symm.trans ((congrArg (· + _)
        (congrFun h ⟨k, by rwa [← hlen c₁]⟩)).trans
        (Nat.sub_add_cancel ((nwayList_aux c₂.2.1 _).2.2.2 k hk2)))
    have hcnt (c : AdmissibleSeq N j) : (nwayList c.1).count r = c.1 r := by
      have hc := (nwayList_aux c.2.1 (c.1.support.sup id + 1)).2.2.1 r
      change (nwayList c.1).count r = _ at hc; rw [hc]; split_ifs with hr; · rfl
      exact (Finsupp.notMem_support_iff.mp fun hs ↦
        hr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs))).symm
    rw [← hcnt c₁, ← hcnt c₂, hL]
  let D : ℕ := u.sup (fun c ↦ Finset.univ.sup (delta c))
  rw [Finset.sum_congr rfl fun c _ ↦ show ((B : ℝ) ^ (c.1.sum fun m u ↦ m * u))⁻¹ =
      ((B : ℝ) ^ nwayExp N j)⁻¹ * ∏ i : Fin j, q ^ delta c i by
    have hLsum : (nwayList c.1).sum =
        ∑ i : Fin j, (nwayList c.1)[i.1]'(by rw [hlen c]; exact i.2) := (congrArg List.sum
      (List.ext_getElem (by simp [hlen c]) fun _ _ _ ↦ by simp)).trans List.sum_ofFn
    have hsum_d : c.1.sum (fun m u ↦ m * u) = nwayExp N j + ∑ i : Fin j, delta c i := by
      rw [← hwsum c, hLsum, ← sum_div_pred_eq_nwayExp hN j, ← Fin.sum_univ_eq_sum_range,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_of_le
        ((nwayList_aux c.2.1 _).2.2.2 i.1 ((hlen c).symm ▸ i.2))).symm
    rw [hsum_d, pow_add, mul_inv, Finset.prod_pow_eq_pow_sum]; simp [q, inv_pow],
    ← Finset.mul_sum, mul_comm ((2 : ℝ) ^ j)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_image (f := fun d : Fin j → ℕ ↦ ∏ i : Fin j, q ^ d i) hinj.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (t := Fintype.piFinset (fun _ : Fin j ↦ Finset.range (D + 1))) (fun d hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨c, hcu, rfl⟩
      exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
        (Finset.le_sup (f := delta c) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun c ↦ Finset.univ.sup (delta c)) hcu))
    (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _)).trans ?_
  rw [← Finset.prod_univ_sum]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)
    (by nlinarith [geom_sum_mul q (D + 1), pow_nonneg hq0 (D + 1)]) j
private noncomputable def finSeqToAdmissible {N M j : ℕ} (c : Fin (M + 1) → Fin N)
    (hc : (∑ m, (c m).1) = j) : AdmissibleSeq N j := by
  classical refine ⟨Finsupp.onFinset (Finset.range (M + 1))
      (fun m ↦ if hm : m < M + 1 then (c ⟨m, hm⟩).1 else 0) (fun m hm ↦ Finset.mem_range.mpr
      (by_contra fun hge ↦ hm (dite_eq_right_of_eq_false (eq_false hge)))), fun m ↦ ?_, ?_⟩
  · change (if hm : m < M + 1 then (c ⟨m, hm⟩).1 else 0) < N
    split_ifs with hm; · exact (c ⟨m, hm⟩).2
    · exact Nat.pos_of_ne_zero fun hN0 ↦ by subst hN0; exact Fin.elim0 (c ⟨0, by omega⟩)
  · rw [Finsupp.sum, Finset.sum_subset Finsupp.support_onFinset_subset
      (fun _ _ hm ↦ Finsupp.notMem_support_iff.mp hm), ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun m _ ↦ dite_eq_left_of_eq_true (eq_true m.2)).trans hc
private theorem finSeqToAdmissible_wsum {N M j : ℕ} (c : Fin (M + 1) → Fin N)
    (hc : (∑ m, (c m).1) = j) :
    (finSeqToAdmissible c hc).1.sum (fun m u ↦ m * u) = ∑ m : Fin (M + 1), m.1 * (c m).1 := by
  dsimp only [finSeqToAdmissible]
  rw [Finsupp.sum, Finset.sum_subset Finsupp.support_onFinset_subset (fun _ _ hm ↦ by
    rw [Finsupp.notMem_support_iff.mp hm, mul_zero]), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ show m.1 * (if hm : m.1 < M + 1 then (c ⟨m.1, hm⟩).1
    else 0) = m.1 * (c m).1 from congrArg (m.1 * ·) (dite_eq_left_of_eq_true (eq_true m.2))
private theorem summable_nwayCoeff_term {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (j : ℕ) :
    Summable (fun c : AdmissibleSeq N j ↦ ((B : ℝ) ^ (c.1.sum fun m u ↦ m * u))⁻¹) :=
  summable_of_sum_le (fun _ ↦ by positivity) (finset_sum_nwayCoeff_le hB hN j)
/-- Two-sided decay bounds `B^{-e(j)} ≤ w_j ≤ 2^j B^{-e(j)}` on the limiting coefficients. -/
theorem nwayCoeff_bounds {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (j : ℕ) :
    ((B : ℝ) ^ nwayExp N j)⁻¹ ≤ nwayCoeff B N j ∧
      nwayCoeff B N j ≤ (2 : ℝ) ^ j * ((B : ℝ) ^ nwayExp N j)⁻¹ := by
  refine ⟨?_, Real.tsum_le_of_sum_le (fun _ ↦ by positivity) (finset_sum_nwayCoeff_le hB hN j)⟩
  let d := N - 1; let L := j / d; let b := j % d; have hblt : b < d := Nat.mod_lt j (by omega)
  let c₀ : Fin (L + 1) → Fin N := fun m ↦ ⟨if m.1 < L then d else b, by split_ifs <;> omega⟩
  have hc₀_sum : (∑ m : Fin (L + 1), (c₀ m).1) = j := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < L then d else b), Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun _ ↦ d) fun m hm ↦ by simp [Finset.mem_range.mp hm]]
    have := Nat.div_add_mod j d; simpa [L, b, mul_comm L d] using this
  have hc₀_wsum : (finSeqToAdmissible c₀ hc₀_sum).1.sum (fun m u ↦ m * u) = nwayExp N j := by
    rw [finSeqToAdmissible_wsum, Fin.sum_univ_eq_sum_range (fun k ↦ k * if k < L then d else b),
      Finset.sum_range_succ, Finset.sum_congr rfl (g := fun m ↦ m * d) fun m hm ↦ by
        simp [Finset.mem_range.mp hm], ← Finset.sum_mul, Finset.sum_range_id, mul_comm _ d]
    simp only [lt_irrefl, ↓reduceIte, ← Nat.mul_div_assoc d (by simpa using two_dvd_pred_mul 1 L),
      ← mul_assoc d L (L - 1)]; rfl
  exact nwayCoeff_def B N j ▸ hc₀_wsum ▸
    (summable_nwayCoeff_term hB hN j).le_tsum _ (fun _ _ ↦ by positivity)
/-- For every `h < N` (`B, N ≥ 2`), the first-block coefficient satisfies `1 ≤ w_h`. -/
theorem one_le_nwayCoeff_of_lt {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    1 ≤ nwayCoeff B N h := by
  simpa [nwayExp_eq_zero_of_lt hN hh] using (nwayCoeff_bounds hB hN h).1

/-! ### Finite-Product Expansion, Monotonicity, and Locally Uniform Holomorphic Limit -/

/-- Exact combinatorial formula for the finite-product coefficient `w_j^{(M)}`. -/
theorem nwayFiniteCoeff_eq_sum (B N M j : ℕ) : nwayFiniteCoeff B N M j =
    ∑ c ∈ Finset.univ.filter (fun c : Fin (M + 1) → Fin N ↦ ∑ m, (c m).1 = j),
      ((B : ℝ) ^ (∑ m : Fin (M + 1), m.1 * (c m).1))⁻¹ := by
  rw [nwayFiniteCoeff_def, nwayFinitePoly_def, ← Fin.prod_univ_eq_prod_range]
  simp_rw [← Fin.sum_univ_eq_sum_range, mul_pow, ← Polynomial.C_pow, ← pow_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod Polynomial.C,
    Finset.prod_pow_eq_pow_sum, inv_pow, show ∀ (p : (Fin (M + 1) → Fin N) → Polynomial ℝ),
      (∑ c, p c).coeff j = ∑ c, (p c).coeff j from fun p ↦ map_sum (Polynomial.lcoeff ℝ j) p _,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eq_comm]
private theorem nwayFiniteCoeff_eq_sum_filter (B N M j : ℕ) :
    nwayFiniteCoeff B N M j = ∑ d ∈ Finset.univ.image (fun c :
        {c : Fin (M + 1) → Fin N // ∑ m, (c m).1 = j} ↦ finSeqToAdmissible c.1 c.2),
      ((B : ℝ) ^ (d.1.sum fun m u ↦ m * u))⁻¹ := by
  classical rw [nwayFiniteCoeff_eq_sum, Finset.sum_image fun c₁ _ c₂ _ h ↦ Subtype.ext <| funext
    fun m ↦ Fin.ext <| by simpa only [finSeqToAdmissible, Finsupp.onFinset_apply,
      dite_eq_left_of_eq_true (eq_true m.2)] using congrArg (fun d ↦ d.1 m.1) h]
  exact Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
    fun _ _ ↦ by rw [finSeqToAdmissible_wsum]
private theorem mem_image_finSeq_iff {N M j : ℕ} (d : AdmissibleSeq N j) :
    d ∈ Finset.univ.image (fun c : {c : Fin (M + 1) → Fin N // ∑ m, (c m).1 = j} ↦
      finSeqToAdmissible c.1 c.2) ↔ ∀ m ∈ d.1.support, m ≤ M := by
  classical rw [Finset.mem_image]; refine ⟨fun ⟨_, _, h⟩ m hm ↦ ?_, fun hsupp ↦ ?_⟩
  · rw [← h] at hm; dsimp only [finSeqToAdmissible] at hm
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finsupp.support_onFinset_subset hm))
  · refine ⟨⟨fun m ↦ ⟨d.1 m.1, d.2.1 m.1⟩, ?_⟩, Finset.mem_univ _, Subtype.ext (Finsupp.ext ?_)⟩
    · rw [Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp m hm)))
        (fun _ _ hm ↦ Finsupp.notMem_support_iff.mp hm)).symm.trans d.2.2
    · intro m; change (if hm : m < M + 1 then d.1 m else 0) = d.1 m; split_ifs with hm; · rfl
      exact (Finsupp.notMem_support_iff.mp fun hs ↦ hm (Nat.lt_succ_of_le (hsupp m hs))).symm
/-- For every fixed `j`, `M ↦ nwayFiniteCoeff B N M j` is nondecreasing. -/
theorem monotone_nwayFiniteCoeff (B N j : ℕ) : Monotone (fun M ↦ nwayFiniteCoeff B N M j) := by
  intro M₁ M₂ hM; simp only [nwayFiniteCoeff_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
  rw [mem_image_finSeq_iff] at hd ⊢; exact fun m hm ↦ (hd m hm).trans hM
private theorem nwayFiniteCoeff_bounds_aux {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (M j : ℕ) :
    0 ≤ nwayFiniteCoeff B N M j ∧ nwayFiniteCoeff B N M j ≤ nwayCoeff B N j := by
  rw [nwayFiniteCoeff_eq_sum_filter, nwayCoeff_def]
  exact ⟨Finset.sum_nonneg fun _ _ ↦ by positivity,
    (summable_nwayCoeff_term hB hN j).sum_le_tsum _ (fun _ _ ↦ by positivity)⟩
/-- As `M → ∞`, the finite-product coefficients `w_j^{(M)}` converge monotonically to `w_j`. -/
theorem tendsto_nwayFiniteCoeff {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (j : ℕ) :
    Tendsto (fun M ↦ nwayFiniteCoeff B N M j) atTop (𝓝 (nwayCoeff B N j)) := by
  simp_rw [nwayFiniteCoeff_eq_sum_filter]
  exact (summable_nwayCoeff_term hB hN j).hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup (fun d ↦ d.1.support.sup id), fun M hM d hds ↦ (mem_image_finSeq_iff d).mpr
      fun m hm ↦ (Finset.le_sup (f := id) hm).trans ((Finset.le_sup hds).trans hM)⟩)
/-- For `B, N ≥ 2` and any radius `R : ℝ`, `∑' j, w_j * R^j` is summable. -/
theorem summable_nwayCoeff_mul_pow {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (R : ℝ) :
    Summable (fun j : ℕ ↦ nwayCoeff B N j * R ^ j) := by
  suffices hnorm : Summable (fun j : ℕ ↦ ‖nwayCoeff B N j * R ^ j‖) from hnorm.of_norm
  let R' : ℝ := max |R| 1; let K : ℕ := ⌈4 * R'⌉₊; let J₀ := (2 * K + 1) * (N - 1)
  have h4R : 4 * R' ≤ (2 : ℝ) ^ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [← summable_nat_add_iff J₀]; refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) (summable_geometric_two.comp_injective (add_left_injective J₀))
  set j := m + J₀; have hexp : K * j ≤ nwayExp N j := by
    set L := j / (N - 1); set b := j % (N - 1)
    have hjb : (N - 1) * L + b = j := Nat.div_add_mod j _
    have hL : 2 * K + 1 ≤ L := (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_add_left J₀ m)
    have h2 : 2 * nwayExp N j = (N - 1) * L * (L - 1) + 2 * L * b := two_mul_nwayExp N j
    clear_value L b; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
    rw [show 2 * K + 1 + d - 1 = 2 * K + d by omega] at h2; nlinarith
  have hpowB : (2 : ℝ) ^ (K * j) ≤ (B : ℝ) ^ nwayExp N j :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) _).trans
      (pow_le_pow_right₀ (by norm_cast; omega) hexp)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (nwayCoeff_nonneg B N j)]
  refine ((mul_le_mul (nwayCoeff_bounds hB hN j).2 (pow_le_pow_left₀ (abs_nonneg R)
    (le_max_left _ _) j) (by positivity) (by positivity)).trans (by
      gcongr; exact (inv_anti₀ (by positivity) hpowB).trans_eq (by rw [pow_mul, inv_pow]) :
      _ ≤ (2 : ℝ) ^ j * (((2 : ℝ) ^ K)⁻¹) ^ j * R' ^ j)).trans ?_
  rw [show (2 : ℝ) ^ j * (((2 : ℝ) ^ K)⁻¹) ^ j * R' ^ j = (2 * R' / (2 : ℝ) ^ K) ^ j by
    rw [div_eq_mul_inv]; ring]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]; linarith) j
private theorem summable_complex_mul_pow_of_le {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N)
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hale : ∀ j, a j ≤ nwayCoeff B N j) (z : ℂ) :
    Summable (fun j : ℕ ↦ (a j : ℂ) * z ^ j) :=
  Summable.of_norm_bounded (summable_nwayCoeff_mul_pow hB hN ‖z‖) fun j ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 j)]
    exact mul_le_mul_of_nonneg_right (hale j) (pow_nonneg (norm_nonneg z) j)
/-- Power-series `HasSum` expansion of `nwayGen B N z` on all of `ℂ` (`B, N ≥ 2`). -/
theorem hasSum_nwayGen {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (nwayCoeff B N j : ℂ) * z ^ j) (nwayGen B N z) :=
  (summable_complex_mul_pow_of_le hB hN (nwayCoeff_nonneg B N) (fun _ ↦ le_rfl) z).hasSum
private theorem nwayFiniteGen_eq_tsum (B N M : ℕ) (z : ℂ) :
    nwayFiniteGen B N M z = ∑' j : ℕ, (nwayFiniteCoeff B N M j : ℂ) * z ^ j := by
  have haeval : Polynomial.aeval z (nwayFinitePoly B N M) = nwayFiniteGen B N M z := by
    simp only [nwayFinitePoly_def, nwayFiniteGen_apply, map_prod, map_sum, map_pow, map_mul,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]; simp [mul_comm]
  rw [← haeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, tsum_eq_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one, nwayFiniteCoeff_def]
  · intro j hj; rw [Finset.mem_range, not_lt] at hj
    simp [nwayFiniteCoeff_def, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
/-- `nwayGen B N` is holomorphic on all of `ℂ` (an entire function) for `B, N ≥ 2`. -/
theorem differentiable_nwayGen {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    Differentiable ℂ (nwayGen B N) := fun z₀ ↦
  (Complex.differentiableOn_tsum_of_summable_norm (summable_nwayCoeff_mul_pow hB hN (‖z₀‖ + 1))
    (fun j ↦ ((differentiable_id.pow j).const_mul _).differentiableOn) Metric.isOpen_ball
    fun j w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (nwayCoeff_nonneg B N j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le j)
        (nwayCoeff_nonneg B N j)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
/-- `nwayFiniteGen B N M` converges locally uniformly on `ℂ` to `nwayGen B N` as `M → ∞`. -/
theorem tendstoLocallyUniformly_nwayFiniteGen {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    TendstoLocallyUniformly (nwayFiniteGen B N) (nwayGen B N) atTop := by
  refine tendstoLocallyUniformly_of_forall_exists_nhds fun z₀ ↦ ?_
  let R : ℝ := ‖z₀‖ + 1; have hR0 : 0 ≤ R := by positivity
  refine ⟨Metric.closedBall 0 R, Metric.closedBall_mem_nhds_of_mem (by simp [R]), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; have hbd := fun M j ↦ nwayFiniteCoeff_bounds_aux hB hN M j
  have hsum_bd (M : ℕ) : Summable (fun j ↦ (nwayCoeff B N j - nwayFiniteCoeff B N M j) * R ^ j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sub_nonneg.mpr (hbd M j).2) (pow_nonneg hR0 j))
      (fun j ↦ mul_le_mul_of_nonneg_right (sub_le_self _ (hbd M j).1) (pow_nonneg hR0 j))
      (summable_nwayCoeff_mul_pow hB hN R)
  have hu : Tendsto (fun M ↦ ∑' j, (nwayCoeff B N j - nwayFiniteCoeff B N M j) * R ^ j)
      atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := tendsto_tsum_of_dominated_convergence
    (summable_nwayCoeff_mul_pow hB hN R) (fun j ↦ by simpa using ((tendsto_const_nhds
      (x := nwayCoeff B N j)).sub (tendsto_nwayFiniteCoeff hB hN j)).mul_const (R ^ j))
    (Eventually.of_forall fun M j ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hbd M j).2)
        (pow_nonneg hR0 j))]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (hbd M j).1) (pow_nonneg hR0 j))
  rw [tsum_zero] at hu; intro ε hε; filter_upwards [(tendsto_order.mp hu).2 ε hε] with M hM z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [dist_eq_norm, nwayGen_apply, nwayFiniteGen_eq_tsum]
  have hs1 := summable_complex_mul_pow_of_le hB hN (nwayCoeff_nonneg B N) (fun _ ↦ le_rfl) z
  have hs2 := summable_complex_mul_pow_of_le hB hN (fun j ↦ (hbd M j).1) (fun j ↦ (hbd M j).2) z
  rw [← hs1.tsum_sub hs2]
  refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm (hs1.sub hs2).norm).trans
    ((hs1.sub hs2).norm.tsum_le_tsum (fun j ↦ by
      rw [← sub_mul, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hbd M j).2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j)
        (sub_nonneg.mpr (hbd M j).2)) (hsum_bd M))) hM
/-- Uniform convergence of `nwayFiniteGen B N M` to `nwayGen B N` on every compact `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_nwayFiniteGen {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) {K : Set ℂ}
    (hK : IsCompact K) : TendstoUniformlyOn (nwayFiniteGen B N) (nwayGen B N) atTop K :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp (tendstoLocallyUniformly_nwayFiniteGen hB hN))
    K hK
/-- Pointwise convergence `nwayFiniteGen B N M z → nwayGen B N z` for every `z : ℂ`. -/
theorem tendsto_nwayFiniteGen {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (z : ℂ) :
    Tendsto (fun M ↦ nwayFiniteGen B N M z) atTop (𝓝 (nwayGen B N z)) :=
  (tendstoLocallyUniformly_nwayFiniteGen hB hN).tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
/-- Uniqueness of the power-series coefficients `(w_j)` representing `nwayGen B N`. -/
theorem nwayCoeff_unique {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) {a : ℕ → ℝ}
    (ha : ∀ z : ℂ, HasSum (fun j : ℕ ↦ (a j : ℂ) * z ^ j) (nwayGen B N z)) :
    a = nwayCoeff B N := by
  have hfp (c : ℕ → ℝ) (hc : ∀ z : ℂ, HasSum (fun j : ℕ ↦ (c j : ℂ) * z ^ j) (nwayGen B N z)) :
      HasFPowerSeriesAt (nwayGen B N) (FormalMultilinearSeries.ofScalars ℂ fun j ↦ (c j : ℂ)) 0 :=
    hasFPowerSeriesAt_iff.mpr <| Eventually.of_forall fun z ↦ by simpa [mul_comm] using hc z
  ext j; exact Complex.ofReal_injective (congrFun
    ((FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mp
      ((hfp a ha).eq_formalMultilinearSeries (hfp _ (hasSum_nwayGen hB hN)))) j)

/-! ### Residue-Class Moment Matching and Normalizer Bounds -/

/-- The residue-class moment sum `W_h(t) := ∑_{j ≡ h (mod N)} w_j (B^j)^t`. -/
noncomputable def nwayResidueSum (B N h t : ℕ) : ℝ :=
  ∑' j : ℕ, if j % N = h then nwayCoeff B N j * ((B : ℝ) ^ j) ^ t else 0
theorem nwayResidueSum_def (B N h t : ℕ) : nwayResidueSum B N h t =
    ∑' j : ℕ, if j % N = h then nwayCoeff B N j * ((B : ℝ) ^ j) ^ t else 0 := by rfl
@[simp, grind =] theorem nwayResidueSum_apply (B N h t : ℕ) : nwayResidueSum B N h t =
    ∑' j : ℕ, if j % N = h then nwayCoeff B N j * ((B : ℝ) ^ j) ^ t else 0 := by rfl
/-- The common normalizing constant `W := W_0(0) = ∑_{j ≡ 0 (mod N)} w_j`. -/
noncomputable def nwayNormalizer (B N : ℕ) : ℝ := nwayResidueSum B N 0 0
theorem nwayNormalizer_def (B N : ℕ) : nwayNormalizer B N = nwayResidueSum B N 0 0 := by rfl
private theorem summable_nwayResidueTerm {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (h t : ℕ) :
    Summable (fun j : ℕ ↦ if j % N = h then nwayCoeff B N j * ((B : ℝ) ^ j) ^ t else 0) :=
  Summable.of_nonneg_of_le (fun j ↦ by have := nwayCoeff_nonneg B N j; split_ifs <;> positivity)
    (fun j ↦ by have := nwayCoeff_nonneg B N j; split_ifs; · rw [← pow_mul, mul_comm j t, pow_mul]
                · positivity) (summable_nwayCoeff_mul_pow hB hN ((B : ℝ) ^ t))
/-- Reindexing `W = ∑' k, w_{N * k}` along multiples of `N` when `1 ≤ N`. -/
theorem nwayNormalizer_eq_tsum_mul {B N : ℕ} (hN : 1 ≤ N) :
    nwayNormalizer B N = ∑' k : ℕ, nwayCoeff B N (N * k) := by
  rw [nwayNormalizer_def, nwayResidueSum_apply, ← (mul_right_injective₀ (by omega) :
      Function.Injective (fun k : ℕ ↦ N * k)).tsum_eq]
  · congr 1; ext k; simp [Nat.mul_mod_right]
  · intro j hj; rw [Function.mem_support] at hj; refine ⟨j / N, Nat.mul_div_cancel'
      (Nat.dvd_of_mod_eq_zero (by by_contra hne; simp [hne] at hj))⟩
/-- Evaluation of `nwayGen B N` at real arguments `x : ℝ` is real and equals `∑' j, w_j x^j`. -/
theorem nwayGen_ofReal (B N : ℕ) (x : ℝ) :
    nwayGen B N (x : ℂ) = ((∑' j : ℕ, nwayCoeff B N j * x ^ j : ℝ) : ℂ) := by
  rw [nwayGen_apply, Complex.ofReal_tsum]; congr 1; ext j; push_cast; rfl
private theorem geom_sum_eq_zero_of_pow_eq_one {z : ℂ} {N : ℕ} (h1 : z ^ N = 1) (hne : z ≠ 1) :
    ∑ u ∈ Finset.range N, z ^ u = 0 :=
  (mul_eq_zero.mp (by rw [geom_sum_mul, h1, sub_self])).resolve_right (sub_ne_zero.mpr hne)
private theorem nwayGen_root_mul_pow_eq_zero {B N l : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l < N) (t : ℕ) :
    nwayGen B N (Complex.exp (2 * Real.pi * Complex.I / N) ^ l * (B : ℂ) ^ t) = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (by omega)
  have hev : (fun M : ℕ ↦ nwayFiniteGen B N M (ω ^ l * (B : ℂ) ^ t)) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop t] with M hM; rw [nwayFiniteGen_apply]
    refine Finset.prod_eq_zero (i := t) (Finset.mem_range.mpr (by omega)) ?_
    have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
    simpa only [show ω ^ l * (B : ℂ) ^ t * ((B : ℂ)⁻¹ ^ t) = ω ^ l by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hB0, one_pow, mul_one]] using
        geom_sum_eq_zero_of_pow_eq_one (N := N)
          (by rw [← pow_mul, mul_comm l N, pow_mul, hprim.pow_eq_one, one_pow])
          (mt (hprim.dvd_of_pow_eq_one l) (Nat.not_dvd_of_pos_of_lt hl1 hlN))
  exact tendsto_nhds_unique (tendsto_nwayFiniteGen hB hN _) (tendsto_const_nhds.congr' hev.symm)
/-- Complex-cast residue-class moment-matching identity `(W_h(t) : ℂ) = G_N(B^t) / N`. -/
theorem nwayResidueSum_coe_eq {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) (t : ℕ) :
    (nwayResidueSum B N h t : ℂ) = nwayGen B N ((B : ℂ) ^ t) / (N : ℂ) := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (by omega)
  have hω_norm : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by omega : N ≠ 0)).mp
    (by rw [← norm_pow, hprim.pow_eq_one, norm_one])
  let term (l j : ℕ) : ℂ :=
    ω ^ (l * (N - h)) * ((nwayCoeff B N j : ℂ) * (ω ^ l * (B : ℂ) ^ t) ^ j)
  have lhs_eq : ∑ l ∈ Finset.range N, ∑' j : ℕ, term l j = nwayGen B N ((B : ℂ) ^ t) := by
    rw [Finset.sum_congr rfl fun l hl ↦ show ∑' j, term l j =
        if l = 0 then nwayGen B N ((B : ℂ) ^ t) else 0 by
      simp only [term, tsum_mul_left, ← nwayGen_apply]; split_ifs with hl0
      · subst hl0; simp
      · rw [nwayGen_root_mul_pow_eq_zero hB hN (Nat.pos_of_ne_zero hl0)
          (Finset.mem_range.mp hl) t, mul_zero]]
    simp [show 0 ∈ Finset.range N by simp; omega]
  have rhs_eq : ∑ l ∈ Finset.range N, ∑' j : ℕ, term l j =
      (N : ℂ) * (nwayResidueSum B N h t : ℂ) := by
    rw [← Summable.tsum_finsetSum fun l _ ↦ Summable.of_norm_bounded
      (summable_nwayCoeff_mul_pow hB hN ((B : ℝ) ^ t)) fun j ↦ by
        simp [term, hω_norm, abs_of_nonneg (nwayCoeff_nonneg B N j)]]
    have hchar (j : ℕ) : ∑ l ∈ Finset.range N, term l j =
        (N : ℂ) * (if j % N = h then (nwayCoeff B N j : ℂ) * (((B : ℂ) ^ j) ^ t) else 0) := by
      have hterm_eq (l : ℕ) : term l j =
          ((nwayCoeff B N j : ℂ) * ((B : ℂ) ^ j) ^ t) * (ω ^ (N - h + j)) ^ l := by
        simp only [term, mul_pow, ← pow_mul]
        rw [mul_comm t j, pow_mul ((B : ℂ)), mul_comm (N - h + j) l, mul_add, pow_add]; ring
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hdvd_iff : N ∣ N - h + j ↔ N ∣ N - h + j % N := by
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod, Nat.dvd_iff_mod_eq_zero]
      split_ifs with hmod
      · obtain ⟨k, hk⟩ : N ∣ N - h + j := hdvd_iff.mpr ⟨1, by omega⟩
        simp [show ω ^ (N - h + j) = 1 by rw [hk, pow_mul, hprim.pow_eq_one, one_pow], mul_comm]
      · have hndvd : ¬ N ∣ N - h + j := mt hdvd_iff.mp fun ⟨k, hk⟩ ↦ by
          have := Nat.mod_lt j (by omega : 0 < N)
          rcases k with _ | _ | k
          · omega
          · omega
          · have : N * 2 ≤ N * (k + 1 + 1) := Nat.mul_le_mul_left N (by omega); omega
        simp [geom_sum_eq_zero_of_pow_eq_one (N := N)
          (by rw [← pow_mul, mul_comm _ N, pow_mul, hprim.pow_eq_one, one_pow])
          (mt (hprim.dvd_of_pow_eq_one _) hndvd)]
    simp_rw [hchar, tsum_mul_left]; rw [nwayResidueSum_apply, Complex.ofReal_tsum]
    congr 2; ext j; split_ifs <;> push_cast <;> rfl
  exact eq_div_of_mul_eq (by exact_mod_cast (by omega : N ≠ 0))
    (by linear_combination rhs_eq.symm.trans lhs_eq)
/-- Residue-class moment-matching identity `W_h(t) = Re(G_N(B^t)) / N` (`h < N`, `B, N ≥ 2`). -/
theorem nwayResidueSum_eq {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) (t : ℕ) :
    nwayResidueSum B N h t = (nwayGen B N ((B : ℂ) ^ t)).re / (N : ℝ) := by
  simpa using congrArg Complex.re (nwayResidueSum_coe_eq hB hN hh t)
/-- All residue classes `h₁, h₂ < N` have identical moment sums `W_{h₁}(t) = W_{h₂}(t)`. -/
theorem nwayResidueSum_eq_of_lt {B N h₁ h₂ : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh₁ : h₁ < N)
    (hh₂ : h₂ < N) (t : ℕ) : nwayResidueSum B N h₁ t = nwayResidueSum B N h₂ t := by
  rw [nwayResidueSum_eq hB hN hh₁ t, nwayResidueSum_eq hB hN hh₂ t]
/-- At `t = 0`, every residue class `h < N` sums to the common normalizer `W`. -/
theorem nwayResidueSum_zero_eq_nwayNormalizer {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    nwayResidueSum B N h 0 = nwayNormalizer B N := nwayResidueSum_eq_of_lt hB hN hh (by omega) 0
private theorem prod_one_sub_half_pow_ge_nine_div_32 (M : ℕ) :
    (9 : ℝ) / 32 ≤ ∏ k ∈ Finset.range M, (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
  have htail (K : ℕ) : (3 : ℝ) / 4 + (1 / 2 : ℝ) ^ (K + 2) ≤
      ∏ r ∈ Finset.range K, (1 - (1 / 2 : ℝ) ^ (r + 3)) := by
    induction K with
    | zero => simp; norm_num
    | succ K ih =>
      rw [Finset.prod_range_succ]; set x : ℝ := (1 / 2 : ℝ) ^ (K + 3)
      have hx0 : 0 < x := by positivity
      have hx_le : x ≤ 1 / 8 := by
        unfold x; rw [pow_add]
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := K)]
      rw [show (1 / 2 : ℝ) ^ (K + 2) = 2 * x by unfold x; ring] at ih
      exact (by nlinarith : 3 / 4 + x ≤ (3 / 4 + 2 * x) * (1 - x)).trans
        (mul_le_mul_of_nonneg_right ih (by linarith))
  match M with
  | 0 | 1 => simp; norm_num
  | M + 2 =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have := htail M; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 2) := by positivity
    norm_num; linarith
/-- Two-sided normalizer bounds `1 ≤ W < 4` (with `W ≤ 32 / 9`) for all `B, N ≥ 2`. -/
theorem nwayNormalizer_bounds {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    1 ≤ nwayNormalizer B N ∧ nwayNormalizer B N < 4 := by
  refine ⟨?_, ?_⟩
  · rw [nwayNormalizer_eq_tsum_mul (by omega)]
    have hinj : Function.Injective (fun k : ℕ ↦ N * k) := mul_right_injective₀ (by omega)
    have hsum : Summable (fun k : ℕ ↦ nwayCoeff B N (N * k)) :=
      ((summable_nwayCoeff_mul_pow hB hN 1).comp_injective hinj).congr fun _ ↦ by simp
    exact (by rw [mul_zero, nwayCoeff_zero B (by omega)] : 1 = nwayCoeff B N (N * 0)).trans_le
      (hsum.le_tsum 0 fun k _ ↦ nwayCoeff_nonneg B N (N * k))
  · have hlim : Tendsto (fun M : ℕ ↦ (nwayFiniteGen B N M 1).re / (N : ℝ))
        atTop (𝓝 (nwayNormalizer B N)) := by
      rw [nwayNormalizer_def, nwayResidueSum_eq hB hN (by omega) 0, pow_zero]
      exact ((Complex.continuous_re.tendsto _).comp (tendsto_nwayFiniteGen hB hN 1)).div_const _
    refine lt_of_le_of_lt (le_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_))
      (by norm_num : (32 : ℝ) / 9 < 4)
    rw [show nwayFiniteGen B N M 1 = ((∏ m ∈ Finset.range (M + 1),
          ∑ u ∈ Finset.range N, (((B : ℝ)⁻¹ ^ m) ^ u) : ℝ) : ℂ) by simp [nwayFiniteGen_apply],
      Complex.ofReal_re, Finset.prod_range_succ',
      show ∑ u ∈ Finset.range N, (((B : ℝ)⁻¹ ^ 0) ^ u) = (N : ℝ) by simp, mul_comm,
      mul_div_cancel_left₀ _ (by positivity : (N : ℝ) ≠ 0)]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (g := fun k ↦ (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹) fun k _ ↦ ?_).trans ?_
    · set x : ℝ := (B : ℝ)⁻¹ ^ (k + 1); have hx0 : 0 ≤ x := by positivity
      have hx_le : x ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity)
        ((one_div (2 : ℝ)).symm ▸ inv_anti₀ (by positivity) (by exact_mod_cast hB)) (k + 1)
      have := pow_lt_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : k + 1 ≠ 0)
      exact (((le_div_iff₀' (by linarith : 0 < 1 - x)).mpr
        (by linarith [geom_sum_mul x N, pow_nonneg hx0 N])).trans_eq (one_div _)).trans
        (inv_anti₀ (by linarith) (by linarith : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 - x))
    · rw [Finset.prod_inv_distrib]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 32) (prod_one_sub_half_pow_ge_nine_div_32 M)
      norm_num at this; exact this
/-- Strict positivity `0 < nwayNormalizer B N` for `B, N ≥ 2`. -/
theorem nwayNormalizer_pos {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) : 0 < nwayNormalizer B N :=
  lt_of_lt_of_le zero_lt_one (nwayNormalizer_bounds hB hN).1

/-! ### Residue-Class Probability Distributions and All-Moment Equivalence -/

/-- Normalized probability weight `p_{h, j} := w_j / W` when `j % N = h`, and `0` otherwise. -/
noncomputable def nwayWeight (B N h j : ℕ) : ℝ :=
  if j % N = h then nwayCoeff B N j / nwayNormalizer B N else 0
theorem nwayWeight_def (B N h : ℕ) : nwayWeight B N h =
    fun j ↦ if j % N = h then nwayCoeff B N j / nwayNormalizer B N else 0 := by rfl
@[simp, grind =] theorem nwayWeight_apply (B N h j : ℕ) : nwayWeight B N h j =
    if j % N = h then nwayCoeff B N j / nwayNormalizer B N else 0 := by rfl
/-- Nonnegativity of `nwayWeight B N h j` for `B, N ≥ 2`. -/
theorem nwayWeight_nonneg {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (h j : ℕ) :
    0 ≤ nwayWeight B N h j := by
  rw [nwayWeight_apply]; split_ifs
  · exact div_nonneg (nwayCoeff_nonneg B N j) (nwayNormalizer_pos hB hN).le
  · exact le_rfl
/-- For every `h < N` (`B, N ≥ 2`), `∑' j, nwayWeight B N h j = 1` (`HasSum`). -/
theorem hasSum_nwayWeight {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    HasSum (nwayWeight B N h) 1 := by
  rw [show nwayWeight B N h = fun j ↦ (if j % N = h then nwayCoeff B N j * ((B : ℝ) ^ j) ^ 0
        else 0) / nwayNormalizer B N from funext fun j ↦ by rw [nwayWeight_apply]; split_ifs <;>
          simp, ← div_self (nwayNormalizer_pos hB hN).ne',
    ← nwayResidueSum_zero_eq_nwayNormalizer hB hN hh]
  exact (summable_nwayResidueTerm hB hN h 0).hasSum.div_const _
/-- Summability of `nwayWeight B N h` for `h < N` (`B, N ≥ 2`). -/
theorem summable_nwayWeight {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    Summable (nwayWeight B N h) := (hasSum_nwayWeight hB hN hh).summable
private theorem summable_nwayWeight_mul_pow {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (h t : ℕ) :
    Summable (fun j : ℕ ↦ nwayWeight B N h j * ((B : ℝ) ^ j) ^ t) :=
  ((summable_nwayResidueTerm hB hN h t).div_const (nwayNormalizer B N)).congr fun j ↦ by
    rw [nwayWeight_apply]; split_ifs <;> ring
/-- The `h`-th residue-class separator measure `μ_h := ∑' j, nwayWeight B N h j • δ_{B^j}`. -/
noncomputable def nwayMeasure (B N h : ℕ) : Measure ℝ :=
  discreteMeasure (fun j ↦ (B : ℝ) ^ j) (nwayWeight B N h)
theorem nwayMeasure_def (B N h : ℕ) :
    nwayMeasure B N h = discreteMeasure (fun j ↦ (B : ℝ) ^ j) (nwayWeight B N h) := by rfl
/-- `nwayMeasure B N h` is a probability distribution on `[0, ∞)` for `h < N` (`B, N ≥ 2`). -/
theorem isNonnegDist_nwayMeasure {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    IsNonnegDist (nwayMeasure B N h) :=
  isNonnegDist_discreteMeasure (fun _ ↦ by positivity) (nwayWeight_nonneg hB hN h)
    (hasSum_nwayWeight hB hN hh)
/-- `nwayMeasure B N h` has finite moments of every order `k : ℕ` (`B, N ≥ 2`). -/
theorem hasAllMoments_nwayMeasure {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (h : ℕ) :
    HasAllMoments (nwayMeasure B N h) :=
  hasAllMoments_discreteMeasure (fun _ ↦ by positivity) (nwayWeight_nonneg hB hN h)
    (summable_nwayWeight_mul_pow hB hN h)
/-- Real-valued measure `(nwayMeasure B N h).real s` on any measurable set `s ⊆ ℝ`. -/
theorem nwayMeasure_real_apply {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N)
    {s : Set ℝ} (hs : MeasurableSet s) : (nwayMeasure B N h).real s =
      ∑' j : ℕ, s.indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j) :=
  discreteMeasure_real_apply (nwayWeight_nonneg hB hN h) (summable_nwayWeight hB hN hh) hs
/-- Exact singleton mass `(nwayMeasure B N h).real {B^j} = nwayWeight B N h j` (`B, N ≥ 2`). -/
theorem nwayMeasure_real_singleton {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) (j : ℕ) :
    (nwayMeasure B N h).real {(B : ℝ) ^ j} = nwayWeight B N h j :=
  discreteMeasure_real_singleton
    (pow_right_strictMono₀ (by exact_mod_cast (by omega : 1 < B))).injective
    (nwayWeight_nonneg hB hN h) (summable_nwayWeight hB hN hh) j
/-- Disjoint residue-class atom sets have full measure `1` under `μ_{h₁}` and `μ_{h₂}`. -/
theorem nwayMeasure_support_disjoint {B N h₁ h₂ : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N)
    (hh₁ : h₁ < N) (hh₂ : h₂ < N) (hne : h₁ ≠ h₂) :
    let S₁ : Set ℝ := {x : ℝ | ∃ j : ℕ, j % N = h₁ ∧ x = (B : ℝ) ^ j}
    let S₂ : Set ℝ := {x : ℝ | ∃ j : ℕ, j % N = h₂ ∧ x = (B : ℝ) ^ j}
    Disjoint S₁ S₂ ∧ (nwayMeasure B N h₁).real S₁ = 1 ∧ (nwayMeasure B N h₂).real S₂ = 1 ∧
      nwayMeasure B N h₁ S₁ᶜ = 0 ∧ nwayMeasure B N h₂ S₂ᶜ = 0 := by
  have hinj :=
    (pow_right_strictMono₀ (by exact_mod_cast (by omega : 1 < B) : (1 : ℝ) < B)).injective
  let supp (h : ℕ) : Set ℝ := {x : ℝ | ∃ j : ℕ, j % N = h ∧ x = (B : ℝ) ^ j}
  have hmeas (h : ℕ) : MeasurableSet (supp h) := ((countable_range (fun j : ℕ ↦ (B : ℝ) ^ j)).mono
    (by rintro x ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)).measurableSet
  have hfull {h : ℕ} (hh : h < N) :
      (nwayMeasure B N h).real (supp h) = 1 ∧ nwayMeasure B N h (supp h)ᶜ = 0 := by
    have h0 : nwayMeasure B N h (supp h)ᶜ = 0 := by
      rw [nwayMeasure_def, discreteMeasure_apply_set _ _ (hmeas h).compl]
      refine (tsum_congr fun j ↦ ?_).trans tsum_zero; by_cases hmod : j % N = h
      · exact indicator_of_notMem (show (B : ℝ) ^ j ∉ (supp h)ᶜ from fun hc ↦ hc ⟨j, hmod, rfl⟩) _
      · simp [nwayWeight_apply, hmod]
    have := (isNonnegDist_nwayMeasure hB hN hh).isProbabilityMeasure
    exact ⟨by rw [measureReal_def, (prob_compl_eq_zero_iff (hmeas h)).mp h0,
      ENNReal.toReal_one], h0⟩
  refine ⟨disjoint_left.mpr fun x ⟨j₁, hj₁, hx₁⟩ ⟨j₂, hj₂, hx₂⟩ ↦ hne (hj₁.symm.trans
      ((hinj (hx₁.symm.trans hx₂)) ▸ hj₂)),
    (hfull hh₁).1, (hfull hh₂).1, (hfull hh₁).2, (hfull hh₂).2⟩
/-- Distinct residue classes `h₁ ≠ h₂` (`h₁, h₂ < N`) give distinct measures `μ_{h₁} ≠ μ_{h₂}`. -/
theorem nwayMeasure_ne_of_ne {B N h₁ h₂ : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N)
    (hh₁ : h₁ < N) (hh₂ : h₂ < N) (hne : h₁ ≠ h₂) : nwayMeasure B N h₁ ≠ nwayMeasure B N h₂ := by
  intro heq; have h1 := nwayMeasure_real_singleton hB hN hh₁ h₁
  rw [heq, nwayMeasure_real_singleton hB hN hh₂ h₁, nwayWeight_apply, nwayWeight_apply,
    Nat.mod_eq_of_lt hh₁] at h1; simp only [↓reduceIte, hne] at h1
  linarith [div_pos (lt_of_lt_of_le zero_lt_one (one_le_nwayCoeff_of_lt hB hN hh₁))
    (nwayNormalizer_pos hB hN)]
/-- Moment formula `momentSeq (nwayMeasure B N h) t = W_h(t) / W` (`B, N ≥ 2`). -/
theorem momentSeq_nwayMeasure {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (h t : ℕ) :
    momentSeq (nwayMeasure B N h) t = nwayResidueSum B N h t / nwayNormalizer B N := by
  rw [nwayMeasure_def, momentSeq_discreteMeasure (fun _ ↦ by positivity)
    (nwayWeight_nonneg hB hN h) (summable_nwayWeight_mul_pow hB hN h t),
    nwayResidueSum_apply, ← tsum_div_const]
  congr 1; ext j; rw [nwayWeight_apply]; split_ifs <;> ring
/-- All `N` separator distributions `nwayMeasure B N h` (`h < N`) share all finite moments. -/
theorem momentEquivalent_nwayMeasure {B N h₁ h₂ : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N)
    (hh₁ : h₁ < N) (hh₂ : h₂ < N) : MomentEquivalent (nwayMeasure B N h₁) (nwayMeasure B N h₂) :=
  momentEquivalent_iff.mpr ⟨hasAllMoments_nwayMeasure hB hN h₁,
    hasAllMoments_nwayMeasure hB hN h₂, fun k ↦ by rw [momentSeq_nwayMeasure hB hN h₁ k,
      momentSeq_nwayMeasure hB hN h₂ k, nwayResidueSum_eq_of_lt hB hN hh₁ hh₂ k]⟩
/-- Extended `N`-way separator proposition (`prop:key-prop-2-ext`). -/
theorem nway_separator_extended {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    TendstoLocallyUniformly (nwayFiniteGen B N) (nwayGen B N) atTop ∧
      (∀ h < N, 1 ≤ nwayResidueSum B N h 0 ∧ nwayResidueSum B N h 0 = nwayNormalizer B N ∧
        nwayNormalizer B N < 4) ∧
      (∀ h < N, IsNonnegDist (nwayMeasure B N h) ∧ HasAllMoments (nwayMeasure B N h) ∧
        ∀ j : ℕ, (nwayMeasure B N h).real {(B : ℝ) ^ j} =
          if j % N = h then nwayCoeff B N j / nwayResidueSum B N h 0 else 0) ∧
      (∀ h₁ < N, ∀ h₂ < N, MomentEquivalent (nwayMeasure B N h₁) (nwayMeasure B N h₂)) ∧
      (∀ j : ℕ, ((B : ℝ) ^ nwayExp N j)⁻¹ ≤ nwayCoeff B N j ∧
        nwayCoeff B N j ≤ (2 : ℝ) ^ j * ((B : ℝ) ^ nwayExp N j)⁻¹) ∧
      (∀ j : ℕ, (j : ℤ) - (nwayExp N j : ℤ) ≤ (N : ℤ) - 1 ∧
        ((j : ℤ) - (nwayExp N j : ℤ) = (N : ℤ) - 1 ↔ j ∈ Finset.Icc (N - 1) (2 * N - 2))) :=
  ⟨tendstoLocallyUniformly_nwayFiniteGen hB hN,
    fun h hh ↦ ⟨(nwayResidueSum_zero_eq_nwayNormalizer hB hN hh).symm ▸
      (nwayNormalizer_bounds hB hN).1, nwayResidueSum_zero_eq_nwayNormalizer hB hN hh,
      (nwayNormalizer_bounds hB hN).2⟩,
    fun h hh ↦ ⟨isNonnegDist_nwayMeasure hB hN hh, hasAllMoments_nwayMeasure hB hN h, fun j ↦ by
      rw [nwayMeasure_real_singleton hB hN hh j, nwayWeight_apply,
        nwayResidueSum_zero_eq_nwayNormalizer hB hN hh]⟩,
    fun _ hh₁ _ hh₂ ↦ momentEquivalent_nwayMeasure hB hN hh₁ hh₂, nwayCoeff_bounds hB hN,
    fun j ↦ ⟨nwayExp_sub_le hN j, nwayExp_sub_eq_iff hN j⟩⟩
/-- Main `N`-way residue-class moment-matching separator theorem (`thm:nway-separator`). -/
theorem nway_separator {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    TendstoLocallyUniformly (nwayFiniteGen B N) (nwayGen B N) atTop ∧
      (∀ a : ℕ → ℝ,
        (∀ z : ℂ, HasSum (fun j : ℕ ↦ (a j : ℂ) * z ^ j) (nwayGen B N z)) ↔ a = nwayCoeff B N) ∧
      (1 ≤ nwayNormalizer B N ∧ nwayNormalizer B N < 4) ∧
      (∀ h < N, IsNonnegDist (nwayMeasure B N h) ∧ HasAllMoments (nwayMeasure B N h) ∧
        ∀ j : ℕ, (nwayMeasure B N h).real {(B : ℝ) ^ j} = nwayWeight B N h j) ∧
      (∀ h₁ < N, ∀ h₂ < N, h₁ ≠ h₂ →
        Disjoint {x : ℝ | ∃ j : ℕ, j % N = h₁ ∧ x = (B : ℝ) ^ j}
          {x : ℝ | ∃ j : ℕ, j % N = h₂ ∧ x = (B : ℝ) ^ j} ∧
        nwayMeasure B N h₁ {x : ℝ | ∃ j : ℕ, j % N = h₁ ∧ x = (B : ℝ) ^ j}ᶜ = 0) ∧
      (∀ h₁ < N, ∀ h₂ < N, MomentEquivalent (nwayMeasure B N h₁) (nwayMeasure B N h₂)) ∧
      (∀ j : ℕ, ((B : ℝ) ^ nwayExp N j)⁻¹ ≤ nwayCoeff B N j ∧
        nwayCoeff B N j ≤ (2 : ℝ) ^ j * ((B : ℝ) ^ nwayExp N j)⁻¹) ∧
      (∀ j : ℕ, (j : ℤ) - (nwayExp N j : ℤ) ≤ (N : ℤ) - 1 ∧
        ((j : ℤ) - (nwayExp N j : ℤ) = (N : ℤ) - 1 ↔ j ∈ Finset.Icc (N - 1) (2 * N - 2))) :=
  let ⟨hlu, _, _, hme, hcb, hgap⟩ := nway_separator_extended hB hN
  ⟨hlu, fun _ ↦ ⟨nwayCoeff_unique hB hN, fun h ↦ h ▸ hasSum_nwayGen hB hN⟩,
    nwayNormalizer_bounds hB hN, fun h hh ↦ ⟨isNonnegDist_nwayMeasure hB hN hh,
      hasAllMoments_nwayMeasure hB hN h, nwayMeasure_real_singleton hB hN hh⟩,
    fun _ hh₁ _ hh₂ hne ↦ ⟨(nwayMeasure_support_disjoint hB hN hh₁ hh₂ hne).1,
      (nwayMeasure_support_disjoint hB hN hh₁ hh₂ hne).2.2.2.1⟩, hme, hcb, hgap⟩
/-- The family `{μ_0, ..., μ_{N-1}}` is a nontrivial Stieltjes-type class for `B, N ≥ 2`. -/
theorem isStieltjesTypeClass_nwayMeasure {B N : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) :
    IsStieltjesTypeClass (momentSeq (nwayMeasure B N 0))
      ((fun h : Fin N ↦ nwayMeasure B N h.1) '' Set.univ) :=
  isStieltjesTypeClass_iff.mpr ⟨fun _ ⟨h, _, heq⟩ ↦ heq ▸ mem_momentAmbiguityClass_iff.mpr
    ⟨isNonnegDist_nwayMeasure hB hN h.2, hasAllMoments_nwayMeasure hB hN h.1,
      (momentEquivalent_nwayMeasure hB hN h.2 (by omega)).momentSeq_eq⟩,
    ⟨nwayMeasure B N 0, ⟨⟨0, by omega⟩, mem_univ _, rfl⟩,
      nwayMeasure B N 1, ⟨⟨1, by omega⟩, mem_univ _, rfl⟩,
      nwayMeasure_ne_of_ne hB hN (by omega) (by omega) (by omega)⟩⟩

end Papers.arxiv_2609_31090
