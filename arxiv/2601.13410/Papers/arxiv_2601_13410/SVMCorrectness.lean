module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.Extensions
public import Papers.arxiv_2601_13410.SVMAlgorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer-LP Semantics for Hilbert SVM and Strict Linear Separation

Bridges the computable rational/integer LP builders of `Papers.arxiv_2601_13410.SVMAlgorithm`
with the real geometric dual LP formulations of `Papers.arxiv_2601_13410.SVMFormulation`.

## Main definitions

* `Papers.arxiv_2601_13410.RepresentsSVMInstance`: exact correspondence between a computable
  `HilbertSVMInput` and a geometric `(Ω, pPos, pNeg)` instance.

## Main results

* `Papers.arxiv_2601_13410.mem_LPFeasibility_iff_exists_real`: rational vs. real LP equivalence.
* `Papers.arxiv_2601_13410.clearRatIneq_le_iff`, `Papers.arxiv_2601_13410.clearRatEq_iff`:
  exact denominator-clearing semantics over `ℝ`.
* `Papers.arxiv_2601_13410.buildHilbertLP_feasible_iff`,
  `Papers.arxiv_2601_13410.buildHilbertLP_sol_achievesMargin`: exact integer-LP equivalence and
  solution extraction for repaired Opt. (10).
* `Papers.arxiv_2601_13410.buildStrictSepLP_spec`: exact semantics of the strict separation LP.
-/

public section

namespace Papers.arxiv_2601_13410

open Cslib Cslib.Complexity Cslib.LinearAlgebra Finset Matrix Set Turing.MultiTapeTM
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Part 1: Real-vs-Rational Feasibility and Denominator-Clearing Lemmas -/

/-- A finite integer linear inequality system is feasible over `ℚ` iff it is feasible over `ℝ`. -/
theorem mem_LPFeasibility_iff_exists_real {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) :
    C ∈ LPFeasibility ↔
      ∃ x : Fin n → ℝ, ∀ c ∈ C,
        ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
  rw [LPFeasibility.mem_iff_exists_mulVec_le hn]
  constructor
  · rintro ⟨xq, hxq⟩
    refine ⟨fun j => (xq j : ℝ), fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have h1 := hxq ⟨i, hi⟩
    simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
      LPFeasibility.rhs] at h1
    have h2 : ((∑ j : Fin n, (C[i].coeffs.getD j.val 0 : ℚ) * xq j : ℚ) : ℝ) ≤
        ((C[i].bound : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h2
  · rintro ⟨xR, hxR⟩
    by_contra hno
    obtain ⟨y, hy0, hyA, hyb⟩ :=
      (Matrix.not_exists_mulVec_le_iff
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ))
        (fun i => (LPFeasibility.rhs C i : ℚ))).mp hno
    let yR : Fin C.length → ℝ := fun i => (y i : ℝ)
    have hrow (i : Fin C.length) :
        ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * xR j ≤ (LPFeasibility.rhs C i : ℝ) :=
      hxR C[i.1] (List.getElem_mem i.2)
    have hdot_le :
        ∑ i : Fin C.length, yR i * (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * xR j) ≤
          ∑ i : Fin C.length, yR i * (LPFeasibility.rhs C i : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (by change (0 : ℝ) ≤ (y i : ℝ); exact_mod_cast hy0 i)
    have hlhs :
        ∑ i : Fin C.length, yR i * (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * xR j) =
          0 := by
      have hswap :
          ∑ i : Fin C.length, yR i * (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * xR j) =
            ∑ j : Fin n, (∑ i : Fin C.length,
              yR i * (LPFeasibility.matrix C n i j : ℝ)) * xR j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at hj
      have hjR : ∑ i : Fin C.length, yR i * (LPFeasibility.matrix C n i j : ℝ) = 0 := by
        have : ((∑ i : Fin C.length, y i * (LPFeasibility.matrix C n i j : ℚ) : ℚ) : ℝ) = 0 := by
          exact_mod_cast hj
        simpa only [yR, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this
      rw [hjR, zero_mul]
    have hrhs : ∑ i : Fin C.length, yR i * (LPFeasibility.rhs C i : ℝ) < 0 := by
      simp only [dotProduct] at hyb
      have : ((∑ i : Fin C.length, y i * (LPFeasibility.rhs C i : ℚ) : ℚ) : ℝ) < 0 := by
        exact_mod_cast hyb
      simpa only [yR, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this
    linarith

private theorem dvd_rowDenomProd {l : List ℚ} {q : ℚ} (hq : q ∈ l) : q.den ∣ rowDenomProd l := by
  have hfold : ∀ (xs : List ℚ) (acc : ℕ),
      acc ∣ xs.foldl (fun a r => a * r.den) acc ∧
      ∀ r ∈ xs, r.den ∣ xs.foldl (fun a w => a * w.den) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨dvd_refl _, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (acc * a.den)
      refine ⟨(dvd_mul_right acc a.den).trans h1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (dvd_mul_left r.den acc).trans h1
      · exact h2 r hr
  exact (hfold l 1).2 q hq

private theorem clearEntry_cast {d : ℕ} {q : ℚ} (hdvd : q.den ∣ d) :
    ((q.num * Int.ofNat (d / q.den) : ℤ) : ℚ) = (d : ℚ) * q := by
  have hmul : d / q.den * q.den = d := Nat.div_mul_cancel hdvd
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp [hden0]
  have hmulQ : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by exact_mod_cast hmul
  rw [mul_assoc, hmulQ]

theorem ratSum_eq_sum (l : List ℚ) : ratSum l = l.sum := by
  rw [ratSum_eq_divInt]
  set d := rowDenomProd l
  have hd_pos : 0 < d := rowDenomProd_pos l
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff hd_ne]
  have hsum : ∀ (xs : List ℚ), (∀ q ∈ xs, q.den ∣ d) →
      ((xs.map fun q => q.num * Int.ofNat (d / q.den)).sum : ℚ) = xs.sum * (d : ℚ) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      rw [clearEntry_cast (hxs q List.mem_cons_self),
        ih fun r hr => hxs r (List.mem_cons_of_mem _ hr), mul_comm (d : ℚ) q]
  exact hsum l fun q hq => dvd_rowDenomProd hq

theorem clearRatIneq_le_iff (row : List ℚ) (rhs : ℚ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (clearRatIneq row rhs).coeffs.length,
        ((clearRatIneq row rhs).coeffs.getD j 0 : ℝ) * x j ≤
      ((clearRatIneq row rhs).bound : ℝ) ↔
    ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j ≤ (rhs : ℝ) := by
  set d := rowDenomProd (rhs :: row)
  have hd_pos : 0 < d := rowDenomProd_pos (rhs :: row)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hlen : (clearRatIneq row rhs).coeffs.length = row.length :=
    clearRatIneq_coeffs_length row rhs
  have hlhs : ∑ j ∈ Finset.range (clearRatIneq row rhs).coeffs.length,
        ((clearRatIneq row rhs).coeffs.getD j 0 : ℝ) * x j =
      (d : ℝ) * ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j := by
    rw [hlen, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < row.length := Finset.mem_range.mp hj
    rw [clearRatIneq_coeffs, List.getD_eq_getElem _ _ (by simp [hj_lt]), List.getElem_map,
      List.getD_eq_getElem _ _ hj_lt]
    have hq_cast : ((row[j].num * Int.ofNat (d / row[j].den) : ℤ) : ℝ) =
      (d : ℝ) * (row[j] : ℝ) := by
      have hQ := clearEntry_cast
        (dvd_rowDenomProd (List.mem_cons_of_mem rhs (List.getElem_mem hj_lt)))
      have hR : ((((row[j].num * Int.ofNat (d / row[j].den) : ℤ) : ℚ) : ℝ)) =
          (((d : ℚ) * row[j] : ℚ) : ℝ) := congrArg Rat.cast hQ
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using hR
    rw [hq_cast, mul_assoc]
  have hrhs : ((clearRatIneq row rhs).bound : ℝ) = (d : ℝ) * (rhs : ℝ) := by
    have hQ := clearEntry_cast (dvd_rowDenomProd (List.mem_cons_self (a := rhs) (l := row)))
    have hR : ((((rhs.num * Int.ofNat (d / rhs.den) : ℤ) : ℚ) : ℝ)) =
        (((d : ℚ) * rhs : ℚ) : ℝ) := congrArg Rat.cast hQ
    rw [clearRatIneq_bound]
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using hR
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hdR_pos]

theorem clearRatEq_iff (row : List ℚ) (rhs : ℚ) (x : ℕ → ℝ) :
    (∀ c ∈ clearRatEq row rhs,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
    ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j = (rhs : ℝ) := by
  rw [clearRatEq_eq_pair]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hneg : ∑ j ∈ Finset.range ((clearRatIneq row rhs).coeffs.map (- ·)).length,
        (((clearRatIneq row rhs).coeffs.map (- ·)).getD j 0 : ℝ) * x j =
      -(∑ j ∈ Finset.range (clearRatIneq row rhs).coeffs.length,
        ((clearRatIneq row rhs).coeffs.getD j 0 : ℝ) * x j) := by
    rw [List.length_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < (clearRatIneq row rhs).coeffs.length := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simp [hj_lt]), List.getElem_map,
      List.getD_eq_getElem _ _ hj_lt, Int.cast_neg, neg_mul]
  rw [hneg, Int.cast_neg, neg_le_neg_iff]
  have h1 := clearRatIneq_le_iff row rhs x
  have h2 : ((clearRatIneq row rhs).bound : ℝ) ≤
      ∑ j ∈ Finset.range (clearRatIneq row rhs).coeffs.length,
        ((clearRatIneq row rhs).coeffs.getD j 0 : ℝ) * x j ↔
      (rhs : ℝ) ≤ ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j := by
    set d := rowDenomProd (rhs :: row)
    have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (rowDenomProd_pos _)
    have hlen : (clearRatIneq row rhs).coeffs.length = row.length :=
      clearRatIneq_coeffs_length row rhs
    have hlhs : ∑ j ∈ Finset.range (clearRatIneq row rhs).coeffs.length,
          ((clearRatIneq row rhs).coeffs.getD j 0 : ℝ) * x j =
        (d : ℝ) * ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j := by
      rw [hlen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < row.length := Finset.mem_range.mp hj
      rw [clearRatIneq_coeffs, List.getD_eq_getElem _ _ (by simp [hj_lt]), List.getElem_map,
        List.getD_eq_getElem _ _ hj_lt]
      have hQ := clearEntry_cast
        (dvd_rowDenomProd (List.mem_cons_of_mem rhs (List.getElem_mem hj_lt)))
      have hR : ((((row[j].num * Int.ofNat (d / row[j].den) : ℤ) : ℚ) : ℝ)) =
          (((d : ℚ) * row[j] : ℚ) : ℝ) := congrArg Rat.cast hQ
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at hR
      rw [hR, mul_assoc]
    have hrhs : ((clearRatIneq row rhs).bound : ℝ) = (d : ℝ) * (rhs : ℝ) := by
      have hQ := clearEntry_cast (dvd_rowDenomProd (List.mem_cons_self (a := rhs) (l := row)))
      have hR : ((((rhs.num * Int.ofNat (d / rhs.den) : ℤ) : ℚ) : ℝ)) =
          (((d : ℚ) * rhs : ℚ) : ℝ) := congrArg Rat.cast hQ
      rw [clearRatIneq_bound]
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using hR
    rw [hlhs, hrhs, mul_le_mul_iff_right₀ hdR_pos]
  rw [h1, h2]
  exact ⟨fun ⟨a, b⟩ => le_antisymm a b, fun h => ⟨h.le, h.ge⟩⟩

theorem sum_range_append (a b : List ℚ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (a ++ b).length, ((a ++ b).getD j 0 : ℝ) * x j =
      (∑ j ∈ Finset.range a.length, (a.getD j 0 : ℝ) * x j) +
      (∑ j ∈ Finset.range b.length, (b.getD j 0 : ℝ) * x (a.length + j)) := by
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hj)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right a.length j), Nat.add_sub_cancel_left]

theorem sum_range_cons (q : ℚ) (b : List ℚ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (q :: b).length, ((q :: b).getD j 0 : ℝ) * x j =
      (q : ℝ) * x 0 + ∑ j ∈ Finset.range b.length, (b.getD j 0 : ℝ) * x (j + 1) := by
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]

private theorem sum_range_flatten_sq (m : ℕ) (f : ℕ → ℕ → ℚ) (x : ℕ → ℝ) :
    let L := ((List.range m).map fun j => (List.range m).map fun k => f j k).flatten
    L.length = m * m ∧
    ∑ idx ∈ Finset.range L.length, (L.getD idx 0 : ℝ) * x idx =
      ∑ j : Fin m, ∑ k : Fin m, (f j.val k.val : ℝ) * x (j.val * m + k.val) := by
  have hgen : ∀ (r : ℕ),
      let L := ((List.range r).map fun j => (List.range m).map fun k => f j k).flatten
      L.length = r * m ∧
      ∑ idx ∈ Finset.range L.length, (L.getD idx 0 : ℝ) * x idx =
        ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range m, (f j k : ℝ) * x (j * m + k) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hflat : ((List.range (r + 1)).map fun j => (List.range m).map fun k => f j k).flatten =
          ((List.range r).map fun j => (List.range m).map fun k => f j k).flatten ++
            (List.range m).map fun k => f r k := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton]
      rw [hflat]
      refine ⟨by rw [List.length_append, ih.1, List.length_map, List.length_range]; ring, ?_⟩
      rw [sum_range_append, ih.2, ih.1, Finset.sum_range_succ]
      congr 1
      rw [List.length_map, List.length_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hk]), List.getElem_map,
        List.getElem_range]
  obtain ⟨h1, h2⟩ := hgen m
  refine ⟨h1, h2.trans ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin m, (f j k.val : ℝ) * x (j * m + k.val))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => (f j k : ℝ) * x (j * m + k))]

/-! ### Part 2: `RepresentsSVMInstance` and Exact LP Equivalence -/

/-- Exact correspondence between a computable `HilbertSVMInput` and a geometric polytope SVM
instance `(Ω, pPos, pNeg)`. -/
@[expose] def RepresentsSVMInstance (I : HilbertSVMInput) (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)) : Prop :=
  I.dim = d ∧
  I.hyperplanes.length = m ∧
  I.posPoints.length = nPos ∧
  I.negPoints.length = nNeg ∧
  (∀ (j : Fin m) (t : Fin d), ((I.hyperplanes.getD j.val ([], 0)).1.getD t.val 0 : ℝ) =
    (Ω.planes j).normal t) ∧
  (∀ j : Fin m, ((I.hyperplanes.getD j.val ([], 0)).2 : ℝ) = (Ω.planes j).offset) ∧
  (∀ (i : Fin nPos) (t : Fin d), ((I.posPoints.getD i.val []).getD t.val 0 : ℝ) = pPos i t) ∧
  (∀ (j : Fin nNeg) (t : Fin d), ((I.negPoints.getD j.val []).getD t.val 0 : ℝ) = pNeg j t)

theorem ratEval_eq_eval {I : HilbertSVMInput} {Ω : PolytopeDomain d m}
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg) (j : Fin m)
    {pt : List ℚ} {p : EuclideanSpace ℝ (Fin d)}
    (hpt : ∀ t : Fin d, (pt.getD t.val 0 : ℝ) = p t) :
    (ratEval I.dim (I.hyperplanes.getD j.val ([], 0)) pt : ℝ) = (Ω.planes j).eval p := by
  rw [ratEval_eq_ratSum_add, ratSum_eq_sum, Rat.cast_add, hrep.2.2.2.2.2.1 j, hrep.1,
    Hyperplane.eval_eq, ← dotProduct_eq_inner]
  congr 1
  have hsum : ∀ (k : ℕ) (f : ℕ → ℚ),
      (((List.range k).map f).sum : ℝ) = ∑ t ∈ Finset.range k, (f t : ℝ) := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Rat.cast_add, ih, Finset.sum_range_succ]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, Rat.cast_mul]
  refine Finset.sum_congr rfl fun t _ => by rw [hrep.2.2.2.2.1 j t, hpt t]

/-- Real-solution characterization of `buildHilbertLP I ρ`: a vector `x : ℕ → ℝ` satisfies every
inequality of `buildHilbertLP I ρ` iff `(w, c, yPos, yNeg)` read from `x` witnesses
`RepairedDualLPFeasible Ω pPos pNeg ⟨0, hnPos⟩ ⟨0, hnNeg⟩ r` where `e^{2r} = ρ`. -/
private theorem buildHilbertLP_sat_iff {I : HilbertSVMInput} {Ω : PolytopeDomain d m}
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {ρ : ℚ} {r : ℝ} (hρ : Real.exp (2 * r) = (ρ : ℝ))
    (x : ℕ → ℝ) :
    (∀ c ∈ buildHilbertLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
    (let w : Fin d → ℝ := fun t => x t.val
     let c : ℝ := x d
     let yPos : Fin nPos → OffDiag m → ℝ :=
       fun i jk => x (d + 1 + i.val * (m * m) + jk.1.1.val * m + jk.1.2.val)
     let yNeg : Fin nNeg → OffDiag m → ℝ :=
       fun i jk => x (d + 1 + (nPos + i.val) * (m * m) + jk.1.1.val * m + jk.1.2.val)
     w ⬝ᵥ ((pPos ⟨0, hnPos⟩).ofLp - (pNeg ⟨0, hnNeg⟩).ofLp) = 1 ∧
     (∀ i : Fin nPos, ∀ j k : Fin m,
       0 ≤ x (d + 1 + i.val * (m * m) + j.val * m + k.val)) ∧
     (∀ i : Fin nNeg, ∀ j k : Fin m,
       0 ≤ x (d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val)) ∧
     (∀ i : Fin nPos,
       yPos i ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
       hilbertBallVec Ω (pPos i) r ⬝ᵥ yPos i ≤ c) ∧
     (∀ j : Fin nNeg,
       yNeg j ᵥ* hilbertBallMatrix Ω (pNeg j) r = -w ∧
       hilbertBallVec Ω (pNeg j) r ⬝ᵥ yNeg j ≤ -c)) := by
  obtain ⟨hd_eq, hm_eq, hnP_eq, hnN_eq, hw_eq, hc_eq, hP_eq, hN_eq⟩ := hrep
  have hrep' : RepresentsSVMInstance I Ω pPos pNeg :=
    ⟨hd_eq, hm_eq, hnP_eq, hnN_eq, hw_eq, hc_eq, hP_eq, hN_eq⟩
  -- Helper evaluating a block row `wPart ++ cVal :: (padLeft ++ yBlock)`.
  have hblock_eval (sgnW : Option (Fin d × ℚ)) (cVal : ℚ) (padLen : ℕ) (f : ℕ → ℕ → ℚ) :
      let wPart := match sgnW with
        | none => (List.range d).map (fun _ => (0 : ℚ))
        | some (t, s) => (List.range d).map fun col => if col == t.val then s else 0
      let padLeft := (List.range padLen).map (fun _ => (0 : ℚ))
      let yBlock := ((List.range m).map fun j => (List.range m).map fun k => f j k).flatten
      let row := wPart ++ cVal :: (padLeft ++ yBlock)
      ∑ idx ∈ Finset.range row.length, (row.getD idx 0 : ℝ) * x idx =
        (match sgnW with | none => 0 | some (t, s) => (s : ℝ) * x t.val) +
        (cVal : ℝ) * x d +
        ∑ j : Fin m, ∑ k : Fin m, (f j.val k.val : ℝ) * x (d + 1 + padLen + j.val * m + k.val) := by
    intro wPart padLeft yBlock row
    have hwlen : wPart.length = d := by cases sgnW <;> simp [wPart]
    have hplen : padLeft.length = padLen := by simp [padLeft]
    have hwsum : ∑ j ∈ Finset.range wPart.length, (wPart.getD j 0 : ℝ) * x j =
        match sgnW with | none => 0 | some (t, s) => (s : ℝ) * x t.val := by
      cases sgnW with
      | none =>
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < d := hwlen ▸ Finset.mem_range.mp hj
        rw [List.getD_eq_getElem _ _ (by simp [wPart, hlt])]; simp [wPart]
      | some ts =>
        rcases ts with ⟨t, s⟩
        rw [hwlen, Finset.sum_eq_single t.val]
        · rw [List.getD_eq_getElem _ _ (by simp [wPart, t.isLt])]; simp [wPart]
        · intro j hj hne
          have hlt : j < d := Finset.mem_range.mp hj
          rw [List.getD_eq_getElem _ _ (by simp [wPart, hlt])]; simp [wPart, hne]
        · intro h; exact (h (Finset.mem_range.mpr t.isLt)).elim
    have hpsum : ∑ j ∈ Finset.range padLeft.length,
        (padLeft.getD j 0 : ℝ) * x (d + (j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : j < padLen := hplen ▸ Finset.mem_range.mp hj
      rw [List.getD_eq_getElem _ _ (by simp [padLeft, hlt])]; simp [padLeft]
    have hflat := (sum_range_flatten_sq m f fun idx => x (d + 1 + padLen + idx)).2
    have hrew : ∑ idx ∈ Finset.range row.length, (row.getD idx 0 : ℝ) * x idx =
        (∑ j ∈ Finset.range wPart.length, (wPart.getD j 0 : ℝ) * x j) +
        (cVal : ℝ) * x d +
        (∑ j ∈ Finset.range padLeft.length, (padLeft.getD j 0 : ℝ) * x (d + (j + 1))) +
        (∑ idx ∈ Finset.range yBlock.length, (yBlock.getD idx 0 : ℝ) * x (d + 1 + padLen +
          idx)) := by
      simp only [row]
      rw [sum_range_append, hwlen, sum_range_cons (x := fun idx => x (d + idx)), add_zero,
        sum_range_append (x := fun idx => x (d + (idx + 1))), hplen]
      have heq1 : ∑ idx ∈ Finset.range yBlock.length,
            (yBlock.getD idx 0 : ℝ) * x (d + (padLen + idx + 1)) =
          ∑ idx ∈ Finset.range yBlock.length,
            (yBlock.getD idx 0 : ℝ) * x (d + 1 + padLen + idx) :=
        Finset.sum_congr rfl fun idx _ => by congr 2; omega
      rw [heq1]; ring
    rw [hrew, hwsum, hpsum, add_zero, hflat]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by congr 2; omega
  -- Helper equating the `Fin m × Fin m` guarded sum with `OffDiag m` dot product.
  have hsum_offDiag (g : Fin m → Fin m → ℝ) (y : Fin m → Fin m → ℝ) :
      (∑ j : Fin m, ∑ k : Fin m, (if j.val = k.val then (0 : ℝ) else g j k) * y j k) =
      ∑ jk : OffDiag m, g jk.1.1 jk.1.2 * y jk.1.1 jk.1.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have h1 : ∑ p : Fin m × Fin m, (if p.1.val = p.2.val then (0 : ℝ) else g p.1 p.2) * y p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2), g p.1 p.2 * y p.1 p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2
      · simp [h]
      · have hval : p.1.val ≠ p.2.val := fun hv => h (Fin.ext hv)
        simp [h, hval]
    rw [h1]
    exact Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2)
      (p := fun p : Fin m × Fin m => p.1 ≠ p.2) (fun p => by simp)
      (fun p => g p.1 p.2 * y p.1 p.2)
  -- Helper for nonnegativity rows `unitIntVec numVars (d + 1 + idx) (-1) ≤ 0`.
  have hnonneg_iff :
      (∀ idx < (nPos + nNeg) * (m * m),
        ∑ j ∈ Finset.range (unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)).length,
          ((unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)).getD j 0 : ℝ) * x j ≤
            0) ↔
      (∀ i : Fin nPos, ∀ j k : Fin m, 0 ≤ x (d + 1 + i.val * (m * m) + j.val * m + k.val)) ∧
      (∀ i : Fin nNeg, ∀ j k : Fin m, 0 ≤
        x (d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val)) := by
    have hrow (idx : ℕ) (hidx : idx < (nPos + nNeg) * (m * m)) :
        ∑ j ∈ Finset.range (unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)).length,
          ((unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)).getD j 0 : ℝ) * x j =
        -x (d + 1 + idx) := by
      have hlen : (unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)).length =
          d + 1 + (nPos + nNeg) * (m * m) := unitIntVec_length _ _ _
      rw [hlen, Finset.sum_eq_single (d + 1 + idx)]
      · rw [unitIntVec_getD]
        simp [(by omega : d + 1 + idx < d + 1 + (nPos + nNeg) * (m * m))]
      · intro j hj hne
        have hlt : j < d + 1 + (nPos + nNeg) * (m * m) := Finset.mem_range.mp hj
        rw [unitIntVec_getD]; simp [hlt, hne]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    constructor
    · intro h
      refine ⟨fun i j k => ?_, fun i j k => ?_⟩
      · have hidx : i.val * (m * m) + j.val * m + k.val < (nPos + nNeg) * (m * m) := by
          have h1 : j.val * m + k.val < m * m := by
            have : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
            linarith [k.isLt]
          have h2 : (i.val + 1) * (m * m) ≤ (nPos + nNeg) * (m * m) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        have h1 := h _ hidx
        rw [hrow _ hidx] at h1
        have heq : d + 1 + (i.val * (m * m) + j.val * m + k.val) =
            d + 1 + i.val * (m * m) + j.val * m + k.val := by omega
        rw [heq] at h1; linarith
      · have hidx : (nPos + i.val) * (m * m) + j.val * m + k.val < (nPos + nNeg) * (m * m) := by
          have h1 : j.val * m + k.val < m * m := by
            have : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
            linarith [k.isLt]
          have h2 : (nPos + i.val + 1) * (m * m) ≤ (nPos + nNeg) * (m * m) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        have h1 := h _ hidx
        rw [hrow _ hidx] at h1
        have heq : d + 1 + ((nPos + i.val) * (m * m) + j.val * m + k.val) =
            d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val := by omega
        rw [heq] at h1; linarith
    · rintro ⟨hP, hN⟩ idx hidx
      rw [hrow idx hidx]
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hidx; simp at hidx
      have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
      set q := idx / (m * m)
      set rem := idx % (m * m)
      set j := rem / m
      set k := rem % m
      have hq_lt : q < nPos + nNeg := Nat.div_lt_of_lt_mul (by linarith)
      have hrem_lt : rem < m * m := Nat.mod_lt _ hm2_pos
      have hj_lt : j < m := Nat.div_lt_of_lt_mul (by linarith)
      have hk_lt : k < m := Nat.mod_lt _ hm_pos
      have hidx_eq : idx = q * (m * m) + j * m + k := by
        have h1 : idx = m * m * q + rem := (Nat.div_add_mod idx (m * m)).symm
        have h2 : rem = m * j + k := (Nat.div_add_mod rem m).symm
        linarith
      by_cases hqP : q < nPos
      · have hge := hP ⟨q, hqP⟩ ⟨j, hj_lt⟩ ⟨k, hk_lt⟩
        have heq : d + 1 + idx = d + 1 + q * (m * m) + j * m + k := by omega
        rw [heq]; linarith
      · have hge := hN ⟨q - nPos, by omega⟩ ⟨j, hj_lt⟩ ⟨k, hk_lt⟩
        have heq : d + 1 + idx = d + 1 + (nPos + (q - nPos)) * (m * m) + j * m + k := by
          rw [Nat.add_sub_of_le (not_lt.mp hqP)]; omega
        rw [heq]; linarith
  -- Decompose membership in `buildHilbertLP I ρ`.
  rw [buildHilbertLP_eq_append]
  simp only [List.mem_append, hd_eq, hm_eq, hnP_eq, hnN_eq]
  have hnorm_iff :
      (∀ c ∈ clearRatEq ((List.range d).map fun t =>
          (I.posPoints.getD 0 []).getD t 0 - (I.negPoints.getD 0 []).getD t 0) 1,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (fun t : Fin d => x t.val) ⬝ᵥ ((pPos ⟨0, hnPos⟩).ofLp - (pNeg ⟨0, hnNeg⟩).ofLp) = 1 := by
    rw [clearRatEq_iff]
    simp only [List.length_map, List.length_range, Rat.cast_one, dotProduct, Pi.sub_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∑ t : Fin d,
          ((((List.range d).map fun k =>
            (I.posPoints.getD 0 []).getD k 0 -
              (I.negPoints.getD 0 []).getD k 0).getD t.val 0 : ℚ) : ℝ) * x t.val =
        ∑ t : Fin d, x t.val * (pPos ⟨0, hnPos⟩ t - pNeg ⟨0, hnNeg⟩ t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_range,
        Rat.cast_sub, hP_eq ⟨0, hnPos⟩ t, hN_eq ⟨0, hnNeg⟩ t, mul_comm]
    rw [hcongr]
  -- Helper for each positive / negative block.
  have hpoint_block (p : EuclideanSpace ℝ (Fin d)) (pt : List ℚ)
      (hpt : ∀ t : Fin d, (pt.getD t.val 0 : ℝ) = p t) (padLen : ℕ) (sgn : ℚ)
      (hsgn : (sgn : ℝ) = -1 ∨ (sgn : ℝ) = 1) :
      let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) pt
      let padLeft := (List.range padLen).map (fun _ => (0 : ℚ))
      let normalEqs := ((List.range d).map fun t =>
        let wPart := (List.range d).map fun col => if col == t then sgn else 0
        let yBlock := ((List.range m).map fun j =>
          (List.range m).map fun k =>
            if j == k then (0 : ℚ)
            else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).1.getD t 0 -
                 evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
        clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
      let offsetIneq :=
        let wPart := (List.range d).map (fun _ => (0 : ℚ))
        let yBlock := ((List.range m).map fun j =>
          (List.range m).map fun k =>
            if j == k then (0 : ℚ)
            else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).2 -
                 evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).2).flatten
        clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0
      (∀ c ∈ offsetIneq :: normalEqs,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (let y : OffDiag m → ℝ := fun jk => x (d + 1 + padLen + jk.1.1.val * m + jk.1.2.val)
       y ᵥ* hilbertBallMatrix Ω p r = (-(sgn : ℝ)) • (fun t : Fin d => x t.val) ∧
       hilbertBallVec Ω p r ⬝ᵥ y ≤ (-(sgn : ℝ)) * x d) := by
    intro evals padLeft normalEqs offsetIneq
    have hev (j : Fin m) : (evals.getD j.val 0 : ℝ) = (Ω.planes j).eval p := by
      simp only [evals]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      have hrat := ratEval_eq_eval hrep' j hpt
      rwa [hd_eq] at hrat
    have hoff_iff :
        (∑ j ∈ Finset.range offsetIneq.coeffs.length,
          (offsetIneq.coeffs.getD j 0 : ℝ) * x j ≤ (offsetIneq.bound : ℝ)) ↔
        hilbertBallVec Ω p r ⬝ᵥ (fun jk : OffDiag m => x (d + 1 + padLen + jk.1.1.val * m +
          jk.1.2.val)) ≤
          (-(sgn : ℝ)) * x d := by
      rw [clearRatIneq_le_iff, hblock_eval none sgn padLen]
      simp only [zero_add, Rat.cast_zero]
      have hsum_eq : (∑ j : Fin m, ∑ k : Fin m,
          ((if j.val == k.val then (0 : ℚ)
            else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).2 -
                 evals.getD j.val 0 * (I.hyperplanes.getD k.val ([], 0)).2 : ℚ) : ℝ) *
            x (d + 1 + padLen + j.val * m + k.val)) =
          hilbertBallVec Ω p r ⬝ᵥ
            (fun jk : OffDiag m => x (d + 1 + padLen + jk.1.1.val * m + jk.1.2.val)) := by
        have hstep : (∑ j : Fin m, ∑ k : Fin m,
            ((if j.val == k.val then (0 : ℚ)
              else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).2 -
                   evals.getD j.val 0 * (I.hyperplanes.getD k.val ([], 0)).2 : ℚ) : ℝ) *
              x (d + 1 + padLen + j.val * m + k.val)) =
            ∑ j : Fin m, ∑ k : Fin m,
              (if j.val = k.val then (0 : ℝ) else Ω.hilbertBallOffset p r j k) *
                x (d + 1 + padLen + j.val * m + k.val) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases hjk : j.val = k.val
          · simp [hjk]
          · simp only [beq_iff_eq, hjk, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, hev j, hev k,
              hc_eq j, hc_eq k, ← hρ, PolytopeDomain.hilbertBallOffset_eq]
        rw [hstep, hsum_offDiag]
        rfl
      rw [hsum_eq]
      constructor <;> intro h <;> linarith
    have hnorm_eqs_iff :
        (∀ c ∈ normalEqs,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
        (fun jk : OffDiag m => x (d + 1 + padLen + jk.1.1.val * m + jk.1.2.val)) ᵥ*
          hilbertBallMatrix Ω p r = (-(sgn : ℝ)) • (fun t : Fin d => x t.val) := by
      simp only [normalEqs, List.mem_flatten, List.mem_map, List.mem_range]
      constructor
      · intro h
        funext t
        have ht : ∀ c ∈ clearRatEq _ 0,
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) :=
          fun c hc => h c ⟨_, ⟨t.val, t.isLt, rfl⟩, hc⟩
        rw [clearRatEq_iff, hblock_eval (some (t, sgn)) 0 padLen] at ht
        simp only [Rat.cast_zero, zero_mul, add_zero] at ht
        have hsum_eq : (∑ j : Fin m, ∑ k : Fin m,
            ((if j.val == k.val then (0 : ℚ)
              else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).1.getD t.val 0 -
                   evals.getD j.val 0 * (I.hyperplanes.getD k.val ([],
                     0)).1.getD t.val 0 : ℚ) : ℝ) *
              x (d + 1 + padLen + j.val * m + k.val)) =
            ((fun jk : OffDiag m => x (d + 1 + padLen + jk.1.1.val * m + jk.1.2.val)) ᵥ*
              hilbertBallMatrix Ω p r) t := by
          have hstep : (∑ j : Fin m, ∑ k : Fin m,
              ((if j.val == k.val then (0 : ℚ)
                else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).1.getD t.val 0 -
                     evals.getD j.val 0 * (I.hyperplanes.getD k.val ([],
                       0)).1.getD t.val 0 : ℚ) : ℝ) *
                x (d + 1 + padLen + j.val * m + k.val)) =
              ∑ j : Fin m, ∑ k : Fin m,
                (if j.val = k.val then (0 : ℝ) else Ω.hilbertBallNormal p r j k t) *
                  x (d + 1 + padLen + j.val * m + k.val) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            by_cases hjk : j.val = k.val
            · simp [hjk]
            · simp only [beq_iff_eq, hjk, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, hev j, hev k,
                hw_eq j t, hw_eq k t, ← hρ, PolytopeDomain.hilbertBallNormal_eq, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul]
          rw [hstep, hsum_offDiag]
          simp only [vecMul, dotProduct, hilbertBallMatrix_apply]
          exact Finset.sum_congr rfl fun jk _ => mul_comm _ _
        rw [hsum_eq] at ht
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      · intro h c ⟨_, ⟨tVal, htVal, rfl⟩, hc⟩
        have hteq := congrFun h ⟨tVal, htVal⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hteq
        refine (clearRatEq_iff _ 0 x).mpr ?_ c hc
        rw [hblock_eval (some (⟨tVal, htVal⟩, sgn)) 0 padLen]
        simp only [Rat.cast_zero, zero_mul, add_zero]
        have hsum_eq : (∑ j : Fin m, ∑ k : Fin m,
            ((if j.val == k.val then (0 : ℚ)
              else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).1.getD tVal 0 -
                   evals.getD j.val 0 * (I.hyperplanes.getD k.val ([],
                     0)).1.getD tVal 0 : ℚ) : ℝ) *
              x (d + 1 + padLen + j.val * m + k.val)) =
            ((fun jk : OffDiag m => x (d + 1 + padLen + jk.1.1.val * m + jk.1.2.val)) ᵥ*
              hilbertBallMatrix Ω p r) ⟨tVal, htVal⟩ := by
          have hstep : (∑ j : Fin m, ∑ k : Fin m,
              ((if j.val == k.val then (0 : ℚ)
                else ρ * evals.getD k.val 0 * (I.hyperplanes.getD j.val ([], 0)).1.getD tVal 0 -
                     evals.getD j.val 0 * (I.hyperplanes.getD k.val ([],
                       0)).1.getD tVal 0 : ℚ) : ℝ) *
                x (d + 1 + padLen + j.val * m + k.val)) =
              ∑ j : Fin m, ∑ k : Fin m,
                (if j.val = k.val then (0 : ℝ) else Ω.hilbertBallNormal p r j k ⟨tVal, htVal⟩) *
                  x (d + 1 + padLen + j.val * m + k.val) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            by_cases hjk : j.val = k.val
            · simp [hjk]
            · simp only [beq_iff_eq, hjk, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, hev j, hev k,
                hw_eq j ⟨tVal, htVal⟩, hw_eq k ⟨tVal, htVal⟩, ← hρ,
                PolytopeDomain.hilbertBallNormal_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hstep, hsum_offDiag]
          simp only [vecMul, dotProduct, hilbertBallMatrix_apply]
          exact Finset.sum_congr rfl fun jk _ => mul_comm _ _
        rw [hsum_eq, hteq]; linarith
    rw [List.forall_mem_cons, hoff_iff, hnorm_eqs_iff, and_comm]
  -- Combine all four parts (`normEq`, `nonnegRows`, `posRows`, `negRows`).
  have hnonneg2 : (∀ c ∈ (List.range ((nPos + nNeg) * (m * m))).map
      (fun idx => LinearInequality.mk
        (unitIntVec (d + 1 + (nPos + nNeg) * (m * m)) (d + 1 + idx) (-1)) 0),
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (∀ i : Fin nPos, ∀ j k : Fin m, 0 ≤ x (d + 1 + i.val * (m * m) + j.val * m + k.val)) ∧
      (∀ i : Fin nNeg, ∀ j k : Fin m, 0 ≤
        x (d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val)) := by
    rw [← hnonneg_iff]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Int.cast_zero]
  conv_lhs => simp only [or_imp, forall_and, hnorm_iff, hnonneg2]
  constructor
  · rintro ⟨⟨⟨h1, h2a, h2b⟩, h3⟩, h4⟩
    refine ⟨h1, h2a, h2b, fun i => ?_, fun i => ?_⟩
    · have hi := (hpoint_block (pPos i) (I.posPoints.getD i.val []) (hP_eq i)
        (i.val * (m * m)) (-1) (Or.inl (by norm_num))).mp fun c hc =>
          h3 c (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩,
            hc⟩)
      simpa only [Rat.cast_neg, Rat.cast_one, neg_neg, one_smul, one_mul] using hi
    · have hi := (hpoint_block (pNeg i) (I.negPoints.getD i.val []) (hN_eq i)
        ((nPos + i.val) * (m * m)) 1 (Or.inr (by norm_num))).mp fun c hc =>
          h4 c (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩,
            hc⟩)
      simpa only [Rat.cast_one, neg_one_smul, neg_one_mul] using hi
  · rintro ⟨h1, h2a, h2b, h3, h4⟩
    refine ⟨⟨⟨h1, h2a, h2b⟩, fun c hc => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨_, hmem, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨iVal, hiVal, rfl⟩ := List.mem_map.mp hmem
      have hiLt : iVal < nPos := List.mem_range.mp hiVal
      have hi := (hpoint_block (pPos ⟨iVal, hiLt⟩) (I.posPoints.getD iVal [])
        (hP_eq ⟨iVal, hiLt⟩) (iVal * (m * m)) (-1) (Or.inl (by norm_num))).mpr
        (by simpa only [Rat.cast_neg, Rat.cast_one, neg_neg, one_smul, one_mul] using
          h3 ⟨iVal, hiLt⟩)
      exact hi c hc
    · obtain ⟨_, hmem, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨iVal, hiVal, rfl⟩ := List.mem_map.mp hmem
      have hiLt : iVal < nNeg := List.mem_range.mp hiVal
      have hi := (hpoint_block (pNeg ⟨iVal, hiLt⟩) (I.negPoints.getD iVal [])
        (hN_eq ⟨iVal, hiLt⟩) ((nPos + iVal) * (m * m)) 1 (Or.inr (by norm_num))).mpr
        (by simpa only [Rat.cast_one, neg_one_smul, neg_one_mul] using h4 ⟨iVal, hiLt⟩)
      exact hi c hc

/-- Length bound for all coefficient lists in `buildHilbertLP I ρ`. -/
private theorem buildHilbertLP_coeffs_length_le (I : HilbertSVMInput) (ρ : ℚ) :
    let numVars := I.dim + 1 + (I.posPoints.length + I.negPoints.length) *
      (I.hyperplanes.length * I.hyperplanes.length)
    ∀ c ∈ buildHilbertLP I ρ, c.coeffs.length ≤ numVars := by
  intro numVars c hc
  rw [buildHilbertLP_eq_append] at hc
  simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hc
  have hflat_len (k : ℕ) (f : ℕ → ℕ → ℚ) :
      ((List.range k).map fun j => (List.range k).map fun l => f j l).flatten.length = k * k :=
    (sum_range_flatten_sq k f (fun _ => 0)).1
  rcases hc with ((hc | ⟨idx, _, rfl⟩) | ⟨_, ⟨i, hi, rfl⟩, hc⟩) | ⟨_, ⟨i, hi, rfl⟩, hc⟩
  · rw [clearRatEq_coeffs_length hc]; simp [numVars]; omega
  · rw [unitIntVec_length]
  · simp only [List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨_, ⟨t, _, rfl⟩, hc⟩
    · rw [clearRatIneq_coeffs_length]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
        hflat_len]
      have hle : (i + 1) * (I.hyperplanes.length * I.hyperplanes.length) ≤
          (I.posPoints.length + I.negPoints.length) *
            (I.hyperplanes.length * I.hyperplanes.length) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [numVars] at *; linarith
    · rw [clearRatEq_coeffs_length hc]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
        hflat_len]
      have hle : (i + 1) * (I.hyperplanes.length * I.hyperplanes.length) ≤
          (I.posPoints.length + I.negPoints.length) *
            (I.hyperplanes.length * I.hyperplanes.length) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [numVars] at *; linarith
  · simp only [List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨_, ⟨t, _, rfl⟩, hc⟩
    · rw [clearRatIneq_coeffs_length]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
        hflat_len]
      have hle : (I.posPoints.length + i + 1) * (I.hyperplanes.length * I.hyperplanes.length) ≤
          (I.posPoints.length + I.negPoints.length) *
            (I.hyperplanes.length * I.hyperplanes.length) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [numVars] at *; linarith
    · rw [clearRatEq_coeffs_length hc]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
        hflat_len]
      have hle : (I.posPoints.length + i + 1) * (I.hyperplanes.length * I.hyperplanes.length) ≤
          (I.posPoints.length + I.negPoints.length) *
            (I.hyperplanes.length * I.hyperplanes.length) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [numVars] at *; linarith

/-- **Exact LP equivalence for `buildHilbertLP`**: for `ρ > 1` and `r = (1/2) log ρ > 0`,
`buildHilbertLP I ρ ∈ LPFeasibility ↔ ∃ K, AchievesMargin Ω pPos pNeg K r`. -/
theorem buildHilbertLP_feasible_iff {I : HilbertSVMInput} {Ω : PolytopeDomain d m} (hm : 2 ≤ m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {ρ : ℚ} (hρ1 : 1 < ρ) :
    buildHilbertLP I ρ ∈ LPFeasibility ↔
      ∃ K : Hyperplane d, AchievesMargin Ω pPos pNeg K ((1 / 2) * Real.log (ρ : ℝ)) := by
  set r : ℝ := (1 / 2) * Real.log (ρ : ℝ)
  have hρR : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hr_pos : 0 < r := mul_pos (by norm_num) (Real.log_pos hρR)
  have hexp : Real.exp (2 * r) = (ρ : ℝ) := by
    simp only [r]; rw [show 2 * (1 / 2 * Real.log (ρ : ℝ)) = Real.log (ρ : ℝ) by ring,
      Real.exp_log (by linarith)]
  rw [← repairedDualLPFeasible_iff_exists_achievesMargin Ω hm hPos hNeg ⟨0, hnPos⟩ ⟨0,
    hnNeg⟩ hr_pos]
  set N := d + 1 + (nPos + nNeg) * (m * m)
  have hlen : ∀ c ∈ buildHilbertLP I ρ, c.coeffs.length ≤ N := by
    have h := buildHilbertLP_coeffs_length_le I ρ
    simpa only [hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1] using h
  rw [mem_LPFeasibility_iff_exists_real hlen]
  constructor
  · rintro ⟨xFin, hx⟩
    let x : ℕ → ℝ := fun idx => if h : idx < N then xFin ⟨idx, h⟩ else 0
    have hx' : ∀ c ∈ buildHilbertLP I ρ,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
      intro c hc
      have hci := hx c hc
      have hcl := hlen c hc
      have hrew : ∑ j : Fin N, (c.coeffs.getD j.val 0 : ℝ) * xFin j =
          ∑ j : Fin N, (c.coeffs.getD j.val 0 : ℝ) * x j.val :=
        Finset.sum_congr rfl fun j _ => by simp [x, j.isLt]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun j => (c.coeffs.getD j 0 : ℝ) * x j)] at hci
      have hsub : Finset.range c.coeffs.length ⊆ Finset.range N := Finset.range_mono hcl
      have heq : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j =
          ∑ j ∈ Finset.range N, (c.coeffs.getD j 0 : ℝ) * x j :=
        Finset.sum_subset hsub fun j _ hnot => by
          have hge : c.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]
      rw [heq]
      exact hci
    obtain ⟨hnorm, hP0, hN0, hP, hN⟩ := (buildHilbertLP_sat_iff hrep hnPos hnNeg hexp x).mp hx'
    exact ⟨fun t => x t.val, x d,
      fun i jk => x (d + 1 + i.val * (m * m) + jk.1.1.val * m + jk.1.2.val),
      fun i jk => x (d + 1 + (nPos + i.val) * (m * m) + jk.1.1.val * m + jk.1.2.val),
      hnorm,
      fun i => ⟨fun jk => hP0 i jk.1.1 jk.1.2, (hP i).1, (hP i).2⟩,
      fun j => ⟨fun jk => hN0 j jk.1.1 jk.1.2, (hN j).1, (hN j).2⟩⟩
  · rintro ⟨w, c, yPos, yNeg, hnorm, hP, hN⟩
    have hm_pos : 0 < m := by omega
    have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
    let x : ℕ → ℝ := fun idx =>
      if h1 : idx < d then w ⟨idx, h1⟩
      else if idx = d then c
      else
        let rel := idx - (d + 1)
        let q := rel / (m * m)
        let rem := rel % (m * m)
        let j := rem / m
        let k := rem % m
        if hj : j < m then
          if hk : k < m then
            if hjk : (⟨j, hj⟩ : Fin m) ≠ ⟨k, hk⟩ then
              if hqP : q < nPos then yPos ⟨q, hqP⟩ ⟨(⟨j, hj⟩, ⟨k, hk⟩), hjk⟩
              else if hqN : q - nPos < nNeg then yNeg ⟨q - nPos, hqN⟩ ⟨(⟨j, hj⟩, ⟨k, hk⟩), hjk⟩
              else 0
            else 0
          else 0
        else 0
    have hx_w (t : Fin d) : x t.val = w t := by simp [x, t.isLt]
    have hx_c : x d = c := by simp [x]
    have hx_yP (i : Fin nPos) (j k : Fin m) :
        x (d + 1 + i.val * (m * m) + j.val * m + k.val) =
          if hjk : j ≠ k then yPos i ⟨(j, k), hjk⟩ else 0 := by
      have hge : ¬ (d + 1 + i.val * (m * m) + j.val * m + k.val < d) := by omega
      have hne : d + 1 + i.val * (m * m) + j.val * m + k.val ≠ d := by omega
      have hrel : d + 1 + i.val * (m * m) + j.val * m + k.val - (d + 1) =
          i.val * (m * m) + (j.val * m + k.val) := by omega
      have hrem_lt : j.val * m + k.val < m * m := by
        have : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt; linarith [k.isLt]
      have hq : (i.val * (m * m) + (j.val * m + k.val)) / (m * m) = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hrem : (i.val * (m * m) + (j.val * m + k.val)) % (m * m) = j.val * m + k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hj : (j.val * m + k.val) / m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt k.isLt, zero_add]
      have hk : (j.val * m + k.val) % m = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      simp only [x, hge, hne, ↓reduceDIte, ↓reduceIte, hrel, hq, hrem, hj, hk, j.isLt, k.isLt,
        i.isLt, Fin.eta]
    have hx_yN (i : Fin nNeg) (j k : Fin m) :
        x (d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val) =
          if hjk : j ≠ k then yNeg i ⟨(j, k), hjk⟩ else 0 := by
      have hge : ¬ (d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val < d) := by omega
      have hne : d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val ≠ d := by omega
      have hrel : d + 1 + (nPos + i.val) * (m * m) + j.val * m + k.val - (d + 1) =
          (nPos + i.val) * (m * m) + (j.val * m + k.val) := by omega
      have hrem_lt : j.val * m + k.val < m * m := by
        have : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt; linarith [k.isLt]
      have hq : ((nPos + i.val) * (m * m) + (j.val * m + k.val)) / (m * m) = nPos + i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hrem : ((nPos + i.val) * (m * m) + (j.val * m + k.val)) % (m * m) =
        j.val * m + k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hj : (j.val * m + k.val) / m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt k.isLt, zero_add]
      have hk : (j.val * m + k.val) % m = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      have hnotP : ¬ (nPos + i.val < nPos) := by omega
      simp only [x, hge, hne, ↓reduceDIte, ↓reduceIte, hrel, hq, hrem, hj, hk, j.isLt, k.isLt,
        hnotP, Nat.add_sub_cancel_left, i.isLt, Fin.eta]
    have hsat : ∀ row ∈ buildHilbertLP I ρ,
        ∑ j ∈ Finset.range row.coeffs.length, (row.coeffs.getD j 0 : ℝ) * x j ≤
          (row.bound : ℝ) := by
      rw [buildHilbertLP_sat_iff hrep hnPos hnNeg hexp x]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · convert hnorm using 2; funext t; exact hx_w t
      · intro i j k
        rw [hx_yP i j k]
        split_ifs with hjk
        · exact (hP i).1 ⟨(j, k), hjk⟩
        · rfl
      · intro i j k
        rw [hx_yN i j k]
        split_ifs with hjk
        · exact (hN i).1 ⟨(j, k), hjk⟩
        · rfl
      · intro i
        dsimp only
        have hy : (fun jk : OffDiag m => x (d + 1 + i.val * (m * m) + jk.1.1.val * m +
          jk.1.2.val)) =
            yPos i := by funext jk; rw [hx_yP i jk.1.1 jk.1.2]; simp [jk.2]
        rw [hy, hx_c]
        have hw' : (fun t : Fin d => x t.val) = w := funext hx_w
        rw [hw']; exact ⟨(hP i).2.1, (hP i).2.2⟩
      · intro j
        dsimp only
        have hy : (fun jk : OffDiag m =>
            x (d + 1 + (nPos + j.val) * (m * m) + jk.1.1.val * m + jk.1.2.val)) =
            yNeg j := by funext jk; rw [hx_yN j jk.1.1 jk.1.2]; simp [jk.2]
        rw [hy, hx_c]
        have hw' : (fun t : Fin d => x t.val) = w := funext hx_w
        rw [hw']; exact ⟨(hN j).2.1, (hN j).2.2⟩
    refine ⟨fun idx => x idx.val, fun row hrow => ?_⟩
    have hcl := hlen row hrow
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun j => (row.coeffs.getD j 0 : ℝ) * x j)]
    have hsub : Finset.range row.coeffs.length ⊆ Finset.range N := Finset.range_mono hcl
    have heq : ∑ j ∈ Finset.range N, (row.coeffs.getD j 0 : ℝ) * x j =
        ∑ j ∈ Finset.range row.coeffs.length, (row.coeffs.getD j 0 : ℝ) * x j :=
      (Finset.sum_subset hsub fun j _ hnot => by
        have hge : row.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]).symm
    rw [heq]
    exact hsat row hrow

/-- Extracting `(wQ, cQ)` from any rational solution of `buildHilbertLP I ρ` yields a valid
hyperplane `K` achieving Hilbert margin `(1/2) * log ρ`. -/
theorem buildHilbertLP_sol_achievesMargin {I : HilbertSVMInput} {Ω : PolytopeDomain d m} (hm : 2 ≤
    m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {ρ : ℚ} (hρ1 : 1 < ρ) {sol : List ℚ}
    (hsol : ∀ c ∈ buildHilbertLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 ≤ c.bound) :
    ∃ K : Hyperplane d,
      (∀ t : Fin d, ((extractHyperplane I.dim sol).1.getD t.val 0 : ℝ) = K.normal t) ∧
      ((extractHyperplane I.dim sol).2 : ℝ) = K.offset ∧
      AchievesMargin Ω pPos pNeg K ((1 / 2) * Real.log (ρ : ℝ)) := by
  set r : ℝ := (1 / 2) * Real.log (ρ : ℝ)
  have hρR : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hr_pos : 0 < r := mul_pos (by norm_num) (Real.log_pos hρR)
  have hexp : Real.exp (2 * r) = (ρ : ℝ) := by
    simp only [r]; rw [show 2 * (1 / 2 * Real.log (ρ : ℝ)) = Real.log (ρ : ℝ) by ring,
      Real.exp_log (by linarith)]
  let x : ℕ → ℝ := fun j => (sol.getD j 0 : ℝ)
  have hxR : ∀ c ∈ buildHilbertLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
    intro c hc
    have h1 : ((∑ j ∈ Finset.range c.coeffs.length,
        (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 : ℚ) : ℝ) ≤ ((c.bound : ℚ) : ℝ) := by
      exact_mod_cast hsol c hc
    simpa only [x, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h1
  obtain ⟨hnorm, hP0, hN0, hP, hN⟩ := (buildHilbertLP_sat_iff hrep hnPos hnNeg hexp x).mp hxR
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun t : Fin d => x t.val
  have hw_ne : w ≠ 0 := by
    intro h0
    have hw0 : (fun t : Fin d => x t.val) = 0 := by
      funext t; simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v t) h0
    rw [hw0, zero_dotProduct] at hnorm; norm_num at hnorm
  let K : Hyperplane d := ⟨w, x d, hw_ne⟩
  refine ⟨K, fun t => ?_, by rw [extractHyperplane_snd, hrep.1], ?_⟩
  · rw [extractHyperplane_fst_getD _ _ (hrep.1.symm ▸ t.isLt)]
  · rw [achievesMargin_iff_separates_hilbertBalls Ω (by omega) hPos hNeg hnPos hnNeg hr_pos]
    constructor
    · intro i z hz
      have hball := (mem_hilbertBall_iff_mulVec_nonneg Ω hm (hPos i) hr_pos.le).mp hz
      let y := fun jk : OffDiag m => x (d + 1 + i.val * (m * m) + jk.1.1.val * m + jk.1.2.val)
      have hdot : 0 ≤
        y ⬝ᵥ (hilbertBallMatrix Ω (pPos i) r *ᵥ z.ofLp + hilbertBallVec Ω (pPos i) r) :=
        Finset.sum_nonneg fun jk _ => mul_nonneg (hP0 i jk.1.1 jk.1.2) (hball jk)
      rw [dotProduct_add, dotProduct_mulVec, (hP i).1, dotProduct_comm y] at hdot
      rw [K.eval_eq, ← dotProduct_eq_inner]
      have hK_w : K.normal.ofLp = fun t : Fin d => x t.val := rfl
      rw [hK_w]
      linarith [(hP i).2]
    · intro j z hz
      have hball := (mem_hilbertBall_iff_mulVec_nonneg Ω hm (hNeg j) hr_pos.le).mp hz
      let y := fun jk : OffDiag m => x (d + 1 + (nPos + j.val) * (m * m) + jk.1.1.val * m +
        jk.1.2.val)
      have hdot : 0 ≤
        y ⬝ᵥ (hilbertBallMatrix Ω (pNeg j) r *ᵥ z.ofLp + hilbertBallVec Ω (pNeg j) r) :=
        Finset.sum_nonneg fun jk _ => mul_nonneg (hN0 j jk.1.1 jk.1.2) (hball jk)
      rw [dotProduct_add, dotProduct_mulVec, (hN j).1, neg_dotProduct, dotProduct_comm y] at hdot
      rw [K.eval_eq, ← dotProduct_eq_inner]
      have hK_w : K.normal.ofLp = fun t : Fin d => x t.val := rfl
      rw [hK_w]
      linarith [(hN j).2]

/-- Exact specification of `buildStrictSepLP I`: feasible iff `IsLinearlySeparable pPos pNeg`,
and any rational solution extracts a strictly separating hyperplane `K`. -/
theorem buildStrictSepLP_spec {I : HilbertSVMInput} {Ω : PolytopeDomain d m}
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg) (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) :
    (buildStrictSepLP I ∈ LPFeasibility ↔ IsLinearlySeparable pPos pNeg) ∧
    (∀ sol : List ℚ,
      (∀ c ∈ buildStrictSepLP I,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 ≤ c.bound) →
      ∃ K : Hyperplane d,
        (∀ t : Fin d, ((extractHyperplane I.dim sol).1.getD t.val 0 : ℝ) = K.normal t) ∧
        ((extractHyperplane I.dim sol).2 : ℝ) = K.offset ∧
        IsStrictlySeparating pPos pNeg K) := by
  have hsat (x : ℕ → ℝ) :
      (∀ c ∈ buildStrictSepLP I,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (∀ i : Fin nPos, 1 ≤ (fun t : Fin d => x t.val) ⬝ᵥ (pPos i).ofLp + x d) ∧
      (∀ j : Fin nNeg, (fun t : Fin d => x t.val) ⬝ᵥ (pNeg j).ofLp + x d ≤ -1) := by
    rw [buildStrictSepLP_eq_append]
    simp only [List.mem_append, List.mem_map]
    have hP_eval (i : Fin nPos) :
        let row :=
          ((List.range d).map fun t => -((I.posPoints.getD i.val []).getD t 0)) ++ [(-1 : ℚ)]
        ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j =
          -((fun t : Fin d => x t.val) ⬝ᵥ (pPos i).ofLp + x d) := by
      intro row
      rw [sum_range_append]
      simp only [List.length_map, List.length_range, List.length_singleton, Finset.sum_range_one,
        List.getD_cons_zero, Rat.cast_neg, Rat.cast_one, add_zero, neg_one_mul, dotProduct]
      rw [← Fin.sum_univ_eq_sum_range]
      have hcongr : ∑ t : Fin d,
            ((((List.range d).map fun k => -((I.posPoints.getD i.val []).getD k 0)).getD t.val 0 :
              ℚ) : ℝ) * x t.val =
          -(∑ t : Fin d, x t.val * pPos i t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_range,
          Rat.cast_neg, hrep.2.2.2.2.2.2.1 i t]; ring
      rw [hcongr]; ring
    have hN_eval (i : Fin nNeg) :
        let row := ((List.range d).map fun t => (I.negPoints.getD i.val []).getD t 0) ++ [(1 : ℚ)]
        ∑ j ∈ Finset.range row.length, (row.getD j 0 : ℝ) * x j =
          (fun t : Fin d => x t.val) ⬝ᵥ (pNeg i).ofLp + x d := by
      intro row
      rw [sum_range_append]
      simp only [List.length_map, List.length_range, List.length_singleton, Finset.sum_range_one,
        List.getD_cons_zero, Rat.cast_one, add_zero, one_mul, dotProduct]
      rw [← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_range,
        hrep.2.2.2.2.2.2.2 i t, mul_comm]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hmem : I.posPoints.getD i.val [] ∈ I.posPoints := by
          rw [List.getD_eq_getElem _ _ (hrep.2.2.1.symm ▸ i.isLt)]; exact List.getElem_mem _
        have hi := h _ (Or.inl ⟨_, hmem, rfl⟩)
        rw [clearRatIneq_le_iff, hrep.1, hP_eval i] at hi
        simp only [Rat.cast_neg, Rat.cast_one] at hi; linarith
      · have hmem : I.negPoints.getD j.val [] ∈ I.negPoints := by
          rw [List.getD_eq_getElem _ _ (hrep.2.2.2.1.symm ▸ j.isLt)]; exact List.getElem_mem _
        have hj := h _ (Or.inr ⟨_, hmem, rfl⟩)
        rw [clearRatIneq_le_iff, hrep.1, hN_eval j] at hj
        simp only [Rat.cast_neg, Rat.cast_one] at hj; linarith
    · rintro ⟨hP, hN⟩ c (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hi' : i < nPos := hrep.2.2.1 ▸ hi
        rw [clearRatIneq_le_iff, hrep.1, show I.posPoints[i] = I.posPoints.getD i [] from
          (List.getD_eq_getElem _ _ hi).symm, hP_eval ⟨i, hi'⟩]
        simp only [Rat.cast_neg, Rat.cast_one]; linarith [hP ⟨i, hi'⟩]
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj' : j < nNeg := hrep.2.2.2.1 ▸ hj
        rw [clearRatIneq_le_iff, hrep.1, show I.negPoints[j] = I.negPoints.getD j [] from
          (List.getD_eq_getElem _ _ hj).symm, hN_eval ⟨j, hj'⟩]
        simp only [Rat.cast_neg, Rat.cast_one]; linarith [hN ⟨j, hj'⟩]
  have hlen : ∀ c ∈ buildStrictSepLP I, c.coeffs.length ≤ d + 1 := by
    intro c hc
    rw [buildStrictSepLP_eq_append] at hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rw [clearRatIneq_coeffs_length] <;> simp [hrep.1]
  constructor
  · rw [mem_LPFeasibility_iff_exists_real hlen]
    constructor
    · rintro ⟨xFin, hx⟩
      let x : ℕ → ℝ := fun idx => if h : idx < d + 1 then xFin ⟨idx, h⟩ else 0
      have hx' : ∀ c ∈ buildStrictSepLP I,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
        intro c hc
        have hci := hx c hc
        have hcl := hlen c hc
        have hrew : ∑ j : Fin (d + 1), (c.coeffs.getD j.val 0 : ℝ) * xFin j =
            ∑ j : Fin (d + 1), (c.coeffs.getD j.val 0 : ℝ) * x j.val :=
          Finset.sum_congr rfl fun j _ => by simp only [x, j.isLt, ↓reduceDIte, Fin.eta]
        rw [hrew, Fin.sum_univ_eq_sum_range (fun j => (c.coeffs.getD j 0 : ℝ) * x j)] at hci
        have heq : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j =
            ∑ j ∈ Finset.range (d + 1), (c.coeffs.getD j 0 : ℝ) * x j :=
          Finset.sum_subset (Finset.range_mono hcl) fun j _ hnot => by
            have hge : c.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
            rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]
        rw [heq]; exact hci
      obtain ⟨hP, hN⟩ := (hsat x).mp hx'
      let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun t : Fin d => x t.val
      have hw_ne : w ≠ 0 := by
        intro h0
        have hw0 : (fun t : Fin d => x t.val) = 0 := by
          funext t; simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v t) h0
        have h1 := hP ⟨0, hnPos⟩; have h2 := hN ⟨0, hnNeg⟩
        rw [hw0, zero_dotProduct] at h1 h2; linarith
      let K : Hyperplane d := ⟨w, x d, hw_ne⟩
      refine ⟨K, fun i => K.mem_posHalfSpace_iff.mpr ?_, fun j => K.mem_negHalfSpace_iff.mpr ?_⟩
      · rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; linarith [hP i]
      · rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; linarith [hN j]
    · rintro ⟨K, hP, hN⟩
      let δP : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnPos⟩⟩)
        fun i : Fin nPos => K.eval (pPos i)
      let δN : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnNeg⟩⟩)
        fun j : Fin nNeg => -K.eval (pNeg j)
      have hδP : 0 < δP := (Finset.lt_inf'_iff _).mpr fun i _ => K.mem_posHalfSpace_iff.mp (hP i)
      have hδN : 0 < δN := (Finset.lt_inf'_iff _).mpr fun j _ =>
        neg_pos.mpr (K.mem_negHalfSpace_iff.mp (hN j))
      set δ := min δP δN
      have hδ : 0 < δ := lt_min hδP hδN
      let x : ℕ → ℝ := fun idx =>
        if h1 : idx < d then δ⁻¹ * K.normal ⟨idx, h1⟩
        else if idx = d then δ⁻¹ * K.offset
        else 0
      have hsat_x : ∀ c ∈ buildStrictSepLP I,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
        rw [hsat x]
        have hdot (p : EuclideanSpace ℝ (Fin d)) :
            (fun t : Fin d => x t.val) ⬝ᵥ p.ofLp + x d = δ⁻¹ * K.eval p := by
          rw [K.eval_eq, ← dotProduct_eq_inner]
          simp only [dotProduct, x, Fin.is_lt, ↓reduceDIte, lt_self_iff_false, mul_add,
            Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun t _ => by ring
        refine ⟨fun i => ?_, fun j => ?_⟩
        · rw [hdot, ← div_eq_inv_mul, one_le_div hδ]
          exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
        · rw [hdot, ← div_eq_inv_mul, div_le_iff₀ hδ]
          have h1 : δ ≤ -K.eval (pNeg j) :=
            (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
          linarith
      refine ⟨fun idx => x idx.val, fun c hc => ?_⟩
      have hcl := hlen c hc
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun j => (c.coeffs.getD j 0 : ℝ) * x j)]
      have heq : ∑ j ∈ Finset.range (d + 1), (c.coeffs.getD j 0 : ℝ) * x j =
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j :=
        (Finset.sum_subset (Finset.range_mono hcl) fun j _ hnot => by
          have hge : c.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]).symm
      rw [heq]; exact hsat_x c hc
  · intro sol hsol
    let x : ℕ → ℝ := fun j => (sol.getD j 0 : ℝ)
    have hxR : ∀ c ∈ buildStrictSepLP I,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
      intro c hc
      have h1 : ((∑ j ∈ Finset.range c.coeffs.length,
          (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 : ℚ) : ℝ) ≤ ((c.bound : ℚ) : ℝ) := by
        exact_mod_cast hsol c hc
      simpa only [x, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h1
    obtain ⟨hP, hN⟩ := (hsat x).mp hxR
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun t : Fin d => x t.val
    have hw_ne : w ≠ 0 := by
      intro h0
      have hw0 : (fun t : Fin d => x t.val) = 0 := by
        funext t; simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v t) h0
      have h1 := hP ⟨0, hnPos⟩; have h2 := hN ⟨0, hnNeg⟩
      rw [hw0, zero_dotProduct] at h1 h2; linarith
    let K : Hyperplane d := ⟨w, x d, hw_ne⟩
    refine ⟨K, fun t => ?_, by rw [extractHyperplane_snd, hrep.1],
      fun i => K.mem_posHalfSpace_iff.mpr ?_, fun j => K.mem_negHalfSpace_iff.mpr ?_⟩
    · rw [extractHyperplane_fst_getD _ _ (hrep.1.symm ▸ t.isLt)]
    · rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; linarith [hP i]
    · rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; linarith [hN j]


end Papers.arxiv_2601_13410
