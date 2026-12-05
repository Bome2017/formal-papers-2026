module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.BCHDefs
public import Mathlib.Algebra.Lie.Basic

import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2603_20935.DynkinUniversal
import TauCeti.Algebra.Lie.Free.Grading
import TauCeti.Algebra.Lie.Rat

/-!
# Exact Degree-4, Degree-5, and Degree-6 Dynkin BCH Formulas

Combinatorial word-coefficient verification in `MonoidAlgebra ℚ (FreeMonoid Bool)` yielding
exact right-nested Lie bracket formulas for `bchDynkinHomog 4`, `bchDynkinHomog 5`, and
`bchDynkinHomog 6` (higher-order BCHD terms noted in Remark 1 `\label{rem1}`, `L249-253`,
explicitly tabulated in the `v1` Appendix) for `arXiv:2603.20935v3`.

## Main declarations

* `bchDynkinHomog_four`: exact degree-`4` Dynkin bracket formula (`Table 1` row `M = 4`, `L545`).
* `bchDynkinHomog_five`: exact degree-`5` Dynkin bracket formula (`Remark 1` higher-order term).
* `bchDynkinHomog_six`: exact degree-`6` Dynkin bracket formula (`Remark 1` higher-order term).
-/

public section

namespace Papers.arxiv_2603_20935

section LowDegreeDynkin

private abbrev FreeTwo := FreeLieAlgebra ℚ Bool
private noncomputable abbrev FreeTwoHomog : ℕ → Submodule ℚ FreeTwo :=
  TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool

private def countLeadingFalse : List Bool → ℕ × List Bool
  | false :: rest => let p := countLeadingFalse rest; (p.1 + 1, p.2)
  | l => (0, l)

private def xyBlockDenom (v : List Bool) : ℕ :=
  if v.isEmpty then 0
  else let p := countLeadingFalse v; if p.2.all id then p.1.factorial * p.2.length.factorial else 0

private def wordCoeffPow720Aux : ℕ → List Bool → ℕ → ℤ
  | 0, w, denom => if w.isEmpty then ((720 / denom : ℕ) : ℤ) else 0
  | n + 1, w, denom => ((List.range w.length).map fun k ↦
      let b := xyBlockDenom (w.take (k + 1))
      if b = 0 then 0 else wordCoeffPow720Aux n (w.drop (k + 1)) (denom * b)).sum

private def wordCoeffBCH43200 (w : List Bool) : ℤ :=
  ((List.range w.length).map fun n ↦
    ((-1 : ℤ) ^ n * ((60 / (n + 1) : ℕ) : ℤ)) * wordCoeffPow720Aux (n + 1) w 1).sum

private def wordCoeffIteratedBracketZ : List Bool → List Bool → ℤ
  | [], _ => 0
  | [c], w => if w == [c] then 1 else 0
  | c :: d :: rest, w =>
    (match w with
      | h :: t => if h == c then wordCoeffIteratedBracketZ (d :: rest) t else 0
      | [] => 0) -
    (match w.reverse with
      | h :: t => if h == c then wordCoeffIteratedBracketZ (d :: rest) t.reverse else 0
      | [] => 0)

private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private lemma mem_allWords : ∀ (d : ℕ) (w : List Bool), w.length = d → w ∈ allWords d
  | 0, [], _ => by simp [allWords]
  | 0, _ :: _, h => by simp at h
  | d + 1, [], h => by simp at h
  | d + 1, b :: w, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    cases b <;> simp [allWords, mem_allWords d w h]

private lemma sum_range_eq_list_map_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with | zero => simp | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private lemma list_mul_sum {R : Type*} [Semiring R] (c : R) (l : List R) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with | nil => simp | cons a l ih => simp [mul_add, ih]

private lemma countLeadingFalse_spec (v : List Bool) :
    v = List.replicate (countLeadingFalse v).1 false ++ (countLeadingFalse v).2 := by
  induction v with
  | nil => simp [countLeadingFalse]
  | cons b v ih =>
    cases b with
    | false =>
      simp only [countLeadingFalse]; conv_lhs => rw [ih]
      rw [List.replicate_succ, List.cons_append]
    | true => simp [countLeadingFalse]

private lemma xyBlockDenom_spec {v : List Bool} :
    (xyBlockDenom v ≠ 0 → ∃ r s : ℕ, 0 < r + s ∧
      v = List.replicate r false ++ List.replicate s true ∧
      xyBlockDenom v = r.factorial * s.factorial) ∧
    (∀ r s : ℕ, 0 < r + s → v = List.replicate r false ++ List.replicate s true →
      xyBlockDenom v = r.factorial * s.factorial) := by
  have hrep : ∀ r s : ℕ, countLeadingFalse (List.replicate r false ++ List.replicate s true) =
      (r, List.replicate s true) := fun r s ↦ by
    induction r with
    | zero => cases s <;> simp [countLeadingFalse, List.replicate_succ]
    | succ r ih => simp [countLeadingFalse, List.replicate_succ, ih]
  constructor
  · intro hne
    have hne_nil : v ≠ [] := fun h ↦ by simp [h, xyBlockDenom] at hne
    simp only [xyBlockDenom, List.isEmpty_iff, hne_nil, ite_false] at hne ⊢
    split_ifs at hne with hall
    · have h1 := countLeadingFalse_spec v
      have h2 : (countLeadingFalse v).2 = List.replicate (countLeadingFalse v).2.length true := by
        generalize hl : (countLeadingFalse v).2 = l at hall ⊢; clear h1 hne hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.all_cons, Bool.and_eq_true, id_eq] at hall
          rw [hall.1, List.length_cons, List.replicate_succ]; congr 1; exact ih hall.2
      have hpos : 0 < (countLeadingFalse v).1 + (countLeadingFalse v).2.length := by
        have := List.length_pos_of_ne_nil hne_nil; have := congrArg List.length h1
        simp only [List.length_append, List.length_replicate] at this; omega
      refine ⟨(countLeadingFalse v).1, (countLeadingFalse v).2.length, hpos,
        by conv_lhs => rw [h1, h2], ?_⟩
      simp [hall]
    · exact absurd rfl hne
  · intro r s _ hv
    have hne_nil : v ≠ [] := fun h ↦ by
      have := congrArg List.length (h ▸ hv); simp at this; omega
    have his : v.isEmpty = false := by
      cases v with | nil => exact absurd rfl hne_nil | cons _ _ => rfl
    have hall : (List.replicate s true).all id = true := by simp
    rw [xyBlockDenom, his]
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hrep, hall, List.length_replicate]

private lemma coeff_toFreeMonoidAlg_u {d : ℕ} {v : List Bool} (hv : v.length ≤ d) :
    (freeTwoToMonoidAlg (freeTruncExp (d + 1) (FreeLieAlgebra.of ℚ false) *
      freeTruncExp (d + 1) (FreeLieAlgebra.of ℚ true) - 1)).coeff (FreeMonoid.ofList v) =
      if xyBlockDenom v = 0 then 0 else ((xyBlockDenom v : ℕ) : ℚ)⁻¹ := by
  classical
  rw [freeBCHSeries_u_eq_sum (by omega : 1 ≤ d + 1), map_sum, coeff_sum_apply]
  simp only [map_smul, freeTwoToMonoidAlg_wordProd, MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hxy : ∃ r s : ℕ, 0 < r + s ∧ v = List.replicate r false ++ List.replicate s true
  · obtain ⟨r, s, hrs, hveq⟩ := hxy
    have hrs_le : r + s ≤ d := by have := congrArg List.length hveq; simp at this; omega
    have hmem : (r, s) ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
        (fun p : ℕ × ℕ ↦ 0 < p.1 + p.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [Finset.sum_eq_single (r, s)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (congrArg FreeMonoid.ofList hveq.symm) h]
      have hden := xyBlockDenom_spec.2 r s hrs hveq
      have hne : r.factorial * s.factorial ≠ 0 := Nat.mul_ne_zero r.factorial_ne_zero
        s.factorial_ne_zero
      simp [hden, hne]
    · intro p _ hpne
      refine ite_eq_right_iff.mpr fun hpeq ↦ ?_
      have hlist : List.replicate p.1 false ++ List.replicate p.2 true = v :=
        congrArg FreeMonoid.toList hpeq
      have hr : p.1 = r := by
        have hc := congrArg (List.count false) (hlist.trans hveq)
        simpa [List.count_replicate] using hc
      have hs : p.2 = s := by
        have hc := congrArg (List.count true) (hlist.trans hveq)
        simpa [List.count_replicate] using hc
      exact absurd (Prod.ext hr hs) hpne
    · intro hc; exact absurd hmem hc
  · rw [Finset.sum_eq_zero fun p hp ↦ ?_]
    · by_contra hne
      have hden0 : xyBlockDenom v ≠ 0 := fun h ↦ by simp [h] at hne
      obtain ⟨r, s, hrs, hveq, _⟩ := xyBlockDenom_spec.1 hden0
      exact hxy ⟨r, s, hrs, hveq⟩
    · simp only [Finset.mem_filter] at hp
      exact ite_eq_right_iff.mpr fun hpeq ↦
        absurd ⟨p.1, p.2, hp.2, (congrArg FreeMonoid.toList hpeq).symm⟩ hxy

private lemma coeff_mul_of_coeff_one_eq_zero (A B : MonoidAlgebra ℚ (FreeMonoid Bool))
    (hA : A.coeff 1 = 0) (w : List Bool) :
    (A * B).coeff (FreeMonoid.ofList w) = ∑ k ∈ Finset.range w.length,
      A.coeff (FreeMonoid.ofList (w.take (k + 1))) *
        B.coeff (FreeMonoid.ofList (w.drop (k + 1))) := by
  classical
  let g : ℕ → FreeMonoid Bool × FreeMonoid Bool :=
    fun k ↦ (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k))
  have hs : ∀ {p : FreeMonoid Bool × FreeMonoid Bool},
      p ∈ (Finset.range (w.length + 1)).image g ↔ p.1 * p.2 = FreeMonoid.ofList w := by
    intro p; simp only [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨k, _, rfl⟩; apply FreeMonoid.ext; simp [g]
    · intro hp; have hl : p.1.toList ++ p.2.toList = w := congrArg FreeMonoid.toList hp
      refine ⟨p.1.toList.length, by rw [← hl, List.length_append]; omega, ?_⟩
      ext <;> simp [g, ← hl]
  rw [MonoidAlgebra.coeff_mul_antidiag A B (FreeMonoid.ofList w)
    ((Finset.range (w.length + 1)).image g) hs, Finset.sum_image (fun a ha b hb heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have hlen : (w.take a).length = (w.take b).length :=
        congrArg (fun p : FreeMonoid Bool × FreeMonoid Bool ↦ p.1.toList.length) heq
      simpa [List.length_take_of_le (by omega : a ≤ w.length),
        List.length_take_of_le (by omega : b ≤ w.length)] using hlen), Finset.sum_range_succ']
  simp [g, hA]

private lemma coeff_toFreeMonoidAlg_u_pow_720 (d : ℕ) :
    ∀ (n : ℕ) (w : List Bool) (denom : ℕ),
      w.length ≤ d → denom ≠ 0 → denom * w.length.factorial ∣ 720 →
      (wordCoeffPow720Aux n w denom : ℚ) = (720 / (denom : ℚ)) *
        (freeTwoToMonoidAlg ((freeTruncExp (d + 1) (FreeLieAlgebra.of ℚ false) *
          freeTruncExp (d + 1) (FreeLieAlgebra.of ℚ true) - 1) ^ n)).coeff
          (FreeMonoid.ofList w)
  | 0, w, denom, _, hden, hdvd => by
    cases w with
    | nil =>
      simp only [List.length_nil, Nat.factorial_zero, mul_one] at hdvd
      change (((720 / denom : ℕ) : ℤ) : ℚ) = _
      rw [Int.cast_natCast, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hden)]
      simp [MonoidAlgebra.one_def]
    | cons b w =>
      simp [wordCoeffPow720Aux, MonoidAlgebra.one_def, FreeMonoid.ext_iff]
  | n + 1, w, denom, hw, hden, hdvd => by
    rw [wordCoeffPow720Aux, pow_succ', map_mul, coeff_mul_of_coeff_one_eq_zero _ _ (by
      rw [← FreeMonoid.ofList_nil, coeff_toFreeMonoidAlg_u (by simp)]; simp [xyBlockDenom]),
      sum_range_eq_list_map_sum, Int.cast_list_sum, list_mul_sum, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun k hk ↦ ?_
    simp only [List.mem_range] at hk
    have hvu : (w.take (k + 1)).length + (w.drop (k + 1)).length = w.length := by
      simp only [List.length_take, List.length_drop]; omega
    rw [Function.comp_apply, Function.comp_apply, coeff_toFreeMonoidAlg_u (by simp; omega)]
    by_cases hb : xyBlockDenom (w.take (k + 1)) = 0
    · simp [hb]
    · obtain ⟨r, s, _, hveq, hdenb⟩ := xyBlockDenom_spec.1 hb
      have hbdvd : xyBlockDenom (w.take (k + 1)) ∣ (w.take (k + 1)).length.factorial := by
        rw [hdenb, hveq, List.length_append, List.length_replicate, List.length_replicate]
        exact Nat.factorial_mul_factorial_dvd_factorial_add r s
      have hfac : (w.take (k + 1)).length.factorial * (w.drop (k + 1)).length.factorial ∣
          w.length.factorial :=
        hvu ▸ Nat.factorial_mul_factorial_dvd_factorial_add _ _
      have hdvd' : (denom * xyBlockDenom (w.take (k + 1))) * (w.drop (k + 1)).length.factorial ∣
          720 :=
        dvd_trans (by rw [mul_assoc]; exact mul_dvd_mul_left denom (dvd_trans
          (mul_dvd_mul_right hbdvd _) hfac)) hdvd
      have ih := coeff_toFreeMonoidAlg_u_pow_720 d n (w.drop (k + 1))
        (denom * xyBlockDenom (w.take (k + 1))) (by simp only [List.length_drop]; omega)
        (Nat.mul_ne_zero hden hb) hdvd'
      simp only [hb, ↓reduceIte, ih, Nat.cast_mul]
      have hb0 : (xyBlockDenom (w.take (k + 1)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      have hd0 : (denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
      field_simp [hb0, hd0]

private lemma coeff_toFreeMonoidAlg_bchDynkinHomog_43200 {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6)
    {w : List Bool} (hw : w.length = d) :
    (wordCoeffBCH43200 w : ℚ) = 43200 * (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ
      (bchDynkinHomog d (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)))).coeff
        (FreeMonoid.ofList w) := by
  have h1 : (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ (bchDynkinHomog d
      (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)))).coeff (FreeMonoid.ofList w) =
      (freeTwoToMonoidAlg (freeBCHSeries (d + 1))).coeff (FreeMonoid.ofList w) := by
    rw [← envelWordProj_freeBCHSeries hd (Nat.lt_succ_self d), coeff_envelWordProj,
      ite_eq_left_iff.mpr fun h ↦ absurd hw (by simpa using h)]
  rw [h1, freeBCHSeries_def, map_sum, coeff_sum_apply, Finset.sum_range_succ', Nat.cast_zero,
    div_zero, zero_smul, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, add_zero,
    sum_range_eq_list_map_sum, wordCoeffBCH43200, Int.cast_list_sum, list_mul_sum,
    List.map_map, List.map_map, hw]
  have hdvd : 1 * w.length.factorial ∣ 720 := by
    rw [one_mul, show (720 : ℕ) = Nat.factorial 6 by decide]
    exact Nat.factorial_dvd_factorial (hw ▸ hd6)
  congr 1; refine List.map_congr_left fun n hn ↦ ?_
  simp only [List.mem_range] at hn
  have h60 : n + 1 ∣ 60 := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | _ + 6 => omega
  have hpow := coeff_toFreeMonoidAlg_u_pow_720 d (n + 1) w 1 hw.le Nat.one_ne_zero hdvd
  simp only [Function.comp_apply, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    hpow, Nat.cast_one, div_one, Nat.cast_div h60 (Nat.cast_ne_zero.mpr (by omega)),
    Nat.cast_ofNat, pow_add, pow_one]
  push_cast; ring

private lemma coeff_toFreeMonoidAlg_iteratedLieBracketRight (xs w : List Bool) :
    (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ
      (iteratedLieBracketRight (xs.map (FreeLieAlgebra.of ℚ))))).coeff (FreeMonoid.ofList w) =
      (wordCoeffIteratedBracketZ xs w : ℚ) := by
  induction xs generalizing w with
  | nil => simp [wordCoeffIteratedBracketZ]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_singleton, iteratedLieBracketRight_singleton, freeTwoToMonoidAlg_ι_of,
        MonoidAlgebra.coeff_single, wordCoeffIteratedBracketZ, beq_iff_eq]
      have heq : (FreeMonoid.of c = FreeMonoid.ofList w) ↔ w = [c] := by
        rw [FreeMonoid.ext_iff]; simp [eq_comm]
      split_ifs <;> simp_all
    | cons d rest =>
      simp only [List.map_cons, iteratedLieBracketRight_cons_cons, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, map_sub, map_mul, freeTwoToMonoidAlg_ι_of,
        MonoidAlgebra.coeff_sub, Finsupp.sub_apply, wordCoeffIteratedBracketZ, Int.cast_sub]
      set B := freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ
        (iteratedLieBracketRight ((d :: rest).map (FreeLieAlgebra.of ℚ))))
      have hhead : (MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ) * B).coeff
          (FreeMonoid.ofList w) = ((match w with
            | h :: t => if h == c then wordCoeffIteratedBracketZ (d :: rest) t else 0
            | [] => 0 : ℤ) : ℚ) := by
        cases w with
        | nil =>
          rw [FreeMonoid.ofList_nil, MonoidAlgebra.coeff_single_mul_of_forall_mul_ne]
          · simp
          · intro m h; have := congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) h; simp at this
        | cons h t =>
          by_cases hhc : h = c
          · subst hhc
            rw [show FreeMonoid.ofList (h :: t) = FreeMonoid.of h * FreeMonoid.ofList t from rfl,
              MonoidAlgebra.coeff_single_mul_mul, one_mul, ih t]; simp
          · rw [MonoidAlgebra.coeff_single_mul_of_forall_mul_ne]
            · simp [hhc]
            · intro m hm; have := congrArg FreeMonoid.toList hm
              simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
                List.singleton_append, List.cons.injEq] at this
              exact hhc this.1.symm
      have htail : (B * MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ)).coeff
          (FreeMonoid.ofList w) = ((match w.reverse with
            | h :: t => if h == c then wordCoeffIteratedBracketZ (d :: rest) t.reverse else 0
            | [] => 0 : ℤ) : ℚ) := by
        cases hrev : w.reverse with
        | nil =>
          have hnil : w = [] := List.reverse_eq_nil_iff.mp hrev; subst hnil
          rw [FreeMonoid.ofList_nil, MonoidAlgebra.coeff_mul_single_of_forall_mul_ne]
          · simp
          · intro m h; have := congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) h; simp at this
        | cons h t =>
          have hw : w = t.reverse ++ [h] := by simpa using congrArg List.reverse hrev
          by_cases hhc : h = c
          · subst hhc
            rw [show FreeMonoid.ofList w = FreeMonoid.ofList t.reverse * FreeMonoid.of h by
                apply FreeMonoid.ext; simp [hw],
              MonoidAlgebra.coeff_mul_single_mul, mul_one, ih t.reverse]; simp
          · rw [MonoidAlgebra.coeff_mul_single_of_forall_mul_ne]
            · simp [hhc]
            · intro m hm; have hl := congrArg List.reverse (congrArg FreeMonoid.toList hm)
              rw [hw] at hl
              simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
                List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append, List.cons.injEq] at hl
              exact hhc hl.1.symm
      change (MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ) * B).coeff (FreeMonoid.ofList w) -
        (B * MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ)).coeff (FreeMonoid.ofList w) = _
      rw [hhead, htail]

private lemma iteratedLieBracketRight_mem_freeTwoHomog (xs : List Bool) :
    iteratedLieBracketRight (xs.map (FreeLieAlgebra.of ℚ)) ∈ FreeTwoHomog xs.length := by
  have hmem1 : ∀ b : Bool, FreeLieAlgebra.of ℚ b ∈ FreeTwoHomog 1 := fun b ↦ by
    change FreeLieAlgebra.of ℚ b ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨b, rfl⟩
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simpa using hmem1 x
    | cons y tail =>
      simp only [List.map_cons, iteratedLieBracketRight_cons_cons, List.length_cons]
      rw [Nat.add_comm]; exact SetLike.GradedBracket.bracket_mem (hmem1 x) ih

private lemma bchDynkinHomog_eq_of_decide {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6) (rhs : FreeTwo)
    (hrhs : rhs ∈ FreeTwoHomog d) (cv : List Bool → ℤ)
    (hcv : ∀ w : List Bool, w.length = d →
      43200 * (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ rhs)).coeff
        (FreeMonoid.ofList w) = (cv w : ℚ))
    (hdec : ∀ w ∈ allWords d, wordCoeffBCH43200 w = cv w)
    {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog d X Y =
      let _ : LieAlgebra ℚ L := TauCeti.lieAlgebraRatOfModule L
      FreeLieAlgebra.lift ℚ (fun b : Bool ↦ cond b Y X) rhs := by
  have hfree : bchDynkinHomog d (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true) = rhs := by
    apply TauCeti.enveloping_ι_injective ℚ FreeTwo
    apply freeTwoToMonoidAlg.injective; apply MonoidAlgebra.coeff_inj.mp; ext m
    by_cases hm : m.toList.length = d
    · have hm' : m = FreeMonoid.ofList m.toList := by simp
      have heq : wordCoeffBCH43200 m.toList = cv m.toList :=
        hdec m.toList (mem_allWords d m.toList hm)
      have h43 : (43200 : ℚ) * (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ
          (bchDynkinHomog d (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)))).coeff m =
          (43200 : ℚ) * (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ rhs)).coeff m := by
        rw [hm', ← coeff_toFreeMonoidAlg_bchDynkinHomog_43200 hd hd6 hm, hcv _ hm, heq]
      exact mul_left_cancel₀ (by norm_num) h43
    · rw [not_not.mp fun hc ↦ hm (coeff_freeTwoToMonoidAlg_ι_homog
          (bchDynkinHomog_freeTwo_mem_homog d) m hc),
        not_not.mp fun hc ↦ hm (coeff_freeTwoToMonoidAlg_ι_homog hrhs m hc)]
  let _ : LieAlgebra ℚ L := TauCeti.lieAlgebraRatOfModule L
  let φ : FreeTwo →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun b : Bool ↦ cond b Y X
  have h := congrArg φ hfree
  rwa [map_bchDynkinHomog, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply] at h

/-- Exact degree-`4` Dynkin term (`Table 1` row `M = 4`, `L545`; `v1` Appendix, removed in `v3`):
`\mathcal{B}_4(X, Y) = -\frac{1}{24} [Y, [X, [X, Y]]]`. -/
theorem bchDynkinHomog_four {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 4 X Y = -(1 / 24 : ℚ) • ⁅Y, ⁅X, ⁅X, Y⁆⁆⁆ := by
  let br (xs : List Bool) : FreeTwo := iteratedLieBracketRight (xs.map (FreeLieAlgebra.of ℚ))
  let w₁ := [true, false, false, true]
  let rhs : FreeTwo := -(1 / 24 : ℚ) • br w₁
  have h := bchDynkinHomog_eq_of_decide (d := 4) (by omega) (by omega) rhs
    (Submodule.smul_mem _ _ (iteratedLieBracketRight_mem_freeTwoHomog w₁))
    (fun w ↦ -1800 * wordCoeffIteratedBracketZ w₁ w) (fun w _ ↦ by
      simp only [rhs, br, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        coeff_toFreeMonoidAlg_iteratedLieBracketRight, Int.cast_mul]; ring)
    (by
      have hd : (allWords 4).all (fun w ↦ wordCoeffBCH43200 w ==
          -1800 * wordCoeffIteratedBracketZ w₁ w) = true := by decide
      intro w hw; simpa using (List.all_eq_true.mp hd) w hw) X Y
  simpa [rhs, br, w₁, iteratedLieBracketRight_cons_cons, iteratedLieBracketRight_singleton] using h

/-- Exact degree-`5` Dynkin term (`Remark 1`, `L249-253`; explicitly tabulated in
the `v1` Appendix, removed in `v3`). -/
theorem bchDynkinHomog_five {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 5 X Y =
      -(1 / 720 : ℚ) • (⁅Y, ⁅Y, ⁅Y, ⁅Y, X⁆⁆⁆⁆ + ⁅X, ⁅X, ⁅X, ⁅X, Y⁆⁆⁆⁆) +
        (1 / 360 : ℚ) • (⁅X, ⁅Y, ⁅Y, ⁅Y, X⁆⁆⁆⁆ + ⁅Y, ⁅X, ⁅X, ⁅X, Y⁆⁆⁆⁆) +
        (1 / 120 : ℚ) • (⁅Y, ⁅X, ⁅Y, ⁅X, Y⁆⁆⁆⁆ + ⁅X, ⁅Y, ⁅X, ⁅Y, X⁆⁆⁆⁆) := by
  let br (xs : List Bool) : FreeTwo := iteratedLieBracketRight (xs.map (FreeLieAlgebra.of ℚ))
  let w₁ := [true, true, true, true, false]; let w₂ := [false, false, false, false, true]
  let w₃ := [false, true, true, true, false]; let w₄ := [true, false, false, false, true]
  let w₅ := [true, false, true, false, true]; let w₆ := [false, true, false, true, false]
  let rhs : FreeTwo := -(1 / 720 : ℚ) • (br w₁ + br w₂) +
    (1 / 360 : ℚ) • (br w₃ + br w₄) + (1 / 120 : ℚ) • (br w₅ + br w₆)
  have hmem : rhs ∈ FreeTwoHomog 5 := Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (iteratedLieBracketRight_mem_freeTwoHomog w₁)
      (iteratedLieBracketRight_mem_freeTwoHomog w₂)))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (iteratedLieBracketRight_mem_freeTwoHomog w₃)
      (iteratedLieBracketRight_mem_freeTwoHomog w₄))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (iteratedLieBracketRight_mem_freeTwoHomog w₅)
      (iteratedLieBracketRight_mem_freeTwoHomog w₆)))
  let cv : List Bool → ℤ := fun w ↦
    -60 * (wordCoeffIteratedBracketZ w₁ w + wordCoeffIteratedBracketZ w₂ w) +
    120 * (wordCoeffIteratedBracketZ w₃ w + wordCoeffIteratedBracketZ w₄ w) +
    360 * (wordCoeffIteratedBracketZ w₅ w + wordCoeffIteratedBracketZ w₆ w)
  have h := bchDynkinHomog_eq_of_decide (d := 5) (by omega) (by omega) rhs hmem cv
    (fun w _ ↦ by
      simp only [rhs, br, cv, map_add, map_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        coeff_toFreeMonoidAlg_iteratedLieBracketRight, Int.cast_add, Int.cast_mul]; ring)
    (by
      have hd : (allWords 5).all (fun w ↦ wordCoeffBCH43200 w == cv w) = true := by decide
      intro w hw; simpa using (List.all_eq_true.mp hd) w hw) X Y
  simpa [rhs, br, w₁, w₂, w₃, w₄, w₅, w₆, iteratedLieBracketRight_cons_cons,
    iteratedLieBracketRight_singleton] using h

/-- Exact degree-`6` Dynkin term (`Remark 1`, `L249-253`; explicitly tabulated in
the `v1` Appendix, removed in `v3`). -/
theorem bchDynkinHomog_six {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 6 X Y =
      (1 / 240 : ℚ) • ⁅X, ⁅Y, ⁅X, ⁅Y, ⁅X, Y⁆⁆⁆⁆⁆ +
        (1 / 720 : ℚ) • (⁅X, ⁅Y, ⁅X, ⁅X, ⁅X, Y⁆⁆⁆⁆⁆ - ⁅X, ⁅X, ⁅Y, ⁅Y, ⁅X, Y⁆⁆⁆⁆⁆) +
        (1 / 1440 : ℚ) • (⁅X, ⁅Y, ⁅Y, ⁅Y, ⁅X, Y⁆⁆⁆⁆⁆ - ⁅X, ⁅X, ⁅Y, ⁅X, ⁅X, Y⁆⁆⁆⁆⁆) := by
  let br (xs : List Bool) : FreeTwo := iteratedLieBracketRight (xs.map (FreeLieAlgebra.of ℚ))
  let w₁ := [false, true, false, true, false, true]
  let w₂ := [false, true, false, false, false, true]
  let w₃ := [false, false, true, true, false, true]
  let w₄ := [false, true, true, true, false, true]
  let w₅ := [false, false, true, false, false, true]
  let rhs : FreeTwo := (1 / 240 : ℚ) • br w₁ + (1 / 720 : ℚ) • (br w₂ - br w₃) +
    (1 / 1440 : ℚ) • (br w₄ - br w₅)
  have hmem : rhs ∈ FreeTwoHomog 6 := Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (iteratedLieBracketRight_mem_freeTwoHomog w₁))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (iteratedLieBracketRight_mem_freeTwoHomog w₂)
      (iteratedLieBracketRight_mem_freeTwoHomog w₃))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (iteratedLieBracketRight_mem_freeTwoHomog w₄)
      (iteratedLieBracketRight_mem_freeTwoHomog w₅)))
  let cv : List Bool → ℤ := fun w ↦
    180 * wordCoeffIteratedBracketZ w₁ w +
    60 * (wordCoeffIteratedBracketZ w₂ w - wordCoeffIteratedBracketZ w₃ w) +
    30 * (wordCoeffIteratedBracketZ w₄ w - wordCoeffIteratedBracketZ w₅ w)
  have h := bchDynkinHomog_eq_of_decide (d := 6) (by omega) (by omega) rhs hmem cv
    (fun w _ ↦ by
      simp only [rhs, br, cv, map_add, map_sub, map_smul, MonoidAlgebra.coeff_add,
        MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, coeff_toFreeMonoidAlg_iteratedLieBracketRight,
        Int.cast_add, Int.cast_sub, Int.cast_mul]; ring)
    (by
      have hd1 : ((allWords 5).map (false :: ·)).all
          (fun w ↦ wordCoeffBCH43200 w == cv w) = true := by decide
      have hd2 : ((allWords 5).map (true :: ·)).all
          (fun w ↦ wordCoeffBCH43200 w == cv w) = true := by decide
      intro w hw
      rw [allWords, List.mem_append] at hw
      rcases hw with hw | hw
      · simpa using (List.all_eq_true.mp hd1) w hw
      · simpa using (List.all_eq_true.mp hd2) w hw) X Y
  simpa [rhs, br, w₁, w₂, w₃, w₄, w₅, iteratedLieBracketRight_cons_cons,
    iteratedLieBracketRight_singleton] using h

end LowDegreeDynkin

end Papers.arxiv_2603_20935
