module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Probability.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Polynomial-Time Binary Linear System Solving

This module provides a branch-free binary Gaussian elimination algorithm over `𝔽₂` on raw bit
lists (`List Bool`), certified `ComputableInPolyTime` in `CslibFrontier`'s multi-tape Turing
machine model, together with its correctness guarantees and random-sample spanning probability
bound.

It serves two roles in `arXiv:2608.11648`:

* In Theorem 3.2 (`OneWaySeparation`), `solveInnerProductBool` recovers the hidden vector `r`
  from `b = 0` samples `(t, ⟨t, r⟩)` in polynomial time; `prob_not_spanning_b0_samples_le`
  bounds the failure probability over `m` i.i.d. uniform samples by `(2ⁿ - 1) (3 / 4)ᵐ`.
* In Theorem 4.2 (`ApproxSimon`), `simonSolveBool` performs polynomial-time classical
  post-processing on Simon's measured orthogonal rows to recover the hidden period `a`.
-/

public section

namespace Papers.arxiv_2608_11648

open Finset Turing.MultiTapeTM
open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Binary Kernel Elimination on `List Bool` -/

/-- The first vector in `basis` having odd inner product with `row`, or `[]` if none exists. -/
def pivotWord (row : List Bool) (basis : List (List Bool)) : List Bool :=
  (basis.filter fun v ↦ listDot row v).headD []

/-- One elimination step over `𝔽₂`: pivot on the first vector `p ∈ basis` with `⟨row, p⟩ = 1`
and XOR `p` into every vector `v ∈ basis` with `⟨row, v⟩ = 1`. -/
def kernelStepBool (row : List Bool) (basis : List (List Bool)) : List (List Bool) :=
  let p := pivotWord row basis
  basis.map fun v ↦ if listDot row v then v.zipWith Bool.xor p else v

/-- Compute a spanning family for the `𝔽₂`-kernel of `rows` inside `{0, 1}^d`, starting from the
`d` standard basis vectors `listSingles d`. -/
def kernelBasisBool (d : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  rows.foldl (fun basis row ↦ kernelStepBool row basis) (listSingles d)

/-- Solve a linear system `⟨t_i, r⟩ = y_i` over `𝔽₂` for `r ∈ {0, 1}^n` by computing a kernel
basis of the augmented rows `t_i ++ [y_i]` in `{0, 1}^{n+1}` and taking the first basis vector
whose last coordinate is `true`. -/
def solveInnerProductBool (n : ℕ) (eqs : List (List Bool × Bool)) : List Bool :=
  let rows := eqs.map fun p ↦ p.1 ++ [p.2]
  let basis := kernelBasisBool (n + 1) rows
  let sol := (basis.filter fun v ↦ v.getD n false).headD (List.replicate (n + 1) false)
  sol.take n

/-- Polynomial-time classical post-processing for Simon's algorithm: compute a kernel basis of
`rows` in `{0, 1}^n` and return the first nonzero basis vector (or `0ⁿ` if none exists). -/
def simonSolveBool (n : ℕ) (rows : List (List Bool)) : List Bool :=
  let basis := kernelBasisBool n rows
  (basis.filter fun v ↦ v.any id).headD (List.replicate n false)

/-! ### Polynomial-Time Certificates (`ComputableInPolyTime`) -/

private theorem length_encList_map_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (f : α → α)
    (hf : ∀ a ∈ l, (enc (f a)).length ≤ (enc a).length) :
    (encList enc (l.map f)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, length_encList, List.sum_cons] at ih ⊢
    have ha := hf a (List.mem_cons_self ..)
    have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    omega

private theorem length_encList_kernelStepBool_le (row : List Bool) (basis : List (List Bool)) :
    (encList encBits (kernelStepBool row basis)).length ≤ (encList encBits basis).length := by
  unfold kernelStepBool
  refine length_encList_map_le encBits basis _ fun v _ ↦ ?_
  simp only [encBits_apply]
  split_ifs
  · rw [List.length_zipWith]
    exact Nat.min_le_left _ _
  · exact le_rfl

/-- `pivotWord` is computable in polynomial time. -/
@[fun_prop]
theorem polyTime_pivotWord :
    ComputableInPolyTime (fun p : List Bool × List (List Bool) ↦ pivotWord p.1 p.2)
      (encPair encBits (encList encBits)) encBits := by
  unfold pivotWord
  fun_prop

/-- One elimination step `kernelStepBool` is computable in polynomial time. -/
@[fun_prop]
theorem polyTime_kernelStepBool :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool ↦ kernelStepBool p.2 p.1)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold kernelStepBool
  have hbody : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool ↦
        if listDot q.1.2 q.2 then q.2.zipWith Bool.xor (pivotWord q.1.2 q.1.1) else q.2)
      (encPair (encPair (encList encBits) encBits) encBits) encBits := by fun_prop
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.fst (encList encBits) encBits) hbody

/-- `kernelBasisBool` is computable in polynomial time (zero accumulator growth). -/
@[fun_prop]
theorem polyTime_kernelBasisBool :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ kernelBasisBool p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  unfold kernelBasisBool
  exact ComputableInPolyTime.foldl_of_bounded_growth
    (encA := encBits) (encL := encList encBits) (growth := 0)
    (ComputableInPolyTime.snd encUnary (encList encBits))
    (ComputableInPolyTime.bitsSingles.comp (ComputableInPolyTime.fst encUnary (encList encBits)))
    polyTime_kernelStepBool
    fun basis row ↦ by simpa using length_encList_kernelStepBool_le row basis

/-- `solveInnerProductBool` is computable in polynomial time. -/
@[fun_prop]
theorem polyTime_solveInnerProductBool :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦ solveInnerProductBool p.1 p.2)
      (encPair encUnary (encList (encPair encBits encBool))) encBits := by
  unfold solveInnerProductBool
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦ p.2.map fun q ↦ q.1 ++ [q.2])
      (encPair encUnary (encList (encPair encBits encBool))) (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.snd encUnary (encList (encPair encBits encBool))) ?_
    have hq := ComputableInPolyTime.snd
      (encPair encUnary (encList (encPair encBits encBool))) (encPair encBits encBool)
    exact ComputableInPolyTime.bitsAppend hq.fst'
      (ComputableInPolyTime.bitsCons hq.snd' (ComputableInPolyTime.const []))
  have hsucc : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦ p.1 + 1)
      (encPair encUnary (encList (encPair encBits encBool))) encUnary := by fun_prop
  have hbasis : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦
        kernelBasisBool (p.1 + 1) (p.2.map fun q ↦ q.1 ++ [q.2]))
      (encPair encUnary (encList (encPair encBits encBool))) (encList encBits) :=
    polyTime_kernelBasisBool.comp (hsucc.prod hrows)
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦
        (kernelBasisBool (p.1 + 1) (p.2.map fun q ↦ q.1 ++ [q.2])).filter
          fun v ↦ v.getD p.1 false)
      (encPair encUnary (encList (encPair encBits encBool))) (encList encBits) := by
    refine ComputableInPolyTime.filterWithInput hbasis ?_
    have hpair := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encList (encPair encBits encBool))) encBits)
    exact ComputableInPolyTime.bitsGetDWithInput hpair.snd' hpair.fst'.fst' false
  have hsol : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦
        ((kernelBasisBool (p.1 + 1) (p.2.map fun q ↦ q.1 ++ [q.2])).filter
          fun v ↦ v.getD p.1 false).headD (List.replicate (p.1 + 1) false))
      (encPair encUnary (encList (encPair encBits encBool))) encBits :=
    ComputableInPolyTime.listHeadDWithInput hfilt
      ((ComputableInPolyTime.bitsReplicate false).comp hsucc)
  exact ComputableInPolyTime.bitsTakeWithInput hsol
    (ComputableInPolyTime.fst encUnary _)

/-- `simonSolveBool` is computable in polynomial time. -/
@[fun_prop]
theorem polyTime_simonSolveBool :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ simonSolveBool p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  unfold simonSolveBool
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (kernelBasisBool p.1 p.2).filter fun v ↦ v.any id)
      (encPair encUnary (encList encBits)) (encList encBits) := by
    refine ComputableInPolyTime.filterWithInput polyTime_kernelBasisBool ?_
    have hpair := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encList encBits)) encBits)
    exact ComputableInPolyTime.bitsAnyWithInput hpair.snd'
      (ComputableInPolyTime.snd _ encBool)
  exact ComputableInPolyTime.listHeadDWithInput hfilt
    ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary _))

/-! ### Correctness of Binary Kernel Elimination -/

/-- Interpret a `List Bool` as a `BitString d` (padding with `false`). -/
private def toBitString (d : ℕ) (v : List Bool) : BitString d :=
  fun j ↦ v.getD j.1 false

private theorem ofFn_toBitString {d : ℕ} {v : List Bool} (hv : v.length = d) :
    List.ofFn (toBitString d v) = v := by
  apply List.ext_getElem (by simp [hv])
  intro i hi _
  simp [toBitString, List.getD, List.getElem?_eq_getElem (by omega : i < v.length)]

private theorem listDot_eq_dotProduct {d : ℕ} {a v : List Bool}
    (ha : a.length = d) (hv : v.length = d) :
    listDot a v = toBitString d a ⬝ᵥ toBitString d v := by
  conv_lhs => rw [← ofFn_toBitString ha, ← ofFn_toBitString hv]
  exact listDot_ofFn _ _

private theorem toBitString_zipWith_xor {d : ℕ} {u v : List Bool}
    (hu : u.length = d) (hv : v.length = d) :
    toBitString d (u.zipWith Bool.xor v) = toBitString d u + toBitString d v := by
  funext j
  have hj1 : j.1 < u.length := by omega
  have hj2 : j.1 < v.length := by omega
  have hj3 : j.1 < (u.zipWith Bool.xor v).length := by simp [hu, hv]
  simp [toBitString, List.getD, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
    List.getElem?_eq_getElem hj3, Bool.add_eq_xor]

private theorem listDot_zipWith_xor {d : ℕ} {a u v : List Bool}
    (ha : a.length = d) (hu : u.length = d) (hv : v.length = d) :
    listDot a (u.zipWith Bool.xor v) = (listDot a u ^^ listDot a v) := by
  have huv : (u.zipWith Bool.xor v).length = d := by simp [hu, hv]
  rw [listDot_eq_dotProduct ha huv, listDot_eq_dotProduct ha hu, listDot_eq_dotProduct ha hv,
    toBitString_zipWith_xor hu hv, dotProduct_add, Bool.add_eq_xor]

/-- A list `basis` of `d`-bit words spans the `𝔽₂`-kernel of a list of `d`-bit rows `R`. -/
private structure SpansKernelBool (d : ℕ) (R basis : List (List Bool)) : Prop where
  len_eq : ∀ v ∈ basis, v.length = d
  ortho : ∀ a ∈ R, ∀ v ∈ basis, listDot a v = false
  spans : ∀ w : BitString d, (∀ a ∈ R, listDot a (List.ofFn w) = false) →
    ∃ c : Fin basis.length → Bool,
      w = ∑ i : Fin basis.length, if c i then toBitString d basis[i.1] else 0

private theorem spansKernelBool_listSingles (d : ℕ) :
    SpansKernelBool d [] (listSingles d) where
  len_eq v hv := by
    rw [listSingles_eq_ofFn, List.mem_ofFn] at hv
    rcases hv with ⟨i, rfl⟩
    simp
  ortho _ ha := by simp at ha
  spans w _ := by
    have hlen : (listSingles d).length = d := by simp [listSingles]
    refine ⟨fun i ↦ w ⟨i.1, by omega⟩, funext fun j ↦ ?_⟩
    rw [Finset.sum_apply]
    have hvec (i : Fin (listSingles d).length) :
        toBitString d (listSingles d)[i.1] j = if i.1 = j.1 then true else false := by
      have hi : i.1 < d := by omega
      have hget : (listSingles d)[i.1] = List.ofFn (Pi.single (⟨i.1, hi⟩ : Fin d) true) := by
        simp [listSingles_eq_ofFn]
      rw [toBitString, hget]
      simp [List.getD, Pi.single_apply, Fin.ext_iff, Bool.zero_eq_false, eq_comm]
    rw [Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin (listSingles d).length)]
    · have hjj := hvec ⟨j.1, by omega⟩
      simp only [ite_true] at hjj
      cases hw : w j
      · simp [hw, Bool.zero_eq_false]
      · simp [hw, hjj]
    · intro i _ hij
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have hij' := hvec i
      rw [ite_eq_right hne] at hij'
      by_cases hci : w ⟨i.1, by omega⟩ = true
      · simp [hci, hij', Bool.zero_eq_false]
      · simp [hci, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem sum_ite_const_bool {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → Bool) (v : BitString d) :
    (∑ i : ι, if f i then v else 0) = if (∑ i : ι, f i) then v else 0 := by
  funext j
  rw [Finset.sum_apply]
  have hpt (i : ι) : (if f i then v else (0 : BitString d)) j = f i * v j := by
    cases f i <;> simp [Bool.zero_eq_false, Bool.mul_eq_and]
  simp_rw [hpt, ← Finset.sum_mul]
  cases ∑ i : ι, f i <;> simp [Bool.zero_eq_false, Bool.mul_eq_and]

private theorem spansKernelBool_step {d : ℕ} {R basis : List (List Bool)}
    (hR : ∀ a ∈ R, a.length = d) (hB : SpansKernelBool d R basis)
    {row : List Bool} (hrow : row.length = d) :
    SpansKernelBool d (row :: R) (kernelStepBool row basis) := by
  have hp_case :
      (∀ v ∈ basis, listDot row v = false) ∨
        (∃ p ∈ basis, p = pivotWord row basis ∧ listDot row p = true) := by
    cases hf : basis.filter (fun v ↦ listDot row v) with
    | nil =>
      left
      intro v hv
      by_contra h
      have ht : listDot row v = true := by cases hx : listDot row v <;> simp_all
      have hmem : v ∈ basis.filter (fun v ↦ listDot row v) := List.mem_filter.mpr ⟨hv, ht⟩
      rw [hf] at hmem
      simp at hmem
    | cons p rest =>
      right
      have hmem : p ∈ basis.filter (fun v ↦ listDot row v) := by
        rw [hf]
        exact List.mem_cons_self ..
      rcases List.mem_filter.mp hmem with ⟨hpB, hpr⟩
      exact ⟨p, hpB, by simp [pivotWord, hf], hpr⟩
  have hlen : ∀ v ∈ kernelStepBool row basis, v.length = d := by
    intro v hv
    unfold kernelStepBool at hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases hp_case with hall | ⟨p, hpB, hpEq, _⟩
    · simp [hall u hu, hB.len_eq u hu]
    · split_ifs
      · rw [List.length_zipWith, hB.len_eq u hu, ← hpEq, hB.len_eq p hpB, min_self]
      · exact hB.len_eq u hu
  refine ⟨hlen, ?_, ?_⟩
  · intro a ha v hv
    unfold kernelStepBool at hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases List.mem_cons.mp ha with rfl | haR
    · rcases hp_case with hall | ⟨p, hpB, hpEq, hpr⟩
      · simp [hall u hu]
      · split_ifs with hru
        · rw [listDot_zipWith_xor hrow (hB.len_eq u hu) (hpEq ▸ hB.len_eq p hpB),
            hru, ← hpEq, hpr]
          rfl
        · cases hx : listDot a u <;> simp_all
    · rcases hp_case with hall | ⟨p, hpB, hpEq, _⟩
      · simp [hall u hu, hB.ortho a haR u hu]
      · split_ifs
        · rw [listDot_zipWith_xor (hR a haR) (hB.len_eq u hu) (hpEq ▸ hB.len_eq p hpB),
            hB.ortho a haR u hu, ← hpEq, hB.ortho a haR p hpB]
          rfl
        · exact hB.ortho a haR u hu
  · intro w hw
    obtain ⟨c, hc⟩ := hB.spans w fun a ha ↦ hw a (List.mem_cons_of_mem row ha)
    have hmap_len : (kernelStepBool row basis).length = basis.length := by
      simp [kernelStepBool]
    refine ⟨fun i ↦ c ⟨i.1, hmap_len ▸ i.2⟩, ?_⟩
    have heq_sum :
        (∑ i : Fin (kernelStepBool row basis).length,
          if c ⟨i.1, hmap_len ▸ i.2⟩ then toBitString d (kernelStepBool row basis)[i.1] else 0) =
        ∑ i : Fin basis.length,
          if c i then
            toBitString d (if listDot row basis[i.1] then
              basis[i.1].zipWith Bool.xor (pivotWord row basis) else basis[i.1])
          else 0 := by
      refine Fintype.sum_equiv (finCongr hmap_len) _ _ fun i ↦ ?_
      have hget : (kernelStepBool row basis)[i.1] =
          if listDot row basis[i.1] then
            basis[i.1].zipWith Bool.xor (pivotWord row basis) else basis[i.1] :=
        List.getElem_map ..
      rw [hget]
      rfl
    rw [heq_sum]
    rcases hp_case with hall | ⟨p, hpB, hpEq, _⟩
    · rw [hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hall basis[i.1] (List.getElem_mem _)]
      rfl
    · have hrow_w : (∑ i : Fin basis.length, if c i then listDot row basis[i.1] else false) =
          false := by
        have hdot := hw row (List.mem_cons_self ..)
        rw [← ofFn_toBitString hrow, listDot_ofFn, hc, dotProduct_sum] at hdot
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hdot
        by_cases hci : c i = true
        · simp only [hci, ite_true]
          exact listDot_eq_dotProduct hrow (hB.len_eq basis[i.1] (List.getElem_mem _))
        · simp only [ite_eq_right hci, dotProduct_zero, Bool.zero_eq_false]
      have hterm (i : Fin basis.length) :
          (if c i then
            toBitString d (if listDot row basis[i.1] then
              basis[i.1].zipWith Bool.xor (pivotWord row basis) else basis[i.1])
          else 0) =
          (if c i then toBitString d basis[i.1] else 0) +
            (if (if c i then listDot row basis[i.1] else false) then
              toBitString d p else 0) := by
        by_cases hci : c i = true
        · simp only [hci, ite_true]
          by_cases hdi : listDot row basis[i.1] = true
          · simp only [hdi, ite_true, ← hpEq]
            exact toBitString_zipWith_xor (hB.len_eq basis[i.1] (List.getElem_mem _))
              (hB.len_eq p hpB)
          · simp [ite_eq_right hdi]
        · simp [ite_eq_right hci]
      simp_rw [hterm, Finset.sum_add_distrib, ← hc, sum_ite_const_bool, hrow_w]
      simp

private theorem spansKernelBool_kernelBasisBool {d : ℕ} (rows : List (List Bool))
    (hrows : ∀ a ∈ rows, a.length = d) :
    SpansKernelBool d rows (kernelBasisBool d rows) := by
  have hfold : ∀ (R : List (List Bool)) (acc : List (List Bool)) (L : List (List Bool)),
      (∀ a ∈ R, a.length = d) →
      (∀ a ∈ L, a.length = d) →
      SpansKernelBool d R acc →
      SpansKernelBool d (L.reverse ++ R) (L.foldl (fun b row ↦ kernelStepBool row b) acc) := by
    intro R acc L hR hL hacc
    induction L generalizing R acc with
    | nil => simpa using hacc
    | cons row rest ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (row :: R) (kernelStepBool row acc)
        (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hL row (List.mem_cons_self ..))
          (hR a))
        (fun a ha ↦ hL a (List.mem_cons_of_mem row ha))
        (spansKernelBool_step hR hacc (hL row (List.mem_cons_self ..)))
  have hres := hfold [] (listSingles d) rows (by simp) hrows (spansKernelBool_listSingles d)
  simp only [List.append_nil] at hres
  exact ⟨hres.len_eq,
    fun a ha v hv ↦ hres.ortho a (List.mem_reverse.mpr ha) v hv,
    fun w hw ↦ hres.spans w fun a ha ↦ hw a (List.mem_reverse.mp ha)⟩

/-- **Correctness of `solveInnerProductBool`**: if `eqs` consists of consistent equations
`(t, ⟨t, r⟩)` of width `n` whose left-hand sides span `{0, 1}ⁿ`, then `solveInnerProductBool n eqs`
recovers `List.ofFn r` exactly. -/
theorem solveInnerProductBool_eq {n : ℕ} (r : BitString n) (eqs : List (List Bool × Bool))
    (hlen : ∀ p ∈ eqs, p.1.length = n)
    (heq : ∀ p ∈ eqs, p.2 = listDot p.1 (List.ofFn r))
    (hspan : ∀ v : BitString n, (∀ p ∈ eqs, listDot p.1 (List.ofFn v) = false) → v = 0) :
    solveInnerProductBool n eqs = List.ofFn r := by
  set rows := eqs.map fun p ↦ p.1 ++ [p.2] with hrows_def
  have hrows_len : ∀ a ∈ rows, a.length = n + 1 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    simp [hlen p hp]
  set basis := kernelBasisBool (n + 1) rows with hbasis_def
  have hK : SpansKernelBool (n + 1) rows basis :=
    spansKernelBool_kernelBasisBool rows hrows_len
  let rAug : BitString (n + 1) := Fin.snoc r true
  have hrAug_dot : ∀ a ∈ rows, listDot a (List.ofFn rAug) = false := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    have hp_len := hlen p hp
    have hdot_split : listDot (p.1 ++ [p.2]) (List.ofFn rAug) =
        (listDot p.1 (List.ofFn r) ^^ p.2) := by
      have hrAug_list : List.ofFn rAug = List.ofFn r ++ [true] := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_ofFn, rAug]
        by_cases hlt : i < n
        · rw [List.getElem_append_left (by simp [hlt])]
          simp [Fin.snoc, hlt]
        · have hi_eq : i = n := by simp at hi; omega
          rw [List.getElem_append_right (by simp [hi_eq])]
          simp [hi_eq, Fin.snoc]
      rw [hrAug_list, listDot, List.zipWith_append (by simp [hp_len])]
      simp [listDot]
    rw [hdot_split, heq p hp, Bool.xor_self]
  obtain ⟨c, hc⟩ := hK.spans rAug hrAug_dot
  have hexists : ∃ v ∈ basis, v.getD n false = true := by
    by_contra hnone
    push Not at hnone
    have hlast := congrFun hc (Fin.last n)
    rw [Finset.sum_apply] at hlast
    have hzero : (∑ i : Fin basis.length,
        (if c i then toBitString (n + 1) basis[i.1] else 0) (Fin.last n)) = false := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfalse : basis[i.1].getD n false = false :=
        Bool.eq_false_iff.mpr (hnone basis[i.1] (List.getElem_mem _))
      by_cases hci : c i = true
      · simp only [hci, ite_true, toBitString, Fin.val_last, hfalse, Bool.zero_eq_false]
      · simp only [ite_eq_right hci, Pi.zero_apply, Bool.zero_eq_false]
    have hrtrue : rAug (Fin.last n) = true := by simp [rAug]
    rw [hrtrue, hzero] at hlast
    exact Bool.noConfusion hlast
  have hfilt_ne : (basis.filter fun v ↦ v.getD n false) ≠ [] := by
    intro hempty
    rcases hexists with ⟨v, hvB, hvt⟩
    have hmem : v ∈ basis.filter fun v ↦ v.getD n false :=
      List.mem_filter.mpr ⟨hvB, hvt⟩
    rw [hempty] at hmem
    simp at hmem
  cases hfilt : (basis.filter fun v ↦ v.getD n false) with
  | nil => exact absurd hfilt hfilt_ne
  | cons sol rest =>
    have hsol_mem : sol ∈ basis.filter fun v ↦ v.getD n false := by
      rw [hfilt]
      exact List.mem_cons_self ..
    rcases List.mem_filter.mp hsol_mem with ⟨hsolB, hsol_last⟩
    have hsol_len : sol.length = n + 1 := hK.len_eq sol hsolB
    have htake_len : (sol.take n).length = n := by simp [hsol_len]
    let rHat : BitString n := toBitString n (sol.take n)
    have hsol_eq : sol = List.ofFn rHat ++ [true] := by
      apply List.ext_getElem (by simp [hsol_len])
      intro i hi _
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp [hlt])]
        have hi' : i < (sol.take n).length := by omega
        simp [rHat, toBitString, List.getD, List.getElem?_eq_getElem hi', List.getElem_take]
      · have hi_eq : i = n := by omega
        rw [List.getElem_append_right (by simp [hi_eq])]
        have hget : sol.getD n false = sol[n] := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : n < sol.length)]
        rw [hget] at hsol_last
        simpa [hi_eq] using hsol_last
    have hortho : ∀ p ∈ eqs, listDot p.1 (List.ofFn (rHat + r)) = false := by
      intro p hp
      have hp_len := hlen p hp
      have hor := hK.ortho (p.1 ++ [p.2]) (List.mem_map.mpr ⟨p, hp, rfl⟩) sol hsolB
      rw [hsol_eq, listDot, List.zipWith_append (by simp [hp_len])] at hor
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Bool.and_true, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hor
      change (listDot p.1 (List.ofFn rHat) ^^ p.2) = false at hor
      rw [heq p hp] at hor
      have hdot_eq : listDot p.1 (List.ofFn rHat) = listDot p.1 (List.ofFn r) := by
        cases h1 : listDot p.1 (List.ofFn rHat) <;> cases h2 : listDot p.1 (List.ofFn r)
        · rfl
        · rw [h1, h2] at hor; exact Bool.noConfusion hor
        · rw [h1, h2] at hor; exact Bool.noConfusion hor
        · rfl
      rw [ofFn_add, listDot_zipWith_xor hp_len (by simp) (by simp), hdot_eq, Bool.xor_self]
    have hrHat_add : rHat + r = 0 := hspan (rHat + r) hortho
    have hrHat_eq : rHat = r := by
      funext j
      have hj := congrFun hrHat_add j
      simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false] at hj
      cases h1 : rHat j <;> cases h2 : r j
      · rfl
      · rw [h1, h2] at hj; exact Bool.noConfusion hj
      · rw [h1, h2] at hj; exact Bool.noConfusion hj
      · rfl
    unfold solveInnerProductBool
    dsimp only
    rw [← hrows_def, ← hbasis_def, hfilt, List.headD_cons, hsol_eq,
      List.take_left' (by simp), hrHat_eq]

/-- **Correctness of `simonSolveBool`**: if `rows` consists of `n`-bit words that determine a
nonzero hidden period `a` (the exact orthogonal vectors to all rows are `0` and `a`), then
`simonSolveBool n rows = List.ofFn a`. -/
theorem simonSolveBool_eq {n : ℕ} {a : BitString n} (ha : a ≠ 0) (rows : List (List Bool))
    (hlen : ∀ z ∈ rows, z.length = n)
    (hdet : ∀ w : BitString n, (∀ z ∈ rows, listDot z (List.ofFn w) = false) ↔ w = 0 ∨ w = a) :
    simonSolveBool n rows = List.ofFn a := by
  have hK := spansKernelBool_kernelBasisBool rows hlen
  obtain ⟨c, hc⟩ := hK.spans a ((hdet a).mpr (Or.inr rfl))
  have hexists : ∃ v ∈ kernelBasisBool n rows, v.any id = true := by
    by_contra hnone
    push Not at hnone
    apply ha
    rw [hc]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hnone (kernelBasisBool n rows)[i.1] (List.getElem_mem _)
    have hall : ∀ b ∈ (kernelBasisBool n rows)[i.1], b = false := by
      intro b hb
      by_contra hbt
      have htrue : b = true := by cases b <;> simp_all
      subst htrue
      exact hi (List.any_eq_true.mpr ⟨true, hb, rfl⟩)
    have hzero : toBitString n (kernelBasisBool n rows)[i.1] = 0 := by
      funext j
      have hj : j.1 < (kernelBasisBool n rows)[i.1].length := by
        rw [hK.len_eq _ (List.getElem_mem _)]
        exact j.2
      simp only [toBitString, List.getD, List.getElem?_eq_getElem hj, Option.getD_some,
        Pi.zero_apply, Bool.zero_eq_false]
      exact hall _ (List.getElem_mem _)
    simp [hzero]
  cases hfilt : ((kernelBasisBool n rows).filter fun v ↦ v.any id) with
  | nil =>
    rcases hexists with ⟨v, hvB, hvany⟩
    have hmem : v ∈ (kernelBasisBool n rows).filter fun v ↦ v.any id :=
      List.mem_filter.mpr ⟨hvB, hvany⟩
    rw [hfilt] at hmem
    simp at hmem
  | cons sol rest =>
    have hsol_mem : sol ∈ (kernelBasisBool n rows).filter fun v ↦ v.any id := by
      rw [hfilt]
      exact List.mem_cons_self ..
    rcases List.mem_filter.mp hsol_mem with ⟨hsolB, hsol_any⟩
    have hsol_len : sol.length = n := hK.len_eq sol hsolB
    have hsol_ortho : ∀ z ∈ rows, listDot z (List.ofFn (toBitString n sol)) = false := by
      intro z hz
      rw [ofFn_toBitString hsol_len]
      exact hK.ortho z hz sol hsolB
    have hsol_ne : toBitString n sol ≠ 0 := by
      intro h0
      obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hsol_any
      simp only [id_eq] at hbt
      subst hbt
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
      have hji := congrFun h0 ⟨i, hsol_len ▸ hi⟩
      simp only [toBitString, List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
        Pi.zero_apply, Bool.zero_eq_false] at hji
      rw [hget] at hji
      exact Bool.noConfusion hji
    have hsol_eq_a : toBitString n sol = a := ((hdet _).mp hsol_ortho).resolve_left hsol_ne
    unfold simonSolveBool
    dsimp only
    rw [hfilt, List.headD_cons, ← hsol_eq_a, ofFn_toBitString hsol_len]

/-! ### Random Spanning Probability Bound for `b = 0` Samples -/

/-- For a fixed nonzero `w : BitString n`, the fraction of pairs `(t, b) ∈ {0, 1}ⁿ × {0, 1}`
satisfying `b = false → t ⬝ᵥ w = false` is `3 / 4`. -/
private theorem card_b0_ortho_eq {n : ℕ} {w : BitString n} (hw : w ≠ 0) :
    (#(univ.filter fun p : BitString n × Bool ↦ p.2 = false → p.1 ⬝ᵥ w = false) : ℝ) =
      (3 / 4 : ℝ) * (2 ^ (n + 1) : ℝ) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hw (Subsingleton.elim _ _)
  have hsplit :
      #(univ.filter fun p : BitString n × Bool ↦ p.2 = false → p.1 ⬝ᵥ w = false) =
        #{t : BitString n | t ⬝ᵥ w = false} + Fintype.card (BitString n) := by
    have hcard_eq :
        #(univ.filter fun p : BitString n × Bool ↦ p.2 = false → p.1 ⬝ᵥ w = false) =
          ∑ b : Bool, #{t : BitString n | b = false → t ⬝ᵥ w = false} := by
      simp only [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [hcard_eq, Fintype.sum_bool]
    simp only [Bool.true_eq_false, false_imp_iff, Finset.filter_true, Finset.card_univ,
      forall_const, add_comm]
  rw [hsplit, card_dotProduct_eq_false hw, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  push_cast
  rw [pow_succ, hpow]
  ring

/-- **Random spanning bound for Theorem 3.2**: given `m` i.i.d. uniform pairs
`(t_i, b_i) ∈ {0, 1}ⁿ × {0, 1}`, the probability that the `b_i = false` vectors fail to span
`{0, 1}ⁿ` (i.e., have a common nonzero orthogonal vector) is at most `(2ⁿ - 1) * (3 / 4)ᵐ`. -/
theorem prob_not_spanning_b0_samples_le (n m : ℕ) :
    ((PMF.uniformOfFintype (Fin m → BitString n × Bool)).toOuterMeasure
      {S | ∃ w : BitString n, w ≠ 0 ∧ ∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false}).toReal
      ≤ ((2 : ℝ) ^ n - 1) * (3 / 4 : ℝ) ^ m := by
  classical
  set U := PMF.uniformOfFintype (Fin m → BitString n × Bool)
  let bad : BitString n → Finset (Fin m → BitString n × Bool) := fun w ↦
    univ.filter fun S ↦ ∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false
  set E : Finset (Fin m → BitString n × Bool) :=
    univ.filter fun S ↦ ∃ w : BitString n, w ≠ 0 ∧
      ∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false
  have hsub : E ⊆ (univ.erase (0 : BitString n)).biUnion bad := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨w, hw0, hw⟩
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hcard_bad (w : BitString n) (hw : w ≠ 0) :
      (#(bad w) : ℝ) = ((3 / 4 : ℝ) * (2 ^ (n + 1) : ℝ)) ^ m := by
    have hpi : bad w = Fintype.piFinset fun _ : Fin m ↦
        univ.filter fun p : BitString n × Bool ↦ p.2 = false → p.1 ⬝ᵥ w = false := by
      ext S
      simp [bad, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset_const, Nat.cast_pow, card_b0_ortho_eq hw]
  have hcard_E : (#E : ℝ) ≤ ((2 : ℝ) ^ n - 1) * ((3 / 4 : ℝ) * (2 ^ (n + 1) : ℝ)) ^ m := by
    have h1 : (#E : ℝ) ≤ ∑ w ∈ univ.erase (0 : BitString n), (#(bad w) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans_eq ?_
    rw [Finset.sum_congr rfl fun w hw ↦ hcard_bad w (Finset.mem_erase.mp hw).1,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsub1 : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rfl
    rw [hsub1]
  have hprob_eq :
      (U.toOuterMeasure
        {S | ∃ w : BitString n, w ≠ 0 ∧ ∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false}).toReal
        = (#E : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ m := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hcard_tot : (Fintype.card (Fin m → BitString n × Bool) : ℝ) = ((2 : ℝ) ^ (n + 1)) ^ m := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_succ]
    simp only [U, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard_tot, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rfl
  rw [hprob_eq, div_le_iff₀ (by positivity)]
  calc (#E : ℝ) ≤ ((2 : ℝ) ^ n - 1) * ((3 / 4 : ℝ) * (2 ^ (n + 1) : ℝ)) ^ m := hcard_E
    _ = ((2 : ℝ) ^ n - 1) * (3 / 4 : ℝ) ^ m * ((2 : ℝ) ^ (n + 1)) ^ m := by
        rw [mul_pow]; ring

/-- Taking `m = 3 * (n + s)` samples gives spanning failure probability at most `2⁻ˢ`. -/
theorem prob_not_spanning_b0_samples_le_two_pow_neg (n s : ℕ) :
    ((PMF.uniformOfFintype (Fin (3 * (n + s)) → BitString n × Bool)).toOuterMeasure
      {S | ∃ w : BitString n, w ≠ 0 ∧
        ∀ i : Fin (3 * (n + s)), (S i).2 = false → (S i).1 ⬝ᵥ w = false}).toReal
      ≤ (2⁻¹ : ℝ) ^ s := by
  refine (prob_not_spanning_b0_samples_le n (3 * (n + s))).trans ?_
  have hstep : (3 / 4 : ℝ) ^ 3 ≤ 2⁻¹ := by norm_num
  have hpow : (3 / 4 : ℝ) ^ (3 * (n + s)) ≤ (2⁻¹ : ℝ) ^ (n + s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hstep (n + s)
  have h2n : ((2 : ℝ) ^ n - 1) ≤ (2 : ℝ) ^ n := by linarith
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc ((2 : ℝ) ^ n - 1) * (3 / 4 : ℝ) ^ (3 * (n + s))
      ≤ (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ (n + s) :=
        mul_le_mul h2n hpow (by positivity) (by positivity)
    _ = (2⁻¹ : ℝ) ^ s := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, one_mul]

end Papers.arxiv_2608_11648
