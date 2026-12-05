module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.lipics_icalp_2026_132.Basic

import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2026_132.DegreeTruncation
import Papers.lipics_icalp_2026_132.Homogenization
import Papers.lipics_icalp_2026_132.MDHypercube
import Papers.lipics_icalp_2026_132.PermUpperLower

/-!
# Normal Forms for `VNP` via Width-2 Weakest ABPs and Width-1 General ABPs (`§3.3–§3.4`)

This module formalizes Sections `3.3` and `3.4` of `lipics-icalp-2026-132`:

1. **Classes (`VNBP2`, `VNBP1Gen`) and `VNPFull` inclusions**:
   * `vnbp2_subset_vnpFull`: polynomial-size width-2 weakest ABPs with hypercube sum lie in
     `VNPFull K` over any commutative semiring `K`.
   * `vnbp1Gen_subset_vnpFull`: polynomial-size width-1 general ABPs with hypercube sum lie in
     `VNPFull K` over any commutative semiring `K`.
2. **Width-2 Weakest ABP Normal Form (`§3.3`)**:
   * `vnpFull_eq_vnbp2_real`, `vnpFull_eq_vnbp2_nnreal`: `VNPFull S = VNBP2 S` over `MinPlusReal`
     and `MinPlusNNReal`.
3. **Width-1 General ABP Normal Form (`§3.4`)**:
   * `vnpFull_eq_vnbp1Gen_nnreal`: `VNPFull R⁺ = VNBP1Gen R⁺`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Part 1: `VNBP2`, `VNBP1Gen`, and inclusions in `VNPFull` (`§3.3–§3.4`) -/

section ABPClasses

/-- Formal polynomial computed by a general layered ABP of width `w`. -/
noncomputable def generalABPPoly {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : GeneralABP K n w) : MvPolynomial (Fin n) K :=
  (List.ofFn fun k => Matrix.of fun u v => (Γ.edge k u v).toPoly).prod Γ.src Γ.snk

theorem eval_generalABPPoly {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : GeneralABP K n w) (x : Fin n → K) :
    MvPolynomial.eval x (generalABPPoly Γ) = Γ.eval x := by
  have hmat : (MvPolynomial.eval x).mapMatrix
      (List.ofFn fun k => Matrix.of fun u v => (Γ.edge k u v).toPoly).prod =
      (List.ofFn fun k => Matrix.of fun u v => (Γ.edge k u v).eval x).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    ext u v
    simp
  exact congrFun (congrFun hmat Γ.src) Γ.snk

/-- `VNBP2 K`: polynomial families expressible as a hypercube sum over a polynomial-sized width-2
weakest ABP (`§3.3`). -/
@[expose] def VNBP2 (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧
    ∃ (q : ℕ → ℕ) (Γ : ∀ n, WeakestABP K (f.vars n + q n + q n) 2),
      PolynomiallyBounded q ∧
      PolynomiallyBounded (fun n => (Γ n).layers) ∧
      ∀ n x, MvPolynomial.eval x (f.poly n) =
        hypercubeFunSum (q n) (q n) (le_refl (q n)) (Γ n).poly x}

/-- `VNBP1Gen K`: polynomial families expressible as a hypercube sum over a polynomial-sized
width-1 general ABP whose edge labels are affine linear forms (`§3.4`). -/
@[expose] def VNBP1Gen (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧
    ∃ (q : ℕ → ℕ) (Γ : ∀ n, GeneralABP K (f.vars n + q n + q n) 1),
      PolynomiallyBounded q ∧
      PolynomiallyBounded (fun n => (Γ n).layers) ∧
      ∀ n x, MvPolynomial.eval x (f.poly n) =
        hypercubeFunSum (q n) (q n) (le_refl (q n)) (generalABPPoly (Γ n)) x}

private theorem totalDegree_weakestABP_poly_le {K : Type*} [CommSemiring K] {N w : ℕ}
    (Γ : WeakestABP K N w) : Γ.poly.totalDegree ≤ Γ.layers := by
  classical
  have hprod : ∀ (L : ℕ) (M : Fin L → Matrix (Fin w) (Fin w) (MvPolynomial (Fin N) K)),
      (∀ k u v, (M k u v).totalDegree ≤ 1) →
      ∀ u v, ((List.ofFn M).prod u v).totalDegree ≤ L := by
    intro L
    induction L with
    | zero =>
      intro M _ u v
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      split_ifs <;> simp
    | succ L ih =>
      intro M hM u v
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      refine totalDegree_finsetSum_le fun t _ => (totalDegree_mul _ _).trans ?_
      have h1 : (M 0 u t).totalDegree ≤ 1 := hM 0 u t
      have h2 : ((List.ofFn fun k : Fin L => M k.succ).prod t v).totalDegree ≤ L :=
        ih (fun k => M k.succ) (fun k => hM k.succ) t v
      omega
  refine hprod Γ.layers Γ.layerPolyMatrix (fun k u v => ?_) Γ.src Γ.snk
  cases he : Γ.edge k u v with
  | var i =>
    simpa [WeakestABP.layerPolyMatrix_apply, he] using
      totalDegree_X_le (K := K) i
  | const c => simp [WeakestABP.layerPolyMatrix_apply, he]

private noncomputable def matEntryEval {K : Type*} [CommSemiring K] {N : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin N) K)) (u v : Fin 2) :
    (Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K :=
  fun x => MvPolynomial.eval₂Hom MvPolynomial.C x (M u v)

private noncomputable def w2BaseSet (K : Type*) [CommSemiring K] (N : ℕ) :
    Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
  inputs N ∪ ({fun _ => (0 : MvPolynomial (Fin N) K)} ∪ {fun _ => 1})

private theorem synth_weakestLabel {K : Type*} [CommSemiring K] {N : ℕ}
    {s' : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K)}
    (hs' : w2BaseSet K N ⊆ s') (l : WeakestLabel K N) :
    Synthesis (arithInterpretationWith K MvPolynomial.C) s'
      {fun x => MvPolynomial.eval₂Hom MvPolynomial.C x l.toPoly} 1 := by
  cases l with
  | var i =>
    refine (Synthesis.of_mem (hs' (Or.inl ⟨i, rfl⟩))).mono Set.Subset.rfl ?_ (by decide)
    intro _ hmem; rcases hmem with rfl
    ext x; simp
  | const c =>
    refine (Synthesis.arith_const (constant := MvPolynomial.C) c).mono Set.Subset.rfl ?_ le_rfl
    intro _ hmem; rcases hmem with rfl
    ext x; simp

private theorem synth_w2_step {K : Type*} [CommSemiring K] {N : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (WeakestLabel K N))
    (P Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin N) K))
    (hQ : ∀ u v, Q u v = (M u 0).toPoly * P 0 v + (M u 1).toPoly * P 1 v) :
    let Sprev : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
      w2BaseSet K N ∪ {matEntryEval P 0 0, matEntryEval P 0 1,
        matEntryEval P 1 0, matEntryEval P 1 1}
    Synthesis (arithInterpretationWith K MvPolynomial.C) Sprev
      (w2BaseSet K N ∪ {matEntryEval Q 0 0, matEntryEval Q 0 1,
        matEntryEval Q 1 0, matEntryEval Q 1 1})
      20 := by
  classical
  intro Sprev
  have hPmem : ∀ u v : Fin 2, matEntryEval P u v ∈ Sprev := fun u v => by
    fin_cases u <;> fin_cases v
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hentry : ∀ u v : Fin 2,
      Synthesis (arithInterpretationWith K MvPolynomial.C) Sprev {matEntryEval Q u v} 5 :=
    fun u v => by
      have ha0 := synth_weakestLabel (s' := Sprev) Set.subset_union_left (M u 0)
      have ha1 := synth_weakestLabel (s' := Sprev) Set.subset_union_left (M u 1)
      have hb0 := Synthesis.of_mem (I := arithInterpretationWith K MvPolynomial.C) (hPmem 0 v)
      have hb1 := Synthesis.of_mem (I := arithInterpretationWith K MvPolynomial.C) (hPmem 1 v)
      have hm0 := ha0.combine hb0
        (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      have hm1 := ha1.combine hb1
        (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      have hadd := hm0.combine hm1
        (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      have hfun : (fun x => MvPolynomial.eval₂Hom MvPolynomial.C x (M u 0).toPoly *
          matEntryEval P 0 v x +
          MvPolynomial.eval₂Hom MvPolynomial.C x (M u 1).toPoly *
          matEntryEval P 1 v x) = matEntryEval Q u v := by
        funext x
        simp only [matEntryEval, hQ u v, map_add, map_mul]
      rw [hfun] at hadd
      exact hadd.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hkeep : Synthesis (arithInterpretationWith K MvPolynomial.C) Sprev (w2BaseSet K N) 0 :=
    Synthesis.of_subset Set.subset_union_left
  exact (hkeep.union ((hentry 0 0).union ((hentry 0 1).union
    ((hentry 1 0).union (hentry 1 1))))).mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem w2_mono_source {σ : Signature} {R : Type*} {N : ℕ}
    {I : (op : σ.Op) → (Fin (σ.Arity op) → R) → R}
    {s₁ s₂ t : Set ((Fin N → R) → R)} {k : ℕ}
    (h : Synthesis I s₂ t k) : Synthesis I (s₁ ∪ s₂) t k :=
  h.mono Set.subset_union_right Set.Subset.rfl le_rfl

private theorem exists_circuit_weakestABP2 {K : Type*} [CommSemiring K] {N : ℕ}
    (Γ : WeakestABP K N 2) :
    ∃ c : Circuit (arithSignature K) N 1,
      c.size ≤ 20 * Γ.layers + 4 ∧ ComputesPolyFun c Γ.poly := by
  classical
  let R := MvPolynomial (Fin N) K
  have hmat1 : {matEntryEval (1 : Matrix (Fin 2) (Fin 2) R) 0 0,
      matEntryEval 1 0 1, matEntryEval 1 1 0, matEntryEval 1 1 1} ⊆ w2BaseSet K N := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · have : matEntryEval (1 : Matrix (Fin 2) (Fin 2) R) 0 0 = fun _ => 1 := funext fun x => by
        simp [matEntryEval]
      rw [this]; exact Or.inr (Or.inr rfl)
    · have : matEntryEval (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = fun _ => 0 := funext fun x => by
        simp [matEntryEval]
      rw [this]; exact Or.inr (Or.inl rfl)
    · have : matEntryEval (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = fun _ => 0 := funext fun x => by
        simp [matEntryEval]
      rw [this]; exact Or.inr (Or.inl rfl)
    · have : matEntryEval (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = fun _ => 1 := funext fun x => by
        simp [matEntryEval]
      rw [this]; exact Or.inr (Or.inr rfl)
  have hpref : ∀ (L : ℕ) (M : Fin L → Matrix (Fin 2) (Fin 2) (WeakestLabel K N)),
      let P : Matrix (Fin 2) (Fin 2) R :=
        (List.ofFn fun k => Matrix.of fun u v => (M k u v).toPoly).prod
      Synthesis (arithInterpretationWith K MvPolynomial.C) (w2BaseSet K N)
        (w2BaseSet K N ∪ {matEntryEval P 0 0, matEntryEval P 0 1,
          matEntryEval P 1 0, matEntryEval P 1 1})
        (20 * L) := by
    intro L
    induction L with
    | zero =>
      intro M P
      have hP : P = 1 := by simp [P]
      rw [hP, Set.union_eq_left.mpr hmat1]
      exact (Synthesis.of_subset Set.Subset.rfl).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    | succ L ih =>
      intro M P
      let Ptail : Matrix (Fin 2) (Fin 2) R :=
        (List.ofFn fun k : Fin L => Matrix.of fun u v => (M k.succ u v).toPoly).prod
      have hP_eq : ∀ u v, P u v = (M 0 u 0).toPoly * Ptail 0 v +
          (M 0 u 1).toPoly * Ptail 1 v := fun u v => by
        have hm : P = (Matrix.of fun u' v' => (M 0 u' v').toPoly) * Ptail := by
          simp only [P, List.ofFn_succ, List.prod_cons, Ptail]
        rw [hm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.of_apply]
      have hstep := w2_mono_source (s₁ := w2BaseSet K N) (synth_w2_step (M 0) Ptail P hP_eq)
      exact ((ih (fun k => M k.succ)).trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hbase : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      (w2BaseSet K N) 2 := by
    have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
        {fun _ => (0 : R)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
    have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
        {fun _ => (1 : R)} 1 := by
      simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
    exact (Synthesis.of_subset (Set.Subset.rfl : inputs N ⊆ inputs N)).union (hc0.union hc1)
  have hpref' := w2_mono_source (s₁ := inputs N) (hpref Γ.layers Γ.edge)
  have hgoal := (hbase.trans hpref').mono Set.Subset.rfl
    (show ({matEntryEval Γ.prodPolyMatrix Γ.src Γ.snk} :
        Set ((Fin N → R) → R)) ⊆ _ from Set.singleton_subset_iff.mpr <| by
      generalize Γ.src = s; generalize Γ.snk = t
      fin_cases s <;> fin_cases t
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))) le_rfl
  obtain ⟨c, hpoly, hsz⟩ := hgoal.exists_circuit_polynomial
  refine ⟨c, hsz.trans (by omega), fun x => ?_⟩
  rw [← Circuit.eval_polynomial, hpoly]
  simp only [matEntryEval, WeakestABP.poly_eq]
  have hid : MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X Γ.poly = Γ.poly := by
    induction Γ.poly using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp
    | mul_X p i hp => simp
  exact congrArg (MvPolynomial.eval x) hid

private theorem totalDegree_linearForm_le {K : Type*} [CommSemiring K] {N : ℕ}
    (L : LinearForm K N) : L.toPoly.totalDegree ≤ 1 := by
  rw [LinearForm.toPoly_eq]
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  simpa using Nat.add_le_add_left (totalDegree_X_le i) 0

private theorem list_prod_one_apply {K : Type*} [CommSemiring K] :
    ∀ (L : ℕ) (M : Fin L → Matrix (Fin 1) (Fin 1) K),
      (List.ofFn M).prod 0 0 = ∏ k : Fin L, M k 0 0
  | 0, _ => by simp
  | L + 1, M => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one, Fin.prod_univ_succ]
    congr 1
    exact list_prod_one_apply L fun k => M k.succ

private theorem totalDegree_generalABPPoly_le {K : Type*} [CommSemiring K] {N : ℕ}
    (Γ : GeneralABP K N 1) : (generalABPPoly Γ).totalDegree ≤ Γ.layers := by
  classical
  have hsrc : Γ.src = 0 := Subsingleton.elim _ _
  have hsnk : Γ.snk = 0 := Subsingleton.elim _ _
  rw [generalABPPoly, hsrc, hsnk, list_prod_one_apply]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ k : Fin Γ.layers, (Matrix.of (fun u v => (Γ.edge k u v).toPoly) 0 0).totalDegree
      ≤ ∑ _k : Fin Γ.layers, 1 := Finset.sum_le_sum fun k _ => totalDegree_linearForm_le _
    _ = Γ.layers := by simp

private theorem exists_circuit_generalABP1 {K : Type*} [CommSemiring K] {N : ℕ}
    (Γ : GeneralABP K N 1) :
    ∃ c : Circuit (arithSignature K) N 1,
      c.size ≤ Γ.layers * (3 * N + 4) + 3 ∧ ComputesPolyFun c (generalABPPoly Γ) := by
  classical
  let R := MvPolynomial (Fin N) K
  let s₀ : Set ((Fin N → R) → R) := inputs N ∪ ({fun _ => (0 : R)} ∪ {fun _ => (1 : R)})
  have h0 : (fun _ => (0 : R)) ∈ s₀ := Or.inr (Or.inl rfl)
  have h1 : (fun _ => (1 : R)) ∈ s₀ := Or.inr (Or.inr rfl)
  have hx (i : Fin N) : (fun x => x i) ∈ s₀ := Or.inl ⟨i, rfl⟩
  have hform : ∀ L : LinearForm K N,
      Synthesis (arithInterpretationWith K MvPolynomial.C) s₀
        {fun x => MvPolynomial.C L.const + ∑ i : Fin N, MvPolynomial.C (L.coeff i) * x i}
        (3 * N + 2) := fun L => by
    have hs := Synthesis.arith_sum (constant := MvPolynomial.C) (Finset.univ : Finset (Fin N))
      (fun i x => MvPolynomial.C (L.coeff i) * x i) (fun _ => 2) h0 fun i _ =>
        Synthesis.combine (Synthesis.arith_const (constant := MvPolynomial.C) (L.coeff i))
          (Synthesis.of_mem (hx i))
          (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    have hc := Synthesis.arith_const (constant := MvPolynomial.C) (s := s₀) L.const
    exact (hc.combine hs
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
      Set.Subset.rfl Set.Subset.rfl (by simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; omega)
  have hprod := synth_poly_prod (Finset.univ : Finset (Fin Γ.layers))
    (fun k x => MvPolynomial.C (Γ.edge k 0 0).const +
      ∑ i : Fin N, MvPolynomial.C ((Γ.edge k 0 0).coeff i) * x i)
    (fun _ => 3 * N + 2) h1 fun k _ => hform (Γ.edge k 0 0)
  have hbase : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N) s₀ 2 := by
    have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
        {fun _ => (0 : R)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
    have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
        {fun _ => (1 : R)} 1 := by
      simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
    exact (Synthesis.of_subset (Set.Subset.rfl : inputs N ⊆ inputs N)).union (hc0.union hc1)
  have hprod' := w2_mono_source (s₁ := inputs N) hprod
  have hgoal := (hbase.trans hprod').mono Set.Subset.rfl Set.Subset.rfl le_rfl
  obtain ⟨c, hpoly, hsz⟩ := hgoal.exists_circuit_polynomial
  refine ⟨c, hsz.trans ?_, fun x => ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  · rw [← Circuit.eval_polynomial, hpoly]
    have hsrc : Γ.src = 0 := Subsingleton.elim _ _
    have hsnk : Γ.snk = 0 := Subsingleton.elim _ _
    simp [generalABPPoly, hsrc, hsnk, list_prod_one_apply, LinearForm.toPoly_eq]

theorem vnbp2_subset_vnpFull {K : Type*} [CommSemiring K] : VNBP2 K ⊆ VNPFull K := by
  rintro f ⟨hpf, q, Γ, hq, hlay, hfeq⟩
  choose c hc_sz hc_eval using fun n => exists_circuit_weakestABP2 (Γ n)
  refine ⟨hpf, q, fun n => (Γ n).poly, ?_, hfeq⟩
  have hvars : PolynomiallyBounded (fun n => f.vars n + q n + q n) :=
    (hpf.1.add hq).add hq
  have hdeg : PolynomiallyBounded (fun n => (Γ n).poly.totalDegree) :=
    hlay.mono_of_le fun n => totalDegree_weakestABP_poly_le (Γ n)
  have hc_poly : PolynomiallyBounded (fun n => (c n).size) :=
    ((PolynomiallyBounded.const 20).mul hlay |>.add (PolynomiallyBounded.const 4)).mono_of_le hc_sz
  exact ⟨⟨hvars, hdeg⟩, c, hc_poly, hc_eval⟩

theorem vnbp1Gen_subset_vnpFull {K : Type*} [CommSemiring K] : VNBP1Gen K ⊆ VNPFull K := by
  rintro f ⟨hpf, q, Γ, hq, hlay, hfeq⟩
  choose c hc_sz hc_eval using fun n => exists_circuit_generalABP1 (Γ n)
  refine ⟨hpf, q, fun n => generalABPPoly (Γ n), ?_, hfeq⟩
  have hvars : PolynomiallyBounded (fun n => f.vars n + q n + q n) :=
    (hpf.1.add hq).add hq
  have hdeg : PolynomiallyBounded (fun n => (generalABPPoly (Γ n)).totalDegree) :=
    hlay.mono_of_le fun n => totalDegree_generalABPPoly_le (Γ n)
  have h3N4 : PolynomiallyBounded (fun n => 3 * (f.vars n + q n + q n) + 4) :=
    ((PolynomiallyBounded.const 3).mul hvars).add (PolynomiallyBounded.const 4)
  have hc_poly : PolynomiallyBounded (fun n => (c n).size) :=
    ((hlay.mul h3N4).add (PolynomiallyBounded.const 3)).mono_of_le hc_sz
  exact ⟨⟨hvars, hdeg⟩, c, hc_poly, hc_eval⟩

end ABPClasses

/-! ### Part 2: Width-2 Weakest ABP Gadgets (`§3.3`) -/

section Width2Gadgets

/-- Normal form for a width-2 weakest ABP: `src = 0`, `snk = 0`, and product polynomial matrix
`![![P, 0], ![0, 0]]`. -/
private def NormalW2 {K : Type*} [CommSemiring K] {N : ℕ}
    (Γ : WeakestABP K N 2) (P : MvPolynomial (Fin N) K) : Prop :=
  Γ.src = 0 ∧ Γ.snk = 0 ∧ Γ.prodPolyMatrix = Matrix.of ![![P, 0], ![0, 0]]

private theorem normalW2_poly {K : Type*} [CommSemiring K] {N : ℕ}
    {Γ : WeakestABP K N 2} {P : MvPolynomial (Fin N) K} (h : NormalW2 Γ P) :
    Γ.poly = P := by
  rw [WeakestABP.poly_eq, h.1, h.2.1, h.2.2]
  rfl

private def w2Mat {K : Type*} {N : ℕ} (a b c d : WeakestLabel K N) :
    Matrix (Fin 2) (Fin 2) (WeakestLabel K N) :=
  ![![a, b], ![c, d]]

private theorem w2Mat_poly {K : Type*} [CommSemiring K] {N : ℕ}
    (a b c d : WeakestLabel K N) :
    (Matrix.of fun u v => (w2Mat a b c d u v).toPoly) =
      Matrix.of ![![a.toPoly, b.toPoly], ![c.toPoly, d.toPoly]] := by
  ext u v
  fin_cases u <;> fin_cases v <;> rfl

private theorem w2Mat_mul_acc {K : Type*} [CommSemiring K] (s t a b c d : K) :
    Matrix.of ![![s, t], ![0, 0]] * Matrix.of ![![a, b], ![c, d]] =
      Matrix.of ![![s * a + t * c, s * b + t * d], ![0, 0]] := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def w2Leaf {K : Type*} [CommSemiring K] {N : ℕ} (lbl : WeakestLabel K N) :
    WeakestABP K N 2 where
  layers := 1
  edge _ := w2Mat lbl (.const (0 : K)) (.const (0 : K)) (.const (0 : K))
  src := 0
  snk := 0

private theorem normalW2_w2Leaf {K : Type*} [CommSemiring K] {N : ℕ}
    (lbl : WeakestLabel K N) : NormalW2 (w2Leaf lbl) lbl.toPoly := by
  refine ⟨rfl, rfl, ?_⟩
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [WeakestABP.prodPolyMatrix_eq, w2Leaf, WeakestABP.layerPolyMatrix_eq, w2Mat]

private def w2Concat {K : Type*} {N : ℕ}
    (Γ₁ Γ₂ : WeakestABP K N 2) : WeakestABP K N 2 where
  layers := Γ₁.layers + Γ₂.layers
  edge := Fin.addCases Γ₁.edge Γ₂.edge
  src := 0
  snk := 0

private theorem list_ofFn_addCases {α : Type*} {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.addCases f g) = List.ofFn f ++ List.ofFn g := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, List.getElem_append]
  split_ifs with h
  · have hm : i < m := by simpa [List.length_ofFn] using h
    simp [Fin.addCases, hm]
  · have hm : ¬ i < m := by simpa [List.length_ofFn] using h
    simp [Fin.addCases, hm]

private theorem normalW2_w2Concat {K : Type*} [CommSemiring K] {N : ℕ}
    {Γ₁ Γ₂ : WeakestABP K N 2} {P₁ P₂ : MvPolynomial (Fin N) K}
    (h₁ : NormalW2 Γ₁ P₁) (h₂ : NormalW2 Γ₂ P₂) :
    NormalW2 (w2Concat Γ₁ Γ₂) (P₁ * P₂) := by
  refine ⟨rfl, rfl, ?_⟩
  have hcomp : (w2Concat Γ₁ Γ₂).layerPolyMatrix =
      Fin.addCases Γ₁.layerPolyMatrix Γ₂.layerPolyMatrix := by
    funext k
    rcases lt_or_ge k.val Γ₁.layers with hk | hk
    · have hk' : k = Fin.castAdd Γ₂.layers ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk']
      ext u v
      simp only [WeakestABP.layerPolyMatrix_apply, w2Concat]
      rw [Fin.addCases_left, Fin.addCases_left]
      rfl
    · have hklt : k.val < Γ₁.layers + Γ₂.layers := k.isLt
      have hk' : k = Fin.natAdd Γ₁.layers ⟨k.val - Γ₁.layers, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hk']
      ext u v
      simp only [WeakestABP.layerPolyMatrix_apply, w2Concat]
      rw [Fin.addCases_right, Fin.addCases_right]
      rfl
  have hprod : (w2Concat Γ₁ Γ₂).prodPolyMatrix = Γ₁.prodPolyMatrix * Γ₂.prodPolyMatrix := by
    rw [WeakestABP.prodPolyMatrix_eq, hcomp]
    change (List.ofFn (Fin.addCases Γ₁.layerPolyMatrix Γ₂.layerPolyMatrix)).prod = _
    rw [list_ofFn_addCases, List.prod_append]
    rfl
  rw [hprod, h₁.2.2, h₂.2.2]
  simpa using w2Mat_mul_acc P₁ 0 P₂ 0 0 0

private def w2ListProd {K : Type*} [CommSemiring K] {N : ℕ} :
    List (WeakestABP K N 2) → WeakestABP K N 2
  | [] => w2Leaf (.const (1 : K))
  | Γ :: rest => w2Concat Γ (w2ListProd rest)

private theorem normalW2_w2ListProd {K : Type*} [CommSemiring K] {N : ℕ} :
    ∀ (L : List (WeakestABP K N 2 × MvPolynomial (Fin N) K)),
      (∀ p ∈ L, NormalW2 p.1 p.2) →
      NormalW2 (w2ListProd (L.map Prod.fst)) (L.map Prod.snd).prod
  | [], _ => by simpa [w2ListProd, WeakestLabel.toPoly] using normalW2_w2Leaf (.const (1 : K))
  | p :: rest, h => by
    simp only [List.map_cons, List.prod_cons, w2ListProd]
    exact normalW2_w2Concat (h p (List.mem_cons_self ..))
      (normalW2_w2ListProd rest fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem layers_w2ListProd_le {K : Type*} [CommSemiring K] {N : ℕ} :
    ∀ L : List (WeakestABP K N 2),
      (w2ListProd L).layers ≤ (L.map WeakestABP.layers).sum + 1
  | [] => by simp [w2ListProd, w2Leaf]
  | Γ :: rest => by
    have ih := layers_w2ListProd_le rest
    simp only [w2ListProd, w2Concat, List.map_cons, List.sum_cons]
    omega

private def w2ABPFromList {K : Type*} {N : ℕ}
    (mats : List (Matrix (Fin 2) (Fin 2) (WeakestLabel K N))) : WeakestABP K N 2 where
  layers := mats.length
  edge k := mats.get k
  src := 0
  snk := 0

private theorem prodPolyMatrix_w2ABPFromList {K : Type*} [CommSemiring K] {N : ℕ}
    (mats : List (Matrix (Fin 2) (Fin 2) (WeakestLabel K N))) :
    (w2ABPFromList mats).prodPolyMatrix =
      (mats.map fun M => Matrix.of fun u v => (M u v).toPoly).prod := by
  change (List.ofFn fun k => Matrix.of fun u v => ((w2ABPFromList mats).edge k u v).toPoly).prod = _
  congr 1
  refine List.ext_getElem (by simp [w2ABPFromList]) fun i hi1 hi2 => ?_
  simp [w2ABPFromList]

private theorem toPoly_const {K : Type*} [CommSemiring K] {N : ℕ} (c : K) :
    (WeakestLabel.const c : WeakestLabel K N).toPoly = MvPolynomial.C c := rfl

private def w2Sum {K : Type*} [CommSemiring K] {N : ℕ}
    (ls : List (WeakestLabel K N)) : WeakestABP K N 2 :=
  w2ABPFromList
    ([w2Mat (.const (0 : K)) (.const (1 : K)) (.const (0 : K)) (.const (0 : K))] ++
      (ls.map fun l => w2Mat (.const (1 : K)) (.const (0 : K)) l (.const (1 : K))) ++
      [w2Mat (.const (1 : K)) (.const (0 : K)) (.const (0 : K)) (.const (0 : K))])

private theorem prod_w2Sum_mid {K : Type*} [CommSemiring K] {N : ℕ}
    (ls : List (WeakestLabel K N)) (S : MvPolynomial (Fin N) K) :
    Matrix.of ![![S, 1], ![0, 0]] *
      (ls.map (fun l => Matrix.of fun u v =>
        (w2Mat (.const (1 : K)) (.const (0 : K)) l (.const (1 : K)) u v).toPoly)).prod =
      Matrix.of ![![S + (ls.map WeakestLabel.toPoly).sum, 1], ![0, 0]] := by
  induction ls generalizing S with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc]
    rw [w2Mat_poly]
    simp only [toPoly_const, map_one, map_zero]
    have hmul : Matrix.of ![![S, 1], ![0, 0]] * Matrix.of ![![1, 0], ![l.toPoly, 1]] =
        Matrix.of ![![S + l.toPoly, 1], ![0, 0]] := by
      simpa using w2Mat_mul_acc S 1 (1 : MvPolynomial (Fin N) K) 0 l.toPoly 1
    rw [hmul, ih (S + l.toPoly), add_assoc]

private theorem normalW2_w2Sum {K : Type*} [CommSemiring K] {N : ℕ}
    (ls : List (WeakestLabel K N)) :
    NormalW2 (w2Sum ls) (ls.map WeakestLabel.toPoly).sum := by
  refine ⟨rfl, rfl, ?_⟩
  rw [w2Sum, prodPolyMatrix_w2ABPFromList]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.map_map, Function.comp_def]
  rw [w2Mat_poly]
  simp only [toPoly_const, map_zero, map_one]
  have h1 := prod_w2Sum_mid ls 0
  rw [zero_add] at h1
  rw [h1, w2Mat_poly]
  simp only [toPoly_const, map_one, map_zero]
  simpa using w2Mat_mul_acc ((ls.map WeakestLabel.toPoly).sum) (1 : MvPolynomial (Fin N) K)
    1 0 0 0

private def w2ProdOr {K : Type*} [CommSemiring K] {N : ℕ}
    (a : WeakestLabel K N) (bs : List (WeakestLabel K N)) : WeakestABP K N 2 :=
  w2ABPFromList
    ([w2Mat (.const (1 : K)) a (.const (0 : K)) (.const (0 : K))] ++
      (bs.map fun b => w2Mat b (.const (0 : K)) (.const (0 : K)) (.const (1 : K))) ++
      [w2Mat (.const (1 : K)) (.const (0 : K)) (.const (1 : K)) (.const (0 : K))])

private theorem prod_w2ProdOr_mid {K : Type*} [CommSemiring K] {N : ℕ}
    (a : MvPolynomial (Fin N) K) (bs : List (WeakestLabel K N)) (P : MvPolynomial (Fin N) K) :
    Matrix.of ![![P, a], ![0, 0]] *
      (bs.map (fun b => Matrix.of fun u v =>
        (w2Mat b (.const (0 : K)) (.const (0 : K)) (.const (1 : K)) u v).toPoly)).prod =
      Matrix.of ![![P * (bs.map WeakestLabel.toPoly).prod, a], ![0, 0]] := by
  induction bs generalizing P with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [w2Mat_poly]
    simp only [toPoly_const, map_zero, map_one]
    have hmul : Matrix.of ![![P, a], ![0, 0]] * Matrix.of ![![b.toPoly, 0], ![0, 1]] =
        Matrix.of ![![P * b.toPoly, a], ![0, 0]] := by
      simpa using w2Mat_mul_acc P a b.toPoly 0 0 1
    rw [hmul, ih (P * b.toPoly), mul_assoc]

private theorem normalW2_w2ProdOr {K : Type*} [CommSemiring K] {N : ℕ}
    (a : WeakestLabel K N) (bs : List (WeakestLabel K N)) :
    NormalW2 (w2ProdOr a bs) (a.toPoly + (bs.map WeakestLabel.toPoly).prod) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [w2ProdOr, prodPolyMatrix_w2ABPFromList]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.map_map, Function.comp_def]
  rw [w2Mat_poly]
  simp only [toPoly_const, map_one, map_zero]
  have h1 := prod_w2ProdOr_mid a.toPoly bs 1
  rw [one_mul] at h1
  rw [h1, w2Mat_poly]
  simp only [toPoly_const, map_one, map_zero]
  simpa [add_comm] using w2Mat_mul_acc ((bs.map WeakestLabel.toPoly).prod) a.toPoly
    (1 : MvPolynomial (Fin N) K) 0 1 0

end Width2Gadgets

/-! ### Part 3: Reduction from `MDPreGraph` to Width-2 Weakest ABP & Width-1 General ABP -/

section Reduction

private theorem bool_one_add_boolToSemiring {K : Type*} [CommSemiring K]
    (h11 : (1 : K) + 1 = 1) (b : Bool) : (1 : K) + boolToSemiring b = 1 := by
  cases b <;> simp [h11]

private theorem bool_one_add_finset_sum {K : Type*} [CommSemiring K]
    (h11 : (1 : K) + 1 = 1) {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (1 : K) + ∑ i ∈ s, boolToSemiring (f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, bool_one_add_boolToSemiring h11, ih]

private theorem add_gate_collapse {K : Type*} [CommSemiring K] (h11 : (1 : K) + 1 = 1)
    (pu a0 a1 : Bool) :
    (boolToSemiring (K := K) (!pu) + boolToSemiring pu *
      (boolToSemiring a0 * boolToSemiring (!a1) +
        boolToSemiring (!a0) * boolToSemiring a1)) =
      (boolToSemiring (!pu) + boolToSemiring a0 + boolToSemiring a1) *
        (boolToSemiring (!pu) + boolToSemiring (!a0) + boolToSemiring (!a1)) := by
  cases pu <;> cases a0 <;> cases a1 <;> simp [h11]

private theorem incoming_collapse {K : Type*} [CommSemiring K] (h11 : (1 : K) + 1 = 1)
    {ι : Type*} (s : Finset ι) (pv : Bool) (a : ι → Bool) :
    (boolToSemiring (K := K) (!pv) + boolToSemiring pv * ∑ e ∈ s, boolToSemiring (a e)) =
      boolToSemiring (!pv) + ∑ e ∈ s, boolToSemiring (a e) := by
  cases pv
  · simp only [Bool.not_false, boolToSemiring_true, boolToSemiring_false, zero_mul, add_zero]
    exact (bool_one_add_finset_sum h11 s a).symm
  · simp

private theorem one_add_nnreal_eq_one (y : MinPlusNNReal) : (1 : MinPlusNNReal) + y = 1 :=
  MinTropical.add_eq_left (one_le_of_nnreal y)

private theorem edge_collapse_nnreal (ae pu pc : Bool) :
    (boolToSemiring (K := MinPlusNNReal) (!ae) +
      boolToSemiring ae * boolToSemiring pu * boolToSemiring pc) =
      (boolToSemiring (!ae) + boolToSemiring pu) *
        (boolToSemiring (!ae) + boolToSemiring pc) := by
  cases ae <;> cases pu <;> cases pc <;> simp

private theorem leaf_collapse_nnreal (pu : Bool) (y : MinPlusNNReal) :
    boolToSemiring (K := MinPlusNNReal) (!pu) + boolToSemiring pu * y =
      boolToSemiring (!pu) + y := by
  cases pu <;> simp [one_add_nnreal_eq_one]

private theorem mul_collapse_nnreal (pu a0 a1 : Bool) :
    (boolToSemiring (K := MinPlusNNReal) (!pu) +
      boolToSemiring pu * boolToSemiring a0 * boolToSemiring a1) =
      (boolToSemiring (!pu) + boolToSemiring a0) *
        (boolToSemiring (!pu) + boolToSemiring a1) := by
  cases pu <;> cases a0 <;> cases a1 <;> simp

private abbrev vCard (V : Type*) [Fintype V] : ℕ := Fintype.card V
private abbrev eCard (V : Type*) [Fintype V] : ℕ := Fintype.card (V × Fin 2)
private abbrev qExtra (V : Type*) [Fintype V] : ℕ := vCard V + eCard V

section IndexPacking

variable (n q₀ : ℕ) (V : Type*) [Fintype V]

private noncomputable def paJoin :
    (V → Bool) × (V × Fin 2 → Bool) ≃ (Fin (qExtra V) → Bool) where
  toFun pa := Fin.append (pa.1 ∘ (Fintype.equivFin V).symm)
    (pa.2 ∘ (Fintype.equivFin (V × Fin 2)).symm)
  invFun e₁ :=
    (fun v => e₁ (Fin.castAdd (eCard V) (Fintype.equivFin V v)),
     fun e => e₁ (Fin.natAdd (vCard V) (Fintype.equivFin (V × Fin 2) e)))
  left_inv pa := by
    ext v
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv e₁ := by
    ext i
    dsimp only
    rcases Nat.lt_or_ge i.val (vCard V) with h | h
    · have hi : i = Fin.castAdd (eCard V) ⟨i.val, h⟩ := Fin.ext rfl
      conv_lhs => rw [hi]
      simp only [Fin.append_left, Function.comp_apply, Equiv.apply_symm_apply]
      exact congrArg e₁ hi.symm
    · have hi : i = Fin.natAdd (vCard V) ⟨i.val - vCard V, by
          dsimp only [qExtra, vCard, eCard] at *; omega⟩ := by
        ext; simp; dsimp only [qExtra, vCard, eCard] at *; omega
      conv_lhs => rw [hi]
      simp only [Fin.append_right, Function.comp_apply, Equiv.apply_symm_apply]
      exact congrArg e₁ hi.symm

private noncomputable def fullHypercubeEquiv :
    (Fin q₀ → Bool) × ((V → Bool) × (V × Fin 2 → Bool)) ≃ (Fin (q₀ + qExtra V) → Bool) where
  toFun epa := Fin.append epa.1 (paJoin V epa.2)
  invFun e :=
    (fun j => e (Fin.castAdd (qExtra V) j),
     (paJoin V).symm (fun k => e (Fin.natAdd q₀ k)))
  left_inv epa := by
    rcases epa with ⟨e₀, p, a⟩
    ext i
    · simp [Fin.append_left]
    · simp only [Fin.append_right]
      exact congrFun (congrArg Prod.fst ((paJoin V).left_inv (p, a))) i
    · simp only [Fin.append_right]
      exact congrFun (congrArg Prod.snd ((paJoin V).left_inv (p, a))) i
  right_inv e := by
    ext i
    dsimp only
    rcases Nat.lt_or_ge i.val q₀ with h | h
    · have hi : i = Fin.castAdd (qExtra V) ⟨i.val, h⟩ := Fin.ext rfl
      conv_lhs => rw [hi]
      simp only [Fin.append_left]
      exact congrArg e hi.symm
    · have hi : i = Fin.natAdd q₀ ⟨i.val - q₀, by omega⟩ := by ext; simp; omega
      conv_lhs => rw [hi]
      simp only [Fin.append_right, Equiv.apply_symm_apply]
      exact congrArg e hi.symm

private def shiftOrigIdx (i : Fin (n + q₀ + q₀)) :
    Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  if h : i.val < n + q₀ then
    ⟨i.val, by dsimp only [qExtra, vCard, eCard]; omega⟩
  else
    ⟨i.val + qExtra V, by dsimp only [qExtra, vCard, eCard]; omega⟩

private noncomputable def pPosIdx (v : V) : Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  ⟨n + q₀ + (Fintype.equivFin V v).val, by
    have := (Fintype.equivFin V v).isLt
    dsimp only [qExtra, vCard, eCard] at *; omega⟩

private noncomputable def aPosIdx (e : V × Fin 2) :
    Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  ⟨n + q₀ + vCard V + (Fintype.equivFin (V × Fin 2) e).val, by
    have := (Fintype.equivFin (V × Fin 2) e).isLt
    dsimp only [qExtra, vCard, eCard] at *; omega⟩

private noncomputable def pNegIdx (v : V) : Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  ⟨n + (q₀ + qExtra V) + q₀ + (Fintype.equivFin V v).val, by
    have := (Fintype.equivFin V v).isLt
    dsimp only [qExtra, vCard, eCard] at *; omega⟩

private noncomputable def aNegIdx (e : V × Fin 2) :
    Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  ⟨n + (q₀ + qExtra V) + q₀ + vCard V + (Fintype.equivFin (V × Fin 2) e).val, by
    have := (Fintype.equivFin (V × Fin 2) e).isLt
    dsimp only [qExtra, vCard, eCard] at *; omega⟩

private def shiftWeakestLabel {K : Type*} (lbl : WeakestLabel K (n + q₀ + q₀)) :
    WeakestLabel K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) :=
  match lbl with
  | .var i => .var (shiftOrigIdx n q₀ V i)
  | .const c => .const c

private theorem hypercubeInput_shiftOrigIdx {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool)
    (i : Fin (n + q₀ + q₀)) :
    hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
      (shiftOrigIdx n q₀ V i) =
      hypercubeInput q₀ (le_refl q₀) x e₀ i := by
  unfold shiftOrigIdx
  rw [hypercubeInput_eq, hypercubeInput_eq]
  by_cases hi : i.val < n + q₀
  · simp only [hi, ↓reduceDIte]
    have hL : (⟨i.val, by dsimp only [qExtra, vCard, eCard]; omega⟩ :
        Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) =
        Fin.castAdd (q₀ + qExtra V) ⟨i.val, by omega⟩ := by ext; rfl
    have hL0 : i = Fin.castAdd q₀ ⟨i.val, hi⟩ := by ext; rfl
    rw [hL, Fin.append_left]
    conv_rhs => rw [hL0, Fin.append_left]
    rcases Nat.lt_or_ge i.val n with hin | hin
    · have ha1 : (⟨i.val, by omega⟩ : Fin (n + (q₀ + qExtra V))) =
          Fin.castAdd (q₀ + qExtra V) ⟨i.val, hin⟩ := by ext; rfl
      have ha2 : (⟨i.val, hi⟩ : Fin (n + q₀)) = Fin.castAdd q₀ ⟨i.val, hin⟩ := by ext; rfl
      rw [ha1, Fin.append_left, ha2, Fin.append_left]
    · have hb1 : (⟨i.val, by omega⟩ : Fin (n + (q₀ + qExtra V))) =
          Fin.natAdd n (Fin.castAdd (qExtra V) ⟨i.val - n, by omega⟩) := by ext; simp; omega
      have hb2 : (⟨i.val, hi⟩ : Fin (n + q₀)) = Fin.natAdd n ⟨i.val - n, by omega⟩ := by
        ext; simp; omega
      rw [hb1, Fin.append_right, Fin.append_left, hb2, Fin.append_right]
  · simp only [hi, ↓reduceDIte]
    have hR : (⟨i.val + qExtra V, by dsimp only [qExtra, vCard, eCard]; omega⟩ :
        Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) =
        Fin.natAdd (n + (q₀ + qExtra V)) ⟨i.val - (n + q₀), by omega⟩ := by
      ext; simp; omega
    have hR0 : i = Fin.natAdd (n + q₀) ⟨i.val - (n + q₀), by omega⟩ := by
      ext; simp; omega
    rw [hR, Fin.append_right]
    conv_rhs => rw [hR0, Fin.append_right]
    have hsub : (⟨i.val - (n + q₀), by omega⟩ : Fin (q₀ + qExtra V)) =
        Fin.castAdd (qExtra V) ⟨i.val - (n + q₀), by omega⟩ := by ext; rfl
    rw [hsub, Fin.append_left]

private theorem hypercubeInput_pPosIdx {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) (v : V) :
    hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
      (pPosIdx n q₀ V v) = boolToSemiring (p v) := by
  have h1 : pPosIdx n q₀ V v = Fin.castAdd (q₀ + qExtra V)
      (Fin.natAdd n (Fin.natAdd q₀ (Fin.castAdd (eCard V) (Fintype.equivFin V v)))) := by
    ext; simp [pPosIdx, add_assoc]
  rw [h1, hypercubeInput_eq, Fin.append_left, Fin.append_right, Fin.append_right]
  change boolToSemiring ((paJoin V (p, a)) _) = _
  simp [paJoin, Fin.append_left]

private theorem hypercubeInput_aPosIdx {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) (e : V × Fin 2) :
    hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
      (aPosIdx n q₀ V e) = boolToSemiring (a e) := by
  have h1 : aPosIdx n q₀ V e = Fin.castAdd (q₀ + qExtra V)
      (Fin.natAdd n (Fin.natAdd q₀ (Fin.natAdd (vCard V) (Fintype.equivFin (V × Fin 2) e)))) := by
    ext; simp [aPosIdx, add_assoc]
  rw [h1, hypercubeInput_eq, Fin.append_left, Fin.append_right, Fin.append_right]
  change boolToSemiring ((paJoin V (p, a)) _) = _
  simp [paJoin, Fin.append_right]

private theorem hypercubeInput_pNegIdx {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) (v : V) :
    hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
      (pNegIdx n q₀ V v) = boolToSemiring (!p v) := by
  have h1 : pNegIdx n q₀ V v = Fin.natAdd (n + (q₀ + qExtra V))
      (Fin.natAdd q₀ (Fin.castAdd (eCard V) (Fintype.equivFin V v))) := by
    ext; simp [pNegIdx, add_assoc]
  rw [h1, hypercubeInput_eq, Fin.append_right]
  change boolToSemiring (!Fin.append e₀ (paJoin V (p, a))
    (Fin.natAdd q₀ (Fin.castAdd (eCard V) (Fintype.equivFin V v)))) = _
  rw [Fin.append_right]
  simp [paJoin, Fin.append_left]

private theorem hypercubeInput_aNegIdx {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) (e : V × Fin 2) :
    hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
      (aNegIdx n q₀ V e) = boolToSemiring (!a e) := by
  have h1 : aNegIdx n q₀ V e = Fin.natAdd (n + (q₀ + qExtra V))
      (Fin.natAdd q₀ (Fin.natAdd (vCard V) (Fintype.equivFin (V × Fin 2) e))) := by
    ext; simp [aNegIdx, add_assoc]
  rw [h1, hypercubeInput_eq, Fin.append_right]
  change boolToSemiring (!Fin.append e₀ (paJoin V (p, a))
    (Fin.natAdd q₀ (Fin.natAdd (vCard V) (Fintype.equivFin (V × Fin 2) e)))) = _
  rw [Fin.append_right]
  simp [paJoin, Fin.append_right]

private theorem eval_shiftWeakestLabel {K : Type*} [Semiring K]
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool)
    (lbl : WeakestLabel K (n + q₀ + q₀)) :
    (shiftWeakestLabel n q₀ V lbl).eval
        (hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))) =
      lbl.eval (hypercubeInput q₀ (le_refl q₀) x e₀) := by
  cases lbl with
  | var i =>
    simp [shiftWeakestLabel, hypercubeInput_shiftOrigIdx]
  | const c => rfl

end IndexPacking

section Width2Construction

private noncomputable def edgeW2Factor {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*)
    [Fintype V] [DecidableEq V] (G : MDPreGraph K (n + q₀ + q₀) V) (e : V × Fin 2) :
    WeakestABP K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) 2 :=
  match childOpt G e.1 e.2 with
  | none => w2Leaf (.var (aNegIdx n q₀ V e))
  | some c => w2ProdOr (.var (aNegIdx n q₀ V e))
      [.var (aPosIdx n q₀ V e), .var (pPosIdx n q₀ V e.1), .var (pPosIdx n q₀ V c)]

private noncomputable def gateW2Factor {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*)
    [Fintype V] [DecidableEq V] (G : MDPreGraph K (n + q₀ + q₀) V) (u : V) :
    WeakestABP K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) 2 :=
  match G.node u with
  | .leaf lbl => w2ProdOr (.var (pNegIdx n q₀ V u))
      [.var (pPosIdx n q₀ V u), shiftWeakestLabel n q₀ V lbl]
  | .add _ _ => w2Concat
      (w2Sum [.var (pNegIdx n q₀ V u), .var (aPosIdx n q₀ V (u, 0)), .var (aPosIdx n q₀ V (u, 1))])
      (w2Sum [.var (pNegIdx n q₀ V u), .var (aNegIdx n q₀ V (u, 0)), .var (aNegIdx n q₀ V (u, 1))])
  | .mul _ _ => w2ProdOr (.var (pNegIdx n q₀ V u))
      [.var (pPosIdx n q₀ V u), .var (aPosIdx n q₀ V (u, 0)), .var (aPosIdx n q₀ V (u, 1))]

private noncomputable def incW2Factor {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*)
    [Fintype V] [DecidableEq V] (G : MDPreGraph K (n + q₀ + q₀) V) (v : V) :
    WeakestABP K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) 2 :=
  if v = G.root then w2Leaf (.const (1 : K))
  else w2Sum (.var (pNegIdx n q₀ V v) ::
    ((Finset.univ : Finset (V × Fin 2)).filter fun e => childOpt G e.1 e.2 = some v).toList.map
      (fun e => .var (aPosIdx n q₀ V e)))

private noncomputable def mdW2ABP {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*) [Fintype V]
    [DecidableEq V] (G : MDPreGraph K (n + q₀ + q₀) V) :
    WeakestABP K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) 2 :=
  w2ListProd
    ([w2Leaf (.var (pPosIdx n q₀ V G.root))] ++
     ((Finset.univ : Finset (V × Fin 2)).toList.map (edgeW2Factor n q₀ V G)) ++
     ((Finset.univ : Finset V).toList.map (gateW2Factor n q₀ V G)) ++
     ((Finset.univ : Finset V).toList.map (incW2Factor n q₀ V G)))

private theorem layers_mdW2ABP_le {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*) [Fintype V]
    [DecidableEq V] (G : MDPreGraph K (n + q₀ + q₀) V) :
    (mdW2ABP n q₀ V G).layers ≤
      2 * Fintype.card V * Fintype.card V + 25 * Fintype.card V + 5 := by
  have hedge : ∀ e, (edgeW2Factor n q₀ V G e).layers ≤ 5 := fun e => by
    unfold edgeW2Factor
    cases childOpt G e.1 e.2 <;> simp [w2Leaf, w2ProdOr, w2ABPFromList]
  have hgate : ∀ u, (gateW2Factor n q₀ V G u).layers ≤ 10 := fun u => by
    unfold gateW2Factor
    cases G.node u <;> simp [w2ProdOr, w2Concat, w2Sum, w2ABPFromList]
  have hinc : ∀ v, (incW2Factor n q₀ V G v).layers ≤ 2 * Fintype.card V + 3 := fun v => by
    unfold incW2Factor
    split_ifs
    · simp [w2Leaf]
    · simp only [w2Sum, w2ABPFromList, List.length_append, List.length_cons, List.length_nil,
        List.length_map, Finset.length_toList]
      have hsub : (Finset.univ.filter fun e : V × Fin 2 => childOpt G e.1 e.2 = some v).card ≤
          (Finset.univ : Finset (V × Fin 2)).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsub
      omega
  let L1 := (Finset.univ : Finset (V × Fin 2)).toList.map (edgeW2Factor n q₀ V G)
  let L2 := (Finset.univ : Finset V).toList.map (gateW2Factor n q₀ V G)
  let L3 := (Finset.univ : Finset V).toList.map (incW2Factor n q₀ V G)
  have hl1 : (L1.map WeakestABP.layers).sum ≤ 10 * Fintype.card V := by
    dsimp only [L1]; rw [List.map_map]
    calc _ ≤ (((Finset.univ : Finset (V × Fin 2)).toList).map (fun _ => 5)).sum :=
          List.sum_le_sum fun e _ => hedge e
      _ = 5 * (Finset.univ : Finset (V × Fin 2)).card := by simp [mul_comm]
      _ = 10 * Fintype.card V := by simp [Fintype.card_prod]; omega
  have hl2 : (L2.map WeakestABP.layers).sum ≤ 10 * Fintype.card V := by
    dsimp only [L2]; rw [List.map_map]
    calc _ ≤ (((Finset.univ : Finset V).toList).map (fun _ => 10)).sum :=
          List.sum_le_sum fun u _ => hgate u
      _ = 10 * Fintype.card V := by simp [mul_comm]
  have hl3 : (L3.map WeakestABP.layers).sum ≤ Fintype.card V * (2 * Fintype.card V + 3) := by
    dsimp only [L3]; rw [List.map_map]
    calc _ ≤ (((Finset.univ : Finset V).toList).map
            (fun _ => 2 * Fintype.card V + 3)).sum := List.sum_le_sum fun v _ => hinc v
      _ = Fintype.card V * (2 * Fintype.card V + 3) := by simp
  have hmain := layers_w2ListProd_le ([w2Leaf (.var (pPosIdx n q₀ V G.root))] ++ L1 ++ L2 ++ L3)
  change (mdW2ABP n q₀ V G).layers ≤ _ at hmain
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, w2Leaf] at hmain
  have hlt : (mdW2ABP n q₀ V G).layers ≤
      (1 + 10 * Fintype.card V + 10 * Fintype.card V +
        Fintype.card V * (2 * Fintype.card V + 3)) + 1 :=
    hmain.trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hl1) hl2) hl3) 1)
  nlinarith

private theorem prod_toList_map {K α : Type*} [CommMonoid K] (s : Finset α) (f : α → K) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [Finset.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]

private theorem prod_flatMap {K α β : Type*} [Monoid K]
    (l : List α) (f : α → List β) (g : β → K) :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

private theorem eval_mdW2ABP_eq_mdFactorsEval {K : Type*} [CommSemiring K]
    (h11 : (1 : K) + 1 = 1) (n q₀ : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : MDPreGraph K (n + q₀ + q₀) V)
    (x : Fin n → K) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) :
    let y := hypercubeInput q₀ (le_refl q₀) x e₀
    let z := hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
    MvPolynomial.eval z (mdW2ABP n q₀ V G).poly = mdFactorsEval G y p a := by
  intro y z
  let edgeSpec (e : V × Fin 2) : MvPolynomial (Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) K :=
    match childOpt G e.1 e.2 with
    | none => (.var (aNegIdx n q₀ V e) : WeakestLabel K _).toPoly
    | some c => (.var (aNegIdx n q₀ V e) : WeakestLabel K _).toPoly +
        ((.var (aPosIdx n q₀ V e) : WeakestLabel K _).toPoly *
         (.var (pPosIdx n q₀ V e.1) : WeakestLabel K _).toPoly *
         (.var (pPosIdx n q₀ V c) : WeakestLabel K _).toPoly)
  let gateSpec (u : V) : MvPolynomial (Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) K :=
    match G.node u with
    | .leaf lbl => (.var (pNegIdx n q₀ V u) : WeakestLabel K _).toPoly +
        ((.var (pPosIdx n q₀ V u) : WeakestLabel K _).toPoly *
         (shiftWeakestLabel n q₀ V lbl).toPoly)
    | .add _ _ =>
        ((.var (pNegIdx n q₀ V u) : WeakestLabel K _).toPoly +
          (.var (aPosIdx n q₀ V (u, 0)) : WeakestLabel K _).toPoly +
          (.var (aPosIdx n q₀ V (u, 1)) : WeakestLabel K _).toPoly) *
        ((.var (pNegIdx n q₀ V u) : WeakestLabel K _).toPoly +
          (.var (aNegIdx n q₀ V (u, 0)) : WeakestLabel K _).toPoly +
          (.var (aNegIdx n q₀ V (u, 1)) : WeakestLabel K _).toPoly)
    | .mul _ _ => (.var (pNegIdx n q₀ V u) : WeakestLabel K _).toPoly +
        ((.var (pPosIdx n q₀ V u) : WeakestLabel K _).toPoly *
         (.var (aPosIdx n q₀ V (u, 0)) : WeakestLabel K _).toPoly *
         (.var (aPosIdx n q₀ V (u, 1)) : WeakestLabel K _).toPoly)
  let incSpec (v : V) : MvPolynomial (Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) K :=
    if v = G.root then 1
    else (.var (pNegIdx n q₀ V v) : WeakestLabel K _).toPoly +
      ∑ e ∈ incomingPorts G v, (.var (aPosIdx n q₀ V e) : WeakestLabel K _).toPoly
  have hEdgeNorm : ∀ e, NormalW2 (edgeW2Factor n q₀ V G e) (edgeSpec e) := fun e => by
    unfold edgeW2Factor edgeSpec
    cases hco : childOpt G e.1 e.2
    · exact normalW2_w2Leaf _
    · simpa [mul_assoc] using normalW2_w2ProdOr (.var (aNegIdx n q₀ V e))
        [.var (aPosIdx n q₀ V e), .var (pPosIdx n q₀ V e.1), .var (pPosIdx n q₀ V _)]
  have hGateNorm : ∀ u, NormalW2 (gateW2Factor n q₀ V G u) (gateSpec u) := fun u => by
    unfold gateW2Factor gateSpec
    cases hn : G.node u
    · simpa [mul_assoc] using normalW2_w2ProdOr (.var (pNegIdx n q₀ V u))
        [.var (pPosIdx n q₀ V u), shiftWeakestLabel n q₀ V _]
    · have h1 := normalW2_w2Sum ([.var (pNegIdx n q₀ V u), .var (aPosIdx n q₀ V (u, 0)),
        .var (aPosIdx n q₀ V (u, 1))] : List (WeakestLabel K _))
      have h2 := normalW2_w2Sum ([.var (pNegIdx n q₀ V u), .var (aNegIdx n q₀ V (u, 0)),
        .var (aNegIdx n q₀ V (u, 1))] : List (WeakestLabel K _))
      simpa [add_assoc] using normalW2_w2Concat h1 h2
    · simpa [mul_assoc] using normalW2_w2ProdOr (.var (pNegIdx n q₀ V u))
        [.var (pPosIdx n q₀ V u), .var (aPosIdx n q₀ V (u, 0)), .var (aPosIdx n q₀ V (u, 1))]
  have hIncNorm : ∀ v, NormalW2 (incW2Factor n q₀ V G v) (incSpec v) := fun v => by
    unfold incW2Factor incSpec
    split_ifs with hvr
    · simpa using normalW2_w2Leaf (.const (K := K) 1)
    · have hs := normalW2_w2Sum ((WeakestLabel.var (pNegIdx n q₀ V v) ::
        ((Finset.univ : Finset (V × Fin 2)).filter fun e => childOpt G e.1 e.2 = some v).toList.map
          (fun e => .var (aPosIdx n q₀ V e))) : List (WeakestLabel K _))
      have hsum_eq : (List.map WeakestLabel.toPoly (.var (pNegIdx n q₀ V v) ::
          (Finset.univ.filter fun e => childOpt G e.1 e.2 = some v).toList.map
            (fun e => .var (aPosIdx n q₀ V e)))).sum =
          (.var (pNegIdx n q₀ V v) : WeakestLabel K _).toPoly +
            ∑ e ∈ incomingPorts G v, (.var (aPosIdx n q₀ V e) : WeakestLabel K _).toPoly := by
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        congr 1
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rwa [hsum_eq] at hs
  let pairs : List (WeakestABP K _ 2 × MvPolynomial _ K) :=
    [(w2Leaf (.var (pPosIdx n q₀ V G.root)),
      (.var (pPosIdx n q₀ V G.root) : WeakestLabel K _).toPoly)] ++
    ((Finset.univ : Finset (V × Fin 2)).toList.map fun e =>
      (edgeW2Factor n q₀ V G e, edgeSpec e)) ++
    ((Finset.univ : Finset V).toList.map fun u => (gateW2Factor n q₀ V G u, gateSpec u)) ++
    ((Finset.univ : Finset V).toList.map fun v => (incW2Factor n q₀ V G v, incSpec v))
  have hpairs_fst : pairs.map Prod.fst =
      [w2Leaf (.var (pPosIdx n q₀ V G.root))] ++
      ((Finset.univ : Finset (V × Fin 2)).toList.map (edgeW2Factor n q₀ V G)) ++
      ((Finset.univ : Finset V).toList.map (gateW2Factor n q₀ V G)) ++
      ((Finset.univ : Finset V).toList.map (incW2Factor n q₀ V G)) := by
    simp [pairs, List.map_map, Function.comp_def]
  have hnorm : NormalW2 (w2ListProd (pairs.map Prod.fst)) (pairs.map Prod.snd).prod := by
    refine normalW2_w2ListProd pairs ?_
    intro q hq
    simp only [pairs, List.mem_append, List.mem_singleton, List.mem_map] at hq
    rcases hq with (((rfl | ⟨e, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨v, _, rfl⟩)
    · exact normalW2_w2Leaf _
    · exact hEdgeNorm e
    · exact hGateNorm u
    · exact hIncNorm v
  rw [hpairs_fst] at hnorm
  change NormalW2 (mdW2ABP n q₀ V G) _ at hnorm
  rw [normalW2_poly hnorm]
  simp only [pairs, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.map_map, Function.comp_def, map_mul, map_list_prod]
  have hr : MvPolynomial.eval z (.var (pPosIdx n q₀ V G.root) : WeakestLabel K _).toPoly =
      boolToSemiring (p G.root) := by
    simp [z, hypercubeInput_pPosIdx]
  have he : (List.map (fun e => MvPolynomial.eval z (edgeSpec e))
      (Finset.univ : Finset (V × Fin 2)).toList).prod =
      ∏ e : V × Fin 2, match childOpt G e.1 e.2 with
        | none => boolToSemiring (!a e)
        | some c => boolToSemiring (!a e) +
            boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold edgeSpec
    cases hco : childOpt G e.1 e.2 <;> simp [z,
      hypercubeInput_aNegIdx, hypercubeInput_aPosIdx, hypercubeInput_pPosIdx, mul_assoc]
  have hg : (List.map (fun u => MvPolynomial.eval z (gateSpec u))
      (Finset.univ : Finset V).toList).prod =
      ∏ u : V, match G.node u with
        | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval y
        | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
            (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
              boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
        | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
            boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1)) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    unfold gateSpec
    cases hn : G.node u
    · next lbl =>
      have hpNeg : (WeakestLabel.var (pNegIdx n q₀ V u) : WeakestLabel K _).eval z =
          boolToSemiring (!p u) := hypercubeInput_pNegIdx n q₀ V x e₀ p a u
      have hpPos : (WeakestLabel.var (pPosIdx n q₀ V u) : WeakestLabel K _).eval z =
          boolToSemiring (p u) := hypercubeInput_pPosIdx n q₀ V x e₀ p a u
      have hlbl : (shiftWeakestLabel n q₀ V lbl).eval z = lbl.eval y :=
        eval_shiftWeakestLabel n q₀ V x e₀ p a lbl
      simp only [map_add, map_mul, WeakestLabel.eval_toPoly, hpNeg, hpPos, hlbl]
    · simp only [map_mul, map_add, WeakestLabel.eval_toPoly, WeakestLabel.eval_var, z,
        hypercubeInput_pNegIdx, hypercubeInput_aPosIdx, hypercubeInput_aNegIdx]
      exact (add_gate_collapse h11 (p u) (a (u, 0)) (a (u, 1))).symm
    · simp [z, hypercubeInput_pNegIdx, hypercubeInput_pPosIdx, hypercubeInput_aPosIdx, mul_assoc]
  have hi : (List.map (fun v => MvPolynomial.eval z (incSpec v))
      (Finset.univ : Finset V).toList).prod =
      ∏ v : V, if v = G.root then 1
        else boolToSemiring (!p v) + boolToSemiring (p v) *
          ∑ e ∈ incomingPorts G v, boolToSemiring (a e) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold incSpec
    split_ifs with hvr
    · simp
    · simp only [map_add, map_sum, WeakestLabel.eval_toPoly, WeakestLabel.eval_var, z,
        hypercubeInput_pNegIdx, hypercubeInput_aPosIdx]
      exact (incoming_collapse h11 (incomingPorts G v) (p v) a).symm
  rw [hr, he, hg, hi, mdFactorsEval_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_) ?_
  · exact Finset.prod_congr rfl fun e _ => by cases childOpt G e.1 e.2 <;> rfl
  · exact Finset.prod_congr rfl fun u _ => by cases G.node u <;> rfl
  · exact Finset.prod_congr rfl fun v _ => by split_ifs <;> rfl

private theorem vnpFull_subset_vnbp2_of_trunc {K : Type*} [CommSemiring K]
    (h11 : (1 : K) + 1 = 1)
    (htrunc : ∀ (N D : ℕ) (P h : MvPolynomial (Fin N) K),
      PolyFunEq P h → h.totalDegree ≤ D → PolyFunEq (truncPoly D P) h) :
    VNPFull K ⊆ VNBP2 K := by
  rintro f ⟨hpf, q₀, g, ⟨⟨hgvars, hgdeg⟩, c, hcsz, hceval⟩, hfeq⟩
  let V (n : ℕ) := HomogV (f.vars n + q₀ n + q₀ n) (c n).size (g n).totalDegree
  let G (n : ℕ) := homogPreGraph (c n) (g n).totalDegree
  let q (n : ℕ) := q₀ n + qExtra (V n)
  let Γ (n : ℕ) : WeakestABP K (f.vars n + q n + q n) 2 := mdW2ABP (f.vars n) (q₀ n) (V n) (G n)
  have hq₀ : PolynomiallyBounded q₀ := hgvars.mono_of_le fun n => by dsimp only; omega
  have hVcard : PolynomiallyBounded (fun n => Fintype.card (V n)) := by
    have hM := (hgvars.add hcsz).add (PolynomiallyBounded.const 1)
    have hD := hgdeg.add (PolynomiallyBounded.const 2)
    exact ((PolynomiallyBounded.const 10).mul hM |>.mul (hD.pow 3)).mono_of_le fun n =>
      card_homogV_le _ _ _
  have hq : PolynomiallyBounded q := by
    have hE : PolynomiallyBounded (fun n => eCard (V n)) :=
      ((PolynomiallyBounded.const 2).mul hVcard).mono_of_le fun n => by
        simp [eCard, Fintype.card_prod]; omega
    exact hq₀.add (hVcard.add hE)
  have hlay : PolynomiallyBounded (fun n => (Γ n).layers) := by
    have hbd : PolynomiallyBounded (fun n =>
        2 * Fintype.card (V n) * Fintype.card (V n) + 25 * Fintype.card (V n) + 5) :=
      (((PolynomiallyBounded.const 2).mul hVcard |>.mul hVcard).add
        ((PolynomiallyBounded.const 25).mul hVcard)).add (PolynomiallyBounded.const 5)
    exact hbd.mono_of_le fun n => layers_mdW2ABP_le (f.vars n) (q₀ n) (V n) (G n)
  refine ⟨hpf, q, Γ, hq, hlay, fun n x => ?_⟩
  rw [hfeq n x, hypercubeFunSum_eq, hypercubeFunSum_eq]
  rw [← Fintype.sum_equiv (fullHypercubeEquiv (q₀ n) (V n))
    (fun epa => MvPolynomial.eval
      (hypercubeInput (q n) (le_refl _) x (fullHypercubeEquiv (q₀ n) (V n) epa)) (Γ n).poly)
    (fun e => MvPolynomial.eval (hypercubeInput (q n) (le_refl _) x e) (Γ n).poly)
    fun _ => rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  have htrunc_g : PolyFunEq (truncPoly (g n).totalDegree ((c n).polynomial 0)) (g n) :=
    htrunc _ _ _ (g n) (fun y => by rw [← hceval n y, Circuit.eval_polynomial]) le_rfl
  let y := hypercubeInput (q₀ n) (le_refl _) x e₀
  have hG : (G n).evalAt y (G n).root = MvPolynomial.eval y (g n) := by
    rw [eval_homogPreGraph_eq_truncPoly (c n) (g n).totalDegree y, htrunc_g y]
  rw [← hG, ← sum_mdFactorsEval_eq_evalAt (G n) (isMultDisjoint_homogPreGraph (c n) _) y]
  refine Finset.sum_congr rfl fun ⟨p, a⟩ _ => ?_
  exact (eval_mdW2ABP_eq_mdFactorsEval h11 (f.vars n) (q₀ n) (V n) (G n) x e₀ p a).symm

/-- **Width-2 weakest ABP normal form over `R` (`§3.3`)**: `VNPFull R = VNBP2 R`. -/
theorem vnpFull_eq_vnbp2_real : VNPFull MinPlusReal = VNBP2 MinPlusReal :=
  Set.Subset.antisymm
    (vnpFull_subset_vnbp2_of_trunc (by simp) fun _ _ _ _ hEq hdeg =>
      polyFunEq_truncPoly_real hEq hdeg)
    vnbp2_subset_vnpFull

/-- **Width-2 weakest ABP normal form over `R⁺` (`§3.3`)**: `VNPFull R⁺ = VNBP2 R⁺`. -/
theorem vnpFull_eq_vnbp2_nnreal : VNPFull MinPlusNNReal = VNBP2 MinPlusNNReal :=
  Set.Subset.antisymm
    (vnpFull_subset_vnbp2_of_trunc (by simp) fun _ _ _ _ hEq hdeg =>
      polyFunEq_truncPoly_nnreal hEq hdeg)
    vnbp2_subset_vnpFull

end Width2Construction

/-! ### Part 4: Width-1 General ABP Normal Form over `R⁺` (`§3.4`) -/

section Width1General

private def shiftLinearForm {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*)
    [Fintype V] (lbl : WeakestLabel K (n + q₀ + q₀))
    (extraVar : Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V))) :
    LinearForm K (n + (q₀ + qExtra V) + (q₀ + qExtra V)) where
  const := match lbl with | .const c => c | .var _ => 0
  coeff j :=
    (if j = extraVar then 1 else 0) +
    match lbl with
    | .var i => if j = shiftOrigIdx n q₀ V i then 1 else 0
    | .const _ => 0

private theorem eval_shiftLinearForm_bool {K : Type*} [CommSemiring K] (n q₀ : ℕ) (V : Type*)
    [Fintype V] (lbl : WeakestLabel K (n + q₀ + q₀))
    (extraVar : Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)))
    (z : Fin (n + (q₀ + qExtra V) + (q₀ + qExtra V)) → K)
    (y : Fin (n + q₀ + q₀) → K)
    (hy : ∀ i, z (shiftOrigIdx n q₀ V i) = y i) :
    (shiftLinearForm n q₀ V lbl extraVar).eval z = z extraVar + lbl.eval y := by
  classical
  rw [LinearForm.eval_eq]
  unfold shiftLinearForm
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  cases lbl with
  | var i =>
    simp only [WeakestLabel.eval_var, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_add, hy i]
  | const c => simp [add_comm]

private def varLinearForm {K : Type*} [CommSemiring K] {N : ℕ}
    (c : K) (vs : Finset (Fin N)) : LinearForm K N where
  const := c
  coeff j := if j ∈ vs then 1 else 0

private theorem eval_varLinearForm {K : Type*} [CommSemiring K] {N : ℕ}
    (c : K) (vs : Finset (Fin N)) (z : Fin N → K) :
    (varLinearForm c vs).eval z = c + ∑ v ∈ vs, z v := by
  classical
  simp [LinearForm.eval_eq, varLinearForm]

private theorem eval_varLinearForm_pair {K : Type*} [CommSemiring K] {N : ℕ}
    (u v : Fin N) (hne : u ≠ v) (z : Fin N → K) :
    (varLinearForm 0 {u, v}).eval z = z u + z v := by
  rw [eval_varLinearForm, zero_add, Finset.sum_pair hne]

private theorem eval_varLinearForm_triple {K : Type*} [CommSemiring K] {N : ℕ}
    (u v w : Fin N) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (z : Fin N → K) :
    (varLinearForm 0 {u, v, w}).eval z = z u + z v + z w := by
  rw [eval_varLinearForm, zero_add, Finset.sum_insert, Finset.sum_pair hvw, add_assoc]
  · simp [huv, huw]

private theorem aNegIdx_ne_pPosIdx (n q₀ : ℕ) (V : Type*) [Fintype V] (e : V × Fin 2) (v : V) :
    aNegIdx n q₀ V e ≠ pPosIdx n q₀ V v := fun h => by
  have hv := congrArg Fin.val h; simp only [aNegIdx, pPosIdx] at hv
  have := (Fintype.equivFin V v).isLt; dsimp only [qExtra, vCard, eCard] at *; omega

private theorem pNegIdx_ne_aPosIdx (n q₀ : ℕ) (V : Type*) [Fintype V] (u : V) (e : V × Fin 2) :
    pNegIdx n q₀ V u ≠ aPosIdx n q₀ V e := fun h => by
  have hv := congrArg Fin.val h; simp only [pNegIdx, aPosIdx] at hv
  have := (Fintype.equivFin (V × Fin 2) e).isLt; dsimp only [qExtra, vCard, eCard] at *; omega

private theorem pNegIdx_ne_aNegIdx (n q₀ : ℕ) (V : Type*) [Fintype V] (u : V) (e : V × Fin 2) :
    pNegIdx n q₀ V u ≠ aNegIdx n q₀ V e := fun h => by
  have hv := congrArg Fin.val h; simp only [pNegIdx, aNegIdx] at hv
  have := (Fintype.equivFin V u).isLt; dsimp only [qExtra, vCard, eCard] at *; omega

private theorem aPosIdx_injective (n q₀ : ℕ) (V : Type*) [Fintype V] :
    Function.Injective (aPosIdx n q₀ V) := fun e₁ e₂ h => by
  have hv := congrArg Fin.val h; simp only [aPosIdx] at hv
  exact (Fintype.equivFin (V × Fin 2)).injective (Fin.ext (by omega))

private theorem aNegIdx_injective (n q₀ : ℕ) (V : Type*) [Fintype V] :
    Function.Injective (aNegIdx n q₀ V) := fun e₁ e₂ h => by
  have hv := congrArg Fin.val h; simp only [aNegIdx] at hv
  exact (Fintype.equivFin (V × Fin 2)).injective (Fin.ext (by omega))

private noncomputable def g1ListABP {K : Type*} (N : ℕ) (ls : List (LinearForm K N)) :
    GeneralABP K N 1 where
  layers := ls.length
  edge k _ _ := ls.get k
  src := 0
  snk := 0

private theorem eval_g1ListABP {K : Type*} [CommSemiring K] {N : ℕ}
    (ls : List (LinearForm K N)) (x : Fin N → K) :
    (g1ListABP N ls).eval x = (ls.map fun L => L.eval x).prod := by
  rw [GeneralABP.eval_eq]
  dsimp only [g1ListABP]
  rw [list_prod_one_apply]
  have hof : (List.ofFn fun k : Fin ls.length =>
      (Matrix.of fun u v => (ls.get k).eval x) 0 0) =
      ls.map fun L => L.eval x := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [← Fin.prod_ofFn]
  simpa [Matrix.of_apply] using congrArg List.prod hof

private noncomputable def mdG1Forms (n q₀ : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : MDPreGraph MinPlusNNReal (n + q₀ + q₀) V) :
    List (LinearForm MinPlusNNReal (n + (q₀ + qExtra V) + (q₀ + qExtra V))) :=
  [varLinearForm (0 : MinPlusNNReal) {pPosIdx n q₀ V G.root}] ++
  ((Finset.univ : Finset (V × Fin 2)).toList.flatMap fun e =>
    match childOpt G e.1 e.2 with
    | none => [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e}]
    | some c =>
      [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V e.1},
       varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V c}]) ++
  ((Finset.univ : Finset V).toList.flatMap fun u =>
    match G.node u with
    | .leaf lbl => [shiftLinearForm n q₀ V lbl (pNegIdx n q₀ V u)]
    | .add _ _ =>
      [varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0), aPosIdx n q₀ V (u, 1)},
       varLinearForm 0 {pNegIdx n q₀ V u, aNegIdx n q₀ V (u, 0), aNegIdx n q₀ V (u, 1)}]
    | .mul _ _ =>
      [varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0)},
       varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 1)}]) ++
  ((Finset.univ : Finset V).toList.flatMap fun v =>
    if v = G.root then []
    else [varLinearForm 0 (insert (pNegIdx n q₀ V v)
      ((incomingPorts G v).image (aPosIdx n q₀ V)))])

private theorem length_mdG1Forms_le (n q₀ : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : MDPreGraph MinPlusNNReal (n + q₀ + q₀) V) :
    (mdG1Forms n q₀ V G).length ≤ 7 * Fintype.card V + 1 := by
  let L1 := (Finset.univ : Finset (V × Fin 2)).toList.flatMap fun e =>
    match childOpt G e.1 e.2 with
    | none => [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e}]
    | some c =>
      [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V e.1},
       varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V c}]
  let L2 := (Finset.univ : Finset V).toList.flatMap fun u =>
    match G.node u with
    | .leaf lbl => [shiftLinearForm n q₀ V lbl (pNegIdx n q₀ V u)]
    | .add _ _ =>
      [varLinearForm (0 : MinPlusNNReal)
         {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0), aPosIdx n q₀ V (u, 1)},
       varLinearForm (0 : MinPlusNNReal)
         {pNegIdx n q₀ V u, aNegIdx n q₀ V (u, 0), aNegIdx n q₀ V (u, 1)}]
    | .mul _ _ =>
      [varLinearForm (0 : MinPlusNNReal) {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0)},
       varLinearForm (0 : MinPlusNNReal) {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 1)}]
  let L3 := (Finset.univ : Finset V).toList.flatMap fun v =>
    if v = G.root then []
    else [varLinearForm (0 : MinPlusNNReal) (insert (pNegIdx n q₀ V v)
      ((incomingPorts G v).image (aPosIdx n q₀ V)))]
  have h1 : L1.length ≤ 4 * Fintype.card V := by
    rw [List.length_flatMap]
    calc _ ≤ (((Finset.univ : Finset (V × Fin 2)).toList).map (fun _ => 2)).sum := by
          refine List.sum_le_sum fun e _ => ?_; cases childOpt G e.1 e.2 <;> simp
      _ = 4 * Fintype.card V := by simp [Fintype.card_prod]; ring
  have h2 : L2.length ≤ 2 * Fintype.card V := by
    rw [List.length_flatMap]
    calc _ ≤ (((Finset.univ : Finset V).toList).map (fun _ => 2)).sum := by
          refine List.sum_le_sum fun u _ => ?_; cases G.node u <;> simp
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have h3 : L3.length ≤ Fintype.card V := by
    rw [List.length_flatMap]
    calc _ ≤ (((Finset.univ : Finset V).toList).map (fun _ => 1)).sum := by
          refine List.sum_le_sum fun v _ => ?_; split_ifs <;> simp
      _ = Fintype.card V := by simp
  change ([varLinearForm (0 : MinPlusNNReal) {pPosIdx n q₀ V G.root}] ++ L1 ++ L2 ++ L3).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
  omega

private theorem eval_mdG1ABP_eq_mdFactorsEval (n q₀ : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (G : MDPreGraph MinPlusNNReal (n + q₀ + q₀) V)
    (x : Fin n → MinPlusNNReal) (e₀ : Fin q₀ → Bool) (p : V → Bool) (a : V × Fin 2 → Bool) :
    let y := hypercubeInput q₀ (le_refl q₀) x e₀
    let z := hypercubeInput (q₀ + qExtra V) (le_refl _) x (Fin.append e₀ (paJoin V (p, a)))
    MvPolynomial.eval z (generalABPPoly (g1ListABP _ (mdG1Forms n q₀ V G))) =
      mdFactorsEval G y p a := by
  intro y z
  rw [eval_generalABPPoly, eval_g1ListABP, mdG1Forms]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, prod_flatMap]
  have hroot : (varLinearForm (0 : MinPlusNNReal) {pPosIdx n q₀ V G.root}).eval z =
      boolToSemiring (p G.root) := by
    rw [eval_varLinearForm, Finset.sum_singleton, zero_add]
    exact hypercubeInput_pPosIdx n q₀ V x e₀ p a G.root
  have hedges : ((Finset.univ : Finset (V × Fin 2)).toList.map fun e =>
      ((match childOpt G e.1 e.2 with
      | none => [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e}]
      | some c =>
        [varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V e.1},
         varLinearForm (0 : MinPlusNNReal) {aNegIdx n q₀ V e, pPosIdx n q₀ V c}]).map
        fun L : LinearForm MinPlusNNReal _ => L.eval z).prod).prod =
      ∏ e : V × Fin 2, match childOpt G e.1 e.2 with
        | none => boolToSemiring (!a e)
        | some c => boolToSemiring (!a e) +
            boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases hco : childOpt G e.1 e.2
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        eval_varLinearForm, Finset.sum_singleton, zero_add]
      exact hypercubeInput_aNegIdx n q₀ V x e₀ p a e
    · next c =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [eval_varLinearForm_pair _ _ (aNegIdx_ne_pPosIdx n q₀ V e e.1) z,
        eval_varLinearForm_pair _ _ (aNegIdx_ne_pPosIdx n q₀ V e c) z]
      dsimp only [z]
      rw [hypercubeInput_aNegIdx, hypercubeInput_pPosIdx, hypercubeInput_pPosIdx]
      exact (edge_collapse_nnreal (a e) (p e.1) (p c)).symm
  have hgates : ((Finset.univ : Finset V).toList.map fun u =>
      ((match G.node u with
      | .leaf lbl => [shiftLinearForm n q₀ V lbl (pNegIdx n q₀ V u)]
      | .add _ _ =>
        [varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0), aPosIdx n q₀ V (u, 1)},
         varLinearForm 0 {pNegIdx n q₀ V u, aNegIdx n q₀ V (u, 0), aNegIdx n q₀ V (u, 1)}]
      | .mul _ _ =>
        [varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 0)},
         varLinearForm 0 {pNegIdx n q₀ V u, aPosIdx n q₀ V (u, 1)}]).map
        fun L : LinearForm MinPlusNNReal _ => L.eval z).prod).prod =
      ∏ u : V, match G.node u with
        | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval y
        | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
            (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
              boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
        | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
            boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1)) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    cases hn : G.node u
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [eval_shiftLinearForm_bool n q₀ V _ _ z y (hypercubeInput_shiftOrigIdx n q₀ V x e₀ p a)]
      dsimp only [z]
      rw [hypercubeInput_pNegIdx]
      exact (leaf_collapse_nnreal (p u) _).symm
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h01P : aPosIdx n q₀ V (u, 0) ≠ aPosIdx n q₀ V (u, 1) := fun h => by
        exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (aPosIdx_injective n q₀ V h))
      have h01N : aNegIdx n q₀ V (u, 0) ≠ aNegIdx n q₀ V (u, 1) := fun h => by
        exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (aNegIdx_injective n q₀ V h))
      rw [eval_varLinearForm_triple _ _ _ (pNegIdx_ne_aPosIdx n q₀ V u (u, 0))
          (pNegIdx_ne_aPosIdx n q₀ V u (u, 1)) h01P z,
        eval_varLinearForm_triple _ _ _ (pNegIdx_ne_aNegIdx n q₀ V u (u, 0))
          (pNegIdx_ne_aNegIdx n q₀ V u (u, 1)) h01N z]
      dsimp only [z]
      rw [hypercubeInput_pNegIdx, hypercubeInput_aPosIdx, hypercubeInput_aPosIdx,
        hypercubeInput_aNegIdx, hypercubeInput_aNegIdx]
      exact (add_gate_collapse (by simp) (p u) (a (u, 0)) (a (u, 1))).symm
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [eval_varLinearForm_pair _ _ (pNegIdx_ne_aPosIdx n q₀ V u (u, 0)) z,
        eval_varLinearForm_pair _ _ (pNegIdx_ne_aPosIdx n q₀ V u (u, 1)) z]
      dsimp only [z]
      rw [hypercubeInput_pNegIdx, hypercubeInput_aPosIdx, hypercubeInput_aPosIdx]
      exact (mul_collapse_nnreal (p u) (a (u, 0)) (a (u, 1))).symm
  have hinc : ((Finset.univ : Finset V).toList.map fun v =>
      ((if v = G.root then []
      else [varLinearForm 0 (insert (pNegIdx n q₀ V v)
        ((incomingPorts G v).image (aPosIdx n q₀ V)))]).map
        fun L : LinearForm MinPlusNNReal _ => L.eval z).prod).prod =
      ∏ v : V, if v = G.root then 1
        else boolToSemiring (!p v) + boolToSemiring (p v) *
          ∑ e ∈ incomingPorts G v, boolToSemiring (a e) := by
    rw [prod_toList_map]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs with hvr
    · simp
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        eval_varLinearForm, zero_add]
      have hnot : pNegIdx n q₀ V v ∉ (incomingPorts G v).image (aPosIdx n q₀ V) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro e _ heq; exact pNegIdx_ne_aPosIdx n q₀ V v e heq.symm
      rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => aPosIdx_injective n q₀ V h)]
      dsimp only [z]
      rw [hypercubeInput_pNegIdx]
      simp_rw [hypercubeInput_aPosIdx]
      exact (incoming_collapse (by simp) (incomingPorts G v) (p v) a).symm
  rw [hroot, hedges, hgates, hinc, mdFactorsEval_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_) ?_
  · exact Finset.prod_congr rfl fun e _ => by cases childOpt G e.1 e.2 <;> rfl
  · exact Finset.prod_congr rfl fun u _ => by cases G.node u <;> rfl
  · exact Finset.prod_congr rfl fun v _ => by split_ifs <;> rfl

/-- **Width-1 general ABP normal form over `R⁺` (`§3.4`)**: `VNPFull R⁺ = VNBP1Gen R⁺`. -/
theorem vnpFull_eq_vnbp1Gen_nnreal : VNPFull MinPlusNNReal = VNBP1Gen MinPlusNNReal := by
  refine Set.Subset.antisymm ?_ vnbp1Gen_subset_vnpFull
  rintro f ⟨hpf, q₀, g, ⟨⟨hgvars, hgdeg⟩, c, hcsz, hceval⟩, hfeq⟩
  let V (n : ℕ) := HomogV (f.vars n + q₀ n + q₀ n) (c n).size (g n).totalDegree
  let G (n : ℕ) := homogPreGraph (c n) (g n).totalDegree
  let q (n : ℕ) := q₀ n + qExtra (V n)
  let Γ (n : ℕ) : GeneralABP MinPlusNNReal (f.vars n + q n + q n) 1 :=
    g1ListABP _ (mdG1Forms (f.vars n) (q₀ n) (V n) (G n))
  have hq₀ : PolynomiallyBounded q₀ := hgvars.mono_of_le fun n => by dsimp only; omega
  have hVcard : PolynomiallyBounded (fun n => Fintype.card (V n)) := by
    have hM := (hgvars.add hcsz).add (PolynomiallyBounded.const 1)
    have hD := hgdeg.add (PolynomiallyBounded.const 2)
    exact ((PolynomiallyBounded.const 10).mul hM |>.mul (hD.pow 3)).mono_of_le fun n =>
      card_homogV_le _ _ _
  have hq : PolynomiallyBounded q := by
    have hE : PolynomiallyBounded (fun n => eCard (V n)) :=
      ((PolynomiallyBounded.const 2).mul hVcard).mono_of_le fun n => by
        simp [eCard, Fintype.card_prod]; omega
    exact hq₀.add (hVcard.add hE)
  have hlay : PolynomiallyBounded (fun n => (Γ n).layers) :=
    (((PolynomiallyBounded.const 7).mul hVcard).add (PolynomiallyBounded.const 1)).mono_of_le
      fun n => length_mdG1Forms_le (f.vars n) (q₀ n) (V n) (G n)
  refine ⟨hpf, q, Γ, hq, hlay, fun n x => ?_⟩
  rw [hfeq n x, hypercubeFunSum_eq, hypercubeFunSum_eq]
  rw [← Fintype.sum_equiv (fullHypercubeEquiv (q₀ n) (V n))
    (fun epa => MvPolynomial.eval
      (hypercubeInput (q n) (le_refl _) x (fullHypercubeEquiv (q₀ n) (V n) epa))
      (generalABPPoly (Γ n)))
    (fun e => MvPolynomial.eval (hypercubeInput (q n) (le_refl _) x e) (generalABPPoly (Γ n)))
    fun _ => rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  have htrunc_g : PolyFunEq (truncPoly (g n).totalDegree ((c n).polynomial 0)) (g n) :=
    polyFunEq_truncPoly_nnreal (fun y => by rw [← hceval n y, Circuit.eval_polynomial]) le_rfl
  let y := hypercubeInput (q₀ n) (le_refl _) x e₀
  have hG : (G n).evalAt y (G n).root = MvPolynomial.eval y (g n) := by
    rw [eval_homogPreGraph_eq_truncPoly (c n) (g n).totalDegree y, htrunc_g y]
  rw [← hG, ← sum_mdFactorsEval_eq_evalAt (G n) (isMultDisjoint_homogPreGraph (c n) _) y]
  refine Finset.sum_congr rfl fun ⟨p, a⟩ _ => ?_
  exact (eval_mdG1ABP_eq_mdFactorsEval (f.vars n) (q₀ n) (V n) (G n) x e₀ p a).symm

end Width1General

end Reduction

end Papers.lipics_icalp_2026_132
