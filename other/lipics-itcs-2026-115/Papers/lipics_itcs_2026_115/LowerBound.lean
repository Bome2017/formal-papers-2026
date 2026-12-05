/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Shastri, "Lower Bounds for
   Noncommutative Circuits with Low Syntactic Degree", lipics-itcs-2026-115, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.115. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_115.PalindromeXY
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Bounds for Low Syntactic Degree Circuits Computing `Pal_{n, d}`

Formalization of Claim 7, Theorem 6, Corollary 8 (Theorem 2), Corollary 10 (Theorem 3), and
Corollary 11 (Theorem 4) from Pratik Shastri, *Lower Bounds for Noncommutative Circuits with Low
Syntactic Degree* (`lipics-itcs-2026-115`, Section 4).

## Main definitions

* `Papers.«lipics-itcs-2026-115».ComputesPalXY`: predicate asserting that a fan-in 2 arithmetic
  circuit on `n + n` inputs computes `Pal_{n, d}(X, Y)`.
* `Papers.«lipics-itcs-2026-115».spanningSet`: iterative spanning family `ℬ_k ⊆ F⟨X⟩` for the
  `Y`-coefficients of gates up to the `k`-th syntactic degree.

## Main results

* `Papers.«lipics-itcs-2026-115».claim_7`: every gate of syntactic degree `≤ l_k` has all its
  four separated components (`1`, `X`, `Y`, `XY`) supported inside `span (ℬ_k)`.
* `Papers.«lipics-itcs-2026-115».theorem_6`: `s ≥ (d' - 1) n^((d - 2) / (d' - 1)) - 2 d' + 2`.
* `Papers.«lipics-itcs-2026-115».corollary_8`: syntactic degree `O(n)` implies size `Ω(n^(1 + c))`.
* `Papers.«lipics-itcs-2026-115».corollary_10`: `|D_Ψ| = o(n log n)` implies size `ω(n log n)`.
* `Papers.«lipics-itcs-2026-115».corollary_11`: syntactic degree `o(n log n)` implies `ω(n log n)`.
-/

public section

namespace Papers.lipics_itcs_2026_115

open Cslib.Circuits FreeAlgebra Asymptotics Filter

section CircuitEvalXY

variable {K : Type*} [CommSemiring K]

/-- Canonical algebra homomorphism mapping `F⟨Fin (n + n)⟩` to `F⟨Fin n ⊕ Fin n⟩` by
splitting the `2n` inputs into `X` (`0..n-1`) and `Y` (`n..2n-1`). -/
noncomputable def liftFinSum (n : ℕ) :
    FreeAlgebra K (Fin (n + n)) →ₐ[K] FreeAlgebra K (Fin n ⊕ Fin n) :=
  FreeAlgebra.lift K (fun k => ι K (finSumFinEquiv.symm k))

/-- `liftFinSum n` maps the generator `ι K k` to the `Sum`-tagged generator
`ι K (finSumFinEquiv.symm k)`. -/
@[simp] theorem liftFinSum_ι (n : ℕ) (k : Fin (n + n)) :
    liftFinSum (K := K) n (ι K k) = ι K (finSumFinEquiv.symm k) := by
  simp [liftFinSum]

/-- Evaluating a circuit's noncommutative polynomial under `liftFinSum n` equals evaluating the
circuit directly at `k ↦ ι K (finSumFinEquiv.symm k)`. -/
theorem liftFinSum_noncommPolynomial {n m : ℕ} (c : Circuit (arithSignature K) (n + n) m)
    (j : Fin m) :
    liftFinSum n (c.noncommPolynomial j) =
      c.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n ⊕ Fin n))))
        (fun k => ι K (finSumFinEquiv.symm k)) j := by
  rw [liftFinSum, c.lift_noncommPolynomial]

/-- Polynomial in `F⟨X, Y⟩` computed at wire `w` of a circuit on `n + n` inputs. -/
noncomputable def wireVal {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (w : Wire (n + n) c.size) : FreeAlgebra K (Fin n ⊕ Fin n) :=
  c.program.trace (arithInterpretationWith K (algebraMap K _))
    (fun k => ι K (finSumFinEquiv.symm k)) w

/-- Predicate asserting that circuit `c` computes `Pal_{n, d}(X, Y)`. -/
@[expose] def ComputesPalXY {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (d : ℕ) : Prop :=
  liftFinSum n (c.noncommPolynomial 0) = palXY K n d

/-- `ComputesPalXY c d` holds iff applying `liftFinSum n` to `c.noncommPolynomial 0`
yields `palXY K n d`. -/
theorem computesPalXY_iff_liftFinSum {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (d : ℕ) :
    ComputesPalXY c d ↔ liftFinSum n (c.noncommPolynomial 0) = palXY K n d :=
  Iff.rfl

theorem wireVal_gate {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (g : Fin c.size) :
    wireVal c (.gate g) =
      arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n ⊕ Fin n)))
        (c.program.lines g).op (fun a => wireVal c ((c.program.lines g).wires a)) :=
  c.program.trace_gate _ _ g

@[simp] theorem wireVal_input {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (i : Fin (n + n)) :
    wireVal c (.input i) = ι K (finSumFinEquiv.symm i) :=
  c.program.trace_input _ _ i

theorem wireVal_output_eq_lift {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) :
    wireVal c (c.outputs 0) = liftFinSum n (c.noncommPolynomial 0) := by
  rw [liftFinSum, c.lift_noncommPolynomial]
  rfl

theorem computesPalXY_iff_wireVal {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (d : ℕ) :
    ComputesPalXY c d ↔ wireVal c (c.outputs 0) = palXY K n d := by
  rw [ComputesPalXY, wireVal_output_eq_lift]

private theorem hasDegreeLE_wireVal_op {n : ℕ} (op : ArithOp K)
    {vals : Fin (ArithOp.arity K op) → FreeAlgebra K (Fin n ⊕ Fin n)}
    {degs : Fin (ArithOp.arity K op) → ℕ}
    (ih : ∀ a, HasDegreeLE (vals a) (degs a)) :
    HasDegreeLE (arithInterpretationWith K (algebraMap K _) op vals)
      (synDegInterpretation K op degs) := by
  cases op with
  | const r => exact hasDegreeLE_algebraMap r
  | add => exact (ih 0).add (ih 1)
  | mul => exact (ih 0).mul (ih 1)

theorem hasDegreeLE_wireVal {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (w : Wire (n + n) c.size) :
    HasDegreeLE (wireVal c w) (wireSynDeg c.program w) := by
  refine c.program.wire_induction
    (P := fun w => HasDegreeLE (wireVal c w) (wireSynDeg c.program w)) ?_ ?_ w
  · intro i
    exact hasDegreeLE_ι _
  · intro g ih
    rw [wireVal_gate, wireSynDeg_gate]
    exact hasDegreeLE_wireVal_op (c.program.lines g).op ih

theorem two_mul_le_wireSynDeg_of_computesPalXY [Nontrivial K] {n d : ℕ}
    {c : Circuit (arithSignature K) (n + n) 1} (hc : ComputesPalXY c d) (hn : 1 ≤ n) :
    2 * d ≤ wireSynDeg c.program (c.outputs 0) := by
  rw [computesPalXY_iff_wireVal] at hc
  by_contra hlt
  have hdeg : HasDegreeLE (palXY K n d) (wireSynDeg c.program (c.outputs 0)) := by
    rw [← hc]
    exact hasDegreeLE_wireVal c (c.outputs 0)
  exact not_hasDegreeLE_palXY (K := K) hn (by omega) hdeg

end CircuitEvalXY

section SpanningConstruction

variable {K : Type*} [CommSemiring K]

/-- Sorted ascending list `l_0 < l_1 < ... < l_{d'-1}` of distinct syntactic degrees in `c`. -/
noncomputable def syntacticDegreeList {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) :
    List ℕ :=
  (circuitSyntacticDegrees c).sort (· ≤ ·)

omit [CommSemiring K] in
theorem length_syntacticDegreeList {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) :
    (syntacticDegreeList c).length = (circuitSyntacticDegrees c).card :=
  Finset.length_sort _

omit [CommSemiring K] in
theorem mem_syntacticDegreeList {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (d : ℕ) :
    d ∈ syntacticDegreeList c ↔ d ∈ circuitSyntacticDegrees c :=
  Finset.mem_sort _

omit [CommSemiring K] in
theorem syntacticDegreeList_pairwise_lt {n : ℕ}
    (c : Circuit (arithSignature K) (n + n) 1) :
    (syntacticDegreeList c).Pairwise (· < ·) := by
  have hle : (syntacticDegreeList c).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort (circuitSyntacticDegrees c) (· ≤ ·)
  have hnd : (syntacticDegreeList c).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

omit [CommSemiring K] in
theorem syntacticDegreeList_strictMono {n : ℕ} {c : Circuit (arithSignature K) (n + n) 1}
    {i j : ℕ} (hij : i < j) (hj : j < (syntacticDegreeList c).length) :
    (syntacticDegreeList c)[i]'(lt_trans hij hj) < (syntacticDegreeList c)[j] :=
  (List.pairwise_iff_getElem.mp (syntacticDegreeList_pairwise_lt c)) i j (lt_trans hij hj) hj hij

omit [CommSemiring K] in
theorem syntacticDegreeList_mono {n : ℕ} {c : Circuit (arithSignature K) (n + n) 1}
    {i j : ℕ} (hij : i ≤ j) (hj : j < (syntacticDegreeList c).length) :
    (syntacticDegreeList c)[i]'(lt_of_le_of_lt hij hj) ≤ (syntacticDegreeList c)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (syntacticDegreeList_strictMono hlt hj).le

omit [CommSemiring K] in
theorem exists_index_wireSynDeg {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (w : Wire (n + n) c.size) :
    ∃ (k : ℕ) (hk : k < (syntacticDegreeList c).length),
      (syntacticDegreeList c)[k]'hk = wireSynDeg c.program w := by
  have hmem : wireSynDeg c.program w ∈ syntacticDegreeList c :=
    (mem_syntacticDegreeList c _).mpr (wireSynDeg_mem_syntacticDegrees c w)
  exact List.mem_iff_getElem.mp hmem

variable (K) in
/-- Base spanning set `ℬ_0 = {1, x_0, ..., x_{n-1}} ⊆ F⟨X⟩`. -/
noncomputable def spanningSetBase (n : ℕ) : Finset (FreeAlgebra K (Fin n)) := by
  classical
  exact insert (1 : FreeAlgebra K (Fin n)) (Finset.univ.image fun i : Fin n => ι K i)

theorem one_mem_spanningSetBase (n : ℕ) : (1 : FreeAlgebra K (Fin n)) ∈ spanningSetBase K n := by
  classical exact Finset.mem_insert_self _ _

theorem iota_mem_spanningSetBase {n : ℕ} (i : Fin n) :
    ι K i ∈ spanningSetBase K n := by
  classical exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem card_spanningSetBase_le (n : ℕ) : (spanningSetBase K n).card ≤ n + 1 := by
  classical
  calc (spanningSetBase K n).card
      ≤ (Finset.univ.image fun i : Fin n => (ι K i : FreeAlgebra K (Fin n))).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = n + 1 := by simp

/-- Predicate picking out multiplication gates of syntactic degree `deg` whose both children
have positive syntactic degree. -/
@[expose] def IsPosMulGateAt {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (deg : ℕ) (g : Fin c.size) : Prop :=
  ∃ h : (c.program.lines g).op = .mul,
    1 ≤ wireSynDeg c.program ((c.program.lines g).wires ⟨0, by simp [h]⟩) ∧
    1 ≤ wireSynDeg c.program ((c.program.lines g).wires ⟨1, by simp [h]⟩) ∧
    wireSynDeg c.program (.gate g) = deg

/-- Finite set `𝒫_k^+` of positive-child multiplication gates at syntactic degree `deg`. -/
noncomputable def posMulGatesAt {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (deg : ℕ) :
    Finset (Fin c.size) := by
  classical
  exact Finset.univ.filter (IsPosMulGateAt c deg)

/-- Left `X`-only factor `g'_X` associated to a multiplication gate `g = g' × g''`. -/
noncomputable def leftXPart {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (g : Fin c.size) : FreeAlgebra K (Fin n) := by
  classical
  exact if h : (c.program.lines g).op = .mul then
    projX (partX (wireVal c ((c.program.lines g).wires ⟨0, by simp [h]⟩)))
  else 0

/-- Iterative spanning sets `ℬ_k ⊆ F⟨X⟩` indexed by `k ∈ {0, ..., d' - 1}`. -/
noncomputable def spanningSet {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) :
    ℕ → Finset (FreeAlgebra K (Fin n))
  | 0 => spanningSetBase K n
  | k + 1 => by
    classical
    let prev := spanningSet c k
    let deg := (syntacticDegreeList c)[k + 1]?.getD 0
    exact prev ∪ (posMulGatesAt c deg).biUnion fun g =>
      prev.image fun h => leftXPart c g * h

theorem spanningSet_subset_succ {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ) :
    spanningSet c k ⊆ spanningSet c (k + 1) := by
  classical
  rw [spanningSet]
  exact Finset.subset_union_left

theorem spanningSet_mono {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : spanningSet c k₁ ⊆ spanningSet c k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this
    exact Finset.Subset.rfl
  | succ k₂ ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact (ih hle).trans (spanningSet_subset_succ c k₂)
    · exact Finset.Subset.rfl

theorem one_mem_spanningSet {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ) :
    (1 : FreeAlgebra K (Fin n)) ∈ spanningSet c k :=
  spanningSet_mono c (Nat.zero_le k) (one_mem_spanningSetBase n)

theorem iota_mem_spanningSet {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ)
    (i : Fin n) : ι K i ∈ spanningSet c k :=
  spanningSet_mono c (Nat.zero_le k) (iota_mem_spanningSetBase i)

theorem leftXPart_mem_spanningSet_succ {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {k : ℕ} (hk : k + 1 < (syntacticDegreeList c).length) {g : Fin c.size}
    (hg : IsPosMulGateAt c ((syntacticDegreeList c)[k + 1]) g) :
    leftXPart c g ∈ spanningSet c (k + 1) := by
  classical
  rw [spanningSet]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩)
  · rw [posMulGatesAt, Finset.mem_filter]
    refine ⟨Finset.mem_univ g, ?_⟩
    simpa [List.getElem?_eq_getElem hk] using hg
  · refine Finset.mem_image.mpr ⟨1, one_mem_spanningSet c k, by simp⟩

theorem mul_leftXPart_mem_span_succ {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {k : ℕ} (hk : k + 1 < (syntacticDegreeList c).length) {g : Fin c.size}
    (hg : IsPosMulGateAt c ((syntacticDegreeList c)[k + 1]) g)
    {h : FreeAlgebra K (Fin n)}
    (hh : h ∈ Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n)))) :
    leftXPart c g * h ∈ Submodule.span K (spanningSet c (k + 1) : Set (FreeAlgebra K (Fin n))) := by
  classical
  let L : FreeAlgebra K (Fin n) →ₗ[K] FreeAlgebra K (Fin n) :=
    LinearMap.mulLeft K (leftXPart c g)
  have hmap : L h ∈ (Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n)))).map L :=
    Submodule.mem_map_of_mem hh
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨b, hb, rfl⟩
  rw [spanningSet]
  refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩))
  · rw [posMulGatesAt, Finset.mem_filter]
    refine ⟨Finset.mem_univ g, ?_⟩
    simpa [List.getElem?_eq_getElem hk] using hg
  · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

theorem card_spanningSet_succ_le {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {k : ℕ} (hk : k + 1 < (syntacticDegreeList c).length) :
    (spanningSet c (k + 1)).card ≤
      ((posMulGatesAt c ((syntacticDegreeList c)[k + 1])).card + 1) *
        (spanningSet c k).card := by
  classical
  have hdeg : (syntacticDegreeList c)[k + 1]?.getD 0 = (syntacticDegreeList c)[k + 1] := by
    simp [List.getElem?_eq_getElem hk]
  rw [spanningSet]
  simp only [hdeg]
  have h1 : (spanningSet c k ∪
      (posMulGatesAt c ((syntacticDegreeList c)[k + 1])).biUnion
        (fun g => (spanningSet c k).image fun h => leftXPart c g * h)).card ≤
      (spanningSet c k).card +
        ((posMulGatesAt c ((syntacticDegreeList c)[k + 1])).biUnion
          (fun g => (spanningSet c k).image fun h => leftXPart c g * h)).card :=
    Finset.card_union_le _ _
  have h2 : ((posMulGatesAt c ((syntacticDegreeList c)[k + 1])).biUnion
        (fun g => (spanningSet c k).image fun h => leftXPart c g * h)).card ≤
      ∑ _g ∈ posMulGatesAt c ((syntacticDegreeList c)[k + 1]),
        (spanningSet c k).card := by
    calc _ ≤ ∑ g ∈ posMulGatesAt c ((syntacticDegreeList c)[k + 1]),
          ((spanningSet c k).image fun h => leftXPart c g * h).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ posMulGatesAt c ((syntacticDegreeList c)[k + 1]), (spanningSet c k).card :=
          Finset.sum_le_sum fun g _ => Finset.card_image_le
  simp only [Finset.sum_const, smul_eq_mul] at h2
  linarith

theorem card_spanningSet_le {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {m : ℕ} (hm : m < (syntacticDegreeList c).length) :
    (spanningSet c m).card ≤
      (n + 1) * ∏ j ∈ Finset.range m,
        ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card + 1) := by
  induction m with
  | zero =>
    simp only [spanningSet, Finset.range_zero, Finset.prod_empty, mul_one]
    exact card_spanningSetBase_le (K := K) n
  | succ t ih =>
    have ht' : t < (syntacticDegreeList c).length := by omega
    have hstep := card_spanningSet_succ_le c hm
    have ih' := ih ht'
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hdeg : (syntacticDegreeList c)[t + 1]?.getD 0 = (syntacticDegreeList c)[t + 1] := by
      simp [List.getElem?_eq_getElem hm]
    rw [hdeg]
    calc (spanningSet c (t + 1)).card
        ≤ ((posMulGatesAt c ((syntacticDegreeList c)[t + 1])).card + 1) *
            (spanningSet c t).card := hstep
      _ ≤ ((posMulGatesAt c ((syntacticDegreeList c)[t + 1])).card + 1) *
            ((n + 1) * ∏ j ∈ Finset.range t,
              ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card + 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = (n + 1) *
            (∏ j ∈ Finset.range t,
              ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card + 1)) *
            ((posMulGatesAt c ((syntacticDegreeList c)[t + 1])).card + 1) := by ring

omit [CommSemiring K] in
theorem sum_card_posMulGatesAt_le {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {m : ℕ} (hm : m < (syntacticDegreeList c).length) :
    (∑ j ∈ Finset.range m,
      (posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card) ≤ c.size := by
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun j => posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgi hgj
    classical
    rw [posMulGatesAt, Finset.mem_filter] at hgi hgj
    rcases hgi.2 with ⟨_, _, _, hdi⟩
    rcases hgj.2 with ⟨_, _, _, hdj⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdi hdj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := syntacticDegreeList_strictMono (c := c) (Nat.add_lt_add_right hlt 1) (by omega)
      omega
    · have := syntacticDegreeList_strictMono (c := c) (Nat.add_lt_add_right hlt 1) (by omega)
      omega
  rw [← Finset.card_biUnion hdisj]
  calc ((Finset.range m).biUnion
        (fun j => posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0))).card
      ≤ (Finset.univ : Finset (Fin c.size)).card :=
        Finset.card_le_univ _
    _ = c.size := Finset.card_fin _

/-- Predicate asserting that all four separated components of `f ∈ F⟨X, Y⟩` have their
`Y`-coefficients in `span K (spanningSet c k)`. -/
@[expose] def InSpan {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ)
    (f : FreeAlgebra K (Fin n ⊕ Fin n)) : Prop :=
  ∀ m : FreeMonoid (Fin n),
    coeffY m (partConst f) ∈ Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n))) ∧
    coeffY m (partX f) ∈ Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n))) ∧
    coeffY m (partY f) ∈ Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n))) ∧
    coeffY m (partXY f) ∈ Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n)))

theorem InSpan.mono {n : ℕ} {c : Circuit (arithSignature K) (n + n) 1} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {f : FreeAlgebra K (Fin n ⊕ Fin n)} (hf : InSpan c k₁ f) :
    InSpan c k₂ f := by
  intro m
  rcases hf m with ⟨h1, h2, h3, h4⟩
  have hs := Submodule.span_mono (R := K)
    (Finset.coe_subset.mpr (spanningSet_mono c hk))
  exact ⟨hs h1, hs h2, hs h3, hs h4⟩

theorem InSpan.add {n : ℕ} {c : Circuit (arithSignature K) (n + n) 1} {k : ℕ}
    {f g : FreeAlgebra K (Fin n ⊕ Fin n)} (hf : InSpan c k f) (hg : InSpan c k g) :
    InSpan c k (f + g) := by
  intro m
  rcases hf m with ⟨hf1, hf2, hf3, hf4⟩
  rcases hg m with ⟨hg1, hg2, hg3, hg4⟩
  simp only [map_add]
  exact ⟨Submodule.add_mem _ hf1 hg1, Submodule.add_mem _ hf2 hg2,
    Submodule.add_mem _ hf3 hg3, Submodule.add_mem _ hf4 hg4⟩

theorem InSpan.smul {n : ℕ} {c : Circuit (arithSignature K) (n + n) 1} {k : ℕ}
    (r : K) {f : FreeAlgebra K (Fin n ⊕ Fin n)} (hf : InSpan c k f) :
    InSpan c k (r • f) := by
  intro m
  rcases hf m with ⟨h1, h2, h3, h4⟩
  simp only [map_smul]
  exact ⟨Submodule.smul_mem _ r h1, Submodule.smul_mem _ r h2,
    Submodule.smul_mem _ r h3, Submodule.smul_mem _ r h4⟩

theorem inSpan_algebraMap {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ) (r : K) :
    InSpan c k (algebraMap K (FreeAlgebra K (Fin n ⊕ Fin n)) r) := by
  classical
  intro m
  rw [partConst_algebraMap, partX_algebraMap, partY_algebraMap, partXY_algebraMap, map_zero]
  have hconst : coeffY m (algebraMap K (FreeAlgebra K (Fin n ⊕ Fin n)) r) ∈
      Submodule.span K (spanningSet c k : Set (FreeAlgebra K (Fin n))) := by
    rw [← partConst_algebraMap r, coeffY_partConst]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_spanningSet c k))
    · exact Submodule.zero_mem _
  exact ⟨hconst, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩

theorem inSpan_input {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1) (k : ℕ)
    (i : Fin (n + n)) : InSpan c k (wireVal c (.input i)) := by
  classical
  intro m
  rw [wireVal_input]
  rcases finSumFinEquiv.symm i with x | y
  · rw [partConst_ι_inl, partY_ι_inl, partXY_ι_inl, map_zero, coeffY_partX]
    refine ⟨Submodule.zero_mem _, ?_, Submodule.zero_mem _, Submodule.zero_mem _⟩
    split_ifs
    · have hpx : projX (partX (ι K (Sum.inl x : Fin n ⊕ Fin n))) = ι K x := by
        rw [projX_partX, partX_ι_inl]
        apply ext_coeff
        intro u
        rw [coeff_coeffY, map_one, mul_one, coeff_ι, coeff_ι]
        by_cases hu : u = FreeMonoid.of x
        · subst hu
          simp [FreeMonoid.map_of]
        · have hne : u.map (Sum.inl : Fin n → Fin n ⊕ Fin n) ≠ FreeMonoid.of (Sum.inl x) := by
            intro h
            apply hu
            have hl : u.toList.map (Sum.inl : Fin n → Fin n ⊕ Fin n) = [Sum.inl x] := by
              simpa [FreeMonoid.toList_map] using congrArg FreeMonoid.toList h
            have hl' : u.toList = [x] := by simpa using hl
            exact (FreeMonoid.ofList_toList u).symm.trans (by rw [hl']; rfl)
          simp [hu, hne]
      rw [hpx]
      exact Submodule.subset_span (iota_mem_spanningSet c k x)
    · exact Submodule.zero_mem _
  · rw [partConst_ι_inr, partX_ι_inr, partXY_ι_inr, map_zero, coeffY_partY]
    refine ⟨Submodule.zero_mem _, Submodule.zero_mem _, ?_, Submodule.zero_mem _⟩
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_spanningSet c k))

private theorem op_eval_cases {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (g : Fin c.size) :
    (∃ r : K, (c.program.lines g).op = .const r ∧
      wireVal c (.gate g) = algebraMap K _ r ∧
      wireSynDeg c.program (.gate g) = 0) ∨
    (∃ h : (c.program.lines g).op = .add,
      let w₀ := (c.program.lines g).wires ⟨0, by simp [h]⟩
      let w₁ := (c.program.lines g).wires ⟨1, by simp [h]⟩
      wireVal c (.gate g) = wireVal c w₀ + wireVal c w₁ ∧
      wireSynDeg c.program (.gate g) =
        max (wireSynDeg c.program w₀) (wireSynDeg c.program w₁)) ∨
    (∃ h : (c.program.lines g).op = .mul,
      let w₀ := (c.program.lines g).wires ⟨0, by simp [h]⟩
      let w₁ := (c.program.lines g).wires ⟨1, by simp [h]⟩
      wireVal c (.gate g) = wireVal c w₀ * wireVal c w₁ ∧
      wireSynDeg c.program (.gate g) =
        wireSynDeg c.program w₀ + wireSynDeg c.program w₁) := by
  rw [wireVal_gate, wireSynDeg_gate]
  rcases c.program.lines g with ⟨op, wires⟩
  cases op with
  | const r => exact Or.inl ⟨r, rfl, rfl, rfl⟩
  | add => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | mul => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

private theorem inSpan_mul_pos {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    {k₀ : ℕ} (hk : k₀ + 1 < (syntacticDegreeList c).length) {g : Fin c.size}
    (hg : IsPosMulGateAt c ((syntacticDegreeList c)[k₀ + 1]) g)
    (ha : InSpan c k₀ (wireVal c ((c.program.lines g).wires ⟨0, by simp [hg.1]⟩)))
    (hb : InSpan c k₀ (wireVal c ((c.program.lines g).wires ⟨1, by simp [hg.1]⟩))) :
    InSpan c (k₀ + 1)
      (wireVal c ((c.program.lines g).wires ⟨0, by simp [hg.1]⟩) *
        wireVal c ((c.program.lines g).wires ⟨1, by simp [hg.1]⟩)) := by
  classical
  set a := wireVal c ((c.program.lines g).wires ⟨0, by simp [hg.1]⟩)
  set b := wireVal c ((c.program.lines g).wires ⟨1, by simp [hg.1]⟩)
  have hleft : projX (partX a) = leftXPart c g := by
    rw [leftXPart]
    split_ifs with h
    · rfl
    · exact absurd hg.1 h
  have hleft_mem : projX (partX a) ∈
      Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
    rw [hleft]
    exact Submodule.subset_span (leftXPart_mem_spanningSet_succ c hk hg)
  have hbX : projX (partX b) ∈
      Submodule.span K (spanningSet c k₀ : Set (FreeAlgebra K (Fin n))) := by
    have := (hb 1).2.1
    simpa [coeffY_partX] using this
  have hmono : Submodule.span K (spanningSet c k₀ : Set (FreeAlgebra K (Fin n))) ≤
      Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) :=
    Submodule.span_mono (Finset.coe_subset.mpr (spanningSet_subset_succ c k₀))
  intro m
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- partConst
    rw [coeffY_partConst]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_spanningSet c (k₀ + 1)))
    · exact Submodule.zero_mem _
  · -- partX
    rw [coeffY_partX]
    split_ifs
    · rw [partX_mul, map_add, map_add, map_mul, map_mul, map_mul]
      have hcb : projX (partConst b) = algebraMap K (FreeAlgebra K (Fin n)) (coeff 1 b) := by
        rw [partConst_eq_algebraMap, AlgHom.commutes]
      have hca : projX (partConst a) = algebraMap K (FreeAlgebra K (Fin n)) (coeff 1 a) := by
        rw [partConst_eq_algebraMap, AlgHom.commutes]
      have hterm1 : projX (partX a) * projX (partX b) ∈
          Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
        rw [hleft]
        exact mul_leftXPart_mem_span_succ c hk hg hbX
      have hterm2 : projX (partX a) * projX (partConst b) ∈
          Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
        rw [hcb, ← Algebra.commutes, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hleft_mem
      have hterm3 : projX (partConst a) * projX (partX b) ∈
          Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
        rw [hca, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hmono hbX)
      exact Submodule.add_mem _ (Submodule.add_mem _ hterm1 hterm2) hterm3
    · exact Submodule.zero_mem _
  · -- partY
    rw [coeffY_partY]
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_spanningSet c (k₀ + 1)))
  · -- partXY
    rw [partXY_mul, map_add, map_add, map_add, map_add]
    have ht1 : coeffY m (partX a * partY b) ∈
        Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
      rw [coeffY_partX_mul_partY]
      exact Submodule.smul_mem _ _ hleft_mem
    have ht2 : coeffY m (partXY a * partY b) ∈
        Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
      rw [coeffY_partXY_mul_partY]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (hmono (ha (FreeMonoid.ofList (m.toList.take i))).2.2.2)
    have ht3 : coeffY m (partX a * partXY b) ∈
        Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
      rw [coeffY_partX_mul_partXY, hleft]
      exact mul_leftXPart_mem_span_succ c hk hg (hb m).2.2.2
    have ht4 : coeffY m (partXY a * partConst b) ∈
        Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
      rw [coeffY_partXY_mul_partConst]
      exact Submodule.smul_mem _ _ (hmono (ha m).2.2.2)
    have ht5 : coeffY m (partConst a * partXY b) ∈
        Submodule.span K (spanningSet c (k₀ + 1) : Set (FreeAlgebra K (Fin n))) := by
      rw [coeffY_partConst_mul_partXY]
      exact Submodule.smul_mem _ _ (hmono (hb m).2.2.2)
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ht1 ht2) ht3) ht4) ht5

/-- **Claim 7** (`lipics-itcs-2026-115`): for any wire `w` with `d(w) ≤ l_k`, all four
separated parts (`w_1`, `w_X`, `w_Y`, `w_{XY}`) have their `Y`-coefficients in `span (ℬ_k)`. -/
theorem claim_7 {n : ℕ} (c : Circuit (arithSignature K) (n + n) 1)
    (w : Wire (n + n) c.size) {k : ℕ} (hk : k < (syntacticDegreeList c).length)
    (hwk : wireSynDeg c.program w ≤ (syntacticDegreeList c)[k]) :
    InSpan c k (wireVal c w) := by
  refine c.program.wire_induction (P := fun w =>
    ∀ k (hk : k < (syntacticDegreeList c).length),
      wireSynDeg c.program w ≤ (syntacticDegreeList c)[k]'hk → InSpan c k (wireVal c w))
    ?_ ?_ w k hk hwk
  · intro i k _ _
    exact inSpan_input c k i
  · intro g ih k hk hgk
    obtain ⟨k', hk', hk'_eq⟩ := exists_index_wireSynDeg c (.gate g)
    have hkk' : k' ≤ k := by
      by_contra hlt
      have hlt' : k < k' := Nat.lt_of_not_ge hlt
      have := syntacticDegreeList_strictMono hlt' hk'
      omega
    refine InSpan.mono hkk' ?_
    rcases op_eval_cases c g with
      ⟨r, _, hval, _⟩ | ⟨hop, hval, hdeg⟩ | ⟨hop, hval, hdeg⟩
    · rw [hval]
      exact inSpan_algebraMap c k' r
    · rw [hval]
      have hw0 : wireSynDeg c.program ((c.program.lines g).wires ⟨0, by simp [hop]⟩) ≤
          (syntacticDegreeList c)[k'] := by
        rw [hk'_eq, hdeg]; exact le_max_left _ _
      have hw1 : wireSynDeg c.program ((c.program.lines g).wires ⟨1, by simp [hop]⟩) ≤
          (syntacticDegreeList c)[k'] := by
        rw [hk'_eq, hdeg]; exact le_max_right _ _
      exact (ih ⟨0, by simp [hop]⟩ k' hk' hw0).add (ih ⟨1, by simp [hop]⟩ k' hk' hw1)
    · set w₀ := (c.program.lines g).wires ⟨0, by simp [hop]⟩
      set w₁ := (c.program.lines g).wires ⟨1, by simp [hop]⟩
      by_cases hd0 : wireSynDeg c.program w₀ = 0
      · have hzero : HasDegreeLE (wireVal c w₀) 0 := hd0 ▸ hasDegreeLE_wireVal c w₀
        set r := coeff 1 (wireVal c w₀)
        have hconst : wireVal c w₀ = algebraMap K _ r := hzero.eq_algebraMap_of_zero
        have hsmul : wireVal c (.gate g) = r • wireVal c w₁ :=
          calc wireVal c (.gate g)
              = wireVal c w₀ * wireVal c w₁ := hval
            _ = algebraMap K _ r * wireVal c w₁ := by rw [hconst]
            _ = r • wireVal c w₁ := (Algebra.smul_def _ _).symm
        have hw1 : wireSynDeg c.program w₁ ≤ (syntacticDegreeList c)[k'] := by
          rw [hk'_eq, hdeg, hd0, zero_add]
        rw [hsmul]
        exact (ih ⟨1, by simp [hop]⟩ k' hk' hw1).smul _
      · by_cases hd1 : wireSynDeg c.program w₁ = 0
        · have hzero : HasDegreeLE (wireVal c w₁) 0 := hd1 ▸ hasDegreeLE_wireVal c w₁
          set r := coeff 1 (wireVal c w₁)
          have hconst : wireVal c w₁ = algebraMap K _ r := hzero.eq_algebraMap_of_zero
          have hsmul : wireVal c (.gate g) = r • wireVal c w₀ :=
            calc wireVal c (.gate g)
                = wireVal c w₀ * wireVal c w₁ := hval
              _ = wireVal c w₀ * algebraMap K _ r := by rw [hconst]
              _ = algebraMap K _ r * wireVal c w₀ := (Algebra.commutes _ _).symm
              _ = r • wireVal c w₀ := (Algebra.smul_def _ _).symm
          have hw0 : wireSynDeg c.program w₀ ≤ (syntacticDegreeList c)[k'] := by
            rw [hk'_eq, hdeg, hd1, add_zero]
          rw [hsmul]
          exact (ih ⟨0, by simp [hop]⟩ k' hk' hw0).smul _
        · have hpos0 : 1 ≤ wireSynDeg c.program w₀ := Nat.pos_of_ne_zero hd0
          have hpos1 : 1 ≤ wireSynDeg c.program w₁ := Nat.pos_of_ne_zero hd1
          obtain ⟨t, ht, ht_eq⟩ := exists_index_wireSynDeg c w₀
          obtain ⟨p, hp, hp_eq⟩ := exists_index_wireSynDeg c w₁
          have htk' : t < k' := by
            by_contra hle
            have := syntacticDegreeList_mono (Nat.le_of_not_lt hle) ht
            omega
          have hpk' : p < k' := by
            by_contra hle
            have := syntacticDegreeList_mono (Nat.le_of_not_lt hle) hp
            omega
          obtain ⟨k₀, rfl⟩ : ∃ k₀, k' = k₀ + 1 := ⟨k' - 1, by omega⟩
          have htk0 : wireSynDeg c.program w₀ ≤ (syntacticDegreeList c)[k₀] := by
            rw [← ht_eq]
            exact syntacticDegreeList_mono (by omega) (by omega)
          have hpk0 : wireSynDeg c.program w₁ ≤ (syntacticDegreeList c)[k₀] := by
            rw [← hp_eq]
            exact syntacticDegreeList_mono (by omega) (by omega)
          have ha := ih ⟨0, by simp [hop]⟩ k₀ (by omega) htk0
          have hb := ih ⟨1, by simp [hop]⟩ k₀ (by omega) hpk0
          have hpos_gate : IsPosMulGateAt c ((syntacticDegreeList c)[k₀ + 1]) g :=
            ⟨hop, hpos0, hpos1, hk'_eq.symm⟩
          rw [hval]
          exact inSpan_mul_pos c hk' hpos_gate ha hb

end SpanningConstruction

section Theorem6AndCorollaries

variable {K : Type*} [Field K]

/-- **Theorem 6** (`lipics-itcs-2026-115`): any fan-in 2 circuit of size `s` with `d' = |D_Ψ|`
distinct syntactic degrees computing `Pal_{n, d}(X, Y)` (`n, d ≥ 1`) satisfies `d' ≥ 2` and
`s ≥ (d' - 1) n ^ ((d - 2) / (d' - 1)) - 2 d' + 2`. -/
theorem theorem_6 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (c : Circuit (arithSignature K) (n + n) 1) (hc : ComputesPalXY c d) :
    2 ≤ (circuitSyntacticDegrees c).card ∧
      (((circuitSyntacticDegrees c).card : ℝ) - 1) *
          (n : ℝ) ^ (((d : ℝ) - 2) / (((circuitSyntacticDegrees c).card : ℝ) - 1)) -
        2 * ((circuitSyntacticDegrees c).card : ℝ) + 2 ≤ (c.size : ℝ) := by
  have hdeg : 2 * d ≤ wireSynDeg c.program (c.outputs 0) :=
    two_mul_le_wireSynDeg_of_computesPalXY hc hn
  have ⟨_, hd'⟩ := two_mul_le_two_pow_card_syntacticDegrees c hd hdeg
  refine ⟨hd', ?_⟩
  set d' := (circuitSyntacticDegrees c).card
  have hd'_pos_real : (0 : ℝ) < (d' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'
    linarith
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have : (0 : ℝ) ≤ (c.size : ℝ) := Nat.cast_nonneg _
    linarith
  · have hn2 : 2 ≤ n := by omega
    by_cases hd1 : d = 1
    · subst hd1
      have hexp : ((1 : ℝ) - 2) / ((d' : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hd'_pos_real.le
      have hrpow : (n : ℝ) ^ (((1 : ℝ) - 2) / ((d' : ℝ) - 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) hexp
      have hprod : ((d' : ℝ) - 1) * (n : ℝ) ^ (((1 : ℝ) - 2) / ((d' : ℝ) - 1)) ≤
          ((d' : ℝ) - 1) * 1 :=
        mul_le_mul_of_nonneg_left hrpow hd'_pos_real.le
      have : (0 : ℝ) ≤ (c.size : ℝ) := Nat.cast_nonneg _
      linarith
    · have hd2 : 2 ≤ d := by omega
      have hlen : (syntacticDegreeList c).length = d' := length_syntacticDegreeList c
      have hm : d' - 1 < (syntacticDegreeList c).length := by omega
      have hout_deg : wireSynDeg c.program (c.outputs 0) ≤ (syntacticDegreeList c)[d' - 1] := by
        obtain ⟨k, hk, hkeq⟩ := exists_index_wireSynDeg c (c.outputs 0)
        rw [← hkeq]
        exact syntacticDegreeList_mono (by omega) hm
      have hspan := claim_7 c (c.outputs 0) hm hout_deg
      rw [computesPalXY_iff_wireVal] at hc
      have hmono_span : ∀ u : Fin d → Fin n,
          (FreeMonoid.lift (ι K) (FreeMonoid.ofFn u) : FreeAlgebra K (Fin n)) ∈
            Submodule.span K (spanningSet c (d' - 1) : Set (FreeAlgebra K (Fin n))) := by
        intro u
        have := (hspan (FreeMonoid.ofFn (u ∘ Fin.rev))).2.2.2
        rwa [hc, partXY_palXY (K := K) n hd, coeffY_palXY] at this
      have hpow_le : n ^ d ≤ (spanningSet c (d' - 1)).card :=
        card_le_of_monomials_subset_span (spanningSet c (d' - 1)) hmono_span
      have hB_le := card_spanningSet_le c hm
      have hsum_le := sum_card_posMulGatesAt_le c hm
      let svec : ℕ → ℝ := fun j =>
        ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card : ℝ) + 1
      have hpow_real : ((n : ℝ) ^ d) ≤ ((n : ℝ) + 1) *
          ∏ j ∈ Finset.range (d' - 1), svec j := by
        dsimp [svec]
        exact_mod_cast hpow_le.trans hB_le
      have hsvec_nonneg : ∀ j ∈ Finset.range (d' - 1), 0 ≤ svec j := fun j _ => by positivity
      have hamgm := Real.geom_mean_le_arith_mean (Finset.range (d' - 1)) (fun _ => (1 : ℝ)) svec
        (fun _ _ => zero_le_one)
        (by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : 0 < d' - 1))
        hsvec_nonneg
      simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at hamgm
      have hsum_svec : (∑ j ∈ Finset.range (d' - 1), svec j) ≤ (c.size : ℝ) + (d' : ℝ) - 1 := by
        have hsum_nat : (∑ j ∈ Finset.range (d' - 1),
            ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card + 1)) ≤
            c.size + (d' - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          exact Nat.add_le_add_right hsum_le (d' - 1)
        have hcast : ((∑ j ∈ Finset.range (d' - 1),
            ((posMulGatesAt c ((syntacticDegreeList c)[j + 1]?.getD 0)).card + 1) : ℕ) : ℝ) ≤
            ((c.size + (d' - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        push_cast [Nat.cast_sub (by omega : 1 ≤ d')] at hcast
        dsimp [svec]
        linarith [hcast]
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range (d' - 1), svec j :=
        Finset.prod_nonneg hsvec_nonneg
      have hamgm' : (∏ j ∈ Finset.range (d' - 1), svec j) ^ (((d' : ℝ) - 1)⁻¹) ≤
          ((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d'), Nat.cast_one] at hamgm
        exact hamgm.trans (div_le_div_of_nonneg_right hsum_svec hd'_pos_real.le)
      have hrpow_prod : ∏ j ∈ Finset.range (d' - 1), svec j ≤
          (((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1)) ^ ((d' : ℝ) - 1) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg _) hamgm' hd'_pos_real.le
        rwa [← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hd'_pos_real.ne', Real.rpow_one] at h
      have hn1_le_n2 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
        have : n + 1 ≤ n * n := by nlinarith
        exact_mod_cast (by simpa [sq] using this : (n + 1 : ℕ) ≤ n ^ 2)
      have hstep : (n : ℝ) ^ d ≤ (n : ℝ) ^ 2 *
          (((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1)) ^ ((d' : ℝ) - 1) := by
        calc (n : ℝ) ^ d ≤ ((n : ℝ) + 1) * ∏ j ∈ Finset.range (d' - 1), svec j := hpow_real
          _ ≤ (n : ℝ) ^ 2 * ∏ j ∈ Finset.range (d' - 1), svec j :=
              mul_le_mul_of_nonneg_right hn1_le_n2 hprod_nonneg
          _ ≤ (n : ℝ) ^ 2 * (((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1)) ^ ((d' : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hrpow_prod (by positivity)
      have hdiv_n2 : (n : ℝ) ^ (d - 2) ≤
          (((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1)) ^ ((d' : ℝ) - 1) := by
        have hmul : (n : ℝ) ^ 2 * (n : ℝ) ^ (d - 2) = (n : ℝ) ^ d := by
          rw [← pow_add]
          congr 1
          omega
        rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
        linarith [hstep, hmul]
      have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (d - 2))
        hdiv_n2 (inv_nonneg.mpr hd'_pos_real.le)
      have hnonneg_quot : 0 ≤ ((c.size : ℝ) + (d' : ℝ) - 1) / ((d' : ℝ) - 1) := by
        have hc0 : (0 : ℝ) ≤ (c.size : ℝ) := Nat.cast_nonneg _
        exact div_nonneg (by linarith [hc0, hd'_pos_real]) hd'_pos_real.le
      rw [← Real.rpow_mul hnonneg_quot, mul_inv_cancel₀ hd'_pos_real.ne', Real.rpow_one] at hroot
      have hpow_nat : ((n : ℝ) ^ (d - 2) : ℝ) ^ (((d' : ℝ) - 1)⁻¹) =
          (n : ℝ) ^ (((d : ℝ) - 2) / ((d' : ℝ) - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub hd2,
          Nat.cast_ofNat, div_eq_mul_inv]
      rw [hpow_nat] at hroot
      have hmul_back := (le_div_iff₀ hd'_pos_real).mp hroot
      linarith

/-- **Corollary 8 / Theorem 2** (`lipics-itcs-2026-115`): any family of circuits computing
`Pal_{n, n}(X, Y)` with syntactic degree at most `α * n` (`α > 0`) has size `Ω(n^(1 + 1/α))`. -/
theorem corollary_8 {α : ℝ} (hα : 0 < α)
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hdeg : ∀ᶠ n in atTop, (circuitSyntacticDegree (Ψ n) : ℝ) ≤ α * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ => (n : ℝ) ^ (1 + c)) =O[atTop] (fun n => ((Ψ n).size : ℝ)) := by
  refine ⟨1 / α, by positivity, ?_⟩
  have hev_const : ∀ᶠ n : ℕ in atTop,
      2 * α * (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (1 + 1 / α) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / α))) atTop (nhds 0) :=
      (_root_.tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have hev1 := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * α)))
    filter_upwards [hev1, eventually_ge_atTop 1] with n hn_lt hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 + 1 / α) * (n : ℝ) ^ (-(1 / α)) := by
      rw [← Real.rpow_add hn_pos]
      simp
    have : 2 * α * ((n : ℝ) ^ (1 + 1 / α) * (n : ℝ) ^ (-(1 / α))) ≤
        2 * α * ((n : ℝ) ^ (1 + 1 / α) * (1 / (16 * α))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_lt.le (by positivity))
        (by positivity)
    calc 2 * α * (n : ℝ)
        = 2 * α * ((n : ℝ) ^ (1 + 1 / α) * (n : ℝ) ^ (-(1 / α))) := by rw [← hsplit]
      _ ≤ 2 * α * ((n : ℝ) ^ (1 + 1 / α) * (1 / (16 * α))) := this
      _ = (1 / 8 : ℝ) * (n : ℝ) ^ (1 + 1 / α) := by field_simp; ring
  have hev_rpow : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (n : ℝ) ^ (-2 / (α * (n : ℝ))) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 / (α * (n : ℝ) + 0))) atTop (nhds 1) :=
      (_root_.tendsto_rpow_div_mul_add (-2) α 0 hα.ne).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn_exp
    simpa [add_zero] using hn_exp.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  filter_upwards [hpal, hdeg, hev_const, hev_rpow, eventually_ge_atTop 16] with
    n hpal_n hdeg_n hconst_n hrpow_n hn16
  have hn1 : 1 ≤ n := by omega
  have hsyn : 2 * n ≤ wireSynDeg (Ψ n).program ((Ψ n).outputs 0) :=
    two_mul_le_wireSynDeg_of_computesPalXY hpal_n hn1
  have hsyn_max : wireSynDeg (Ψ n).program ((Ψ n).outputs 0) ≤ circuitSyntacticDegree (Ψ n) :=
    wireSynDeg_le_circuitSyntacticDegree (Ψ n) ((Ψ n).outputs 0)
  have hα2 : 2 ≤ α := by
    have h2n_nat : 2 * n ≤ circuitSyntacticDegree (Ψ n) := hsyn.trans hsyn_max
    have h2n_real : (2 : ℝ) * (n : ℝ) ≤ (circuitSyntacticDegree (Ψ n) : ℝ) := by
      exact_mod_cast h2n_nat
    have h2n : (2 : ℝ) * (n : ℝ) ≤ α * (n : ℝ) := h2n_real.trans hdeg_n
    nlinarith [show (0 : ℝ) < n from by exact_mod_cast hn1]
  obtain ⟨hd'_ge2, hthm6⟩ := theorem_6 hn1 hn1 (Ψ n) hpal_n
  set d' := (circuitSyntacticDegrees (Ψ n)).card
  have hd'_ub : (d' : ℝ) - 1 ≤ α * (n : ℝ) := by
    have := card_circuitSyntacticDegrees_le_succ (Ψ n)
    have h1 : (d' : ℝ) ≤ (circuitSyntacticDegree (Ψ n) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hd'_pos : (0 : ℝ) < (d' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge2
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hbound : (1 / 8 : ℝ) * (n : ℝ) ^ (1 + 1 / α) ≤ ((Ψ n).size : ℝ) := by
    by_cases hcase : (d' : ℝ) - 1 ≤ (n : ℝ) / 2
    · have hexp_ge : (3 / 2 : ℝ) ≤ ((n : ℝ) - 2) / ((d' : ℝ) - 1) := by
        rw [le_div_iff₀ hd'_pos]
        have : (3 / 2 : ℝ) * ((d' : ℝ) - 1) ≤ (3 / 2 : ℝ) * ((n : ℝ) / 2) := by linarith
        have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith
      have hrpow_ge : (n : ℝ) ^ (3 / 2 : ℝ) ≤
          (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
      have hd'1 : (1 : ℝ) ≤ (d' : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge2
        linarith
      have hterm1 : (n : ℝ) ^ (3 / 2 : ℝ) ≤
          ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) := by
        calc (n : ℝ) ^ (3 / 2 : ℝ) = 1 * (n : ℝ) ^ (3 / 2 : ℝ) := (one_mul _).symm
          _ ≤ ((d' : ℝ) - 1) * (n : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hd'1 (by positivity)
          _ ≤ ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hrpow_ge hd'_pos.le
      have hn_le_rpow : (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        have hsqrt : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hn4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
            have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
            linarith
          rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 2)]
          simpa [← Real.rpow_mul hn_pos.le] using hn4
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) * 1 := by simp
          _ ≤ (n : ℝ) ^ (1 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hn_pos]
              norm_num
      have hexp_cmp : 1 + 1 / α ≤ (3 / 2 : ℝ) := by
        have : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα2
        linarith
      have hrpow_cmp : (n : ℝ) ^ (1 + 1 / α) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_cmp
      linarith
    · have hd'_gt : (n : ℝ) / 2 < (d' : ℝ) - 1 := lt_of_not_ge hcase
      have hexp_ge : 1 / α + (-2 / (α * (n : ℝ))) ≤ ((n : ℝ) - 2) / ((d' : ℝ) - 1) := by
        have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        have : 1 / α + (-2 / (α * (n : ℝ))) = ((n : ℝ) - 2) / (α * (n : ℝ)) := by
          field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_left (by linarith) hd'_pos hd'_ub
      have hrpow_ge : (n : ℝ) ^ (1 / α) * (1 / 2 : ℝ) ≤
          (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) := by
        calc (n : ℝ) ^ (1 / α) * (1 / 2 : ℝ)
            ≤ (n : ℝ) ^ (1 / α) * (n : ℝ) ^ (-2 / (α * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow_n (by positivity)
          _ = (n : ℝ) ^ (1 / α + (-2 / (α * (n : ℝ)))) := (Real.rpow_add hn_pos _ _).symm
          _ ≤ (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
      have hterm1 : (1 / 4 : ℝ) * (n : ℝ) ^ (1 + 1 / α) ≤
          ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) := by
        have hmul_rpow : (n : ℝ) * (n : ℝ) ^ (1 / α) = (n : ℝ) ^ (1 + 1 / α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
        calc (1 / 4 : ℝ) * (n : ℝ) ^ (1 + 1 / α)
            = ((n : ℝ) / 2) * ((n : ℝ) ^ (1 / α) * (1 / 2 : ℝ)) := by
                rw [← hmul_rpow]; ring
          _ ≤ ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) :=
              mul_le_mul hd'_gt.le hrpow_ge (by positivity) hd'_pos.le
      linarith
  have hs_nonneg : (0 : ℝ) ≤ ((Ψ n).size : ℝ) := Nat.cast_nonneg _
  have hr_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / α) := by positivity
  rw [Real.norm_of_nonneg hr_nonneg, Real.norm_of_nonneg hs_nonneg]
  linarith

/-- Restatement of Corollary 8 as **Theorem 2** (`lipics-itcs-2026-115`). -/
theorem theorem_2 {α : ℝ} (hα : 0 < α)
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hdeg : ∀ᶠ n in atTop, (circuitSyntacticDegree (Ψ n) : ℝ) ≤ α * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ => (n : ℝ) ^ (1 + c)) =O[atTop] (fun n => ((Ψ n).size : ℝ)) :=
  corollary_8 hα Ψ hpal hdeg

/-- **Corollary 10 / Theorem 3** (`lipics-itcs-2026-115`): any circuit family computing
`Pal_{n, n}(X, Y)` with `|D_Ψ| = o(n log n)` distinct syntactic degrees has size `ω(n log n)`. -/
theorem corollary_10
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hcard : (fun n : ℕ => ((circuitSyntacticDegrees (Ψ n)).card : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) :
    (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := 1 / ε
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (16 * (M + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hev_card := (Asymptotics.isLittleO_iff.mp hcard) hδ_pos
  filter_upwards [hpal, hev_card, eventually_ge_atTop 16] with n hpal_n hcard_n hn16
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.le_log_iff_exp_le hn_pos).mpr this
  have hL_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := by positivity
  obtain ⟨hd'_ge2, hthm6⟩ := theorem_6 hn1 hn1 (Ψ n) hpal_n
  set d' := (circuitSyntacticDegrees (Ψ n)).card
  have hd'_pos : (0 : ℝ) < (d' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge2
    linarith
  have hd'_le : (d' : ℝ) ≤ δ * ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hL_pos.le] at hcard_n
    exact hcard_n
  let g : ℝ := ((n : ℝ) * Real.log (n : ℝ)) / ((d' : ℝ) - 1)
  have hg_ge : 1 / δ ≤ g := by
    dsimp [g]
    rw [le_div_iff₀ hd'_pos, one_div_mul_eq_div, div_le_iff₀ hδ_pos]
    have : (d' : ℝ) - 1 ≤ (d' : ℝ) := by linarith
    nlinarith
  have hg_ge4 : (4 : ℝ) ≤ g := by
    have : (4 : ℝ) ≤ 1 / δ := by
      have : δ ≤ 1 / 4 := min_le_left _ _
      exact (le_div_iff₀ hδ_pos).mpr (by linarith)
    exact this.trans hg_ge
  have hexp_ge : g ^ 2 / 8 ≤ Real.exp (g / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ g / 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hsum
    have : (g / 2) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (g / 2) := by
      have h0 : 0 ≤ (g / 2) ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
      have h1 : 0 ≤ (g / 2) ^ 1 / (Nat.factorial 1 : ℝ) := by positivity
      linarith
    nlinarith [show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  have hrpow_ge : Real.exp (g / 2) ≤ (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) := by
    have hexp_arg : g / 2 = Real.log (n : ℝ) * ((n : ℝ) / (2 * ((d' : ℝ) - 1))) := by
      dsimp [g]
      field_simp [hd'_pos.ne']
    rw [hexp_arg, ← Real.rpow_def_of_pos hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    calc (n : ℝ) / (2 * ((d' : ℝ) - 1))
        = ((n : ℝ) / 2) / ((d' : ℝ) - 1) := by field_simp [hd'_pos.ne']
      _ ≤ ((n : ℝ) - 2) / ((d' : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) hd'_pos.le
  have hterm1 : (g / 8) * ((n : ℝ) * Real.log (n : ℝ)) ≤
      ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) := by
    calc (g / 8) * ((n : ℝ) * Real.log (n : ℝ))
        = ((d' : ℝ) - 1) * (g ^ 2 / 8) := by
            dsimp [g]
            field_simp [hd'_pos.ne']
      _ ≤ ((d' : ℝ) - 1) * Real.exp (g / 2) :=
          mul_le_mul_of_nonneg_left hexp_ge hd'_pos.le
      _ ≤ ((d' : ℝ) - 1) * (n : ℝ) ^ (((n : ℝ) - 2) / ((d' : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hrpow_ge hd'_pos.le
  have hg_div8 : 2 * (M + 1) ≤ g / 8 := by
    have hδ2 : δ ≤ 1 / (16 * (M + 1)) := min_le_right _ _
    have : 16 * (M + 1) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by
      have hMp : 0 < M + 1 := by positivity
      calc (16 * (M + 1)) * δ
          ≤ (16 * (M + 1)) * (1 / (16 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = 1 := by field_simp)
    linarith
  have hterm2 : 2 * (d' : ℝ) - 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by
    have : δ ≤ 1 / 4 := min_le_left _ _
    nlinarith
  have hM_bound : M * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((Ψ n).size : ℝ) := by
    have h1 : (2 * (M + 1)) * ((n : ℝ) * Real.log (n : ℝ)) ≤
        (g / 8) * ((n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hg_div8 hL_pos.le
    nlinarith
  rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) * Real.log (n : ℝ)
      = ε * (M * ((n : ℝ) * Real.log (n : ℝ))) := by
          dsimp [M]; field_simp
    _ ≤ ε * ((Ψ n).size : ℝ) := mul_le_mul_of_nonneg_left hM_bound hε.le

/-- Restatement of Corollary 10 as **Theorem 3** (`lipics-itcs-2026-115`). -/
theorem theorem_3
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hcard : (fun n : ℕ => ((circuitSyntacticDegrees (Ψ n)).card : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) :
    (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ)) :=
  corollary_10 Ψ hpal hcard

/-- **Corollary 11 / Theorem 4** (`lipics-itcs-2026-115`): any circuit family computing
`Pal_{n, n}(X, Y)` with syntactic degree `o(n log n)` has size `ω(n log n)`. -/
theorem corollary_11
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hdeg : (fun n : ℕ => (circuitSyntacticDegree (Ψ n) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) :
    (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ)) := by
  refine corollary_10 Ψ hpal ?_
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + Nat.ceil (1 / ε) + 2)] with
      n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
      have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _)
      exact hceil.trans hnat
    have hinv_le : 1 / ε ≤ (n : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (1 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _)
      exact hceil.trans hnat
    have : 1 ≤ ε * ((n : ℝ) * Real.log (n : ℝ)) := by
      have h1 : 1 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hinv_le
      nlinarith
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    exact this
  have hsum : (fun n : ℕ => (circuitSyntacticDegree (Ψ n) : ℝ) + 1) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) :=
    hdeg.add hone
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hsum
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have hle : ((circuitSyntacticDegrees (Ψ n)).card : ℝ) ≤
      (circuitSyntacticDegree (Ψ n) : ℝ) + 1 := by
    exact_mod_cast card_circuitSyntacticDegrees_le_succ (Ψ n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Restatement of Corollary 11 as **Theorem 4** (`lipics-itcs-2026-115`). -/
theorem theorem_4
    (Ψ : (n : ℕ) → Circuit (arithSignature K) (n + n) 1)
    (hpal : ∀ᶠ n in atTop, ComputesPalXY (Ψ n) n)
    (hdeg : (fun n : ℕ => (circuitSyntacticDegree (Ψ n) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) :
    (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ)) :=
  corollary_11 Ψ hpal hdeg

end Theorem6AndCorollaries

end Papers.lipics_itcs_2026_115
