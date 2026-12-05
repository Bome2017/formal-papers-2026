module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Cuezva, "Marker endomorphisms for
   complex Hénon maps", arXiv:2609.24449, https://arxiv.org/abs/2609.24449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24449.Marker

/-!
# Permutive Functions and Compound Marker Endomorphisms

This module formalizes the characterization of compound marker endomorphisms in terms of
Hedlund's permutive local rules, together with the shift-factorization and combinatorial
reduction of the generation problem for full-shift automorphisms over a binary alphabet, following
Section 6 of Ivan Cuezva, *Marker endomorphisms for complex Hénon maps* (`arXiv:2609.24449`).

## Main declarations

* `SymbolicDynamics.FullShift.centerWindowIdx`,
  `SymbolicDynamics.FullShift.FInftyLevelSet`,
  `SymbolicDynamics.FullShift.FInftySet`,
  `SymbolicDynamics.FullShift.PInftySet`: centered window coordinate `n : Fin (2 * n + 1)`, the
  sets `F_∞(n)` and `F_∞` of centered two-sided cellular automata `Dynamics.twoSidedCA`, and the
  subset `P_∞` of rules permutive at the center coordinate.
* `SymbolicDynamics.FullShift.twoSidedCA_eq_rightSlidingCode_comp_shift`,
  `SymbolicDynamics.FullShift.twoSidedCA_eq_shift_comp_rightSlidingCode`,
  `SymbolicDynamics.FullShift.continuous_and_twoSidedShift_comm_iff_mem_fInftySet`,
  `SymbolicDynamics.FullShift.mem_fullShiftAut_iff_mem_fInftySet_and_injective`: identification
  between centered two-sided cellular automata and shifted one-sided sliding-block codes, the
  Curtis–Hedlund–Lyndon characterization of `F_∞`, and Hedlund's characterization of
  `FullShiftAut A ℤ` as the injective elements of `F_∞`.
* `SymbolicDynamics.FullShift.markerListLocalRule_isPermutiveAt`,
  `SymbolicDynamics.FullShift.compoundMarkerEndo_mem_pInftySet`,
  `SymbolicDynamics.FullShift.exists_compoundMarkerEndo_of_isPermutiveAt_center`,
  `SymbolicDynamics.FullShift.range_compoundMarkerEndo_eq_pInftySet`,
  `SymbolicDynamics.FullShift.mem_pInftySet_iff_exists_compoundMarkerEndo`: exact identification of
  the set of compound marker endomorphisms with `P_∞`.
* `SymbolicDynamics.FullShift.bijective_emptyHead_compoundMarkerEndo_iff`,
  `SymbolicDynamics.FullShift.bijective_emptyTail_compoundMarkerEndo_iff`: Hedlund binary
  one-sided rigidity characterization showing that nonempty families of one-sided markers `* ωᵢ` or
  `αᵢ *` are bijective if and only if they equal the unconditional flip `*`.
* `SymbolicDynamics.FullShift.exists_compoundMarkerEndo_comp_shift_of_isPermutiveAt`,
  `SymbolicDynamics.FullShift.exists_compoundMarkerAut_mul_shift_zpow_of_isPermutiveAt`,
  `SymbolicDynamics.FullShift.hubbardCombinatorialQuestion_iff_nonPermutive_injective`:
  factorization of rules permutive at an arbitrary window index as a compound marker composed with
  an integer power of the shift, and reduction of `HubbardCombinatorialQuestion` to injective rules
  not permutive in any variable.

## Source correspondence

Corresponds to Section 6 of `main.tex`
(`arXiv:2609.24449`):

* Cellular-automaton classes `F(n)`, `F_∞(n)`, `F_∞`, and `P_∞`: `centerWindowIdx`,
  `FInftyLevelSet`, `FInftySet`, `PInftySet`, `pInftySet_subset_fInftySet`.
* Shift equivalence with Hedlund's sliding-block form and Hedlund's characterization of
  `Aut(Σ₂)`: `twoSidedCA_eq_rightSlidingCode_comp_shift`,
  `twoSidedCA_eq_shift_comp_rightSlidingCode`,
  `continuous_and_twoSidedShift_comm_iff_mem_fInftySet`,
  `mem_fullShiftAut_iff_mem_fInftySet_and_injective`.
* Main theorem: `markerListLocalRule_isPermutiveAt`,
  `compoundMarkerEndo_mem_pInftySet`, `exists_compoundMarkerEndo_of_isPermutiveAt_center`,
  `range_compoundMarkerEndo_eq_pInftySet`, `mem_pInftySet_iff_exists_compoundMarkerEndo`.
* Binary one-sided marker rigidity: `bijective_emptyHead_compoundMarkerEndo_iff`,
  `bijective_emptyTail_compoundMarkerEndo_iff`.
* Non-center permutivity and reduction of the combinatorial generation question:
  `exists_compoundMarkerEndo_comp_shift_of_isPermutiveAt`,
  `exists_compoundMarkerAut_mul_shift_zpow_of_isPermutiveAt`,
  `hubbardCombinatorialQuestion_iff_nonPermutive_injective`,
  `hubbardCombinatorialQuestion_of_no_nonPermutive_injective`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Function Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Centered window index, `F_∞`, and `P_∞` -/

section WindowAndSets

/-- The center coordinate `n` inside the symmetric window `Fin (2 * n + 1)`. -/
def centerWindowIdx (n : ℕ) : Fin (2 * n + 1) :=
  ⟨n, by omega⟩

/-- The underlying natural-number value of `centerWindowIdx n` is `n`. -/
@[simp]
theorem centerWindowIdx_val (n : ℕ) : (centerWindowIdx n).1 = n := rfl

/-- Evaluating `twoSidedWindow n x i` at `centerWindowIdx n` recovers `x i`. -/
theorem twoSidedWindow_centerWindowIdx {A : Type*} (n : ℕ) (x : ℤ → A) (i : ℤ) :
    twoSidedWindow n x i (centerWindowIdx n) = x i := by
  rw [twoSidedWindow_apply, centerWindowIdx_val]
  exact congrArg x (by omega)

/-- The set `F_∞(n)` of radius-`n` centered two-sided cellular automata on `ℤ → A`. -/
def FInftyLevelSet (A : Type*) (n : ℕ) : Set ((ℤ → A) → (ℤ → A)) :=
  Set.range (Dynamics.twoSidedCA n)

/-- Definitional expansion of `FInftyLevelSet`. -/
theorem fInftyLevelSet_def (A : Type*) (n : ℕ) :
    FInftyLevelSet A n = Set.range (Dynamics.twoSidedCA n) := rfl

/-- Membership characterization for `FInftyLevelSet`. -/
@[simp, grind =]
theorem mem_fInftyLevelSet_iff {A : Type*} {n : ℕ} {Φ : (ℤ → A) → (ℤ → A)} :
    Φ ∈ FInftyLevelSet A n ↔ ∃ f : (Fin (2 * n + 1) → A) → A, Dynamics.twoSidedCA n f = Φ :=
  Iff.rfl

/-- The set `F_∞` of all centered two-sided cellular automata `Dynamics.twoSidedCA n f` on
`ℤ → A`. -/
def FInftySet (A : Type*) : Set ((ℤ → A) → (ℤ → A)) :=
  {Φ | ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A), Φ = Dynamics.twoSidedCA n f}

/-- Definitional expansion of `FInftySet`. -/
theorem fInftySet_def (A : Type*) :
    FInftySet A =
      {Φ | ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A), Φ = Dynamics.twoSidedCA n f} := rfl

/-- Membership characterization for `FInftySet`. -/
@[simp, grind =]
theorem mem_fInftySet_iff {A : Type*} {Φ : (ℤ → A) → (ℤ → A)} :
    Φ ∈ FInftySet A ↔ ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A), Φ = Dynamics.twoSidedCA n f :=
  Iff.rfl

/-- `FInftySet A` is the union of `FInftyLevelSet A n` over all radii `n : ℕ`. -/
theorem iUnion_fInftyLevelSet_eq_fInftySet (A : Type*) :
    (⋃ n : ℕ, FInftyLevelSet A n) = FInftySet A := by
  ext Φ
  simp only [mem_iUnion, mem_fInftyLevelSet_iff, mem_fInftySet_iff]
  exact ⟨fun ⟨n, f, hf⟩ ↦ ⟨n, f, hf.symm⟩, fun ⟨n, f, hf⟩ ↦ ⟨n, f, hf.symm⟩⟩

/-- Every centered two-sided cellular automaton belongs to `FInftySet A`. -/
theorem twoSidedCA_mem_fInftySet {A : Type*} (n : ℕ) (f : (Fin (2 * n + 1) → A) → A) :
    Dynamics.twoSidedCA n f ∈ FInftySet A :=
  ⟨n, f, rfl⟩

/-- The set `P_∞` of centered two-sided cellular automata whose local rule is permutive at the
center coordinate `centerWindowIdx n`. -/
def PInftySet (A : Type*) : Set ((ℤ → A) → (ℤ → A)) :=
  {Φ | ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A),
    IsPermutiveAt f (centerWindowIdx n) ∧ Φ = Dynamics.twoSidedCA n f}

/-- Definitional expansion of `PInftySet`. -/
theorem pInftySet_def (A : Type*) :
    PInftySet A =
      {Φ | ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A),
        IsPermutiveAt f (centerWindowIdx n) ∧ Φ = Dynamics.twoSidedCA n f} := rfl

/-- Membership characterization for `PInftySet`. -/
@[simp, grind =]
theorem mem_pInftySet_iff {A : Type*} {Φ : (ℤ → A) → (ℤ → A)} :
    Φ ∈ PInftySet A ↔
      ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A),
        IsPermutiveAt f (centerWindowIdx n) ∧ Φ = Dynamics.twoSidedCA n f :=
  Iff.rfl

/-- Every center-permutive centered two-sided cellular automaton belongs to `PInftySet A`. -/
theorem twoSidedCA_mem_pInftySet {A : Type*} (n : ℕ) (f : (Fin (2 * n + 1) → A) → A)
    (hperm : IsPermutiveAt f (centerWindowIdx n)) :
    Dynamics.twoSidedCA n f ∈ PInftySet A :=
  ⟨n, f, hperm, rfl⟩

/-- Every center-permutive cellular automaton lies in `FInftySet A`. -/
theorem pInftySet_subset_fInftySet (A : Type*) : PInftySet A ⊆ FInftySet A :=
  fun _ ⟨n, f, _, hΦ⟩ ↦ ⟨n, f, hΦ⟩

end WindowAndSets

/-! ### 2. Sliding-block shift bridges and Hedlund characterization of `Aut(Σ_A)` -/

section HedlundBackground

/-- A centered two-sided cellular automaton `Dynamics.twoSidedCA n f` equals the right-looking
sliding-block code `rightSlidingCode (2 * n) f` precomposed with `shift (-(n : ℤ))`. -/
theorem twoSidedCA_eq_rightSlidingCode_comp_shift {A B : Type*} (n : ℕ)
    (f : (Fin (2 * n + 1) → A) → B) (x : ℤ → A) :
    Dynamics.twoSidedCA n f x = rightSlidingCode (2 * n) f (shift (-(n : ℤ)) x) := by
  funext i
  rw [Dynamics.twoSidedCA_apply, rightSlidingCode_apply]
  congr 1
  funext k
  rw [twoSidedWindow_apply, shift_apply]
  exact congrArg x (by omega)

/-- A centered two-sided cellular automaton `Dynamics.twoSidedCA n f` equals `shift (-(n : ℤ))`
postcomposed with `rightSlidingCode (2 * n) f`. -/
theorem twoSidedCA_eq_shift_comp_rightSlidingCode {A B : Type*} (n : ℕ)
    (f : (Fin (2 * n + 1) → A) → B) (x : ℤ → A) :
    Dynamics.twoSidedCA n f x = shift (-(n : ℤ)) (rightSlidingCode (2 * n) f x) := by
  rw [twoSidedCA_eq_rightSlidingCode_comp_shift, rightSlidingCode_shift]

/-- Over a finite discrete alphabet `A`, a map `(ℤ → A) → (ℤ → A)` is continuous and commutes with
`twoSidedShift A` if and only if it belongs to `FInftySet A`. -/
theorem continuous_and_twoSidedShift_comm_iff_mem_fInftySet {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Φ : (ℤ → A) → (ℤ → A)) :
    (Continuous Φ ∧ Semiconj Φ (twoSidedShift A) (twoSidedShift A)) ↔ Φ ∈ FInftySet A :=
  (continuous_and_twoSidedShift_comm_iff_exists_twoSidedCA Φ).trans mem_fInftySet_iff.symm

/-- Over a finite discrete alphabet `A`, a map `Φ : (ℤ → A) → (ℤ → A)` arises from a full-shift
automorphism `φ : FullShiftAut A ℤ` if and only if `Φ ∈ FInftySet A` and `Φ` is injective. -/
theorem mem_fullShiftAut_iff_mem_fInftySet_and_injective {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Φ : (ℤ → A) → (ℤ → A)) :
    (∃ φ : FullShiftAut A ℤ, ⇑φ.1 = Φ) ↔ Φ ∈ FInftySet A ∧ Injective Φ := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨(continuous_and_twoSidedShift_comm_iff_mem_fInftySet ⇑φ.1).mp ⟨φ.1.continuous, ?_⟩,
      φ.1.injective⟩
    exact (commute_twoSidedShift_iff_forall_shift ⇑φ.1).mpr fun g x ↦ φ.map_shift g x
  · rintro ⟨hF, hinj⟩
    obtain ⟨hcont, hsemi⟩ := (continuous_and_twoSidedShift_comm_iff_mem_fInftySet Φ).mpr hF
    have hcomm : ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x) :=
      (commute_twoSidedShift_iff_forall_shift Φ).mp hsemi
    refine ⟨FullShiftAut.ofInjective Φ hcont hcomm hinj, funext fun x ↦ ?_⟩
    exact FullShiftAut.coe_ofInjective Φ hcont hcomm hinj x

end HedlundBackground

/-! ### 3. Compound marker endomorphisms equal `P_∞` -/

section CompoundMarkersEqPInfty

private def markerListMatchesRule {A : Type*} (ms : List (MarkerPair A)) (R : ℕ)
    (w : Fin (2 * R + 1) → A) : Prop :=
  ∃ m ∈ ms, ∃ (_ : m.head.length ≤ R) (_ : m.tail.length ≤ R),
    (∀ i : Fin m.head.length, w ⟨R - m.head.length + i.1, by omega⟩ = m.head[i.1]) ∧
    (∀ j : Fin m.tail.length, w ⟨R + 1 + j.1, by omega⟩ = m.tail[j.1])

private lemma markerListLocalRule_eq_ite {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (R : ℕ) (w : Fin (2 * R + 1) → A) :
    markerListLocalRule hcard ms R w =
      have := Classical.propDecidable (markerListMatchesRule ms R w)
      if markerListMatchesRule ms R w then twoSymbolFlip hcard (w (centerWindowIdx R))
      else w (centerWindowIdx R) := rfl

private lemma markerListMatchesRule_update_center {A : Type*} (ms : List (MarkerPair A)) (R : ℕ)
    (w : Fin (2 * R + 1) → A) (s : A) :
    markerListMatchesRule ms R (Function.update w (centerWindowIdx R) s) ↔
      markerListMatchesRule ms R w := by
  refine exists_congr fun m ↦ and_congr_right fun _ ↦
    exists_congr fun hm_h ↦ exists_congr fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    have hne : (⟨R - m.head.length + i.1, by omega⟩ : Fin (2 * R + 1)) ≠ centerWindowIdx R := by
      intro heq
      simp only [Fin.ext_iff, centerWindowIdx_val] at heq
      have hi : i.1 < m.head.length := i.2
      omega
    rw [Function.update_of_ne hne]
  · refine forall_congr' fun j ↦ ?_
    have hne : (⟨R + 1 + j.1, by omega⟩ : Fin (2 * R + 1)) ≠ centerWindowIdx R := by
      intro heq
      simp only [Fin.ext_iff, centerWindowIdx_val] at heq
      have hj : j.1 < m.tail.length := j.2
      omega
    rw [Function.update_of_ne hne]

/-- The local rule `markerListLocalRule hcard ms R` of a compound marker endomorphism is always
permutive at the center coordinate `centerWindowIdx R`. -/
theorem markerListLocalRule_isPermutiveAt {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (R : ℕ) :
    IsPermutiveAt (markerListLocalRule hcard ms R) (centerWindowIdx R) := by
  classical
  rw [isPermutiveAt_iff]
  intro w
  by_cases hmatch : markerListMatchesRule ms R w
  · have hfun :
        (fun s : A ↦ markerListLocalRule hcard ms R (Function.update w (centerWindowIdx R) s)) =
          twoSymbolFlip hcard := by
      funext s
      rw [markerListLocalRule_eq_ite]
      have hs : markerListMatchesRule ms R (Function.update w (centerWindowIdx R) s) :=
        (markerListMatchesRule_update_center ms R w s).mpr hmatch
      rw [ite_eq_left hs, Function.update_self]
    rw [hfun]
    exact (twoSymbolFlip hcard).bijective
  · have hfun :
        (fun s : A ↦ markerListLocalRule hcard ms R (Function.update w (centerWindowIdx R) s)) =
          id := by
      funext s
      rw [markerListLocalRule_eq_ite]
      have hs : ¬ markerListMatchesRule ms R (Function.update w (centerWindowIdx R) s) := by
        rwa [markerListMatchesRule_update_center]
      rw [ite_eq_right hs, Function.update_self]
      rfl
    rw [hfun]
    exact Function.bijective_id

/-- Every compound marker endomorphism `compoundMarkerEndo hcard ms` belongs to `PInftySet A`. -/
theorem compoundMarkerEndo_mem_pInftySet {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) :
    compoundMarkerEndo hcard ms ∈ PInftySet A := by
  let R := ms.foldr (fun m acc ↦ max acc (max m.head.length m.tail.length)) 0
  exact ⟨R, markerListLocalRule hcard ms R, markerListLocalRule_isPermutiveAt hcard ms R,
    compoundMarkerEndo_eq_twoSidedCA hcard ms⟩

private def markerPairOfWindow {A : Type*} (n : ℕ) (w : Fin (2 * n + 1) → A) : MarkerPair A where
  head := List.ofFn fun i : Fin n ↦ w ⟨i.1, by omega⟩
  tail := List.ofFn fun j : Fin n ↦ w ⟨n + 1 + j.1, by omega⟩

private lemma markerPairOfWindow_head_length {A : Type*} (n : ℕ) (w : Fin (2 * n + 1) → A) :
    (markerPairOfWindow n w).head.length = n := by
  simp [markerPairOfWindow]

private lemma markerPairOfWindow_tail_length {A : Type*} (n : ℕ) (w : Fin (2 * n + 1) → A) :
    (markerPairOfWindow n w).tail.length = n := by
  simp [markerPairOfWindow]

private lemma markerPairOfWindow_matchesAt {A : Type*} (n : ℕ) (x : ℤ → A) (l : ℤ) :
    (markerPairOfWindow n (twoSidedWindow n x l)).MatchesAt x l := by
  rw [MarkerPair.matchesAt_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : i.1 < n :=
      Nat.lt_of_lt_of_eq i.2 (markerPairOfWindow_head_length n (twoSidedWindow n x l))
    have hidx_len :
        x (l - ((markerPairOfWindow n (twoSidedWindow n x l)).head.length : ℤ) + (i.1 : ℤ)) =
          x (l - (n : ℤ) + (i.1 : ℤ)) :=
      congrArg (fun d : ℕ ↦ x (l - (d : ℤ) + (i.1 : ℤ)))
        (markerPairOfWindow_head_length n (twoSidedWindow n x l))
    have hi_eq : (markerPairOfWindow n (twoSidedWindow n x l)).head[i.1] =
        twoSidedWindow n x l ⟨i.1, by omega⟩ := by
      simp [markerPairOfWindow]
    rw [hidx_len, hi_eq, twoSidedWindow_apply]
  · have hj : j.1 < n :=
      Nat.lt_of_lt_of_eq j.2 (markerPairOfWindow_tail_length n (twoSidedWindow n x l))
    have hj_eq : (markerPairOfWindow n (twoSidedWindow n x l)).tail[j.1] =
        twoSidedWindow n x l ⟨n + 1 + j.1, by omega⟩ := by
      simp [markerPairOfWindow]
    rw [hj_eq, twoSidedWindow_apply]
    exact congrArg x (by dsimp only; omega)

private lemma eq_of_markerPairOfWindow_matchesAt {A : Type*} (n : ℕ) (w : Fin (2 * n + 1) → A)
    {x : ℤ → A} {l : ℤ} (hm : (markerPairOfWindow n w).MatchesAt x l)
    {k : Fin (2 * n + 1)} (hk : k ≠ centerWindowIdx n) :
    twoSidedWindow n x l k = w k := by
  rw [MarkerPair.matchesAt_iff] at hm
  have hk_lt : k.1 < 2 * n + 1 := k.2
  have hk_ne : k.1 ≠ n := fun h ↦ hk (Fin.ext h)
  rw [twoSidedWindow_apply]
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hk_head : k.1 < (markerPairOfWindow n w).head.length := by
      rw [markerPairOfWindow_head_length]; exact hlt
    have hi := hm.1 ⟨k.1, hk_head⟩
    have hidx_len :
        x (l - ((markerPairOfWindow n w).head.length : ℤ) + (k.1 : ℤ)) =
          x (l - (n : ℤ) + (k.1 : ℤ)) :=
      congrArg (fun d : ℕ ↦ x (l - (d : ℤ) + (k.1 : ℤ))) (markerPairOfWindow_head_length n w)
    have hi_eq : (markerPairOfWindow n w).head[k.1]'hk_head = w k := by
      simp [markerPairOfWindow]
    exact hidx_len.symm.trans (hi.trans hi_eq)
  · have hlt2 : k.1 - (n + 1) < n := by omega
    have hk_tail : k.1 - (n + 1) < (markerPairOfWindow n w).tail.length := by
      rw [markerPairOfWindow_tail_length]; exact hlt2
    have hj := hm.2 ⟨k.1 - (n + 1), hk_tail⟩
    have hj_eq : (markerPairOfWindow n w).tail[k.1 - (n + 1)]'hk_tail = w k := by
      simp only [markerPairOfWindow, List.getElem_ofFn]
      congr 1
      ext
      dsimp only
      omega
    have hidx : l - (n : ℤ) + (k.1 : ℤ) = l + 1 + ((k.1 - (n + 1) : ℕ) : ℤ) := by omega
    rw [hidx]
    exact hj.trans hj_eq

/-- Every centered two-sided cellular automaton `Dynamics.twoSidedCA n f` whose local rule `f` is
permutive at `centerWindowIdx n` is realized by an explicit compound marker endomorphism collecting
all length-`(n, n)` windows `(α, ω)` where `f` induces the nontrivial permutation
`twoSymbolFlip hcard`. -/
theorem exists_compoundMarkerEndo_of_isPermutiveAt_center {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (n : ℕ) (f : (Fin (2 * n + 1) → A) → A)
    (hperm : IsPermutiveAt f (centerWindowIdx n)) :
    ∃ ms : List (MarkerPair A), compoundMarkerEndo hcard ms = Dynamics.twoSidedCA n f := by
  classical
  let ms : List (MarkerPair A) :=
    ((Finset.univ : Finset (Fin (2 * n + 1) → A)).filter
      (fun w ↦ f w ≠ w (centerWindowIdx n))).toList.map (markerPairOfWindow n)
  refine ⟨ms, funext fun x ↦ funext fun l ↦ ?_⟩
  rw [Dynamics.twoSidedCA_apply]
  by_cases hex : ∃ m ∈ ms, m.MatchesAt x l
  · rw [compoundMarkerEndo_of_exists_matchesAt hcard hex]
    obtain ⟨m, hm_mem, hm_match⟩ := hex
    simp only [ms, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm_mem
    obtain ⟨w, hfw_ne, rfl⟩ := hm_mem
    let w' := twoSidedWindow n x l
    have hupd : Function.update w' (centerWindowIdx n) = Function.update w (centerWindowIdx n) := by
      funext s k
      by_cases hk : k = centerWindowIdx n
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        exact eq_of_markerPairOfWindow_matchesAt n w hm_match hk
    let g : Equiv.Perm A := Equiv.ofBijective _ (hperm w)
    have hg_ne_one : g ≠ 1 := by
      intro h1
      have hval : g (w (centerWindowIdx n)) = w (centerWindowIdx n) := by rw [h1]; rfl
      have hg_app : g (w (centerWindowIdx n)) = f w := by
        change f (Function.update w (centerWindowIdx n) (w (centerWindowIdx n))) = f w
        rw [Function.update_eq_self]
      exact hfw_ne (hg_app.symm.trans hval)
    have hg_flip : g = twoSymbolFlip hcard :=
      (perm_eq_one_or_twoSymbolFlip hcard g).resolve_left hg_ne_one
    have hfw' : f w' = twoSymbolFlip hcard (w' (centerWindowIdx n)) := by
      calc
        f w' = f (Function.update w' (centerWindowIdx n) (w' (centerWindowIdx n))) := by
            rw [Function.update_eq_self]
        _ = f (Function.update w (centerWindowIdx n) (w' (centerWindowIdx n))) := by
            rw [hupd]
        _ = g (w' (centerWindowIdx n)) := rfl
        _ = twoSymbolFlip hcard (w' (centerWindowIdx n)) := by rw [hg_flip]
    have hctr : w' (centerWindowIdx n) = x l := twoSidedWindow_centerWindowIdx n x l
    rw [hfw', hctr]
  · rw [compoundMarkerEndo_of_forall_not_matchesAt hcard (by simpa using hex)]
    let w' := twoSidedWindow n x l
    have hnot_mem : markerPairOfWindow n w' ∉ ms := fun hmem ↦
      hex ⟨markerPairOfWindow n w', hmem, markerPairOfWindow_matchesAt n x l⟩
    have hnot_ne : ¬ (f w' ≠ w' (centerWindowIdx n)) := fun hne ↦ by
      apply hnot_mem
      simp only [ms, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨w', hne, rfl⟩
    have heq : f w' = x l :=
      (not_not.mp hnot_ne).trans (twoSidedWindow_centerWindowIdx n x l)
    exact heq.symm

/-- The set of all compound marker endomorphisms on `ℤ → A` equals `PInftySet A`. -/
theorem range_compoundMarkerEndo_eq_pInftySet {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) :
    Set.range (compoundMarkerEndo hcard) = PInftySet A := by
  ext Φ
  constructor
  · rintro ⟨ms, rfl⟩
    exact compoundMarkerEndo_mem_pInftySet hcard ms
  · rintro ⟨n, f, hperm, rfl⟩
    exact exists_compoundMarkerEndo_of_isPermutiveAt_center hcard n f hperm

/-- A map `Φ : (ℤ → A) → (ℤ → A)` belongs to `PInftySet A` if and only if it is a compound
marker endomorphism `compoundMarkerEndo hcard ms` for some finite marker list `ms`. -/
theorem mem_pInftySet_iff_exists_compoundMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {Φ : (ℤ → A) → (ℤ → A)} :
    Φ ∈ PInftySet A ↔ ∃ ms : List (MarkerPair A), compoundMarkerEndo hcard ms = Φ := by
  rw [← range_compoundMarkerEndo_eq_pInftySet hcard, Set.mem_range]

end CompoundMarkersEqPInfty

/-! ### 4. Rigidity of one-sided compound marker endomorphisms -/

section OneSidedMarkerRigidity

private lemma length_le_foldr_list {A : Type*} {ws : List (List A)} {w : List A} (hw : w ∈ ws) :
    w.length ≤ ws.foldr (fun u acc ↦ max acc u.length) 0 := by
  induction ws with
  | nil => simp at hw
  | cons a rest ih =>
    rcases List.mem_cons.mp hw with rfl | hrest
    · simp only [List.foldr_cons]; omega
    · have := ih hrest; simp only [List.foldr_cons]; omega

/-- Pointwise evaluation of the unconditional single marker endomorphism `*` (`⟨[], []⟩`). -/
theorem singleMarkerEndo_empty_apply {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (c : ℤ → A) (l : ℤ) :
    singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A) c l = twoSymbolFlip hcard (c l) :=
  singleMarkerEndo_of_matchesAt hcard (by simp)

/-- The unconditional single marker endomorphism `*` (`⟨[], []⟩`) is an involution. -/
theorem singleMarkerEndo_empty_involutive {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    Involutive (singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A)) := fun c ↦ funext fun l ↦ by
  rw [singleMarkerEndo_empty_apply, singleMarkerEndo_empty_apply, twoSymbolFlip_twoSymbolFlip]

/-- The unconditional single marker endomorphism `*` (`⟨[], []⟩`) is bijective. -/
theorem singleMarkerEndo_empty_bijective {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    Bijective (singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A)) :=
  (singleMarkerEndo_empty_involutive hcard).bijective

/-- Over a binary discrete alphabet `A`, a compound marker endomorphism generated by a nonempty
list of empty-head markers `* ω₁, ..., * ωₖ` is bijective if and only if it equals the
unconditional flip `*`. -/
theorem bijective_emptyHead_compoundMarkerEndo_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2)
    {ws : List (List A)} (hws : ws ≠ []) :
    Bijective (compoundMarkerEndo hcard (ws.map fun ω ↦ ⟨[], ω⟩)) ↔
      compoundMarkerEndo hcard (ws.map fun ω ↦ ⟨[], ω⟩) = singleMarkerEndo hcard ⟨[], []⟩ := by
  classical
  refine ⟨fun hbij ↦ ?_, fun heq ↦ heq ▸ singleMarkerEndo_empty_bijective hcard⟩
  let ms : List (MarkerPair A) := ws.map fun ω ↦ ⟨[], ω⟩
  let M : ℕ := ws.foldr (fun ω acc ↦ max acc ω.length) 0
  let cond : (Fin (M + 1) → A) → Prop := fun w ↦
    ∃ ω ∈ ws, ∃ (_ : ω.length ≤ M), ∀ j : Fin ω.length, w ⟨1 + j.1, by omega⟩ = ω[j.1]
  let f : (Fin (M + 1) → A) → A := fun w ↦
    have := Classical.propDecidable (cond w)
    if cond w then twoSymbolFlip hcard (w 0) else w 0
  have hcode : rightSlidingCode M f = compoundMarkerEndo hcard ms := by
    funext c l
    rw [rightSlidingCode_apply, compoundMarkerEndo_apply]
    have hiff : cond (fun k : Fin (M + 1) ↦ c (l + (k.1 : ℤ))) ↔
        ∃ m ∈ ms, m.MatchesAt c l := by
      constructor
      · rintro ⟨ω, hω, _, hj⟩
        refine ⟨⟨[], ω⟩, List.mem_map.mpr ⟨ω, hω, rfl⟩,
          MarkerPair.matchesAt_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩⟩
        have hj' := hj j
        have hidx : l + ((1 + j.1 : ℕ) : ℤ) = l + 1 + (j.1 : ℤ) := by omega
        simpa only [hidx] using hj'
      · rintro ⟨m, hm, hmatch⟩
        obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hm
        rw [MarkerPair.matchesAt_iff] at hmatch
        refine ⟨ω, hω, length_le_foldr_list hω, fun j ↦ ?_⟩
        have hidx : l + ((1 + j.1 : ℕ) : ℤ) = l + 1 + (j.1 : ℤ) := by omega
        simpa only [hidx] using hmatch.2 j
    dsimp only [f]
    by_cases h1 : cond (fun k : Fin (M + 1) ↦ c (l + (k.1 : ℤ)))
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      exact congrArg (twoSymbolFlip hcard) (congrArg c (by simp))
    · rw [ite_eq_right h1, ite_eq_right (fun hm ↦ h1 (hiff.mpr hm))]
      exact congrArg c (by simp)
  have hperm : IsPermutiveAt f 0 := by
    rw [isPermutiveAt_iff]
    intro w
    have hcond : ∀ s : A, cond (Function.update w 0 s) ↔ cond w := fun s ↦ by
      refine exists_congr fun ω ↦ and_congr_right fun _ ↦
        exists_congr fun _ ↦ forall_congr' fun j ↦ ?_
      have hne : (⟨1 + j.1, by omega⟩ : Fin (M + 1)) ≠ 0 :=
        Fin.ne_of_val_ne (by simp)
      rw [Function.update_of_ne hne]
    by_cases hw : cond w
    · have hfun : (fun s : A ↦ f (Function.update w 0 s)) = twoSymbolFlip hcard := by
        funext s
        dsimp only [f]
        rw [ite_eq_left ((hcond s).mpr hw), Function.update_self]
      rw [hfun]
      exact (twoSymbolFlip hcard).bijective
    · have hfun : (fun s : A ↦ f (Function.update w 0 s)) = id := by
        funext s
        dsimp only [f]
        rw [ite_eq_right (fun h ↦ hw ((hcond s).mp h)), Function.update_self]
        rfl
      rw [hfun]
      exact Function.bijective_id
  have hinj : Injective (rightSlidingCode M f) := by
    rw [hcode]
    exact hbij.1
  obtain ⟨g, hg⟩ := rightSlidingCode_eq_oneBlock_of_injective_of_card_eq_two hcard M f hperm hinj
  have hg_flip : (g : Equiv.Perm A) = twoSymbolFlip hcard := by
    refine (perm_eq_one_or_twoSymbolFlip hcard g).resolve_left fun h1 ↦ ?_
    obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil ws hws
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    let w : Fin (M + 1) → A := fun k ↦
      if hk : 1 ≤ k.1 ∧ k.1 - 1 < ω.length then ω[k.1 - 1]'hk.2 else a₀
    have hw0 : w 0 = a₀ := by simp [w]
    have hω_le : ω.length ≤ M := length_le_foldr_list hω
    have hw_cond : cond w := ⟨ω, hω, hω_le, fun j ↦ by
      have hj_lt : j.1 < ω.length := j.2
      have hk : 1 ≤ 1 + j.1 ∧ 1 + j.1 - 1 < ω.length := ⟨by omega, by omega⟩
      dsimp only [w]
      rw [dite_eq_left hk]
      refine Option.some.inj ?_
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
      congr 1
      omega⟩
    have hfw : f w = twoSymbolFlip hcard a₀ := by
      dsimp only [f]
      rw [ite_eq_left hw_cond, hw0]
    have hgw : f w = a₀ := by
      rw [hg w, hw0]
      exact congrArg (fun p : Equiv.Perm A ↦ p a₀) h1
    exact twoSymbolFlip_ne hcard a₀ (hfw.symm.trans hgw)
  funext c l
  have hlhs : compoundMarkerEndo hcard ms c l = f (fun k ↦ c (l + (k.1 : ℤ))) := by
    rw [← hcode, rightSlidingCode_apply]
  rw [hlhs, hg (fun k ↦ c (l + (k.1 : ℤ))), singleMarkerEndo_empty_apply, hg_flip]
  exact congrArg (twoSymbolFlip hcard) (congrArg c (by simp))

/-- Over a binary discrete alphabet `A`, a compound marker endomorphism generated by a nonempty
list of empty-tail markers `α₁ *, ..., αₖ *` is bijective if and only if it equals the
unconditional flip `*`. -/
theorem bijective_emptyTail_compoundMarkerEndo_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2)
    {ws : List (List A)} (hws : ws ≠ []) :
    Bijective (compoundMarkerEndo hcard (ws.map fun α ↦ ⟨α, []⟩)) ↔
      compoundMarkerEndo hcard (ws.map fun α ↦ ⟨α, []⟩) = singleMarkerEndo hcard ⟨[], []⟩ := by
  classical
  refine ⟨fun hbij ↦ ?_, fun heq ↦ heq ▸ singleMarkerEndo_empty_bijective hcard⟩
  let ms : List (MarkerPair A) := ws.map fun α ↦ ⟨α, []⟩
  let M : ℕ := ws.foldr (fun α acc ↦ max acc α.length) 0
  let cond : (Fin (M + 1) → A) → Prop := fun w ↦
    ∃ α ∈ ws, ∃ (_ : α.length ≤ M),
      ∀ i : Fin α.length, w ⟨M - α.length + i.1, by omega⟩ = α[i.1]
  let f : (Fin (M + 1) → A) → A := fun w ↦
    have := Classical.propDecidable (cond w)
    if cond w then twoSymbolFlip hcard (w (Fin.last M)) else w (Fin.last M)
  have hcode : leftSlidingCode M f = compoundMarkerEndo hcard ms := by
    funext c l
    rw [leftSlidingCode_apply, compoundMarkerEndo_apply]
    have hiff : cond (fun k : Fin (M + 1) ↦ c (l - (M : ℤ) + (k.1 : ℤ))) ↔
        ∃ m ∈ ms, m.MatchesAt c l := by
      constructor
      · rintro ⟨α, hα, hα_le, hi⟩
        refine ⟨⟨α, []⟩, List.mem_map.mpr ⟨α, hα, rfl⟩,
          MarkerPair.matchesAt_iff.mpr ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩⟩
        have hi' := hi i
        have hidx : l - (M : ℤ) + ((M - α.length + i.1 : ℕ) : ℤ) =
            l - (α.length : ℤ) + (i.1 : ℤ) := by omega
        simpa only [hidx] using hi'
      · rintro ⟨m, hm, hmatch⟩
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hm
        rw [MarkerPair.matchesAt_iff] at hmatch
        have hα_le : α.length ≤ M := length_le_foldr_list hα
        refine ⟨α, hα, hα_le, fun i ↦ ?_⟩
        have hidx : l - (M : ℤ) + ((M - α.length + i.1 : ℕ) : ℤ) =
            l - (α.length : ℤ) + (i.1 : ℤ) := by omega
        simpa only [hidx] using hmatch.1 i
    dsimp only [f]
    by_cases h1 : cond (fun k : Fin (M + 1) ↦ c (l - (M : ℤ) + (k.1 : ℤ)))
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      exact congrArg (twoSymbolFlip hcard) (congrArg c (by simp))
    · rw [ite_eq_right h1, ite_eq_right (fun hm ↦ h1 (hiff.mpr hm))]
      exact congrArg c (by simp)
  have hperm : IsPermutiveAt f (Fin.last M) := by
    rw [isPermutiveAt_iff]
    intro w
    have hcond : ∀ s : A, cond (Function.update w (Fin.last M) s) ↔ cond w := fun s ↦ by
      refine exists_congr fun α ↦ and_congr_right fun _ ↦
        exists_congr fun _ ↦ forall_congr' fun i ↦ ?_
      have hne : (⟨M - α.length + i.1, by omega⟩ : Fin (M + 1)) ≠ Fin.last M := by
        have hi_lt : i.1 < α.length := i.2
        exact Fin.ne_of_val_ne (by simp; omega)
      rw [Function.update_of_ne hne]
    by_cases hw : cond w
    · have hfun : (fun s : A ↦ f (Function.update w (Fin.last M) s)) = twoSymbolFlip hcard := by
        funext s
        dsimp only [f]
        rw [ite_eq_left ((hcond s).mpr hw), Function.update_self]
      rw [hfun]
      exact (twoSymbolFlip hcard).bijective
    · have hfun : (fun s : A ↦ f (Function.update w (Fin.last M) s)) = id := by
        funext s
        dsimp only [f]
        rw [ite_eq_right (fun h ↦ hw ((hcond s).mp h)), Function.update_self]
        rfl
      rw [hfun]
      exact Function.bijective_id
  have hinj : Injective (leftSlidingCode M f) := by
    rw [hcode]
    exact hbij.1
  obtain ⟨g, hg⟩ := leftSlidingCode_eq_oneBlock_of_injective_of_card_eq_two hcard M f hperm hinj
  have hg_flip : (g : Equiv.Perm A) = twoSymbolFlip hcard := by
    refine (perm_eq_one_or_twoSymbolFlip hcard g).resolve_left fun h1 ↦ ?_
    obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil ws hws
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    have hα_le : α.length ≤ M := length_le_foldr_list hα
    let w : Fin (M + 1) → A := fun k ↦
      if hk : M - α.length ≤ k.1 ∧ k.1 < M then α[k.1 - (M - α.length)]'(by omega) else a₀
    have hwlast : w (Fin.last M) = a₀ := by
      simp [w]
    have hw_cond : cond w := ⟨α, hα, hα_le, fun i ↦ by
      have hi_lt : i.1 < α.length := i.2
      have hk : M - α.length ≤ M - α.length + i.1 ∧ M - α.length + i.1 < M :=
        ⟨by omega, by omega⟩
      dsimp only [w]
      rw [dite_eq_left hk]
      refine Option.some.inj ?_
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
      congr 1
      omega⟩
    have hfw : f w = twoSymbolFlip hcard a₀ := by
      dsimp only [f]
      rw [ite_eq_left hw_cond, hwlast]
    have hgw : f w = a₀ := by
      rw [hg w, hwlast]
      exact congrArg (fun p : Equiv.Perm A ↦ p a₀) h1
    exact twoSymbolFlip_ne hcard a₀ (hfw.symm.trans hgw)
  funext c l
  have hlhs : compoundMarkerEndo hcard ms c l = f (fun k ↦ c (l - (M : ℤ) + (k.1 : ℤ))) := by
    rw [← hcode, leftSlidingCode_apply]
  rw [hlhs, hg (fun k ↦ c (l - (M : ℤ) + (k.1 : ℤ))), singleMarkerEndo_empty_apply, hg_flip]
  exact congrArg (twoSymbolFlip hcard) (congrArg c (by simp))

end OneSidedMarkerRigidity

/-! ### 5. Non-center permutivity factorization and reduction of Question 2.6 -/

section NonCenterPermutivityAndReduction

/-- Acting on `ℤ → A` by an integer power `d` of `FullShiftAut.twoSidedShiftAut A` agrees with
`shift d`. -/
theorem coe_twoSidedShiftAut_zpow_apply {A : Type*} [TopologicalSpace A] (d : ℤ) (x : ℤ → A) :
    ((FullShiftAut.twoSidedShiftAut A ^ d).1) x = shift d x := by
  have hbase : (FullShiftAut.twoSidedShiftAut A).1 = twoSidedShift A :=
    Homeomorph.ext (FullShiftAut.coe_twoSidedShiftAut A)
  have hzpow : (FullShiftAut.twoSidedShiftAut A ^ d).1 = twoSidedShift A ^ d := by
    rw [Subgroup.coe_zpow, hbase]
  rw [hzpow, twoSidedShift_zpow_eq_shift]

/-- Any centered two-sided cellular automaton `Dynamics.twoSidedCA n f` permutive at an arbitrary
window index `idx : Fin (2 * n + 1)` factors as `compoundMarkerEndo hcard ms ∘ shift d` (and as
`shift d ∘ compoundMarkerEndo hcard ms`) for `d = (idx.1 : ℤ) - (n : ℤ)`. -/
theorem exists_compoundMarkerEndo_comp_shift_of_isPermutiveAt {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (n : ℕ) (f : (Fin (2 * n + 1) → A) → A)
    (idx : Fin (2 * n + 1)) (hperm : IsPermutiveAt f idx) :
    ∃ ms : List (MarkerPair A),
      Dynamics.twoSidedCA n f =
        compoundMarkerEndo hcard ms ∘ shift ((idx.1 : ℤ) - (n : ℤ)) ∧
      Dynamics.twoSidedCA n f =
        shift ((idx.1 : ℤ) - (n : ℤ)) ∘ compoundMarkerEndo hcard ms := by
  let R : ℕ := 2 * n
  let f' : (Fin (2 * R + 1) → A) → A := fun w ↦
    f fun k ↦ w ⟨R - idx.1 + k.1, by omega⟩
  have hperm' : IsPermutiveAt f' (centerWindowIdx R) := by
    rw [isPermutiveAt_iff]
    intro w
    let w₀ : Fin (2 * n + 1) → A := fun k ↦ w ⟨R - idx.1 + k.1, by omega⟩
    have hfun : (fun s : A ↦ f' (Function.update w (centerWindowIdx R) s)) =
        fun s : A ↦ f (Function.update w₀ idx s) := by
      funext s
      dsimp only [f']
      congr 1
      funext k
      by_cases hk : k = idx
      · subst hk
        have hidx_lt : k.1 < 2 * n + 1 := k.2
        have hidx : (⟨R - k.1 + k.1, by omega⟩ : Fin (2 * R + 1)) = centerWindowIdx R := by
          ext; rw [centerWindowIdx_val]; dsimp only; omega
        rw [hidx, Function.update_self, Function.update_self]
      · have hk_lt : k.1 < 2 * n + 1 := k.2
        have hidx_lt : idx.1 < 2 * n + 1 := idx.2
        have hkne : k.1 ≠ idx.1 := fun h ↦ hk (Fin.ext h)
        have hidx : (⟨R - idx.1 + k.1, by omega⟩ : Fin (2 * R + 1)) ≠ centerWindowIdx R := by
          intro heq
          simp only [Fin.ext_iff, centerWindowIdx_val] at heq
          omega
        rw [Function.update_of_ne hidx, Function.update_of_ne hk]
    rw [hfun]
    exact hperm w₀
  obtain ⟨ms, hms⟩ := exists_compoundMarkerEndo_of_isPermutiveAt_center hcard R f' hperm'
  refine ⟨ms, funext fun x ↦ funext fun l ↦ ?_, funext fun x ↦ funext fun l ↦ ?_⟩
  · have hstep := congrFun (congrFun hms (shift ((idx.1 : ℤ) - (n : ℤ)) x)) l
    rw [Function.comp_apply, hstep, Dynamics.twoSidedCA_apply, Dynamics.twoSidedCA_apply]
    dsimp only [f']
    congr 1
    funext k
    simp only [twoSidedWindow_apply, shift_apply]
    have hidx_lt : idx.1 < 2 * n + 1 := idx.2
    exact congrArg x (by omega)
  · have hstep := congrFun (congrFun hms (shift ((idx.1 : ℤ) - (n : ℤ)) x)) l
    rw [Function.comp_apply, ← compoundMarkerEndo_shift, hstep, Dynamics.twoSidedCA_apply,
      Dynamics.twoSidedCA_apply]
    dsimp only [f']
    congr 1
    funext k
    simp only [twoSidedWindow_apply, shift_apply]
    have hidx_lt : idx.1 < 2 * n + 1 := idx.2
    exact congrArg x (by omega)

/-- If `Dynamics.twoSidedCA n f` is injective and `f` is permutive at some window index
`idx : Fin (2 * n + 1)`, then its induced full-shift automorphism factors as
`φ * (FullShiftAut.twoSidedShiftAut A ^ ((idx.1 : ℤ) - (n : ℤ)))` for some compound marker
automorphism `φ ∈ compoundMarkerAutSet hcard`. -/
theorem exists_compoundMarkerAut_mul_shift_zpow_of_isPermutiveAt {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2)
    (n : ℕ) (f : (Fin (2 * n + 1) → A) → A) (idx : Fin (2 * n + 1))
    (hperm : IsPermutiveAt f idx) (hinj : Injective (Dynamics.twoSidedCA n f)) :
    ∃ φ ∈ compoundMarkerAutSet hcard,
      FullShiftAut.ofInjective (Dynamics.twoSidedCA n f) (continuous_twoSidedCA n f)
        (twoSidedCA_shift n f) hinj =
        φ * (FullShiftAut.twoSidedShiftAut A ^ ((idx.1 : ℤ) - (n : ℤ))) := by
  let d : ℤ := (idx.1 : ℤ) - (n : ℤ)
  obtain ⟨ms, hcomp, _⟩ := exists_compoundMarkerEndo_comp_shift_of_isPermutiveAt hcard n f idx hperm
  have hinj_ms : Injective (compoundMarkerEndo hcard ms) := by
    intro y₁ y₂ hy
    have hshift_eq : Dynamics.twoSidedCA n f (shift (-d) y₁) =
        Dynamics.twoSidedCA n f (shift (-d) y₂) := by
      rw [hcomp]
      change compoundMarkerEndo hcard ms (shift d (shift (-d) y₁)) =
        compoundMarkerEndo hcard ms (shift d (shift (-d) y₂))
      simp only [← shift_add, neg_add_cancel, shift_zero, hy]
    have hy_shift : shift (-d) y₁ = shift (-d) y₂ := hinj hshift_eq
    have hy_back := congrArg (shift d) hy_shift
    simpa only [← shift_add, neg_add_cancel, shift_zero] using hy_back
  let φ : FullShiftAut A ℤ :=
    FullShiftAut.ofInjective (compoundMarkerEndo hcard ms)
      (continuous_compoundMarkerEndo hcard ms) (compoundMarkerEndo_shift hcard ms) hinj_ms
  have hφ_mem : φ ∈ compoundMarkerAutSet hcard := by
    rw [mem_compoundMarkerAutSet_iff, isCompoundMarkerAut_iff]
    refine ⟨ms, funext fun x ↦ ?_⟩
    exact FullShiftAut.coe_ofInjective (compoundMarkerEndo hcard ms)
      (continuous_compoundMarkerEndo hcard ms) (compoundMarkerEndo_shift hcard ms) hinj_ms x
  refine ⟨φ, hφ_mem, FullShiftAut.ext fun x ↦ ?_⟩
  rw [FullShiftAut.coe_ofInjective, FullShiftAut.mul_apply, coe_twoSidedShiftAut_zpow_apply,
    FullShiftAut.coe_ofInjective, hcomp, Function.comp_apply]

/-- `HubbardCombinatorialQuestion hcard` holds if and only if every injective centered two-sided
cellular automaton `Dynamics.twoSidedCA n f` whose local rule `f` is permutive in **none** of its
variables lies in the subgroup generated by `compoundMarkerAutSet hcard` and
`FullShiftAut.twoSidedShiftAut A`. -/
theorem hubbardCombinatorialQuestion_iff_nonPermutive_injective {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2) :
    HubbardCombinatorialQuestion hcard ↔
      ∀ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A),
        (∀ idx : Fin (2 * n + 1), ¬ IsPermutiveAt f idx) →
        (hinj : Injective (Dynamics.twoSidedCA n f)) →
        FullShiftAut.ofInjective (Dynamics.twoSidedCA n f) (continuous_twoSidedCA n f)
          (twoSidedCA_shift n f) hinj ∈
            Subgroup.closure (compoundMarkerAutSet hcard ∪ {FullShiftAut.twoSidedShiftAut A}) := by
  constructor
  · intro hq n f _ hinj
    rw [hubbardCombinatorialQuestion_iff] at hq
    rw [hq]
    exact Subgroup.mem_top _
  · intro hrhs
    rw [hubbardCombinatorialQuestion_iff, Subgroup.eq_top_iff']
    intro ψ
    obtain ⟨hF, hinj_ψ⟩ :=
      (mem_fullShiftAut_iff_mem_fInftySet_and_injective ⇑ψ.1).mp ⟨ψ, rfl⟩
    obtain ⟨n, f, hΦ⟩ := mem_fInftySet_iff.mp hF
    have hinj : Injective (Dynamics.twoSidedCA n f) := by
      rwa [← hΦ]
    have hψ_eq : ψ = FullShiftAut.ofInjective (Dynamics.twoSidedCA n f)
        (continuous_twoSidedCA n f) (twoSidedCA_shift n f) hinj := by
      refine FullShiftAut.ext fun x ↦ ?_
      rw [FullShiftAut.coe_ofInjective]
      exact congrFun hΦ x
    rw [hψ_eq]
    by_cases hex : ∃ idx : Fin (2 * n + 1), IsPermutiveAt f idx
    · obtain ⟨idx, hperm⟩ := hex
      obtain ⟨φ, hφ_mem, hfac⟩ :=
        exists_compoundMarkerAut_mul_shift_zpow_of_isPermutiveAt hcard n f idx hperm hinj
      rw [hfac]
      refine Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl hφ_mem)) ?_
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr rfl)) _
    · push Not at hex
      exact hrhs n f hex hinj

/-- In particular, if no injective centered two-sided cellular automaton `Dynamics.twoSidedCA n f`
is non-permutive in all of its variables, then `HubbardCombinatorialQuestion hcard` holds. -/
theorem hubbardCombinatorialQuestion_of_no_nonPermutive_injective {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2)
    (hnone : ¬ ∃ (n : ℕ) (f : (Fin (2 * n + 1) → A) → A),
      (∀ idx : Fin (2 * n + 1), ¬ IsPermutiveAt f idx) ∧ Injective (Dynamics.twoSidedCA n f)) :
    HubbardCombinatorialQuestion hcard := by
  rw [hubbardCombinatorialQuestion_iff_nonPermutive_injective]
  intro n f hnp hinj
  exact (hnone ⟨n, f, hnp, hinj⟩).elim

end NonCenterPermutivityAndReduction

end SymbolicDynamics.FullShift
