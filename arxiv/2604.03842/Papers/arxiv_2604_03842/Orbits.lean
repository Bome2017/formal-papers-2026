module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Spectral Theory of the
   Toroidal 3D Queen Graph", arXiv:2604.03842, https://arxiv.org/abs/2604.03842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03842.Graph
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hyperplane Pair Orbits and Prototype Lines

This module formalizes the signed coordinate permutation orbit classification of orthogonal
hyperplane pairs and the 25 prototype frequency lines for the toroidal 3D queen graph $G_n$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_03842.prototypeVec1` .. `prototypeVec4`: prototype vectors
  $(1, 0, 0)$, $(1, 1, 0)$, $(1, 1, 1)$, $(1, 1, 2)$.
* `Papers.arxiv_2604_03842.orbitLines`, `axisLines`, `faceDiagLines`, `spaceDiagLines`,
  `skewLines`, `prototypeLines`: $B_3$-orbit families of cyclic submodules in
  $(\mathbb{Z}/n\mathbb{Z})^3$.
* `Papers.arxiv_2604_03842.tablePairReps`, `tablePairReps_solution`,
  `nonOppositeCubePairs_orbit_partition`, `queenDirectionPairs_signed_orbit_partition`: 14
  hyperplane-pair orbit representatives, congruence solutions, and signed-permutation partitions.
* `Papers.arxiv_2604_03842.prototypes_mem`, `prototypes_lines`,
  `prototypes_n1_counterexample`: characterization of nonzero frequencies with $\mu(a) \ge 2$ via
  the 25 prototype lines, exact $\mu$-values per family, and boundary collapse at $n = 1$.

## Source correspondence

* Section 4 (`sec:orbits`): `tablePairReps`, `tablePairReps_solution`, `prototypes_mem`,
  `prototypes_lines`, `queenMu_of_mem_axisLines`, `queenMu_of_mem_faceDiagLines`,
  `queenMu_of_mem_spaceDiagLines`, `queenMu_of_mem_skewLines`, `prototypes_n1_counterexample`.

## Formalization Notes

Two minor discrepancies in `lem:prototypes` are documented in `README.md#formalization-notes`:
the 25-line claim requires $5 \le n$ (`prototypes_n1_counterexample`; `prototypes_mem` holds for
all odd $n \ge 1$), and simultaneous signed permutations partition the 312 non-opposite cube
pairs into 14 orbits (`nonOppositeCubePairs_orbit_partition`) while independent sign changes
collapse the 78 pairs of `queenDirections` into 9 (`queenDirectionPairs_signed_orbit_partition`).
-/

@[expose] public section

namespace Papers.arxiv_2604_03842

/-- Classical decidable membership on submodules of `(ZMod n) ^ 3`. -/
noncomputable scoped instance instDecidablePredMemSubmodule (n : ℕ)
    (L : Submodule (ZMod n) (Fin 3 → ZMod n)) : DecidablePred (· ∈ L) :=
  Classical.decPred _

/-! ### Prototype Vectors and Orbit Line Families -/

/-- First prototype direction vector `(1, 0, 0)` generating the 3 coordinate axis lines. -/
def prototypeVec1 : Fin 3 → ℤ := ![1, 0, 0]
/-- Definitional unfolding of `prototypeVec1`. -/
theorem prototypeVec1_def : prototypeVec1 = ![1, 0, 0] := rfl

/-- Second prototype direction vector `(1, 1, 0)` generating the 6 face-diagonal lines. -/
def prototypeVec2 : Fin 3 → ℤ := ![1, 1, 0]
/-- Definitional unfolding of `prototypeVec2`. -/
theorem prototypeVec2_def : prototypeVec2 = ![1, 1, 0] := rfl

/-- Third prototype direction vector `(1, 1, 1)` generating the 4 space-diagonal lines. -/
def prototypeVec3 : Fin 3 → ℤ := ![1, 1, 1]
/-- Definitional unfolding of `prototypeVec3`. -/
theorem prototypeVec3_def : prototypeVec3 = ![1, 1, 1] := rfl

/-- Fourth prototype direction vector `(1, 1, 2)` generating the 12 skew lines. -/
def prototypeVec4 : Fin 3 → ℤ := ![1, 1, 2]
/-- Definitional unfolding of `prototypeVec4`. -/
theorem prototypeVec4_def : prototypeVec4 = ![1, 1, 2] := rfl

/-- Cyclic submodules in `(ZMod n) ^ 3` obtained from the signed permutation orbit of `v`. -/
noncomputable def orbitLines (n : ℕ) (v : Fin 3 → ℤ) :
    Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) := by
  classical exact (Finset.univ : Finset SignedPerm3).image fun g ↦
    Submodule.span (ZMod n) {castVec n (signedPermAct ℤ g v)}
/-- Definitional unfolding of `orbitLines`. -/
theorem orbitLines_def (n : ℕ) (v : Fin 3 → ℤ) :
    orbitLines n v = by
      classical exact (Finset.univ : Finset SignedPerm3).image fun g ↦
        Submodule.span (ZMod n) {castVec n (signedPermAct ℤ g v)} := rfl
/-- Membership characterization for `orbitLines`. -/
@[simp, grind =]
theorem mem_orbitLines (n : ℕ) (v : Fin 3 → ℤ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ orbitLines n v ↔
      ∃ g : SignedPerm3, Submodule.span (ZMod n) {castVec n (signedPermAct ℤ g v)} = L := by
  classical rw [orbitLines_def]; simp

/-- The coordinate axis lines generated by the signed permutation orbit of `(1, 0, 0)`. -/
noncomputable def axisLines (n : ℕ) : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) :=
  orbitLines n ![1, 0, 0]
/-- Definitional unfolding of `axisLines`. -/
theorem axisLines_def (n : ℕ) : axisLines n = orbitLines n ![1, 0, 0] := rfl
/-- Membership characterization for `axisLines`. -/
@[simp, grind =]
theorem mem_axisLines (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ axisLines n ↔ L ∈ orbitLines n ![1, 0, 0] := Iff.rfl

/-- The face-diagonal lines generated by the signed permutation orbit of `(1, 1, 0)`. -/
noncomputable def faceDiagLines (n : ℕ) : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) :=
  orbitLines n ![1, 1, 0]
/-- Definitional unfolding of `faceDiagLines`. -/
theorem faceDiagLines_def (n : ℕ) : faceDiagLines n = orbitLines n ![1, 1, 0] := rfl
/-- Membership characterization for `faceDiagLines`. -/
@[simp, grind =]
theorem mem_faceDiagLines (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ faceDiagLines n ↔ L ∈ orbitLines n ![1, 1, 0] := Iff.rfl

/-- The space-diagonal lines generated by the signed permutation orbit of `(1, 1, 1)`. -/
noncomputable def spaceDiagLines (n : ℕ) : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) :=
  orbitLines n ![1, 1, 1]
/-- Definitional unfolding of `spaceDiagLines`. -/
theorem spaceDiagLines_def (n : ℕ) : spaceDiagLines n = orbitLines n ![1, 1, 1] := rfl
/-- Membership characterization for `spaceDiagLines`. -/
@[simp, grind =]
theorem mem_spaceDiagLines (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ spaceDiagLines n ↔ L ∈ orbitLines n ![1, 1, 1] := Iff.rfl

/-- The skew lines generated by the signed permutation orbit of `(1, 1, 2)`. -/
noncomputable def skewLines (n : ℕ) : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) :=
  orbitLines n ![1, 1, 2]
/-- Definitional unfolding of `skewLines`. -/
theorem skewLines_def (n : ℕ) : skewLines n = orbitLines n ![1, 1, 2] := rfl
/-- Membership characterization for `skewLines`. -/
@[simp, grind =]
theorem mem_skewLines (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ skewLines n ↔ L ∈ orbitLines n ![1, 1, 2] := Iff.rfl

/-- The union of the four prototype line families in `(ZMod n) ^ 3`. -/
noncomputable def prototypeLines (n : ℕ) : Finset (Submodule (ZMod n) (Fin 3 → ZMod n)) := by
  classical exact axisLines n ∪ faceDiagLines n ∪ spaceDiagLines n ∪ skewLines n
/-- Definitional unfolding of `prototypeLines`. -/
theorem prototypeLines_def (n : ℕ) :
    prototypeLines n = by
      classical exact axisLines n ∪ faceDiagLines n ∪ spaceDiagLines n ∪ skewLines n := rfl
/-- Membership characterization for `prototypeLines`. -/
@[simp, grind =]
theorem mem_prototypeLines (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ prototypeLines n ↔
      L ∈ axisLines n ∨ L ∈ faceDiagLines n ∨ L ∈ spaceDiagLines n ∨ L ∈ skewLines n := by
  classical rw [prototypeLines_def]; simp

/-! ### Signed Permutation Action Helpers and Fast Evaluators -/

private abbrev Vec3 := ℤ × ℤ × ℤ
private abbrev FastPerm := (Fin 3 × Fin 3 × Fin 3) × (ℤ × ℤ × ℤ)
private def toVec3 (u : Fin 3 → ℤ) : Vec3 := (u 0, u 1, u 2)
private lemma toVec3_inj : Function.Injective toVec3 := by
  intro u v huv; ext i
  fin_cases i <;> [exact congrArg Prod.fst huv; exact congrArg (fun x ↦ x.2.1) huv;
    exact congrArg (fun x ↦ x.2.2) huv]
private def get3 (v : Vec3) : Fin 3 → ℤ | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2
private lemma get3_toVec3 (u : Fin 3 → ℤ) (i : Fin 3) : get3 (toVec3 u) i = u i := by
  fin_cases i <;> rfl
private def fastAct (fp : FastPerm) (v : Vec3) : Vec3 :=
  (fp.2.1 * get3 v fp.1.1, fp.2.2.1 * get3 v fp.1.2.1, fp.2.2.2 * get3 v fp.1.2.2)
private def negVec3 (v : Vec3) : Vec3 := (-v.1, -v.2.1, -v.2.2)
private def signedPermId : SignedPerm3 := (1, fun _ ↦ 1)
private def signedPermNegId : SignedPerm3 := (1, fun _ ↦ -1)
private def signedPermInv (g : SignedPerm3) : SignedPerm3 := (g.1.symm, fun i ↦ g.2 (g.1.symm i))
private def signedPermComp (g h : SignedPerm3) : SignedPerm3 :=
  (h.1 * g.1, fun i ↦ g.2 i * h.2 (g.1 i))
private lemma signedPermAct_id (R : Type*) [CommRing R] (v : Fin 3 → R) :
    signedPermAct R signedPermId v = v := by ext i; simp [signedPermAct_apply, signedPermId]
private lemma signedPermAct_negId (R : Type*) [CommRing R] (v : Fin 3 → R) :
    signedPermAct R signedPermNegId v = -v := by ext i; simp [signedPermAct_apply, signedPermNegId]
private lemma signedPermAct_inv (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R) :
    signedPermAct R (signedPermInv g) (signedPermAct R g v) = v := by
  ext i; simp only [signedPermAct_apply, signedPermInv, Equiv.apply_symm_apply]
  rcases Int.units_eq_one_or (g.2 (g.1.symm i)) with h | h <;> simp [h]
private lemma signedPermAct_comp (R : Type*) [CommRing R] (g h : SignedPerm3) (v : Fin 3 → R) :
    signedPermAct R g (signedPermAct R h v) = signedPermAct R (signedPermComp g h) v := by
  ext i; simp only [signedPermAct_apply, signedPermComp, Equiv.Perm.coe_mul,
    Function.comp_apply, Units.val_mul, Int.cast_mul]; ring
private lemma signedPermAct_smul (R : Type*) [CommRing R] (g : SignedPerm3) (c : R)
    (v : Fin 3 → R) : signedPermAct R g (c • v) = c • signedPermAct R g v := by
  ext i; simp only [signedPermAct_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma signedPermAct_zero (R : Type*) [CommRing R] (g : SignedPerm3) :
    signedPermAct R g 0 = 0 := by ext i; simp [signedPermAct_apply]
private lemma signedPermAct_neg (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R) :
    signedPermAct R g (-v) = -signedPermAct R g v := by ext i; simp [signedPermAct_apply]
private lemma castVec_signedPermAct (n : ℕ) (g : SignedPerm3) (u : Fin 3 → ℤ) :
    castVec n (signedPermAct ℤ g u) = signedPermAct (ZMod n) g (castVec n u) := by
  ext i; simp [castVec_apply, signedPermAct_apply]
private def permIdxs : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (2, 0, 1), (1, 2, 0)]
private def signTriples : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
   (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]
private def fastPermsList : List FastPerm :=
  permIdxs.flatMap fun idx ↦ signTriples.map fun sgn ↦ (idx, sgn)
private lemma permIdx_mem (σ : Equiv.Perm (Fin 3)) : (σ 0, σ 1, σ 2) ∈ permIdxs := by
  revert σ; decide
private lemma signTriple_mem (ε : Fin 3 → ℤˣ) :
    ((ε 0 : ℤ), (ε 1 : ℤ), (ε 2 : ℤ)) ∈ signTriples := by
  rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;> simp [signTriples, h0, h1, h2]
private lemma exists_fastPerm_of_signedPerm3 (g : SignedPerm3) :
    ∃ fp ∈ fastPermsList, ∀ u : Fin 3 → ℤ,
      toVec3 (signedPermAct ℤ g u) = fastAct fp (toVec3 u) := by
  refine ⟨((g.1 0, g.1 1, g.1 2), ((g.2 0 : ℤ), (g.2 1 : ℤ), (g.2 2 : ℤ))),
    List.mem_flatMap.mpr ⟨_, permIdx_mem g.1, List.mem_map.mpr ⟨_, signTriple_mem g.2, rfl⟩⟩,
    fun u ↦ ?_⟩
  rw [fastAct, get3_toVec3, get3_toVec3, get3_toVec3]; rfl
private def permOfIdx : Fin 3 × Fin 3 × Fin 3 → Equiv.Perm (Fin 3)
  | (0, 1, 2) => 1 | (1, 0, 2) => Equiv.swap 0 1 | (2, 1, 0) => Equiv.swap 0 2
  | (0, 2, 1) => Equiv.swap 1 2 | (2, 0, 1) => Equiv.swap 0 1 * Equiv.swap 0 2
  | _ => Equiv.swap 0 2 * Equiv.swap 0 1
private def unitOfInt (z : ℤ) : ℤˣ := if z = 1 then 1 else -1
private lemma unitOfInt_coe {z : ℤ} (hz : z = 1 ∨ z = -1) : (unitOfInt z : ℤ) = z := by
  rcases hz with rfl | rfl <;> decide
private def signOfTriple (sgn : ℤ × ℤ × ℤ) : Fin 3 → ℤˣ :=
  ![unitOfInt sgn.1, unitOfInt sgn.2.1, unitOfInt sgn.2.2]
private lemma permOfIdx_ok : ∀ idx ∈ permIdxs,
    permOfIdx idx 0 = idx.1 ∧ permOfIdx idx 1 = idx.2.1 ∧ permOfIdx idx 2 = idx.2.2 := by decide
private lemma signOfTriple_ok : ∀ sgn ∈ signTriples,
    (signOfTriple sgn 0 : ℤ) = sgn.1 ∧ (signOfTriple sgn 1 : ℤ) = sgn.2.1 ∧
    (signOfTriple sgn 2 : ℤ) = sgn.2.2 := by decide
private lemma exists_signedPerm3_of_fastPerm {fp : FastPerm} (hfp : fp ∈ fastPermsList) :
    ∃ g : SignedPerm3, ∀ u : Fin 3 → ℤ, fastAct fp (toVec3 u) = toVec3 (signedPermAct ℤ g u) := by
  simp only [fastPermsList, List.mem_flatMap, List.mem_map] at hfp
  rcases hfp with ⟨idx, hidx, sgn, hsgn, rfl⟩
  obtain ⟨hp0, hp1, hp2⟩ := permOfIdx_ok idx hidx
  obtain ⟨hs0, hs1, hs2⟩ := signOfTriple_ok sgn hsgn
  refine ⟨(permOfIdx idx, signOfTriple sgn), fun u ↦ ?_⟩
  rw [fastAct, get3_toVec3, get3_toVec3, get3_toVec3, ← hp0, ← hp1, ← hp2]
  simp only [toVec3, signedPermAct_apply, hs0, hs1, hs2]; rfl
private def axisGens : Finset (Fin 3 → ℤ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
private def faceDiagGens : Finset (Fin 3 → ℤ) :=
  {![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]}
private def spaceDiagGens : Finset (Fin 3 → ℤ) :=
  {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]}
private def skewGens : Finset (Fin 3 → ℤ) :=
  {![1, 1, 2], ![1, -1, 2], ![1, 1, -2], ![1, -1, -2], ![1, 2, 1], ![1, 2, -1],
   ![1, -2, 1], ![1, -2, -1], ![2, 1, 1], ![2, 1, -1], ![2, -1, 1], ![2, -1, -1]}
private def prototypeGens : Finset (Fin 3 → ℤ) :=
  axisGens ∪ faceDiagGens ∪ spaceDiagGens ∪ skewGens
private def axisVecs : List Vec3 := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
private def faceDiagVecs : List Vec3 :=
  [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
private def spaceDiagVecs : List Vec3 := [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
private def skewVecs : List Vec3 :=
  [(1, 1, 2), (1, -1, 2), (1, 1, -2), (1, -1, -2), (1, 2, 1), (1, 2, -1),
   (1, -2, 1), (1, -2, -1), (2, 1, 1), (2, 1, -1), (2, -1, 1), (2, -1, -1)]
private def checkOrbitVecs (v : Vec3) (xs : List Vec3) : Bool :=
  fastPermsList.all (fun fp ↦
    xs.any (· == fastAct fp v) || xs.any (· == negVec3 (fastAct fp v))) &&
  xs.all (fun x ↦ fastPermsList.any fun fp ↦ fastAct fp v == x)
private lemma span_castVec_neg (n : ℕ) (u : Fin 3 → ℤ) :
    Submodule.span (ZMod n) {castVec n (-u)} = Submodule.span (ZMod n) {castVec n u} := by
  ext x; simp only [Submodule.mem_span_singleton, castVec_neg, smul_neg]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨-c, by rw [neg_smul, h]⟩, fun ⟨c, h⟩ ↦ ⟨-c, by rw [neg_smul, neg_neg, h]⟩⟩
private lemma mem_orbitLines_iff_gens (n : ℕ) (v : Fin 3 → ℤ) (gens : Finset (Fin 3 → ℤ))
    (xs : List Vec3) (hcheck : checkOrbitVecs (toVec3 v) xs = true)
    (hfwd : ∀ x ∈ xs, ∃ u ∈ gens, toVec3 u = x) (hbwd : ∀ u ∈ gens, xs.any (· == toVec3 u) = true)
    (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ orbitLines n v ↔ ∃ w ∈ gens, Submodule.span (ZMod n) {castVec n w} = L := by
  simp only [checkOrbitVecs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hcheck hbwd
  rw [mem_orbitLines]; constructor
  · rintro ⟨g, rfl⟩; obtain ⟨fp, hfp, hact⟩ := exists_fastPerm_of_signedPerm3 g
    rcases hcheck.1 fp hfp with ⟨x, hx, hxeq⟩ | ⟨x, hx, hxeq⟩ <;> obtain ⟨w, hw, hweq⟩ := hfwd x hx
    · exact ⟨w, hw, by rw [toVec3_inj ((hact v).trans (hxeq.symm.trans hweq.symm))]⟩
    · have hneg : toVec3 (-signedPermAct ℤ g v) = negVec3 (toVec3 (signedPermAct ℤ g v)) := rfl
      have hgw : -signedPermAct ℤ g v = w := toVec3_inj (by rw [hneg, hact v, ← hxeq, ← hweq])
      exact ⟨w, hw, by rw [← hgw, span_castVec_neg]⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨x, hx, hxw⟩ := hbwd w hw
    obtain ⟨fp, hfp, hact⟩ := hcheck.2 x hx; obtain ⟨g, hg⟩ := exists_signedPerm3_of_fastPerm hfp
    exact ⟨g, by rw [toVec3_inj ((hg v).symm.trans (hact.trans hxw))]⟩
private lemma mem_axisLines_iff (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ axisLines n ↔ ∃ w ∈ axisGens, Submodule.span (ZMod n) {castVec n w} = L :=
  mem_orbitLines_iff_gens n ![1, 0, 0] axisGens axisVecs (by decide) (by decide) (by decide) L
private lemma mem_faceDiagLines_iff (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ faceDiagLines n ↔ ∃ w ∈ faceDiagGens, Submodule.span (ZMod n) {castVec n w} = L :=
  mem_orbitLines_iff_gens n ![1, 1, 0] faceDiagGens faceDiagVecs
    (by decide) (by decide) (by decide) L
private lemma mem_spaceDiagLines_iff (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ spaceDiagLines n ↔ ∃ w ∈ spaceDiagGens, Submodule.span (ZMod n) {castVec n w} = L :=
  mem_orbitLines_iff_gens n ![1, 1, 1] spaceDiagGens spaceDiagVecs
    (by decide) (by decide) (by decide) L
private lemma mem_skewLines_iff (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ skewLines n ↔ ∃ w ∈ skewGens, Submodule.span (ZMod n) {castVec n w} = L :=
  mem_orbitLines_iff_gens n ![1, 1, 2] skewGens skewVecs (by decide) (by decide) (by decide) L
private lemma mem_prototypeLines_iff_gens (n : ℕ) (L : Submodule (ZMod n) (Fin 3 → ZMod n)) :
    L ∈ prototypeLines n ↔ ∃ w ∈ prototypeGens, Submodule.span (ZMod n) {castVec n w} = L := by
  simp only [mem_prototypeLines, mem_axisLines_iff, mem_faceDiagLines_iff,
    mem_spaceDiagLines_iff, mem_skewLines_iff, prototypeGens, Finset.mem_union]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, Or.inl (Or.inl (Or.inl hw)), rfl⟩
    · exact ⟨w, Or.inl (Or.inl (Or.inr hw)), rfl⟩
    · exact ⟨w, Or.inl (Or.inr hw), rfl⟩
    · exact ⟨w, Or.inr hw, rfl⟩
  · rintro ⟨w, ((hw | hw) | hw) | hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))
private lemma signedPermAct_mem_orbitLines (n : ℕ) (g : SignedPerm3) (v : Fin 3 → ℤ)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ orbitLines n v) :
    ∃ L' ∈ orbitLines n v, ∀ a ∈ L, signedPermAct (ZMod n) g a ∈ L' := by
  rw [mem_orbitLines] at hL; rcases hL with ⟨h, rfl⟩
  refine ⟨Submodule.span (ZMod n) {castVec n (signedPermAct ℤ (signedPermComp g h) v)},
    (mem_orbitLines n v _).mpr ⟨signedPermComp g h, rfl⟩, fun a ha ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
  rw [signedPermAct_smul, ← castVec_signedPermAct, ← signedPermAct_comp]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
private lemma signedPermAct_mem_prototypeLines (n : ℕ) (g : SignedPerm3)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ prototypeLines n) :
    ∃ L' ∈ prototypeLines n, ∀ a ∈ L, signedPermAct (ZMod n) g a ∈ L' := by
  have hstep : ∀ v, L ∈ orbitLines n v → (∀ M ∈ orbitLines n v, M ∈ prototypeLines n) →
      ∃ L' ∈ prototypeLines n, ∀ a ∈ L, signedPermAct (ZMod n) g a ∈ L' := fun v hv hsub ↦
    let ⟨L', hL', h⟩ := signedPermAct_mem_orbitLines n g v hv; ⟨L', hsub L' hL', h⟩
  rw [mem_prototypeLines] at hL
  rcases hL with hL | hL | hL | hL
  · exact hstep ![1, 0, 0] hL fun M hM ↦ (mem_prototypeLines n M).mpr (Or.inl hM)
  · exact hstep ![1, 1, 0] hL fun M hM ↦ (mem_prototypeLines n M).mpr (Or.inr (Or.inl hM))
  · exact hstep ![1, 1, 1] hL fun M hM ↦ (mem_prototypeLines n M).mpr (Or.inr (Or.inr (Or.inl hM)))
  · exact hstep ![1, 1, 2] hL fun M hM ↦ (mem_prototypeLines n M).mpr (Or.inr (Or.inr (Or.inr hM)))

/-! ### Hyperplane Pair Orbits and Congruence Solutions -/

/-- The 14 orbit representatives of orthogonal hyperplane pairs under signed coordinate
permutations and pair swaps. -/
def tablePairReps : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  {(![1, 1, 1], ![1, 1, 0]), (![1, 1, 1], ![1, 1, -1]), (![1, 1, 1], ![1, 0, 0]),
   (![1, 1, 1], ![1, 0, -1]), (![1, 1, 1], ![1, -1, -1]), (![1, 1, 1], ![0, 0, -1]),
   (![1, 1, 1], ![0, -1, -1]), (![1, 1, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 0]),
   (![1, 1, 0], ![1, -1, 0]), (![1, 1, 0], ![0, 0, 1]), (![1, 1, 0], ![0, -1, 1]),
   (![1, 1, 0], ![0, -1, 0]), (![1, 0, 0], ![0, 1, 0])}
/-- Definitional unfolding of `tablePairReps`. -/
theorem tablePairReps_def :
    tablePairReps =
      {(![1, 1, 1], ![1, 1, 0]), (![1, 1, 1], ![1, 1, -1]), (![1, 1, 1], ![1, 0, 0]),
       (![1, 1, 1], ![1, 0, -1]), (![1, 1, 1], ![1, -1, -1]), (![1, 1, 1], ![0, 0, -1]),
       (![1, 1, 1], ![0, -1, -1]), (![1, 1, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 0]),
       (![1, 1, 0], ![1, -1, 0]), (![1, 1, 0], ![0, 0, 1]), (![1, 1, 0], ![0, -1, 1]),
       (![1, 1, 0], ![0, -1, 0]), (![1, 0, 0], ![0, 1, 0])} := rfl
/-- There are exactly 14 hyperplane pair orbit representatives. -/
theorem tablePairReps_card : tablePairReps.card = 14 := by decide

/-- The explicit integer generator vector of the solution submodule for each representative pair
in `tablePairReps`. -/
def tablePairLineVec (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Fin 3 → ℤ :=
  match (p.1 0, p.1 1, p.1 2), (p.2 0, p.2 1, p.2 2) with
  | (1, 1, 1), (1, 1, 0) => ![1, -1, 0] | (1, 1, 1), (1, 1, -1) => ![1, -1, 0]
  | (1, 1, 1), (1, 0, 0) => ![0, 1, -1] | (1, 1, 1), (1, 0, -1) => ![1, -2, 1]
  | (1, 1, 1), (1, -1, -1) => ![0, 1, -1] | (1, 1, 1), (0, 0, -1) => ![1, -1, 0]
  | (1, 1, 1), (0, -1, -1) => ![0, 1, -1] | (1, 1, 0), (1, 0, 1) => ![1, -1, -1]
  | (1, 1, 0), (1, 0, 0) => ![0, 0, 1] | (1, 1, 0), (1, -1, 0) => ![0, 0, 1]
  | (1, 1, 0), (0, 0, 1) => ![1, -1, 0] | (1, 1, 0), (0, -1, 1) => ![1, -1, -1]
  | (1, 1, 0), (0, -1, 0) => ![0, 0, 1] | (1, 0, 0), (0, 1, 0) => ![0, 0, 1]
  | _, _ => 0
/-- Definitional unfolding of `tablePairLineVec`. -/
theorem tablePairLineVec_def (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    tablePairLineVec p =
      match (p.1 0, p.1 1, p.1 2), (p.2 0, p.2 1, p.2 2) with
      | (1, 1, 1), (1, 1, 0) => ![1, -1, 0] | (1, 1, 1), (1, 1, -1) => ![1, -1, 0]
      | (1, 1, 1), (1, 0, 0) => ![0, 1, -1] | (1, 1, 1), (1, 0, -1) => ![1, -2, 1]
      | (1, 1, 1), (1, -1, -1) => ![0, 1, -1] | (1, 1, 1), (0, 0, -1) => ![1, -1, 0]
      | (1, 1, 1), (0, -1, -1) => ![0, 1, -1] | (1, 1, 0), (1, 0, 1) => ![1, -1, -1]
      | (1, 1, 0), (1, 0, 0) => ![0, 0, 1] | (1, 1, 0), (1, -1, 0) => ![0, 0, 1]
      | (1, 1, 0), (0, 0, 1) => ![1, -1, 0] | (1, 1, 0), (0, -1, 1) => ![1, -1, -1]
      | (1, 1, 0), (0, -1, 0) => ![0, 0, 1] | (1, 0, 0), (0, 1, 0) => ![0, 0, 1]
      | _, _ => 0 := rfl

/-- The explicit cyclic submodule in `(ZMod n) ^ 3` solving the congruence system for a pair in
`tablePairReps`. -/
def tablePairLine (n : ℕ) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Submodule (ZMod n) (Fin 3 → ZMod n) :=
  Submodule.span (ZMod n) {castVec n (tablePairLineVec p)}
/-- Definitional unfolding of `tablePairLine`. -/
theorem tablePairLine_def (n : ℕ) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    tablePairLine n p = Submodule.span (ZMod n) {castVec n (tablePairLineVec p)} := rfl

private lemma tablePairLineVec_mem_prototypeGens :
    ∀ p ∈ tablePairReps, tablePairLineVec p ∈ prototypeGens := by decide
private lemma two_mul_eq_zero_of_odd {n : ℕ} (hodd : Odd n) {x : ZMod n} (hx : 2 * x = 0) :
    x = 0 := by
  have : NeZero n := ⟨by rintro rfl; exact absurd hodd (by decide)⟩
  have h2 : ((2 * x.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hx]
  rw [ZMod.natCast_eq_zero_iff] at h2; rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact hodd.coprime_two_right.dvd_of_dvd_mul_left h2
private lemma dot3_castVec (n : ℕ) (a : Fin 3 → ZMod n) (u : Fin 3 → ℤ) :
    a ⬝ᵥ castVec n u = a 0 * (u 0 : ZMod n) + a 1 * (u 1 : ZMod n) + a 2 * (u 2 : ZMod n) := by
  simp only [dotProduct, Fin.sum_univ_three, castVec_apply]
private lemma mem_span_castVec_iff (n : ℕ) (a : Fin 3 → ZMod n) (w : Fin 3 → ℤ) :
    a ∈ Submodule.span (ZMod n) {castVec n w} ↔
      ∃ c : ZMod n,
        a 0 = c * (w 0 : ZMod n) ∧ a 1 = c * (w 1 : ZMod n) ∧ a 2 = c * (w 2 : ZMod n) := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl⟩,
    fun ⟨c, h0, h1, h2⟩ ↦ ⟨c, by ext i; fin_cases i <;> simp [castVec_apply, h0, h1, h2]⟩⟩

/-- For every representative pair `(u, v)` in `tablePairReps` and odd `n`, any frequency `a`
orthogonal to both `u` and `v` modulo `n` lies in `tablePairLine n (u, v)`, which belongs to
`prototypeLines n`. -/
theorem tablePairReps_solution (n : ℕ) (hodd : Odd n)
    {p : (Fin 3 → ℤ) × (Fin 3 → ℤ)} (hp : p ∈ tablePairReps)
    {a : Fin 3 → ZMod n} (hu : a ⬝ᵥ castVec n p.1 = 0)
    (hv : a ⬝ᵥ castVec n p.2 = 0) :
    a ∈ tablePairLine n p ∧ tablePairLine n p ∈ prototypeLines n := by
  refine ⟨?_, (mem_prototypeLines_iff_gens n _).mpr
    ⟨tablePairLineVec p, tablePairLineVec_mem_prototypeGens p hp, rfl⟩⟩
  have h2 : ∀ x : ZMod n, 2 * x = 0 → x = 0 := fun x hx ↦ two_mul_eq_zero_of_odd hodd hx
  rw [tablePairLine_def, mem_span_castVec_iff]; rw [dot3_castVec] at hu hv
  rw [tablePairReps_def] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  all_goals dsimp only [tablePairLineVec] at hu hv ⊢
  all_goals simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, mul_zero, mul_one, mul_neg,
    add_zero, zero_add] at hu hv ⊢
  · exact ⟨a 0, rfl, by linear_combination hv, by linear_combination hu - hv⟩
  · have ha2 : a 2 = 0 := h2 _ (by linear_combination hu - hv)
    exact ⟨a 0, rfl, by linear_combination hv + ha2, ha2⟩
  · exact ⟨a 1, by linear_combination hv, rfl, by linear_combination hu - hv⟩
  · exact ⟨a 0, rfl, by linear_combination hu + hv, by linear_combination -hv⟩
  · have ha0 : a 0 = 0 := h2 _ (by linear_combination hu + hv)
    exact ⟨a 1, ha0, rfl, by linear_combination hu - ha0⟩
  · exact ⟨a 0, rfl, by linear_combination hu + hv, by linear_combination -hv⟩
  · exact ⟨a 1, by linear_combination hu + hv, rfl, by linear_combination -hv⟩
  · exact ⟨a 0, rfl, by linear_combination hu, by linear_combination hv⟩
  · exact ⟨a 2, by linear_combination hv, by linear_combination hu - hv, rfl⟩
  · have ha0 : a 0 = 0 := h2 _ (by linear_combination hu + hv)
    exact ⟨a 2, ha0, by linear_combination hu - ha0, rfl⟩
  · exact ⟨a 0, rfl, by linear_combination hu, hv⟩
  · exact ⟨a 0, rfl, by linear_combination hu, by linear_combination hu + hv⟩
  · exact ⟨a 2, by linear_combination hu + hv, by linear_combination -hv, rfl⟩
  · exact ⟨a 2, hu, hv, rfl⟩

/-! ### Exact Orbit Classification of Direction Pairs -/

/-- The 26 nonzero integer vectors in `{-1, 0, 1} ^ 3`. -/
def nonzeroCubeVecs : Finset (Fin 3 → ℤ) := queenDirections ∪ queenDirections.image (- ·)
/-- Definitional unfolding of `nonzeroCubeVecs`. -/
theorem nonzeroCubeVecs_def :
    nonzeroCubeVecs = queenDirections ∪ queenDirections.image (- ·) := rfl
/-- There are exactly 26 nonzero vectors in `{-1, 0, 1} ^ 3`. -/
theorem nonzeroCubeVecs_card : nonzeroCubeVecs.card = 26 := by decide

/-- Membership characterization for `nonzeroCubeVecs`. -/
theorem mem_nonzeroCubeVecs (v : Fin 3 → ℤ) :
    v ∈ nonzeroCubeVecs ↔ (∀ i : Fin 3, v i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ v ≠ 0 := by
  constructor
  · revert v; decide
  · rintro ⟨hv, hv0⟩; rw [nonzeroCubeVecs_def]
    rcases queenDirections_opposite_pair v hv hv0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-v, h2, neg_neg v⟩)

/-- The 624 ordered non-opposite pairs of nonzero vectors in `{-1, 0, 1} ^ 3`. -/
def orderedNonOppositeCubePairs : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  nonzeroCubeVecs.offDiag.filter fun p ↦ p.1 ≠ -p.2
/-- The 312 unordered non-opposite pairs of nonzero vectors in `{-1, 0, 1} ^ 3`. -/
def nonOppositeCubePairs : Finset (Sym2 (Fin 3 → ℤ)) :=
  orderedNonOppositeCubePairs.image fun p ↦ s(p.1, p.2)
/-- Definitional unfolding of `nonOppositeCubePairs`. -/
theorem nonOppositeCubePairs_def :
    nonOppositeCubePairs =
      (nonzeroCubeVecs.offDiag.filter fun p ↦ p.1 ≠ -p.2).image fun p ↦ s(p.1, p.2) := rfl

private lemma mem_orderedNonOppositeCubePairs (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    p ∈ orderedNonOppositeCubePairs ↔
      p.1 ∈ nonzeroCubeVecs ∧ p.2 ∈ nonzeroCubeVecs ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2 := by
  simp only [orderedNonOppositeCubePairs, Finset.mem_filter, Finset.mem_offDiag]; tauto
private lemma card_fiber_nonOppositeCubeVecs :
    ∀ u ∈ nonzeroCubeVecs, (nonzeroCubeVecs.filter fun v ↦ v ≠ u ∧ v ≠ -u).card = 24 := by decide
private lemma orderedNonOppositeCubePairs_card : orderedNonOppositeCubePairs.card = 624 := by
  have hbi : orderedNonOppositeCubePairs = nonzeroCubeVecs.biUnion fun u ↦
      (nonzeroCubeVecs.filter fun v ↦ v ≠ u ∧ v ≠ -u).map
        ⟨(u, ·), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨u, v⟩; simp only [mem_orderedNonOppositeCubePairs, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_filter]
    exact ⟨fun ⟨hu, hv, huv, hunv⟩ ↦
        ⟨u, hu, v, ⟨hv, huv.symm, fun h ↦ hunv (by rw [h, neg_neg])⟩, rfl⟩,
      fun ⟨u', hu', v', ⟨hv', hvu', hvnu'⟩, heq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        exact ⟨hu', hv', hvu'.symm, fun h ↦ hvnu' (by rw [h, neg_neg])⟩⟩
  rw [hbi, Finset.card_biUnion]
  · simp only [Finset.card_map]; rw [Finset.sum_congr rfl card_fiber_nonOppositeCubeVecs,
      Finset.sum_const, nonzeroCubeVecs_card]; norm_num
  · intro u _ w _ huw s hs1 hs2 ⟨a, b⟩ hab
    rcases Finset.mem_map.mp (hs1 hab) with ⟨v1, _, hv1⟩
    rcases Finset.mem_map.mp (hs2 hab) with ⟨v2, _, hv2⟩
    exact False.elim (huw ((congrArg Prod.fst hv1).trans (congrArg Prod.fst hv2).symm))
private lemma card_sym2_image_symm_irrefl {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) (hsymm : ∀ u v, (u, v) ∈ S → u ≠ v ∧ (v, u) ∈ S) :
    (S.image fun p ↦ s(p.1, p.2)).card * 2 = S.card := by
  have hsum : S.card = ∑ s ∈ S.image fun p ↦ s(p.1, p.2),
      (S.filter fun p ↦ s(p.1, p.2) = s).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦ Finset.mem_image_of_mem _ hp
  have hfib : ∀ s ∈ S.image fun p ↦ s(p.1, p.2),
      (S.filter fun p ↦ s(p.1, p.2) = s).card = 2 := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨huv_ne, hvu⟩ := hsymm u v huv
    have hset : (S.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hvu, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h ↦ huv_ne (congrArg Prod.fst h))]
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- There are exactly 312 unordered non-opposite pairs of nonzero vectors in `{-1, 0, 1} ^ 3`. -/
theorem nonOppositeCubePairs_card : nonOppositeCubePairs.card = 312 := by
  have hmul : nonOppositeCubePairs.card * 2 = orderedNonOppositeCubePairs.card := by
    rw [nonOppositeCubePairs]
    exact card_sym2_image_symm_irrefl orderedNonOppositeCubePairs fun u v huv ↦ by
      rcases (mem_orderedNonOppositeCubePairs (u, v)).mp huv with ⟨hu, hv, huv_ne, hunv⟩
      dsimp only at hu hv huv_ne hunv
      exact ⟨huv_ne, (mem_orderedNonOppositeCubePairs (v, u)).mpr
        ⟨hv, hu, huv_ne.symm, fun heq ↦ hunv (by dsimp only at heq; rw [heq, neg_neg])⟩⟩
  have hord := orderedNonOppositeCubePairs_card; omega

/-- Equivalence relation on ordered direction pairs generated by simultaneous signed coordinate
permutations and pair swaps. -/
def SamePairOrbit (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Prop :=
  ∃ g : SignedPerm3,
    (signedPermAct ℤ g p.1 = q.1 ∧ signedPermAct ℤ g p.2 = q.2) ∨
    (signedPermAct ℤ g p.1 = q.2 ∧ signedPermAct ℤ g p.2 = q.1)
/-- Definitional unfolding of `SamePairOrbit`. -/
theorem SamePairOrbit_def (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    SamePairOrbit p q ↔
      ∃ g : SignedPerm3,
        (signedPermAct ℤ g p.1 = q.1 ∧ signedPermAct ℤ g p.2 = q.2) ∨
        (signedPermAct ℤ g p.1 = q.2 ∧ signedPermAct ℤ g p.2 = q.1) := Iff.rfl

/-- Equivalence relation on unordered direction pairs generated by simultaneous signed coordinate
permutations. -/
def SameUnorderedPairOrbit (s t : Sym2 (Fin 3 → ℤ)) : Prop :=
  ∃ g : SignedPerm3, s.map (signedPermAct ℤ g) = t
/-- Definitional unfolding of `SameUnorderedPairOrbit`. -/
theorem SameUnorderedPairOrbit_def (s t : Sym2 (Fin 3 → ℤ)) :
    SameUnorderedPairOrbit s t ↔ ∃ g : SignedPerm3, s.map (signedPermAct ℤ g) = t := Iff.rfl

/-- Characterization of `SameUnorderedPairOrbit` on explicit pairs via `SamePairOrbit`. -/
theorem sameUnorderedPairOrbit_mk_iff (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    SameUnorderedPairOrbit s(p.1, p.2) s(q.1, q.2) ↔ SamePairOrbit p q := by
  simp only [SameUnorderedPairOrbit_def, SamePairOrbit_def, Sym2.map_mk, Sym2.eq_iff]

/-- `SameUnorderedPairOrbit` is an equivalence relation on unordered direction pairs. -/
theorem sameUnorderedPairOrbit_equivalence : Equivalence SameUnorderedPairOrbit := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; have hid : signedPermAct ℤ signedPermId = id := funext (signedPermAct_id ℤ)
    exact ⟨signedPermId, by rw [hid, Sym2.map_id]; rfl⟩
  · rintro s t ⟨g, rfl⟩
    have hinv : signedPermAct ℤ (signedPermInv g) ∘ signedPermAct ℤ g = id :=
      funext (signedPermAct_inv ℤ g)
    exact ⟨signedPermInv g, by rw [Sym2.map_map, hinv, Sym2.map_id]; rfl⟩
  · rintro s t u ⟨g, rfl⟩ ⟨h, rfl⟩
    have hcomp : signedPermAct ℤ h ∘ signedPermAct ℤ g = signedPermAct ℤ (signedPermComp h g) :=
      funext (signedPermAct_comp ℤ h g)
    exact ⟨signedPermComp h g, by rw [Sym2.map_map, hcomp]⟩

/-- `SamePairOrbit` is an equivalence relation on ordered direction pairs. -/
theorem samePairOrbit_equivalence : Equivalence SamePairOrbit :=
  ⟨fun p ↦ (sameUnorderedPairOrbit_mk_iff p p).mp (sameUnorderedPairOrbit_equivalence.refl _),
   fun h ↦ (sameUnorderedPairOrbit_mk_iff _ _).mp
     (sameUnorderedPairOrbit_equivalence.symm ((sameUnorderedPairOrbit_mk_iff _ _).mpr h)),
   fun h1 h2 ↦ (sameUnorderedPairOrbit_mk_iff _ _).mp (sameUnorderedPairOrbit_equivalence.trans
     ((sameUnorderedPairOrbit_mk_iff _ _).mpr h1) ((sameUnorderedPairOrbit_mk_iff _ _).mpr h2))⟩

private def tablePairRepsVec3 : List (Vec3 × Vec3) :=
  [((1, 1, 1), (1, 1, 0)), ((1, 1, 1), (1, 1, -1)), ((1, 1, 1), (1, 0, 0)),
   ((1, 1, 1), (1, 0, -1)), ((1, 1, 1), (1, -1, -1)), ((1, 1, 1), (0, 0, -1)),
   ((1, 1, 1), (0, -1, -1)), ((1, 1, 0), (1, 0, 1)), ((1, 1, 0), (1, 0, 0)),
   ((1, 1, 0), (1, -1, 0)), ((1, 1, 0), (0, 0, 1)), ((1, 1, 0), (0, -1, 1)),
   ((1, 1, 0), (0, -1, 0)), ((1, 0, 0), (0, 1, 0))]
private lemma tablePairRepsVec3_ok :
    ∀ r ∈ tablePairReps, tablePairRepsVec3.any (· == (toVec3 r.1, toVec3 r.2)) = true := by decide
private lemma tablePairRepsVec3_bwd :
    ∀ x ∈ tablePairRepsVec3, ∃ r ∈ tablePairReps, toVec3 r.1 = x.1 ∧ toVec3 r.2 = x.2 := by decide
private def fastSamePairOrbitBool (p q : Vec3 × Vec3) : Bool :=
  fastPermsList.any fun fp ↦
    let u1 := fastAct fp p.1; let u2 := fastAct fp p.2
    (u1 == q.1 && u2 == q.2) || (u1 == q.2 && u2 == q.1)
private lemma samePairOrbit_iff_fastBool (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    SamePairOrbit p q ↔
      fastSamePairOrbitBool (toVec3 p.1, toVec3 p.2) (toVec3 q.1, toVec3 q.2) = true := by
  simp only [SamePairOrbit_def, fastSamePairOrbitBool, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨g, h⟩; obtain ⟨fp, hfp, hact⟩ := exists_fastPerm_of_signedPerm3 g; refine ⟨fp, hfp, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hact p.1).symm.trans (congrArg toVec3 h1),
        (hact p.2).symm.trans (congrArg toVec3 h2)⟩
    · exact Or.inr ⟨(hact p.1).symm.trans (congrArg toVec3 h1),
        (hact p.2).symm.trans (congrArg toVec3 h2)⟩
  · rintro ⟨fp, hfp, h⟩; obtain ⟨g, hg⟩ := exists_signedPerm3_of_fastPerm hfp; refine ⟨g, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨toVec3_inj ((hg p.1).symm.trans h1), toVec3_inj ((hg p.2).symm.trans h2)⟩
    · exact Or.inr ⟨toVec3_inj ((hg p.1).symm.trans h1), toVec3_inj ((hg p.2).symm.trans h2)⟩
private def queenVecsA : List Vec3 :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)]
private def queenVecsB : List Vec3 :=
  [(0, 1, 1), (0, 1, -1), (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
private def queenVecsList : List Vec3 := queenVecsA ++ queenVecsB
private def nonzeroCubeVecsList : List Vec3 := queenVecsList ++ queenVecsList.map negVec3
private lemma queenVecsList_ok :
    ∀ u ∈ queenDirections, queenVecsList.any (· == toVec3 u) = true := by decide
private lemma nonzeroCubeVecsList_ok :
    ∀ v ∈ nonzeroCubeVecs, nonzeroCubeVecsList.any (· == toVec3 v) = true := by decide
private def checkCoverVecs (us vs : List Vec3) : Bool :=
  us.all fun u ↦ vs.all fun v ↦
    (u == v) || (u == negVec3 v) || tablePairRepsVec3.any (fastSamePairOrbitBool (u, v))
private lemma orbit_cover_A : checkCoverVecs queenVecsA nonzeroCubeVecsList = true := by decide
private lemma orbit_cover_B : checkCoverVecs queenVecsB nonzeroCubeVecsList = true := by decide
private lemma checkCoverVecs_spec {us vs : List Vec3} (h : checkCoverVecs us vs = true)
    {xu xv : Vec3} (hxu : xu ∈ us) (hxv : xv ∈ vs) (hne : xu ≠ xv) (hneg : xu ≠ negVec3 xv) :
    ∃ r ∈ tablePairRepsVec3, fastSamePairOrbitBool (xu, xv) r = true := by
  simp only [checkCoverVecs, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h xu hxu xv hxv with (h1 | h2) | h3
  · exact False.elim (hne h1)
  · exact False.elim (hneg h2)
  · exact h3
private lemma samePairOrbit_of_mem_queenDirections {u v : Fin 3 → ℤ}
    (hu : u ∈ queenDirections) (hv : v ∈ nonzeroCubeVecs) (huv : u ≠ v) (hunv : u ≠ -v) :
    ∃ r ∈ tablePairReps, SamePairOrbit (u, v) r := by
  obtain ⟨xu, hxu, hxueq⟩ := List.any_eq_true.mp (queenVecsList_ok u hu)
  obtain ⟨xv, hxv, hxveq⟩ := List.any_eq_true.mp (nonzeroCubeVecsList_ok v hv)
  rw [beq_iff_eq] at hxueq hxveq
  have huv' : xu ≠ xv := fun h ↦ huv (toVec3_inj (hxueq.symm.trans (h.trans hxveq)))
  have hunv' : xu ≠ negVec3 xv := fun h ↦ hunv (toVec3_inj (by rw [← hxueq, h, hxveq]; rfl))
  have hex : ∃ x ∈ tablePairRepsVec3, fastSamePairOrbitBool (xu, xv) x = true := by
    simp only [queenVecsList, List.mem_append] at hxu
    rcases hxu with huA | huB
    · exact checkCoverVecs_spec orbit_cover_A huA hxv huv' hunv'
    · exact checkCoverVecs_spec orbit_cover_B huB hxv huv' hunv'
  obtain ⟨x, hx, hbool⟩ := hex; obtain ⟨r, hr, hx1, hx2⟩ := tablePairRepsVec3_bwd x hx
  exact ⟨r, hr, (samePairOrbit_iff_fastBool (u, v) r).mpr (by rwa [← hxueq, ← hxveq, hx1, hx2])⟩

/-- Every ordered non-opposite pair of nonzero vectors in `{-1, 0, 1} ^ 3` lies in the
`SamePairOrbit` orbit of some representative in `tablePairReps`. -/
theorem orderedNonOppositeCubePairs_orbit_cover {u v : Fin 3 → ℤ}
    (hu : u ∈ nonzeroCubeVecs) (hv : v ∈ nonzeroCubeVecs) (huv : u ≠ v) (hunv : u ≠ -v) :
    ∃ r ∈ tablePairReps, SamePairOrbit (u, v) r := by
  by_cases huq : u ∈ queenDirections
  · exact samePairOrbit_of_mem_queenDirections huq hv huv hunv
  · rw [nonzeroCubeVecs_def, Finset.mem_union] at hu
    have hneg_u : -u ∈ queenDirections := by
      rcases hu with huq' | hnegu
      · exact False.elim (huq huq')
      · rcases Finset.mem_image.mp hnegu with ⟨w, hw, hwu⟩; rwa [← hwu, neg_neg]
    have hneg_v : -v ∈ nonzeroCubeVecs := by
      rw [mem_nonzeroCubeVecs] at hv ⊢
      refine ⟨fun i ↦ ?_, neg_ne_zero.mpr hv.2⟩
      have hvi := hv.1 i; simp only [Finset.mem_insert, Finset.mem_singleton, Pi.neg_apply] at hvi ⊢
      omega
    obtain ⟨r, hr, hrel⟩ := samePairOrbit_of_mem_queenDirections hneg_u hneg_v
      (neg_inj.ne.mpr huv) (fun h ↦ hunv (by rw [← neg_neg v, ← neg_neg u, h]))
    exact ⟨r, hr, samePairOrbit_equivalence.trans
      ⟨signedPermNegId, Or.inl ⟨signedPermAct_negId ℤ u, signedPermAct_negId ℤ v⟩⟩ hrel⟩

/-- Every unordered non-opposite pair in `nonOppositeCubePairs` lies in the
`SameUnorderedPairOrbit` orbit of some representative in `tablePairReps`. -/
theorem nonOppositeCubePairs_orbit_cover :
    ∀ s ∈ nonOppositeCubePairs, ∃ r ∈ tablePairReps, SameUnorderedPairOrbit s s(r.1, r.2) := by
  intro s hs; rw [nonOppositeCubePairs_def] at hs
  rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, huv, rfl⟩
  have huv' := (mem_orderedNonOppositeCubePairs (u, v)).mp huv
  obtain ⟨r, hr, hrel⟩ :=
    orderedNonOppositeCubePairs_orbit_cover huv'.1 huv'.2.1 huv'.2.2.1 huv'.2.2.2
  exact ⟨r, hr, (sameUnorderedPairOrbit_mk_iff (u, v) r).mpr hrel⟩

private def checkDisjointVec3Pairs (xs ys : List (Vec3 × Vec3)) : Bool :=
  xs.all fun p ↦ ys.all fun q ↦ (p == q) || !fastSamePairOrbitBool p q
private lemma checkDisjointVec3Pairs_spec {xs ys : List (Vec3 × Vec3)}
    (h : checkDisjointVec3Pairs xs ys = true) {x₁ x₂ : Vec3 × Vec3}
    (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ ys) (hne : x₁ ≠ x₂) : fastSamePairOrbitBool x₁ x₂ = false := by
  simp only [checkDisjointVec3Pairs, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  exact (h x₁ hx₁ x₂ hx₂).resolve_left hne
private lemma orbit_disjoint_A :
    checkDisjointVec3Pairs (tablePairRepsVec3.take 7) tablePairRepsVec3 = true := by decide
private lemma orbit_disjoint_B :
    checkDisjointVec3Pairs (tablePairRepsVec3.drop 7) tablePairRepsVec3 = true := by decide

/-- The 14 representatives in `tablePairReps` lie in pairwise distinct `SamePairOrbit` orbits. -/
theorem tablePairReps_pairwise_not_samePairOrbit :
    ∀ r₁ ∈ tablePairReps, ∀ r₂ ∈ tablePairReps, SamePairOrbit r₁ r₂ → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ hrel; by_contra hne
  rw [samePairOrbit_iff_fastBool] at hrel
  obtain ⟨x₁, hx₁, hx₁eq⟩ := List.any_eq_true.mp (tablePairRepsVec3_ok r₁ hr₁)
  obtain ⟨x₂, hx₂, hx₂eq⟩ := List.any_eq_true.mp (tablePairRepsVec3_ok r₂ hr₂)
  rw [beq_iff_eq] at hx₁eq hx₂eq
  have hxne : x₁ ≠ x₂ := fun hp ↦ hne (by
    have h := hx₁eq.symm.trans (hp.trans hx₂eq)
    exact Prod.ext (toVec3_inj (Prod.ext_iff.mp h).1) (toVec3_inj (Prod.ext_iff.mp h).2))
  rw [← List.take_append_drop 7 tablePairRepsVec3, List.mem_append] at hx₁
  have hfalse : fastSamePairOrbitBool x₁ x₂ = false := by
    rcases hx₁ with hr₁A | hr₁B
    · exact checkDisjointVec3Pairs_spec orbit_disjoint_A hr₁A hx₂ hxne
    · exact checkDisjointVec3Pairs_spec orbit_disjoint_B hr₁B hx₂ hxne
  rw [hx₁eq, hx₂eq, hrel] at hfalse; exact Bool.false_ne_true hfalse.symm

/-- The 14 representatives in `tablePairReps` lie in pairwise distinct unordered pair orbits. -/
theorem tablePairReps_orbit_pairwise_distinct :
    ∀ r₁ ∈ tablePairReps, ∀ r₂ ∈ tablePairReps,
      SameUnorderedPairOrbit s(r₁.1, r₁.2) s(r₂.1, r₂.2) → r₁ = r₂ :=
  fun r₁ hr₁ r₂ hr₂ hrel ↦ tablePairReps_pairwise_not_samePairOrbit r₁ hr₁ r₂ hr₂
    ((sameUnorderedPairOrbit_mk_iff r₁ r₂).mp hrel)

/-- The `SignedPerm3`-orbit of an unordered pair in `Sym2 (Fin 3 → ℤ)`. -/
noncomputable def pairOrbitFinset (r : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Finset (Sym2 (Fin 3 → ℤ)) := by
  classical exact (Finset.univ : Finset SignedPerm3).image fun g ↦
    s(r.1, r.2).map (signedPermAct ℤ g)
/-- Definitional unfolding of `pairOrbitFinset`. -/
theorem pairOrbitFinset_def (r : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    pairOrbitFinset r = by
      classical exact (Finset.univ : Finset SignedPerm3).image fun g ↦
        s(r.1, r.2).map (signedPermAct ℤ g) := rfl

private lemma finite_orbit_partition {α β : Type*} [DecidableEq α]
    (S : Finset α) (R : Finset β) (orb : β → Finset α)
    (hmem_sub : ∀ r ∈ R, orb r ⊆ S) (hne : ∀ r ∈ R, (orb r).Nonempty)
    (hdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → Disjoint (orb r₁) (orb r₂))
    (hcov : ∀ s ∈ S, ∃ r ∈ R, s ∈ orb r) :
    (R.image orb).card = R.card ∧ (∀ r ∈ R, (orb r).Nonempty) ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → Disjoint (orb r₁) (orb r₂)) ∧
    (R.image orb).biUnion id = S := by
  classical
  have hinj : Set.InjOn orb R := by
    intro r₁ hr₁ r₂ hr₂ heq; by_contra hne_r; obtain ⟨s, hs⟩ := hne r₁ hr₁
    exact (Finset.disjoint_left.mp (hdisj r₁ hr₁ r₂ hr₂ hne_r)) hs (heq ▸ hs)
  refine ⟨Finset.card_image_of_injOn hinj, hne, hdisj, ?_⟩
  ext s; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨O, ⟨r, hr, rfl⟩, hs⟩; exact hmem_sub r hr hs
  · intro hs; obtain ⟨r, hr, hrs⟩ := hcov s hs; exact ⟨orb r, ⟨r, hr, rfl⟩, hrs⟩
private lemma tablePairReps_mem_ordered :
    ∀ r ∈ tablePairReps, r ∈ orderedNonOppositeCubePairs := by decide
private lemma signedPermAct_mem_nonzeroCubeVecs (g : SignedPerm3) {v : Fin 3 → ℤ}
    (hv : v ∈ nonzeroCubeVecs) : signedPermAct ℤ g v ∈ nonzeroCubeVecs := by
  rw [mem_nonzeroCubeVecs] at hv ⊢
  refine ⟨fun i ↦ ?_, fun h ↦ hv.2 (signedPermAct_injective ℤ g (by rw [h, signedPermAct_zero]))⟩
  simp only [signedPermAct_apply]; have hi := hv.1 (g.1 i)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
  rcases Int.units_eq_one_or (g.2 i) with hs | hs <;> rcases hi with h | h | h <;> simp [hs, h]

/-- The 312 unordered non-opposite pairs in `{-1, 0, 1} ^ 3 \ {0}` partition into 14 pairwise
disjoint `SignedPerm3`-orbits represented by `tablePairReps`. -/
theorem nonOppositeCubePairs_orbit_partition :
    (by classical exact (tablePairReps.image pairOrbitFinset).card) = 14 ∧
    (∀ r₁ ∈ tablePairReps, ∀ r₂ ∈ tablePairReps, r₁ ≠ r₂ →
      Disjoint (pairOrbitFinset r₁) (pairOrbitFinset r₂)) ∧
    (by classical exact (tablePairReps.image pairOrbitFinset).biUnion id) =
      nonOppositeCubePairs := by
  classical
  have hpart := finite_orbit_partition nonOppositeCubePairs tablePairReps pairOrbitFinset
    (fun r hr s hs ↦ by
      rw [pairOrbitFinset_def] at hs; rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
      rcases (mem_orderedNonOppositeCubePairs r).mp (tablePairReps_mem_ordered r hr) with
        ⟨h1, h2, h12, h1n2⟩
      rw [nonOppositeCubePairs_def, Finset.mem_image]
      refine ⟨(signedPermAct ℤ g r.1, signedPermAct ℤ g r.2), ?_, rfl⟩
      exact (mem_orderedNonOppositeCubePairs _).mpr
        ⟨signedPermAct_mem_nonzeroCubeVecs g h1, signedPermAct_mem_nonzeroCubeVecs g h2,
         fun h ↦ h12 (signedPermAct_injective ℤ g h),
         fun h ↦ h1n2 (signedPermAct_injective ℤ g (by rw [signedPermAct_neg]; exact h))⟩)
    (fun r _ ↦ ⟨s(r.1, r.2), by
      rw [pairOrbitFinset_def]
      exact Finset.mem_image.mpr ⟨signedPermId, Finset.mem_univ _,
        by rw [show signedPermAct ℤ signedPermId = id from funext (signedPermAct_id ℤ),
          Sym2.map_id]; rfl⟩⟩)
    (fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [Finset.disjoint_left]; intro s hs₁ hs₂; rw [pairOrbitFinset_def] at hs₁ hs₂
      rcases Finset.mem_image.mp hs₁ with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨g₂, _, hg₂⟩
      exact hne (tablePairReps_orbit_pairwise_distinct r₁ hr₁ r₂ hr₂
        (sameUnorderedPairOrbit_equivalence.trans ⟨g₁, rfl⟩
          (sameUnorderedPairOrbit_equivalence.symm ⟨g₂, hg₂⟩))))
    (fun s hs ↦ by
      obtain ⟨r, hr, hrel⟩ := nonOppositeCubePairs_orbit_cover s hs
      obtain ⟨g, hg⟩ := sameUnorderedPairOrbit_equivalence.symm hrel
      exact ⟨r, hr, by
        rw [pairOrbitFinset_def]; exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩⟩)
  rw [tablePairReps_card] at hpart; exact ⟨hpart.1, hpart.2.2.1, hpart.2.2.2⟩

/-- The 78 unordered distinct pairs of canonical queen directions in `queenDirections`. -/
def queenDirectionPairs : Finset (Sym2 (Fin 3 → ℤ)) :=
  queenDirections.offDiag.image fun p ↦ s(p.1, p.2)
/-- Definitional unfolding of `queenDirectionPairs`. -/
theorem queenDirectionPairs_def :
    queenDirectionPairs = queenDirections.offDiag.image fun p ↦ s(p.1, p.2) := rfl

/-- There are exactly 78 unordered distinct pairs of canonical queen directions. -/
theorem queenDirectionPairs_card : queenDirectionPairs.card = 78 := by
  have hoff : queenDirections.offDiag.card = 156 := by
    rw [Finset.offDiag_card, queenDirections_card]
  have hmul : queenDirectionPairs.card * 2 = queenDirections.offDiag.card := by
    rw [queenDirectionPairs]
    exact card_sym2_image_symm_irrefl queenDirections.offDiag fun u v huv ↦ by
      have h := Finset.mem_offDiag.mp huv
      exact ⟨h.2.2, Finset.mem_offDiag.mpr ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  omega

private lemma queenDirectionPairs_subset_nonOppositeCubePairs :
    queenDirectionPairs ⊆ nonOppositeCubePairs := by
  intro s hs; rw [queenDirectionPairs_def] at hs
  rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, huv, rfl⟩; rw [Finset.mem_offDiag] at huv
  have hunv : u ≠ -v := by
    intro h; obtain ⟨hvcube, hv0⟩ := queenDirections_mem_cube v huv.2.1
    rcases queenDirections_opposite_pair v hvcube hv0 with ⟨_, hnv⟩ | ⟨_, hv'⟩
    · exact hnv (h ▸ huv.1)
    · exact hv' huv.2.1
  rw [nonOppositeCubePairs_def, Finset.mem_image]
  exact ⟨(u, v), (mem_orderedNonOppositeCubePairs _).mpr
    ⟨by rw [nonzeroCubeVecs_def]; exact Finset.mem_union_left _ huv.1,
     by rw [nonzeroCubeVecs_def]; exact Finset.mem_union_left _ huv.2.1, huv.2.2, hunv⟩, rfl⟩

/-- Every unordered distinct pair in `queenDirections` lies in the `SameUnorderedPairOrbit`
orbit of a unique representative in `tablePairReps`. -/
theorem queenDirectionPairs_orbit_cover :
    ∀ s ∈ queenDirectionPairs, ∃ r ∈ tablePairReps, SameUnorderedPairOrbit s s(r.1, r.2) :=
  fun s hs ↦ nonOppositeCubePairs_orbit_cover s (queenDirectionPairs_subset_nonOppositeCubePairs hs)

/-- Equivalence relation on ordered direction pairs generated by simultaneous signed coordinate
permutations, independent sign changes on the two vectors, and pair swaps. -/
def SameSignedPairOrbit (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Prop :=
  ∃ (g : SignedPerm3) (ε₁ ε₂ : ℤˣ),
    (ε₁ • signedPermAct ℤ g p.1 = q.1 ∧ ε₂ • signedPermAct ℤ g p.2 = q.2) ∨
    (ε₁ • signedPermAct ℤ g p.1 = q.2 ∧ ε₂ • signedPermAct ℤ g p.2 = q.1)
/-- Definitional unfolding of `SameSignedPairOrbit`. -/
theorem SameSignedPairOrbit_def (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    SameSignedPairOrbit p q ↔
      ∃ (g : SignedPerm3) (ε₁ ε₂ : ℤˣ),
        (ε₁ • signedPermAct ℤ g p.1 = q.1 ∧ ε₂ • signedPermAct ℤ g p.2 = q.2) ∨
        (ε₁ • signedPermAct ℤ g p.1 = q.2 ∧ ε₂ • signedPermAct ℤ g p.2 = q.1) := Iff.rfl

private lemma signedPermAct_unit_smul (g : SignedPerm3) (ε : ℤˣ) (v : Fin 3 → ℤ) :
    signedPermAct ℤ g (ε • v) = ε • signedPermAct ℤ g v := by
  ext i; simp only [signedPermAct_apply, Pi.smul_apply, Units.smul_def]; ring
private lemma signedPermAct_comp_unit (h g : SignedPerm3) (δ ε : ℤˣ) (v : Fin 3 → ℤ) :
    δ • signedPermAct ℤ h (ε • signedPermAct ℤ g v) =
      (δ * ε) • signedPermAct ℤ (signedPermComp h g) v := by
  rw [signedPermAct_unit_smul, signedPermAct_comp, smul_smul]

/-- `SameSignedPairOrbit` is an equivalence relation on ordered direction pairs. -/
theorem sameSignedPairOrbit_equivalence : Equivalence SameSignedPairOrbit := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ⟨signedPermId, 1, 1, Or.inl ⟨by simp [signedPermAct_id], by simp [signedPermAct_id]⟩⟩
  · rintro p q ⟨g, ε₁, ε₂, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨signedPermInv g, ε₁, ε₂, Or.inl ⟨?_, ?_⟩⟩ <;>
        simp only [← h1, ← h2, signedPermAct_unit_smul, signedPermAct_inv, smul_smul,
          Int.units_mul_self, one_smul]
    · refine ⟨signedPermInv g, ε₂, ε₁, Or.inr ⟨?_, ?_⟩⟩ <;>
        simp only [← h1, ← h2, signedPermAct_unit_smul, signedPermAct_inv, smul_smul,
          Int.units_mul_self, one_smul]
  · rintro p q r ⟨g, ε₁, ε₂, ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩⟩ ⟨h, δ₁, δ₂, ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩⟩
    all_goals have hc := signedPermAct_comp_unit
    · exact ⟨signedPermComp h g, _, _, Or.inl ⟨by rw [← hh1, ← hg1, hc], by rw [← hh2, ← hg2, hc]⟩⟩
    · exact ⟨signedPermComp h g, _, _, Or.inr ⟨by rw [← hh1, ← hg1, hc], by rw [← hh2, ← hg2, hc]⟩⟩
    · exact ⟨signedPermComp h g, _, _, Or.inr ⟨by rw [← hh2, ← hg1, hc], by rw [← hh1, ← hg2, hc]⟩⟩
    · exact ⟨signedPermComp h g, _, _, Or.inl ⟨by rw [← hh2, ← hg1, hc], by rw [← hh1, ← hg2, hc]⟩⟩

/-- Equivalence relation on unordered direction pairs generated by simultaneous signed coordinate
permutations, independent sign changes, and pair swaps. -/
def SameSignedUnorderedPairOrbit (s t : Sym2 (Fin 3 → ℤ)) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℤ,
    s = s(u₁, v₁) ∧ t = s(u₂, v₂) ∧ SameSignedPairOrbit (u₁, v₁) (u₂, v₂)
/-- Definitional unfolding of `SameSignedUnorderedPairOrbit`. -/
theorem SameSignedUnorderedPairOrbit_def (s t : Sym2 (Fin 3 → ℤ)) :
    SameSignedUnorderedPairOrbit s t ↔
      ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℤ,
        s = s(u₁, v₁) ∧ t = s(u₂, v₂) ∧ SameSignedPairOrbit (u₁, v₁) (u₂, v₂) := Iff.rfl

private lemma sameSignedPairOrbit_swap_left {u₁ v₁ u₂ v₂ : Fin 3 → ℤ}
    (h : SameSignedPairOrbit (u₁, v₁) (u₂, v₂)) :
    SameSignedPairOrbit (v₁, u₁) (u₂, v₂) := by
  rcases h with ⟨g, ε₁, ε₂, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨g, ε₂, ε₁, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨g, ε₂, ε₁, Or.inl ⟨h2, h1⟩⟩

/-- Characterization of `SameSignedUnorderedPairOrbit` on explicit pairs via
`SameSignedPairOrbit`. -/
theorem sameSignedUnorderedPairOrbit_mk_iff (u₁ v₁ u₂ v₂ : Fin 3 → ℤ) :
    SameSignedUnorderedPairOrbit s(u₁, v₁) s(u₂, v₂) ↔
      SameSignedPairOrbit (u₁, v₁) (u₂, v₂) := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, h1, h2, hrel⟩; rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrel
    · exact sameSignedPairOrbit_equivalence.symm
        (sameSignedPairOrbit_swap_left (sameSignedPairOrbit_equivalence.symm hrel))
    · exact sameSignedPairOrbit_swap_left hrel
    · exact sameSignedPairOrbit_equivalence.symm
        (sameSignedPairOrbit_swap_left (sameSignedPairOrbit_equivalence.symm
          (sameSignedPairOrbit_swap_left hrel)))
  · exact fun hrel ↦ ⟨u₁, v₁, u₂, v₂, rfl, rfl, hrel⟩

/-- `SameSignedUnorderedPairOrbit` is an equivalence relation on unordered direction pairs. -/
theorem sameSignedUnorderedPairOrbit_equivalence : Equivalence SameSignedUnorderedPairOrbit := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    induction s using Sym2.ind with
    | _ u v =>
      exact (sameSignedUnorderedPairOrbit_mk_iff u v u v).mpr
        (sameSignedPairOrbit_equivalence.refl (u, v))
  · rintro s t ⟨u₁, v₁, u₂, v₂, rfl, rfl, hrel⟩
    exact (sameSignedUnorderedPairOrbit_mk_iff u₂ v₂ u₁ v₁).mpr
      (sameSignedPairOrbit_equivalence.symm hrel)
  · rintro s t w ⟨u₁, v₁, u₂, v₂, rfl, rfl, h1⟩ h2
    induction w using Sym2.ind with
    | _ u₃ v₃ =>
      rw [sameSignedUnorderedPairOrbit_mk_iff] at h2 ⊢
      exact sameSignedPairOrbit_equivalence.trans h1 h2

/-- The 9 canonical orbit representatives of unordered direction pairs in `queenDirections` under
signed coordinate permutations and independent sign changes. -/
def tablePairReps9 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  {(![1, 1, 1], ![1, 1, 0]), (![1, 1, 1], ![1, 1, -1]), (![1, 1, 1], ![1, 0, 0]),
   (![1, 1, 1], ![1, 0, -1]), (![1, 1, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 0]),
   (![1, 1, 0], ![1, -1, 0]), (![1, 1, 0], ![0, 0, 1]), (![1, 0, 0], ![0, 1, 0])}
/-- Definitional unfolding of `tablePairReps9`. -/
theorem tablePairReps9_def :
    tablePairReps9 =
      {(![1, 1, 1], ![1, 1, 0]), (![1, 1, 1], ![1, 1, -1]), (![1, 1, 1], ![1, 0, 0]),
       (![1, 1, 1], ![1, 0, -1]), (![1, 1, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 0]),
       (![1, 1, 0], ![1, -1, 0]), (![1, 1, 0], ![0, 0, 1]), (![1, 0, 0], ![0, 1, 0])} := rfl
/-- There are exactly 9 representatives in `tablePairReps9`. -/
theorem tablePairReps9_card : tablePairReps9.card = 9 := by decide
/-- Every representative in `tablePairReps9` belongs to `tablePairReps`. -/
theorem tablePairReps9_subset : tablePairReps9 ⊆ tablePairReps := by decide

private def fastPermsWithSigns : List (FastPerm × ℤ × ℤ) :=
  fastPermsList.flatMap fun fp ↦
    ([1, -1] : List ℤ).flatMap fun s₁ ↦ ([1, -1] : List ℤ).map fun s₂ ↦ (fp, s₁, s₂)
private def scaleVec3 (s : ℤ) (v : Vec3) : Vec3 := (s * v.1, s * v.2.1, s * v.2.2)
private lemma scaleVec3_unit (ε : ℤˣ) (v : Fin 3 → ℤ) :
    scaleVec3 (ε : ℤ) (toVec3 v) = toVec3 (ε • v) := by
  ext <;> simp [scaleVec3, toVec3, Units.smul_def]
private lemma unit_coe_eq_one_or_neg_one (ε : ℤˣ) : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
private def fastSameSignedPairOrbitBool (p q : Vec3 × Vec3) : Bool :=
  fastPermsWithSigns.any fun x ↦
    let u1 := scaleVec3 x.2.1 (fastAct x.1 p.1); let u2 := scaleVec3 x.2.2 (fastAct x.1 p.2)
    (u1 == q.1 && u2 == q.2) || (u1 == q.2 && u2 == q.1)
private lemma sameSignedPairOrbit_iff_fastBool (p q : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    SameSignedPairOrbit p q ↔
      fastSameSignedPairOrbitBool (toVec3 p.1, toVec3 p.2) (toVec3 q.1, toVec3 q.2) = true := by
  simp only [SameSignedPairOrbit_def, fastSameSignedPairOrbitBool, fastPermsWithSigns,
    List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨g, ε₁, ε₂, h⟩; obtain ⟨fp, hfp, hact⟩ := exists_fastPerm_of_signedPerm3 g
    refine ⟨(fp, (ε₁ : ℤ), (ε₂ : ℤ)), ⟨fp, hfp, (ε₁ : ℤ),
      unit_coe_eq_one_or_neg_one ε₁, (ε₂ : ℤ), unit_coe_eq_one_or_neg_one ε₂, rfl⟩, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← hact p.1, scaleVec3_unit, h1], by rw [← hact p.2, scaleVec3_unit, h2]⟩
    · exact Or.inr ⟨by rw [← hact p.1, scaleVec3_unit, h1], by rw [← hact p.2, scaleVec3_unit, h2]⟩
  · rintro ⟨⟨fp, s₁, s₂⟩, ⟨fp', hfp, s₁', hs1, s₂', hs2, heq⟩, hpair⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq; obtain ⟨g, hg⟩ := exists_signedPerm3_of_fastPerm hfp
    refine ⟨g, unitOfInt s₁, unitOfInt s₂, ?_⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨toVec3_inj (by rw [← scaleVec3_unit, unitOfInt_coe hs1, ← hg p.1, h1]),
        toVec3_inj (by rw [← scaleVec3_unit, unitOfInt_coe hs2, ← hg p.2, h2])⟩
    · exact Or.inr ⟨toVec3_inj (by rw [← scaleVec3_unit, unitOfInt_coe hs1, ← hg p.1, h1]),
        toVec3_inj (by rw [← scaleVec3_unit, unitOfInt_coe hs2, ← hg p.2, h2])⟩
private def tablePairReps9Vec3 : List (Vec3 × Vec3) :=
  [((1, 1, 1), (1, 1, 0)), ((1, 1, 1), (1, 1, -1)), ((1, 1, 1), (1, 0, 0)),
   ((1, 1, 1), (1, 0, -1)), ((1, 1, 0), (1, 0, 1)), ((1, 1, 0), (1, 0, 0)),
   ((1, 1, 0), (1, -1, 0)), ((1, 1, 0), (0, 0, 1)), ((1, 0, 0), (0, 1, 0))]
private lemma tablePairReps9Vec3_ok :
    ∀ r ∈ tablePairReps9, tablePairReps9Vec3.any (· == (toVec3 r.1, toVec3 r.2)) = true := by decide
private lemma tablePairReps9Vec3_bwd :
    ∀ x ∈ tablePairReps9Vec3, ∃ r ∈ tablePairReps9, toVec3 r.1 = x.1 ∧ toVec3 r.2 = x.2 := by decide
private lemma tablePairReps_to_tablePairReps9_bool :
    tablePairRepsVec3.all (fun r ↦ tablePairReps9Vec3.any (fastSameSignedPairOrbitBool r)) =
      true := by decide
private lemma tablePairReps9_disjoint_bool :
    tablePairReps9Vec3.all (fun p ↦ tablePairReps9Vec3.all fun q ↦
      (p == q) || !fastSameSignedPairOrbitBool p q) = true := by decide

/-- Under signed coordinate permutations and independent sign changes, every pair in
`queenDirectionPairs` is equivalent to one of the 9 representatives in `tablePairReps9`. -/
theorem queenDirectionPairs_signed_orbit_cover :
    ∀ s ∈ queenDirectionPairs,
      ∃ r ∈ tablePairReps9, SameSignedUnorderedPairOrbit s s(r.1, r.2) := by
  intro s hs; obtain ⟨r, hr, g, hg⟩ := queenDirectionPairs_orbit_cover s hs
  induction s using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk] at hg
    obtain ⟨xr, hxr, hxreq⟩ := List.any_eq_true.mp (tablePairRepsVec3_ok r hr)
    rw [beq_iff_eq] at hxreq
    have hcov := tablePairReps_to_tablePairReps9_bool
    simp only [List.all_eq_true, List.any_eq_true] at hcov
    obtain ⟨x, hx, hbool⟩ := hcov xr hxr; obtain ⟨r', hr', hx1, hx2⟩ := tablePairReps9Vec3_bwd x hx
    refine ⟨r', hr', sameSignedUnorderedPairOrbit_equivalence.trans ?_
      ((sameSignedUnorderedPairOrbit_mk_iff r.1 r.2 r'.1 r'.2).mpr
        ((sameSignedPairOrbit_iff_fastBool r r').mpr (by rwa [← hxreq, hx1, hx2])))⟩
    rw [← hg, sameSignedUnorderedPairOrbit_mk_iff]; exact ⟨g, 1, 1, Or.inl ⟨by simp, by simp⟩⟩

/-- Under signed coordinate permutations and independent sign changes, every pair in
`queenDirectionPairs` is covered by `tablePairReps`. -/
theorem queenDirectionPairs_covered_by_tablePairReps :
    ∀ s ∈ queenDirectionPairs,
      ∃ r ∈ tablePairReps, SameSignedUnorderedPairOrbit s s(r.1, r.2) := by
  intro s hs; obtain ⟨r, hr, hrel⟩ := queenDirectionPairs_signed_orbit_cover s hs
  exact ⟨r, tablePairReps9_subset hr, hrel⟩

/-- The 9 representatives in `tablePairReps9` lie in pairwise distinct orbits under signed
coordinate permutations and independent sign changes. -/
theorem tablePairReps9_signed_orbit_pairwise_distinct :
    ∀ r₁ ∈ tablePairReps9, ∀ r₂ ∈ tablePairReps9,
      SameSignedUnorderedPairOrbit s(r₁.1, r₁.2) s(r₂.1, r₂.2) → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ hrel; by_contra hne
  rw [sameSignedUnorderedPairOrbit_mk_iff, sameSignedPairOrbit_iff_fastBool] at hrel
  obtain ⟨x₁, hx₁, hx₁eq⟩ := List.any_eq_true.mp (tablePairReps9Vec3_ok r₁ hr₁)
  obtain ⟨x₂, hx₂, hx₂eq⟩ := List.any_eq_true.mp (tablePairReps9Vec3_ok r₂ hr₂)
  rw [beq_iff_eq] at hx₁eq hx₂eq
  have hcheck := tablePairReps9_disjoint_bool
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
  rcases hcheck x₁ hx₁ x₂ hx₂ with heq | hfalse
  · have hp := hx₁eq.symm.trans (heq.trans hx₂eq)
    exact hne (Prod.ext (toVec3_inj (Prod.ext_iff.mp hp).1)
      (toVec3_inj (Prod.ext_iff.mp hp).2))
  · rw [hx₁eq, hx₂eq, hrel] at hfalse; exact Bool.false_ne_true hfalse.symm

/-- The orbit of a representative pair inside `queenDirectionPairs` under signed coordinate
permutations and independent sign changes. -/
noncomputable def signedQueenPairOrbitFinset (r : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Finset (Sym2 (Fin 3 → ℤ)) := by
  classical exact queenDirectionPairs.filter fun s ↦ SameSignedUnorderedPairOrbit s s(r.1, r.2)
/-- Definitional unfolding of `signedQueenPairOrbitFinset`. -/
theorem signedQueenPairOrbitFinset_def (r : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    signedQueenPairOrbitFinset r = by
      classical
      exact queenDirectionPairs.filter fun s ↦ SameSignedUnorderedPairOrbit s s(r.1, r.2) := rfl

private lemma tablePairReps9_mem_queenDirectionPairs :
    ∀ r ∈ tablePairReps9, r.1 ∈ queenDirections ∧ r.2 ∈ queenDirections ∧ r.1 ≠ r.2 := by decide

/-- Under signed coordinate permutations and independent sign changes, the 78 unordered
distinct pairs in `queenDirections` partition into 9 pairwise disjoint nonempty orbits represented
by `tablePairReps9`. -/
theorem queenDirectionPairs_signed_orbit_partition :
    (by classical exact (tablePairReps9.image signedQueenPairOrbitFinset).card) = 9 ∧
    (∀ r ∈ tablePairReps9, (signedQueenPairOrbitFinset r).Nonempty) ∧
    (∀ r₁ ∈ tablePairReps9, ∀ r₂ ∈ tablePairReps9, r₁ ≠ r₂ →
      Disjoint (signedQueenPairOrbitFinset r₁) (signedQueenPairOrbitFinset r₂)) ∧
    (by classical exact (tablePairReps9.image signedQueenPairOrbitFinset).biUnion id) =
      queenDirectionPairs := by
  classical
  have hpart := finite_orbit_partition queenDirectionPairs tablePairReps9
    signedQueenPairOrbitFinset
    (fun r _ s hs ↦ by rw [signedQueenPairOrbitFinset_def, Finset.mem_filter] at hs; exact hs.1)
    (fun r hr ↦ ⟨s(r.1, r.2), by
      obtain ⟨h1, h2, h12⟩ := tablePairReps9_mem_queenDirectionPairs r hr
      rw [signedQueenPairOrbitFinset_def, Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_offDiag.mpr ⟨h1, h2, h12⟩, rfl⟩,
        sameSignedUnorderedPairOrbit_equivalence.refl _⟩⟩)
    (fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [Finset.disjoint_left]; intro s hs₁ hs₂
      rw [signedQueenPairOrbitFinset_def, Finset.mem_filter] at hs₁ hs₂
      exact hne (tablePairReps9_signed_orbit_pairwise_distinct r₁ hr₁ r₂ hr₂
        (sameSignedUnorderedPairOrbit_equivalence.trans
          (sameSignedUnorderedPairOrbit_equivalence.symm hs₁.2) hs₂.2)))
    (fun s hs ↦ by
      obtain ⟨r, hr, hrel⟩ := queenDirectionPairs_signed_orbit_cover s hs
      exact ⟨r, hr, by rw [signedQueenPairOrbitFinset_def, Finset.mem_filter]; exact ⟨hs, hrel⟩⟩)
  rw [tablePairReps9_card] at hpart; exact hpart

/-- Explicit coordinate-permutation equivalence between `((1, 1, 1), (1, 1, 0))` and
`((1, 1, 1), (0, 1, 1))`. -/
theorem samePairOrbit_example_perm :
    SamePairOrbit (![1, 1, 1], ![1, 1, 0]) (![1, 1, 1], ![0, 1, 1]) := by
  refine ⟨(Equiv.swap 0 2, fun _ ↦ 1), Or.inl ⟨?_, ?_⟩⟩ <;>
    · ext i; fin_cases i <;> simp [signedPermAct_apply, Equiv.swap_apply_of_ne_of_ne]

/-! ### Prototype Line Classification and Exact Orthogonality Counts -/

/-- Part 1 of the prototype line classification: for every odd `n`, any nonzero frequency
`a` with `2 ≤ queenMu n a` lies on at least one of the 25 prototype lines in `prototypeLines n`. -/
theorem prototypes_mem (n : ℕ) (hodd : Odd n)
    {a : Fin 3 → ZMod n} (ha0 : a ≠ 0) (hmu : 2 ≤ queenMu n a) :
    ∃ L ∈ prototypeLines n, a ∈ L := by
  rcases eq_or_ne a 0 with rfl | _
  · exact False.elim (ha0 rfl)
  · rw [queenMu_def] at hmu; obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hmu
    rw [Finset.mem_filter] at hu hv
    have hunv : u ≠ -v := by
      intro h; obtain ⟨hvcube, hv0⟩ := queenDirections_mem_cube v hv.1
      rcases queenDirections_opposite_pair v hvcube hv0 with ⟨_, hnv⟩ | ⟨_, hv'⟩
      · exact hnv (h ▸ hu.1)
      · exact hv' hv.1
    obtain ⟨r, hr, g, hg⟩ := orderedNonOppositeCubePairs_orbit_cover
      (by rw [nonzeroCubeVecs_def]; exact Finset.mem_union_left _ hu.1)
      (by rw [nonzeroCubeVecs_def]; exact Finset.mem_union_left _ hv.1) huv hunv
    let b : Fin 3 → ZMod n := signedPermAct (ZMod n) g a
    have hbu : b ⬝ᵥ castVec n (signedPermAct ℤ g u) = 0 := by
      rw [castVec_signedPermAct, signedPermAct_dotProduct, hu.2]
    have hbv : b ⬝ᵥ castVec n (signedPermAct ℤ g v) = 0 := by
      rw [castVec_signedPermAct, signedPermAct_dotProduct, hv.2]
    obtain ⟨hb_mem, hline_mem⟩ := tablePairReps_solution n hodd hr (a := b)
      (by rcases hg with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1, hbu]
          · rw [← h2, hbv])
      (by rcases hg with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2, hbv]
          · rw [← h1, hbu])
    obtain ⟨L', hL', hmap⟩ := signedPermAct_mem_prototypeLines n (signedPermInv g) hline_mem
    refine ⟨L', hL', ?_⟩; rw [← signedPermAct_inv (ZMod n) g a]; exact hmap b hb_mem

private def minorDet (u w : Fin 3 → ℤ) (i j : Fin 3) : ℤ := u i * w j - u j * w i
private def allowedMinors : Finset ℤ := {-4, -3, -2, -1, 1, 2, 3, 4}
private def isAllowedMinor (m : ℤ) : Bool :=
  m == -4 || m == -3 || m == -2 || m == -1 || m == 1 || m == 2 || m == 3 || m == 4
private lemma mem_allowedMinors_of_bool {m : ℤ} (h : isAllowedMinor m = true) :
    m ∈ allowedMinors := by
  simp only [isAllowedMinor, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
private def prototypeVecsA : List Vec3 :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
   (0, 1, 1), (0, 1, -1), (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
private def prototypeVecsB : List Vec3 :=
  [(1, 1, 2), (1, -1, 2), (1, 1, -2), (1, -1, -2), (1, 2, 1), (1, 2, -1),
   (1, -2, 1), (1, -2, -1), (2, 1, 1), (2, 1, -1), (2, -1, 1), (2, -1, -1)]
private def prototypeVecsList : List Vec3 := prototypeVecsA ++ prototypeVecsB
private lemma prototypeVecsList_ok :
    ∀ u ∈ prototypeGens, prototypeVecsList.any (· == toVec3 u) = true := by decide
private def hasAllowedMinorVec3 (u w : Vec3) : Bool :=
  ([0, 1, 2] : List (Fin 3)).any fun i ↦
    ([0, 1, 2] : List (Fin 3)).any fun j ↦
      isAllowedMinor (get3 u i * get3 w j - get3 u j * get3 w i)
private def checkMinorVec3 (xs ys : List Vec3) : Bool :=
  xs.all fun u ↦ ys.all fun w ↦ (u == w) || hasAllowedMinorVec3 u w
private lemma checkMinorVec3_spec {xs ys : List Vec3} (h : checkMinorVec3 xs ys = true)
    {xu xw : Vec3} (hxu : xu ∈ xs) (hxw : xw ∈ ys) (hne : xu ≠ xw) :
    hasAllowedMinorVec3 xu xw = true := by
  simp only [checkMinorVec3, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact (h xu hxu xw hxw).resolve_left hne
private lemma prototypeGens_minor_A :
    checkMinorVec3 prototypeVecsA prototypeVecsList = true := by decide
private lemma prototypeGens_minor_B :
    checkMinorVec3 prototypeVecsB prototypeVecsList = true := by decide
private lemma prototypeGens_exists_minor {u w : Fin 3 → ℤ}
    (hu : u ∈ prototypeGens) (hw : w ∈ prototypeGens) (huw : u ≠ w) :
    ∃ i j : Fin 3, minorDet u w i j ∈ allowedMinors := by
  obtain ⟨xu, hxu, hxueq⟩ := List.any_eq_true.mp (prototypeVecsList_ok u hu)
  obtain ⟨xw, hxw, hxweq⟩ := List.any_eq_true.mp (prototypeVecsList_ok w hw)
  rw [beq_iff_eq] at hxueq hxweq
  have huw' : xu ≠ xw := fun h ↦ huw (toVec3_inj (hxueq.symm.trans (h.trans hxweq)))
  have hmin : hasAllowedMinorVec3 (toVec3 u) (toVec3 w) = true := by
    rw [← hxueq, ← hxweq]; simp only [prototypeVecsList, List.mem_append] at hxu
    rcases hxu with huA | huB
    · exact checkMinorVec3_spec prototypeGens_minor_A huA hxw huw'
    · exact checkMinorVec3_spec prototypeGens_minor_B huB hxw huw'
  simp only [hasAllowedMinorVec3, List.any_eq_true, get3_toVec3] at hmin
  rcases hmin with ⟨i, _, j, _, hij⟩; exact ⟨i, j, mem_allowedMinors_of_bool hij⟩
private lemma three_mul_eq_zero_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) {x : ZMod n}
    (hx : 3 * x = 0) : x = 0 := by
  have : NeZero n := ⟨by rintro rfl; exact h3 (dvd_zero 3)⟩
  have h3x : ((3 * x.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hx]
  rw [ZMod.natCast_eq_zero_iff] at h3x; rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left h3x
private lemma one_ne_zero_of_five_le {n : ℕ} (hn : 5 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h; rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos h; omega
private lemma mul_allowedMinor_ne_zero {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {c : ZMod n} (hc : c ≠ 0) {m : ℤ} (hm : m ∈ allowedMinors) :
    c * (m : ZMod n) ≠ 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := one_ne_zero_of_five_le hn
  have h2 : ∀ x : ZMod n, 2 * x = 0 → x = 0 := fun x hx ↦ two_mul_eq_zero_of_odd hodd hx
  have h3z : ∀ x : ZMod n, 3 * x = 0 → x = 0 := fun x hx ↦ three_mul_eq_zero_of_not_dvd h3 hx
  simp only [allowedMinors, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> apply hc
  · exact h2 _ (h2 _ (by linear_combination -h))
  · exact h3z _ (by linear_combination -h)
  · exact h2 _ (by linear_combination -h)
  · linear_combination -h
  · linear_combination h
  · exact h2 _ (by linear_combination h)
  · exact h3z _ (by linear_combination h)
  · exact h2 _ (h2 _ (by linear_combination h))
private lemma span_castVec_inf_eq_bot {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {u w : Fin 3 → ℤ} (hu : u ∈ prototypeGens) (hw : w ∈ prototypeGens) (huw : u ≠ w) :
    Submodule.span (ZMod n) {castVec n u} ⊓ Submodule.span (ZMod n) {castVec n w} = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx.2 with ⟨d, hd⟩
  obtain ⟨i, j, hij⟩ := prototypeGens_exists_minor hu hw huw
  have hi : c * (u i : ZMod n) = d * (w i : ZMod n) := by
    simpa [Pi.smul_apply, smul_eq_mul, castVec_apply] using congrArg (· i) hd.symm
  have hj : c * (u j : ZMod n) = d * (w j : ZMod n) := by
    simpa [Pi.smul_apply, smul_eq_mul, castVec_apply] using congrArg (· j) hd.symm
  have hcm : c * (minorDet u w i j : ZMod n) = 0 := by
    simp only [minorDet, Int.cast_sub, Int.cast_mul]
    linear_combination (w j : ZMod n) * hi - (w i : ZMod n) * hj
  have hc0 : c = 0 := by by_contra hc; exact mul_allowedMinor_ne_zero hn hodd h3 hc hij hcm
  simp [hc0]
private lemma prototypeGens_exists_coord_allowed :
    ∀ u ∈ prototypeGens, ∃ i : Fin 3, u i ∈ allowedMinors := by decide
private lemma smul_castVec_eq_zero {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {u : Fin 3 → ℤ} (hu : u ∈ prototypeGens) {c : ZMod n} (hc : c • castVec n u = 0) :
    c = 0 := by
  obtain ⟨i, hi⟩ := prototypeGens_exists_coord_allowed u hu
  have hci : c * (u i : ZMod n) = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, castVec_apply] using congrArg (· i) hc
  by_contra hc0; exact mul_allowedMinor_ne_zero hn hodd h3 hc0 hi hci
private lemma span_castVec_injOn (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Set.InjOn (fun u ↦ Submodule.span (ZMod n) {castVec n u}) prototypeGens := by
  intro u hu w hw heq; by_contra huw; dsimp only at heq
  have hmem : castVec n u ∈ Submodule.span (ZMod n) {castVec n u} :=
    Submodule.subset_span (Set.mem_singleton _)
  have hmem_inf :
      castVec n u ∈
        Submodule.span (ZMod n) {castVec n u} ⊓ Submodule.span (ZMod n) {castVec n w} :=
    ⟨hmem, heq ▸ hmem⟩
  rw [span_castVec_inf_eq_bot hn hodd h3 hu hw huw, Submodule.mem_bot] at hmem_inf
  exact one_ne_zero_of_five_le hn
    (smul_castVec_eq_zero hn hodd h3 hu (by simpa using hmem_inf))
private lemma card_of_mem_gens {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {s : Finset (Fin 3 → ℤ)} (hs : s ⊆ prototypeGens)
    {lines : Finset (Submodule (ZMod n) (Fin 3 → ZMod n))}
    (hmem : ∀ L : Submodule (ZMod n) (Fin 3 → ZMod n),
      L ∈ lines ↔ ∃ w ∈ s, Submodule.span (ZMod n) {castVec n w} = L) :
    lines.card = s.card := by
  classical
  have heq : lines = s.image fun w ↦ Submodule.span (ZMod n) {castVec n w} := by ext L; simp [hmem]
  rw [heq, Finset.card_image_of_injOn ((span_castVec_injOn n hn hodd h3).mono hs)]
private lemma disjoint_of_mem_gens {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {s t : Finset (Fin 3 → ℤ)} (hs : s ⊆ prototypeGens) (ht : t ⊆ prototypeGens)
    (hdisj : Disjoint s t)
    {lines₁ lines₂ : Finset (Submodule (ZMod n) (Fin 3 → ZMod n))}
    (hm₁ : ∀ L : Submodule (ZMod n) (Fin 3 → ZMod n),
      L ∈ lines₁ ↔ ∃ w ∈ s, Submodule.span (ZMod n) {castVec n w} = L)
    (hm₂ : ∀ L : Submodule (ZMod n) (Fin 3 → ZMod n),
      L ∈ lines₂ ↔ ∃ w ∈ t, Submodule.span (ZMod n) {castVec n w} = L) :
    Disjoint lines₁ lines₂ := by
  rw [Finset.disjoint_left]; intro L hL₁ hL₂
  rcases (hm₁ L).mp hL₁ with ⟨u, hu, rfl⟩; rcases (hm₂ _).mp hL₂ with ⟨w, hw, heq⟩
  exact Finset.disjoint_left.mp hdisj hu
    ((span_castVec_injOn n hn hodd h3 (hs hu) (ht hw) heq.symm) ▸ hw)

/-- For `n ≥ 5` odd with `3 ∤ n`, there are exactly 3 coordinate axis lines. -/
theorem card_axisLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (axisLines n).card = 3 := by
  rw [card_of_mem_gens hn hodd h3 (by decide) (mem_axisLines_iff n)]; decide

/-- For `n ≥ 5` odd with `3 ∤ n`, there are exactly 6 face-diagonal lines. -/
theorem card_faceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (faceDiagLines n).card = 6 := by
  rw [card_of_mem_gens hn hodd h3 (by decide) (mem_faceDiagLines_iff n)]; decide

/-- For `n ≥ 5` odd with `3 ∤ n`, there are exactly 4 space-diagonal lines. -/
theorem card_spaceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (spaceDiagLines n).card = 4 := by
  rw [card_of_mem_gens hn hodd h3 (by decide) (mem_spaceDiagLines_iff n)]; decide

/-- For `n ≥ 5` odd with `3 ∤ n`, there are exactly 12 skew lines. -/
theorem card_skewLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (skewLines n).card = 12 := by
  rw [card_of_mem_gens hn hodd h3 (by decide) (mem_skewLines_iff n)]; decide

/-- For `n ≥ 5` odd with `3 ∤ n`, `axisLines n` and `faceDiagLines n` are disjoint. -/
theorem disjoint_axisLines_faceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Disjoint (axisLines n) (faceDiagLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_axisLines_iff n) (mem_faceDiagLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, `axisLines n` and `spaceDiagLines n` are disjoint. -/
theorem disjoint_axisLines_spaceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Disjoint (axisLines n) (spaceDiagLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_axisLines_iff n) (mem_spaceDiagLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, `axisLines n` and `skewLines n` are disjoint. -/
theorem disjoint_axisLines_skewLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Disjoint (axisLines n) (skewLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_axisLines_iff n) (mem_skewLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, `faceDiagLines n` and `spaceDiagLines n` are disjoint. -/
theorem disjoint_faceDiagLines_spaceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) : Disjoint (faceDiagLines n) (spaceDiagLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_faceDiagLines_iff n) (mem_spaceDiagLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, `faceDiagLines n` and `skewLines n` are disjoint. -/
theorem disjoint_faceDiagLines_skewLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Disjoint (faceDiagLines n) (skewLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_faceDiagLines_iff n) (mem_skewLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, `spaceDiagLines n` and `skewLines n` are disjoint. -/
theorem disjoint_spaceDiagLines_skewLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Disjoint (spaceDiagLines n) (skewLines n) :=
  disjoint_of_mem_gens hn hodd h3 (by decide) (by decide) (by decide)
    (mem_spaceDiagLines_iff n) (mem_skewLines_iff n)

/-- For `n ≥ 5` odd with `3 ∤ n`, there are exactly 25 prototype lines in `prototypeLines n`. -/
theorem card_prototypeLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (prototypeLines n).card = 25 := by
  classical rw [prototypeLines_def]
  have hd12 := disjoint_axisLines_faceDiagLines n hn hodd h3
  have hd12_3 : Disjoint (axisLines n ∪ faceDiagLines n) (spaceDiagLines n) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_axisLines_spaceDiagLines n hn hodd h3,
       disjoint_faceDiagLines_spaceDiagLines n hn hodd h3⟩
  have hd123_4 : Disjoint (axisLines n ∪ faceDiagLines n ∪ spaceDiagLines n) (skewLines n) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_axisLines_skewLines n hn hodd h3,
         disjoint_faceDiagLines_skewLines n hn hodd h3⟩,
       disjoint_spaceDiagLines_skewLines n hn hodd h3⟩
  rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, card_axisLines n hn hodd h3,
    card_faceDiagLines n hn hodd h3, card_spaceDiagLines n hn hodd h3,
    card_skewLines n hn hodd h3]

/-- For `n ≥ 5` odd with `3 ∤ n`, any two distinct lines in `prototypeLines n` intersect only at
`⊥`. -/
theorem prototypeLines_inf_eq_bot (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ∀ L₁ ∈ prototypeLines n, ∀ L₂ ∈ prototypeLines n, L₁ ≠ L₂ → L₁ ⊓ L₂ = ⊥ := by
  intro L₁ hL₁ L₂ hL₂ hne
  rcases (mem_prototypeLines_iff_gens n L₁).mp hL₁ with ⟨u, hu, rfl⟩
  rcases (mem_prototypeLines_iff_gens n L₂).mp hL₂ with ⟨w, hw, rfl⟩
  exact span_castVec_inf_eq_bot hn hodd h3 hu hw (fun h ↦ hne (by rw [h]))

/-- Every line `L ∈ prototypeLines n` has cardinality `n`. -/
theorem card_filter_mem_prototypeLine (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ prototypeLines n) :
    (Finset.univ.filter (· ∈ L)).card = n := by
  classical rcases (mem_prototypeLines_iff_gens n L).mp hL with ⟨w, hw, rfl⟩
  let f : ZMod n → (Fin 3 → ZMod n) := fun c ↦ c • castVec n w
  have hfinj : Function.Injective f := by
    intro c d hcd
    have hsub : (c - d) • castVec n w = 0 := by
      dsimp only [f] at hcd; rw [sub_smul, hcd, sub_self]
    exact sub_eq_zero.mp (smul_castVec_eq_zero hn hodd h3 hw hsub)
  have himg : (Finset.univ.filter (· ∈ Submodule.span (ZMod n) {castVec n w})) =
      (Finset.univ : Finset (ZMod n)).image f := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Submodule.mem_span_singleton, f]
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, ZMod.card]

/-- Every line `L ∈ prototypeLines n` contains exactly `n - 1` nonzero points. -/
theorem card_filter_mem_prototypeLine_ne_zero (n : ℕ) [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ prototypeLines n) :
    (Finset.univ.filter fun a : Fin 3 → ZMod n ↦ a ∈ L ∧ a ≠ 0).card = n - 1 := by
  classical
  have hfilt :
      (Finset.univ.filter fun a : Fin 3 → ZMod n ↦ a ∈ L ∧ a ≠ 0) =
        (Finset.univ.filter (· ∈ L)).erase 0 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨ha, ha0⟩ ↦ ⟨ha0, ha⟩, fun ⟨ha0, ha⟩ ↦ ⟨ha, ha0⟩⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, L.zero_mem⟩),
    card_filter_mem_prototypeLine n hn hodd h3 hL]

private def dotVec3 (v u : Fin 3 → ℤ) : ℤ := v 0 * u 0 + v 1 * u 1 + v 2 * u 2
private lemma dotProduct_eq_dotVec3 (v u : Fin 3 → ℤ) : v ⬝ᵥ u = dotVec3 v u := by
  simp [dotProduct, Fin.sum_univ_three, dotVec3]
private lemma queenMu_of_mem_orbitLines_vec3 {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {v : Fin 3 → ℤ} (k : ℕ)
    (hdots : ∀ u ∈ queenDirections, dotVec3 v u = 0 ∨ dotVec3 v u ∈ allowedMinors)
    (hcard : (queenDirections.filter fun u ↦ dotVec3 v u = 0).card = k)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ orbitLines n v)
    {a : Fin 3 → ZMod n} (ha : a ∈ L) (ha0 : a ≠ 0) :
    queenMu n a = k := by
  rw [mem_orbitLines] at hL; rcases hL with ⟨g, rfl⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
  have ha_eq :
      c • castVec n (signedPermAct ℤ g v) = signedPermAct (ZMod n) g (c • castVec n v) := by
    rw [castVec_signedPermAct, signedPermAct_smul]
  have hc0 : c ≠ 0 := by rintro rfl; exact ha0 (zero_smul (ZMod n) _)
  rw [ha_eq, queenMu_signedPermAct, queenMu_def, ← hcard]
  refine congrArg Finset.card (Finset.filter_congr fun u hu ↦ ?_)
  have hdot : (c • castVec n v) ⬝ᵥ castVec n u = c * ((dotVec3 v u : ℤ) : ZMod n) := by
    rw [← dotProduct_eq_dotVec3]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, castVec_apply, Fin.sum_univ_three,
      Int.cast_add, Int.cast_mul]; ring
  rw [hdot]
  constructor
  · intro hmul; by_contra hne0
    rcases hdots u hu with h0 | hmin
    · exact hne0 h0
    · exact mul_allowedMinor_ne_zero hn hodd h3 hc0 hmin hmul
  · intro h0; rw [h0, Int.cast_zero, mul_zero]

/-- For `n ≥ 5` odd with `3 ∤ n`, every nonzero point on a coordinate axis line has `queenMu`
equal to `4`. -/
theorem queenMu_of_mem_axisLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ axisLines n)
    {a : Fin 3 → ZMod n} (ha : a ∈ L) (ha0 : a ≠ 0) : queenMu n a = 4 :=
  queenMu_of_mem_orbitLines_vec3 hn hodd h3 4 (by decide) (by decide)
    ((mem_axisLines n L).mp hL) ha ha0

/-- For `n ≥ 5` odd with `3 ∤ n`, every nonzero point on a face-diagonal line has `queenMu`
equal to `4`. -/
theorem queenMu_of_mem_faceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ faceDiagLines n)
    {a : Fin 3 → ZMod n} (ha : a ∈ L) (ha0 : a ≠ 0) : queenMu n a = 4 :=
  queenMu_of_mem_orbitLines_vec3 hn hodd h3 4 (by decide) (by decide)
    ((mem_faceDiagLines n L).mp hL) ha ha0

/-- For `n ≥ 5` odd with `3 ∤ n`, every nonzero point on a space-diagonal line has `queenMu`
equal to `3`. -/
theorem queenMu_of_mem_spaceDiagLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ spaceDiagLines n)
    {a : Fin 3 → ZMod n} (ha : a ∈ L) (ha0 : a ≠ 0) : queenMu n a = 3 :=
  queenMu_of_mem_orbitLines_vec3 hn hodd h3 3 (by decide) (by decide)
    ((mem_spaceDiagLines n L).mp hL) ha ha0

/-- For `n ≥ 5` odd with `3 ∤ n`, every nonzero point on a skew line has `queenMu` equal to `2`. -/
theorem queenMu_of_mem_skewLines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {L : Submodule (ZMod n) (Fin 3 → ZMod n)} (hL : L ∈ skewLines n)
    {a : Fin 3 → ZMod n} (ha : a ∈ L) (ha0 : a ≠ 0) : queenMu n a = 2 :=
  queenMu_of_mem_orbitLines_vec3 hn hodd h3 2 (by decide) (by decide)
    ((mem_skewLines n L).mp hL) ha ha0

/-- For `n ≥ 5` odd with `3 ∤ n`, a nonzero frequency `a` lies on one of the 25 prototype lines
if and only if `2 ≤ queenMu n a`. -/
theorem mem_prototypeLines_iff_two_le_queenMu (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    {a : Fin 3 → ZMod n} (ha0 : a ≠ 0) :
    (∃ L ∈ prototypeLines n, a ∈ L) ↔ 2 ≤ queenMu n a := by
  constructor
  · rintro ⟨L, hL, ha⟩; rw [mem_prototypeLines] at hL
    rcases hL with hL | hL | hL | hL
    · rw [queenMu_of_mem_axisLines n hn hodd h3 hL ha ha0]; decide
    · rw [queenMu_of_mem_faceDiagLines n hn hodd h3 hL ha ha0]; decide
    · rw [queenMu_of_mem_spaceDiagLines n hn hodd h3 hL ha ha0]; decide
    · rw [queenMu_of_mem_skewLines n hn hodd h3 hL ha ha0]
  · exact prototypes_mem n hodd ha0

/-- Part 2 of the prototype line classification: for `n ≥ 5` odd with `3 ∤ n`, the 25 prototype
lines consist of 3 axis lines, 6 face-diagonal lines, 4 space-diagonal lines, and 12 skew lines,
pairwisely intersecting only at `⊥`, and their union minus `0` is the exact locus of nonzero
frequencies with `2 ≤ queenMu n a`. -/
theorem prototypes_lines (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    (axisLines n).card = 3 ∧ (faceDiagLines n).card = 6 ∧
    (spaceDiagLines n).card = 4 ∧ (skewLines n).card = 12 ∧ (prototypeLines n).card = 25 ∧
    (∀ L₁ ∈ prototypeLines n, ∀ L₂ ∈ prototypeLines n, L₁ ≠ L₂ → L₁ ⊓ L₂ = ⊥) ∧
    (∀ a : Fin 3 → ZMod n, a ≠ 0 → (2 ≤ queenMu n a ↔ ∃ L ∈ prototypeLines n, a ∈ L)) :=
  ⟨card_axisLines n hn hodd h3, card_faceDiagLines n hn hodd h3,
   card_spaceDiagLines n hn hodd h3, card_skewLines n hn hodd h3,
   card_prototypeLines n hn hodd h3, prototypeLines_inf_eq_bot n hn hodd h3,
   fun _ ha0 ↦ (mem_prototypeLines_iff_two_le_queenMu n hn hodd h3 ha0).symm⟩

/-- Boundary counterexample at `n = 1`: `1` is odd and not divisible by `3`, yet `(ZMod 1) ^ 3`
has only one submodule in total (`⊥`), so `prototypeLines 1` has cardinality `1` rather than
`25`, showing the necessity of `5 ≤ n`. -/
theorem prototypes_n1_counterexample :
    Odd 1 ∧ ¬ 3 ∣ 1 ∧ (prototypeLines 1).card = 1 ∧
      ∀ L : Finset (Submodule (ZMod 1) (Fin 3 → ZMod 1)), L.card ≤ 1 := by
  have hsub : Subsingleton (Submodule (ZMod 1) (Fin 3 → ZMod 1)) := by
    refine ⟨fun L₁ L₂ ↦ ?_⟩; ext x; have hx : x = 0 := Subsingleton.elim x 0; subst hx; simp
  have hcard_le : ∀ L : Finset (Submodule (ZMod 1) (Fin 3 → ZMod 1)), L.card ≤ 1 :=
    fun L ↦ Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  have hmem : Submodule.span (ZMod 1) {castVec 1 ![1, 0, 0]} ∈ prototypeLines 1 := by
    rw [mem_prototypeLines, mem_axisLines, mem_orbitLines]
    exact Or.inl ⟨signedPermId, by rw [signedPermAct_id]⟩
  exact ⟨odd_one, by decide,
    le_antisymm (hcard_le (prototypeLines 1)) (Finset.card_pos.mpr ⟨_, hmem⟩), hcard_le⟩

end Papers.arxiv_2604_03842
