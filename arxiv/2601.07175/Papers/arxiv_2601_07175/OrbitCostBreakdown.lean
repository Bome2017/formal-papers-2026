module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07175.Optimality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Generic Orbit Breakdown and Class-by-Class Matching Cost Decompositions

This module formalizes (under standard Lean axioms) the orbit-level distance invariance and
`6 / 6` split of generic Klein four-group orbits on `Hexagram = CubeVertex 6`, together with the
class-by-class edge count and Hamming-cost decompositions totaling `120` for
`reversePriorityMatching 6 _` and `96` for `k4OptimalMatching 6 _`.

## Main declarations

* `Papers.arxiv_2601_07175.classEdgeCount`,
  `Papers.arxiv_2601_07175.classMatchingCost`: Edge count and total Hamming cost restricted
  to edges whose endpoints satisfy a given vertex predicate.

## Main results

* `Papers.arxiv_2601_07175.hammingDist_cubeRev_smul`: Klein four-group invariance of
  reversal distance `hammingDist h (cubeRev h)`.
* `Papers.arxiv_2601_07175.card_genericDistTwoOrbits_hexagram`,
  `Papers.arxiv_2601_07175.card_genericDistFourOrbits_hexagram`: Partition of the `12`
  generic orbits into `6` orbits of reversal distance `2` and `6` orbits of reversal distance `4`.
* `Papers.arxiv_2601_07175.reversePriorityMatching_six_cost_breakdown`,
  `Papers.arxiv_2601_07175.k4OptimalMatching_six_cost_breakdown`: Exact class-by-class cost
  decompositions totaling `120` and `96`.

## Source correspondence

Formalizes the proof of Proposition 4.6 (`prop:k4hamming96`) and Corollary 4.10 (Cost Values) of
Radisic (`arXiv:2601.07175v3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-! ### Orbit Invariance and Generic Orbit Breakdown (Proposition 4.6) -/

private lemma kleinPermSubgroup_smul_cases' {n : ℕ}
    (g : kleinPermSubgroup n) (h : CubeVertex n) :
    g • h = h ∨ g • h = cubeComp h ∨ g • h = cubeRev h ∨ g • h = cubeCompRev h := by
  rcases g with ⟨g, hg⟩
  change g ∈ (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) at hg
  rw [kleinPermSubgroup_eq_set] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma hammingDist_cubeComp_cubeComp' {n : ℕ} (x y : CubeVertex n) :
    hammingDist (cubeComp x) (cubeComp y) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  simp only [cubeComp_apply, (Function.Involutive.injective flipBit_flipBit).ne_iff]

private lemma hammingDist_cubeComp_cubeRev' {n : ℕ} (h : CubeVertex n) :
    hammingDist (cubeComp h) (cubeRev (cubeComp h)) = hammingDist h (cubeRev h) := by
  rw [← cubeComp_cubeRev_comm, hammingDist_cubeComp_cubeComp']

private lemma hammingDist_cubeRev_cubeRev' {n : ℕ} (h : CubeVertex n) :
    hammingDist (cubeRev h) (cubeRev (cubeRev h)) = hammingDist h (cubeRev h) := by
  rw [cubeRev_involutive n h, hammingDist_comm]

private lemma hammingDist_cubeCompRev_cubeRev' {n : ℕ} (h : CubeVertex n) :
    hammingDist (cubeCompRev h) (cubeRev (cubeCompRev h)) = hammingDist h (cubeRev h) := by
  rw [cubeCompRev_def, hammingDist_cubeComp_cubeRev', hammingDist_cubeRev_cubeRev']

/-- The Klein four-group action preserves `hammingDist h (cubeRev h)`. -/
theorem hammingDist_cubeRev_smul {n : ℕ} (g : kleinPermSubgroup n) (h : CubeVertex n) :
    hammingDist (g • h) (cubeRev (g • h)) = hammingDist h (cubeRev h) := by
  rcases kleinPermSubgroup_smul_cases' g h with heq | heq | heq | heq <;> rw [heq]
  · exact hammingDist_cubeComp_cubeRev' h
  · exact hammingDist_cubeRev_cubeRev' h
  · exact hammingDist_cubeCompRev_cubeRev' h

/-- On `Hexagram`, `hammingDist h (cubeCompRev h)` is `2` when `hammingDist h (cubeRev h) = 4`,
and `4` when `hammingDist h (cubeRev h) = 2`. -/
theorem hammingDist_cubeCompRev_eq_of_dist_cubeRev {h : Hexagram} :
    (hammingDist h (cubeRev h) = 4 → hammingDist h (cubeCompRev h) = 2) ∧
    (hammingDist h (cubeRev h) = 2 → hammingDist h (cubeCompRev h) = 4) := by
  have hsum := hammingDist_cubeRev_add_cubeCompRev h
  constructor <;> intro hd <;> omega

private def k4One' (n : ℕ) : kleinPermSubgroup n :=
  ⟨1, (kleinPermSubgroup n).one_mem⟩

private def k4Comp' (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeCompPerm n, Subgroup.subset_closure (by simp)⟩

private def k4Rev' (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeRevPerm n, Subgroup.subset_closure (by simp)⟩

private def k4CompRev' (n : ℕ) : kleinPermSubgroup n :=
  ⟨cubeCompRevPerm n, by rw [← SetLike.mem_coe, kleinPermSubgroup_eq_set]; simp⟩

private def fin4EquivKleinAdd' : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | 0 => Multiplicative.ofAdd (0, 0)
    | 1 => Multiplicative.ofAdd (1, 0)
    | 2 => Multiplicative.ofAdd (0, 1)
    | 3 => Multiplicative.ofAdd (1, 1)
  invFun x :=
    if x.toAdd.1.val = 0 then
      if x.toAdd.2.val = 0 then 0 else 2
    else
      if x.toAdd.2.val = 0 then 1 else 3
  left_inv i := by
    fin_cases i <;> rfl
  right_inv x := by
    rcases Fin.exists_fin_two.mp ⟨x.toAdd.1, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨x.toAdd.2, rfl⟩ with h2 | h2
    · rw [show x = Multiplicative.ofAdd (0, 0) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (0, 1) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (1, 0) from Prod.ext h1 h2]; rfl
    · rw [show x = Multiplicative.ofAdd (1, 1) from Prod.ext h1 h2]; rfl

private lemma four_mul_card_orbits_eq' {n : ℕ} (hn : 2 ≤ n) (α : Type*)
    [Finite α] [MulAction (kleinPermSubgroup n) α] :
    4 * Nat.card (MulAction.orbitRel.Quotient (kleinPermSubgroup n) α) =
      Nat.card (MulAction.fixedBy α (k4One' n)) +
      Nat.card (MulAction.fixedBy α (k4Comp' n)) +
      Nat.card (MulAction.fixedBy α (k4Rev' n)) +
      Nat.card (MulAction.fixedBy α (k4CompRev' n)) := by
  classical
  let instFinAlpha : Fintype α := Fintype.ofFinite α
  let instFinMul : Fintype (Multiplicative (ZMod 2 × ZMod 2)) :=
    Fintype.ofEquiv (ZMod 2 × ZMod 2) Multiplicative.ofAdd
  let instFinK4 : Fintype (kleinPermSubgroup n) :=
    Fintype.ofEquiv (Multiplicative (ZMod 2 × ZMod 2)) (kleinMulEquiv n hn).toEquiv
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (kleinPermSubgroup n) α
  have hcardG : Fintype.card (kleinPermSubgroup n) = 4 := by
    rw [Fintype.card_congr (kleinMulEquiv n hn).toEquiv.symm,
      Fintype.card_congr Multiplicative.toAdd]
    decide
  rw [hcardG, mul_comm] at hburn
  rw [Fintype.sum_equiv (kleinMulEquiv n hn).toEquiv.symm _
    (fun x ↦ Fintype.card (MulAction.fixedBy α (kleinMulEquiv n hn x)))
    (fun g ↦ by simp)] at hburn
  rw [Fintype.sum_equiv fin4EquivKleinAdd'.symm _
    (fun i : Fin 4 ↦
      Fintype.card (MulAction.fixedBy α (kleinMulEquiv n hn (fin4EquivKleinAdd' i))))
    (fun x ↦ by simp)] at hburn
  rw [Fin.sum_univ_four] at hburn
  have h0 : kleinMulEquiv n hn (fin4EquivKleinAdd' 0) = k4One' n := Subtype.ext rfl
  have h1 : kleinMulEquiv n hn (fin4EquivKleinAdd' 1) = k4Comp' n := Subtype.ext rfl
  have h2 : kleinMulEquiv n hn (fin4EquivKleinAdd' 2) = k4Rev' n := Subtype.ext rfl
  have h3 : kleinMulEquiv n hn (fin4EquivKleinAdd' 3) = k4CompRev' n := Subtype.ext rfl
  simp only [h0, h1, h2, h3, ← Nat.card_eq_fintype_card] at hburn
  exact hburn.symm

private noncomputable def subMulActionOrbitEquiv' {G X : Type*} [Group G] [MulAction G X]
    (S : SubMulAction G X) :
    MulAction.orbitRel.Quotient G S ≃
      {q : MulAction.orbitRel.Quotient G X //
        ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ S} where
  toFun q :=
    Quotient.liftOn' q
      (fun x ↦ ⟨Quotient.mk'' (x : X), fun y hy ↦ by
        rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff] at hy
        rcases hy with ⟨g, rfl⟩
        exact S.smul_mem g x.2⟩)
      (fun x₁ x₂ h ↦ by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
        rcases h with ⟨g, rfl⟩
        exact Subtype.ext (MulAction.orbitRel.Quotient.quotient_smul_eq))
  invFun q :=
    have hmem : q.1.out ∈ S :=
      q.2 q.1.out (MulAction.orbitRel.Quotient.mem_orbit.mpr (@Quotient.out_eq' X _ q.1))
    Quotient.mk'' ⟨q.1.out, hmem⟩
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ x =>
    let qx : MulAction.orbitRel.Quotient G X := Quotient.mk'' (x : X)
    have hout : qx.out ∈ qx.orbit :=
      MulAction.orbitRel.Quotient.mem_orbit.mpr (@Quotient.out_eq' X _ qx)
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff] at hout
    rcases hout with ⟨g, hg⟩
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨g, Subtype.ext hg⟩
  right_inv q := by
    ext1
    exact @Quotient.out_eq' X _ q.1

private lemma isPalindrome_cubeComp_iff' {n : ℕ} (h : CubeVertex n) :
    IsPalindrome (cubeComp h) ↔ IsPalindrome h :=
  ⟨fun hp ↦ by simpa [cubeComp_involutive n h] using isPalindrome_cubeComp hp,
    isPalindrome_cubeComp⟩

private lemma isPalindrome_cubeRev_iff' {n : ℕ} (h : CubeVertex n) :
    IsPalindrome (cubeRev h) ↔ IsPalindrome h :=
  ⟨fun hp ↦ by_contra fun hnp ↦ not_isPalindrome_cubeRev hnp hp,
    fun hp ↦ by rwa [(isPalindrome_def h).mp hp]⟩

private lemma isAntiSymmetric_cubeComp_iff' {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric (cubeComp h) ↔ IsAntiSymmetric h :=
  ⟨fun ha ↦ by simpa [cubeComp_involutive n h] using isAntiSymmetric_cubeComp ha,
    isAntiSymmetric_cubeComp⟩

private lemma isAntiSymmetric_cubeRev_iff' {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric (cubeRev h) ↔ IsAntiSymmetric h :=
  ⟨fun ha ↦ by simpa [cubeRev_involutive n h] using isAntiSymmetric_cubeRev ha,
    isAntiSymmetric_cubeRev⟩

private def genericDistSubMulAction (d : ℕ) :
    SubMulAction (kleinPermSubgroup 6) Hexagram where
  carrier := {h | ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d}
  smul_mem' g h hg := by
    change ¬IsPalindrome (g • h) ∧ ¬IsAntiSymmetric (g • h) ∧
      hammingDist (g • h) (cubeRev (g • h)) = d
    change ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d at hg
    refine ⟨?_, ?_, (hammingDist_cubeRev_smul g h).trans hg.2.2⟩
    · rcases kleinPermSubgroup_smul_cases' g h with heq | heq | heq | heq <;> rw [heq]
      · exact hg.1
      · exact (isPalindrome_cubeComp_iff' h).not.mpr hg.1
      · exact not_isPalindrome_cubeRev hg.1
      · rw [cubeCompRev_def, isPalindrome_cubeComp_iff', isPalindrome_cubeRev_iff']
        exact hg.1
    · rcases kleinPermSubgroup_smul_cases' g h with heq | heq | heq | heq <;> rw [heq]
      · exact hg.2.1
      · exact (isAntiSymmetric_cubeComp_iff' h).not.mpr hg.2.1
      · exact (isAntiSymmetric_cubeRev_iff' h).not.mpr hg.2.1
      · rw [cubeCompRev_def, isAntiSymmetric_cubeComp_iff', isAntiSymmetric_cubeRev_iff']
        exact hg.2.1

private lemma card_fixedBy_eq_self' {G α : Type*} [Group G] [MulAction G α] (g : G)
    (hg : ∀ x : α, g • x = x) :
    Nat.card (MulAction.fixedBy α g) = Nat.card α :=
  Nat.card_congr
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, hg x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_fixedBy_eq_zero' {G α : Type*} [Group G] [MulAction G α] (g : G)
    (hg : ∀ x : α, g • x ≠ x) :
    Nat.card (MulAction.fixedBy α g) = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hg x hx⟩

private lemma card_genericDistOrbits_eq_six (d : ℕ)
    (hcard : (Finset.univ.filter fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d).card = 24) :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q,
        ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d} = 6 := by
  classical
  change Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
    ∀ x ∈ MulAction.orbitRel.Quotient.orbit q, x ∈ genericDistSubMulAction d} = 6
  rw [← Nat.card_congr (subMulActionOrbitEquiv' (genericDistSubMulAction d))]
  have hburn := four_mul_card_orbits_eq' (by omega : 2 ≤ 6) (genericDistSubMulAction d)
  have hcardS : Nat.card (genericDistSubMulAction d) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert hcard
    rfl
  have h1 : Nat.card (MulAction.fixedBy (genericDistSubMulAction d) (k4One' 6)) = 24 :=
    (card_fixedBy_eq_self' (k4One' 6) fun x ↦ Subtype.ext (one_smul _ x.1)).trans hcardS
  have h2 : Nat.card (MulAction.fixedBy (genericDistSubMulAction d) (k4Comp' 6)) = 0 :=
    card_fixedBy_eq_zero' (k4Comp' 6) fun x hx ↦
      cubeComp_ne_self (by omega : 1 ≤ 6) x.1 (congrArg Subtype.val hx)
  have h3 : Nat.card (MulAction.fixedBy (genericDistSubMulAction d) (k4Rev' 6)) = 0 :=
    card_fixedBy_eq_zero' (k4Rev' 6) fun x hx ↦
      x.2.1 ((isPalindrome_def x.1).mpr (congrArg Subtype.val hx))
  have h4 : Nat.card (MulAction.fixedBy (genericDistSubMulAction d) (k4CompRev' 6)) = 0 :=
    card_fixedBy_eq_zero' (k4CompRev' 6) fun x hx ↦
      x.2.2.1 ((isAntiSymmetric_iff_cubeRev_eq_cubeComp x.1).mpr
        ((cubeCompRev_eq_self_iff x.1).mp (congrArg Subtype.val hx)))
  omega

/-- There are `6` generic Klein four-group orbits on `Hexagram` with
`hammingDist h (cubeRev h) = 2`. -/
theorem card_genericDistTwoOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q,
        ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2} = 6 :=
  card_genericDistOrbits_eq_six 2 card_generic_distTwo_hexagram

/-- There are `6` generic Klein four-group orbits on `Hexagram` with
`hammingDist h (cubeRev h) = 4`. -/
theorem card_genericDistFourOrbits_hexagram :
    Nat.card {q : MulAction.orbitRel.Quotient (kleinPermSubgroup 6) Hexagram //
      ∀ h ∈ MulAction.orbitRel.Quotient.orbit q,
        ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4} = 6 :=
  card_genericDistOrbits_eq_six 4 card_generic_distFour_hexagram

/-- Number of edges of `M` whose endpoints both satisfy predicate `P`. -/
noncomputable def classEdgeCount (P : Hexagram → Prop)
    (M : Subgraph (⊤ : SimpleGraph Hexagram)) : ℕ := by
  classical
  exact matchingCost (fun u v ↦ if P u ∧ P v then 1 else 0)
    (fun u v ↦ by simp only [and_comm]) M

/-- Total Hamming cost of edges of `M` whose endpoints both satisfy predicate `P`. -/
noncomputable def classMatchingCost (P : Hexagram → Prop)
    (M : Subgraph (⊤ : SimpleGraph Hexagram)) : ℕ := by
  classical
  exact matchingCost (fun u v ↦ if P u ∧ P v then hammingDist u v else 0)
    (fun u v ↦ by simp only [and_comm, hammingDist_comm]) M

private lemma sym2_lift_ite_eq {α : Type*} (P : α → Prop)
    (w : α → α → ℕ) (hw : ∀ u v, w u v = w v u) (e : Sym2 α)
    (hdec : DecidableRel (fun u v ↦ P u ∧ P v))
    (P_edge : Sym2 α → Prop) [DecidablePred P_edge]
    (hPe : P_edge e ↔ ∀ h ∈ e, P h) :
    Sym2.lift ⟨fun u v ↦ @ite ℕ (P u ∧ P v) (hdec u v) (w u v) 0,
      fun u v ↦ by
        dsimp only
        by_cases h1 : P u ∧ P v
        · simp [h1, hw u v]
        · have h2 : ¬(P v ∧ P u) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h2]⟩ e =
      if P_edge e then Sym2.lift ⟨w, hw⟩ e else 0 := by
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  have hiff : P_edge s(u, v) ↔ P u ∧ P v := hPe.trans (by simp [Sym2.mem_iff])
  by_cases h1 : P u ∧ P v <;> by_cases h2 : P_edge s(u, v)
  · simp [h1, h2]
  · exact absurd (hiff.mpr h1) h2
  · exact absurd (hiff.mp h2) h1
  · simp [h1, h2]

/-- For any matching `M`, `classEdgeCount P M` equals the number of edges of `M` whose
endpoints both satisfy `P`. -/
theorem classEdgeCount_eq_card_filter (P : Hexagram → Prop)
    (M : Subgraph (⊤ : SimpleGraph Hexagram)) [Fintype M.spanningCoe.edgeSet]
    [DecidablePred fun e : Sym2 Hexagram ↦ ∀ h ∈ e, P h] :
    classEdgeCount P M =
      (M.spanningCoe.edgeFinset.filter fun e ↦ ∀ h ∈ e, P h).card := by
  rw [classEdgeCount, matchingCost_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sym2_lift_ite_eq P (fun _ _ ↦ 1) (fun _ _ ↦ rfl) e _ (fun e ↦ ∀ h ∈ e, P h) Iff.rfl]
  induction e using Sym2.ind with | _ u v =>
  simp

/-- For any matching `M`, `classMatchingCost P M` equals the Hamming cost summed over edges of
`M` whose endpoints both satisfy `P`. -/
theorem classMatchingCost_eq_sum_filter (P : Hexagram → Prop)
    (M : Subgraph (⊤ : SimpleGraph Hexagram)) [Fintype M.spanningCoe.edgeSet]
    [DecidablePred fun e : Sym2 Hexagram ↦ ∀ h ∈ e, P h] :
    classMatchingCost P M =
      ∑ e ∈ M.spanningCoe.edgeFinset.filter (fun e ↦ ∀ h ∈ e, P h),
        Sym2.lift ⟨hammingDist, hammingDist_comm⟩ e := by
  rw [classMatchingCost, matchingCost_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact sym2_lift_ite_eq P hammingDist hammingDist_comm e _
    (fun e ↦ ∀ h ∈ e, P h) Iff.rfl

private lemma two_mul_classEdgeCount_and_cost
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (P : Hexagram → Prop) [DecidablePred P]
    (hP_pres : ∀ h : Hexagram, P h → P (partnerOf hM h)) :
    2 * classEdgeCount P M = (Finset.univ.filter P).card ∧
    2 * classMatchingCost P M =
      ∑ h ∈ Finset.univ.filter P, hammingDist h (partnerOf hM h) := by
  have hP_iff : ∀ h : Hexagram, P h ↔ P (partnerOf hM h) := fun h ↦
    ⟨hP_pres h, fun hp ↦ by simpa [partnerOf_involutive hM h] using hP_pres (partnerOf hM h) hp⟩
  have h1 : 2 * classEdgeCount P M = (Finset.univ.filter P).card := by
    rw [classEdgeCount]
    classical
    rw [two_mul_matchingCost_eq_sum _ _ hM, Finset.card_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hp : P h
    · have hpp : P (partnerOf hM h) := (hP_iff h).mp hp
      simp [hp, hpp]
    · simp [hp]
  have h2 : 2 * classMatchingCost P M =
      ∑ h ∈ Finset.univ.filter P, hammingDist h (partnerOf hM h) := by
    rw [classMatchingCost]
    classical
    rw [two_mul_matchingCost_eq_sum _ _ hM, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hp : P h
    · have hpp : P (partnerOf hM h) := (hP_iff h).mp hp
      simp [hp, hpp]
    · simp [hp]
  exact ⟨h1, h2⟩

private lemma isOrbitMatching_pres_isPalindrome
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (h : Hexagram) (hp : IsPalindrome h) : IsPalindrome (partnerOf hM h) := by
  have horb := (isOrbitMatching_def M).mp hOrb h (partnerOf hM h) (partnerOf_spec hM h)
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with heq | heq | heq | heq <;> rw [heq]
  · exact hp
  · exact isPalindrome_cubeComp hp
  · exact (isPalindrome_cubeRev_iff' h).mpr hp
  · rw [cubeCompRev_def, isPalindrome_cubeComp_iff', isPalindrome_cubeRev_iff']
    exact hp

private lemma isOrbitMatching_pres_isAntiSymmetric
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (h : Hexagram) (ha : IsAntiSymmetric h) : IsAntiSymmetric (partnerOf hM h) := by
  have horb := (isOrbitMatching_def M).mp hOrb h (partnerOf hM h) (partnerOf_spec hM h)
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with heq | heq | heq | heq <;> rw [heq]
  · exact ha
  · exact isAntiSymmetric_cubeComp ha
  · exact isAntiSymmetric_cubeRev ha
  · rw [cubeCompRev_def]
    exact isAntiSymmetric_cubeComp (isAntiSymmetric_cubeRev ha)

private lemma isOrbitMatching_pres_genericDist
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (d : ℕ) (h : Hexagram)
    (hg : ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = d) :
    ¬IsPalindrome (partnerOf hM h) ∧ ¬IsAntiSymmetric (partnerOf hM h) ∧
      hammingDist (partnerOf hM h) (cubeRev (partnerOf hM h)) = d := by
  have horb := (isOrbitMatching_def M).mp hOrb h (partnerOf hM h) (partnerOf_spec hM h)
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with heq | heq | heq | heq <;> rw [heq]
  · exact hg
  · exact ⟨(isPalindrome_cubeComp_iff' h).not.mpr hg.1,
      (isAntiSymmetric_cubeComp_iff' h).not.mpr hg.2.1,
      (hammingDist_cubeComp_cubeRev' h).trans hg.2.2⟩
  · exact ⟨not_isPalindrome_cubeRev hg.1,
      (isAntiSymmetric_cubeRev_iff' h).not.mpr hg.2.1,
      (hammingDist_cubeRev_cubeRev' h).trans hg.2.2⟩
  · rw [cubeCompRev_def]
    refine ⟨?_, ?_, (hammingDist_cubeComp_cubeRev' (cubeRev h)).trans
      ((hammingDist_cubeRev_cubeRev' h).trans hg.2.2)⟩
    · rw [isPalindrome_cubeComp_iff', isPalindrome_cubeRev_iff']; exact hg.1
    · rw [isAntiSymmetric_cubeComp_iff', isAntiSymmetric_cubeRev_iff']; exact hg.2.1

private lemma classMatchingCost_eq_of_const
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (P : Hexagram → Prop) [DecidablePred P]
    (hP_pres : ∀ h : Hexagram, P h → P (partnerOf hM h))
    (m c : ℕ) (hcard : (Finset.univ.filter P).card = m)
    (hconst : ∀ h : Hexagram, P h → hammingDist h (partnerOf hM h) = c)
    (hmc : 2 * classMatchingCost P M = m * c → classMatchingCost P M = m * c / 2) :
    classMatchingCost P M = m * c / 2 := by
  have hk := (two_mul_classEdgeCount_and_cost hM P hP_pres).2
  have hsum : (∑ h ∈ Finset.univ.filter P, hammingDist h (partnerOf hM h)) = m * c := by
    have hcongr : (∑ h ∈ Finset.univ.filter P, hammingDist h (partnerOf hM h)) =
        ∑ _h ∈ Finset.univ.filter P, c :=
      Finset.sum_congr rfl fun h hh ↦ hconst h (Finset.mem_filter.mp hh).2
    rw [hcongr, Finset.sum_const, hcard, smul_eq_mul]
  rw [hsum] at hk
  exact hmc hk

private lemma orbitMatching_four_class_edge_counts
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) :
    classEdgeCount IsPalindrome M = 4 ∧
    classEdgeCount IsAntiSymmetric M = 4 ∧
    classEdgeCount (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧
      hammingDist h (cubeRev h) = 2) M = 12 ∧
    classEdgeCount (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧
      hammingDist h (cubeRev h) = 4) M = 12 := by
  have h1 := (two_mul_classEdgeCount_and_cost hM IsPalindrome
    (isOrbitMatching_pres_isPalindrome hM hOrb)).1
  have h2 := (two_mul_classEdgeCount_and_cost hM IsAntiSymmetric
    (isOrbitMatching_pres_isAntiSymmetric hM hOrb)).1
  have h3 := (two_mul_classEdgeCount_and_cost hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2)
    (isOrbitMatching_pres_genericDist hM hOrb 2)).1
  have h4 := (two_mul_classEdgeCount_and_cost hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4)
    (isOrbitMatching_pres_genericDist hM hOrb 4)).1
  rw [card_palindrome_hexagram] at h1
  rw [card_antiSymmetric_hexagram] at h2
  rw [card_generic_distTwo_hexagram] at h3
  rw [card_generic_distFour_hexagram] at h4
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Edge counts and Hamming-cost breakdown of `reversePriorityMatching 6 _` across the four
hexagram classes: `4` palindromic edges of distance `6` (`24`), `4` anti-symmetric edges of
distance `6` (`24`), `12` generic reversal-distance-`2` edges (`24`), and `12` generic
reversal-distance-`4` edges (`48`), totaling `24 + 24 + 72 = 120`. -/
theorem reversePriorityMatching_six_cost_breakdown :
    let M := reversePriorityMatching 6 (by omega)
    let gen2 := fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2
    let gen4 := fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4
    classEdgeCount IsPalindrome M = 4 ∧ classMatchingCost IsPalindrome M = 24 ∧
    classEdgeCount IsAntiSymmetric M = 4 ∧ classMatchingCost IsAntiSymmetric M = 24 ∧
    classEdgeCount gen2 M = 12 ∧ classMatchingCost gen2 M = 24 ∧
    classEdgeCount gen4 M = 12 ∧ classMatchingCost gen4 M = 48 ∧
    24 + 24 + (24 + 48) = matchingCost hammingDist hammingDist_comm M ∧
    matchingCost hammingDist hammingDist_comm M = 120 := by
  let M := reversePriorityMatching 6 (by omega)
  have hM := reversePriorityMatching_isPerfectMatching 6 (by omega)
  have hOrb := isOrbitMatching_reversePriorityMatching 6 (by omega)
  rcases orbitMatching_four_class_edge_counts hM hOrb with ⟨c1, c2, c3, c4⟩
  have m1 := classMatchingCost_eq_of_const hM IsPalindrome
    (isOrbitMatching_pres_isPalindrome hM hOrb) 8 6 card_palindrome_hexagram
    (fun h hp ↦ by
      rw [partnerOf_reversePriorityMatching, priorityPartner_of_isPalindrome hp,
        hammingDist_cubeComp])
    (fun h ↦ by omega)
  have m2 := classMatchingCost_eq_of_const hM IsAntiSymmetric
    (isOrbitMatching_pres_isAntiSymmetric hM hOrb) 8 6 card_antiSymmetric_hexagram
    (fun h ha ↦ by
      have hnp := not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha
      rw [partnerOf_reversePriorityMatching, priorityPartner_of_not_isPalindrome hnp,
        (hammingDist_cubeRev_eq_iff h).mpr ha])
    (fun h ↦ by omega)
  have m3 := classMatchingCost_eq_of_const hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2)
    (isOrbitMatching_pres_genericDist hM hOrb 2) 24 2 card_generic_distTwo_hexagram
    (fun h ⟨hnp, _, hd⟩ ↦ by
      rw [partnerOf_reversePriorityMatching, priorityPartner_of_not_isPalindrome hnp, hd])
    (fun h ↦ by omega)
  have m4 := classMatchingCost_eq_of_const hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4)
    (isOrbitMatching_pres_genericDist hM hOrb 4) 24 4 card_generic_distFour_hexagram
    (fun h ⟨hnp, _, hd⟩ ↦ by
      rw [partnerOf_reversePriorityMatching, priorityPartner_of_not_isPalindrome hnp, hd])
    (fun h ↦ by omega)
  refine ⟨c1, m1, c2, m2, c3, m3, c4, m4, ?_, matchingCost_reversePriorityMatching_six⟩
  rw [matchingCost_reversePriorityMatching_six]

/-- Edge counts and Hamming-cost breakdown of `k4OptimalMatching 6 _` across the four hexagram
classes: `4 * 6 + 4 * 6 + 12 * 2 + 12 * 2 = 96`. -/
theorem k4OptimalMatching_six_cost_breakdown :
    let M := k4OptimalMatching 6 (by omega)
    let gen2 := fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2
    let gen4 := fun h : Hexagram ↦
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4
    classEdgeCount IsPalindrome M = 4 ∧ classMatchingCost IsPalindrome M = 24 ∧
    classEdgeCount IsAntiSymmetric M = 4 ∧ classMatchingCost IsAntiSymmetric M = 24 ∧
    classEdgeCount gen2 M = 12 ∧ classMatchingCost gen2 M = 24 ∧
    classEdgeCount gen4 M = 12 ∧ classMatchingCost gen4 M = 24 ∧
    4 * 6 + 4 * 6 + 12 * 2 + 12 * 2 = matchingCost hammingDist hammingDist_comm M ∧
    matchingCost hammingDist hammingDist_comm M = 96 := by
  let M := k4OptimalMatching 6 (by omega)
  have hM := k4OptimalMatching_isPerfectMatching 6 (by omega)
  have hOrb := isOrbitMatching_k4OptimalMatching 6 (by omega)
  rcases orbitMatching_four_class_edge_counts hM hOrb with ⟨c1, c2, c3, c4⟩
  have m1 := classMatchingCost_eq_of_const hM IsPalindrome
    (isOrbitMatching_pres_isPalindrome hM hOrb) 8 6 card_palindrome_hexagram
    (fun h hp ↦ by
      rw [partnerOf_k4OptimalMatching, k4OptimalPartner_of_isPalindrome hp, hammingDist_cubeComp])
    (fun h ↦ by omega)
  have m2 := classMatchingCost_eq_of_const hM IsAntiSymmetric
    (isOrbitMatching_pres_isAntiSymmetric hM hOrb) 8 6 card_antiSymmetric_hexagram
    (fun h ha ↦ by
      rw [partnerOf_k4OptimalMatching, k4OptimalPartner_of_isAntiSymmetric ha,
        (hammingDist_cubeRev_eq_iff h).mpr ha])
    (fun h ↦ by omega)
  have m3 := classMatchingCost_eq_of_const hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 2)
    (isOrbitMatching_pres_genericDist hM hOrb 2) 24 2 card_generic_distTwo_hexagram
    (fun h ⟨hnp, hna, hd⟩ ↦ by
      have hkp : k4OptimalPartner h = cubeRev h := by simp [k4OptimalPartner_def, hnp, hna, hd]
      rw [partnerOf_k4OptimalMatching, hkp, hd])
    (fun h ↦ by omega)
  have m4 := classMatchingCost_eq_of_const hM
    (fun h ↦ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧ hammingDist h (cubeRev h) = 4)
    (isOrbitMatching_pres_genericDist hM hOrb 4) 24 2 card_generic_distFour_hexagram
    (fun h ⟨hnp, hna, hd⟩ ↦ by
      have hkp : k4OptimalPartner h = cubeCompRev h := by
        simp [k4OptimalPartner_def, hnp, hna, hd]
      rw [partnerOf_k4OptimalMatching, hkp, hammingDist_cubeCompRev_eq_of_dist_cubeRev.1 hd])
    (fun h ↦ by omega)
  refine ⟨c1, m1, c2, m2, c3, m3, c4, m4, ?_, matchingCost_k4OptimalMatching_six⟩
  rw [matchingCost_k4OptimalMatching_six]

end Papers.arxiv_2601_07175
