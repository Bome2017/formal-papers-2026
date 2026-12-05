module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.GiCHardnessSetup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 1 for `GiC` NP-Hardness: Bounding Clique Segments

This module proves **Claim 1** of **Theorem `thm:gec-NP-hardness`** (`main.tex:868-889`):
any degree-`Δ` caterpillar of cost `≤ W` on `(embedG G r)ᶜ` can be replaced by a layout `L`
with `L.HasMaxDegree Δ`, `graphCost (embedG G r)ᶜ L.toSimpleGraph ≤ W`, and
`numCliqueSegs L ≤ gicEll n + n + 3`.
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph

public section

/-- Degree of spine vertex `i` in `L.toSimpleGraph`, expressed purely in terms of `L.legs` and
the spine index so it requires no `DecidableRel` instance. -/
private noncomputable def spineDeg {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : ℕ :=
  (L.legs i).card + (if 0 < i.val then 1 else 0) + (if i.val + 1 < L.spine.length then 1 else 0)

private theorem reverse_segIdx_val {V : Type*} (L : CaterpillarLayout V) (x : V) :
    (L.reverse.segIdx x).val = L.spine.length - 1 - (L.segIdx x).val :=
  L.reverse_segIdx_val x

/-- Exact cost-change identity on `(embedG G r)ᶜ` when moving a clique leg `v` (`v.isRight = true`)
to segment `j`. -/
private theorem graphCost_compl_embedG_moveLeg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (L : CaterpillarLayout (V ⊕ Fin r))
    {v : V ⊕ Fin r} (hv : L.IsLeg v) (hv_cl : v.isRight = true) (j : Fin L.spine.length) :
    graphCost (embedG G r)ᶜ (L.moveLeg v hv j).toSimpleGraph +
        ∑ x ∈ Finset.univ.erase v, L.toSimpleGraph.dist v x =
      graphCost (embedG G r)ᶜ L.toSimpleGraph +
        ∑ x ∈ Finset.univ.erase v, (L.moveLeg v hv j).toSimpleGraph.dist v x := by
  classical
  have hdist_other : ∀ x y : V ⊕ Fin r, x ≠ v → y ≠ v →
      (L.moveLeg v hv j).toSimpleGraph.dist x y = L.toSimpleGraph.dist x y := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; simp [SimpleGraph.dist_self]
    · rw [(L.moveLeg v hv j).dist_toSimpleGraph hxy, L.dist_toSimpleGraph hxy]
      simp only [L.moveLeg_segIdx_of_ne hv j hx, L.moveLeg_segIdx_of_ne hv j hy,
        L.moveLeg_isLeg hv j]
  have hsplit : ∀ K : SimpleGraph (V ⊕ Fin r),
      2 * graphCost (embedG G r)ᶜ K =
        (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
          if (embedG G r)ᶜ.Adj x y then K.dist x y else 0) +
        2 * ∑ x ∈ Finset.univ.erase v, K.dist v x := by
    intro K
    rw [two_mul_graphCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hvrow : (∑ y : V ⊕ Fin r, if (embedG G r)ᶜ.Adj v y then K.dist v y else 0) =
        ∑ y ∈ Finset.univ.erase v, K.dist v y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hself : ¬(embedG G r)ᶜ.Adj v v := (embedG G r)ᶜ.loopless.irrefl v
      simp only [hself, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj := compl_embedG_adj_of_isRight (G := G) hv_cl (Finset.ne_of_mem_erase hy).symm
      simp only [hadj, ↓reduceIte]
    have hrest : (∑ x ∈ Finset.univ.erase v, ∑ y : V ⊕ Fin r,
          if (embedG G r)ᶜ.Adj x y then K.dist x y else 0) =
        (∑ x ∈ Finset.univ.erase v, K.dist v x) +
        ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
          if (embedG G r)ᶜ.Adj x y then K.dist x y else 0 := by
      have h1 : ∀ x ∈ Finset.univ.erase v,
          (∑ y : V ⊕ Fin r, if (embedG G r)ᶜ.Adj x y then K.dist x y else 0) =
          K.dist v x + ∑ y ∈ Finset.univ.erase v,
            if (embedG G r)ᶜ.Adj x y then K.dist x y else 0 := by
        intro x hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hadj := (compl_embedG_adj_of_isRight (G := G) hv_cl
          (Finset.ne_of_mem_erase hx).symm).symm
        simp only [hadj, ↓reduceIte, SimpleGraph.dist_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [hvrow, hrest]; ring
  have h1 := hsplit (L.moveLeg v hv j).toSimpleGraph
  have h2 := hsplit L.toSimpleGraph
  have hsame :
      (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
        if (embedG G r)ᶜ.Adj x y then (L.moveLeg v hv j).toSimpleGraph.dist x y else 0) =
      ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
        if (embedG G r)ᶜ.Adj x y then L.toSimpleGraph.dist x y else 0 :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      rw [hdist_other x y (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)]
  omega

/-- Exact cost bound on `(embedG G r)ᶜ` for `deleteZeroLegSpine` when `s_p` is a clique vertex. -/
private theorem graphCost_compl_embedG_deleteZeroLeg_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (L : CaterpillarLayout (V ⊕ Fin r))
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0)
    (hu_cl : (L.spineVert p).isRight = true) :
    let A := Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val < p.val
    let B_cl := Finset.univ.filter fun y : V ⊕ Fin r ↦ p.val < (L.segIdx y).val ∧ y.isRight = true
    graphCost (embedG G r)ᶜ (deleteZeroLegSpine L p hp h0).toSimpleGraph + A.card * B_cl.card ≤
      graphCost (embedG G r)ᶜ L.toSimpleGraph + A.card := by
  classical
  dsimp only
  set L' := deleteZeroLegSpine L p hp h0
  set u := L.spineVert p
  set A : Finset (V ⊕ Fin r) := Finset.univ.filter fun x ↦ (L.segIdx x).val < p.val
  set B_cl : Finset (V ⊕ Fin r) :=
    Finset.univ.filter fun y ↦ p.val < (L.segIdx y).val ∧ y.isRight = true
  have h2_new := two_mul_graphCost (embedG G r)ᶜ L'.toSimpleGraph
  have h2_old := two_mul_graphCost (embedG G r)ᶜ L.toSimpleGraph
  let term : SimpleGraph (V ⊕ Fin r) → V ⊕ Fin r → V ⊕ Fin r → ℕ :=
    fun K x y ↦ if (embedG G r)ᶜ.Adj x y then K.dist x y else 0
  have hpair_ineq : ∀ x y : V ⊕ Fin r,
      term L'.toSimpleGraph x y +
        (if (x ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ x ∈ B_cl) then 1 else 0) ≤
      term L.toSimpleGraph x y +
        (if (x = u ∧ y ∈ A) ∨ (y = u ∧ x ∈ A) then 1 else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hlo : ¬(embedG G r)ᶜ.Adj x x := (embedG G r)ᶜ.loopless.irrefl x
      have hnotA : ¬(x ∈ A ∧ x ∈ B_cl) := by
        simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [term, hlo, ↓reduceIte, hnotA, or_self, add_zero]
      exact Nat.zero_le _
    · have hd := deleteZeroLegSpine_dist L p hp h0 hxy
      change (if x = u then
          L'.toSimpleGraph.dist x y =
            L.toSimpleGraph.dist x y + if (L.segIdx y).val < p.val then 1 else 0
        else if y = u then
          L'.toSimpleGraph.dist x y =
            L.toSimpleGraph.dist x y + if (L.segIdx x).val < p.val then 1 else 0
        else
          L'.toSimpleGraph.dist x y +
            (if ((L.segIdx x).val < p.val ∧ p.val < (L.segIdx y).val) ∨
                ((L.segIdx y).val < p.val ∧ p.val < (L.segIdx x).val) then 1 else 0) =
          L.toSimpleGraph.dist x y) at hd
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte] at hd
        have hu_seg : (L.segIdx u).val = p.val := congrArg Fin.val (L.segIdx_spine p)
        have hnotAB : ¬((u ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ u ∈ B_cl)) := by
          simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and, hu_seg]; omega
        have hadj := compl_embedG_adj_of_isRight (G := G) hu_cl hxy
        simp only [term, hadj, ↓reduceIte, hnotAB, add_zero]
        by_cases hyA : y ∈ A
        · have hy_lt : (L.segIdx y).val < p.val := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hyA; exact hyA
          simp only [hy_lt, ↓reduceIte] at hd
          have hcond : (True ∧ y ∈ A) ∨ (y = u ∧ u ∈ A) := Or.inl ⟨trivial, hyA⟩
          simp only [hcond, ↓reduceIte]
          omega
        · have hy_nlt : ¬(L.segIdx y).val < p.val := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hyA; exact hyA
          simp only [hy_nlt, ↓reduceIte, add_zero] at hd
          omega
      · by_cases hyu : y = u
        · subst hyu
          simp only [hxu, ↓reduceIte] at hd
          have hu_seg : (L.segIdx u).val = p.val := congrArg Fin.val (L.segIdx_spine p)
          have hnotAB : ¬((x ∈ A ∧ u ∈ B_cl) ∨ (u ∈ A ∧ x ∈ B_cl)) := by
            simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and, hu_seg]; omega
          have hadj := (compl_embedG_adj_of_isRight (G := G) hu_cl (Ne.symm hxy)).symm
          simp only [term, hadj, ↓reduceIte, hnotAB, add_zero]
          by_cases hxA : x ∈ A
          · have hx_lt : (L.segIdx x).val < p.val := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA; exact hxA
            simp only [hx_lt, ↓reduceIte] at hd
            have hcond : (x = u ∧ u ∈ A) ∨ (True ∧ x ∈ A) := Or.inr ⟨trivial, hxA⟩
            simp only [hcond, ↓reduceIte]
            omega
          · have hx_nlt : ¬(L.segIdx x).val < p.val := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA; exact hxA
            simp only [hx_nlt, ↓reduceIte, add_zero] at hd
            omega
        · simp only [hxu, hyu, ↓reduceIte] at hd
          by_cases hAB : (x ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ x ∈ B_cl)
          · have hadj : (embedG G r)ᶜ.Adj x y := by
              rcases hAB with ⟨_, hyB⟩ | ⟨_, hxB⟩
              · simp only [B_cl, Finset.mem_filter, Finset.mem_univ, true_and] at hyB
                exact (compl_embedG_adj_of_isRight (G := G) hyB.2 (Ne.symm hxy)).symm
              · simp only [B_cl, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
                exact compl_embedG_adj_of_isRight (G := G) hxB.2 hxy
            have hcross : ((L.segIdx x).val < p.val ∧ p.val < (L.segIdx y).val) ∨
                ((L.segIdx y).val < p.val ∧ p.val < (L.segIdx x).val) := by
              rcases hAB with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
              · simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hyB
                exact Or.inl ⟨hxA, hyB.1⟩
              · simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and] at hyA hxB
                exact Or.inr ⟨hyA, hxB.1⟩
            simp only [term, hadj, hAB, ↓reduceIte]
            simp only [hcross, ↓reduceIte] at hd
            omega
          · simp only [term, hAB, ↓reduceIte, add_zero]
            split_ifs at hd ⊢ <;> omega
  have hsum_le :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, term L'.toSimpleGraph x y) +
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (x ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ x ∈ B_cl) then 1 else 0) ≤
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, term L.toSimpleGraph x y) +
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (x = u ∧ y ∈ A) ∨ (y = u ∧ x ∈ A) then 1 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpair_ineq x y
  have hbonus_eq :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (x ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ x ∈ B_cl) then 1 else 0) = 2 * (A.card * B_cl.card) := by
    have hdisj : ∀ x y : V ⊕ Fin r,
        (if (x ∈ A ∧ y ∈ B_cl) ∨ (y ∈ A ∧ x ∈ B_cl) then (1 : ℕ) else 0) =
        (if x ∈ A ∧ y ∈ B_cl then 1 else 0) + (if y ∈ A ∧ x ∈ B_cl then 1 else 0) := by
      intro x y
      have hnot : ¬((x ∈ A ∧ y ∈ B_cl) ∧ (y ∈ A ∧ x ∈ B_cl)) := by
        rintro ⟨h1, h2⟩
        simp only [A, B_cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬(P ∧ Q) →
          (if P ∨ Q then (1 : ℕ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) :=
        fun P Q _ _ h ↦ by by_cases hP : P <;> by_cases hQ : Q <;> simp_all
      exact hite _ _ hnot
    simp_rw [hdisj, Finset.sum_add_distrib]
    have hs1 : (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, if x ∈ A ∧ y ∈ B_cl then (1 : ℕ) else 0) =
        A.card * B_cl.card := by
      have hinner : ∀ x : V ⊕ Fin r,
          (∑ y : V ⊕ Fin r, if x ∈ A ∧ y ∈ B_cl then (1 : ℕ) else 0) =
          if x ∈ A then B_cl.card else 0 := fun x ↦ by
        by_cases hx : x ∈ A
        · simp only [hx, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
            mul_one]
          congr 1; ext y; simp
        · simp [hx]
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1; congr 1; ext x; simp
    have hs2 : (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, if y ∈ A ∧ x ∈ B_cl then (1 : ℕ) else 0) =
        A.card * B_cl.card := by
      rw [Finset.sum_comm]; exact hs1
    rw [hs1, hs2]; ring
  have hpen_eq :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (x = u ∧ y ∈ A) ∨ (y = u ∧ x ∈ A) then 1 else 0) = 2 * A.card := by
    have hu_notA : u ∉ A := by
      have hu_seg : (L.segIdx u).val = p.val := congrArg Fin.val (L.segIdx_spine p)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hu_seg]; omega
    have hdisj : ∀ x y : V ⊕ Fin r,
        (if (x = u ∧ y ∈ A) ∨ (y = u ∧ x ∈ A) then (1 : ℕ) else 0) =
        (if x = u ∧ y ∈ A then 1 else 0) + (if y = u ∧ x ∈ A then 1 else 0) := by
      intro x y
      have hnot : ¬((x = u ∧ y ∈ A) ∧ (y = u ∧ x ∈ A)) := by
        rintro ⟨h1, h2⟩; exact hu_notA (h1.1 ▸ h2.2)
      have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬(P ∧ Q) →
          (if P ∨ Q then (1 : ℕ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) :=
        fun P Q _ _ h ↦ by by_cases hP : P <;> by_cases hQ : Q <;> simp_all
      exact hite _ _ hnot
    simp_rw [hdisj, Finset.sum_add_distrib]
    have hs1 : (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, if x = u ∧ y ∈ A then (1 : ℕ) else 0) =
        A.card := by
      rw [Finset.sum_eq_single u]
      · simp only [true_and, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext y; simp
      · intro x _ hxu; simp [hxu]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hs2 : (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, if y = u ∧ x ∈ A then (1 : ℕ) else 0) =
        A.card := by
      rw [Finset.sum_comm]; exact hs1
    rw [hs1, hs2]; ring
  rw [hbonus_eq, hpen_eq] at hsum_le
  change 2 * graphCost (embedG G r)ᶜ L'.toSimpleGraph =
    ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, term L'.toSimpleGraph x y at h2_new
  change 2 * graphCost (embedG G r)ᶜ L.toSimpleGraph =
    ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, term L.toSimpleGraph x y at h2_old
  omega

/-- Exact distance sum identity for moving a leg `v` from segment `p` to segment `q` (`p < q`)
when every segment strictly between `p` and `q` has size `Δ - 1`. -/
private theorem sum_dist_moveLeg_symmetric {V : Type*} [Fintype V] [DecidableEq V]
    (L : CaterpillarLayout V) {Δ : ℕ} {v : V} (hv : L.IsLeg v)
    {p q : Fin L.spine.length} (hpv : L.segIdx v = p) (hpq : p.val < q.val)
    (hmid : ∀ t : Fin L.spine.length, p.val < t.val → t.val < q.val →
      (L.segVerts t).card = Δ - 1) :
    let X_L := (Finset.univ.filter fun x : V ↦ (L.segIdx x).val ≤ p.val).card
    let X_R := (Finset.univ.filter fun x : V ↦ q.val ≤ (L.segIdx x).val).card
    (∑ x ∈ Finset.univ.erase v, (L.moveLeg v hv q).toSimpleGraph.dist v x) +
        (q.val - p.val) * X_R =
      (∑ x ∈ Finset.univ.erase v, L.toSimpleGraph.dist v x) +
        (q.val - p.val) * (X_L - 1) := by
  classical
  dsimp only
  have hdist_old : ∀ x ∈ Finset.univ.erase v,
      L.toSimpleGraph.dist v x =
        Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ)) + 1 + if L.IsLeg x then 1 else 0 := by
    intro x hx
    rw [L.dist_toSimpleGraph (Finset.ne_of_mem_erase hx).symm]
    simp only [hpv, hv, ↓reduceIte]
  have hdist_new : ∀ x ∈ Finset.univ.erase v,
      (L.moveLeg v hv q).toSimpleGraph.dist v x =
        Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ)) + 1 + if L.IsLeg x then 1 else 0 := by
    intro x hx
    have hne : v ≠ x := (Finset.ne_of_mem_erase hx).symm
    rw [(L.moveLeg v hv q).dist_toSimpleGraph hne]
    simp only [L.moveLeg_segIdx_self, L.moveLeg_segIdx_of_ne hv q hne.symm,
      L.moveLeg_isLeg hv q, hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hdist_new, Finset.sum_congr rfl hdist_old]
  simp_rw [Finset.sum_add_distrib]
  suffices hseg_eq :
      (∑ x ∈ Finset.univ.erase v, Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ))) +
        (q.val - p.val) * (Finset.univ.filter fun x : V ↦ q.val ≤ (L.segIdx x).val).card =
      (∑ x ∈ Finset.univ.erase v, Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ))) +
        (q.val - p.val) *
          ((Finset.univ.filter fun x : V ↦ (L.segIdx x).val ≤ p.val).card - 1) by
    omega
  let A_e := (Finset.univ.erase v).filter fun x : V ↦ (L.segIdx x).val ≤ p.val
  let M_e := (Finset.univ.erase v).filter fun x : V ↦
    p.val < (L.segIdx x).val ∧ (L.segIdx x).val < q.val
  let C_e := (Finset.univ.erase v).filter fun x : V ↦ q.val ≤ (L.segIdx x).val
  have hpart : ∀ f : V → ℕ,
      ∑ x ∈ Finset.univ.erase v, f x = (∑ x ∈ A_e, f x) + (∑ x ∈ M_e, f x) + ∑ x ∈ C_e, f x := by
    intro f
    have hu : Finset.univ.erase v = (A_e ∪ M_e) ∪ C_e := by
      ext x
      simp only [A_e, M_e, C_e, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        by_cases h1 : (L.segIdx x).val ≤ p.val
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : (L.segIdx x).val < q.val
          · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
          · exact Or.inr ⟨hx, by omega⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (A_e ∪ M_e) C_e := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A_e, M_e, C_e, Finset.mem_union, Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    have hd2 : Disjoint A_e M_e := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A_e, M_e, Finset.mem_filter] at hx1 hx2
      omega
    rw [hu, Finset.sum_union hd1, Finset.sum_union hd2]
  rw [hpart, hpart]
  have hA_card : A_e.card = (Finset.univ.filter fun x : V ↦ (L.segIdx x).val ≤ p.val).card - 1 := by
    have hset : A_e = (Finset.univ.filter fun x : V ↦ (L.segIdx x).val ≤ p.val).erase v := by
      ext x; simp [A_e, and_comm]
    rw [hset, Finset.card_erase_of_mem (by simp [hpv])]
  have hC_card : C_e.card = (Finset.univ.filter fun x : V ↦ q.val ≤ (L.segIdx x).val).card := by
    have hset : C_e = Finset.univ.filter fun x : V ↦ q.val ≤ (L.segIdx x).val := by
      ext x
      simp only [C_e, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; rw [hpv] at h; omega, h⟩⟩
    rw [hset]
  have hA_diff : ∑ x ∈ A_e, Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ)) =
      (∑ x ∈ A_e, Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ))) +
        (q.val - p.val) * A_e.card := by
    have hpt : ∀ x ∈ A_e, Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ)) =
        Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ)) + (q.val - p.val) := by
      intro x hx
      simp only [A_e, Finset.mem_filter] at hx
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hC_diff :
      (∑ x ∈ C_e, Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ))) +
          (q.val - p.val) * C_e.card =
        ∑ x ∈ C_e, Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ)) := by
    have hpt : ∀ x ∈ C_e, Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ)) =
        Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ)) + (q.val - p.val) := by
      intro x hx
      simp only [C_e, Finset.mem_filter] at hx
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_eq : ∑ x ∈ M_e, Int.natAbs ((q.val : ℤ) - ((L.segIdx x).val : ℤ)) =
      ∑ x ∈ M_e, Int.natAbs ((p.val : ℤ) - ((L.segIdx x).val : ℤ)) := by
    let S_mid := Finset.univ.filter fun t : Fin L.spine.length ↦ p.val < t.val ∧ t.val < q.val
    have hfib : ∀ f : Fin L.spine.length → ℕ,
        ∑ x ∈ M_e, f (L.segIdx x) = ∑ t ∈ S_mid, f t * (Δ - 1) := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := L.segIdx) (s := M_e) (t := S_mid)]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hset : M_e.filter (fun x : V ↦ L.segIdx x = t) = L.segVerts t := by
          ext x
          simp only [M_e, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            L.mem_segVerts]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h
            exact ⟨⟨fun heq ↦ by subst heq; rw [hpv] at h; have := congrArg Fin.val h; omega,
              by rw [h]; exact ht⟩, h⟩
        rw [hset]
        calc
          ∑ x ∈ L.segVerts t, f (L.segIdx x)
            = ∑ _x ∈ L.segVerts t, f t :=
                Finset.sum_congr rfl fun x hx ↦ by rw [(L.mem_segVerts t x).mp hx]
          _ = (L.segVerts t).card * f t := by simp
          _ = f t * (Δ - 1) := by rw [hmid t ht.1 ht.2, mul_comm]
      · intro x hx
        simp only [M_e, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
    rw [hfib (fun t ↦ Int.natAbs ((q.val : ℤ) - (t.val : ℤ))),
      hfib (fun t ↦ Int.natAbs ((p.val : ℤ) - (t.val : ℤ)))]
    refine Finset.sum_bij (fun t ht ↦ ⟨p.val + q.val - t.val, by
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have := q.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro b hb
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨p.val + q.val - b.val, by have := q.isLt; omega⟩, ?_,
        Fin.ext (by dsimp only; omega)⟩
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro t ht
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      congr 1; dsimp only; omega
  rw [hA_card] at hA_diff
  rw [hC_card] at hC_diff
  omega

/-- Oriented impossibility of two consecutive non-full clique segments `p < q` with
`X_L(p) ≤ X_R(q)` in a lexicographically minimal layout `L`. -/
private theorem no_consecutive_nonfull_oriented {V : Type*} [Fintype V]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (G : SimpleGraph V) (r : ℕ)
    {L : CaterpillarLayout (V ⊕ Fin r)} (hmax : L.HasMaxDegree Δ)
    (hmin : ∀ L' : CaterpillarLayout (V ⊕ Fin r), L'.HasMaxDegree Δ →
      graphCost (embedG G r)ᶜ L.toSimpleGraph * (Fintype.card (V ⊕ Fin r) + 1) + L.spine.length ≤
      graphCost (embedG G r)ᶜ L'.toSimpleGraph * (Fintype.card (V ⊕ Fin r) + 1) +
        L'.spine.length)
    {p q : Fin L.spine.length} (hpq : p.val < q.val)
    (hcl_all : ∀ t : Fin L.spine.length, p.val ≤ t.val → t.val ≤ q.val → IsCliqueSeg L t)
    (hp_nf : spineDeg L p < Δ)
    (hq_nf : spineDeg L q < Δ)
    (hmid_full : ∀ t : Fin L.spine.length, p.val < t.val → t.val < q.val → spineDeg L t = Δ)
    (hXL_le : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val).card ≤
      (Finset.univ.filter fun x : V ⊕ Fin r ↦ q.val ≤ (L.segIdx x).val).card) : False := by
  classical
  set N := Fintype.card (V ⊕ Fin r)
  have hsp : ∀ t : Fin L.spine.length, L.segIdx (L.spineVert t) = t := fun t ↦ L.segIdx_spine t
  have hmid_card : ∀ t : Fin L.spine.length, p.val < t.val → t.val < q.val →
      (L.segVerts t).card = Δ - 1 := by
    intro t h1 h2
    have hfull := hmid_full t h1 h2
    unfold spineDeg at hfull
    have hseg := L.card_segVerts_eq_card_legs_add_one t
    have ha : (if 0 < t.val then 1 else 0) = 1 := by simp [show 0 < t.val by omega]
    have hb : (if t.val + 1 < L.spine.length then 1 else 0) = 1 := by
      have : t.val + 1 < L.spine.length := by have := q.isLt; omega
      simp [this]
    omega
  -- Case 1: segment p has at least one leg v → move v to q!
  by_cases hp_leg : 0 < (L.legs p).card
  · obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hp_leg
    have hv_seg : L.segIdx v = p := ((L.mem_legs p v).mp hv_mem).1
    have hv_isLeg : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr fun hsp' ↦
      ((L.mem_legs p v).mp hv_mem).2 (by rw [← hv_seg, (L.isSpine_iff v).mp hsp'])
    have hv_cl : v.isRight = true :=
      isCliqueSeg_iff.mp (hcl_all p le_rfl (by omega)) v hv_seg
    let L' := L.moveLeg v hv_isLeg q
    have hL'_max : L'.HasMaxDegree Δ := by
      rw [CaterpillarLayout.hasMaxDegree_iff] at hmax ⊢
      intro i
      have hlen_eq : L'.spine.length = L.spine.length := rfl
      let i0 : Fin L.spine.length := ⟨i.val, by have := i.isLt; omega⟩
      have hsp_v : L'.spineVert i = L.spineVert i0 := rfl
      by_cases hiq : i0 = q
      · have hsub : L'.legs i ⊆ insert v (L.legs i0) := by
          intro x hx
          rw [Finset.mem_insert]
          by_cases hxv : x = v
          · exact Or.inl hxv
          · right
            rw [CaterpillarLayout.mem_legs] at hx ⊢
            refine ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩
            have h1 := congrArg Fin.val hx.1
            have h2 := congrArg Fin.val (L.moveLeg_segIdx_of_ne hv_isLeg q hxv)
            exact h2.symm.trans h1
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        rw [hiq] at hcard
        unfold spineDeg at hq_nf
        have hi_val : i.val = q.val := congrArg Fin.val hiq
        change (L'.legs i).card + (if 0 < i.val then 1 else 0) +
          (if i.val + 1 < L'.spine.length then 1 else 0) ≤ Δ
        rw [hi_val, hlen_eq]; omega
      · have hsub : L'.legs i ⊆ L.legs i0 := by
          intro x hx
          rw [CaterpillarLayout.mem_legs] at hx ⊢
          have hxv : x ≠ v := fun heq ↦ by
            have h1 : (L'.segIdx v).val = i.val := by
              rw [← heq]; exact congrArg Fin.val hx.1
            have h2 : (L'.segIdx v).val = q.val :=
              congrArg Fin.val (L.moveLeg_segIdx_self hv_isLeg q)
            exact hiq (Fin.ext (by dsimp only [i0]; omega))
          refine ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩
          have h1 := congrArg Fin.val hx.1
          have h2 := congrArg Fin.val (L.moveLeg_segIdx_of_ne hv_isLeg q hxv)
          exact h2.symm.trans h1
        have hcard := Finset.card_le_card hsub
        have hle := hmax i0
        change (L'.legs i).card + (if 0 < i.val then 1 else 0) +
          (if i.val + 1 < L'.spine.length then 1 else 0) ≤ Δ
        have hi_val : i.val = i0.val := rfl
        rw [hi_val, hlen_eq]; omega
    have hcost_eq := graphCost_compl_embedG_moveLeg_eq G r L hv_isLeg hv_cl q
    have hdist_eq := sum_dist_moveLeg_symmetric L hv_isLeg hv_seg hpq hmid_card
    dsimp only at hdist_eq
    have hv_in_XL : 1 ≤ (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val).card :=
      Finset.card_pos.mpr ⟨v, by simp [hv_seg]⟩
    have hmul_lt :
        (q.val - p.val) *
            ((Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val).card - 1) <
        (q.val - p.val) * (Finset.univ.filter fun x : V ⊕ Fin r ↦ q.val ≤ (L.segIdx x).val).card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hcost_lt : graphCost (embedG G r)ᶜ L'.toSimpleGraph <
        graphCost (embedG G r)ᶜ L.toSimpleGraph := by
      change graphCost (embedG G r)ᶜ (L.moveLeg v hv_isLeg q).toSimpleGraph < _
      omega
    have hmin_L' := hmin L' hL'_max
    have hlen_L' : L'.spine.length = L.spine.length := rfl
    have hbound : L.spine.length ≤ N := by
      have := L.sum_card_legs_add_spine_eq_card; omega
    have hlt_lex :
        graphCost (embedG G r)ᶜ L'.toSimpleGraph * (N + 1) + L'.spine.length <
        graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) + L.spine.length := by
      nlinarith
    omega
  · -- Segment p has 0 legs!
    have hp0 : (L.legs p).card = 0 := by omega
    have hp_lt : p.val + 1 < L.spine.length := by have := q.isLt; omega
    have hu_cl : (L.spineVert p).isRight = true :=
      isCliqueSeg_iff.mp (hcl_all p le_rfl (by omega)) (L.spineVert p) (hsp p)
    set L₁ := deleteZeroLegSpine L p hp_lt hp0
    have hL₁_len : L₁.spine.length = L.spine.length - 1 :=
      deleteZeroLegSpine_spine_length L p hp_lt hp0
    have hdel_le := graphCost_compl_embedG_deleteZeroLeg_le G r L p hp_lt hp0 hu_cl
    dsimp only at hdel_le
    change graphCost (embedG G r)ᶜ L₁.toSimpleGraph + _ ≤ _ at hdel_le
    -- Case 2 & 3: p = 0 OR q = p + 1 → L₁ itself satisfies HasMaxDegree Δ and cost L₁ ≤ cost L!
    by_cases hcase23 : p.val = 0 ∨ q.val = p.val + 1
    · have hL₁_max : L₁.HasMaxDegree Δ := by
        rw [CaterpillarLayout.hasMaxDegree_iff] at hmax ⊢
        intro j
        rw [deleteZeroLegSpine_legs_card]
        have hlen := hL₁_len
        by_cases hlt : j.val < p.val
        · simp only [hlt, ↓reduceDIte]
          have hj := hmax ⟨j.val, by omega⟩
          dsimp only at hj
          have h1 : (if j.val + 1 < L₁.spine.length then 1 else 0) ≤
              if j.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
          omega
        · by_cases heq : j.val = p.val
          · simp only [heq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
            rcases hcase23 with hpz | hqp
            · have hj := hmax ⟨p.val + 1, hp_lt⟩
              dsimp only at hj
              have h1 : (if 0 < p.val then 1 else 0) = 0 := by
                have : ¬0 < p.val := by omega
                simp [this]
              have h2 : (if 0 < p.val + 1 then 1 else 0) = 1 := by simp
              have h3 : (if p.val + 1 < L₁.spine.length then 1 else 0) =
                  if p.val + 1 + 1 < L.spine.length then 1 else 0 := by
                split_ifs <;> omega
              omega
            · have hq_eq : (⟨p.val + 1, hp_lt⟩ : Fin L.spine.length) = q := Fin.ext hqp.symm
              rw [hq_eq]
              unfold spineDeg at hq_nf
              have h1 : (if 0 < p.val then 1 else 0) ≤ if 0 < q.val then 1 else 0 := by
                split_ifs <;> omega
              have h2 : (if p.val + 1 < L₁.spine.length then 1 else 0) =
                  if q.val + 1 < L.spine.length then 1 else 0 := by
                split_ifs <;> omega
              omega
          · simp only [hlt, heq, ↓reduceDIte, ↓reduceIte]
            have hj := hmax ⟨j.val + 1, by have := j.isLt; omega⟩
            dsimp only at hj
            have h1 : (if 0 < j.val then 1 else 0) ≤ if 0 < j.val + 1 then 1 else 0 := by
              split_ifs <;> omega
            have h2 : (if j.val + 1 < L₁.spine.length then 1 else 0) =
                if j.val + 1 + 1 < L.spine.length then 1 else 0 := by
              split_ifs <;> omega
            omega
      have hcost_le : graphCost (embedG G r)ᶜ L₁.toSimpleGraph ≤
          graphCost (embedG G r)ᶜ L.toSimpleGraph := by
        have hBcl_ge : 1 ≤ (Finset.univ.filter fun y : V ⊕ Fin r ↦
            p.val < (L.segIdx y).val ∧ y.isRight = true).card := by
          refine Finset.card_pos.mpr ⟨L.spineVert q, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsp]
          exact ⟨hpq, isCliqueSeg_iff.mp (hcl_all q (by omega) le_rfl) (L.spineVert q) (hsp q)⟩
        have hmul : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val < p.val).card * 1 ≤
            (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val < p.val).card *
              (Finset.univ.filter fun y : V ⊕ Fin r ↦
                p.val < (L.segIdx y).val ∧ y.isRight = true).card :=
          Nat.mul_le_mul_left _ hBcl_ge
        omega
      have hmin_L₁ := hmin L₁ hL₁_max
      have hlen_lt : L₁.spine.length < L.spine.length := by omega
      have hlt_lex :
          graphCost (embedG G r)ᶜ L₁.toSimpleGraph * (N + 1) + L₁.spine.length <
          graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) + L.spine.length := by
        nlinarith
      omega
    · -- Case 4: p ≥ 1 and q > p + 1 → Δ ≥ 3, p + 1 has ≥ 1 leg w; move w in L₁ to q - 1!
      have hp_pos : 1 ≤ p.val := by omega
      have hqp2 : p.val + 2 ≤ q.val := by omega
      have hΔ3 : 3 ≤ Δ := by
        unfold spineDeg at hp_nf
        have h1 : (if 0 < p.val then 1 else 0) = 1 := by simp [show 0 < p.val by omega]
        have h2 : (if p.val + 1 < L.spine.length then 1 else 0) = 1 := by simp [hp_lt]
        omega
      let p1 : Fin L.spine.length := ⟨p.val + 1, hp_lt⟩
      have hp1_legs : (L.legs p1).card = Δ - 2 := by
        have hseg := L.card_segVerts_eq_card_legs_add_one p1
        have hcard := hmid_card p1 (by dsimp only [p1]; omega) (by dsimp only [p1]; omega)
        omega
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (L.legs p1).card)
      have hw_seg : L.segIdx w = p1 := ((L.mem_legs p1 w).mp hw_mem).1
      have hw_isLeg : L.IsLeg w := (L.isLeg_iff_not_isSpine w).mpr fun hsp' ↦
        ((L.mem_legs p1 w).mp hw_mem).2 (by rw [← hw_seg, (L.isSpine_iff w).mp hsp'])
      have hw_cl : w.isRight = true :=
        isCliqueSeg_iff.mp (hcl_all p1 (by dsimp only [p1]; omega) (by dsimp only [p1]; omega))
          w hw_seg
      have hw_isLeg1 : L₁.IsLeg w :=
        (deleteZeroLegSpine_isLeg_iff L p hp_lt hp0 w).mpr (Or.inr hw_isLeg)
      let p_in1 : Fin L₁.spine.length := ⟨p.val, by omega⟩
      let q_in1 : Fin L₁.spine.length := ⟨q.val - 1, by have := q.isLt; omega⟩
      have hw_seg1 : L₁.segIdx w = p_in1 := by
        apply Fin.ext
        have hv := deleteZeroLegSpine_segIdx_val L p hp_lt hp0 w
        change (L₁.segIdx w).val = _ at hv
        rw [hv, hw_seg]
        dsimp only [p1, p_in1]
        have h1 : ¬p.val + 1 < p.val := by omega
        have h2 : p.val + 1 ≠ p.val := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      set L₂ := L₁.moveLeg w hw_isLeg1 q_in1
      have hL₂_len : L₂.spine.length = L.spine.length - 1 := hL₁_len
      have hL₂_max : L₂.HasMaxDegree Δ := by
        rw [CaterpillarLayout.hasMaxDegree_iff] at hmax ⊢
        intro i
        have hlen_eq : L₂.spine.length = L₁.spine.length := rfl
        let i1 : Fin L₁.spine.length := ⟨i.val, by have := i.isLt; omega⟩
        have hsp_v : L₂.spineVert i = L₁.spineVert i1 := rfl
        by_cases hiq : i1 = q_in1
        · have hsub : L₂.legs i ⊆ insert w (L₁.legs i1) := by
            intro x hx
            rw [Finset.mem_insert]
            by_cases hxw : x = w
            · exact Or.inl hxw
            · right
              rw [CaterpillarLayout.mem_legs] at hx ⊢
              refine ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩
              have h1 := congrArg Fin.val hx.1
              have h2 := congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hw_isLeg1 q_in1 hxw)
              exact h2.symm.trans h1
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have hq_legs := deleteZeroLegSpine_legs_card L p hp_lt hp0 q_in1
          change (L₁.legs q_in1).card = _ at hq_legs
          rw [hiq, hq_legs] at hcard
          have hn1 : ¬q_in1.val < p.val := by dsimp only [q_in1]; omega
          have hn2 : q_in1.val ≠ p.val := by dsimp only [q_in1]; omega
          simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte] at hcard
          have hqeq : (⟨q_in1.val + 1, by have := q_in1.isLt; omega⟩ : Fin L.spine.length) = q :=
            Fin.ext (by dsimp only [q_in1]; omega)
          rw [hqeq] at hcard
          unfold spineDeg at hq_nf
          have hi_val : i.val = q.val - 1 := by
            have := congrArg Fin.val hiq; dsimp only [i1, q_in1] at this; exact this
          change (L₂.legs i).card + (if 0 < i.val then 1 else 0) +
            (if i.val + 1 < L₂.spine.length then 1 else 0) ≤ Δ
          rw [hi_val, hL₂_len]
          have h1 : (if 0 < q.val - 1 then 1 else 0) = if 0 < q.val then 1 else 0 := by
            split_ifs <;> omega
          have h2 : (if q.val - 1 + 1 < L.spine.length - 1 then 1 else 0) =
              if q.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
          omega
        · by_cases hip : i1 = p_in1
          · have hsub : L₂.legs i ⊆ (L₁.legs i1).erase w := by
              intro x hx
              rw [Finset.mem_erase]
              rw [CaterpillarLayout.mem_legs] at hx
              have hxw : x ≠ w := fun heq ↦ by
                have h1 : (L₂.segIdx w).val = i.val := by
                  rw [← heq]; exact congrArg Fin.val hx.1
                have h2 : (L₂.segIdx w).val = q_in1.val :=
                  congrArg Fin.val (L₁.moveLeg_segIdx_self hw_isLeg1 q_in1)
                have h3 : i.val = p.val := by
                  have := congrArg Fin.val hip; dsimp only [i1, p_in1] at this; exact this
                dsimp only [q_in1] at h2; omega
              refine ⟨hxw, (L₁.mem_legs i1 x).mpr ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩⟩
              have h1 := congrArg Fin.val hx.1
              have h2 := congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hw_isLeg1 q_in1 hxw)
              exact h2.symm.trans h1
            have hw_in : w ∈ L₁.legs i1 := by
              rw [L₁.mem_legs, hip]
              exact ⟨hw_seg1, fun heq ↦ (L₁.isLeg_iff_not_isSpine w).mp hw_isLeg1
                (by rw [heq]; exact L₁.isSpine_spineVert p_in1)⟩
            have hcard := Finset.card_le_card hsub
            have hp_legs := deleteZeroLegSpine_legs_card L p hp_lt hp0 p_in1
            change (L₁.legs p_in1).card = _ at hp_legs
            rw [Finset.card_erase_of_mem hw_in, hip, hp_legs] at hcard
            dsimp only [p_in1] at hcard
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel] at hcard
            have hle := hmax p1
            change (L₂.legs i).card + (if 0 < i.val then 1 else 0) +
              (if i.val + 1 < L₂.spine.length then 1 else 0) ≤ Δ
            have hi_val : i.val = p.val := by
              have := congrArg Fin.val hip; dsimp only [i1, p_in1] at this; exact this
            rw [hi_val, hL₂_len]
            dsimp only [p1] at hle
            have ha : (if 0 < p.val then 1 else 0) ≤ if 0 < p.val + 1 then 1 else 0 := by
              split_ifs <;> omega
            have hb : (if p.val + 1 < L.spine.length - 1 then 1 else 0) =
                if p.val + 1 + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
            omega
          · have hsub : L₂.legs i ⊆ L₁.legs i1 := by
              intro x hx
              rw [CaterpillarLayout.mem_legs] at hx ⊢
              have hxw : x ≠ w := fun heq ↦ by
                have h1 : (L₂.segIdx w).val = i.val := by
                  rw [← heq]; exact congrArg Fin.val hx.1
                have h2 : (L₂.segIdx w).val = q_in1.val :=
                  congrArg Fin.val (L₁.moveLeg_segIdx_self hw_isLeg1 q_in1)
                exact hiq (Fin.ext (by dsimp only [i1, q_in1] at h2 ⊢; omega))
              refine ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩
              have h1 := congrArg Fin.val hx.1
              have h2 := congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hw_isLeg1 q_in1 hxw)
              exact h2.symm.trans h1
            have hcard := Finset.card_le_card hsub
            have hi1_legs := deleteZeroLegSpine_legs_card L p hp_lt hp0 i1
            change (L₁.legs i1).card = _ at hi1_legs
            rw [hi1_legs] at hcard
            have hne_p : i1.val ≠ p.val := fun h ↦ hip (Fin.ext h)
            change (L₂.legs i).card + (if 0 < i.val then 1 else 0) +
              (if i.val + 1 < L₂.spine.length then 1 else 0) ≤ Δ
            have hi_val : i.val = i1.val := rfl
            rw [hi_val, hL₂_len]
            by_cases hlt : i1.val < p.val
            · simp only [hlt, ↓reduceDIte] at hcard
              have hle := hmax ⟨i1.val, by omega⟩
              dsimp only at hle
              have hb : (if i1.val + 1 < L.spine.length - 1 then 1 else 0) ≤
                  if i1.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
              omega
            · simp only [hlt, hne_p, ↓reduceDIte, ↓reduceIte] at hcard
              have hle := hmax ⟨i1.val + 1, by have := i1.isLt; omega⟩
              dsimp only at hle
              have ha : (if 0 < i1.val then 1 else 0) ≤ if 0 < i1.val + 1 then 1 else 0 := by
                split_ifs <;> omega
              have hb : (if i1.val + 1 < L.spine.length - 1 then 1 else 0) =
                  if i1.val + 1 + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
              omega
      -- Now prove graphCost L₂ < graphCost L via Step 1 (hdel_le) + Step 2 (moveLeg w in L₁)!
      have hmid1_card : ∀ t : Fin L₁.spine.length, p_in1.val < t.val → t.val < q_in1.val →
          (L₁.segVerts t).card = Δ - 1 := by
        intro t h1 h2
        have ht_legs := deleteZeroLegSpine_legs_card L p hp_lt hp0 t
        change (L₁.legs t).card = _ at ht_legs
        rw [L₁.card_segVerts_eq_card_legs_add_one, ht_legs]
        have hn1 : ¬t.val < p.val := by dsimp only [p_in1] at h1; omega
        have hn2 : t.val ≠ p.val := by dsimp only [p_in1] at h1; omega
        simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]
        have hc := hmid_card ⟨t.val + 1, by have := t.isLt; omega⟩ (by dsimp only; omega)
          (by dsimp only [q_in1] at h2 ⊢; omega)
        rw [L.card_segVerts_eq_card_legs_add_one] at hc
        omega
      have hcost2_eq := graphCost_compl_embedG_moveLeg_eq G r L₁ hw_isLeg1 hw_cl q_in1
      change graphCost (embedG G r)ᶜ L₂.toSimpleGraph + _ =
        graphCost (embedG G r)ᶜ L₁.toSimpleGraph +
          ∑ x ∈ Finset.univ.erase w, L₂.toSimpleGraph.dist w x at hcost2_eq
      have hdist2_eq := sum_dist_moveLeg_symmetric L₁ hw_isLeg1 hw_seg1
        (by dsimp only [p_in1, q_in1]; omega) hmid1_card
      dsimp only at hdist2_eq
      change (∑ x ∈ Finset.univ.erase w, L₂.toSimpleGraph.dist w x) + _ = _ at hdist2_eq
      set A_L := Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val < p.val
      set C_L := Finset.univ.filter fun x : V ⊕ Fin r ↦ q.val ≤ (L.segIdx x).val
      set B_cl := Finset.univ.filter fun y : V ⊕ Fin r ↦
        p.val < (L.segIdx y).val ∧ y.isRight = true
      have hXL_eq_A1 : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val).card =
          A_L.card + 1 := by
        have hset : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val) =
            insert (L.spineVert p) A_L := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, A_L]
          constructor
          · intro hle
            by_cases hlt : (L.segIdx x).val < p.val
            · exact Or.inr hlt
            · exact Or.inl (deleteZeroLegSpine_eq_spineVert_of_segIdx_eq hp0 (Fin.ext (by omega)))
          · rintro (rfl | hlt)
            · rw [hsp p]
            · omega
        have hnotA : L.spineVert p ∉ A_L := by
          simp only [A_L, Finset.mem_filter, Finset.mem_univ, true_and, hsp]; omega
        rw [hset, Finset.card_insert_of_notMem hnotA]
      have hXR1_eq : (Finset.univ.filter fun x : V ⊕ Fin r ↦ q_in1.val ≤ (L₁.segIdx x).val).card =
          C_L.card := by
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, C_L, q_in1]
        rw [show L₁ = deleteZeroLegSpine L p hp_lt hp0 from rfl, deleteZeroLegSpine_segIdx_val]
        split_ifs <;> omega
      have hXL1_eq : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L₁.segIdx x).val ≤ p_in1.val).card =
          A_L.card + Δ := by
        have hset : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L₁.segIdx x).val ≤ p_in1.val) =
            (A_L ∪ L.segVerts p1) ∪ {L.spineVert p} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, A_L, L.mem_segVerts, p_in1]
          rw [show L₁ = deleteZeroLegSpine L p hp_lt hp0 from rfl, deleteZeroLegSpine_segIdx_val]
          constructor
          · intro h
            split_ifs at h with h1 h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (deleteZeroLegSpine_eq_spineVert_of_segIdx_eq hp0 (Fin.ext h2))
            · exact Or.inl (Or.inr (Fin.ext (by dsimp only [p1]; omega)))
          · rintro ((h1 | h2) | rfl)
            · simp only [h1, ↓reduceIte]; omega
            · rw [h2]; dsimp only [p1]
              have hn1 : ¬p.val + 1 < p.val := by omega
              have hn2 : p.val + 1 ≠ p.val := by omega
              simp only [hn1, hn2, ↓reduceIte]; omega
            · rw [hsp p]; simp
        have hd1 : Disjoint A_L (L.segVerts p1) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [A_L, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          rw [L.mem_segVerts] at hx2
          have := congrArg Fin.val hx2; dsimp only [p1] at this; omega
        have hnot1 : L.spineVert p ∉ A_L ∪ L.segVerts p1 := by
          simp only [Finset.mem_union, A_L, Finset.mem_filter, Finset.mem_univ, true_and,
            L.mem_segVerts, hsp]
          rintro (h | h)
          · omega
          · have := congrArg Fin.val h; dsimp only [p1] at this; omega
        have hp1_card : (L.segVerts p1).card = Δ - 1 :=
          hmid_card p1 (by dsimp only [p1]; omega) (by dsimp only [p1]; omega)
        rw [hset, Finset.union_singleton, Finset.card_insert_of_notMem hnot1,
          Finset.card_union_of_disjoint hd1, hp1_card]
        omega
      have hBcl_lb : (q.val - p.val - 1) * (Δ - 1) + 1 ≤ B_cl.card := by
        let M_set := Finset.univ.filter fun x : V ⊕ Fin r ↦
          p.val < (L.segIdx x).val ∧ (L.segIdx x).val < q.val
        have hsub : insert (L.spineVert q) M_set ⊆ B_cl := by
          intro x hx
          simp only [Finset.mem_insert, M_set, B_cl, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx ⊢
          rcases hx with rfl | ⟨h1, h2⟩
          · rw [hsp q]
            exact ⟨hpq, isCliqueSeg_iff.mp (hcl_all q (by omega) le_rfl) _ (hsp q)⟩
          · exact ⟨h1, isCliqueSeg_iff.mp (hcl_all (L.segIdx x) (by omega) (by omega)) x rfl⟩
        have hnotM : L.spineVert q ∉ M_set := by
          simp only [M_set, Finset.mem_filter, Finset.mem_univ, true_and, hsp]; omega
        have hM_card : M_set.card = (q.val - p.val - 1) * (Δ - 1) := by
          let S_m := Finset.univ.filter fun t : Fin L.spine.length ↦ p.val < t.val ∧ t.val < q.val
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := L.segIdx)
            (s := M_set) (t := S_m)]
          · have hterm : ∀ t ∈ S_m,
                ∑ _x ∈ M_set.filter (fun x ↦ L.segIdx x = t), (1 : ℕ) = Δ - 1 := by
              intro t ht
              simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              have hset : M_set.filter (fun x ↦ L.segIdx x = t) = L.segVerts t := by
                ext x
                simp only [M_set, Finset.mem_filter, Finset.mem_univ, true_and, L.mem_segVerts]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact ht, h⟩⟩
              rw [hset, Finset.sum_const, smul_eq_mul, mul_one, hmid_card t ht.1 ht.2]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
            congr 1
            refine (Finset.card_bij (fun (t : Fin L.spine.length) _ ↦ t.val) ?_
              (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Nat.card_Ico (p.val + 1) q.val) |>.trans
              (by omega)
            · intro t ht
              simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              exact Finset.mem_Ico.mpr ⟨by omega, ht.2⟩
            · intro b hb
              rw [Finset.mem_Ico] at hb
              refine ⟨⟨b, by have := q.isLt; omega⟩, ?_, rfl⟩
              simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro x hx
            simp only [M_set, S_m, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotM, hM_card] at hle
        exact hle
      have hA_pos : 1 ≤ A_L.card :=
        Finset.card_pos.mpr ⟨L.spineVert ⟨0, by omega⟩, by
          simp only [A_L, Finset.mem_filter, Finset.mem_univ, true_and, hsp]
          omega⟩
      have hC_ge : A_L.card + 1 ≤ C_L.card := by omega
      have hd_eq : q_in1.val - p_in1.val = q.val - p.val - 1 := by
        dsimp only [p_in1, q_in1]; omega
      have hd_pos : 1 ≤ q.val - p.val - 1 := by omega
      rw [hXR1_eq, hXL1_eq, hd_eq] at hdist2_eq
      have hcost1_bound :
          graphCost (embedG G r)ᶜ L₁.toSimpleGraph + A_L.card * ((q.val - p.val - 1) * (Δ - 1)) ≤
          graphCost (embedG G r)ᶜ L.toSimpleGraph := by
        have hmul : A_L.card * ((q.val - p.val - 1) * (Δ - 1) + 1) ≤ A_L.card * B_cl.card :=
          Nat.mul_le_mul_left _ hBcl_lb
        have hmul2 : A_L.card * ((q.val - p.val - 1) * (Δ - 1) + 1) =
            A_L.card * ((q.val - p.val - 1) * (Δ - 1)) + A_L.card := by ring
        omega
      have hcost2_lt : graphCost (embedG G r)ᶜ L₂.toSimpleGraph <
          graphCost (embedG G r)ᶜ L.toSimpleGraph := by
        have hdiff_pos : (q.val - p.val - 1) * (A_L.card + Δ - 1) <
            A_L.card * ((q.val - p.val - 1) * (Δ - 1)) + (q.val - p.val - 1) * C_L.card := by
          have h1 : A_L.card * ((q.val - p.val - 1) * (Δ - 1)) =
              (q.val - p.val - 1) * (A_L.card * (Δ - 1)) := by ring
          rw [h1, ← Nat.mul_add]
          refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
          have h3 : A_L.card + (Δ - 1) ≤ A_L.card * (Δ - 1) + 1 := by
            cases hA : A_L.card with
            | zero => omega
            | succ a =>
              cases hD : Δ with
              | zero => omega
              | succ d =>
                cases d with
                | zero => omega
                | succ d' =>
                  simp only [Nat.add_sub_cancel]
                  have : (a + 1) * (d' + 1) + 1 = a * d' + (a + 1) + (d' + 1) := by ring
                  omega
          omega
        omega
      have hmin_L₂ := hmin L₂ hL₂_max
      have hlt_lex :
          graphCost (embedG G r)ᶜ L₂.toSimpleGraph * (N + 1) + L₂.spine.length <
          graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) + L.spine.length := by
        have hlen_lt : L₂.spine.length < L.spine.length := by omega
        have hcost_mul : graphCost (embedG G r)ᶜ L₂.toSimpleGraph * (N + 1) ≤
            graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      omega

/-- **Claim 1 of Theorem `thm:gec-NP-hardness`** (`main.tex:868-889`):
if `C₀` is a degree-`Δ` caterpillar on `V ⊕ Fin r` (`r = gicR Δ n`) with
`graphCost (embedG G r)ᶜ C₀ ≤ W`, then there exists a layout `L` with `L.HasMaxDegree Δ`,
`graphCost (embedG G r)ᶜ L.toSimpleGraph ≤ W`, and `numCliqueSegs L ≤ gicEll n + n + 3`. -/
theorem claim1_le_clique_segments {V : Type*} [Fintype V] {Δ W : ℕ} (hΔ : 2 ≤ Δ)
    (G : SimpleGraph V) {C₀ : SimpleGraph (V ⊕ Fin (gicR Δ (Fintype.card V)))}
    (hC₀ : IsDegreeCaterpillar Δ C₀)
    (hW : graphCost (embedG G (gicR Δ (Fintype.card V)))ᶜ C₀ ≤ W) :
    ∃ L : CaterpillarLayout (V ⊕ Fin (gicR Δ (Fintype.card V))),
      L.HasMaxDegree Δ ∧
      graphCost (embedG G (gicR Δ (Fintype.card V)))ᶜ L.toSimpleGraph ≤ W ∧
      numCliqueSegs L ≤ gicEll (Fintype.card V) + Fintype.card V + 3 := by
  classical
  set n := Fintype.card V
  set ℓ := gicEll n
  set r := gicR Δ n
  set N := Fintype.card (V ⊕ Fin r)
  let obj : CaterpillarLayout (V ⊕ Fin r) → ℕ :=
    fun L ↦ graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) + L.spine.length
  obtain ⟨L₀, hL₀_eq⟩ :=
    CaterpillarLayout.exists_layout_of_isCaterpillar (isDegreeCaterpillar_iff.mp hC₀).1
  have hL₀_max : L₀.HasMaxDegree Δ := by
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro j
    rw [← L₀.degree_toSimpleGraph_spineVert j, hL₀_eq]
    exact (isDegreeCaterpillar_iff.mp hC₀).2 _
  have hne : (obj '' {L : CaterpillarLayout (V ⊕ Fin r) | L.HasMaxDegree Δ}).Nonempty :=
    ⟨obj L₀, L₀, hL₀_max, rfl⟩
  obtain ⟨L, hL_max_mem, hL_obj⟩ := Nat.sInf_mem hne
  have hL_max : L.HasMaxDegree Δ := hL_max_mem
  have hL_min : ∀ L' : CaterpillarLayout (V ⊕ Fin r), L'.HasMaxDegree Δ → obj L ≤ obj L' := by
    intro L' hL'
    rw [hL_obj]
    exact Nat.sInf_le ⟨L', hL', rfl⟩
  have hL_cost : graphCost (embedG G r)ᶜ L.toSimpleGraph ≤ W := by
    have hle := hL_min L₀ hL₀_max
    have hL₀_len : L₀.spine.length ≤ N := by
      have hcard := L₀.sum_card_legs_add_spine_eq_card
      change (∑ i, (L₀.legs i).card) + L₀.spine.length = N at hcard
      omega
    dsimp only [obj] at hle
    change graphCost (embedG G r)ᶜ L.toSimpleGraph * (N + 1) + L.spine.length ≤
      graphCost (embedG G r)ᶜ L₀.toSimpleGraph * (N + 1) + L₀.spine.length at hle
    have hW' : graphCost (embedG G r)ᶜ L₀.toSimpleGraph ≤ W := by
      rw [hL₀_eq]; exact hW
    by_contra hgt
    have h1 : graphCost (embedG G r)ᶜ L₀.toSimpleGraph + 1 ≤
        graphCost (embedG G r)ᶜ L.toSimpleGraph := by omega
    nlinarith
  refine ⟨L, hL_max, hL_cost, ?_⟩
  let bad : Finset (Fin L.spine.length) :=
    Finset.univ.filter fun j ↦ IsCliqueSeg L j ∧ spineDeg L j < Δ
  have hsep : ∀ p q : Fin L.spine.length, p ∈ bad → q ∈ bad → p.val < q.val →
      ∃ t : Fin L.spine.length, p.val < t.val ∧ t.val < q.val ∧ ¬IsCliqueSeg L t := by
    intro p q hp hq hpq
    by_contra hall
    push Not at hall
    have hex_q' : ∃ m : ℕ, ∃ hm : m < L.spine.length, p.val < m ∧
        (⟨m, hm⟩ : Fin L.spine.length) ∈ bad := ⟨q.val, q.isLt, hpq, hq⟩
    let qVal := Nat.find hex_q'
    obtain ⟨hq'_lt, hpq', hq'_bad⟩ := Nat.find_spec hex_q'
    let q' : Fin L.spine.length := ⟨qVal, hq'_lt⟩
    have hq'_le : q'.val ≤ q.val := Nat.find_min' hex_q' ⟨q.isLt, hpq, hq⟩
    have hcl_all : ∀ t : Fin L.spine.length, p.val ≤ t.val → t.val ≤ q'.val → IsCliqueSeg L t := by
      intro t h1 h2
      by_cases htp : t.val = p.val
      · have : t = p := Fin.ext htp; rw [this]; exact (Finset.mem_filter.mp hp).2.1
      · by_cases htq : t.val = q.val
        · have : t = q := Fin.ext htq; rw [this]; exact (Finset.mem_filter.mp hq).2.1
        · exact hall t (by omega) (by omega)
    have hmid_full : ∀ t : Fin L.spine.length, p.val < t.val → t.val < q'.val →
        spineDeg L t = Δ := by
      intro t h1 h2
      have hnot_bad : ¬(∃ hm : t.val < L.spine.length, p.val < t.val ∧
          (⟨t.val, hm⟩ : Fin L.spine.length) ∈ bad) := Nat.find_min hex_q' h2
      have hge : Δ ≤ spineDeg L t := by
        by_contra hlt
        refine hnot_bad ⟨t.isLt, h1, ?_⟩
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_t : (⟨t.val, t.isLt⟩ : Fin L.spine.length) = t := Fin.ext rfl
        rw [heq_t]
        exact ⟨hcl_all t (by omega) (by omega), by omega⟩
      have hle : spineDeg L t ≤ Δ := (L.hasMaxDegree_iff Δ).mp hL_max t
      omega
    have hp_nf : spineDeg L p < Δ := (Finset.mem_filter.mp hp).2.2
    have hq'_nf : spineDeg L q' < Δ := (Finset.mem_filter.mp hq'_bad).2.2
    by_cases hdir :
        (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val).card ≤
        (Finset.univ.filter fun x : V ⊕ Fin r ↦ q'.val ≤ (L.segIdx x).val).card
    · exact no_consecutive_nonfull_oriented hΔ G r hL_max hL_min hpq' hcl_all hp_nf hq'_nf
        hmid_full hdir
    · have hrev_len : L.reverse.spine.length = L.spine.length := List.length_reverse
      have hrev_max : L.reverse.HasMaxDegree Δ := by
        rw [CaterpillarLayout.hasMaxDegree_iff]
        have hmax' := (L.hasMaxDegree_iff Δ).mp hL_max
        intro j
        rw [reverse_legs_card]
        have hj := hmax' ⟨L.spine.length - 1 - j.val, by have := j.isLt; omega⟩
        dsimp only at hj
        have h1 : (if 0 < j.val then 1 else 0) =
            if L.spine.length - 1 - j.val + 1 < L.spine.length then 1 else 0 := by
          have := j.isLt; split_ifs <;> omega
        have h2 : (if j.val + 1 < L.reverse.spine.length then 1 else 0) =
            if 0 < L.spine.length - 1 - j.val then 1 else 0 := by
          have := j.isLt; split_ifs <;> omega
        omega
      have hrev_min : ∀ L' : CaterpillarLayout (V ⊕ Fin r), L'.HasMaxDegree Δ →
          obj L.reverse ≤ obj L' := by
        intro L' hL'
        have heq_obj : obj L.reverse = obj L := by
          simp only [obj, L.reverse_toSimpleGraph, hrev_len]
        rw [heq_obj]; exact hL_min L' hL'
      let pR : Fin L.reverse.spine.length :=
        ⟨L.spine.length - 1 - q'.val, by have := q'.isLt; omega⟩
      let qR : Fin L.reverse.spine.length :=
        ⟨L.spine.length - 1 - p.val, by have := p.isLt; omega⟩
      have hpq'_val : p.val < q'.val := hpq'
      have hpRqR : pR.val < qR.val := by
        change L.spine.length - 1 - q'.val < L.spine.length - 1 - p.val
        have := q'.isLt; omega
      have hcl_rev : ∀ t : Fin L.reverse.spine.length, pR.val ≤ t.val → t.val ≤ qR.val →
          IsCliqueSeg L.reverse t := by
        intro t h1 h2
        rw [isCliqueSeg_iff]
        intro x hx
        have hseg_x : L.segIdx x = ⟨L.spine.length - 1 - t.val, by have := t.isLt; omega⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val hx
          rw [reverse_segIdx_val] at hv
          have := (L.segIdx x).isLt
          have ht : t.val < L.spine.length := by have := t.isLt; omega
          change (L.segIdx x).val = L.spine.length - 1 - t.val
          omega
        exact isCliqueSeg_iff.mp (hcl_all ⟨L.spine.length - 1 - t.val, by have := t.isLt; omega⟩
          (by dsimp only [pR, qR] at h1 h2 ⊢; have := q'.isLt; have := t.isLt; omega)
          (by dsimp only [pR, qR] at h1 h2 ⊢; have := q'.isLt; have := t.isLt; omega)) x hseg_x
      have hrev_spineDeg : ∀ t : Fin L.reverse.spine.length,
          spineDeg L.reverse t =
            spineDeg L ⟨L.spine.length - 1 - t.val, by have := t.isLt; omega⟩ := by
        intro t
        unfold spineDeg
        dsimp only
        rw [reverse_legs_card]
        have ht := t.isLt
        have h1 : (if 0 < t.val then 1 else 0) =
            if L.spine.length - 1 - t.val + 1 < L.spine.length then 1 else 0 := by
          split_ifs <;> omega
        have h2 : (if t.val + 1 < L.reverse.spine.length then 1 else 0) =
            if 0 < L.spine.length - 1 - t.val then 1 else 0 := by
          split_ifs <;> omega
        omega
      have hpR_nf : spineDeg L.reverse pR < Δ := by
        rw [hrev_spineDeg]
        have heq : (⟨L.spine.length - 1 - pR.val, by have := pR.isLt; omega⟩ :
            Fin L.spine.length) = q' := Fin.ext (by dsimp only [pR]; have := q'.isLt; omega)
        rwa [heq]
      have hqR_nf : spineDeg L.reverse qR < Δ := by
        rw [hrev_spineDeg]
        have heq : (⟨L.spine.length - 1 - qR.val, by have := qR.isLt; omega⟩ :
            Fin L.spine.length) = p := Fin.ext (by dsimp only [qR]; have := p.isLt; omega)
        rwa [heq]
      have hmid_rev : ∀ t : Fin L.reverse.spine.length, pR.val < t.val → t.val < qR.val →
          spineDeg L.reverse t = Δ := by
        intro t h1 h2
        rw [hrev_spineDeg]
        exact hmid_full _
          (by dsimp only [pR, qR] at h1 h2 ⊢; have := q'.isLt; have := t.isLt; omega)
          (by dsimp only [pR, qR] at h1 h2 ⊢; have := q'.isLt; have := t.isLt; omega)
      have hdir_rev :
          (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.reverse.segIdx x).val ≤ pR.val).card ≤
          (Finset.univ.filter fun x : V ⊕ Fin r ↦ qR.val ≤ (L.reverse.segIdx x).val).card := by
        have h1 : (Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.reverse.segIdx x).val ≤ pR.val) =
            Finset.univ.filter fun x : V ⊕ Fin r ↦ q'.val ≤ (L.segIdx x).val := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_segIdx_val, pR]
          have := (L.segIdx x).isLt; have := q'.isLt; omega
        have h2 : (Finset.univ.filter fun x : V ⊕ Fin r ↦ qR.val ≤ (L.reverse.segIdx x).val) =
            Finset.univ.filter fun x : V ⊕ Fin r ↦ (L.segIdx x).val ≤ p.val := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_segIdx_val, qR]
          have := (L.segIdx x).isLt; have := p.isLt; omega
        rw [h1, h2]; omega
      exact no_consecutive_nonfull_oriented hΔ G r hrev_max hrev_min hpRqR hcl_rev hpR_nf hqR_nf
        hmid_rev hdir_rev
  -- Count non-clique segments: at most n (each contains ≥ 1 vertex of V)
  let nonCl := Finset.univ.filter fun j : Fin L.spine.length ↦ ¬IsCliqueSeg L j
  have hnonCl_le : nonCl.card ≤ n := by
    by_cases hneV : Nonempty V
    · obtain ⟨v0⟩ := hneV
      have hex_V : ∀ j ∈ nonCl, ∃ v : V, L.segIdx (Sum.inl v) = j := by
        intro j hj
        simp only [nonCl, Finset.mem_filter, Finset.mem_univ, true_and, isCliqueSeg_iff] at hj
        push Not at hj
        rcases hj with ⟨x, hseg, hnotr⟩
        cases x with
        | inl v => exact ⟨v, hseg⟩
        | inr _ => simp at hnotr
      choose f hf using hex_V
      have hinj : ∀ j₁ (h₁ : j₁ ∈ nonCl) j₂ (h₂ : j₂ ∈ nonCl), f j₁ h₁ = f j₂ h₂ → j₁ = j₂ := by
        intro j₁ h₁ j₂ h₂ heq
        rw [← hf j₁ h₁, ← hf j₂ h₂, heq]
      calc
        nonCl.card ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card_of_injOn (fun j ↦ if h : j ∈ nonCl then f j h else v0)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ h₁ j₂ h₂ heq ↦ by
              have h₁' : j₁ ∈ nonCl := h₁
              have h₂' : j₂ ∈ nonCl := h₂
              simp only [h₁', h₂', ↓reduceDIte] at heq
              exact hinj j₁ h₁' j₂ h₂' heq)
        _ = n := Finset.card_univ
    · have hempty : nonCl = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [nonCl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        apply hj
        rw [isCliqueSeg_iff]
        intro x _
        cases x with
        | inl v => exact absurd ⟨v⟩ hneV
        | inr _ => rfl
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  -- Inject bad \ {max} into nonCl → bad.card ≤ n + 1
  have hbad_le : bad.card ≤ n + 1 := by
    by_cases hbad_ne : bad.Nonempty
    · let pmax := bad.max' hbad_ne
      have hpmax_mem : pmax ∈ bad := Finset.max'_mem bad hbad_ne
      have hex_nc : ∀ p ∈ bad.erase pmax, ∃ t ∈ nonCl, p.val < t.val ∧ t.val < pmax.val := by
        intro p hp
        have hp_mem : p ∈ bad := Finset.mem_of_mem_erase hp
        have hp_ne : p ≠ pmax := Finset.ne_of_mem_erase hp
        have hp_le : p ≤ pmax := Finset.le_max' bad p hp_mem
        have hp_lt : p.val < pmax.val := by
          have : p.val ≤ pmax.val := hp_le
          have : p.val ≠ pmax.val := fun h ↦ hp_ne (Fin.ext h)
          omega
        obtain ⟨t, h1, h2, hnc⟩ := hsep p pmax hp_mem hpmax_mem hp_lt
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, h1, h2⟩
      have hex_min_nc : ∀ p ∈ bad.erase pmax,
          ∃ m : ℕ, ∃ hm : m < L.spine.length, p.val < m ∧
            (⟨m, hm⟩ : Fin L.spine.length) ∈ nonCl := by
        intro p hp
        obtain ⟨t, ht, h1, _⟩ := hex_nc p hp
        exact ⟨t.val, t.isLt, h1, ht⟩
      let g : Fin L.spine.length → Fin L.spine.length := fun p ↦
        if hp : p ∈ bad.erase pmax then
          ⟨Nat.find (hex_min_nc p hp), (Nat.find_spec (hex_min_nc p hp)).1⟩
        else p
      have hg_maps : ∀ p ∈ bad.erase pmax, g p ∈ nonCl := by
        intro p hp
        simp only [g, hp, ↓reduceDIte]
        exact (Nat.find_spec (hex_min_nc p hp)).2.2
      have hg_inj : Set.InjOn g (bad.erase pmax) := by
        intro p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        wlog hlt : p₁.val < p₂.val generalizing p₁ p₂
        · exact this hp₂ hp₁ heq.symm (Ne.symm hne)
            (by have : p₁.val ≠ p₂.val := fun h ↦ hne (Fin.ext h); omega)
        obtain ⟨t, h1, h2, hnc⟩ := hsep p₁ p₂ (Finset.mem_of_mem_erase hp₁)
          (Finset.mem_of_mem_erase hp₂) hlt
        have hfind1_le : Nat.find (hex_min_nc p₁ hp₁) ≤ t.val :=
          Nat.find_min' (hex_min_nc p₁ hp₁)
            ⟨t.isLt, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩⟩
        have hfind2_gt : p₂.val < Nat.find (hex_min_nc p₂ hp₂) :=
          (Nat.find_spec (hex_min_nc p₂ hp₂)).2.1
        have hp₁' : p₁ ∈ bad.erase pmax := hp₁
        have hp₂' : p₂ ∈ bad.erase pmax := hp₂
        have hg1 : (g p₁).val = Nat.find (hex_min_nc p₁ hp₁') := by
          simp only [g, hp₁', ↓reduceDIte]
        have hg2 : (g p₂).val = Nat.find (hex_min_nc p₂ hp₂') := by
          simp only [g, hp₂', ↓reduceDIte]
        have hval_eq : (g p₁).val = (g p₂).val := congrArg Fin.val heq
        omega
      have hcard_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
      rw [Finset.card_erase_of_mem hpmax_mem] at hcard_le
      have hpos : 1 ≤ bad.card := Finset.card_pos.mpr hbad_ne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hbad_ne, Finset.card_empty]; omega
  -- If numCliqueSegs L ≥ ℓ + n + 4, then ≥ ℓ + 3 full clique segments → ≥ (ℓ + 3)(Δ - 1) > r!
  by_contra hgt
  have hcl_ge : ℓ + n + 4 ≤ numCliqueSegs L := by omega
  let clSegs := Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j
  let fullCl := clSegs.filter fun j : Fin L.spine.length ↦ spineDeg L j = Δ
  have hcl_card : clSegs.card = numCliqueSegs L := (numCliqueSegs_eq L).symm
  have hpart_cl : clSegs.card = fullCl.card + bad.card := by
    have hu : clSegs = fullCl ∪ bad := by
      ext j
      simp only [clSegs, fullCl, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hcl
        have hle : spineDeg L j ≤ Δ := (L.hasMaxDegree_iff Δ).mp hL_max j
        by_cases heq : spineDeg L j = Δ
        · exact Or.inl ⟨hcl, heq⟩
        · exact Or.inr ⟨hcl, by omega⟩
      · rintro (⟨hcl, _⟩ | ⟨hcl, _⟩) <;> exact hcl
    have hd : Disjoint fullCl bad := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [fullCl, bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hu, Finset.card_union_of_disjoint hd]
  have hfull_ge : ℓ + 3 ≤ fullCl.card := by omega
  have hfull_size : ∀ j ∈ fullCl, Δ - 1 ≤ (L.segVerts j).card := by
    intro j hj
    simp only [fullCl, Finset.mem_filter] at hj
    have hdeg := hj.2
    unfold spineDeg at hdeg
    have hseg := L.card_segVerts_eq_card_legs_add_one j
    have h1 : (if 0 < j.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if j.val + 1 < L.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  have hr_ge : fullCl.card * (Δ - 1) ≤ r := by
    have hdisj_seg : Set.PairwiseDisjoint (fullCl : Set (Fin L.spine.length)) L.segVerts := by
      intro i _ j _ hij
      change Disjoint (L.segVerts i) (L.segVerts j)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [L.mem_segVerts] at hx1 hx2
      exact hij (hx1.symm.trans hx2)
    have hsub_r : fullCl.biUnion L.segVerts ⊆
        Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨j, hj, hxj⟩
      have hcl : IsCliqueSeg L j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hxr := isCliqueSeg_iff.mp hcl x ((L.mem_segVerts j x).mp hxj)
      cases x with
      | inl _ => simp at hxr
      | inr u => exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hcard_u : (Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)).card = r := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    calc
      fullCl.card * (Δ - 1)
        = ∑ _j ∈ fullCl, (Δ - 1) := by simp
      _ ≤ ∑ j ∈ fullCl, (L.segVerts j).card := Finset.sum_le_sum hfull_size
      _ = (fullCl.biUnion L.segVerts).card := (Finset.card_biUnion hdisj_seg).symm
      _ ≤ (Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)).card := Finset.card_le_card hsub_r
      _ = r := hcard_u
  have hmul : (ℓ + 3) * (Δ - 1) ≤ fullCl.card * (Δ - 1) := Nat.mul_le_mul_right _ hfull_ge
  have hstrict : r < (ℓ + 3) * (Δ - 1) := by
    change gicR Δ n < (gicEll n + 3) * (Δ - 1)
    rw [gicR_eq]
    have : (gicEll n + 3) * (Δ - 1) = gicEll n * (Δ - 1) + 3 * (Δ - 1) := by ring
    omega
  omega

end

end Papers.arxiv_2608_24510
