module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.QuantumOps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pivoting Adjacency and Unitary Implementation

This module proves the explicit adjacency formula, involution and symmetry laws, and exact
single-qubit unitary implementation of graph pivoting ($H_a H_b |G\rangle$), both for general
graphs and for bipartite graphs (`van2005edge`, `mhalla2012graph`, `main.tex:335`).

## Main results

* `pivot_adj`, `pivot_pivot`, `pivot_comm`: combinatorial laws of `pivot`.
* `pivot_unitary_general`: $H_a H_b |G\rangle = Z(\pi)_{N_G(a) \cap N_G(b)} |G \wedge ab\rangle$.
* `pivot_unitary_bipartite`: $H_a H_b |G\rangle = |G \wedge ab\rangle$ for bipartite graphs.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma neg_one_pow_eq_ite_odd (n : ℕ) :
    (-1 : ℂ) ^ n = if Odd n then -1 else 1 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
  · rw [hodd.neg_one_pow, ite_eq_left hodd]

private lemma cexp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma neg_one_ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (-1 : ℂ) else 1) * (if Q then (-1 : ℂ) else 1) =
      if ¬ (P ↔ Q) then (-1 : ℂ) else 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section PivotOps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 5. Pivoting unitary and Appendix Lemma 7 (`lemma:pivoting_preserves_properties`) -/

omit [Fintype V] in
/-- Explicit adjacency formula for `pivot G a b` when `G.Adj a b`:
toggles edges between $N_G(a) \setminus \{b\}$ and $N_G(b) \setminus \{a\}$ (excluding pairs both
in $N_G(a) \cap N_G(b)$), and swaps the neighborhoods of $a$ and $b$. -/
theorem pivot_adj (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) (u v : V) :
    (pivot G a b).Adj u v ↔
      u ≠ v ∧
        if u = a ∧ v = b ∨ u = b ∧ v = a then True
        else if u = a then G.Adj b v
        else if v = a then G.Adj b u
        else if u = b then G.Adj a v
        else if v = b then G.Adj a u
        else ¬ (G.Adj u v ↔
          ((G.Adj a u ∧ G.Adj b v) ∨ (G.Adj b u ∧ G.Adj a v)) ∧
            ¬ (G.Adj a u ∧ G.Adj b u ∧ G.Adj a v ∧ G.Adj b v)) := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hba : G.Adj b a := hab.symm
  rw [pivot_eq]
  simp only [localComp_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases hua : u = a
    · subst hua
      by_cases hvb : v = b
      · subst hvb; simp [hne_ab, hne_ab.symm, hab, hba]
      · simp only [true_and, hvb, hne_ab, false_and, or_self, ↓reduceIte, hne_ab.symm,
          G.loopless.irrefl, hab, hba, Ne.symm hvb]
        by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj b v <;> simp [h1, h2]
    · by_cases hva : v = a
      · subst hva
        by_cases hub : u = b
        · subst hub; simp [hne_ab, hne_ab.symm, hab, hba]
        · simp only [hua, false_and, hub, or_self, ↓reduceIte, hne_ab, hne_ab.symm,
            G.loopless.irrefl, hab, hba, Ne.symm hub]
          by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj b u <;>
            simp [h1, h2, G.adj_comm v u]
      · by_cases hub : u = b
        · subst hub
          simp only [hua, false_and, true_and, hva, or_self, ↓reduceIte, hne_ab,
            G.loopless.irrefl, hab, hba, Ne.symm hva]
          by_cases h1 : G.Adj a v <;> by_cases h2 : G.Adj u v <;> simp [h1, h2, huv]
        · by_cases hvb : v = b
          · subst hvb
            simp only [hua, false_and, hub, or_self, ↓reduceIte, hne_ab, hne_ab.symm,
              G.loopless.irrefl, hab, hba, Ne.symm hua]
            by_cases h1 : G.Adj a u <;> by_cases h2 : G.Adj u v <;>
              simp [h1, h2, G.adj_comm v u, Ne.symm huv]
          · simp only [hua, hva, hub, hvb, false_and, or_self, ↓reduceIte, hne_ab.symm,
              G.loopless.irrefl, hab, hba, Ne.symm hua, Ne.symm hva, Ne.symm hub, Ne.symm hvb]
            by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj a u <;> by_cases h3 : G.Adj a v <;>
              by_cases h4 : G.Adj b u <;> by_cases h5 : G.Adj b v <;>
              simp [h1, h2, h3, h4, h5]

omit [Fintype V] [DecidableEq V] in
/-- Pivoting is an involution on an adjacent edge: `(G ∧ ab) ∧ ab = G`. -/
theorem pivot_pivot (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    pivot (pivot G a b) a b = G := by
  classical
  have hne : a ≠ b := G.ne_of_adj hab
  have hab' : (pivot G a b).Adj a b := by rw [pivot_adj G hab]; simp [hne]
  ext u v
  rw [pivot_adj (pivot G a b) hab', pivot_adj G hab]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hua : u = a
    · subst hua
      by_cases hvb : v = b
      · subst hvb; simp [hne, hab]
      · simp [huv, Ne.symm huv, hvb, hne, hne.symm, Ne.symm hvb]
    · by_cases hva : v = a
      · subst hva
        by_cases hub : u = b
        · subst hub; simp [hne, hne.symm, hab.symm]
        · simp [huv, hub, hne, hne.symm, Ne.symm hub, pivot_adj G hab, G.adj_comm v u]
      · by_cases hub : u = b
        · subst hub
          simp [huv, Ne.symm huv, hua, hva, hne, Ne.symm hva, pivot_adj G hab]
        · by_cases hvb : v = b
          · subst hvb
            simp [huv, hua, hva, hne, Ne.symm hua, pivot_adj G hab, G.adj_comm v u]
          · simp only [huv, hua, hva, hub, hvb, false_and, or_self, ↓reduceIte, ne_eq,
              not_false_eq_true, true_and, pivot_adj G hab, hne, hne.symm, Ne.symm hua,
              Ne.symm hva, Ne.symm hub, Ne.symm hvb]
            by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj a u <;> by_cases h3 : G.Adj a v <;>
              by_cases h4 : G.Adj b u <;> by_cases h5 : G.Adj b v <;>
              simp [h1, h2, h3, h4, h5]

omit [Fintype V] [DecidableEq V] in
/-- Pivoting on an adjacent edge is symmetric: `pivot G a b = pivot G b a`. -/
theorem pivot_comm (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    pivot G a b = pivot G b a := by
  classical
  ext u v
  rw [pivot_adj G hab, pivot_adj G hab.symm]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hua : u = a <;> by_cases hvb : v = b <;> by_cases hub : u = b <;>
      by_cases hva : v = a <;>
      simp [huv, hua, hvb, hub, hva, hab, hab.symm, G.ne_of_adj hab, (G.ne_of_adj hab).symm]
    tauto

/-- **General pivoting unitary**: for ANY graph `G` and adjacent vertices `a ~ b`,
$H_a H_b |G\rangle = (\bigotimes_{w \in N_G(a) \cap N_G(b)} Z(\pi)_w) |G \wedge ab\rangle$. -/
theorem pivot_unitary_general (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState G) =
      tensorLin (fun v ↦ if G.Adj a v ∧ G.Adj b v then zRot Real.pi else 1)
        (graphState (pivot G a b)) := by
  classical
  have hne : a ≠ b := G.ne_of_adj hab
  -- For any `x`, factor `graphPhase G x` by isolating edges incident to `{a, b}`.
  have hphase_ab : ∀ H : SimpleGraph V, H.Adj a b → ∀ x : V → ZMod 2,
      graphPhase H x =
        (∏ e ∈ H.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
          if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ ((x a).val * (x b).val) *
        (-1 : ℂ) ^ ((x a).val * (Finset.univ.filter fun w ↦ w ≠ b ∧ H.Adj a w ∧ x w = 1).card) *
        (-1 : ℂ) ^ ((x b).val * (Finset.univ.filter fun w ↦ w ≠ a ∧ H.Adj b w ∧ x w = 1).card) := by
    intro H hHab x
    rw [graphPhase_eq, ← Finset.prod_filter_mul_prod_filter_not H.edgeFinset
      (fun e ↦ a ∉ e ∧ b ∉ e)]
    rw [mul_assoc, mul_assoc]
    congr 1
    -- Edges incident to `{a, b}` split into `{s(a, b)}`, `{a, w}`, and `{b, w}`.
    let Eab := H.edgeFinset.filter (fun e ↦ ¬ (a ∉ e ∧ b ∉ e))
    have hsab : s(a, b) ∈ Eab := by
      simp [Eab, H.mem_edgeFinset, hHab]
    rw [← Finset.mul_prod_erase Eab _ hsab]
    have hterm_ab : (if ∀ w ∈ s(a, b), x w = 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ ((x a).val * (x b).val) := by
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      rcases zmod2_cases (x a) with ha | ha <;> rcases zmod2_cases (x b) with hb | hb <;>
        simp [ha, hb, ZMod.val_one]
    rw [hterm_ab]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Eab.erase s(a, b)) (fun e ↦ a ∈ e)]
    congr 1
    · -- Edges containing `a` (other than `s(a, b)`): bijection with `w ≠ b ∧ H.Adj a w`!
      have hbij :
          (∏ e ∈ (Eab.erase s(a, b)).filter (fun e ↦ a ∈ e),
            if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) =
          ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ b ∧ H.Adj a w),
            if x a = 1 ∧ x w = 1 then (-1 : ℂ) else 1 := by
        symm
        refine Finset.prod_bij (fun w _ ↦ s(a, w)) ?_ ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_filter, Finset.mem_erase, Eab, H.mem_edgeFinset,
            Sym2.mem_iff, true_or, and_true]
          refine ⟨?_, hw.2, by tauto⟩
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw.1 h2
          · exact hne h1
        · intro w₁ hw₁ w₂ hw₂ heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_erase, Eab, H.mem_edgeFinset] at he
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
          refine ⟨w, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ he.1.1 (h ▸ rfl), he.1.2.1⟩
        · intro w _; simp [Sym2.mem_iff]
      rw [hbij]
      rcases zmod2_cases (x a) with ha0 | ha1
      · simp [ha0]
      · simp only [ha1, ZMod.val_one, one_mul, true_and]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext w; simp [and_assoc]
    · -- Edges containing `b` (not containing `a`): bijection with `w ≠ a ∧ H.Adj b w`!
      have hbij :
          (∏ e ∈ (Eab.erase s(a, b)).filter (fun e ↦ a ∉ e),
            if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) =
          ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ H.Adj b w),
            if x b = 1 ∧ x w = 1 then (-1 : ℂ) else 1 := by
        symm
        refine Finset.prod_bij (fun w _ ↦ s(b, w)) ?_ ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_filter, Finset.mem_erase, Eab, H.mem_edgeFinset,
            Sym2.mem_iff]
          refine ⟨⟨?_, hw.2, by tauto⟩, ?_⟩
          · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hne.symm h1
            · exact hw.1 h2
          · push Not; exact ⟨hne, hw.1.symm⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_erase, Eab, H.mem_edgeFinset] at he
          have hbe : b ∈ e := by
            have := he.1.2.2; push Not at this; exact this he.2
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hbe
          refine ⟨w, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ he.2 (h ▸ Sym2.mem_mk_right b a), he.1.2.1⟩
        · intro w _; simp [Sym2.mem_iff]
      rw [hbij]
      rcases zmod2_cases (x b) with hb0 | hb1
      · simp [hb0]
      · simp only [hb1, ZMod.val_one, one_mul, true_and]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext w; simp [and_assoc]
  -- Now compare coordinates `y : V → ZMod 2`.
  have hz_fun : (fun v ↦ if G.Adj a v ∧ G.Adj b v then zRot Real.pi else 1) =
      fun v ↦ zRot (if G.Adj a v ∧ G.Adj b v then Real.pi else 0) := by
    ext v; by_cases h : G.Adj a v ∧ G.Adj b v <;> simp [h]
  dsimp only
  rw [hz_fun]
  ext y
  rw [tensorLin_ofLp, tensorLin_zRot_ofLp]
  set P := Finset.univ.filter fun w ↦ w ≠ b ∧ G.Adj a w ∧ y w = 1
  set Q := Finset.univ.filter fun w ↦ w ≠ a ∧ G.Adj b w ∧ y w = 1
  -- Only `x` agreeing with `y` outside `{a, b}` contribute on the LHS!
  let equivAB : (V → ZMod 2) ≃ ((ZMod 2 × ZMod 2) × ({w : V // w ≠ a ∧ w ≠ b} → ZMod 2)) :=
    { toFun := fun x ↦ ((x a, x b), fun w ↦ x w.1)
      invFun := fun p w ↦
        if ha : w = a then p.1.1
        else if hb : w = b then p.1.2
        else p.2 ⟨w, ha, hb⟩
      left_inv := fun x ↦ by
        ext w; by_cases ha : w = a
        · subst ha; simp
        · by_cases hb : w = b
          · subst hb; simp [ha]
          · simp [ha, hb]
      right_inv := fun ⟨⟨xa, xb⟩, xr⟩ ↦ by
        ext
        · simp
        · simp [hne.symm]
        · rename_i w; simp [w.2.1, w.2.2] }
  rw [← Equiv.sum_comp equivAB.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (fun w : {w : V // w ≠ a ∧ w ≠ b} ↦ y w.1)]
  · -- Sum over `(xa, xb) : ZMod 2 × ZMod 2`!
    set yr : {w : V // w ≠ a ∧ w ≠ b} → ZMod 2 := fun w ↦ y w.1
    have hterm : ∀ p : ZMod 2 × ZMod 2,
        let x := equivAB.symm (p, yr)
        (∏ v : V, ((if v = a ∨ v = b then hadamard else 1 :
          Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) *
          (graphState G).ofLp x =
        (((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) *
          (∏ e ∈ G.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1)) *
        ((hadamardMat (y a) p.1 * hadamardMat (y b) p.2) *
          ((-1 : ℂ) ^ (p.1.val * p.2.val + p.1.val * P.card + p.2.val * Q.card))) := by
      intro ⟨xa, xb⟩
      dsimp only
      set x := equivAB.symm ((xa, xb), yr)
      have hxa : x a = xa := by simp [x, equivAB]
      have hxb : x b = xb := by simp [x, equivAB, hne.symm]
      have hxr : ∀ w : V, w ≠ a → w ≠ b → x w = y w := fun w ha hb ↦ by
        simp [x, equivAB, ha, hb, yr]
      rw [graphState_ofLp_eq_graphPhase, hphase_ab G hab x, hxa, hxb]
      have hprod_u :
          (∏ v : V, ((if v = a ∨ v = b then hadamard else 1 :
            Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) =
          hadamardMat (y a) xa * hadamardMat (y b) xb := by
        rw [← Finset.prod_mul_prod_compl ({a, b} : Finset V)]
        have hcomp :
            (∏ v ∈ ({a, b} : Finset V)ᶜ, ((if v = a ∨ v = b then hadamard else 1 :
              Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) = 1 := by
          refine Finset.prod_eq_one fun v hv ↦ ?_
          have hne_v : v ≠ a ∧ v ≠ b := by simpa using hv
          simp [hne_v.1, hne_v.2, hxr v hne_v.1 hne_v.2]
        rw [hcomp, mul_one, Finset.prod_pair hne]
        simp [hxa, hxb]
      have hedge :
          (∏ e ∈ G.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) =
          ∏ e ∈ G.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1 := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnot := (Finset.mem_filter.mp he).2
        have hiff : (∀ w ∈ e, x w = 1) ↔ (∀ w ∈ e, y w = 1) :=
          ⟨fun h w hw ↦
              (hxr w (fun ha ↦ hnot.1 (ha ▸ hw)) (fun hb ↦ hnot.2 (hb ▸ hw))).symm.trans (h w hw),
           fun h w hw ↦
              (hxr w (fun ha ↦ hnot.1 (ha ▸ hw)) (fun hb ↦ hnot.2 (hb ▸ hw))).trans (h w hw)⟩
        by_cases hy : ∀ w ∈ e, y w = 1
        · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
        · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]
      have hP : (Finset.univ.filter fun w ↦ w ≠ b ∧ G.Adj a w ∧ x w = 1) = P := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨hwb, haw, hxw⟩
          exact ⟨hwb, haw, (hxr w (G.ne_of_adj haw).symm hwb).symm.trans hxw⟩
        · rintro ⟨hwb, haw, hyw⟩
          exact ⟨hwb, haw, (hxr w (G.ne_of_adj haw).symm hwb).trans hyw⟩
      have hQ : (Finset.univ.filter fun w ↦ w ≠ a ∧ G.Adj b w ∧ x w = 1) = Q := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]
        constructor
        · rintro ⟨hwa, hbw, hxw⟩
          exact ⟨hwa, hbw, (hxr w hwa (G.ne_of_adj hbw).symm).symm.trans hxw⟩
        · rintro ⟨hwa, hbw, hyw⟩
          exact ⟨hwa, hbw, (hxr w hwa (G.ne_of_adj hbw).symm).trans hyw⟩
      rw [hprod_u, hedge, hP, hQ, pow_add, pow_add]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    -- Compute the 4-term sum over `(xa, xb) : ZMod 2 × ZMod 2` explicitly!
    have hsum4 :
        (∑ p : ZMod 2 × ZMod 2, (hadamardMat (y a) p.1 * hadamardMat (y b) p.2) *
          ((-1 : ℂ) ^ (p.1.val * p.2.val + p.1.val * P.card + p.2.val * Q.card))) =
        (-1 : ℂ) ^ ((y a).val * (y b).val + (y a).val * Q.card + (y b).val * P.card +
          P.card * Q.card) := by
      rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hp : (-1 : ℂ) ^ P.card = if Odd P.card then -1 else 1 := neg_one_pow_eq_ite_odd _
      have hq : (-1 : ℂ) ^ Q.card = if Odd Q.card then -1 else 1 := neg_one_pow_eq_ite_odd _
      have hpq : (-1 : ℂ) ^ (P.card * Q.card) =
          if Odd P.card ∧ Odd Q.card then -1 else 1 := by
        rw [neg_one_pow_eq_ite_odd]
        exact if_congr Nat.odd_mul rfl rfl
      rcases zmod2_cases (y a) with ha | ha <;> rcases zmod2_cases (y b) with hb | hb <;>
        by_cases hP : Odd P.card <;> by_cases hQ : Odd Q.card <;>
        simp only [ha, hb, hadamardMat_apply, ZMod.val_zero, ZMod.val_one, zero_mul, mul_zero,
          zero_add, add_zero, one_mul, mul_one, pow_zero, pow_one, pow_add, hp, hq, hpq,
          hP, hQ, h01, and_false, and_true, and_self, ↓reduceIte] <;>
        first | linear_combination 2 * inv_sqrt_two_mul_self
              | linear_combination -2 * inv_sqrt_two_mul_self
    rw [hsum4]
    -- Now compare with the RHS `tensorLin Z_common (graphState (pivot G a b))`!
    have hab' : (pivot G a b).Adj a b := by rw [pivot_adj G hab]; simp [hne]
    rw [graphState_ofLp_eq_graphPhase, hphase_ab (pivot G a b) hab' y]
    -- Match the `a`-neighbors and `b`-neighbors in `pivot G a b` with `Q` and `P`!
    have hP' : (Finset.univ.filter fun w ↦ w ≠ b ∧ (pivot G a b).Adj a w ∧ y w = 1) = Q := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, pivot_adj G hab]
      by_cases hwa : w = a
      · subst hwa; simp
      · by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwa, hwb, Ne.symm hwa]
    have hQ' : (Finset.univ.filter fun w ↦ w ≠ a ∧ (pivot G a b).Adj b w ∧ y w = 1) = P := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, pivot_adj G hab]
      by_cases hwa : w = a
      · subst hwa; simp
      · by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwa, hwb, Ne.symm hwb, hne.symm]
    rw [hP', hQ']
    -- Match the `Z(π)` factor on `N_G(a) ∩ N_G(b)` with `(-1)^(P ∩ Q).card`!
    have hZ_common :
        (∏ v : V, if y v = 0 then (1 : ℂ) else
          if G.Adj a v ∧ G.Adj b v then Complex.exp (Complex.I * Real.pi) else 1) =
        (-1 : ℂ) ^ (P ∩ Q).card := by
      have hterm : ∀ v : V,
          (if y v = 0 then (1 : ℂ) else
            if G.Adj a v ∧ G.Adj b v then Complex.exp (Complex.I * Real.pi) else 1) =
          if v ∈ P ∩ Q then (-1 : ℂ) else 1 := by
        intro v
        rw [cexp_I_mul_pi]
        by_cases hy0 : y v = 0
        · have hnot : v ∉ P ∩ Q := by
            simp only [Finset.mem_inter, Finset.mem_filter, P, hy0]
            intro h; exact (by decide : (0 : ZMod 2) ≠ 1) h.1.2.2.2
          simp [hy0, hnot]
        · have hy1 : y v = 1 := (zmod2_cases (y v)).resolve_left hy0
          have hiff : (G.Adj a v ∧ G.Adj b v) ↔ v ∈ P ∩ Q := by
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, P, Q, hy1]
            exact ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨(G.ne_of_adj hb).symm, ha, trivial⟩,
                ⟨(G.ne_of_adj ha).symm, hb, trivial⟩⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h1.2.1, h2.2.1⟩⟩
          by_cases h : G.Adj a v ∧ G.Adj b v
          · rw [ite_eq_right hy0, ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right hy0, ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2; ext v; simp
    have hZ_eq : (∏ v : V, if y v = 0 then (1 : ℂ) else
        Complex.exp (Complex.I * if G.Adj a v ∧ G.Adj b v then Real.pi else 0)) =
        (-1 : ℂ) ^ (P ∩ Q).card := by
      rw [← hZ_common]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hy0 : y v = 0
      · simp [hy0]
      · by_cases h : G.Adj a v ∧ G.Adj b v <;> simp [hy0, h]
    -- Relate `(-1)^(P.card * Q.card + (P ∩ Q).card)` to the toggled edges outside `{a, b}`!
    have htoggle :
        (∏ e ∈ G.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
          if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ (P.card * Q.card) =
        (-1 : ℂ) ^ (P ∩ Q).card *
        (∏ e ∈ (pivot G a b).edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
          if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1) := by
      -- `P.card * Q.card - (P ∩ Q).card` counts ordered pairs `(u, v) ∈ P × Q` with `u ≠ v`;
      -- pairs with `{u, v} ⊆ P ∩ Q` appear twice (even), and toggled edges appear once.
      have hcount :
          (-1 : ℂ) ^ (P.card * Q.card) * (-1 : ℂ) ^ (P ∩ Q).card =
          ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e),
            if (∀ w ∈ e, y w = 1) ∧
              (∃ u v, e = s(u, v) ∧ ((G.Adj a u ∧ G.Adj b v) ∨ (G.Adj b u ∧ G.Adj a v)) ∧
                ¬ (G.Adj a u ∧ G.Adj b u ∧ G.Adj a v ∧ G.Adj b v))
            then (-1 : ℂ) else 1 := by
        -- Count ordered pairs `(u, v) ∈ P × Q`: `u = v` gives `P ∩ Q`, `u ≠ v` splits into
        -- both in `P ∩ Q` (even!) vs exactly one side toggled (each unordered edge counted once!).
        have hord : P.card * Q.card =
            (P ∩ Q).card +
              ((P ×ˢ Q).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q).card +
              ((P ×ˢ Q).filter fun p ↦ p.1 ≠ p.2 ∧ ¬ (p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q)).card := by
          rw [← Finset.card_product]
          rw [← Finset.card_filter_add_card_filter_not (s := P ×ˢ Q) (p := fun p ↦ p.1 = p.2)]
          have hdiag : ((P ×ˢ Q).filter fun p ↦ p.1 = p.2).card = (P ∩ Q).card := by
            refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
            · intro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
              exact Finset.mem_inter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
            · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
              simp only [Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext heq (hp₁.2.symm.trans (heq.trans hp₂.2))
            · intro u hu; exact ⟨(u, u), by simp [Finset.mem_inter.mp hu], rfl⟩
          rw [hdiag, add_assoc]
          congr 1
          rw [← Finset.card_filter_add_card_filter_not
            (s := (P ×ˢ Q).filter fun p ↦ ¬ p.1 = p.2) (p := fun p ↦ p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q)]
          congr 1 <;> (congr 1; ext ⟨u, v⟩; simp [and_assoc])
        have heven_both :
            Even ((P ×ˢ Q).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q).card := by
          have hEq : ((P ×ˢ Q).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q) =
              (P ∩ Q).offDiag := by
            ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
              Finset.mem_inter]
            tauto
          rw [hEq, Finset.offDiag_card, ← Nat.mul_sub_one]
          exact Nat.even_mul_pred_self _
        have hbij_tog :
            ((P ×ˢ Q).filter fun p ↦ p.1 ≠ p.2 ∧ ¬ (p.1 ∈ P ∩ Q ∧ p.2 ∈ P ∩ Q)).card =
            (Finset.univ.filter fun e : Sym2 V ↦
              (¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e) ∧
              (∀ w ∈ e, y w = 1) ∧
              (∃ u v, e = s(u, v) ∧ ((G.Adj a u ∧ G.Adj b v) ∨ (G.Adj b u ∧ G.Adj a v)) ∧
                ¬ (G.Adj a u ∧ G.Adj b u ∧ G.Adj a v ∧ G.Adj b v))).card := by
          refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
          · intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, P, Q,
              Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨⟨⟨hub, hau, hyu⟩, ⟨hva, hbv, hyv⟩⟩, huv, hnotboth⟩
            have hua : u ≠ a := (G.ne_of_adj hau).symm
            have hvb : v ≠ b := (G.ne_of_adj hbv).symm
            refine ⟨⟨by simpa [Sym2.mk_isDiag_iff] using huv,
              by simp [Sym2.mem_iff, Ne.symm hua, Ne.symm hva],
              by simp [Sym2.mem_iff, Ne.symm hub, Ne.symm hvb]⟩,
              by simp [Sym2.mem_iff, hyu, hyv],
              ⟨u, v, rfl, Or.inl ⟨hau, hbv⟩, fun h4 ↦
                hnotboth ⟨⟨⟨hub, hau, hyu⟩, ⟨hua, h4.2.1, hyu⟩⟩,
                  ⟨⟨hvb, h4.2.2.1, hyv⟩, ⟨hva, hbv, hyv⟩⟩⟩⟩⟩
          · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exfalso
              subst h1; subst h2
              exact hp₁.2.2 ⟨⟨hp₁.1.1, hp₂.1.2⟩, ⟨hp₂.1.1, hp₁.1.2⟩⟩
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with ⟨⟨hnd, hae, hbe⟩, hy1, ⟨u, v, rfl, hor, hnot4⟩⟩
            have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
            have hyu : y u = 1 := hy1 u (Sym2.mem_mk_left u v)
            have hyv : y v = 1 := hy1 v (Sym2.mem_mk_right u v)
            have hua : u ≠ a := fun h ↦ hae (h ▸ Sym2.mem_mk_left u v)
            have hva : v ≠ a := fun h ↦ hae (h ▸ Sym2.mem_mk_right u v)
            have hub : u ≠ b := fun h ↦ hbe (h ▸ Sym2.mem_mk_left u v)
            have hvb : v ≠ b := fun h ↦ hbe (h ▸ Sym2.mem_mk_right u v)
            rcases hor with ⟨hau, hbv⟩ | ⟨hbu, hav⟩
            · refine ⟨(u, v), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, P, Q,
                Finset.mem_univ, true_and]
              exact ⟨⟨⟨hub, hau, hyu⟩, ⟨hva, hbv, hyv⟩⟩, huv, fun h ↦
                hnot4 ⟨hau, h.1.2.2.1, h.2.1.2.1, hbv⟩⟩
            · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, P, Q,
                Finset.mem_univ, true_and]
              exact ⟨⟨⟨hvb, hav, hyv⟩, ⟨hua, hbu, hyu⟩⟩, huv.symm, fun h ↦
                hnot4 ⟨h.2.1.2.1, hbu, hav, h.1.2.2.1⟩⟩
        rw [hord, pow_add, pow_add, heven_both.neg_one_pow, mul_one, hbij_tog]
        have hsq : (-1 : ℂ) ^ (P ∩ Q).card * (-1 : ℂ) ^ (P ∩ Q).card = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_right_comm, hsq, one_mul]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext e; simp [and_assoc]
      -- Now multiply by `graphPhase G` outside `{a, b}`!
      have hG_out : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
          (∏ e ∈ H.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1) =
          ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e),
            if e ∈ H.edgeFinset ∧ ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1 := by
        intro H _
        rw [← Finset.prod_filter_mul_prod_filter_not
          (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e) (· ∈ H.edgeFinset)]
        have hsub : (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e).filter
            (· ∈ H.edgeFinset) = H.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, h⟩, he⟩ ↦ ⟨he, h⟩,
                 fun ⟨he, h⟩ ↦ ⟨⟨H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp he), h⟩, he⟩⟩
        have hnot : (∏ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ a ∉ e ∧ b ∉ e).filter
            (· ∉ H.edgeFinset), if e ∈ H.edgeFinset ∧ ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
        rw [hsub, hnot, mul_one]
        exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).1]
      have hsq : (-1 : ℂ) ^ (P ∩ Q).card * (-1 : ℂ) ^ (P ∩ Q).card = 1 := by
        rw [← mul_pow]; norm_num
      have hprod_eq :
          (∏ e ∈ G.edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1) *
          ((-1 : ℂ) ^ (P.card * Q.card) * (-1 : ℂ) ^ (P ∩ Q).card) =
          ∏ e ∈ (pivot G a b).edgeFinset.filter (fun e ↦ a ∉ e ∧ b ∉ e),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1 := by
        rw [hcount, hG_out G, hG_out (pivot G a b), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he.1
          have hua : u ≠ a := fun h ↦ he.2.1 (h ▸ Sym2.mem_mk_left u v)
          have hva : v ≠ a := fun h ↦ he.2.1 (h ▸ Sym2.mem_mk_right u v)
          have hub : u ≠ b := fun h ↦ he.2.2 (h ▸ Sym2.mem_mk_left u v)
          have hvb : v ≠ b := fun h ↦ he.2.2 (h ▸ Sym2.mem_mk_right u v)
          have htog_iff :
              (∃ u' v', s(u, v) = s(u', v') ∧
                ((G.Adj a u' ∧ G.Adj b v') ∨ (G.Adj b u' ∧ G.Adj a v')) ∧
                ¬ (G.Adj a u' ∧ G.Adj b u' ∧ G.Adj a v' ∧ G.Adj b v')) ↔
              (((G.Adj a u ∧ G.Adj b v) ∨ (G.Adj b u ∧ G.Adj a v)) ∧
                ¬ (G.Adj a u ∧ G.Adj b u ∧ G.Adj a v ∧ G.Adj b v)) := by
            constructor
            · rintro ⟨u', v', heq, hor, hn4⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hor, hn4⟩
              · exact ⟨by tauto, by tauto⟩
            · intro h; exact ⟨u, v, rfl, h.1, h.2⟩
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pivot_adj G hab,
            huv, hua, hva, hub, hvb, false_and, or_self, ↓reduceIte, ne_eq, not_false_eq_true,
            true_and, htog_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          by_cases hyuv : y u = 1 ∧ y v = 1
          · simp only [hyuv, and_true, true_and]
            exact neg_one_ite_mul_ite _ _
          · simp [hyuv]
      calc _ = (_ * ((-1 : ℂ) ^ (P.card * Q.card) * (-1 : ℂ) ^ (P ∩ Q).card)) *
            (-1 : ℂ) ^ (P ∩ Q).card := by
            linear_combination -(_ * (-1 : ℂ) ^ (P.card * Q.card)) * hsq
        _ = _ := by rw [hprod_eq]; ring
    rw [hZ_eq]
    simp only [pow_add]
    linear_combination
      ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V * (-1 : ℂ) ^ ((y a).val * (y b).val) *
        (-1 : ℂ) ^ ((y a).val * Q.card) * (-1 : ℂ) ^ ((y b).val * P.card)) * htoggle
  · intro xr _ hxr
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨⟨w, hwa, hwb⟩, hne_w⟩ := Function.ne_iff.mp hxr
    have hprod0 :
        (∏ v : V, ((if v = a ∨ v = b then hadamard else 1 :
          Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)
            (y v) (equivAB.symm (p, xr) v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (by
        simp [equivAB, hwa, hwb, Ne.symm hne_w])
    rw [hprod0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Bipartite pivoting unitary** (`van2005edge`, `mhalla2012graph`, `main.tex:335`):
for a bipartite graph `G` with edge `a ~ b`, $H_a H_b |G\rangle = |G \wedge ab\rangle$. -/
theorem pivot_unitary_bipartite (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    {a b : V} (hab : G.Adj a b) :
    tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState G) =
      graphState (pivot G a b) := by
  classical
  rw [isBipartiteOn_iff] at hBip
  rw [pivot_unitary_general G hab]
  have hno_common : ∀ v : V, ¬ (G.Adj a v ∧ G.Adj b v) := by
    intro v ⟨hav, hbv⟩
    by_cases ha : a ∈ S
    · have hb : b ∈ Sᶜ := fun hbS ↦ hBip.1 ha hbS (G.ne_of_adj hab) hab
      by_cases hv : v ∈ S
      · exact hBip.1 ha hv (G.ne_of_adj hav) hav
      · exact hBip.2 hb hv (G.ne_of_adj hbv) hbv
    · have hb : b ∈ S := by
        by_contra hbS
        exact hBip.2 ha hbS (G.ne_of_adj hab) hab
      by_cases hv : v ∈ S
      · exact hBip.1 hb hv (G.ne_of_adj hbv) hbv
      · exact hBip.2 ha hv (G.ne_of_adj hav) hav
  have h1 : (fun v : V ↦ if G.Adj a v ∧ G.Adj b v then zRot Real.pi else 1) = fun _ ↦ 1 := by
    ext v; simp [hno_common v]
  rw [h1, tensorLin_one, LinearMap.id_apply]


end PivotOps

end Papers.arxiv_2603_25219

end
