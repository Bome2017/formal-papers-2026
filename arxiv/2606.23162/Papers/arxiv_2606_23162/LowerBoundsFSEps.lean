module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GroupDistance
public import Papers.arxiv_2606_23162.LowerBoundsFS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FS-Model `Ω(1 / ε)` Query Lower Bound and FS Lower-Bound Non-Vacuity Witness

Establishes the closing `Ω(1 / ε)` query lower bound of Section 6 (`main.tex:587-589`) of
`arXiv:2606.23162` together with an unconditional non-vacuity witness for all FS-model lower bounds:

* `fs_tester_omega_inv_eps`: Using `GroupDistance.exists_hom_of_almost_hom` on disjoint
  column-block modifications of any group operation in `𝒞`, proves every `Q`-query FS-model tester
  for any abelian class `𝒞` with `0 < ε < 1 / 46` on any size `n` admitting an operation in `𝒞`
  with `1 ≤ ε * n` satisfies `1 ≤ 15 * ε * Q` (`Q ≥ 1 / (15 * ε) = Ω(1 / ε)`).
* `witness_lowerBoundsFS_nonvacuous`: unconditional non-vacuity witness for `LowerBoundsFS` and
  `LowerBoundsFSEps`.

## Main results

* `fs_tester_omega_inv_eps`, `witness_lowerBoundsFS_nonvacuous`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### `Ω(1 / ε)` FS-Model Query Lower Bound (`main.tex:587-589`) -/

/-- Private diamond-free wrapper for an explicit `Group` structure on `Fin n`. -/
private structure WrapFS {n : ℕ} (g : Group (Fin n)) where
  val : Fin n

private instance instFintypeWrapFS {n : ℕ} (g : Group (Fin n)) : Fintype (WrapFS g) :=
  Fintype.ofEquiv (Fin n) ⟨WrapFS.mk, WrapFS.val, fun _ => rfl, fun _ => rfl⟩

private instance instDecidableEqWrapFS {n : ℕ} (g : Group (Fin n)) : DecidableEq (WrapFS g) :=
  fun a b => decidable_of_iff (a.val = b.val)
    ⟨fun h => by cases a; cases b; congr, congrArg WrapFS.val⟩

private instance instGroupWrapFS {n : ℕ} (g : Group (Fin n)) : Group (WrapFS g) :=
  @Equiv.group (WrapFS g) (Fin n) ⟨WrapFS.val, WrapFS.mk, fun _ => rfl, fun _ => rfl⟩ g

/-- Modifying `r` full columns `C` of any group Cayley table (`8 * r ≤ n`, `n ≥ 2`) yields a
magma at Hamming distance at least `(r * n) / 3` from EVERY group operation on `Fin n`. -/
private theorem colBlockMod_far_from_all_groups {n r : ℕ} (hn2 : 2 ≤ n)
    (hr8 : 8 * r ≤ n) (g : Group (Fin n)) (C : Finset (Fin n)) (hC : C.card = r) :
    let nextFin : Fin n → Fin n := fun z => ⟨(z.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let opMod : Fin n → Fin n → Fin n := fun x y => if y ∈ C then nextFin (g.mul x y) else g.mul x y
    ∀ g' : Group (Fin n), r * n ≤ 3 * hammingDist opMod g'.mul := by
  intro nextFin opMod g'
  have hnextNe : ∀ z : Fin n, nextFin z ≠ z := fun z h => by
    have hv : (z.val + 1) % n = z.val := congrArg Fin.val h
    have hzlt := z.isLt
    by_cases hlast : z.val + 1 = n
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hdistMod : hammingDist g.mul opMod = r * n := by
    rw [hammingDist_eq_card_filter]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n => g.mul p.1 p.2 ≠ opMod p.1 p.2) =
        (Finset.univ : Finset (Fin n)) ×ˢ C := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, opMod]
      by_cases hy : y ∈ C
      · simp [hy, (hnextNe (g.mul x y)).symm]
      · simp [hy]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hC, mul_comm]
  by_cases hFar : 4 * (r * n) ≤ 3 * hammingDist g.mul g'.mul
  · have htri : hammingDist g.mul g'.mul ≤ hammingDist g.mul opMod + hammingDist opMod g'.mul := by
      rw [hammingDist_eq_card_filter, hammingDist_eq_card_filter, hammingDist_eq_card_filter]
      refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Fin n × Fin n =>
          g.mul p.1 p.2 ≠ opMod p.1 p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => opMod p.1 p.2 ≠ g'.mul p.1 p.2)) ?_).trans
        (Finset.card_union_le _ _)
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
      by_contra hboth; push Not at hboth
      exact hp (hboth.1.trans hboth.2)
    omega
  · -- `3 * hammingDist g.mul g'.mul < 4 * r * n`, so `6 * d < 8 * r * n ≤ n^2`: apply BLR.
    have h6lt : 6 * hammingDist g.mul g'.mul < n ^ 2 := by
      have h1 : 8 * (r * n) ≤ n * n := by
        have := Nat.mul_le_mul_right n hr8; linarith
      rw [sq]; omega
    let f : WrapFS g → WrapFS g' := fun x => ⟨x.val⟩
    have hD_eq : (Finset.univ.filter fun p : WrapFS g × WrapFS g =>
        f (p.1 * p.2) ≠ f p.1 * f p.2).card = hammingDist g.mul g'.mul := by
      rw [hammingDist_eq_card_filter]
      refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro hEq; apply hp
        change (⟨g.mul p.1.val p.2.val⟩ : WrapFS g') = ⟨g'.mul p.1.val p.2.val⟩
        rw [hEq]
      · intro ⟨⟨a₁⟩, ⟨b₁⟩⟩ _ ⟨⟨a₂⟩, ⟨b₂⟩⟩ _ hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; rfl
      · intro q hq
        refine ⟨(⟨q.1⟩, ⟨q.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        intro hEq; apply hq; exact congrArg WrapFS.val hEq
    have hCardW : Fintype.card (WrapFS g) = n := by
      rw [Fintype.card_congr ⟨WrapFS.val, WrapFS.mk, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]
    obtain ⟨h, hh⟩ := exists_hom_of_almost_hom f (by rw [hD_eq, hCardW]; exact h6lt)
    rw [hCardW] at hh
    let B : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (h ⟨x⟩).val ≠ x
    let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (h ⟨x⟩).val = x
    have hBcard : 4 * B.card < n := by
      have hEqB : B.card = (Finset.univ.filter fun x : WrapFS g => h x ≠ f x).card := by
        refine Finset.card_bij (fun x _ => (⟨x⟩ : WrapFS g)) ?_ ?_ ?_
        · intro x hx
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro heq; exact hx (congrArg WrapFS.val heq)
        · intro _ _ _ _ heq; exact congrArg WrapFS.val heq
        · intro ⟨x⟩ hx
          refine ⟨x, ?_, rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro heq; apply hx
          cases hv : h ⟨x⟩ with
          | mk v =>
            simp only [hv] at heq; subst heq; rfl
      omega
    have hAB : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint]
      · have hun : A ∪ B = Finset.univ := by ext x; simp [A, B]; tauto
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    -- Set 1: Disagreements inside `Fin n × (C ∩ A)` (`x ∈ A ∧ g.mul x y ∈ A`).
    let D₁ : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.2 ∈ C ∩ A ∧ p.1 ∈ A ∧ g.mul p.1 p.2 ∈ A
    -- Set 2: Disagreements outside `Fin n × C` (`x ∈ B ∧ y ∈ A \ C ∧ g.mul x y ∈ A`).
    let D₂ : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.1 ∈ B ∧ p.2 ∈ A \ C ∧ g.mul p.1 p.2 ∈ A
    have hDisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hc1 : p.2 ∈ C := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).2.1).1
      have hc2 : p.2 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2.1).2
      exact hc2 hc1
    have hSub1 : D₁ ⊆ Finset.univ.filter fun p : Fin n × Fin n =>
        opMod p.1 p.2 ≠ g'.mul p.1 p.2 := by
      intro ⟨x, y⟩ hp
      simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hp
      obtain ⟨⟨hyC, hyA⟩, hxA, hxyA⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, opMod, hyC, ↓reduceIte]
      have hx : (h ⟨x⟩).val = x := (Finset.mem_filter.mp hxA).2
      have hy : (h ⟨y⟩).val = y := (Finset.mem_filter.mp hyA).2
      have hxy : (h ⟨g.mul x y⟩).val = g.mul x y := (Finset.mem_filter.mp hxyA).2
      have hmul : g'.mul x y = g.mul x y := by
        have hm := congrArg WrapFS.val (h.map_mul ⟨x⟩ ⟨y⟩)
        change (h ⟨g.mul x y⟩).val = g'.mul (h ⟨x⟩).val (h ⟨y⟩).val at hm
        rw [hx, hy, hxy] at hm; exact hm.symm
      rw [hmul]; exact hnextNe (g.mul x y)
    have hSub2 : D₂ ⊆ Finset.univ.filter fun p : Fin n × Fin n =>
        opMod p.1 p.2 ≠ g'.mul p.1 p.2 := by
      intro ⟨x, y⟩ hp
      simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp
      obtain ⟨hxB, ⟨hyA, hyNotC⟩, hxyA⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, opMod, hyNotC, ↓reduceIte]
      have hxNe : (h ⟨x⟩).val ≠ x := (Finset.mem_filter.mp hxB).2
      have hy : (h ⟨y⟩).val = y := (Finset.mem_filter.mp hyA).2
      have hxy : (h ⟨g.mul x y⟩).val = g.mul x y := (Finset.mem_filter.mp hxyA).2
      have hm := congrArg WrapFS.val (h.map_mul ⟨x⟩ ⟨y⟩)
      change (h ⟨g.mul x y⟩).val = g'.mul (h ⟨x⟩).val (h ⟨y⟩).val at hm
      rw [hy, hxy] at hm
      intro heq
      have hcancel : (⟨(h ⟨x⟩).val⟩ : WrapFS g') * ⟨y⟩ = ⟨x⟩ * ⟨y⟩ := by
        apply congrArg WrapFS.mk; exact hm.symm.trans heq
      exact hxNe (congrArg WrapFS.val (mul_right_cancel hcancel))
    have hCard1 : (C ∩ A).card * (n - 2 * B.card) ≤ D₁.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := C ∩ A)
        (fun p hp => (Finset.mem_filter.mp hp).2.1)]
      calc (C ∩ A).card * (n - 2 * B.card)
          = ∑ _y ∈ C ∩ A, (n - 2 * B.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ C ∩ A, (D₁.filter fun p => p.2 = y).card := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hcol : (D₁.filter fun p => p.2 = y).card =
                (Finset.univ.filter fun x : Fin n => x ∈ A ∧ g.mul x y ∈ A).card := by
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro ⟨x, y'⟩ hp
                simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                rcases hp with ⟨⟨_, hxA, hxyA⟩, rfl⟩; exact ⟨hxA, hxyA⟩
              · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hEq
                have hy1 := (Finset.mem_filter.mp h1).2
                have hy2 := (Finset.mem_filter.mp h2).2
                exact Prod.ext hEq (hy1.trans hy2.symm)
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                exact ⟨(x, y), Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx.1, hx.2⟩, rfl⟩, rfl⟩
            rw [hcol]
            let bad : Finset (Fin n) := B ∪ Finset.univ.filter fun x : Fin n => g.mul x y ∈ B
            have hbad2 : (Finset.univ.filter fun x : Fin n => g.mul x y ∈ B).card = B.card := by
              refine Finset.card_bij (fun x _ => g.mul x y) ?_ ?_ ?_
              · intro x hx; exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ hEq
                have : (⟨x₁⟩ : WrapFS g) * ⟨y⟩ = ⟨x₂⟩ * ⟨y⟩ := congrArg WrapFS.mk hEq
                exact congrArg WrapFS.val (mul_right_cancel this)
              · intro z hz
                let w : WrapFS g := ⟨z⟩ * (⟨y⟩ : WrapFS g)⁻¹
                refine ⟨w.val, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have : g.mul w.val y = z := by
                    have hmul : w * (⟨y⟩ : WrapFS g) = ⟨z⟩ := inv_mul_cancel_right _ _
                    exact congrArg WrapFS.val hmul
                  rwa [this]
                · have hmul : w * (⟨y⟩ : WrapFS g) = ⟨z⟩ := inv_mul_cancel_right _ _
                  exact congrArg WrapFS.val hmul
            have hbadLe : bad.card ≤ 2 * B.card := by
              have hle : bad.card ≤
                  B.card + (Finset.univ.filter fun x : Fin n => g.mul x y ∈ B).card :=
                Finset.card_union_le B (Finset.univ.filter fun x : Fin n => g.mul x y ∈ B)
              omega
            have hcov : (Finset.univ : Finset (Fin n)) ⊆
                (Finset.univ.filter fun x : Fin n => x ∈ A ∧ g.mul x y ∈ A) ∪ bad := fun x _ => by
              simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
              tauto
            have hcovC := Finset.card_le_card hcov
            have hu := Finset.card_union_le
              (Finset.univ.filter fun x : Fin n => x ∈ A ∧ g.mul x y ∈ A) bad
            rw [Finset.card_univ, Fintype.card_fin] at hcovC
            omega
    have hCard2 : B.card * (n - 2 * B.card - r) ≤ D₂.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B)
        (fun p hp => (Finset.mem_filter.mp hp).2.1)]
      calc B.card * (n - 2 * B.card - r)
          = ∑ _x ∈ B, (n - 2 * B.card - r) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ B, (D₂.filter fun p => p.1 = x).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hrow : (D₂.filter fun p => p.1 = x).card =
                (Finset.univ.filter fun y : Fin n => y ∈ A \ C ∧ g.mul x y ∈ A).card := by
              refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
              · intro ⟨x', y⟩ hp
                simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                rcases hp with ⟨⟨_, hy, hxy⟩, rfl⟩; exact ⟨hy, hxy⟩
              · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hEq
                have hx1 := (Finset.mem_filter.mp h1).2
                have hx2 := (Finset.mem_filter.mp h2).2
                exact Prod.ext (hx1.trans hx2.symm) hEq
              · intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                exact ⟨(x, y), Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy.1, hy.2⟩, rfl⟩, rfl⟩
            rw [hrow]
            let bad : Finset (Fin n) :=
              (B ∪ Finset.univ.filter fun y : Fin n => g.mul x y ∈ B) ∪ C
            have hbad2 : (Finset.univ.filter fun y : Fin n => g.mul x y ∈ B).card = B.card := by
              refine Finset.card_bij (fun y _ => g.mul x y) ?_ ?_ ?_
              · intro y hy; exact (Finset.mem_filter.mp hy).2
              · intro y₁ _ y₂ _ hEq
                have : (⟨x⟩ : WrapFS g) * ⟨y₁⟩ = ⟨x⟩ * ⟨y₂⟩ := congrArg WrapFS.mk hEq
                exact congrArg WrapFS.val (mul_left_cancel this)
              · intro z hz
                let w : WrapFS g := (⟨x⟩ : WrapFS g)⁻¹ * ⟨z⟩
                refine ⟨w.val, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have : g.mul x w.val = z := by
                    have hmul : (⟨x⟩ : WrapFS g) * w = ⟨z⟩ := mul_inv_cancel_left _ _
                    exact congrArg WrapFS.val hmul
                  rwa [this]
                · have hmul : (⟨x⟩ : WrapFS g) * w = ⟨z⟩ := mul_inv_cancel_left _ _
                  exact congrArg WrapFS.val hmul
            have hbadLe : bad.card ≤ 2 * B.card + r := by
              have h1 : bad.card ≤
                  (B ∪ Finset.univ.filter fun y : Fin n => g.mul x y ∈ B).card + C.card :=
                Finset.card_union_le
                  (B ∪ Finset.univ.filter fun y : Fin n => g.mul x y ∈ B) C
              have h2 := Finset.card_union_le B (Finset.univ.filter fun y : Fin n => g.mul x y ∈ B)
              omega
            have hcov : (Finset.univ : Finset (Fin n)) ⊆
                (Finset.univ.filter fun y : Fin n => y ∈ A \ C ∧ g.mul x y ∈ A) ∪ bad :=
              fun y _ => by
              simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff, A, B]
              tauto
            have hcovC := Finset.card_le_card hcov
            have hu := Finset.card_union_le
              (Finset.univ.filter fun y : Fin n => y ∈ A \ C ∧ g.mul x y ∈ A) bad
            rw [Finset.card_univ, Fintype.card_fin] at hcovC
            omega
    have hDistGe : D₁.card + D₂.card ≤ hammingDist opMod g'.mul := by
      rw [hammingDist_eq_card_filter, ← Finset.card_union_of_disjoint hDisj]
      exact Finset.card_le_card (Finset.union_subset hSub1 hSub2)
    have hCsplit : r ≤ (C ∩ A).card + B.card := by
      have hsub : C ⊆ (C ∩ A) ∪ B := fun y hy => by
        simp only [Finset.mem_union, Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hA : (h ⟨y⟩).val = y
        · exact Or.inl ⟨hy, hA⟩
        · exact Or.inr hA
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hStepMul : r * (n - 2 * B.card - r) ≤ D₁.card + D₂.card := by
      calc r * (n - 2 * B.card - r)
          ≤ ((C ∩ A).card + B.card) * (n - 2 * B.card - r) := Nat.mul_le_mul_right _ hCsplit
        _ = (C ∩ A).card * (n - 2 * B.card - r) + B.card * (n - 2 * B.card - r) := by ring
        _ ≤ (C ∩ A).card * (n - 2 * B.card) + B.card * (n - 2 * B.card - r) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
        _ ≤ D₁.card + D₂.card := Nat.add_le_add hCard1 hCard2
    have h3ge : n ≤ 3 * (n - 2 * B.card - r) := by omega
    calc r * n ≤ r * (3 * (n - 2 * B.card - r)) := Nat.mul_le_mul_left r h3ge
      _ = 3 * (r * (n - 2 * B.card - r)) := by ring
      _ ≤ 3 * hammingDist opMod g'.mul := Nat.mul_le_mul_left 3 (hStepMul.trans hDistGe)

/-- Probability that an FS-model program `P` running on `op` queries at least one entry `(u, v)`
with `v ∈ C`. -/
private noncomputable def hitColProb {n : ℕ} (op : Fin n → Fin n → Fin n)
    (C : Finset (Fin n)) {α : Type} : ProbOracleComp (fsSpec n) α → ℝ
  | .pure _ => 0
  | .liftBind (.inl m) cont =>
      (∑ i : Fin (m + 1), hitColProb op C (cont i)) / ((m + 1 : ℕ) : ℝ)
  | .liftBind (.inr (u, v)) cont =>
      if v ∈ C then 1 else hitColProb op C (cont (op u v))

private theorem hitColProb_nonneg {n : ℕ} (op : Fin n → Fin n → Fin n) (C : Finset (Fin n))
    {α : Type} (P : ProbOracleComp (fsSpec n) α) : 0 ≤ hitColProb op C P := by
  induction P with
  | pure _ => exact le_rfl
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      dsimp only [hitColProb]
      exact div_nonneg (Finset.sum_nonneg fun i _ => ih i) (by positivity)
    | inr pq =>
      rcases pq with ⟨u, v⟩
      dsimp only [hitColProb]
      split_ifs
      · norm_num
      · exact ih (op u v)

private theorem hitColProb_sum_le {n M : ℕ} (op : Fin n → Fin n → Fin n)
    (C : Fin M → Finset (Fin n))
    (hDisj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂))
    {α : Type} (P : ProbOracleComp (fsSpec n) α) {k : ℕ}
    (hk : ProbOracleComp.IsQueryBounded P k) :
    ∑ j : Fin M, hitColProb op (C j) P ≤ (k : ℝ) := by
  induction hk with
  | pure a m =>
    have h0 : ∀ j : Fin M, hitColProb op (C j) (pure a) = 0 := fun _ => rfl
    simp_rw [h0, Finset.sum_const_zero]
    positivity
  | liftBind q cont m _ ih =>
    cases q with
    | inl r =>
      have hStep : ∀ j : Fin M, hitColProb op (C j) (OracleComp.query (Sum.inl r) >>= cont) =
          (∑ i : Fin (r + 1), hitColProb op (C j) (cont i)) / ((r + 1 : ℕ) : ℝ) := fun _ => rfl
      simp_rw [hStep]
      dsimp only [Sum.elim]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      calc ∑ i : Fin (r + 1), ∑ j : Fin M, hitColProb op (C j) (cont i)
          ≤ ∑ _i : Fin (r + 1), (m : ℝ) := Finset.sum_le_sum fun i _ => ih i
        _ = ((m + 0 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero,
              mul_comm]
    | inr pq =>
      rcases pq with ⟨u, v⟩
      have hStep : ∀ j : Fin M,
          hitColProb op (C j) (OracleComp.query (Sum.inr (u, v)) >>= cont) =
            if v ∈ C j then 1 else hitColProb op (C j) (cont (op u v)) := fun _ => rfl
      simp_rw [hStep]
      dsimp only [Sum.elim]
      have hHit1 : (∑ j : Fin M, (if v ∈ C j then (1 : ℝ) else 0)) ≤ 1 := by
        by_cases hex : ∃ j₀ : Fin M, v ∈ C j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          have huniq : ∀ j : Fin M, (if v ∈ C j then (1 : ℝ) else 0) =
              if j = j₀ then 1 else 0 := fun j => by
            by_cases hj : j = j₀
            · subst hj; simp [hj₀]
            · have hnot : v ∉ C j := fun hv =>
                Finset.disjoint_left.mp (hDisj j j₀ hj) hv hj₀
              simp [hj, hnot]
          rw [Finset.sum_congr rfl fun j _ => huniq j, Finset.sum_ite_eq']
          simp
        · push Not at hex
          simp [hex]
      have hSplit : ∀ j : Fin M,
          (if v ∈ C j then (1 : ℝ) else hitColProb op (C j) (cont (op u v))) ≤
          (if v ∈ C j then (1 : ℝ) else 0) + hitColProb op (C j) (cont (op u v)) := fun j => by
        split_ifs
        · linarith [hitColProb_nonneg op (C j) (cont (op u v))]
        · linarith
      calc ∑ j : Fin M, (if v ∈ C j then (1 : ℝ) else hitColProb op (C j) (cont (op u v)))
          ≤ ∑ j : Fin M, ((if v ∈ C j then (1 : ℝ) else 0) +
              hitColProb op (C j) (cont (op u v))) := Finset.sum_le_sum fun j _ => hSplit j
        _ = (∑ j : Fin M, (if v ∈ C j then (1 : ℝ) else 0)) +
              ∑ j : Fin M, hitColProb op (C j) (cont (op u v)) := Finset.sum_add_distrib
        _ ≤ 1 + (m : ℝ) := add_le_add hHit1 (ih (op u v))
        _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring

private theorem fsAcceptProb_diff_le_hitColProb {n : ℕ} (op₁ op₂ : Fin n → Fin n → Fin n)
    (C : Finset (Fin n)) (hAgree : ∀ u v : Fin n, v ∉ C → op₁ u v = op₂ u v)
    (T : FSTester n) :
    |fsAcceptProb T op₁ - fsAcceptProb T op₂| ≤ hitColProb op₁ C T := by
  induction T with
  | pure b =>
    simp [fsAcceptProb_eq, fsEval_pure, hitColProb]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      have hEq : PFunctor.FreeM.liftBind (Sum.inl m) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]; rfl
      have hEvalAvg : ∀ op : Fin n → Fin n → Fin n,
          fsAcceptProb (PFunctor.FreeM.liftBind (Sum.inl m) cont) op =
            (∑ i : Fin (m + 1), fsAcceptProb (cont i) op) / ((m + 1 : ℕ) : ℝ) := fun op => by
        rw [hEq, fsAcceptProb_eq, fsEval_bind, fsEval_sample, PMF.bind_apply, tsum_fintype]
        have hFin : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
            ProbComp.eval (ProbComp.unifFin m) i * fsEval (cont i) op true ≠ ⊤ := fun i _ =>
          ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        rw [ENNReal.toReal_sum hFin]
        have hT : ∀ i : Fin (m + 1),
            (ProbComp.eval (ProbComp.unifFin m) i * fsEval (cont i) op true).toReal =
            fsAcceptProb (cont i) op / ((m + 1 : ℕ) : ℝ) := fun i => by
          rw [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
            ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, fsAcceptProb_eq,
            inv_mul_eq_div]
        simp_rw [hT, ← Finset.sum_div]
      rw [hEvalAvg op₁, hEvalAvg op₂]
      dsimp only [hitColProb]
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      exact div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ih i)) (by positivity)
    | inr pq =>
      rcases pq with ⟨u, v⟩
      have hEq : PFunctor.FreeM.liftBind (Sum.inr (u, v)) cont =
          ProbOracleComp.query (u, v) >>= cont := rfl
      dsimp only [hitColProb]
      rw [hEq]
      split_ifs with hv
      · have h01 : ∀ op, 0 ≤ fsAcceptProb (ProbOracleComp.query (u, v) >>= cont) op ∧
            fsAcceptProb (ProbOracleComp.query (u, v) >>= cont) op ≤ 1 := fun op => by
          rw [fsAcceptProb_eq]
          exact ⟨ENNReal.toReal_nonneg,
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)⟩
        rw [abs_le]; constructor <;> linarith [(h01 op₁).1, (h01 op₁).2, (h01 op₂).1, (h01 op₂).2]
      · have hStep : ∀ op : Fin n → Fin n → Fin n,
            fsAcceptProb (ProbOracleComp.query (u, v) >>= cont) op =
            fsAcceptProb (cont (op u v)) op := fun op => by
          simp [fsAcceptProb_eq, fsEval_bind, fsEval_query]
        rw [hStep op₁, hStep op₂, ← hAgree u v hv]
        exact ih (op₁ u v)

/-- **Closing `Ω(1 / ε)` FS-Model Query Lower Bound (`main.tex:587-589`)**: For ANY abelian class
`𝒞`, ANY `0 < ε < 1 / 46`, ANY size `n` admitting an operation in `𝒞` with `1 ≤ ε * n`, and ANY
`Q`-query FS-model tester `T : FSTester n` for `𝒞` at proximity `ε`, we have `1 ≤ 15 * ε * Q`
(i.e. `Q ≥ 1 / (15 * ε) = Ω(1 / ε)`). -/
theorem fs_tester_omega_inv_eps {𝒞 : AbelianClass} {ε : ℝ} (hε : 0 < ε) (hε46 : ε < 1 / 46)
    {n : ℕ} (hEn : 1 ≤ ε * (n : ℝ)) (op : Fin n → Fin n → Fin n) (hIn : InClass 𝒞 op)
    (T : FSTester n) (Q : ℕ) (hT : IsFSTester T 𝒞 ε Q) :
    1 ≤ 15 * ε * (Q : ℝ) := by
  have hn47 : 47 ≤ n := by
    have hlt : (46 : ℝ) < (n : ℝ) := by nlinarith
    have hnat : 46 < n := by exact_mod_cast hlt
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, hmul, _⟩ := inClass_iff.mp hIn
  have hgm : g.mul = op := funext fun x => funext fun y => hmul x y
  set r : ℕ := Nat.ceil (3 * ε * (n : ℝ))
  have hrGe : 3 * ε * (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hrLt : (r : ℝ) < 3 * ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrPos : 1 ≤ r := by
    have : (0 : ℝ) < (r : ℝ) := by nlinarith
    exact_mod_cast (show (0 : ℕ) < r by exact_mod_cast this)
  have hr8 : 8 * r ≤ n := by
    have h8R : ((8 * r : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      have : 8 * (3 * ε * (n : ℝ) + 1) < (n : ℝ) := by nlinarith
      linarith
    exact le_of_lt (by exact_mod_cast h8R)
  set M : ℕ := n / r
  have hMpos : 0 < M := Nat.div_pos (by omega) hrPos
  let C : Fin M → Finset (Fin n) := fun j =>
    Finset.univ.filter fun y : Fin n => j.val * r ≤ y.val ∧ y.val < (j.val + 1) * r
  have hCcard : ∀ j : Fin M, (C j).card = r := fun j => by
    have hsucc : (j.val + 1) * r = j.val * r + r := Nat.succ_mul j.val r
    have hlt : (j.val + 1) * r ≤ n := by
      calc (j.val + 1) * r ≤ M * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.isLt)
        _ ≤ n := Nat.div_mul_le_self n r
    refine (Finset.card_bij (fun y _ => (⟨y.val - j.val * r, by
        have hy := (Finset.mem_filter.mp ‹_›).2; omega⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro y₁ h₁ y₂ h₂ hEq
      have hy1 := (Finset.mem_filter.mp h₁).2
      have hy2 := (Finset.mem_filter.mp h₂).2
      have hv : y₁.val - j.val * r = y₂.val - j.val * r := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨j.val * r + t.val, by have := t.isLt; omega⟩, ?_, ?_⟩
      · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        have := t.isLt; omega
      · ext; dsimp only; omega
  have hDisj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂) := fun j₁ j₂ hne => by
    rw [Finset.disjoint_left]; intro y h1 h2
    have hy1 := (Finset.mem_filter.mp h1).2
    have hy2 := (Finset.mem_filter.mp h2).2
    have hvne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · have : (j₁.val + 1) * r ≤ j₂.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
      omega
    · have : (j₂.val + 1) * r ≤ j₁.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hgt)
      omega
  have hSumLe : ∑ j : Fin M, hitColProb op (C j) T ≤ (Q : ℝ) :=
    hitColProb_sum_le op C hDisj T hT.queryBounded
  have hexJ : ∃ j₀ : Fin M, (M : ℝ) * hitColProb op (C j₀) T ≤ (Q : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : (Q : ℝ) < ∑ j : Fin M, hitColProb op (C j) T := by
      have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      have hsum : (M : ℝ) * (Q : ℝ) < ∑ j : Fin M, (M : ℝ) * hitColProb op (C j) T := by
        calc (M : ℝ) * (Q : ℝ) = ∑ _j : Fin M, (Q : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ < ∑ j : Fin M, (M : ℝ) * hitColProb op (C j) T :=
              Finset.sum_lt_sum_of_nonempty
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩) (fun j _ => hall j)
      rw [← Finset.mul_sum] at hsum
      exact lt_of_mul_lt_mul_left hsum (le_of_lt hMposR)
    linarith
  obtain ⟨j₀, hj₀⟩ := hexJ
  let nextFin : Fin n → Fin n := fun z => ⟨(z.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let opMod : Fin n → Fin n → Fin n :=
    fun x y => if y ∈ C j₀ then nextFin (op x y) else op x y
  have hFarMod : IsFarFromClass 𝒞 opMod ε := by
    rw [isFarFromClass_iff]
    intro op' hop'
    obtain ⟨g', hg'mul, _⟩ := inClass_iff.mp hop'
    have hgm' : g'.mul = op' := funext fun x => funext fun y => hg'mul x y
    have h3 := colBlockMod_far_from_all_groups (by omega) hr8 g.toGroup (C j₀) (hCcard j₀)
      g'.toGroup
    have h3' : r * n ≤ 3 * hammingDist opMod op' := by
      simpa [opMod, hgm, hgm'] using h3
    rw [isFarFromOp_iff, Fintype.card_fin]
    have h3R : ((r * n : ℕ) : ℝ) ≤ 3 * (hammingDist opMod op' : ℝ) := by exact_mod_cast h3'
    push_cast at h3R
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hAcc : 2 / 3 ≤ fsAcceptProb T op := hT.accept op hIn
  have hRej : fsAcceptProb T opMod ≤ 1 / 3 := hT.reject opMod hFarMod
  have hDiff := fsAcceptProb_diff_le_hitColProb op opMod (C j₀)
    (fun u v hv => by simp [opMod, hv]) T
  rw [abs_le] at hDiff
  have hHitGe : (1 / 3 : ℝ) ≤ hitColProb op (C j₀) T := by linarith
  have hMle3Q : (M : ℝ) ≤ 3 * (Q : ℝ) := by nlinarith
  have hMge : (n : ℝ) / (r : ℝ) - 1 ≤ (M : ℝ) := by
    have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : n < (M + 1) * r := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add (a := n) (b := r) (by omega)
    have hltR : (n : ℝ) < ((M : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hrPosR]
    exact le_of_lt hltR
  have hrLe4 : (r : ℝ) ≤ 4 * ε * (n : ℝ) := by linarith
  have hrPosR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hInvGe : 1 / (4 * ε) ≤ (n : ℝ) / (r : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hrPosR]
    nlinarith
  have h15 : 1 ≤ 5 * ε * (M : ℝ) := by
    have h1 : 1 / (4 * ε) - 1 ≤ (M : ℝ) := by linarith
    have h2 : 1 - 4 * ε ≤ 4 * ε * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * ε)
      have h4e : 4 * ε ≠ 0 := by positivity
      have hsimp : 4 * ε * (1 / (4 * ε) - 1) = 1 - 4 * ε := by field_simp
      linarith
    have h3 : 4 * ε ≤ ε * (M : ℝ) := by
      have : (4 : ℝ) ≤ (M : ℝ) := by
        have h46 : (46 / 4 : ℝ) < 1 / (4 * ε) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      nlinarith
    linarith
  nlinarith

/-- Unconditional non-vacuity witness for `LowerBoundsFS`: `isoZ4PowClass` is isomorphism-closed,
size `n = 4 ^ 1 = 4` non-vacuously inhabits both `Z4Pow 1` (`InClass isoZ4PowClass`) and `Z4Z2 1`
(which is `1 / 4`-far from `isoZ4PowClass`), and size `n = 48` with `ε = 1 / 47` non-vacuously
satisfies all hypotheses of `fs_tester_omega_inv_eps`. -/
theorem witness_lowerBoundsFS_nonvacuous :
    IsIsoClosed isoZ4PowClass ∧
    (∃ op : Fin 4 → Fin 4 → Fin 4, InClass isoZ4PowClass op) ∧
    (∃ op : Fin 4 → Fin 4 → Fin 4, IsFarFromClass isoZ4PowClass op (1 / 4 : ℝ)) ∧
    ((0 : ℝ) < 1 / 47 ∧ (1 / 47 : ℝ) < 1 / 46 ∧ (1 : ℝ) ≤ (1 / 47 : ℝ) * (48 : ℝ) ∧
      ∃ op : Fin 48 → Fin 48 → Fin 48, InClass allAbelianClass op) := by
  refine ⟨isIsoClosed_isoZ4PowClass, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · let e1 : Z4Pow 1 ≃ Fin 4 := Fintype.equivFinOfCardEq (card_z4Pow 1)
    exact ⟨transportOp (fun x y => x * y) e1,
      inClass_transportOp isIsoClosed_isoZ4PowClass
        (inClassGroup_isoZ4PowClass_iff.mpr ⟨1, ⟨MulEquiv.refl _⟩⟩) e1⟩
  · let e2 : Z4Z2 1 ≃ Fin 4 := Fintype.equivFinOfCardEq (card_z4Z2 le_rfl)
    exact ⟨transportOp (fun x y => x * y) e2, z4Z2_quarter_far_from_isoZ4PowClass le_rfl e2⟩
  · let e48 : Multiplicative (ZMod 48) ≃ Fin 48 :=
      Multiplicative.toAdd.trans (ZMod.finEquiv 48).symm.toEquiv
    exact ⟨transportOp (fun x y => x * y) e48,
      inClass_transportOp isIsoClosed_allAbelianClass (inClassGroup_allAbelianClass _) e48⟩

end Papers.arxiv_2606_23162
