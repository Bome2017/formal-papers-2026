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

public import Papers.arxiv_2606_23162.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamming Distance Lower Bounds Between Finite Groups and Magmas

Proves BLR self-correction, `Lemma \ref{TGD}` (`main.tex:557-559`), and the `1 / 7`-farness bound
for adjoining an absorbing element to a finite group (used to refute sublinear PS-model testing).

## Main definitions

* `absorbingOp`: the binary operation on `Fin (M + 1)` extending `op` on `Fin M` with absorbing
  element `M`.

## Main results

* `exists_hom_of_almost_hom`: BLR majority self-correction for almost-homomorphisms between finite
  groups (`δ < 1 / 6`).
* `nonIso_groups_sixth_far`, `nonIso_groups_far`: `Lemma \ref{TGD}` (`main.tex:557-559`).
* `absorbingOp_far_from_all_groups`, `absorbingOp_far_from_class`: `H ⊔ {⋆}` is `1 / 7`-far from
  every group on `Fin (M + 1)` for `M ≥ 16`.
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-! ### BLR Self-Correction and `Lemma \ref{TGD}` -/

/-- Partitioning a finset by a predicate and its negation preserves total cardinality. -/
private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- **BLR Self-Correction Lemma**: Let `f : H → G` be any map between finite groups (`|H| > 0`)
whose homomorphism disagreement count `D = |{(x, y) ∈ H² | f (x * y) ≠ f x * f y}|` satisfies
`6 * D < |H|²`. Then there exists a group homomorphism `g : H →* G` agreeing with `f` on strictly
more than `(3 / 4) * |H|` elements (specifically `4 * |{x | g x ≠ f x}| < |H|`). -/
theorem exists_hom_of_almost_hom {H G : Type*} [Fintype H] [Finite G]
    [DecidableEq G] [Group H] [Group G]
    (f : H → G)
    (hD : 6 * (Finset.univ.filter fun p : H × H => f (p.1 * p.2) ≠ f p.1 * f p.2).card <
      Fintype.card H ^ 2) :
    ∃ g : H →* G,
      4 * (Finset.univ.filter fun x : H => g x ≠ f x).card < Fintype.card H := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set n : ℕ := Fintype.card H with hn_def
  set D : ℕ :=
    (Finset.univ.filter fun p : H × H => f (p.1 * p.2) ≠ f p.1 * f p.2).card with hD_def
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  let h (x y : H) : G := f (x * y) * (f y)⁻¹
  let cnt (x : H) (z : G) : ℕ := (Finset.univ.filter fun y : H => h x y = z).card
  have hG_ne : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ _⟩
  choose gfun _ hgfun_max using
    fun x : H => Finset.exists_max_image (Finset.univ : Finset G) (cnt x) hG_ne
  -- Step 1: For every x ∈ H, ∑_z (cnt x z)² ≥ n² - 2 * D, hence cnt x (gfun x) * n ≥ n² - 2 * D.
  have hmaj : ∀ x : H, n ^ 2 ≤ cnt x (gfun x) * n + 2 * D := by
    intro x
    let eqPairs : Finset (H × H) := Finset.univ.filter fun p : H × H => h x p.1 = h x p.2
    let nePairs : Finset (H × H) := Finset.univ.filter fun p : H × H => h x p.1 ≠ h x p.2
    have hpart : eqPairs.card + nePairs.card = n ^ 2 := by
      rw [card_filter_add_not, Finset.card_univ, Fintype.card_prod, sq]
    have hne_le : nePairs.card ≤ 2 * D := by
      let B₁ : Finset (H × H) :=
        Finset.univ.filter fun p : H × H => f ((x * p.1) * p.2) ≠ f (x * p.1) * f p.2
      let B₂ : Finset (H × H) :=
        Finset.univ.filter fun p : H × H => f (p.1 * p.2) ≠ f p.1 * f p.2
      have hB₁ : B₁.card = D := by
        refine Finset.card_bij (fun p _ => (x * p.1, p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [B₁, mem_filter, mem_univ, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ hEq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          exact Prod.ext (mul_left_cancel h1) h2
        · intro q hq
          refine ⟨(x⁻¹ * q.1, q.2), ?_, by simp⟩
          simp only [B₁, mem_filter, mem_univ, true_and, mul_inv_cancel_left] at hq ⊢
          exact hq
      have hB₂ : B₂.card = D := rfl
      have hbij_ne : nePairs.card ≤ (B₁ ∪ B₂).card := by
        refine Finset.card_le_card_of_injOn (fun p : H × H => (p.1, p.1⁻¹ * p.2)) ?_ ?_
        · intro p hp
          simp only [nePairs, mem_coe, mem_filter, mem_univ, true_and] at hp
          simp only [mem_coe, mem_union, B₁, B₂, mem_filter, mem_univ, true_and]
          by_contra hboth
          push Not at hboth
          obtain ⟨h1, h2⟩ := hboth
          apply hp
          have h1' : f (x * p.2) = f (x * p.1) * f (p.1⁻¹ * p.2) := by
            simpa only [mul_assoc, mul_inv_cancel_left] using h1
          have h2' : f p.2 = f p.1 * f (p.1⁻¹ * p.2) := by
            simpa only [mul_inv_cancel_left] using h2
          simp only [h, h1', h2', mul_inv_rev, mul_assoc, mul_inv_cancel_left]
        · intro p₁ _ p₂ _ hEq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          rw [h1] at h2
          exact Prod.ext h1 (mul_left_cancel h2)
      have hu := Finset.card_union_le B₁ B₂
      omega
    have heq_sum : eqPairs.card = ∑ z : G, (cnt x z) ^ 2 := by
      have h1 : eqPairs.card =
          ∑ z : G, ((Finset.univ.filter fun y : H => h x y = z) ×ˢ
            (Finset.univ.filter fun y : H => h x y = z)).card := by
        have hpart_eq : eqPairs = Finset.univ.biUnion fun z : G =>
            (Finset.univ.filter fun y : H => h x y = z) ×ˢ
            (Finset.univ.filter fun y : H => h x y = z) := by
          ext p
          simp only [eqPairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_product]
          constructor
          · intro hp; exact ⟨h x p.1, rfl, hp.symm⟩
          · rintro ⟨z, h1, h2⟩; exact h1.trans h2.symm
        rw [hpart_eq, Finset.card_biUnion]
        intro z₁ _ z₂ _ hne_z
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
        exact hne_z (h1.symm.trans h2)
      rw [h1]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_product, sq]
    have hsum_cnt : ∑ z : G, cnt x z = n := by
      have hpart_H : (Finset.univ : Finset H) =
          Finset.univ.biUnion fun z : G => Finset.univ.filter fun y : H => h x y = z := by
        ext y; simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset G) : Set G)
          (fun z : G => Finset.univ.filter fun y : H => h x y = z) := by
        intro z₁ _ z₂ _ hne_z
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne_z ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
      calc ∑ z : G, cnt x z
          = (Finset.univ.biUnion fun z : G => Finset.univ.filter fun y : H => h x y = z).card :=
            (Finset.card_biUnion hdisj).symm
        _ = (Finset.univ : Finset H).card := by rw [← hpart_H]
        _ = n := Finset.card_univ
    have heq_le : eqPairs.card ≤ cnt x (gfun x) * n := by
      rw [heq_sum]
      calc ∑ z : G, (cnt x z) ^ 2
          ≤ ∑ z : G, cnt x (gfun x) * cnt x z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [sq]
            exact Nat.mul_le_mul_right _ (hgfun_max x z (Finset.mem_univ z))
        _ = cnt x (gfun x) * ∑ z : G, cnt x z := (Finset.mul_sum _ _ _).symm
        _ = cnt x (gfun x) * n := by rw [hsum_cnt]
    omega
  -- Step 2: Prove gfun is a group homomorphism.
  have hmul : ∀ x₁ x₂ : H, gfun (x₁ * x₂) = gfun x₁ * gfun x₂ := by
    intro x₁ x₂
    let bad₁ : Finset H := Finset.univ.filter fun y : H => h (x₁ * x₂) y ≠ gfun (x₁ * x₂)
    let bad₂ : Finset H := Finset.univ.filter fun y : H => h x₁ (x₂ * y) ≠ gfun x₁
    let bad₃ : Finset H := Finset.univ.filter fun y : H => h x₂ y ≠ gfun x₂
    have hbad_bound : ∀ x : H,
        (Finset.univ.filter fun y : H => h x y ≠ gfun x).card * n ≤ 2 * D := by
      intro x
      have hcomp :
          cnt x (gfun x) + (Finset.univ.filter fun y : H => h x y ≠ gfun x).card = n := by
        rw [card_filter_add_not, Finset.card_univ]
      have hm := hmaj x
      have hmul_comp :
          (cnt x (gfun x) + (Finset.univ.filter fun y : H => h x y ≠ gfun x).card) * n = n ^ 2 := by
        rw [hcomp, sq]
      rw [add_mul] at hmul_comp
      omega
    have hb₁ : bad₁.card * n ≤ 2 * D := hbad_bound (x₁ * x₂)
    have hb₃ : bad₃.card * n ≤ 2 * D := hbad_bound x₂
    have hb₂_eq : bad₂.card = (Finset.univ.filter fun y : H => h x₁ y ≠ gfun x₁).card := by
      refine Finset.card_bij (fun y _ => x₂ * y) ?_ ?_ ?_
      · intro y hy; simpa [bad₂] using hy
      · intro y₁ _ y₂ _ hEq; exact mul_left_cancel hEq
      · intro y hy
        refine ⟨x₂⁻¹ * y, ?_, mul_inv_cancel_left x₂ y⟩
        simpa [bad₂, mul_inv_cancel_left] using hy
    have hb₂ : bad₂.card * n ≤ 2 * D := hb₂_eq ▸ hbad_bound x₁
    have hlt_n : (bad₁ ∪ bad₂ ∪ bad₃).card < n := by
      have hu1 := Finset.card_union_le (bad₁ ∪ bad₂) bad₃
      have hu2 := Finset.card_union_le bad₁ bad₂
      have hsum_mul : (bad₁ ∪ bad₂ ∪ bad₃).card * n ≤ 6 * D := by
        calc (bad₁ ∪ bad₂ ∪ bad₃).card * n
            ≤ (bad₁.card + bad₂.card + bad₃.card) * n := Nat.mul_le_mul_right n (by omega)
          _ = bad₁.card * n + bad₂.card * n + bad₃.card * n := by ring
          _ ≤ 2 * D + 2 * D + 2 * D := by omega
          _ = 6 * D := by ring
      have hlt_sq : (bad₁ ∪ bad₂ ∪ bad₃).card * n < n * n := by
        rw [← sq]; exact lt_of_le_of_lt hsum_mul hD
      exact Nat.lt_of_mul_lt_mul_right hlt_sq
    have hex : ∃ y : H, y ∉ bad₁ ∪ bad₂ ∪ bad₃ := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset H) ⊆ bad₁ ∪ bad₂ ∪ bad₃ := fun y _ => hall y
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨y, hy⟩ := hex
    simp only [mem_union, bad₁, bad₂, bad₃, mem_filter, mem_univ, true_and, not_or, not_not] at hy
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
    rw [← hy1, ← hy2, ← hy3]
    simp only [h, mul_assoc, inv_mul_cancel_left]
  let g : H →* G := MonoidHom.mk' gfun hmul
  refine ⟨g, ?_⟩
  -- Step 3: Bound |{x | g x ≠ f x}|.
  let diffX : Finset H := Finset.univ.filter fun x : H => g x ≠ f x
  have hstep3 : ∀ x ∈ diffX,
      cnt x (gfun x) ≤ (Finset.univ.filter fun y : H => f (x * y) ≠ f x * f y).card := by
    intro x hx
    have hne_x : gfun x ≠ f x := (Finset.mem_filter.mp hx).2
    refine Finset.card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    intro heq
    apply hne_x
    rw [← hy]
    simp only [h, heq, mul_inv_cancel_right]
  have hsum_diff : ∑ x ∈ diffX, cnt x (gfun x) ≤ D := by
    calc ∑ x ∈ diffX, cnt x (gfun x)
        ≤ ∑ x ∈ diffX, (Finset.univ.filter fun y : H => f (x * y) ≠ f x * f y).card :=
          Finset.sum_le_sum hstep3
      _ ≤ ∑ x : H, (Finset.univ.filter fun y : H => f (x * y) ≠ f x * f y).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = D := by
          simp only [D, Finset.card_filter, Fintype.sum_prod_type]
  have hmul_sum : diffX.card * (n ^ 2 - 2 * D) ≤ D * n := by
    have hlb : ∀ x ∈ diffX, n ^ 2 - 2 * D ≤ cnt x (gfun x) * n := fun x _ => by
      have := hmaj x; omega
    calc diffX.card * (n ^ 2 - 2 * D)
        = ∑ _x ∈ diffX, (n ^ 2 - 2 * D) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ diffX, cnt x (gfun x) * n := Finset.sum_le_sum hlb
      _ = (∑ x ∈ diffX, cnt x (gfun x)) * n := (Finset.sum_mul _ _ _).symm
      _ ≤ D * n := Nat.mul_le_mul_right n hsum_diff
  have h4_lt : 4 * diffX.card * (n ^ 2 - 2 * D) < n * (n ^ 2 - 2 * D) := by
    have h1 : 4 * diffX.card * (n ^ 2 - 2 * D) ≤ 4 * (D * n) := by
      have := Nat.mul_le_mul_left 4 hmul_sum
      linarith
    have h2 : 4 * (D * n) < n * (n ^ 2 - 2 * D) := by
      have hsub : 4 * D < n ^ 2 - 2 * D := by omega
      have hmul_n := Nat.mul_lt_mul_of_pos_right hsub hn_pos
      linarith
    exact lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_right h4_lt

/-- Private diamond-free wrapper for an explicit `Group` structure on `G`. -/
private structure WrapG {G : Type*} (g : Group G) where
  val : G

private instance instFintypeWrapG {G : Type*} [Fintype G] (g : Group G) : Fintype (WrapG g) :=
  Fintype.ofEquiv G ⟨WrapG.mk, WrapG.val, fun _ => rfl, fun _ => rfl⟩

private instance instDecidableEqWrapG {G : Type*} [DecidableEq G] (g : Group G) :
    DecidableEq (WrapG g) :=
  fun a b => decidable_of_iff (a.val = b.val)
    ⟨fun h => by cases a; cases b; congr, congrArg WrapG.val⟩

private instance instGroupWrapG {G : Type*} (g : Group G) : Group (WrapG g) :=
  @Equiv.group (WrapG g) G ⟨WrapG.val, WrapG.mk, fun _ => rfl, fun _ => rfl⟩ g

/-- **Stronger `Lemma \ref{TGD}` (`1 / 6`-far)**: Any two non-isomorphic finite groups on the same
carrier `G` have Hamming distance at least `|G|² / 6`. -/
theorem nonIso_groups_sixth_far {G : Type*} [Fintype G] [DecidableEq G]
    (g₁ g₂ : Group G)
    (hnoniso : IsEmpty (@MulEquiv G G g₁.toMul g₂.toMul)) :
    IsFarFromOp g₁.mul g₂.mul (1 / 6 : ℝ) := by
  classical
  rw [isFarFromOp_iff]
  by_contra hlt
  push Not at hlt
  let f : WrapG g₁ → WrapG g₂ := fun x => ⟨x.val⟩
  have hcard1 : Fintype.card (WrapG g₁) = Fintype.card G :=
    Fintype.card_congr ⟨WrapG.val, WrapG.mk, fun _ => rfl, fun _ => rfl⟩
  have hcard2 : Fintype.card (WrapG g₂) = Fintype.card G :=
    Fintype.card_congr ⟨WrapG.val, WrapG.mk, fun _ => rfl, fun _ => rfl⟩
  have hD_eq :
      (Finset.univ.filter fun p : WrapG g₁ × WrapG g₁ =>
        f (p.1 * p.2) ≠ f p.1 * f p.2).card = hammingDist g₁.mul g₂.mul := by
    rw [hammingDist_eq_card_filter]
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      intro hEq; apply hp
      change (⟨g₁.mul p.1.val p.2.val⟩ : WrapG g₂) = ⟨g₂.mul p.1.val p.2.val⟩
      rw [hEq]
    · intro p₁ _ p₂ _ hEq
      rcases p₁ with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases p₂ with ⟨⟨a₂⟩, ⟨b₂⟩⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rfl
    · intro q hq
      refine ⟨(⟨q.1⟩, ⟨q.2⟩), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      intro hEq; apply hq
      exact congrArg WrapG.val hEq
  have h6D : 6 * (Finset.univ.filter fun p : WrapG g₁ × WrapG g₁ =>
      f (p.1 * p.2) ≠ f p.1 * f p.2).card < Fintype.card (WrapG g₁) ^ 2 := by
    have hR : 6 * ((hammingDist g₁.mul g₂.mul : ℕ) : ℝ) < (Fintype.card G : ℝ) ^ 2 := by linarith
    have hN : 6 * hammingDist g₁.mul g₂.mul < Fintype.card G ^ 2 := by exact_mod_cast hR
    rw [hD_eq, hcard1]; exact hN
  obtain ⟨g, hdiff⟩ := exists_hom_of_almost_hom f h6D
  let agree : Finset (WrapG g₁) := Finset.univ.filter fun x => g x = f x
  have hagree_add :
      agree.card + (Finset.univ.filter fun x : WrapG g₁ => g x ≠ f x).card = Fintype.card G := by
    rw [card_filter_add_not, Finset.card_univ, hcard1]
  have hagree_gt : Fintype.card G < 2 * agree.card := by rw [hcard1] at hdiff; omega
  have hrange_ge : agree.card ≤ Fintype.card g.range := by
    have hinj : Set.InjOn (fun x => (⟨g x, ⟨x, rfl⟩⟩ : g.range)) (agree : Set (WrapG g₁)) := by
      intro x hx y hy hEq
      have hgx : g x = f x := (Finset.mem_filter.mp hx).2
      have hgy : g y = f y := (Finset.mem_filter.mp hy).2
      have hval : g x = g y := congrArg Subtype.val hEq
      rw [hgx, hgy] at hval
      cases x; cases y; congr; exact congrArg WrapG.val hval
    have hcard := Finset.card_le_card_of_injOn (fun x => (⟨g x, ⟨x, rfl⟩⟩ : g.range))
      (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ] using hcard
  have hdvd : Fintype.card g.range ∣ Fintype.card G := by
    have h := Subgroup.card_subgroup_dvd_card g.range
    simpa only [Nat.card_eq_fintype_card, hcard2] using h
  have hrange_eq : Fintype.card g.range = Fintype.card G := by
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', mul_zero] at hk
      have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨g₁.one⟩
      omega
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hk.symm
  have hsurj : Function.Surjective g := by
    intro y
    have htop : (g.range : Set (WrapG g₂)) = Set.univ := by
      have hfin : (Finset.univ.filter fun z : WrapG g₂ => z ∈ g.range).card =
          (Finset.univ : Finset (WrapG g₂)).card := by
        rw [Finset.card_univ, hcard2, ← hrange_eq, Fintype.card_subtype]
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq hfin.symm)
      ext z
      simp only [Set.mem_univ, iff_true]
      have hz : z ∈ Finset.univ.filter (fun z : WrapG g₂ => z ∈ g.range) := by
        rw [heq]; exact Finset.mem_univ z
      exact (Finset.mem_filter.mp hz).2
    have hy : y ∈ g.range := by rw [← SetLike.mem_coe, htop]; trivial
    exact hy
  have hbij : Function.Bijective (fun x : G => (g ⟨x⟩).val) := by
    have hbij_g : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by rw [hcard1, hcard2]⟩
    have h1 : Function.Bijective (WrapG.val : WrapG g₂ → G) :=
      ⟨fun a b h => by cases a; cases b; congr, fun y => ⟨⟨y⟩, rfl⟩⟩
    have h2 : Function.Bijective (WrapG.mk : G → WrapG g₁) :=
      ⟨fun a b h => congrArg WrapG.val h, fun y => ⟨y.val, by cases y; rfl⟩⟩
    exact h1.comp (hbij_g.comp h2)
  refine hnoniso.false
    (@MulEquiv.mk G G g₁.toMul g₂.toMul (Equiv.ofBijective (fun x => (g ⟨x⟩).val) hbij)
      fun x y => congrArg WrapG.val (g.map_mul ⟨x⟩ ⟨y⟩))

/-- **Lemma `TGD`** (`main.tex:557-559`): Any two non-isomorphic finite groups on the same carrier
`G` are `1 / 23`-far in Hamming distance. -/
theorem nonIso_groups_far {G : Type*} [Fintype G] [DecidableEq G]
    (g₁ g₂ : Group G)
    (hnoniso : IsEmpty (@MulEquiv G G g₁.toMul g₂.toMul)) :
    IsFarFromOp g₁.mul g₂.mul (1 / 23 : ℝ) := by
  have h6 := nonIso_groups_sixth_far g₁ g₂ hnoniso
  rw [isFarFromOp_iff] at h6 ⊢
  have hsq : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Absorbing-Element Magma `H ⊔ {⋆}` Farness (for PS-Model Refutation) -/

/-- Extend a binary operation `op` on `Fin M` to `Fin (M + 1)` by making the last element `M` an
absorbing element (`x * M = M * x = M * M = M`). -/
def absorbingOp {M : ℕ} (op : Fin M → Fin M → Fin M) (x y : Fin (M + 1)) : Fin (M + 1) :=
  if hx : x.val < M then
    if hy : y.val < M then
      ⟨(op ⟨x.val, hx⟩ ⟨y.val, hy⟩).val, by omega⟩
    else ⟨M, Nat.lt_succ_self M⟩
  else ⟨M, Nat.lt_succ_self M⟩

/-- On elements `< M`, `absorbingOp op` agrees with `op`. -/
theorem absorbingOp_lt {M : ℕ} (op : Fin M → Fin M → Fin M) (x y : Fin M) :
    absorbingOp op ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = ⟨(op x y).val, by omega⟩ := by
  simp only [absorbingOp, x.isLt, y.isLt, ↓reduceDIte]

/-- **Core Counterexample Distance Bound**: If `(Fin M, op)` is ANY finite group with `M ≥ 16`,
then `(Fin (M + 1), absorbingOp op)` is `1 / 7`-far from EVERY group (abelian or non-abelian) on
`Fin (M + 1)`. -/
theorem absorbingOp_far_from_all_groups {M : ℕ} (hM : 16 ≤ M)
    (gH : Group (Fin M)) (gG : Group (Fin (M + 1))) :
    IsFarFromOp (absorbingOp gH.mul) gG.mul (1 / 7 : ℝ) := by
  classical
  rw [isFarFromOp_iff]
  by_contra hlt
  push Not at hlt
  let f : WrapG gH → WrapG gG := fun x => ⟨⟨x.val.val, by omega⟩⟩
  have hcardH : Fintype.card (WrapG gH) = M := by
    rw [Fintype.card_congr ⟨WrapG.val, WrapG.mk, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]
  have hcardG : Fintype.card (WrapG gG) = M + 1 := by
    rw [Fintype.card_congr ⟨WrapG.val, WrapG.mk, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]
  let D_H : ℕ :=
    (Finset.univ.filter fun p : WrapG gH × WrapG gH => f (p.1 * p.2) ≠ f p.1 * f p.2).card
  have hDH_le : D_H ≤ hammingDist (absorbingOp gH.mul) gG.mul := by
    rw [hammingDist_eq_card_filter]
    refine Finset.card_le_card_of_injOn
      (fun p : WrapG gH × WrapG gH =>
        ((⟨p.1.val.val, by omega⟩ : Fin (M + 1)), ⟨p.2.val.val, by omega⟩)) ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
      rw [absorbingOp_lt]
      intro hEq; apply hp
      change (⟨⟨(gH.mul p.1.val p.2.val).val, by omega⟩⟩ : WrapG gG) =
        ⟨gG.mul ⟨p.1.val.val, by omega⟩ ⟨p.2.val.val, by omega⟩⟩
      rw [hEq]
    · intro p₁ _ p₂ _ hEq
      rcases p₁ with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases p₂ with ⟨⟨a₂⟩, ⟨b₂⟩⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      have hv1 : a₁ = a₂ := Fin.ext (by simpa using congrArg Fin.val h1)
      have hv2 : b₁ = b₂ := Fin.ext (by simpa using congrArg Fin.val h2)
      subst hv1; subst hv2; rfl
  have h6DH : 6 * D_H < Fintype.card (WrapG gH) ^ 2 := by
    rw [hcardH]
    have h7 : (hammingDist (absorbingOp gH.mul) gG.mul : ℝ) <
        (1 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 := by
      simpa only [Fintype.card_fin] using hlt
    have h7_nat : 7 * hammingDist (absorbingOp gH.mul) gG.mul < (M + 1) ^ 2 := by
      have : 7 * ((hammingDist (absorbingOp gH.mul) gG.mul : ℕ) : ℝ) <
          ((M + 1 : ℕ) : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    have h67 : 6 * (M + 1) ^ 2 ≤ 7 * M ^ 2 := by nlinarith
    have hle1 : 7 * (6 * D_H) ≤ 6 * (7 * hammingDist (absorbingOp gH.mul) gG.mul) := by omega
    nlinarith
  obtain ⟨g, hdiff⟩ := exists_hom_of_almost_hom f h6DH
  let agree : Finset (WrapG gH) := Finset.univ.filter fun x => g x = f x
  have hagree_add :
      agree.card + (Finset.univ.filter fun x : WrapG gH => g x ≠ f x).card = M := by
    rw [card_filter_add_not, Finset.card_univ, hcardH]
  have hagree_gt1 : 1 < agree.card := by rw [hcardH] at hdiff; omega
  have hrange_gt1 : 1 < Fintype.card g.range := by
    have hinj : Set.InjOn (fun x : WrapG gH => (⟨g x, ⟨x, rfl⟩⟩ : g.range))
        (agree : Set (WrapG gH)) := by
      intro x hx y hy hEq
      have hgx : g x = f x := (Finset.mem_filter.mp hx).2
      have hgy : g y = f y := (Finset.mem_filter.mp hy).2
      have hval : g x = g y := congrArg Subtype.val hEq
      rw [hgx, hgy] at hval
      have hv : x.val = y.val := Fin.ext (by simpa [f] using congrArg (fun z => z.val.val) hval)
      cases x; cases y; simp only at hv; subst hv; rfl
    have hcard := Finset.card_le_card_of_injOn
      (fun x : WrapG gH => (⟨g x, ⟨x, rfl⟩⟩ : g.range)) (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ] at hcard
    omega
  set r : ℕ := Fintype.card g.range with hr_def
  have hdvd_G : r ∣ M + 1 := by
    have h := Subgroup.card_subgroup_dvd_card g.range
    simpa only [Nat.card_eq_fintype_card, hcardG, ← hr_def] using h
  have hdvd_H : r ∣ M := by
    have h2 : Fintype.card (WrapG gH ⧸ g.ker) = r :=
      Fintype.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
    have h3 : Fintype.card g.ker * Fintype.card (WrapG gH ⧸ g.ker) = M := by
      have := Subgroup.card_mul_index g.ker
      simpa only [Nat.card_eq_fintype_card, Subgroup.index_eq_card, hcardH] using this
    exact ⟨Fintype.card g.ker, by rw [← h2, mul_comm]; exact h3.symm⟩
  have hcop : Nat.Coprime M (M + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
  have hdvd_gcd : r ∣ M.gcd (M + 1) := Nat.dvd_gcd hdvd_H hdvd_G
  rw [hcop.gcd_eq_one] at hdvd_gcd
  have heq1 := Nat.eq_one_of_dvd_one hdvd_gcd
  omega

/-- Corollary: `(Fin (M + 1), absorbingOp op)` is `1 / 7`-far from any abelian class `𝒞`. -/
theorem absorbingOp_far_from_class {M : ℕ} (hM : 16 ≤ M)
    (gH : Group (Fin M)) (𝒞 : AbelianClass) :
    IsFarFromClass 𝒞 (absorbingOp gH.mul) (1 / 7 : ℝ) := by
  rw [isFarFromClass_iff]
  intro op' hop'
  obtain ⟨gG, hmul, _⟩ := inClass_iff.mp hop'
  have hfar := absorbingOp_far_from_all_groups hM gH gG.toGroup
  have heq : gG.toGroup.mul = op' := by funext x y; exact hmul x y
  rwa [heq] at hfar

end Papers.arxiv_2606_23162
