module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2611_20987.GreenOP

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# $\mathcal{D}$-Classes, Rank-Sum Formula, and Maximal Subgroups of $\mathrm{OP}_n$

Formalization of the second half of Section 3 (`lines 615–690`) of P. M. Catarino and
P. M. Higgins, *The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenD_iff_card_range_eq`:
  characterization of $\mathcal{D}$-classes on $\mathrm{OP}_n$ by image cardinality.
- `Papers.arxiv_2611_20987.natCard_greenDClass_of_two_le`,
  `Papers.arxiv_2611_20987.natCard_greenDClass_of_card_eq_one`,
  `Papers.arxiv_2611_20987.natCard_orientationPreservingMonoid_eq_sum`,
  `Papers.arxiv_2611_20987.sum_mul_choose_sq`,
  `Papers.arxiv_2611_20987.sum_rank_formula_eq_natCard_orientationPreservingMonoid`: sizes of
  $\mathcal{D}$-classes, the rank-sum formula for $|\mathrm{OP}_n|$, and Vandermonde recovery of
  the closed form $n \binom{2n-1}{n-1} - n(n-1)$.
- `Papers.arxiv_2611_20987.exists_generator_greenHClass_of_isIdempotentElem`,
  `Papers.arxiv_2611_20987.natCard_greenHClass_of_isIdempotentElem`,
  `Papers.arxiv_2611_20987.isCyclic_maximalSubgroup_orientationPreservingMonoid`,
  `Papers.arxiv_2611_20987.natCard_maximalSubgroup_orientationPreservingMonoid`,
  `Papers.arxiv_2611_20987.isCyclic_of_injective_mulHom_orientationPreservingMonoid`,
  `Papers.arxiv_2611_20987.exists_generator_of_isSubgroupSet_orientationPreservingMonoid`:
  cyclicity and orders of idempotent $\mathcal{H}$-classes, maximal subgroups, and all subgroups of
  $\mathrm{OP}_n$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 3 (`lines 615–626`, `\label{prop:3.4}`):
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_greenD_iff_card_range_eq`.
  - Section 3 (`lines 628–655`, $|D_t|$ and rank-sum derivation of $|\mathrm{OP}_n|$):
    `Papers.arxiv_2611_20987.natCard_greenDClass_of_two_le`,
    `Papers.arxiv_2611_20987.natCard_greenDClass_of_card_eq_one`,
    `Papers.arxiv_2611_20987.natCard_orientationPreservingMonoid_eq_sum`,
    `Papers.arxiv_2611_20987.sum_mul_choose_sq`,
    `Papers.arxiv_2611_20987.sum_rank_formula_eq_natCard_orientationPreservingMonoid`.
  - Section 3 (`lines 657–685`, `\label{lem:3.5}`):
    `Papers.arxiv_2611_20987.exists_generator_greenHClass_of_isIdempotentElem`,
    `Papers.arxiv_2611_20987.natCard_greenHClass_of_isIdempotentElem`.
  - Section 3 (`lines 687–690`, `\label{cor:3.6}`):
    `Papers.arxiv_2611_20987.isCyclic_maximalSubgroup_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.natCard_maximalSubgroup_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.isCyclic_of_injective_mulHom_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.exists_generator_of_isSubgroupSet_orientationPreservingMonoid`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

open Semigroup hiding IsRegular

section DClassesAndCardinality

private lemma card_image_eq_of_ker_eq {n : ℕ} (f g : Fin n → Fin n)
    (hker : Setoid.ker f = Setoid.ker g) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  refine Finset.card_bij
    (fun y hy ↦ g (Classical.choose (Finset.mem_image.mp hy)))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun y₁ hy₁ y₂ hy₂ hEq ↦ by
      have hx₁ := (Classical.choose_spec (Finset.mem_image.mp hy₁)).2
      have hx₂ := (Classical.choose_spec (Finset.mem_image.mp hy₂)).2
      have hker_g : Setoid.ker g (Classical.choose (Finset.mem_image.mp hy₁))
          (Classical.choose (Finset.mem_image.mp hy₂)) := hEq
      rw [← hker] at hker_g
      exact hx₁.symm.trans (hker_g.trans hx₂))
    (fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      have hfx : f x ∈ Finset.univ.image f := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      refine ⟨f x, hfx, ?_⟩
      have hker_f : Setoid.ker f (Classical.choose (Finset.mem_image.mp hfx)) x :=
        (Classical.choose_spec (Finset.mem_image.mp hfx)).2
      rw [hker] at hker_f
      exact hker_f)

private lemma finite_orientationPreservingMonoid (n : ℕ) :
    Finite (orientationPreservingMonoid n) :=
  Finite.of_injective (fun α (x : Fin n) ↦ α.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

private lemma eq_of_card_image_le_one {n : ℕ} (f : Fin n → Fin n)
    (hf : (Finset.univ.image f).card ≤ 1) (x y : Fin n) : f x = f y :=
  Finset.card_le_one.mp hf _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
    _ (Finset.mem_image_of_mem f (Finset.mem_univ y))

/-- In $\mathrm{OP}_n$, $\alpha \mathrel{\mathcal{D}} \beta$ holds iff
$|\mathrm{im}(\alpha)| = |\mathrm{im}(\beta)|$. -/
theorem orientationPreservingMonoid_greenD_iff_card_range_eq {n : ℕ}
    {α β : orientationPreservingMonoid n} :
    GreenD α β ↔ (Finset.univ.image α.1.unop).card = (Finset.univ.image β.1.unop).card := by
  constructor
  · rintro ⟨γ, hL, hR⟩
    have hrange : Set.range α.1.unop = Set.range γ.1.unop :=
      orientationPreservingMonoid_greenL_iff_range_eq.mp hL
    have himg : Finset.univ.image α.1.unop = Finset.univ.image γ.1.unop := by
      change Finset.univ.image (fun x ↦ α.1.unop x) = Finset.univ.image (fun x ↦ γ.1.unop x)
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.image_univ]
      exact hrange
    rw [himg]
    exact card_image_eq_of_ker_eq γ.1.unop β.1.unop
      (orientationPreservingMonoid_greenR_iff_ker_eq.mp hR)
  · intro hcard
    set t := (Finset.univ.image α.1.unop).card
    rcases Nat.lt_trichotomy t 1 with ht0 | ht1 | ht2
    · have ht0' : t = 0 := by omega
      have hn0 : n = 0 := by
        by_contra hn
        have : NeZero n := ⟨hn⟩
        have hpos : 0 < t := Finset.card_pos.mpr ⟨α.1.unop 0,
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
        omega
      subst hn0
      rw [show α = β from Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ x.elim0))]
    · have hsub_α : (Finset.univ.image α.1.unop).card ≤ 1 := ht1.le
      have hsub_β : (Finset.univ.image β.1.unop).card ≤ 1 := hcard ▸ hsub_α
      have hR : GreenR α β := by
        rw [orientationPreservingMonoid_greenR_iff_ker_eq]
        ext x y
        change α.1.unop x = α.1.unop y ↔ β.1.unop x = β.1.unop y
        simp only [eq_of_card_image_le_one α.1.unop hsub_α x y,
          eq_of_card_image_le_one β.1.unop hsub_β x y]
      exact ⟨α, GreenL.refl α, hR⟩
    · have ht : 2 ≤ t := ht2
      have : NeZero t := ⟨by omega⟩
      let K : {K : Finset (Fin n) // K.card = t} :=
        ⟨kernelInitialPoints β.1,
          (card_kernelInitialPoints_eq (hcard.symm.trans_ge ht)).trans hcard.symm⟩
      let R : {R : Finset (Fin n) // R.card = t} := ⟨Finset.univ.image α.1.unop, rfl⟩
      let Rβ : {R : Finset (Fin n) // R.card = t} := ⟨Finset.univ.image β.1.unop, hcard.symm⟩
      let γ := rankTripleToOP K R 0
      refine ⟨γ, ?_, ?_⟩
      · rw [orientationPreservingMonoid_greenL_iff_range_eq]
        change (Set.range fun x ↦ α.1.unop x) = Set.range γ.1.unop
        rw [range_rankTripleToOP, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
      · rw [orientationPreservingMonoid_greenR_iff_ker_eq]
        obtain ⟨i, hi⟩ := rankTripleToOP_of_alpha ht ⟨β, hcard.symm⟩
        have hker_β : Setoid.ker β.1.unop = Setoid.ker (rankTripleToOP K Rβ i).1.unop :=
          congrArg (fun δ : orientationPreservingMonoid n ↦ Setoid.ker δ.1.unop) hi.symm
        rw [hker_β]
        ext x y
        change γ.1.unop x = γ.1.unop y ↔
          (rankTripleToOP K Rβ i).1.unop x = (rankTripleToOP K Rβ i).1.unop y
        rw [rankTripleToOP_apply, rankTripleToOP_apply, rankTripleToOP_apply,
          rankTripleToOP_apply]
        have hinj1 : Function.Injective (fun m : Fin t ↦ R.1.orderEmbOfFin R.2 (m - 0)) :=
          (R.1.orderEmbOfFin R.2).injective.comp sub_left_injective
        have hinj2 : Function.Injective (fun m : Fin t ↦ Rβ.1.orderEmbOfFin Rβ.2 (m - i)) :=
          (Rβ.1.orderEmbOfFin Rβ.2).injective.comp sub_left_injective
        rw [hinj1.eq_iff, hinj2.eq_iff]

private lemma natCard_subtype_finset_card_eq (n t : ℕ) :
    Nat.card {K : Finset (Fin n) // K.card = t} = Nat.choose n t := by
  have e : {K : Finset (Fin n) // K.card = t} ≃
      (Finset.powersetCard t (Finset.univ : Finset (Fin n))) :=
    { toFun := fun K ↦ ⟨K.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, K.2⟩⟩
      invFun := fun K ↦ ⟨K.1, (Finset.mem_powersetCard.mp K.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Size of a $\mathcal{D}$-class of rank $t \ge 2$ in $\mathrm{OP}_n$:
$|D_\alpha| = t \binom{n}{t}^2$. -/
theorem natCard_greenDClass_of_two_le {n t : ℕ} {α : orientationPreservingMonoid n}
    (ht : 2 ≤ t) (hα : (Finset.univ.image α.1.unop).card = t) :
    Nat.card (greenDClass α) = t * (Nat.choose n t) ^ 2 := by
  have e₁ : greenDClass α ≃
      {β : orientationPreservingMonoid n // (Finset.univ.image β.1.unop).card = t} :=
    { toFun := fun β ↦
        ⟨β.1, (orientationPreservingMonoid_greenD_iff_card_range_eq.mp β.2).trans hα⟩
      invFun := fun β ↦ ⟨β.1, orientationPreservingMonoid_greenD_iff_card_range_eq.mpr
        (β.2.trans hα.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e₁, ← Nat.card_congr (rankTriplesEquivOP ht), Nat.card_prod, Nat.card_prod,
    natCard_subtype_finset_card_eq, Nat.card_fin]
  ring

/-- Size of the rank-$1$ $\mathcal{D}$-class in $\mathrm{OP}_n$ ($n \ge 1$): $|D_1| = n$. -/
theorem natCard_greenDClass_of_card_eq_one {n : ℕ} (hn : 1 ≤ n)
    {α : orientationPreservingMonoid n} (hα : (Finset.univ.image α.1.unop).card = 1) :
    Nat.card (greenDClass α) = n := by
  have : NeZero n := ⟨by omega⟩
  have e : greenDClass α ≃ Fin n :=
    { toFun := fun β ↦ β.1.1.unop 0
      invFun := fun c ↦ ⟨⟨MulOpposite.op fun _ ↦ c, IsCyclicSeq.const c⟩, by
        rw [mem_greenDClass_iff, orientationPreservingMonoid_greenD_iff_card_range_eq, hα]
        have himg : Finset.univ.image (fun _ : Fin n ↦ c) = {c} := by
          ext y; simp [Finset.mem_image, eq_comm]
        change (Finset.univ.image (fun _ : Fin n ↦ c)).card = 1
        rw [himg, Finset.card_singleton]⟩
      left_inv := fun β ↦ by
        have hβ1 : (Finset.univ.image β.1.1.unop).card = 1 :=
          (orientationPreservingMonoid_greenD_iff_card_range_eq.mp β.2).trans hα
        apply Subtype.ext; apply Subtype.ext; apply MulOpposite.unop_injective
        exact funext fun x ↦ (eq_of_card_image_le_one β.1.1.unop hβ1.le x 0).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Rank-sum formula for $|\mathrm{OP}_n|$ ($n \ge 1$):
$|\mathrm{OP}_n| = n + \sum_{t=2}^n t \binom{n}{t}^2$. -/
theorem natCard_orientationPreservingMonoid_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (orientationPreservingMonoid n) =
      n + ∑ t ∈ Finset.Icc 2 n, t * (Nat.choose n t) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (orientationPreservingMonoid n) := finite_orientationPreservingMonoid n
  have e : orientationPreservingMonoid n ≃
      Σ t : Finset.Icc 1 n, {α : orientationPreservingMonoid n //
        (Finset.univ.image (fun x ↦ α.1.unop x)).card = t.1} :=
    { toFun := fun α ↦ ⟨⟨(Finset.univ.image (fun x ↦ α.1.unop x)).card,
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
          ⟨α.1.unop 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩⟩, ⟨α, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma,
    Finset.sum_coe_sort (Finset.Icc 1 n) (fun t ↦
      Nat.card {α : orientationPreservingMonoid n //
        (Finset.univ.image (fun x ↦ α.1.unop x)).card = t})]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · let α₀ : orientationPreservingMonoid n :=
      ⟨MulOpposite.op fun _ ↦ 0, IsCyclicSeq.const 0⟩
    have hα₀ : (Finset.univ.image α₀.1.unop).card = 1 := by
      have himg : Finset.univ.image (fun _ : Fin n ↦ (0 : Fin n)) = {0} := by
        ext y; simp [Finset.mem_image, eq_comm]
      change (Finset.univ.image (fun _ : Fin n ↦ (0 : Fin n))).card = 1
      rw [himg, Finset.card_singleton]
    have e₁ : {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 1} ≃
        greenDClass α₀ :=
      { toFun := fun α ↦ ⟨α.1, orientationPreservingMonoid_greenD_iff_card_range_eq.mpr
          (α.2.trans hα₀.symm)⟩
        invFun := fun α ↦
          ⟨α.1, (orientationPreservingMonoid_greenD_iff_card_range_eq.mp α.2).trans hα₀⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e₁, natCard_greenDClass_of_card_eq_one hn hα₀]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [← Nat.card_congr (rankTriplesEquivOP ht2), Nat.card_prod, Nat.card_prod,
      natCard_subtype_finset_card_eq, Nat.card_fin]
    ring

/-- Vandermonde summation identity:
$\sum_{t=1}^n t \binom{n}{t}^2 = n \binom{2n-1}{n-1}$ for $n \ge 1$. -/
theorem sum_mul_choose_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.Icc 1 n, t * (Nat.choose n t) ^ 2 = n * Nat.choose (2 * n - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
      ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t - 1, by omega, by omega⟩,
      fun ⟨k, hk, hkt⟩ ↦ by subst hkt; simp only [Nat.succ_eq_add_one]; omega⟩
  rw [hIcc, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (k + 1) * (Nat.choose (m + 1) (k + 1)) ^ 2 =
        (m + 1) * (Nat.choose m k * Nat.choose (m + 1) (m - k)) := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have h2 : Nat.choose (m + 1) (k + 1) = Nat.choose (m + 1) (m - k) := by
      have hsub : m + 1 - (m - k) = k + 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega : m - k ≤ m + 1)]
    calc (k + 1) * (Nat.choose (m + 1) (k + 1)) ^ 2
        = ((k + 1) * Nat.choose (m + 1) (k + 1)) * Nat.choose (m + 1) (k + 1) := by ring
      _ = ((m + 1) * Nat.choose m k) * Nat.choose (m + 1) (m - k) := by rw [h1, h2]
      _ = (m + 1) * (Nat.choose m k * Nat.choose (m + 1) (m - k)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvan : ∑ i ∈ Finset.range (m + 1), Nat.choose m i * Nat.choose (m + 1) (m - i) =
      Nat.choose (m + (m + 1)) m := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hvan]
  have hchoose : Nat.choose (m + (m + 1)) m = Nat.choose (2 * (m + 1) - 1) ((m + 1) - 1) := by
    congr 1; omega
  rw [hchoose]

/-- Recovery of the closed form $|\mathrm{OP}_n| = n \binom{2n - 1}{n - 1} - n(n - 1)$
from the $\mathcal{D}$-class rank-sum formula for $n \ge 1$. -/
theorem sum_rank_formula_eq_natCard_orientationPreservingMonoid {n : ℕ} (hn : 1 ≤ n) :
    n + ∑ t ∈ Finset.Icc 2 n, t * (Nat.choose n t) ^ 2 =
      n * Nat.choose (2 * n - 1) (n - 1) - n * (n - 1) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum := sum_mul_choose_sq hn
  rw [hsplit, Finset.sum_insert (by simp), one_mul, Nat.choose_one_right] at hsum
  have hnn : n * (n - 1) = n ^ 2 - n := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
  have hn_le_sq : n ≤ n ^ 2 := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := (sq n).symm
  omega

end DClassesAndCardinality

section MaximalSubgroupsAndIdempotents

private lemma rankTripleToOP_mul_of_isIdempotentElem {n t : ℕ} (ht : 2 ≤ t)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (j m : Fin t) :
    rankTripleToOP K R j * rankTripleToOP K R m =
      rankTripleToOP K R (j + m - i) := by
  have : NeZero t := ⟨by omega⟩
  have hfix : ∀ k : Fin t, rankIndex K (R.1.orderEmbOfFin R.2 k) = k + i := fun k ↦ by
    have hid : ((rankTripleToOP K R i * rankTripleToOP K R i).1.unop)
        (K.1.orderEmbOfFin K.2 (k + i)) =
        (rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 (k + i)) := by
      rw [he]
    change (rankTripleToOP K R i).1.unop
        ((rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 (k + i))) =
        (rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 (k + i)) at hid
    rw [rankTripleToOP_apply_orderEmb, add_sub_cancel_right, rankTripleToOP_apply] at hid
    have hsub := (R.1.orderEmbOfFin R.2).injective hid
    simpa using congrArg (· + i) hsub
  apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
  change (rankTripleToOP K R m).1.unop ((rankTripleToOP K R j).1.unop x) =
    (rankTripleToOP K R (j + m - i)).1.unop x
  rw [rankTripleToOP_apply, rankTripleToOP_apply, hfix, rankTripleToOP_apply]
  congr 1; abel

/-- Every idempotent $\mathcal{H}$-class $H_\alpha$ ($\alpha \in E(\mathrm{OP}_n)$, $n \ge 1$)
is cyclic as a subgroup, generated by some $\beta \in H_\alpha$, and
$|H_\alpha| = |\mathrm{im}(\alpha)|$. -/
theorem exists_generator_greenHClass_of_isIdempotentElem {n : ℕ} [NeZero n]
    {α : orientationPreservingMonoid n} (hα : IsIdempotentElem α) :
    ∃ β ∈ greenHClass α,
      (∀ γ ∈ greenHClass α, ∃ p : ℕ, 1 ≤ p ∧ β ^ p = γ) ∧
      Nat.card (greenHClass α) = (Finset.univ.image α.1.unop).card := by
  set t := (Finset.univ.image α.1.unop).card
  have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨α.1.unop 0,
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_gt1
  · have hH_eq : greenHClass α = {α} := by
      ext γ
      rw [mem_greenHClass_iff, orientationPreservingMonoid_greenH_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hR, -⟩
        apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
        have hxR : γ.1.unop x ∈ Set.range α.1.unop := hR ▸ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hxR
        exact hy.symm.trans (eq_of_card_image_le_one α.1.unop ht_eq1.symm.le y x)
      · rintro rfl; exact ⟨rfl, rfl⟩
    refine ⟨α, mem_greenHClass_self α, fun γ hγ ↦ ?_,
      by rw [hH_eq, Nat.card_unique, ht_eq1]⟩
    rw [hH_eq, Set.mem_singleton_iff] at hγ
    exact ⟨1, le_rfl, by rw [pow_one, hγ]⟩
  · have ht2 : 2 ≤ t := ht_gt1
    have : NeZero t := ⟨by omega⟩
    obtain ⟨⟨K, R, i⟩, hα_eq⟩ := (rankTriplesEquivOP ht2).surjective ⟨α, rfl⟩
    have hα_val : rankTripleToOP K R i = α :=
      congrArg (Subtype.val :
        {δ : orientationPreservingMonoid n // (Finset.univ.image δ.1.unop).card = t} →
          orientationPreservingMonoid n) hα_eq
    have he : IsIdempotentElem (rankTripleToOP K R i) := hα_val ▸ hα
    let β : orientationPreservingMonoid n := rankTripleToOP K R (i - 1)
    have hpow : ∀ p : ℕ, 1 ≤ p → β ^ p = rankTripleToOP K R (i - Fin.ofNat t p) := by
      intro p hp
      induction p, hp using Nat.le_induction with
      | base =>
        have h1 : Fin.ofNat t 1 = 1 := by
          ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : 1 < t)]
        rw [h1]; rfl
      | succ k hk ih =>
        have hadd : Fin.ofNat t (k + 1) = Fin.ofNat t k + 1 := by
          ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t)]
        rw [pow_succ', ih, rankTripleToOP_mul_of_isIdempotentElem ht2 K R i he, hadd]
        congr 1; abel
    have hH_eq : greenHClass α = Set.range (rankTripleToOP K R) := by
      rw [← hα_val, greenHClass_rankTripleToOP ht2 K R i]
    refine ⟨β, hH_eq ▸ ⟨i - 1, rfl⟩, ?_, natCard_greenHClass_of_two_le ht2⟩
    intro γ hγ
    rw [hH_eq] at hγ
    obtain ⟨j, rfl⟩ := hγ
    let p : ℕ := if i = j then t else (i - j).1
    have hp1 : 1 ≤ p := by
      dsimp only [p]
      split_ifs with hij
      · omega
      · exact Nat.pos_of_ne_zero fun h ↦ (sub_ne_zero.mpr hij) (Fin.ext h)
    refine ⟨p, hp1, ?_⟩
    rw [hpow p hp1]
    congr 1
    dsimp only [p]
    split_ifs with hij
    · subst hij
      have h0 : Fin.ofNat t t = 0 := by ext; simp [Fin.ofNat]
      rw [h0, sub_zero]
    · have hself : Fin.ofNat t (i - j).1 = i - j := by
        ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (i - j).isLt]
      rw [hself, sub_sub_cancel]

/-- Order of idempotent $\mathcal{H}$-classes in $\mathrm{OP}_n$ ($n \ge 1$): for every
$\alpha \in E(\mathrm{OP}_n)$, $|H_\alpha| = |\mathrm{im}(\alpha)|$. -/
theorem natCard_greenHClass_of_isIdempotentElem {n : ℕ} [NeZero n]
    {α : orientationPreservingMonoid n} (hα : IsIdempotentElem α) :
    Nat.card (greenHClass α) = (Finset.univ.image α.1.unop).card :=
  (exists_generator_greenHClass_of_isIdempotentElem hα).choose_spec.2.2

/-- Every maximal subgroup `IdempotentPoset.MaximalSubgroup e` of $\mathrm{OP}_n$ is cyclic. -/
theorem isCyclic_maximalSubgroup_orientationPreservingMonoid {n : ℕ}
    (e : IdempotentPoset (orientationPreservingMonoid n)) :
    IsCyclic (IdempotentPoset.MaximalSubgroup e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (IdempotentPoset.MaximalSubgroup e) :=
      ⟨fun x y ↦ IdempotentPoset.MaximalSubgroup.ext
        (Subtype.ext (MulOpposite.unop_injective (funext fun u ↦ u.elim0)))⟩
    exact isCyclic_of_subsingleton
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨β, hβH, hgen, -⟩ :=
      exists_generator_greenHClass_of_isIdempotentElem e.isIdempotent
    have hpow_val : ∀ m : ℕ, 1 ≤ m →
        ((⟨β, hβH⟩ : IdempotentPoset.MaximalSubgroup e) ^ m).val = β ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [pow_succ', pow_succ', IdempotentPoset.MaximalSubgroup.val_mul, ih]
    refine ⟨⟨⟨β, hβH⟩, fun y ↦ ?_⟩⟩
    obtain ⟨p, hp1, hp⟩ := hgen y.val y.mem
    refine ⟨(p : ℤ), ?_⟩
    change (⟨β, hβH⟩ : IdempotentPoset.MaximalSubgroup e) ^ (p : ℤ) = y
    rw [zpow_natCast]
    exact IdempotentPoset.MaximalSubgroup.ext ((hpow_val p hp1).trans hp)

/-- For $n \ge 1$, the maximal subgroup `IdempotentPoset.MaximalSubgroup e` at an idempotent $e$
of rank $t$ has order $t$. -/
theorem natCard_maximalSubgroup_orientationPreservingMonoid {n : ℕ} [NeZero n]
    (e : IdempotentPoset (orientationPreservingMonoid n)) :
    Nat.card (IdempotentPoset.MaximalSubgroup e) = (Finset.univ.image e.val.1.unop).card := by
  have eqv : IdempotentPoset.MaximalSubgroup e ≃ greenHClass e.val :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv]
  exact natCard_greenHClass_of_isIdempotentElem e.isIdempotent

/-- Every subgroup of $\mathrm{OP}_n$ (represented as a group embedding into $\mathrm{OP}_n$) is
cyclic. -/
theorem isCyclic_of_injective_mulHom_orientationPreservingMonoid {n : ℕ}
    {G : Type*} [Group G] (φ : G →ₙ* orientationPreservingMonoid n)
    (hφ : Function.Injective φ) : IsCyclic G := by
  have he : IsIdempotentElem (φ 1) := by
    change φ 1 * φ 1 = φ 1; rw [← map_mul, mul_one]
  let e : IdempotentPoset (orientationPreservingMonoid n) := ⟨φ 1, he⟩
  have hsub : Set.range φ ⊆ greenHClass e.val := range_subset_greenHClass_map_one φ
  let ψ : G →* IdempotentPoset.MaximalSubgroup e :=
    { toFun := fun g ↦ ⟨φ g, hsub ⟨g, rfl⟩⟩
      map_one' := IdempotentPoset.MaximalSubgroup.ext rfl
      map_mul' := fun x y ↦ IdempotentPoset.MaximalSubgroup.ext (map_mul φ x y) }
  have hψ : Function.Injective ψ := fun x y hxy ↦
    hφ (congrArg IdempotentPoset.MaximalSubgroup.val hxy)
  have : IsCyclic (IdempotentPoset.MaximalSubgroup e) :=
    isCyclic_maximalSubgroup_orientationPreservingMonoid e
  exact isCyclic_of_injective ψ hψ

private lemma subgroup_cyclic_helper {n : ℕ}
    (ePoset : IdempotentPoset (orientationPreservingMonoid n))
    (H : Subgroup (IdempotentPoset.MaximalSubgroup ePoset)) :
    ∃ x : H, ∀ y : H, ∃ p : ℕ, 1 ≤ p ∧ x.1.val ^ p = y.1.val := by
  have : IsCyclic (IdempotentPoset.MaximalSubgroup ePoset) :=
    isCyclic_maximalSubgroup_orientationPreservingMonoid ePoset
  obtain ⟨β, hgen⟩ := IsCyclic.exists_generator (α := H)
  have : Finite (orientationPreservingMonoid n) := finite_orientationPreservingMonoid n
  have : Finite (IdempotentPoset.MaximalSubgroup ePoset) :=
    Finite.of_injective (fun x ↦ x.val) (fun _ _ h ↦ IdempotentPoset.MaximalSubgroup.ext h)
  have : Finite H := Subtype.finite
  refine ⟨β, fun γ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen γ
  have hord : 0 < orderOf β := orderOf_pos β
  let q : ℕ := (k % (orderOf β : ℤ)).toNat
  let p : ℕ := if q = 0 then orderOf β else q
  have hp1 : 1 ≤ p := by dsimp only [p]; split_ifs; exacts [hord, by omega]
  refine ⟨p, hp1, ?_⟩
  have hz : β ^ (p : ℤ) = γ := by
    rw [← hk]
    refine zpow_eq_zpow_iff_modEq.mpr ?_
    have hnonneg : 0 ≤ k % (orderOf β : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord.ne')
    dsimp only [p]
    split_ifs with hq
    · rw [Int.ModEq, Int.emod_self, show k % (orderOf β : ℤ) = 0 by omega]
    · rw [Int.ModEq, show (q : ℤ) = k % (orderOf β : ℤ) by omega, Int.emod_emod]
  rw [zpow_natCast] at hz
  have hz' := congrArg (fun x : H ↦ x.1.val) hz
  have hpow_val : ∀ m : ℕ, 1 ≤ m → (β ^ m).1.val = β.1.val ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih => rw [pow_succ', pow_succ']; exact congrArg (β.1.val * ·) ih
  exact (hpow_val p hp1).symm.trans hz'

/-- Every subgroup subset `G : Set (orientationPreservingMonoid n)` (`IsSubgroupSet G`) is
cyclic, i.e., generated by a single element `β ∈ G`. -/
theorem exists_generator_of_isSubgroupSet_orientationPreservingMonoid {n : ℕ}
    {G : Set (orientationPreservingMonoid n)} (hG : IsSubgroupSet G) :
    ∃ β ∈ G, ∀ γ ∈ G, ∃ p : ℕ, 1 ≤ p ∧ β ^ p = γ := by
  obtain ⟨e, heG, he_idem, hid, hmul, hinv⟩ := isSubgroupSet_iff.mp hG
  let ePoset : IdempotentPoset (orientationPreservingMonoid n) := ⟨e, he_idem⟩
  have hsub : G ⊆ greenHClass ePoset.val := subset_greenHClass_of_isSubgroupSet hid hinv
  let H : Subgroup (IdempotentPoset.MaximalSubgroup ePoset) :=
    { carrier := {x | x.val ∈ G}
      one_mem' := heG
      mul_mem' := fun {x y} hx hy ↦ hmul x.val hx y.val hy
      inv_mem' := fun {x} hx ↦ by
        have hmul_inv : x.val * x⁻¹.val = ePoset.val :=
          congrArg IdempotentPoset.MaximalSubgroup.val (mul_inv_cancel x)
        obtain ⟨h, hhG, hxhh, -⟩ := hinv x.val hx
        have hx_inv : x * ⟨h, hsub hhG⟩ = x * x⁻¹ :=
          IdempotentPoset.MaximalSubgroup.ext (by
            rw [IdempotentPoset.MaximalSubgroup.val_mul,
              IdempotentPoset.MaximalSubgroup.val_mul, hxhh, hmul_inv])
        have h_eq : h = x⁻¹.val :=
          congrArg IdempotentPoset.MaximalSubgroup.val (mul_left_cancel hx_inv)
        change x⁻¹.val ∈ G
        exact h_eq ▸ hhG }
  obtain ⟨⟨β, hβG⟩, hgen⟩ := subgroup_cyclic_helper ePoset H
  exact ⟨β.val, hβG, fun γ hγ ↦ hgen ⟨⟨γ, hsub hγ⟩, hγ⟩⟩

end MaximalSubgroupsAndIdempotents

end Papers.arxiv_2611_20987
