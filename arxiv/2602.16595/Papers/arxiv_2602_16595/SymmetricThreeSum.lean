module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16595.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.ValMinAbs
import Papers.arxiv_2602_16595.IntegerBounds

/-!
# Symmetric Three-Summand Anticoncentration in `ZMod p`

This module formalizes the three-summand uniform anticoncentration inequality for symmetric
subsets `A ⊆ ZMod p` (`∀ v ∈ A, -v ∈ A`) of Simone Costa, *Anticoncentration of Random Sums in
$\mathbb{Z}_p$* (`arXiv:2602.16595v1`) under standard Lean axioms:

1. **Explicit constant `c1Const`**: at `(ε₁, ε₂) = (7 / 1000, 1 / 40)` (`ε₁, ε₂ ≤ 1 / 24`),
   `c1Const = 1 - ε₁ * ε₂ = 39993 / 40000 = 0.999825 < 0.99993 < 1`.
2. **Two-element three-sum bound** (`tupleSumCount_zmod_card_two_three_le`): for every prime
   `p ≥ 5` and two-element subset `A ⊆ ZMod p`, `tupleSumCount A 3 x ≤ 3` for all `x : ZMod p`.
3. **Symmetric three-summand anticoncentration** (`lemma_uniformSym`, `exists_lemma_uniformSym`):
   for mutually independent random variables `Y₀, Y₁, Y₂` uniform on a symmetric subset
   `A ⊆ ZMod p` with `2 ≤ |A|` and `2 * |A| < p`, the maximum point mass of `Y₀ + Y₁ + Y₂` is at
   most `c1Const / |A|`, proved via discrete real cosine Fourier identities, arc concentration on
   `|valMinAbs (z * k₀)| ≤ p / 6`, Freiman-3 rectification into `ℤ`, and
   `tupleSumCount_int_three_le`.

## Main declarations

* `Papers.arxiv_2602_16595.c1Const`,
  `Papers.arxiv_2602_16595.c1Const_def`,
  `Papers.arxiv_2602_16595.c1Const_pos`,
  `Papers.arxiv_2602_16595.c1Const_lt`,
  `Papers.arxiv_2602_16595.c1Const_lt_one`
* `Papers.arxiv_2602_16595.tupleSumCount_zmod_card_two_three_le`
* `Papers.arxiv_2602_16595.lemma_uniformSym`,
  `Papers.arxiv_2602_16595.exists_lemma_uniformSym`

## Source correspondence

* `Anticoncentration.tex`, lines 257–383.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset

universe u

/-! ### 1. Explicit Constant `C₁ = 39993 / 40000` -/

/-- Explicit anticoncentration constant `C₁ = 39993 / 40000 = 0.999825 < 0.99993` for
three-summand uniform random sums on symmetric subsets of `ZMod p`, obtained from
`(ε₁, ε₂) = (7 / 1000, 1 / 40)` via `C₁ = 1 - ε₁ * ε₂`. -/
noncomputable def c1Const : ℝ := 39993 / 40000

/-- Definitional unfolding of `c1Const`. -/
theorem c1Const_def : c1Const = 39993 / 40000 := by
  rfl

/-- `c1Const` is strictly positive. -/
theorem c1Const_pos : 0 < c1Const := by
  rw [c1Const_def]
  norm_num

/-- `c1Const` satisfies the numerical bound `C₁ < 0.99993`. -/
theorem c1Const_lt : c1Const < 99993 / 100000 := by
  rw [c1Const_def]
  norm_num

/-- `c1Const` is strictly less than `1`. -/
theorem c1Const_lt_one : c1Const < 1 := by
  rw [c1Const_def]
  norm_num

/-! ### 2. Two-Element Three-Summand Bound in `ZMod p` -/

/-- Any two-element subset `A ⊆ ZMod p` for a prime `p ≥ 5` admits at most `3` ordered triples
in `A³` summing to any prescribed target `x : ZMod p`. -/
theorem tupleSumCount_zmod_card_two_three_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A : Finset (ZMod p)} (hA : A.card = 2) (x : ZMod p) :
    tupleSumCount A 3 x ≤ 3 := by
  rw [tupleSumCount_eq_card_tupleSumFinset]
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hA
  set S := tupleSumFinset ({u, v} : Finset (ZMod p)) 3 x
  rcases S.eq_empty_or_nonempty with hS | ⟨a₀, ha₀⟩
  · simp [S, hS]
  · have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    let wt : (Fin 3 → ZMod p) → Finset (Fin 3) := fun a ↦
      (Finset.univ : Finset (Fin 3)).filter fun i ↦ a i = v
    have hsum_wt : ∀ a ∈ S, 3 • u + ((wt a).card : ZMod p) * (v - u) = x := by
      intro a ha
      obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
      have hcoord : ∀ i : Fin 3, a i = u + if a i = v then v - u else 0 := fun i ↦ by
        rcases Finset.mem_insert.mp (hmem i) with hiu | hiv
        · simp [hiu, huv]
        · rw [Finset.mem_singleton.mp hiv]
          simp
      calc
        3 • u + ((wt a).card : ZMod p) * (v - u)
          = (∑ _i : Fin 3, u) + ∑ i : Fin 3, if a i = v then v - u else 0 := by
              simp [wt, Finset.sum_ite, nsmul_eq_mul]
              ring
        _ = ∑ i : Fin 3, (u + if a i = v then v - u else 0) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin 3, a i := Finset.sum_congr rfl fun i _ ↦ (hcoord i).symm
        _ = x := hsum
    let k₀ : ℕ := (wt a₀).card
    have hk₀_le : k₀ ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hcard_eq : ∀ a ∈ S, (wt a).card = k₀ := by
      intro a ha
      have heq_mul : ((wt a).card : ZMod p) * (v - u) = (k₀ : ZMod p) * (v - u) := by
        have h1 := hsum_wt a ha
        have h2 := hsum_wt a₀ ha₀
        exact add_left_cancel (h1.trans h2.symm)
      have heq_zmod : ((wt a).card : ZMod p) = (k₀ : ZMod p) := mul_right_cancel₀ hd heq_mul
      have hlt_a : (wt a).card < p := by
        have hle : (wt a).card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        omega
      have hlt_0 : k₀ < p := by omega
      have hval := congrArg ZMod.val heq_zmod
      rwa [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_0] at hval
    have hmaps : Set.MapsTo wt (S : Set (Fin 3 → ZMod p))
        (((Finset.univ : Finset (Fin 3)).powersetCard k₀ : Finset (Finset (Fin 3))) :
          Set (Finset (Fin 3))) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hcard_eq a ha⟩
    have hinj : Set.InjOn wt (S : Set (Fin 3 → ZMod p)) := by
      intro a ha b hb hab
      ext i
      have hai : a i = u ∨ a i = v := by
        simpa using (mem_tupleSumFinset_iff.mp ha).1 i
      have hbi : b i = u ∨ b i = v := by
        simpa using (mem_tupleSumFinset_iff.mp hb).1 i
      have hiff : a i = v ↔ b i = v := by
        have hmem := Finset.ext_iff.mp hab i
        simpa [wt] using hmem
      rcases hai with hau | hav
      · rcases hbi with hbu | hbv
        · exact hau.trans hbu.symm
        · exact absurd (hiff.mpr hbv) (by rw [hau]; exact huv)
      · exact hav.trans (hiff.mp hav).symm
    have hcard_le := Finset.card_le_card_of_injOn wt hmaps hinj
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hchoose : Nat.choose 3 k₀ ≤ 3 := by
      interval_cases k₀ <;> decide
    exact hcard_le.trans hchoose

/-! ### 3. Discrete Convolution and Tuple-Counting Lemmas -/

private lemma tupleSumCount_two_le_card {G : Type*} [AddCommGroup G]
    (A : Finset G) (x : G) :
    tupleSumCount A 2 x ≤ A.card := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_le_card_of_injOn (fun a ↦ a 0)
    (fun a ha ↦ (mem_tupleSumFinset_iff.mp ha).1 0) ?_
  intro a ha b hb h0
  dsimp only at h0
  have ha_sum : a 0 + a 1 = x := by
    simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp ha).2
  have hb_sum : b 0 + b 1 = x := by
    simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp hb).2
  have h1 : a 1 = b 1 := by
    have : a 0 + a 1 = a 0 + b 1 := by rw [ha_sum, ← hb_sum, h0]
    exact add_left_cancel this
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma tupleSumCount_two_zero_of_sym {G : Type*} [AddCommGroup G]
    {A : Finset G} (hsym : ∀ v ∈ A, -v ∈ A) :
    tupleSumCount A 2 0 = A.card := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ ↦ a 0)
    (fun a ha ↦ (mem_tupleSumFinset_iff.mp ha).1 0) ?_ ?_
  · intro a ha b hb h0
    have ha_sum : a 0 + a 1 = 0 := by
      simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp ha).2
    have hb_sum : b 0 + b 1 = 0 := by
      simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp hb).2
    have h1 : a 1 = b 1 := by
      calc
        a 1 = -a 0 := eq_neg_of_add_eq_zero_right ha_sum
        _ = -b 0 := by rw [h0]
        _ = b 1 := (eq_neg_of_add_eq_zero_right hb_sum).symm
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro u hu
    refine ⟨![u, -u], ?_, rfl⟩
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · exact hu
    · exact hsym u hu

private lemma tupleSumCount_two_neg_of_sym {G : Type*} [AddCommGroup G]
    {A : Finset G} (hsym : ∀ v ∈ A, -v ∈ A) (x : G) :
    tupleSumCount A 2 (-x) = tupleSumCount A 2 x := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ i ↦ -a i) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ hsym (a i) (hmem i), ?_⟩
    rw [Finset.sum_neg_distrib, hsum, neg_neg]
  · intro a _ b _ hab
    ext i
    exact neg_injective (congrFun hab i)
  · intro b hb
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp hb
    refine ⟨fun i ↦ -b i, ?_, funext fun i ↦ neg_neg (b i)⟩
    rw [mem_tupleSumFinset_iff]
    exact ⟨fun i ↦ hsym (b i) (hmem i), by rw [Finset.sum_neg_distrib, hsum]⟩

private lemma sum_tupleSumCount_two {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    ∑ z : G, tupleSumCount A 2 z = A.card ^ 2 := by
  classical
  have hrw : ∀ z : G, tupleSumCount A 2 z =
      ((Fintype.piFinset fun _ : Fin 2 ↦ A).filter fun a ↦ ∑ i : Fin 2, a i = z).card := by
    intro z
    rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumFinset_def]
  simp_rw [hrw]
  have hfib := (Finset.card_eq_sum_card_fiberwise
    (s := Fintype.piFinset fun _ : Fin 2 ↦ A) (t := Finset.univ)
    (f := fun a : Fin 2 → G ↦ ∑ i : Fin 2, a i)
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma tupleSumCount_three_eq_sum_two {G : Type*} [AddCommGroup G]
    (A : Finset G) (x : G) :
    tupleSumCount A 3 x = ∑ v ∈ A, tupleSumCount A 2 (x - v) := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := tupleSumFinset A 3 x) (t := A) (f := fun a ↦ a 2)
    (fun a ha ↦ (mem_tupleSumFinset_iff.mp ha).1 2)
  rw [hfib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ ↦ ![a 0, a 1]) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_mem, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha_mem
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [hmem], ?_⟩
    rw [Fin.sum_univ_three, ha2] at hsum
    rw [Fin.sum_univ_two]
    exact eq_sub_of_add_eq hsum
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have h0 : a 0 = b 0 := congrFun hab 0
    have h1 : a 1 = b 1 := congrFun hab 1
    have h2 : a 2 = b 2 := ha.2.trans hb.2.symm
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro b hb
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp hb
    refine ⟨![b 0, b 1, v], ?_, ?_⟩
    · rw [Finset.mem_filter, mem_tupleSumFinset_iff]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · fin_cases i
        · exact hmem 0
        · exact hmem 1
        · exact hv
      · rw [Fin.sum_univ_two] at hsum
        rw [Fin.sum_univ_three]
        dsimp
        rw [hsum, sub_add_cancel]
    · ext i
      fin_cases i <;> rfl

private lemma tupleSumCount_three_le_subset_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A₁ : Finset G} (x : G) :
    tupleSumCount A 3 x ≤ tupleSumCount A₁ 3 x + 3 * ((A \ A₁).card * A.card) := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  let F : Fin 3 → Finset (Fin 3 → G) := fun i ↦
    (tupleSumFinset A 3 x).filter fun a ↦ a i ∈ A \ A₁
  have hsub : tupleSumFinset A 3 x ⊆
      tupleSumFinset A₁ 3 x ∪ (Finset.univ : Finset (Fin 3)).biUnion F := by
    intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    by_cases hall : ∀ i : Fin 3, a i ∈ A₁
    · exact Finset.mem_union_left _ (mem_tupleSumFinset_iff.mpr ⟨hall, hsum⟩)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finset.mem_filter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hmem i, hi⟩⟩
  have hF_le : ∀ i : Fin 3, (F i).card ≤ (A \ A₁).card * A.card := by
    intro i
    let j : Fin 3 := i + 1
    let k : Fin 3 := i + 2
    have hsum_ijk : ∀ a : Fin 3 → G, ∑ r : Fin 3, a r = a i + a j + a k := by
      intro a
      rw [Fin.sum_univ_three]
      fin_cases i <;> dsimp [j, k] <;> abel
    have hmaps : Set.MapsTo (fun a : Fin 3 → G ↦ (a i, a j)) (F i : Set (Fin 3 → G))
        (((A \ A₁) ×ˢ A : Finset (G × G)) : Set (G × G)) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨ha.2, (mem_tupleSumFinset_iff.mp ha.1).1 j⟩
    have hinj : Set.InjOn (fun a : Fin 3 → G ↦ (a i, a j)) (F i : Set (Fin 3 → G)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hi : a i = b i := congrArg Prod.fst hab
      have hj : a j = b j := congrArg Prod.snd hab
      have ha_s : a i + a j + a k = x :=
        (hsum_ijk a).symm.trans (mem_tupleSumFinset_iff.mp ha.1).2
      have hb_s : b i + b j + b k = x :=
        (hsum_ijk b).symm.trans (mem_tupleSumFinset_iff.mp hb.1).2
      have hk : a k = b k := by
        have : (a i + a j) + a k = (a i + a j) + b k := by rw [ha_s, ← hb_s, hi, hj]
        exact add_left_cancel this
      ext r
      fin_cases i <;> fin_cases r <;> assumption
    simpa [Finset.card_product] using Finset.card_le_card_of_injOn _ hmaps hinj
  calc
    (tupleSumFinset A 3 x).card
      ≤ (tupleSumFinset A₁ 3 x ∪ (Finset.univ : Finset (Fin 3)).biUnion F).card :=
          Finset.card_le_card hsub
    _ ≤ (tupleSumFinset A₁ 3 x).card + ((Finset.univ : Finset (Fin 3)).biUnion F).card :=
          Finset.card_union_le _ _
    _ ≤ (tupleSumFinset A₁ 3 x).card + ∑ i : Fin 3, (F i).card :=
          add_le_add le_rfl Finset.card_biUnion_le
    _ ≤ (tupleSumFinset A₁ 3 x).card + ∑ _i : Fin 3, (A \ A₁).card * A.card :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hF_le i)
    _ = (tupleSumFinset A₁ 3 x).card + 3 * ((A \ A₁).card * A.card) := by
          simp

/-! ### 4. Real Cosine Transform and Parseval Identities on `ZMod p` -/

private noncomputable def zmodCos (p : ℕ) (x : ZMod p) : ℝ :=
  Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ))

private lemma zmodCos_eq_re_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    zmodCos p x = (ZMod.stdAddChar (N := p) x).re := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, zmodCos]
  ring_nf

private lemma zmodCos_intCast {p : ℕ} [NeZero p] (m : ℤ) :
    zmodCos p (m : ZMod p) = Real.cos (2 * Real.pi * (m : ℝ) / (p : ℝ)) := by
  rw [zmodCos_eq_re_stdAddChar, ZMod.stdAddChar_coe]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma zmodCos_zero (p : ℕ) : zmodCos p 0 = 1 := by
  simp [zmodCos]

private lemma zmodCos_le_one {p : ℕ} (x : ZMod p) : zmodCos p x ≤ 1 :=
  Real.cos_le_one _

private lemma zmodCos_neg {p : ℕ} [NeZero p] (x : ZMod p) : zmodCos p (-x) = zmodCos p x := by
  let m : ℤ := -(x.val : ℤ)
  have hx : (m : ZMod p) = -x := by
    simp [m]
  rw [← hx, zmodCos_intCast, zmodCos]
  have harg : 2 * Real.pi * (m : ℝ) / (p : ℝ) = -(2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
    dsimp [m]
    push_cast
    ring
  rw [harg, Real.cos_neg]

private lemma zmodCos_add_add_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    zmodCos p (a + b) + zmodCos p (a - b) = 2 * zmodCos p a * zmodCos p b := by
  let m₁ : ℤ := (a.val : ℤ) + (b.val : ℤ)
  let m₂ : ℤ := (a.val : ℤ) - (b.val : ℤ)
  have hab_add : (m₁ : ZMod p) = a + b := by
    simp [m₁]
  have hab_sub : (m₂ : ZMod p) = a - b := by
    simp [m₂]
  rw [← hab_add, ← hab_sub, zmodCos_intCast, zmodCos_intCast, zmodCos, zmodCos]
  set θa : ℝ := 2 * Real.pi * (a.val : ℝ) / (p : ℝ)
  set θb : ℝ := 2 * Real.pi * (b.val : ℝ) / (p : ℝ)
  have h1 : 2 * Real.pi * (m₁ : ℝ) / (p : ℝ) = θa + θb := by
    dsimp [m₁, θa, θb]
    push_cast
    ring
  have h2 : 2 * Real.pi * (m₂ : ℝ) / (p : ℝ) = θa - θb := by
    dsimp [m₂, θa, θb]
    push_cast
    ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

private lemma sum_zmodCos_mul {p : ℕ} [NeZero p] (z : ZMod p) :
    ∑ k : ZMod p, zmodCos p (z * k) = if z = 0 then (p : ℝ) else 0 := by
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hsum_c := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) z hprim
  have hre : (∑ k : ZMod p, ZMod.stdAddChar (N := p) (k * z)).re =
      ∑ k : ZMod p, zmodCos p (z * k) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, zmodCos_eq_re_stdAddChar]
  rw [← hre, hsum_c]
  split_ifs with hz
  · simp [ZMod.card]
  · simp

private lemma zmodCos_lt_half_of_gt {p : ℕ} [NeZero p] {z : ZMod p}
    (hz : p / 6 < z.valMinAbs.natAbs) :
    zmodCos p z < 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hz_eq : zmodCos p z =
      Real.cos (2 * Real.pi * (z.valMinAbs.natAbs : ℝ) / (p : ℝ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs z]
    rw [zmodCos_intCast, ← Real.cos_abs]
    congr 1
    have habs_int : |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      abs_of_pos hp_pos, habs_int]
  rw [hz_eq]
  set m : ℕ := z.valMinAbs.natAbs
  have hm_le : m ≤ p / 2 := ZMod.natAbs_valMinAbs_le z
  have h6m : p < 6 * m := by omega
  have h2m : 2 * m ≤ p := by omega
  have h6m_r : (p : ℝ) < 6 * (m : ℝ) := by exact_mod_cast h6m
  have h2m_r : 2 * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2m
  have hle_pi : 2 * Real.pi * (m : ℝ) / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  have hgt_pi3 : Real.pi / 3 < 2 * Real.pi * (m : ℝ) / (p : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hp_pos]
    nlinarith [Real.pi_pos]
  calc
    Real.cos (2 * Real.pi * (m : ℝ) / (p : ℝ))
      < Real.cos (Real.pi / 3) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hgt_pi3
    _ = 1 / 2 := Real.cos_pi_div_three

private noncomputable def symFourierCoeff (p : ℕ) (A : Finset (ZMod p)) (k : ZMod p) : ℝ :=
  (1 / (A.card : ℝ)) * ∑ v ∈ A, zmodCos p (v * k)

private noncomputable def twoSumProb {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  (tupleSumCount A 2 x : ℝ) / (A.card : ℝ) ^ 2

private lemma symFourierCoeff_zero {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty) :
    symFourierCoeff p A 0 = 1 := by
  have hn : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  simp [symFourierCoeff, zmodCos_zero, hn]

private lemma twoSumProb_nonneg {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) :
    0 ≤ twoSumProb A x := by
  rw [twoSumProb]
  positivity

private lemma twoSumProb_le_inv_card {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty)
    (x : ZMod p) :
    twoSumProb A x ≤ 1 / (A.card : ℝ) := by
  have hn : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcnt : (tupleSumCount A 2 x : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast tupleSumCount_two_le_card A x
  rw [twoSumProb, div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  nlinarith

private lemma twoSumProb_zero_of_sym {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty)
    (hsym : ∀ v ∈ A, -v ∈ A) :
    twoSumProb A 0 = 1 / (A.card : ℝ) := by
  have hn : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [twoSumProb, tupleSumCount_two_zero_of_sym hsym]
  field_simp

private lemma sum_twoSumProb {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∑ z : ZMod p, twoSumProb A z = 1 := by
  have hn : (A.card : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hA.card_pos.ne')
  simp only [twoSumProb, ← Finset.sum_div]
  have hsum : (∑ z : ZMod p, (tupleSumCount A 2 z : ℝ)) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_tupleSumCount_two A
  rw [hsum, div_self hn]

private lemma twoSumProb_eq_sum_zmodCos_sq {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hsym : ∀ v ∈ A, -v ∈ A) (x : ZMod p) :
    twoSumProb A x =
      (1 / (p : ℝ)) * ∑ k : ZMod p, zmodCos p (x * k) * (symFourierCoeff p A k) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsq_sum : ∀ k : ZMod p,
      (∑ v ∈ A, zmodCos p (v * k)) ^ 2 = ∑ u ∈ A, ∑ v ∈ A, zmodCos p ((u + v) * k) := by
    intro k
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    have hprod : ∀ v ∈ A, zmodCos p (u * k) * zmodCos p (v * k) =
        (1 / 2 : ℝ) * (zmodCos p ((u + v) * k) + zmodCos p ((u - v) * k)) := by
      intro v _
      have hcos := zmodCos_add_add_sub (u * k) (v * k)
      rw [← add_mul, ← sub_mul] at hcos
      linarith
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hneg_sum : ∑ v ∈ A, zmodCos p ((u - v) * k) = ∑ v ∈ A, zmodCos p ((u + v) * k) := by
      refine Finset.sum_bij (fun v _ ↦ -v) (fun v hv ↦ hsym v hv)
        (fun v₁ _ v₂ _ h ↦ neg_injective h)
        (fun w hw ↦ ⟨-w, hsym w hw, neg_neg w⟩) ?_
      intro v _
      rw [sub_eq_add_neg]
    rw [hneg_sum]
    ring
  have hrhs_expand :
      ∑ k : ZMod p, zmodCos p (x * k) * (symFourierCoeff p A k) ^ 2 =
        (1 / (A.card : ℝ) ^ 2) *
          ∑ u ∈ A, ∑ v ∈ A, ∑ k : ZMod p, zmodCos p (x * k) * zmodCos p ((u + v) * k) := by
    have hterm : ∀ k : ZMod p,
        zmodCos p (x * k) * (symFourierCoeff p A k) ^ 2 =
          (1 / (A.card : ℝ) ^ 2) *
            ∑ u ∈ A, ∑ v ∈ A, zmodCos p (x * k) * zmodCos p ((u + v) * k) := by
      intro k
      rw [symFourierCoeff, mul_pow, one_div, inv_pow, ← one_div, hsq_sum k]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have dinner : ∀ u v : ZMod p,
      ∑ k : ZMod p, zmodCos p (x * k) * zmodCos p ((u + v) * k) =
        (p : ℝ) / 2 * ((if u + v = -x then (1 : ℝ) else 0) +
          (if u + v = x then (1 : ℝ) else 0)) := by
    intro u v
    have h1 : ∀ k : ZMod p, zmodCos p (x * k) * zmodCos p ((u + v) * k) =
        (1 / 2 : ℝ) * (zmodCos p ((x + (u + v)) * k) + zmodCos p ((x - (u + v)) * k)) := by
      intro k
      have hc := zmodCos_add_add_sub (x * k) ((u + v) * k)
      rw [← add_mul, ← sub_mul] at hc
      linarith
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, sum_zmodCos_mul]
    have hcond1 : (x + (u + v) = 0) ↔ (u + v = -x) := by
      rw [add_comm x (u + v), add_eq_zero_iff_eq_neg]
    have hcond2 : (x - (u + v) = 0) ↔ (u + v = x) := by
      rw [sub_eq_zero, eq_comm]
    simp only [hcond1, hcond2]
    split_ifs <;> ring
  have hcount_eq : ∀ y : ZMod p,
      (∑ u ∈ A, ∑ v ∈ A, if u + v = y then (1 : ℝ) else 0) = (tupleSumCount A 2 y : ℝ) := by
    intro y
    rw [tupleSumCount_eq_card_tupleSumFinset]
    have hbij : (tupleSumFinset A 2 y).card =
        ((A ×ˢ A).filter fun q : ZMod p × ZMod p ↦ q.1 + q.2 = y).card := by
      refine Finset.card_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_
      · intro a ha
        obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmem 0, hmem 1⟩, by simpa [Fin.sum_univ_two] using hsum⟩
      · intro a _ b _ hab
        ext i
        fin_cases i
        · exact congrArg Prod.fst hab
        · exact congrArg Prod.snd hab
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨![q.1, q.2], ?_, rfl⟩
        rw [mem_tupleSumFinset_iff]
        refine ⟨fun i ↦ ?_, by simpa [Fin.sum_univ_two] using hq.2⟩
        fin_cases i
        · exact hq.1.1
        · exact hq.1.2
    rw [hbij]
    have hprod_sum : ((A ×ˢ A).filter fun q : ZMod p × ZMod p ↦ q.1 + q.2 = y).card =
        ∑ u ∈ A, ∑ v ∈ A, if u + v = y then 1 else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hprod_sum]
    push_cast
    rfl
  rw [hrhs_expand]
  simp_rw [dinner, ← Finset.mul_sum, Finset.sum_add_distrib, hcount_eq,
    tupleSumCount_two_neg_of_sym hsym]
  rw [twoSumProb]
  field_simp
  ring

private lemma sum_symFourierCoeff_sq {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hA : A.Nonempty) (hsym : ∀ v ∈ A, -v ∈ A) :
    (1 / (p : ℝ)) * ∑ k : ZMod p, (symFourierCoeff p A k) ^ 2 = 1 / (A.card : ℝ) := by
  have h0 := twoSumProb_eq_sum_zmodCos_sq hsym 0
  rw [twoSumProb_zero_of_sym hA hsym] at h0
  simpa [zmodCos_zero] using h0.symm

/-! ### 5. Nonzero Frequency Extraction and Freiman-3 Core Proof -/

private lemma exists_nonzero_freq_large_cos {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hn : 3 ≤ A.card) (hp : 2 * A.card < p) (hsym : ∀ v ∈ A, -v ∈ A)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    {B₁ : Finset (ZMod p)} (hB₁_nonempty : B₁.Nonempty)
    (hB₁_sub : ∀ z ∈ B₁, (1 - ε₁) / (A.card : ℝ) ≤ twoSumProb A z) :
    ∃ k₀ : ZMod p, k₀ ≠ 0 ∧
      1 - 2 * ε₁ ≤ (1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, zmodCos p (z * k₀) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁_nonempty.card_pos
  by_contra! hcontra
  have havg_lb : (1 - ε₁) / (A.card : ℝ) ≤ (1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, twoSumProb A z := by
    have hsum_lb : (B₁.card : ℝ) * ((1 - ε₁) / (A.card : ℝ)) ≤ ∑ z ∈ B₁, twoSumProb A z := by
      calc
        (B₁.card : ℝ) * ((1 - ε₁) / (A.card : ℝ))
          = ∑ _z ∈ B₁, (1 - ε₁) / (A.card : ℝ) := by simp
        _ ≤ ∑ z ∈ B₁, twoSumProb A z := Finset.sum_le_sum hB₁_sub
    rw [one_div, le_inv_mul_iff₀ hB₁_pos]
    linarith
  have havg_eq : (1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, twoSumProb A z =
      (1 / (p : ℝ)) * ∑ k : ZMod p,
        (symFourierCoeff p A k) ^ 2 * ((1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, zmodCos p (z * k)) := by
    simp_rw [twoSumProb_eq_sum_zmodCos_sq hsym, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (1 / (B₁.card : ℝ)) (1 / (p : ℝ)), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul]
    ring
  have hsplit_k : ∀ f : ZMod p → ℝ,
      ∑ k : ZMod p, f k = f 0 + ∑ k ∈ Finset.univ.erase 0, f k := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  have hf0 : (symFourierCoeff p A 0) ^ 2 *
      ((1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, zmodCos p (z * 0)) = 1 := by
    rw [symFourierCoeff_zero hA_ne]
    simp [zmodCos_zero, hB₁_pos.ne']
  have herase_le :
      ∑ k ∈ Finset.univ.erase (0 : ZMod p),
        (symFourierCoeff p A k) ^ 2 * ((1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, zmodCos p (z * k)) ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod p),
        (symFourierCoeff p A k) ^ 2 * (1 - 2 * ε₁) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hcontra k (Finset.ne_of_mem_erase hk)).le (sq_nonneg _)
  have hparseval_erase :
      (1 / (p : ℝ)) * ∑ k ∈ Finset.univ.erase (0 : ZMod p), (symFourierCoeff p A k) ^ 2 =
        1 / (A.card : ℝ) - 1 / (p : ℝ) := by
    have hp0 := sum_symFourierCoeff_sq hA_ne hsym
    rw [hsplit_k, symFourierCoeff_zero hA_ne, one_pow, mul_add] at hp0
    linarith
  have havg_ub : (1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, twoSumProb A z ≤
      1 / (p : ℝ) + (1 - 2 * ε₁) * (1 / (A.card : ℝ) - 1 / (p : ℝ)) := by
    rw [havg_eq, hsplit_k, hf0, mul_add]
    have hstep : (1 / (p : ℝ)) * ∑ k ∈ Finset.univ.erase (0 : ZMod p),
        (symFourierCoeff p A k) ^ 2 * ((1 / (B₁.card : ℝ)) * ∑ z ∈ B₁, zmodCos p (z * k)) ≤
        (1 / (p : ℝ)) * ∑ k ∈ Finset.univ.erase (0 : ZMod p),
          (symFourierCoeff p A k) ^ 2 * (1 - 2 * ε₁) :=
      mul_le_mul_of_nonneg_left herase_le (by positivity)
    have hfactor : (1 / (p : ℝ)) * ∑ k ∈ Finset.univ.erase (0 : ZMod p),
        (symFourierCoeff p A k) ^ 2 * (1 - 2 * ε₁) = (1 - 2 * ε₁) *
          ((1 / (p : ℝ)) *
            ∑ k ∈ Finset.univ.erase (0 : ZMod p), (symFourierCoeff p A k) ^ 2) := by
      rw [← Finset.sum_mul]
      ring
    rw [hfactor, hparseval_erase] at hstep
    linarith
  have hineq : (1 - ε₁) / (A.card : ℝ) ≤
      1 / (p : ℝ) + (1 - 2 * ε₁) * (1 / (A.card : ℝ) - 1 / (p : ℝ)) :=
    havg_lb.trans havg_ub
  have hdiv_le : ε₁ / (A.card : ℝ) ≤ 2 * ε₁ / (p : ℝ) := by
    have hring : 1 / (p : ℝ) + (1 - 2 * ε₁) * (1 / (A.card : ℝ) - 1 / (p : ℝ)) =
        (1 - 2 * ε₁) / (A.card : ℝ) + 2 * ε₁ / (p : ℝ) := by ring
    rw [hring] at hineq
    have hsub : (1 - ε₁) / (A.card : ℝ) - (1 - 2 * ε₁) / (A.card : ℝ) =
        ε₁ / (A.card : ℝ) := by ring
    linarith
  rw [div_le_div_iff₀ hn_pos hp_pos] at hdiv_le
  have hp_r : 2 * (A.card : ℝ) < (p : ℝ) := by exact_mod_cast hp
  nlinarith

private lemma freiman_three_lift_tupleSumCount {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) (x₀ : ZMod p) {A₁ : Finset (ZMod p)}
    (hA₁_arc : ∀ v ∈ A₁, ((x₀ - v) * k₀).valMinAbs.natAbs ≤ p / 6) :
    ∃ (B : Finset ℤ) (z₀ : ℤ),
      B.card = A₁.card ∧ tupleSumCount A₁ 3 x₀ ≤ tupleSumCount B 3 z₀ := by
  let φ : ZMod p → ℤ := fun v ↦ -((x₀ - v) * k₀).valMinAbs
  have hφ_cast : ∀ v : ZMod p, (φ v : ZMod p) = (v - x₀) * k₀ := by
    intro v
    simp only [φ, Int.cast_neg, ZMod.coe_valMinAbs]
    ring
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hcast := congrArg (Int.cast : ℤ → ZMod p) huv
    rw [hφ_cast, hφ_cast] at hcast
    exact sub_left_injective (mul_right_cancel₀ hk₀ hcast)
  let B : Finset ℤ := A₁.image φ
  have hB_card : B.card = A₁.card := Finset.card_image_of_injective A₁ hφ_inj
  have h6_lt_p : 6 * (p / 6) < p := by
    have hp_prime : p.Prime := Fact.out
    have hnot_dvd : ¬ (6 ∣ p) := by
      intro hdvd
      have h2_dvd : 2 ∣ p := dvd_trans ⟨3, rfl⟩ hdvd
      rcases hp_prime.eq_one_or_self_of_dvd 2 h2_dvd with h | h <;> omega
    omega
  rw [tupleSumCount_eq_card_tupleSumFinset]
  rcases (tupleSumFinset A₁ 3 x₀).eq_empty_or_nonempty with hempty | ⟨a₀, ha₀⟩
  · refine ⟨B, 0, hB_card, ?_⟩
    simp [hempty]
  · let z₀ : ℤ := ∑ i : Fin 3, φ (a₀ i)
    refine ⟨B, z₀, hB_card, ?_⟩
    rw [tupleSumCount_eq_card_tupleSumFinset]
    have hmaps : Set.MapsTo (fun (a : Fin 3 → ZMod p) (i : Fin 3) ↦ φ (a i))
        (tupleSumFinset A₁ 3 x₀ : Set (Fin 3 → ZMod p))
        (tupleSumFinset B 3 z₀ : Set (Fin 3 → ℤ)) := by
      intro a ha
      obtain ⟨ha_mem, ha_sum⟩ := mem_tupleSumFinset_iff.mp ha
      obtain ⟨ha₀_mem, ha₀_sum⟩ := mem_tupleSumFinset_iff.mp ha₀
      rw [Finset.mem_coe, mem_tupleSumFinset_iff]
      refine ⟨fun i ↦ Finset.mem_image_of_mem φ (ha_mem i), ?_⟩
      set D : ℤ := (∑ i : Fin 3, φ (a i)) - z₀
      have hD_cast : (D : ZMod p) = 0 := by
        simp only [D, z₀, Int.cast_sub, Int.cast_sum, hφ_cast, ← Finset.sum_mul,
          Finset.sum_sub_distrib, ha_sum, ha₀_sum]
        ring
      have hφ_abs : ∀ v ∈ A₁, |φ v| ≤ ((p / 6 : ℕ) : ℤ) := by
        intro v hv
        have hnat := hA₁_arc v hv
        have habs : |φ v| = (((x₀ - v) * k₀).valMinAbs.natAbs : ℤ) := by
          dsimp [φ]
          rw [abs_neg, ← Int.natCast_natAbs]
        rw [habs]
        exact_mod_cast hnat
      have hsum_abs_a : |∑ i : Fin 3, φ (a i)| ≤ 3 * ((p / 6 : ℕ) : ℤ) := by
        calc
          |∑ i : Fin 3, φ (a i)| ≤ ∑ i : Fin 3, |φ (a i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, ((p / 6 : ℕ) : ℤ) :=
              Finset.sum_le_sum fun i _ ↦ hφ_abs (a i) (ha_mem i)
          _ = 3 * ((p / 6 : ℕ) : ℤ) := by simp
      have hsum_abs_a₀ : |z₀| ≤ 3 * ((p / 6 : ℕ) : ℤ) := by
        calc
          |z₀| ≤ ∑ i : Fin 3, |φ (a₀ i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, ((p / 6 : ℕ) : ℤ) :=
              Finset.sum_le_sum fun i _ ↦ hφ_abs (a₀ i) (ha₀_mem i)
          _ = 3 * ((p / 6 : ℕ) : ℤ) := by simp
      have hD_lt : |D| < (p : ℤ) := by
        have htri : |D| ≤ |∑ i : Fin 3, φ (a i)| + |z₀| := abs_sub _ _
        have h6_z : 6 * ((p / 6 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast h6_lt_p
        linarith
      have hdvd : (p : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD_cast
      have hD_zero : D = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hD_lt
      exact sub_eq_zero.mp hD_zero
    have hinj : Set.InjOn (fun (a : Fin 3 → ZMod p) (i : Fin 3) ↦ φ (a i))
        (tupleSumFinset A₁ 3 x₀ : Set (Fin 3 → ZMod p)) := by
      intro a _ b _ hab
      ext i
      exact hφ_inj (congrFun hab i)
    exact Finset.card_le_card_of_injOn _ hmaps hinj

private lemma three_sum_prob_bound_of_partition {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) {ε₁ : ℝ} (hε₁_nonneg : 0 ≤ ε₁)
    (hB_compl : ∀ z : ZMod p, z ∉ B → twoSumProb A z ≤ (1 - ε₁) / (A.card : ℝ))
    (x : ZMod p) :
    (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 ≤
      ((1 - ε₁) * (A.card : ℝ) +
        ε₁ * ((A.filter fun v ↦ x - v ∈ B).card : ℝ)) / (A.card : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn_ne : (A.card : ℝ) ≠ 0 := hn_pos.ne'
  set Ain := A.filter fun v ↦ x - v ∈ B
  set Aout := A.filter fun v ↦ x - v ∉ B
  have hcard_add : Ain.card + Aout.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hcard_out : (Aout.card : ℝ) = (A.card : ℝ) - (Ain.card : ℝ) := by
    have : (Ain.card : ℝ) + (Aout.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard_add
    linarith
  have hsum_decomp : (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 =
      (1 / (A.card : ℝ)) * ∑ v ∈ A, twoSumProb A (x - v) := by
    rw [tupleSumCount_three_eq_sum_two]
    simp only [twoSumProb, ← Finset.sum_div]
    push_cast
    field_simp
  have hsplit : ∑ v ∈ A, twoSumProb A (x - v) =
      (∑ v ∈ Ain, twoSumProb A (x - v)) + ∑ v ∈ Aout, twoSumProb A (x - v) :=
    (Finset.sum_filter_add_sum_filter_not A (fun v ↦ x - v ∈ B) _).symm
  have hin_le : ∑ v ∈ Ain, twoSumProb A (x - v) ≤ (Ain.card : ℝ) * (1 / (A.card : ℝ)) := by
    calc
      ∑ v ∈ Ain, twoSumProb A (x - v)
        ≤ ∑ _v ∈ Ain, 1 / (A.card : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ twoSumProb_le_inv_card hA (x - v)
      _ = (Ain.card : ℝ) * (1 / (A.card : ℝ)) := by simp
  have hout_le : ∑ v ∈ Aout, twoSumProb A (x - v) ≤
      (Aout.card : ℝ) * ((1 - ε₁) / (A.card : ℝ)) := by
    calc
      ∑ v ∈ Aout, twoSumProb A (x - v)
        ≤ ∑ _v ∈ Aout, (1 - ε₁) / (A.card : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ hB_compl (x - v) (Finset.mem_filter.mp hv).2
      _ = (Aout.card : ℝ) * ((1 - ε₁) / (A.card : ℝ)) := by simp
  rw [hsum_decomp, hsplit]
  calc
    (1 / (A.card : ℝ)) *
        ((∑ v ∈ Ain, twoSumProb A (x - v)) + ∑ v ∈ Aout, twoSumProb A (x - v))
      ≤ (1 / (A.card : ℝ)) *
          ((Ain.card : ℝ) * (1 / (A.card : ℝ)) +
            (Aout.card : ℝ) * ((1 - ε₁) / (A.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hin_le hout_le) (by positivity)
    _ = ((1 - ε₁) * (A.card : ℝ) + ε₁ * (Ain.card : ℝ)) / (A.card : ℝ) ^ 2 := by
        rw [hcard_out]
        have := hε₁_nonneg
        field_simp
        ring

private lemma card_filter_sub_mem_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G) (x : G) :
    (A.filter fun v ↦ x - v ∈ S).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun v ↦ x - v)
    (fun v hv ↦ (Finset.mem_filter.mp hv).2) ?_
  intro u _ v _ huv
  exact sub_right_injective huv

private lemma tupleSumCount_zmod_sym_three_le_case1 {p : ℕ} [Fact p.Prime]
    (hint3 : ∀ (B : Finset ℤ), B.Nonempty → ∀ z : ℤ,
      (tupleSumCount B 3 z : ℝ) / (B.card : ℝ) ^ 3 ≤
        (3 + 1 / (B.card : ℝ) ^ 2) / (4 * (B.card : ℝ)))
    {A : Finset (ZMod p)} (hn3 : 3 ≤ A.card) (hp : 2 * A.card < p)
    (hsym : ∀ v ∈ A, -v ∈ A)
    {B₁ : Finset (ZMod p)} (hB₁_ne : B₁.Nonempty)
    (hB₁_mem : ∀ z ∈ B₁, (993 / 1000 : ℝ) / (A.card : ℝ) ≤ twoSumProb A z)
    (hB₁_compl : ∀ z : ZMod p, z ∉ B₁ → twoSumProb A z ≤ (1 - 7 / 1000 : ℝ) / (A.card : ℝ))
    (x : ZMod p) :
    (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 ≤ c1Const / (A.card : ℝ) := by
  have hp7 : 7 ≤ p := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hn_ne : (A.card : ℝ) ≠ 0 := hn_pos.ne'
  have hn3_r : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn3
  have hB₁_ub : (993 / 1000 : ℝ) * (B₁.card : ℝ) ≤ (A.card : ℝ) := by
    have hsum_le : (B₁.card : ℝ) * ((993 / 1000 : ℝ) / (A.card : ℝ)) ≤ 1 := by
      calc
        (B₁.card : ℝ) * ((993 / 1000 : ℝ) / (A.card : ℝ))
          = ∑ _z ∈ B₁, (993 / 1000 : ℝ) / (A.card : ℝ) := by simp
        _ ≤ ∑ z ∈ B₁, twoSumProb A z := Finset.sum_le_sum hB₁_mem
        _ ≤ ∑ z : ZMod p, twoSumProb A z :=
              Finset.sum_le_univ_sum_of_nonneg fun z ↦ twoSumProb_nonneg A z
        _ = 1 := sum_twoSumProb hA_ne
    have hmul := mul_le_mul_of_nonneg_right hsum_le hn_pos.le
    have hsimp : (B₁.card : ℝ) * ((993 / 1000 : ℝ) / (A.card : ℝ)) * (A.card : ℝ) =
        (993 / 1000 : ℝ) * (B₁.card : ℝ) := by field_simp
    linarith
  have hB₁_mem' : ∀ z ∈ B₁, (1 - (7 / 1000 : ℝ)) / (A.card : ℝ) ≤ twoSumProb A z := by
    intro z hz
    convert hB₁_mem z hz using 2
    norm_num
  obtain ⟨k₀, hk₀, hcos_avg⟩ := exists_nonzero_freq_large_cos hn3 hp hsym
    (by norm_num : (0 : ℝ) < 7 / 1000) hB₁_ne hB₁_mem'
  set B₁' : Finset (ZMod p) :=
    B₁.filter fun z : ZMod p ↦ ((z * k₀).valMinAbs.natAbs : ℕ) ≤ p / 6
  set B₁'' : Finset (ZMod p) :=
    B₁.filter fun z : ZMod p ↦ ¬ (((z * k₀).valMinAbs.natAbs : ℕ) ≤ p / 6)
  have hB₁''_ub : (B₁''.card : ℝ) ≤ (28 / 993 : ℝ) * (A.card : ℝ) := by
    have hB₁_part : (B₁'.card : ℝ) + (B₁''.card : ℝ) = (B₁.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not _
    have hsum_split : ∑ z ∈ B₁, zmodCos p (z * k₀) =
        (∑ z ∈ B₁', zmodCos p (z * k₀)) + ∑ z ∈ B₁'', zmodCos p (z * k₀) :=
      (Finset.sum_filter_add_sum_filter_not B₁ _ _).symm
    have h1_ub : ∑ z ∈ B₁', zmodCos p (z * k₀) ≤ (B₁'.card : ℝ) := by
      calc
        ∑ z ∈ B₁', zmodCos p (z * k₀) ≤ ∑ _z ∈ B₁', (1 : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ zmodCos_le_one (z * k₀)
        _ = (B₁'.card : ℝ) := by simp
    have h2_ub : ∑ z ∈ B₁'', zmodCos p (z * k₀) ≤ (B₁''.card : ℝ) * (1 / 2 : ℝ) := by
      calc
        ∑ z ∈ B₁'', zmodCos p (z * k₀) ≤ ∑ _z ∈ B₁'', (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun z hz ↦
              (zmodCos_lt_half_of_gt (Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2)).le
        _ = (B₁''.card : ℝ) * (1 / 2 : ℝ) := by simp
    have hB₁_r_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁_ne.card_pos
    have hsum_lb : (1 - 2 * (7 / 1000 : ℝ)) * (B₁.card : ℝ) ≤
        ∑ z ∈ B₁, zmodCos p (z * k₀) := by
      have hm := mul_le_mul_of_nonneg_left hcos_avg hB₁_r_pos.le
      rw [← mul_assoc, mul_one_div_cancel hB₁_r_pos.ne', one_mul] at hm
      linarith
    rw [hsum_split] at hsum_lb
    linarith
  by_contra! hgt_c1
  set A₁ : Finset (ZMod p) := A.filter fun v ↦ x - v ∈ B₁'
  set A₂ : Finset (ZMod p) := A.filter fun v ↦ x - v ∈ B₁''
  set Ain : Finset (ZMod p) := A.filter fun v ↦ x - v ∈ B₁
  have hAin_card : (Ain.card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).2).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).2).2
    have hunion : A₁ ∪ A₂ = Ain := by
      ext v
      simp only [A₁, A₂, Ain, B₁', B₁'', Finset.mem_union, Finset.mem_filter]
      tauto
    have hnat : Ain.card = A₁.card + A₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hA₂_le : (A₂.card : ℝ) ≤ (28 / 993 : ℝ) * (A.card : ℝ) := by
    have hle : (A₂.card : ℝ) ≤ (B₁''.card : ℝ) := by
      exact_mod_cast card_filter_sub_mem_le A B₁'' x
    exact hle.trans hB₁''_ub
  have hpart := three_sum_prob_bound_of_partition hA_ne
    (by norm_num : (0 : ℝ) ≤ 7 / 1000) hB₁_compl x
  have hlt_part : c1Const / (A.card : ℝ) <
      ((1 - 7 / 1000 : ℝ) * (A.card : ℝ) + (7 / 1000 : ℝ) * (Ain.card : ℝ)) /
        (A.card : ℝ) ^ 2 := hgt_c1.trans_le hpart
  have hmul_n2 : c1Const * (A.card : ℝ) <
      (1 - 7 / 1000 : ℝ) * (A.card : ℝ) + (7 / 1000 : ℝ) * (Ain.card : ℝ) := by
    have h := mul_lt_mul_of_pos_right hlt_part (sq_pos_of_pos hn_pos)
    have hl : c1Const / (A.card : ℝ) * (A.card : ℝ) ^ 2 = c1Const * (A.card : ℝ) := by
      field_simp
    have hr : ((1 - 7 / 1000 : ℝ) * (A.card : ℝ) + (7 / 1000 : ℝ) * (Ain.card : ℝ)) /
        (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 =
        (1 - 7 / 1000 : ℝ) * (A.card : ℝ) + (7 / 1000 : ℝ) * (Ain.card : ℝ) := by
      field_simp
    rw [hl, hr] at h
    exact h
  have hA₁_lb : (37607 / 39720 : ℝ) * (A.card : ℝ) < (A₁.card : ℝ) := by
    rw [c1Const_def, hAin_card] at hmul_n2
    linarith
  have hA₁_card3 : 3 ≤ A₁.card := by
    have hgt2 : (2 : ℝ) < (A₁.card : ℝ) := by linarith
    have hlt2 : 2 < A₁.card := by exact_mod_cast hgt2
    omega
  have hA₁_arc : ∀ v ∈ A₁, ((x - v) * k₀).valMinAbs.natAbs ≤ p / 6 := fun v hv ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
  obtain ⟨B, z₀, hB_card, hfreiman⟩ := freiman_three_lift_tupleSumCount hp7 hk₀ x hA₁_arc
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hint_b := hint3 B hB_ne z₀
  rw [hB_card] at hint_b
  have hu₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by positivity
  have hu₁_ne : (A₁.card : ℝ) ≠ 0 := hu₁_pos.ne'
  have hA₁_cnt_le : (tupleSumCount A₁ 3 x : ℝ) ≤ (3 * (A₁.card : ℝ) ^ 2 + 1) / 4 := by
    have hstep1 : (tupleSumCount A₁ 3 x : ℝ) ≤ (tupleSumCount B 3 z₀ : ℝ) := by
      exact_mod_cast hfreiman
    have hstep2 := mul_le_mul_of_nonneg_right hint_b (pow_nonneg hu₁_pos.le 3)
    have hl : (tupleSumCount B 3 z₀ : ℝ) / (A₁.card : ℝ) ^ 3 * (A₁.card : ℝ) ^ 3 =
        (tupleSumCount B 3 z₀ : ℝ) := by field_simp
    have hr : (3 + 1 / (A₁.card : ℝ) ^ 2) / (4 * (A₁.card : ℝ)) * (A₁.card : ℝ) ^ 3 =
        (3 * (A₁.card : ℝ) ^ 2 + 1) / 4 := by field_simp
    linarith
  have hA₁_le_n : A₁.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsdiff_card : ((A \ A₁).card : ℝ) = (A.card : ℝ) - (A₁.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.cast_sub hA₁_le_n]
  have htot_r : (tupleSumCount A 3 x : ℝ) ≤
      (tupleSumCount A₁ 3 x : ℝ) + 3 * (((A.card : ℝ) - (A₁.card : ℝ)) * (A.card : ℝ)) := by
    have hcast : (tupleSumCount A 3 x : ℝ) ≤
        (tupleSumCount A₁ 3 x : ℝ) + 3 * (((A \ A₁).card : ℝ) * (A.card : ℝ)) := by
      exact_mod_cast tupleSumCount_three_le_subset_add (A := A) (A₁ := A₁) x
    rwa [hsdiff_card] at hcast
  have hA₁_le_n_r : (A₁.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA₁_le_n
  have htot_lt : (tupleSumCount A 3 x : ℝ) < c1Const * (A.card : ℝ) ^ 2 := by
    rw [c1Const_def]
    nlinarith [sq_nonneg ((A.card : ℝ) - (A₁.card : ℝ)), sq_nonneg ((A.card : ℝ) - 3)]
  have hprob_lt : (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 < c1Const / (A.card : ℝ) := by
    have hdiv := div_lt_div_of_pos_right htot_lt (pow_pos hn_pos 3)
    have hr : c1Const * (A.card : ℝ) ^ 2 / (A.card : ℝ) ^ 3 = c1Const / (A.card : ℝ) := by
      field_simp
    linarith
  exact hgt_c1.not_gt hprob_lt

private theorem tupleSumCount_zmod_sym_three_le_core {p : ℕ} [Fact p.Prime]
    (hint3 : ∀ (B : Finset ℤ), B.Nonempty → ∀ z : ℤ,
      (tupleSumCount B 3 z : ℝ) / (B.card : ℝ) ^ 3 ≤
        (3 + 1 / (B.card : ℝ) ^ 2) / (4 * (B.card : ℝ)))
    {A : Finset (ZMod p)} (hn : 2 ≤ A.card) (hp : 2 * A.card < p)
    (hsym : ∀ v ∈ A, -v ∈ A) (x : ZMod p) :
    (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3 ≤ c1Const / (A.card : ℝ) := by
  rcases eq_or_lt_of_le hn with hn2 | hn3
  · have hp5 : 5 ≤ p := by omega
    have hcnt : (tupleSumCount A 3 x : ℝ) ≤ 3 := by
      exact_mod_cast tupleSumCount_zmod_card_two_three_le hp5 hn2.symm x
    rw [← hn2, c1Const_def]
    push_cast
    linarith
  · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hn_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    set B₁ : Finset (ZMod p) :=
      Finset.univ.filter fun z : ZMod p ↦ (1 - 7 / 1000 : ℝ) / (A.card : ℝ) ≤ twoSumProb A z
    have hB₁_compl : ∀ z : ZMod p, z ∉ B₁ →
        twoSumProb A z ≤ (1 - 7 / 1000 : ℝ) / (A.card : ℝ) := by
      intro z hz
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz
      exact hz.le
    by_cases hcase : (B₁.card : ℝ) < (1 - 1 / 40 : ℝ) * (A.card : ℝ)
    · -- Case 2: `|B₁| < (1 - ε₂) * n`
      have hpart := three_sum_prob_bound_of_partition hA_ne
        (by norm_num : (0 : ℝ) ≤ 7 / 1000) hB₁_compl x
      have hu_le : ((A.filter fun v ↦ x - v ∈ B₁).card : ℝ) ≤ (B₁.card : ℝ) := by
        exact_mod_cast card_filter_sub_mem_le A B₁ x
      have hnum_le : (1 - 7 / 1000 : ℝ) * (A.card : ℝ) +
          (7 / 1000 : ℝ) * ((A.filter fun v ↦ x - v ∈ B₁).card : ℝ) ≤
          c1Const * (A.card : ℝ) := by
        rw [c1Const_def]
        linarith
      calc
        (tupleSumCount A 3 x : ℝ) / (A.card : ℝ) ^ 3
          ≤ ((1 - 7 / 1000 : ℝ) * (A.card : ℝ) +
              (7 / 1000 : ℝ) * ((A.filter fun v ↦ x - v ∈ B₁).card : ℝ)) /
              (A.card : ℝ) ^ 2 := hpart
        _ ≤ (c1Const * (A.card : ℝ)) / (A.card : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
        _ = c1Const / (A.card : ℝ) := by
              have hn_ne : (A.card : ℝ) ≠ 0 := hn_pos.ne'
              field_simp
    · -- Case 1: `(1 - ε₂) * n ≤ |B₁|`
      push Not at hcase
      have hn3_r : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn3
      have hB₁_card_pos : 0 < B₁.card := by
        have hpos_r : (0 : ℝ) < (B₁.card : ℝ) := by linarith
        exact_mod_cast hpos_r
      have hB₁_mem : ∀ z ∈ B₁, (993 / 1000 : ℝ) / (A.card : ℝ) ≤ twoSumProb A z := by
        intro z hz
        have hm := (Finset.mem_filter.mp hz).2
        linarith
      exact tupleSumCount_zmod_sym_three_le_case1 hint3 hn3 hp hsym
        (Finset.card_pos.mp hB₁_card_pos) hB₁_mem hB₁_compl x

private theorem lemma_uniformSym_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} [Fact p.Prime]
    (hint3 : ∀ (B : Finset ℤ), B.Nonempty → ∀ z : ℤ,
      (tupleSumCount B 3 z : ℝ) / (B.card : ℝ) ^ 3 ≤
        (3 + 1 / (B.card : ℝ) ^ 2) / (4 * (B.card : ℝ)))
    {A : Finset (ZMod p)} (hn : 2 ≤ A.card) (hp : 2 * A.card < p)
    (hsym : ∀ v ∈ A, -v ∈ A) {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c1Const / (A.card : ℝ) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne hind hY hmap x]
  exact tupleSumCount_zmod_sym_three_le_core hint3 hn hp hsym x

/-- **Symmetric three-summand uniform anticoncentration in `ZMod p`**:
for mutually independent random variables `Y : Fin 3 → Ω → ZMod p` uniformly distributed on a
symmetric subset `A : Finset (ZMod p)` (`∀ v ∈ A, -v ∈ A`) with `2 ≤ A.card` and `2 * A.card < p`,
the supremum over `x : ZMod p` of `P[Y_0 + Y_1 + Y_2 = x]` is at most `c1Const / |A|` under
standard Lean axioms. -/
theorem lemma_uniformSym {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hn : 2 ≤ A.card) (hp : 2 * A.card < p)
    (hsym : ∀ v ∈ A, -v ∈ A) {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c1Const / (A.card : ℝ) :=
  lemma_uniformSym_core (fun _ hB z ↦ tupleSumCount_int_three_le hB z) hn hp hsym hind hY hmap

/-- Existential absolute-constant form of the symmetric three-summand uniform anticoncentration
inequality (`0 < C₁ < 0.99993`). -/
theorem exists_lemma_uniformSym :
    ∃ C₁ : ℝ, 0 < C₁ ∧ C₁ < 99993 / 100000 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)},
        2 ≤ A.card → 2 * A.card < p → (∀ v ∈ A, -v ∈ A) →
        ∀ (Y : Fin 3 → Ω → ZMod p), iIndepFun Y P →
        (∀ i : Fin 3, AEMeasurable (Y i) P) →
        (∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) →
        sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
          C₁ / (A.card : ℝ) := by
  refine ⟨c1Const, c1Const_pos, c1Const_lt, ?_⟩
  intro Ω _ P _ p _ A hn hp hsym Y hind hY hmap
  exact lemma_uniformSym hn hp hsym hind hY hmap

end Papers.arxiv_2602_16595
