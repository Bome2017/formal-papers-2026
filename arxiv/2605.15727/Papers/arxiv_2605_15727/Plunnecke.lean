module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi,
"On the number of directions formed by Cartesian products in $\mathbb{F}_{p^2}^2$",
arXiv:2605.15727v1, https://arxiv.org/abs/2605.15727v1.
Original paper copyright (c) 2026 Ali Mohammadi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Multi-Set Plünnecke–Ruzsa Inequalities

This module proves the Katz–Shen refined multi-set Plünnecke–Ruzsa inequality and the sharp
constant-`1` multi-set Plünnecke–Ruzsa inequality for nonempty finite subsets of an abelian group,
together with their two-summand specializations.

## Main declarations

* `Finset.exists_subset_card_add_sum_le`: given `1 ≤ k`, `0 < ε < 1`, and nonempty finite subsets
  `X` and `B₀, ..., B_{k-1}` of an abelian group, there exists `X' ⊆ X` with
  `(1 - ε) * #X < #X'` and `#(X' + ∑ i, B i) ≤ (k / ε) ^ k * (∏ i, #(X + B i)) / #X ^ (k - 1)`.
* `Finset.plunnecke_ruzsa_refined`: uniform existential `≪_{ε, k}` formulation of the refined
  multi-set Plünnecke–Ruzsa inequality with a positive constant depending only on `k` and `ε`.
* `Finset.exists_subset_card_add_two_le`: two-summand specialization of
  `Finset.exists_subset_card_add_sum_le`.
* `Finset.card_sum_mul_pow_le_prod_card_add`: natural-number multi-set Plünnecke–Ruzsa inequality
  `#(∑ i, B i) * #X ^ (k - 1) ≤ ∏ i, #(X + B i)`.
* `Finset.card_sum_le_prod_card_add_div_pow`: real-division multi-set Plünnecke–Ruzsa inequality
  `#(∑ i, B i) ≤ (∏ i, #(X + B i)) / #X ^ (k - 1)`.
* `Finset.card_add_le_mul_div_card`: two-summand specialization of
  `Finset.card_sum_le_prod_card_add_div_pow`.

## Source correspondence

* `\label{lem:plunnecke}`: `Finset.card_sum_mul_pow_le_prod_card_add`,
  `Finset.card_sum_le_prod_card_add_div_pow`, `Finset.card_add_le_mul_div_card`.
* `\label{lem:plunneckerefined}`: `Finset.exists_subset_card_add_sum_le`,
  `Finset.plunnecke_ruzsa_refined`, `Finset.exists_subset_card_add_two_le`.
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2605_15727

namespace Finset

open _root_.Finset

/-! ### Single-set Petridis iteration and greedy subset extraction -/

private lemma card_add_nsmul_mul_pow_le {H : Type*} [AddCommGroup H] [DecidableEq H]
    {U B : Finset H} (hU : ∀ A' ⊆ U, #(U + B) * #A' ≤ #(A' + B) * #U) (m : ℕ) :
    #(U + m • B) * #U ^ m ≤ #(U + B) ^ m * #U := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hpet := pluennecke_petridis_inequality_add (m • B) hU
    calc
      #(U + (m + 1) • B) * #U ^ (m + 1)
        = (#(m • B + U + B) * #U) * #U ^ m := by
          rw [succ_nsmul, ← add_assoc, add_comm U (m • B), pow_succ', ← mul_assoc]
      _ ≤ (#(U + B) * #(m • B + U)) * #U ^ m := by gcongr
      _ = #(U + B) * (#(U + m • B) * #U ^ m) := by rw [add_comm (m • B) U, mul_assoc]
      _ ≤ #(U + B) * (#(U + B) ^ m * #U) := by gcongr
      _ = #(U + B) ^ (m + 1) * #U := by rw [← mul_assoc, ← pow_succ']

private lemma card_add_nsmul_le_real {H : Type*} [AddCommGroup H] [DecidableEq H]
    {U B : Finset H} (hUne : U.Nonempty)
    (hU : ∀ A' ⊆ U, #(U + B) * #A' ≤ #(A' + B) * #U) (m : ℕ) :
    (#(U + m • B) : ℝ) ≤ ((#(U + B) : ℝ) / (#U : ℝ)) ^ m * (#U : ℝ) := by
  have hUpos : (0 : ℝ) < #U := Nat.cast_pos.2 hUne.card_pos
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hUpos m)]
  exact_mod_cast card_add_nsmul_mul_pow_le hU m

private lemma exists_subset_map_eq_of_subset_map {α β : Type*}
    {U : Finset α} {emb : α ↪ β} {W : Finset β} (hW : W ⊆ U.map emb) :
    ∃ V ⊆ U, V.map emb = W := by
  classical
  refine ⟨U.filter (fun x ↦ emb x ∈ W), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨x, ⟨_, hxW⟩, rfl⟩
    exact hxW
  · intro hyW
    obtain ⟨x, hxU, rfl⟩ := mem_map.1 (hW hyW)
    exact ⟨x, ⟨hxU, hyW⟩, rfl⟩

private lemma exists_subset_sdiff_lt_and_card_add_nsmul_le
    {G H : Type*} [DecidableEq G] [AddCommGroup H] [DecidableEq H]
    (emb : G ↪ H) (X : Finset G) (hX : X.Nonempty) (B : Finset H) (k : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ R ⊆ X, ε * (#X : ℝ) ≤ (#R : ℝ) →
      ∃ Y ⊆ R,
        (#(R \ Y) : ℝ) < ε * (#X : ℝ) ∧
          (#(Y.map emb + k • B) : ℝ) ≤
            ((#(X.map emb + B) : ℝ) / (ε * (#X : ℝ))) ^ k * (#Y : ℝ) := by
  set K : ℝ := (#(X.map emb + B) : ℝ) / (ε * (#X : ℝ))
  have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
  have hεXpos : 0 < ε * (#X : ℝ) := mul_pos hε0 hXpos
  intro R hRX hRge
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    have hRpos_real : (0 : ℝ) < #R := hεXpos.trans_le hRge
    have hRne : R.Nonempty := card_pos.1 (Nat.cast_pos.1 hRpos_real)
    have hRmem : R ∈ R.powerset.erase ∅ :=
      mem_erase_of_ne_of_mem hRne.ne_empty (mem_powerset_self R)
    obtain ⟨U, hUmem, hUmin⟩ :=
      exists_min_image (R.powerset.erase ∅)
        (fun U : Finset G ↦ (#(U.map emb + B) : ℝ) / (#U : ℝ)) ⟨R, hRmem⟩
    rw [mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hUmem
    obtain ⟨hUne, hUR⟩ := hUmem
    have hUpet : ∀ W ⊆ U.map emb, #(U.map emb + B) * #W ≤ #(W + B) * #(U.map emb) := by
      intro W hWU
      obtain rfl | hWne := W.eq_empty_or_nonempty
      · simp
      obtain ⟨V, hVU, rfl⟩ := exists_subset_map_eq_of_subset_map hWU
      have hVne : V.Nonempty := by simpa using hWne
      have hVmem : V ∈ R.powerset.erase ∅ :=
        mem_erase_of_ne_of_mem hVne.ne_empty (mem_powerset.2 (hVU.trans hUR))
      have hle := hUmin V hVmem
      have hUpos : (0 : ℝ) < #U := Nat.cast_pos.2 hUne.card_pos
      have hVpos : (0 : ℝ) < #V := Nat.cast_pos.2 hVne.card_pos
      rw [div_le_div_iff₀ hUpos hVpos] at hle
      rw [card_map, card_map]
      exact_mod_cast hle
    have hUratio : (#(U.map emb + B) : ℝ) / (#U : ℝ) ≤ K := by
      have h1 : (#(U.map emb + B) : ℝ) / (#U : ℝ) ≤ (#(R.map emb + B) : ℝ) / (#R : ℝ) :=
        hUmin R hRmem
      have hsub : R.map emb + B ⊆ X.map emb + B := by
        gcongr
      have hcard : (#(R.map emb + B) : ℝ) ≤ (#(X.map emb + B) : ℝ) :=
        Nat.cast_le.2 (card_le_card hsub)
      have h2 : (#(R.map emb + B) : ℝ) / (#R : ℝ) ≤ K :=
        div_le_div₀ (Nat.cast_nonneg _) hcard hεXpos hRge
      exact h1.trans h2
    have hUbound : (#(U.map emb + k • B) : ℝ) ≤ K ^ k * (#U : ℝ) := by
      have hstep := card_add_nsmul_le_real hUne.map hUpet k
      rw [card_map] at hstep
      refine hstep.trans ?_
      gcongr
    by_cases hrem : ε * (#X : ℝ) ≤ (#(R \ U) : ℝ)
    · have hRdiff_lt : #(R \ U) < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset, ?_⟩
        intro hsub
        obtain ⟨u, hu⟩ := hUne
        exact (mem_sdiff.1 (hsub (hUR hu))).2 hu
      obtain ⟨Y₀, hY₀sub, hY₀rem, hY₀bound⟩ :=
        ih #(R \ U) hRdiff_lt (R \ U) (sdiff_subset.trans hRX) hrem rfl
      refine ⟨U ∪ Y₀, union_subset hUR (hY₀sub.trans sdiff_subset), ?_, ?_⟩
      · have hsdiff : R \ (U ∪ Y₀) = (R \ U) \ Y₀ := by
          ext x
          simp [and_assoc]
        simpa [hsdiff] using hY₀rem
      · have hdisj : Disjoint U Y₀ := disjoint_sdiff_self_right.mono_right hY₀sub
        have hcard_union : (#(U ∪ Y₀) : ℝ) = (#U : ℝ) + (#Y₀ : ℝ) := by
          exact_mod_cast card_union_of_disjoint hdisj
        have hadd_union : (U ∪ Y₀).map emb + k • B =
            (U.map emb + k • B) ∪ (Y₀.map emb + k • B) := by
          rw [map_union, union_add]
        have hcard_le : (#((U ∪ Y₀).map emb + k • B) : ℝ) ≤
            (#(U.map emb + k • B) : ℝ) + (#(Y₀.map emb + k • B) : ℝ) := by
          rw [hadd_union]
          exact_mod_cast card_union_le _ _
        calc
          (#((U ∪ Y₀).map emb + k • B) : ℝ)
            ≤ (#(U.map emb + k • B) : ℝ) + (#(Y₀.map emb + k • B) : ℝ) := hcard_le
          _ ≤ K ^ k * (#U : ℝ) + K ^ k * (#Y₀ : ℝ) := add_le_add hUbound hY₀bound
          _ = K ^ k * (#(U ∪ Y₀) : ℝ) := by rw [hcard_union, mul_add]
    · exact ⟨U, hUR, lt_of_not_ge hrem, hUbound⟩

/-! ### Ruzsa's direct-sum inflation construction -/

private abbrev RuzsaIdx (k : ℕ) (n : Fin k → ℕ) : Type := Σ i : Fin k, Fin (n i)

private def ruzsaBasis {k : ℕ} {n : Fin k → ℕ} (i : Fin k) (r : Fin (n i)) :
    RuzsaIdx k n → ℤ :=
  Pi.single ⟨i, r⟩ 1

private lemma ruzsaBasis_apply_self {k : ℕ} {n : Fin k → ℕ} (i : Fin k) (r : Fin (n i)) :
    ruzsaBasis i r ⟨i, r⟩ = 1 := by
  rw [ruzsaBasis]
  exact Pi.single_eq_same (⟨i, r⟩ : RuzsaIdx k n) 1

private lemma ruzsaBasis_apply_of_ne_fst {k : ℕ} {n : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) (r : Fin (n i)) (s : Fin (n j)) :
    ruzsaBasis i r ⟨j, s⟩ = 0 := by
  rw [ruzsaBasis]
  refine Pi.single_eq_of_ne ?_ 1
  intro h
  exact hij (congrArg Sigma.fst h).symm

private lemma ruzsaBasis_inj {k : ℕ} {n : Fin k → ℕ} {i : Fin k}
    {r₁ r₂ : Fin (n i)} (h : ruzsaBasis i r₁ = ruzsaBasis i r₂) : r₁ = r₂ := by
  have heval := congrFun h ⟨i, r₁⟩
  rw [ruzsaBasis_apply_self, ruzsaBasis, Pi.single_apply] at heval
  split_ifs at heval with hsigma
  · simpa using hsigma
  · norm_num at heval

private lemma sum_ruzsaBasis_apply {k : ℕ} {n : Fin k → ℕ}
    (r : ∀ i : Fin k, Fin (n i)) (j : Fin k) (s : Fin (n j)) :
    (∑ i : Fin k, ruzsaBasis i (r i)) ⟨j, s⟩ = if s = r j then 1 else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [ruzsaBasis, Pi.single_apply]
  · intro i _ hij
    exact ruzsaBasis_apply_of_ne_fst hij (r i) s
  · intro hj
    exact absurd (mem_univ j) hj

private def ruzsaLiftEmb (G : Type*) (k : ℕ) (n : Fin k → ℕ) :
    G ↪ G × (RuzsaIdx k n → ℤ) :=
  ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[simp]
private lemma ruzsaLiftEmb_apply (G : Type*) (k : ℕ) (n : Fin k → ℕ) (x : G) :
    ruzsaLiftEmb G k n x = (x, 0) :=
  rfl

private def ruzsaFiberEmb (G : Type*) {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    G × Fin (n i) ↪ G × (RuzsaIdx k n → ℤ) :=
  ⟨fun p ↦ (p.1, ruzsaBasis i p.2), fun p₁ p₂ h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (ruzsaBasis_inj h₂)⟩

@[simp]
private lemma ruzsaFiberEmb_apply (G : Type*) {k : ℕ} (n : Fin k → ℕ) (i : Fin k)
    (p : G × Fin (n i)) :
    ruzsaFiberEmb G n i p = (p.1, ruzsaBasis i p.2) :=
  rfl

private def ruzsaFiberSet {G : Type*} {k : ℕ} (n : Fin k → ℕ)
    (B : Fin k → Finset G) (i : Fin k) : Finset (G × (RuzsaIdx k n → ℤ)) :=
  (B i ×ˢ (univ : Finset (Fin (n i)))).map (ruzsaFiberEmb G n i)

private def ruzsaUnionSet {G : Type*} [DecidableEq G] {k : ℕ} (n : Fin k → ℕ)
    (B : Fin k → Finset G) : Finset (G × (RuzsaIdx k n → ℤ)) :=
  univ.biUnion (ruzsaFiberSet n B)

private lemma map_ruzsaLiftEmb_add_ruzsaFiberSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (n : Fin k → ℕ) (X : Finset G) (B : Fin k → Finset G) (i : Fin k) :
    X.map (ruzsaLiftEmb G k n) + ruzsaFiberSet n B i =
      ((X + B i) ×ˢ (univ : Finset (Fin (n i)))).map (ruzsaFiberEmb G n i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hu
    obtain ⟨⟨b, r⟩, hbr, rfl⟩ := mem_map.1 hv
    rw [mem_product] at hbr
    rw [mem_map]
    exact ⟨(x + b, r), mem_product.2 ⟨add_mem_add hx hbr.1, mem_univ r⟩, by simp⟩
  · intro hz
    obtain ⟨⟨y, r⟩, hyr, rfl⟩ := mem_map.1 hz
    rw [mem_product] at hyr
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hyr.1
    have hx_mem : (x, (0 : RuzsaIdx k n → ℤ)) ∈ X.map (ruzsaLiftEmb G k n) :=
      mem_map.2 ⟨x, hx, rfl⟩
    have hb_mem : (b, ruzsaBasis i r) ∈ ruzsaFiberSet n B i := by
      rw [ruzsaFiberSet, mem_map]
      exact ⟨(b, r), mem_product.2 ⟨hb, mem_univ r⟩, rfl⟩
    simpa using add_mem_add hx_mem hb_mem

private lemma card_map_ruzsaLiftEmb_add_ruzsaUnionSet
    {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ} (n : Fin k → ℕ)
    (X : Finset G) (B : Fin k → Finset G) :
    #(X.map (ruzsaLiftEmb G k n) + ruzsaUnionSet n B) =
      ∑ i : Fin k, #(X + B i) * n i := by
  have hbi : X.map (ruzsaLiftEmb G k n) + ruzsaUnionSet n B =
      univ.biUnion (fun i ↦ X.map (ruzsaLiftEmb G k n) + ruzsaFiberSet n B i) := by
    ext z
    simp only [ruzsaUnionSet, mem_add, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, v, ⟨i, hv⟩, rfl⟩
      exact ⟨i, u, hu, v, hv, rfl⟩
    · rintro ⟨i, u, hu, v, hv, rfl⟩
      exact ⟨u, hu, v, ⟨i, hv⟩, rfl⟩
  rw [hbi, card_biUnion]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [map_ruzsaLiftEmb_add_ruzsaFiberSet, card_map, card_product, card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro z hzi hzj
    rw [map_ruzsaLiftEmb_add_ruzsaFiberSet, mem_map] at hzi hzj
    obtain ⟨⟨_, r⟩, _, rfl⟩ := hzi
    obtain ⟨⟨_, s⟩, _, hzs⟩ := hzj
    have h2 : ruzsaBasis j s = ruzsaBasis i r := (Prod.mk.inj hzs).2
    have heval := congrFun h2 ⟨i, r⟩
    rw [ruzsaBasis_apply_self, ruzsaBasis_apply_of_ne_fst hij.symm] at heval
    norm_num at heval

private lemma sum_ruzsaFiberSet_subset_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (n : Fin k → ℕ) (B : Fin k → Finset G) (s : Finset (Fin k)) :
    ∑ i ∈ s, ruzsaFiberSet n B i ⊆ (#s) • ruzsaUnionSet n B := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    rw [sum_insert hat, card_insert_of_notMem hat, succ_nsmul']
    refine add_subset_add ?_ ih
    exact subset_biUnion_of_mem (ruzsaFiberSet n B) (mem_univ a)

private lemma mem_sum_ruzsaFiberSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (n : Fin k → ℕ) (B : Fin k → Finset G) (r : ∀ i : Fin k, Fin (n i))
    (s : Finset (Fin k)) {z : G} (hz : z ∈ ∑ i ∈ s, B i) :
    (z, ∑ i ∈ s, ruzsaBasis i (r i)) ∈ ∑ i ∈ s, ruzsaFiberSet n B i := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [sum_empty, mem_zero] at hz
    subst hz
    simp
  | insert a t hat ih =>
    rw [sum_insert hat, mem_add] at hz
    obtain ⟨b, hb, w, hw, rfl⟩ := hz
    rw [sum_insert hat, sum_insert hat]
    have hb_mem : (b, ruzsaBasis a (r a)) ∈ ruzsaFiberSet n B a := by
      rw [ruzsaFiberSet, mem_map]
      exact ⟨(b, r a), mem_product.2 ⟨hb, mem_univ _⟩, rfl⟩
    have hsum := add_mem_add hb_mem (ih hw)
    simpa [Prod.mk_add_mk] using hsum

private lemma card_add_sum_mul_prod_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (n : Fin k → ℕ) (Y : Finset G) (B : Fin k → Finset G) :
    #(Y + ∑ i : Fin k, B i) * (∏ i : Fin k, n i) ≤
      #(Y.map (ruzsaLiftEmb G k n) + k • ruzsaUnionSet n B) := by
  have hcard_pi : #(univ : Finset (∀ i : Fin k, Fin (n i))) = ∏ i : Fin k, n i := by
    simp
  rw [← hcard_pi, ← card_product]
  refine card_le_card_of_injOn
    (fun p : G × (∀ i : Fin k, Fin (n i)) ↦ (p.1, ∑ i : Fin k, ruzsaBasis i (p.2 i)))
    (fun ⟨y, r⟩ hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
  · rw [mem_coe, mem_product] at hp
    obtain ⟨hy, _⟩ := hp
    obtain ⟨y₀, hy₀, z, hz, rfl⟩ := mem_add.1 hy
    have hy₀_mem : (y₀, (0 : RuzsaIdx k n → ℤ)) ∈ Y.map (ruzsaLiftEmb G k n) :=
      mem_map.2 ⟨y₀, hy₀, rfl⟩
    have hz_mem : (z, ∑ i : Fin k, ruzsaBasis i (r i)) ∈ k • ruzsaUnionSet n B := by
      have hsub := sum_ruzsaFiberSet_subset_nsmul n B univ
      rw [card_univ, Fintype.card_fin] at hsub
      exact hsub (mem_sum_ruzsaFiberSet n B r univ hz)
    rw [mem_coe]
    simpa [Prod.mk_add_mk] using add_mem_add hy₀_mem hz_mem
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    refine Prod.ext h₁ (funext fun j ↦ ?_)
    have heval := congrFun h₂ ⟨j, p₁.2 j⟩
    simp only [sum_ruzsaBasis_apply, ↓reduceIte] at heval
    split_ifs at heval with hj
    · exact hj
    · norm_num at heval

/-! ### Katz–Shen refined multi-set Plünnecke–Ruzsa inequality -/

/-- Explicit-constant refined multi-set Plünnecke–Ruzsa inequality: for `1 ≤ k`, `0 < ε < 1`,
and nonempty finite subsets `X` and `B₀, ..., B_{k-1}` of an abelian group, there exists a subset
`X' ⊆ X` of cardinality strictly exceeding `(1 - ε) * #X` such that
`#(X' + ∑ i, B i) ≤ (k / ε) ^ k * (∏ i, #(X + B i)) / #X ^ (k - 1)`. -/
theorem exists_subset_card_add_sum_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (B : Fin k → Finset G) (hX : X.Nonempty) (hB : ∀ i, (B i).Nonempty) :
    ∃ X' ⊆ X, (1 - ε) * (#X : ℝ) < (#X' : ℝ) ∧
      (#(X' + ∑ i, B i) : ℝ) ≤
        ((k : ℝ) / ε) ^ k * (∏ i, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1) := by
  let M : ℕ := ∏ j : Fin k, #(X + B j)
  let n : Fin k → ℕ := fun i ↦ ∏ j ∈ univ.erase i, #(X + B j)
  have hn_pos : ∀ i : Fin k, 0 < n i := fun i ↦
    prod_pos fun j _ ↦ (hX.add (hB j)).card_pos
  have hn_mul : ∀ i : Fin k, #(X + B i) * n i = M := fun i ↦
    mul_prod_erase univ (fun j ↦ #(X + B j)) (mem_univ i)
  have hXge : ε * (#X : ℝ) ≤ (#X : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hε1.le
  obtain ⟨X', hX'sub, hX'rem, hX'lift⟩ :=
    exists_subset_sdiff_lt_and_card_add_nsmul_le
      (ruzsaLiftEmb G k n) X hX (ruzsaUnionSet n B) k hε0 X Subset.rfl hXge
  refine ⟨X', hX'sub, ?_, ?_⟩
  · have hsdiff_add : (#(X \ X') : ℝ) + (#X' : ℝ) = (#X : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hX'sub
    linarith
  · have hcard_top :
        (#(X.map (ruzsaLiftEmb G k n) + ruzsaUnionSet n B) : ℝ) = (k : ℝ) * (M : ℝ) := by
      have hnat : #(X.map (ruzsaLiftEmb G k n) + ruzsaUnionSet n B) = k * M := by
        rw [card_map_ruzsaLiftEmb_add_ruzsaUnionSet]
        calc
          ∑ i : Fin k, #(X + B i) * n i = ∑ _ : Fin k, M :=
            sum_congr rfl fun i _ ↦ hn_mul i
          _ = k * M := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast hnat
    let P : ℝ := ∏ i : Fin k, (n i : ℝ)
    have hP_pos : 0 < P := prod_pos fun i _ ↦ Nat.cast_pos.2 (hn_pos i)
    have hMcast : (M : ℝ) = ∏ i : Fin k, (#(X + B i) : ℝ) := by
      simp [M, Nat.cast_prod]
    have hMP : (M : ℝ) * P = (M : ℝ) ^ k := by
      calc
        (M : ℝ) * P
          = (∏ i : Fin k, (#(X + B i) : ℝ)) * ∏ i : Fin k, (n i : ℝ) := by rw [hMcast]
        _ = ∏ i : Fin k, ((#(X + B i) : ℝ) * (n i : ℝ)) := by rw [← prod_mul_distrib]
        _ = ∏ _ : Fin k, (M : ℝ) :=
            prod_congr rfl fun i _ ↦ by exact_mod_cast hn_mul i
        _ = (M : ℝ) ^ k := by rw [prod_const, card_univ, Fintype.card_fin]
    have hinj : (#(X' + ∑ i : Fin k, B i) : ℝ) * P ≤
        (#(X'.map (ruzsaLiftEmb G k n) + k • ruzsaUnionSet n B) : ℝ) := by
      have hnat := card_add_sum_mul_prod_le n X' B
      have hPcast : ((∏ i : Fin k, n i : ℕ) : ℝ) = P := by simp [P, Nat.cast_prod]
      rw [← hPcast]
      exact_mod_cast hnat
    have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
    have hX'le : (#X' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.2 (card_le_card hX'sub)
    have hk_pow : (#X : ℝ) ^ k = (#X : ℝ) ^ (k - 1) * (#X : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have halg : (((k : ℝ) * (M : ℝ)) / (ε * (#X : ℝ))) ^ k * (#X : ℝ) =
        (((k : ℝ) / ε) ^ k * (∏ i : Fin k, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1)) * P := by
      have hXne : (#X : ℝ) ≠ 0 := hXpos.ne'
      calc
        (((k : ℝ) * (M : ℝ)) / (ε * (#X : ℝ))) ^ k * (#X : ℝ)
          = ((k : ℝ) / ε) ^ k * ((M : ℝ) / (#X : ℝ)) ^ k * (#X : ℝ) := by
              rw [mul_div_mul_comm, mul_pow]
        _ = ((k : ℝ) / ε) ^ k *
              (((M : ℝ) * P) / ((#X : ℝ) ^ (k - 1) * (#X : ℝ))) * (#X : ℝ) := by
              rw [div_pow (M : ℝ) (#X : ℝ), ← hMP, hk_pow]
        _ = ((k : ℝ) / ε) ^ k * (((M : ℝ) * P) / (#X : ℝ) ^ (k - 1)) := by
              rw [mul_assoc (((k : ℝ) / ε) ^ k), ← div_div, div_mul_cancel₀ _ hXne]
        _ = (((k : ℝ) / ε) ^ k * (∏ i : Fin k, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1)) * P := by
              rw [hMcast, ← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
    have hK_nonneg : 0 ≤ (((k : ℝ) * (M : ℝ)) / (ε * (#X : ℝ))) ^ k :=
      pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M))
        (mul_nonneg hε0.le (Nat.cast_nonneg #X))) k
    refine le_of_mul_le_mul_right ?_ hP_pos
    calc
      (#(X' + ∑ i : Fin k, B i) : ℝ) * P
        ≤ (#(X'.map (ruzsaLiftEmb G k n) + k • ruzsaUnionSet n B) : ℝ) := hinj
      _ ≤ (((k : ℝ) * (M : ℝ)) / (ε * (#X : ℝ))) ^ k * (#X' : ℝ) := by
          rwa [hcard_top] at hX'lift
      _ ≤ (((k : ℝ) * (M : ℝ)) / (ε * (#X : ℝ))) ^ k * (#X : ℝ) :=
          mul_le_mul_of_nonneg_left hX'le hK_nonneg
      _ = (((k : ℝ) / ε) ^ k * (∏ i : Fin k, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1)) * P :=
          halg

/-- Uniform existential formulation of the Katz–Shen refined multi-set Plünnecke–Ruzsa inequality:
for `1 ≤ k` and `0 < ε < 1`, there exists a constant `C > 0` depending only on `k` and `ε` such
that for every abelian group `G` and nonempty finite subsets `X` and `B₀, ..., B_{k-1}` of `G`,
some subset `X' ⊆ X` with `(1 - ε) * #X < #X'` satisfies
`#(X' + ∑ i, B i) ≤ C * (∏ i, #(X + B i)) / #X ^ (k - 1)`. -/
theorem plunnecke_ruzsa_refined.{u} {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
        (X : Finset G) (B : Fin k → Finset G),
        X.Nonempty → (∀ i, (B i).Nonempty) →
        ∃ X' ⊆ X, (1 - ε) * (#X : ℝ) < (#X' : ℝ) ∧
          (#(X' + ∑ i, B i) : ℝ) ≤
            C * (∏ i, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  exact ⟨((k : ℝ) / ε) ^ k, pow_pos (div_pos hk_pos hε0) k,
    fun X B hX hB ↦ exists_subset_card_add_sum_le hk hε0 hε1 X B hX hB⟩

/-- Two-summand specialization of `Finset.exists_subset_card_add_sum_le`: for `0 < ε < 1` and
nonempty finite subsets `X`, `B₁`, `B₂` of an abelian group, there exists `X' ⊆ X` with
`(1 - ε) * #X < #X'` and `#(X' + B₁ + B₂) ≤ (2 / ε) ^ 2 * (#(X + B₁) * #(X + B₂) / #X)`. -/
theorem exists_subset_card_add_two_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B₁ B₂ : Finset G) (hX : X.Nonempty) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) :
    ∃ X' ⊆ X, (1 - ε) * (#X : ℝ) < (#X' : ℝ) ∧
      (#(X' + B₁ + B₂) : ℝ) ≤
        ((2 : ℝ) / ε) ^ 2 * ((#(X + B₁) : ℝ) * (#(X + B₂) : ℝ) / (#X : ℝ)) := by
  obtain ⟨X', hX'sub, hX'card, hX'sum⟩ :=
    exists_subset_card_add_sum_le (by decide : 1 ≤ 2) hε0 hε1 X ![B₁, B₂] hX
      (Fin.forall_fin_two.2 ⟨hB₁, hB₂⟩)
  refine ⟨X', hX'sub, hX'card, ?_⟩
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at hX'sum
  simpa [add_assoc, mul_div_assoc] using hX'sum

/-! ### Tensor-power amplification and sharp multi-set Plünnecke–Ruzsa inequality -/

private def piPow {G : Type*} (m : ℕ) (S : Finset G) : Finset (Fin m → G) :=
  Fintype.piFinset fun _ : Fin m ↦ S

private lemma card_piPow {G : Type*} (m : ℕ) (S : Finset G) :
    #(piPow m S) = #S ^ m := by
  simp [piPow]

private lemma nonempty_piPow {G : Type*} (m : ℕ) {S : Finset G} (hS : S.Nonempty) :
    (piPow m S).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  exact ⟨fun _ ↦ s, Fintype.mem_piFinset.2 fun _ ↦ hs⟩

private lemma piPow_zero {G : Type*} [Zero G] (m : ℕ) :
    piPow m (0 : Finset G) = 0 := by
  ext f
  simp [piPow, Fintype.mem_piFinset, funext_iff]

private lemma piPow_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (m : ℕ) (S T : Finset G) :
    piPow m S + piPow m T = piPow m (S + T) := by
  ext h
  constructor
  · intro hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_add.1 hh
    rw [piPow, Fintype.mem_piFinset] at hf hg ⊢
    intro j
    exact add_mem_add (hf j) (hg j)
  · intro hh
    rw [piPow, Fintype.mem_piFinset] at hh
    choose f hf g hg hfg using fun j ↦ mem_add.1 (hh j)
    refine mem_add.2 ⟨f, ?_, g, ?_, funext hfg⟩
    · exact Fintype.mem_piFinset.2 hf
    · exact Fintype.mem_piFinset.2 hg

private lemma piPow_sum {ι G : Type*} [AddCommGroup G] [DecidableEq G]
    (m : ℕ) (s : Finset ι) (f : ι → Finset G) :
    ∑ i ∈ s, piPow m (f i) = piPow m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [piPow_zero]
  | insert a t hat ih =>
    rw [sum_insert hat, sum_insert hat, ih, piPow_add]

private lemma le_of_pow_le_mul_pow {L R : ℕ} (hR : 0 < R) {C : ℝ}
    (h : ∀ m : ℕ, (L : ℝ) ^ m ≤ C * (R : ℝ) ^ m) : L ≤ R := by
  by_contra! hlt
  have hRL : (R : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hstep : 1 + (R : ℝ)⁻¹ ≤ (L : ℝ) / (R : ℝ) := by
    rw [le_div_iff₀ hRpos, add_mul, one_mul, inv_mul_cancel₀ hRpos.ne']
    exact hRL
  obtain ⟨m, hm⟩ := exists_nat_gt (C * (R : ℝ))
  have hinv_ge : (-2 : ℝ) ≤ (R : ℝ)⁻¹ := by linarith [inv_nonneg.2 hRpos.le]
  have hbern : 1 + (m : ℝ) * (R : ℝ)⁻¹ ≤ C := by
    calc
      1 + (m : ℝ) * (R : ℝ)⁻¹
        ≤ (1 + (R : ℝ)⁻¹) ^ m := one_add_mul_le_pow hinv_ge m
      _ ≤ ((L : ℝ) / (R : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hstep m
      _ = (L : ℝ) ^ m / (R : ℝ) ^ m := div_pow _ _ _
      _ ≤ C := (div_le_iff₀ (pow_pos hRpos m)).2 (h m)
  have hmul : (R : ℝ) + (m : ℝ) ≤ C * (R : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hbern hRpos.le
    rwa [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hRpos.ne', mul_one] at h1
  linarith

/-- Sharp multi-set Plünnecke–Ruzsa inequality (natural-number form): for `1 ≤ k` and nonempty
finite subsets `X` and `B₀, ..., B_{k-1}` of an abelian group,
`#(∑ i, B i) * #X ^ (k - 1) ≤ ∏ i, #(X + B i)`. -/
theorem card_sum_mul_pow_le_prod_card_add {k : ℕ} (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (B : Fin k → Finset G) (hX : X.Nonempty) (hB : ∀ i, (B i).Nonempty) :
    #(∑ i, B i) * #X ^ (k - 1) ≤ ∏ i, #(X + B i) := by
  have hRpos : 0 < ∏ i : Fin k, #(X + B i) :=
    prod_pos fun i _ ↦ (hX.add (hB i)).card_pos
  refine le_of_pow_le_mul_pow hRpos (C := ((k : ℝ) / (1 / 2)) ^ k) fun m ↦ ?_
  obtain ⟨X', _, hX'card, hX'sum⟩ :=
    exists_subset_card_add_sum_le hk (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (piPow m X) (fun i ↦ piPow m (B i))
      (nonempty_piPow m hX) (fun i ↦ nonempty_piPow m (hB i))
  have hXm_pos : (0 : ℝ) < #(piPow m X) :=
    Nat.cast_pos.2 (nonempty_piPow m hX).card_pos
  have hX'pos_real : (0 : ℝ) < #X' := by linarith
  have hX'ne : X'.Nonempty := card_pos.1 (Nat.cast_pos.1 hX'pos_real)
  have hsum_le : (#(∑ i : Fin k, B i) : ℝ) ^ m ≤ (#(X' + ∑ i : Fin k, piPow m (B i)) : ℝ) := by
    have hnat : #(∑ i : Fin k, B i) ^ m ≤ #(X' + ∑ i : Fin k, piPow m (B i)) := by
      rw [← card_piPow m (∑ i : Fin k, B i), ← piPow_sum]
      exact card_le_card_add_left hX'ne
    exact_mod_cast hnat
  have hXpow_pos : (0 : ℝ) < (#(piPow m X) : ℝ) ^ (k - 1) := pow_pos hXm_pos (k - 1)
  have hmul := (le_div_iff₀ hXpow_pos).1 (hsum_le.trans hX'sum)
  have hcast_X : ((#(piPow m X) : ℝ) ^ (k - 1)) = ((#X : ℝ) ^ (k - 1)) ^ m := by
    rw [card_piPow, Nat.cast_pow, pow_right_comm]
  have hcast_B : (∏ i : Fin k, (#(piPow m X + piPow m (B i)) : ℝ)) =
      ((∏ i : Fin k, #(X + B i) : ℕ) : ℝ) ^ m := by
    calc
      (∏ i : Fin k, (#(piPow m X + piPow m (B i)) : ℝ))
        = ∏ i : Fin k, ((#(X + B i) : ℝ) ^ m) := by
            refine prod_congr rfl fun i _ ↦ ?_
            rw [piPow_add, card_piPow, Nat.cast_pow]
      _ = (∏ i : Fin k, (#(X + B i) : ℝ)) ^ m := prod_pow _ _ _
      _ = ((∏ i : Fin k, #(X + B i) : ℕ) : ℝ) ^ m := by rw [Nat.cast_prod]
  rw [hcast_X, hcast_B] at hmul
  calc
    ((#(∑ i : Fin k, B i) * #X ^ (k - 1) : ℕ) : ℝ) ^ m
      = (#(∑ i : Fin k, B i) : ℝ) ^ m * ((#X : ℝ) ^ (k - 1)) ^ m := by
          push_cast
          rw [mul_pow]
    _ ≤ ((k : ℝ) / (1 / 2)) ^ k * ((∏ i : Fin k, #(X + B i) : ℕ) : ℝ) ^ m := hmul

/-- Sharp multi-set Plünnecke–Ruzsa inequality (real-division form): for `1 ≤ k` and nonempty
finite subsets `X` and `B₀, ..., B_{k-1}` of an abelian group,
`#(∑ i, B i) ≤ (∏ i, #(X + B i)) / #X ^ (k - 1)`. -/
theorem card_sum_le_prod_card_add_div_pow {k : ℕ} (hk : 1 ≤ k)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (B : Fin k → Finset G) (hX : X.Nonempty) (hB : ∀ i, (B i).Nonempty) :
    (#(∑ i, B i) : ℝ) ≤ (∏ i, (#(X + B i) : ℝ)) / (#X : ℝ) ^ (k - 1) := by
  have hXpos : (0 : ℝ) < (#X : ℝ) ^ (k - 1) :=
    pow_pos (Nat.cast_pos.2 hX.card_pos) (k - 1)
  rw [le_div_iff₀ hXpos]
  exact_mod_cast card_sum_mul_pow_le_prod_card_add hk X B hX hB

/-- Two-summand specialization of `Finset.card_sum_le_prod_card_add_div_pow`: for nonempty finite
subsets `X`, `B₁`, `B₂` of an abelian group,
`#(B₁ + B₂) ≤ #(X + B₁) * #(X + B₂) / #X`. -/
theorem card_add_le_mul_div_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B₁ B₂ : Finset G) (hX : X.Nonempty) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) :
    (#(B₁ + B₂) : ℝ) ≤ (#(X + B₁) : ℝ) * (#(X + B₂) : ℝ) / (#X : ℝ) := by
  have h := card_sum_le_prod_card_add_div_pow (by decide : 1 ≤ 2) X ![B₁, B₂] hX
    (Fin.forall_fin_two.2 ⟨hB₁, hB₂⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at h
  simpa using h

end Finset

end Papers.arxiv_2605_15727
