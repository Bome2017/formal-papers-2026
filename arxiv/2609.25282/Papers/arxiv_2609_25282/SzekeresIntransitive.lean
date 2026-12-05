module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Boundary
public import Papers.arxiv_2609_25282.Szekeres

import PaperLib.FieldTheory.Finite.CarlitzPermutation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intransitivity of the Szekeres Tournaments

Formalizes Proposition `\label{prop:Szekeres-intransitive}` (Ito 1982, `MScript35.tex` lines
528--532) in Section 3.4 of Štefan Gyürki, *"An infinite family of intransitive directed
strongly regular graphs with rank 6 Weisfeiler--Leman closure"* (`arXiv:2609.25282`), proved
under standard Lean axioms via Carlitz's theorem (`carlitz_zmod`), the stabilizer of `∞`
(`szekeresAffine`, `exists_eq_szekeresAffine_of_fix_infty`), and Ito's parity count
(`not_isVertexTransitive_szekeresTournament`).
-/

public section

namespace Papers.arxiv_2609_25282

open Digraph Finset Function

/-! ### 1. Carlitz's Theorem over `ZMod p` -/

/-- **Carlitz's theorem on `ZMod p`**: for every prime `p ≥ 5`, any bijection `f : ZMod p → ZMod p`
preserving `(x - y)^((p - 1) / 2)` is an affine map `f x = a * x + b` with `a ≠ 0`. -/
theorem carlitz_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {f : ZMod p → ZMod p} (hbij : Bijective f)
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x : ZMod p, f x = a * x + b :=
  FiniteField.exists_affine_of_bijective_sub_pow_half_eq (by omega) hbij hpow

/-! ### 2. Affine Automorphisms and the Stabilizer of `∞` in `Aut(S_p)` -/

section StabilizerOfInfty

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma eq_inl_zero_of_adj_infty {p : ℕ} {v : SzekeresVertex p}
    (hv : (szekeresTournament p).Adj (szekeresInfty p) v) : ∃ a : ZMod p, v = Sum.inl (a, 0) := by
  rcases v with ⟨a, j⟩ | ⟨⟩
  · rcases fin2_cases j with rfl | rfl; exacts [⟨a, rfl⟩, hv.elim]
  · exact hv.elim

private lemma eq_inl_one_of_adj_infty {p : ℕ} {v : SzekeresVertex p}
    (hv : (szekeresTournament p).Adj v (szekeresInfty p)) : ∃ a : ZMod p, v = Sum.inl (a, 1) := by
  rcases v with ⟨a, j⟩ | ⟨⟩
  · rcases fin2_cases j with rfl | rfl; exacts [hv.elim, ⟨a, rfl⟩]
  · exact hv.elim

private lemma mul_mem_szekeresCoset_iff {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {h : ZMod p} (hh : szekeresCoset p 0 h) (k : ZMod 4) (a : ZMod p) :
    szekeresCoset p k (h * a) ↔ szekeresCoset p k a := by
  have hhne : h ≠ 0 := hh.ne_zero hp8
  have h1 : szekeresCoset p 0 (1 : ZMod p) := ⟨1, by simp⟩
  have hinv : szekeresCoset p 0 h⁻¹ := by simpa using h1.div hp8 hh
  exact ⟨fun hha ↦ by simpa [← mul_assoc, inv_mul_cancel₀ hhne] using hinv.mul hp8 hha,
    fun ha ↦ by simpa using hh.mul hp8 ha⟩

/-- The affine automorphism `(a, i) ↦ (h * a + c, i)`, `∞ ↦ ∞` of `szekeresTournament p` for
`h ∈ H₄` and `c ∈ ZMod p`. -/
@[expose] def szekeresAffine (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {h : ZMod p}
    (hh : szekeresCoset p 0 h) (c : ZMod p) :
    (szekeresTournament p).Iso (szekeresTournament p) where
  toFun | Sum.inl (a, i) => Sum.inl (h * a + c, i) | Sum.inr () => Sum.inr ()
  invFun | Sum.inl (a, i) => Sum.inl (h⁻¹ * (a - c), i) | Sum.inr () => Sum.inr ()
  left_inv | Sum.inl (a, i) => by simp [inv_mul_cancel_left₀ (hh.ne_zero hp8)] | Sum.inr () => rfl
  right_inv | Sum.inl (a, i) => by simp [mul_inv_cancel_left₀ (hh.ne_zero hp8)] | Sum.inr () => rfl
  map_rel_iff' {u v} := by
    have hhne : h ≠ 0 := hh.ne_zero hp8
    have hmul : ∀ (k : ZMod 4) (a b : ZMod p),
        szekeresCoset p k (h * b + c - (h * a + c)) ↔ szekeresCoset p k (b - a) := fun k a b ↦ by
      rw [show h * b + c - (h * a + c) = h * (b - a) by ring, mul_mem_szekeresCoset_iff hp8 hh]
    have heq : ∀ a b : ZMod p, h * b + c = h * a + c ↔ b = a := fun a b ↦
      ⟨fun h0 ↦ mul_left_cancel₀ hhne (add_right_cancel h0), fun h0 ↦ h0 ▸ rfl⟩
    rcases u with ⟨a, i⟩ | ⟨⟩ <;> rcases v with ⟨b, j⟩ | ⟨⟩
    · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · change (szekeresTournament p).Adj (Sum.inl (h * a + c, 0)) (Sum.inl (h * b + c, 0)) ↔ _
        simp only [szekeresTournament_adj_zero_zero, hmul]
      · change (szekeresTournament p).Adj (Sum.inl (h * a + c, 0)) (Sum.inl (h * b + c, 1)) ↔ _
        simp only [szekeresTournament_adj_zero_one, heq, hmul]
      · change (szekeresTournament p).Adj (Sum.inl (h * a + c, 1)) (Sum.inl (h * b + c, 0)) ↔ _
        simp only [szekeresTournament_adj_one_zero, hmul]
      · change (szekeresTournament p).Adj (Sum.inl (h * a + c, 1)) (Sum.inl (h * b + c, 1)) ↔ _
        simp only [szekeresTournament_adj_one_one, hmul]
    · rcases fin2_cases i with rfl | rfl <;> rfl
    · rcases fin2_cases j with rfl | rfl <;> rfl
    · rfl

@[simp] theorem szekeresAffine_apply_inl (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {h : ZMod p} (hh : szekeresCoset p 0 h) (c a : ZMod p) (i : Fin 2) :
    szekeresAffine p hp8 hh c (Sum.inl (a, i)) = Sum.inl (h * a + c, i) := rfl

@[simp] theorem szekeresAffine_apply_infty (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {h : ZMod p} (hh : szekeresCoset p 0 h) (c : ZMod p) :
    szekeresAffine p hp8 hh c (szekeresInfty p) = szekeresInfty p := rfl

private def inftyCommonOut (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  #{z : ZMod p | (szekeresCoset p 0 (z - a) ∨ szekeresCoset p 1 (z - a)) ∧
    (szekeresCoset p 0 (z - b) ∨ szekeresCoset p 1 (z - b))}

private lemma inftyCommonOut_shift (p : ℕ) [NeZero p] (a b c : ZMod p) :
    inftyCommonOut p (a + c) (b + c) = inftyCommonOut p a b := by
  refine card_bij (fun z _ ↦ z - c) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun w hw ↦ ⟨w + c, ?_, add_sub_cancel_right w c⟩)
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rwa [show z - c - a = z - (a + c) by ring, show z - c - b = z - (b + c) by ring]
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rwa [show w + c - (a + c) = w - a by ring, show w + c - (b + c) = w - b by ring]

private lemma inftyCommonOut_comm (p : ℕ) [NeZero p] (a b : ZMod p) :
    inftyCommonOut p a b = inftyCommonOut p b a := by
  unfold inftyCommonOut; congr 1; ext z; simp [and_comm]

private lemma inftyCommonOut_eq_zero_sub (p : ℕ) [NeZero p] (a b : ZMod p) :
    inftyCommonOut p a b = inftyCommonOut p 0 (b - a) := by
  have := inftyCommonOut_shift p 0 (b - a) a; rwa [zero_add, sub_add_cancel] at this

private lemma inftyCommonOut_scale (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {h : ZMod p} (hh : szekeresCoset p 0 h) (a b : ZMod p) :
    inftyCommonOut p (h * a) (h * b) = inftyCommonOut p a b := by
  have hhne : h ≠ 0 := hh.ne_zero hp8
  have hrew : ∀ (k : ZMod 4) (z u : ZMod p),
      szekeresCoset p k (h⁻¹ * z - u) ↔ szekeresCoset p k (z - h * u) := fun k z u ↦ by
    rw [← mul_mem_szekeresCoset_iff hp8 hh k (h⁻¹ * z - u),
      show h * (h⁻¹ * z - u) = z - h * u by rw [mul_sub, mul_inv_cancel_left₀ hhne]]
  refine card_bij (fun z _ ↦ h⁻¹ * z) (fun z hz ↦ ?_)
    (fun _ _ _ _ heq ↦ mul_left_cancel₀ (inv_ne_zero hhne) heq)
    (fun w hw ↦ ⟨h * w, ?_, inv_mul_cancel_left₀ hhne w⟩)
  · simp only [mem_filter, mem_univ, true_and, hrew] at hz ⊢; exact hz
  · simp only [mem_filter, mem_univ, true_and, ← mul_sub,
      mul_mem_szekeresCoset_iff hp8 hh] at hw ⊢; exact hw

private lemma inftyCommonOut_zero_neg (p : ℕ) [NeZero p] (d : ZMod p) :
    inftyCommonOut p 0 d = inftyCommonOut p 0 (-d) := by
  have h1 := inftyCommonOut_shift p (-d) 0 d; rw [neg_add_cancel, zero_add] at h1
  rw [h1, inftyCommonOut_comm]

private lemma inftyCommonOut_eq_of_square (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {a b : ZMod p} (hab : szekeresCoset p 0 (b - a) ∨ szekeresCoset p 2 (b - a)) :
    inftyCommonOut p a b = inftyCommonOut p 0 1 := by
  rw [inftyCommonOut_eq_zero_sub]
  rcases hab with h0 | h2
  · simpa using inftyCommonOut_scale p hp8 h0 0 1
  · have hneg : szekeresCoset p 0 (-(b - a)) := by
      simpa [show (2 + 2 : ZMod 4) = 0 from rfl] using
        (szekeresCoset_add_two_neg p hp8 2 (b - a)).mpr h2
    rw [inftyCommonOut_zero_neg p (b - a)]; simpa using inftyCommonOut_scale p hp8 hneg 0 1

private lemma inftyCommonOut_eq_of_nonsquare (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {a b : ZMod p} (hab : szekeresCoset p 1 (b - a) ∨ szekeresCoset p 3 (b - a)) :
    inftyCommonOut p a b = inftyCommonOut p 0 2 := by
  have h2c : szekeresCoset p 1 (2 : ZMod p) := ⟨1, by simp [show (1 : ZMod 4).val = 1 from rfl]⟩
  have h2ne : (2 : ZMod p) ≠ 0 := h2c.ne_zero hp8
  rw [inftyCommonOut_eq_zero_sub]
  rcases hab with h1 | h3
  · have hdiv : szekeresCoset p 0 ((b - a) * 2⁻¹) := by simpa using h1.div hp8 h2c
    simpa [mul_assoc, inv_mul_cancel₀ h2ne] using inftyCommonOut_scale p hp8 hdiv 0 2
  · have hneg : szekeresCoset p 1 (-(b - a)) := by
      simpa [show (3 + 2 : ZMod 4) = 1 from rfl] using
        (szekeresCoset_add_two_neg p hp8 3 (b - a)).mpr h3
    have hdiv : szekeresCoset p 0 ((-(b - a)) * 2⁻¹) := by simpa using hneg.div hp8 h2c
    rw [inftyCommonOut_zero_neg p (b - a)]
    simpa [mul_assoc, inv_mul_cancel₀ h2ne] using inftyCommonOut_scale p hp8 hdiv 0 2

private lemma disjoint_coset_pair {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) (f : ZMod p → ZMod p)
    (i₁ j₁ i₂ j₂ : ZMod 4) (h11 : i₁ ≠ i₂) (h12 : i₁ ≠ j₂) (h21 : j₁ ≠ i₂) (h22 : j₁ ≠ j₂) :
    Disjoint (univ.filter fun x : ZMod p ↦ szekeresCoset p i₁ (f x) ∨ szekeresCoset p j₁ (f x))
      (univ.filter fun x : ZMod p ↦ szekeresCoset p i₂ (f x) ∨ szekeresCoset p j₂ (f x)) :=
  disjoint_left.mpr fun _ hA hB ↦ by
    simp only [mem_filter, mem_univ, true_and] at hA hB
    rcases hA with ha | ha <;> rcases hB with hb | hb
    · exact h11 (szekeresCoset.eq_of_mem hp8 ha hb)
    · exact h12 (szekeresCoset.eq_of_mem hp8 ha hb)
    · exact h21 (szekeresCoset.eq_of_mem hp8 ha hb)
    · exact h22 (szekeresCoset.eq_of_mem hp8 ha hb)

private lemma card_filter_coset_or (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {i j : ZMod 4} (hij : i ≠ j) :
    #{x : ZMod p | szekeresCoset p i x ∨ szekeresCoset p j x} = (p - 1) / 2 := by
  have hd : Disjoint (univ.filter (szekeresCoset p i)) (univ.filter (szekeresCoset p j)) :=
    disjoint_left.mpr fun _ hi hj ↦
      hij (szekeresCoset.eq_of_mem hp8 (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hu : univ.filter (fun x : ZMod p ↦ szekeresCoset p i x ∨ szekeresCoset p j x) =
      univ.filter (szekeresCoset p i) ∪ univ.filter (szekeresCoset p j) := by ext x; simp
  rw [hu, card_union_of_disjoint hd, card_filter_szekeresCoset p hp8 i,
    card_filter_szekeresCoset p hp8 j]; omega

private lemma inftyCommonOut_zero_one_ne_two (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    inftyCommonOut p 0 1 ≠ inftyCommonOut p 0 2 := by
  let S : Finset (ZMod p) := univ.filter fun x ↦ szekeresCoset p 0 x ∨ szekeresCoset p 1 x
  have hsum_lhs : ∑ b ∈ univ.erase (0 : ZMod p), inftyCommonOut p 0 b =
      ((p - 1) / 2) * ((p - 1) / 2 - 1) := by
    have hrew : ∀ b ∈ univ.erase (0 : ZMod p), inftyCommonOut p 0 b =
        ∑ z ∈ S, if z - b ∈ S then 1 else 0 := fun b _ ↦ by
      unfold inftyCommonOut; rw [card_filter, sum_filter]; refine sum_congr rfl fun z _ ↦ ?_
      simp only [S, mem_filter, mem_univ, true_and, sub_zero]
      by_cases h1 : szekeresCoset p 0 z ∨ szekeresCoset p 1 z <;>
        by_cases h2 : szekeresCoset p 0 (z - b) ∨ szekeresCoset p 1 (z - b) <;> simp [h1, h2]
    rw [sum_congr rfl hrew, sum_comm]
    have hinner : ∀ z ∈ S, ∑ b ∈ univ.erase (0 : ZMod p), (if z - b ∈ S then 1 else 0) =
        #S - 1 := fun z hz ↦ by
      rw [← card_filter, ← card_erase_of_mem hz]
      refine card_bij (fun b _ ↦ z - b) (fun b hb ↦ by
        simp only [mem_filter, mem_erase] at hb ⊢
        exact ⟨fun h0 ↦ hb.1.1 (sub_eq_self.mp h0), hb.2⟩) (fun _ _ _ _ h ↦ sub_right_inj.mp h)
        (fun w hw ↦ ⟨z - w, ?_, sub_sub_cancel z w⟩)
      simp only [mem_erase, mem_filter] at hw ⊢
      exact ⟨⟨sub_ne_zero.mpr hw.1.symm, mem_univ _⟩, by simpa using hw.2⟩
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul, card_filter_coset_or p hp8 (by decide)]
  have hsum_rhs : ∑ b ∈ univ.erase (0 : ZMod p), inftyCommonOut p 0 b =
      ((p - 1) / 2) * (inftyCommonOut p 0 1 + inftyCommonOut p 0 2) := by
    let Q := univ.filter fun x : ZMod p ↦ szekeresCoset p 0 x ∨ szekeresCoset p 2 x
    let N := univ.filter fun x : ZMod p ↦ szekeresCoset p 1 x ∨ szekeresCoset p 3 x
    have hunion : univ.erase (0 : ZMod p) = Q ∪ N := by
      ext x; simp only [Q, N, mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
      refine ⟨fun hx ↦ ?_, by rintro ((h | h) | (h | h)) <;> exact h.ne_zero hp8⟩
      obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
      rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> tauto
    have hdisj : Disjoint Q N :=
      disjoint_coset_pair hp8 (fun x ↦ x) 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    have hQ : ∑ b ∈ Q, inftyCommonOut p 0 b = #Q * inftyCommonOut p 0 1 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun b hb ↦ inftyCommonOut_eq_of_square p hp8 (by simpa [Q] using hb)
    have hN : ∑ b ∈ N, inftyCommonOut p 0 b = #N * inftyCommonOut p 0 2 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun b hb ↦ inftyCommonOut_eq_of_nonsquare p hp8 (by simpa [N] using hb)
    rw [hunion, sum_union hdisj, hQ, hN,
      card_filter_coset_or p hp8 (by decide : (0 : ZMod 4) ≠ 2),
      card_filter_coset_or p hp8 (by decide : (1 : ZMod 4) ≠ 3), ← mul_add]
  have hsum_eq : inftyCommonOut p 0 1 + inftyCommonOut p 0 2 = (p - 1) / 2 - 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < (p - 1) / 2) (hsum_rhs.symm.trans hsum_lhs)
  omega

private lemma inftyCommonOut_eq_zero_one_iff (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {k : ZMod 4} {d : ZMod p} (hk : szekeresCoset p k d) :
    inftyCommonOut p 0 d = inftyCommonOut p 0 1 ↔ k = 0 ∨ k = 2 := by
  have hne01 := inftyCommonOut_zero_one_ne_two p hp8
  have hd : szekeresCoset p k (d - 0) := by simpa using hk
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · exact iff_of_true (inftyCommonOut_eq_of_square p hp8 (Or.inl hd)) (Or.inl rfl)
  · exact iff_of_false (fun h ↦
      hne01 ((inftyCommonOut_eq_of_nonsquare p hp8 (Or.inl hd)).symm.trans h).symm) (by decide)
  · exact iff_of_true (inftyCommonOut_eq_of_square p hp8 (Or.inr hd)) (Or.inr rfl)
  · exact iff_of_false (fun h ↦
      hne01 ((inftyCommonOut_eq_of_nonsquare p hp8 (Or.inr hd)).symm.trans h).symm) (by decide)

private lemma pow_half_of_szekeresCoset {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {k : ZMod 4} {a : ZMod p} (ha : szekeresCoset p k a) :
    a ^ ((p - 1) / 2) = (-1 : ZMod p) ^ k.val := by
  rcases ha with ⟨x, rfl⟩
  rw [mul_pow, ← pow_mul, mul_comm k.val, pow_mul, two_pow_sub_one_div_two p hp8,
    ← pow_mul, show 4 * ((p - 1) / 2) = 2 * (p - 1) by omega, pow_mul',
    ZMod.pow_card_sub_one_eq_one x.ne_zero, one_pow, mul_one]

private lemma translate_coset_pair_eq_implies_eq {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {a b : ZMod p}
    (h : ∀ x : ZMod p, (szekeresCoset p 0 (x - a) ∨ szekeresCoset p 3 (x - a)) ↔
      (szekeresCoset p 0 (x - b) ∨ szekeresCoset p 3 (x - b))) : a = b := by
  by_contra hab
  let d : ZMod p := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let T : ZMod p → Prop := fun y ↦ szekeresCoset p 0 y ∨ szekeresCoset p 3 y
  have hstep : ∀ y : ZMod p, T y ↔ T (y + d) := fun y ↦ by
    simpa [T, d, show y + a - b = y + (a - b) by ring] using h (y + a)
  have hind : ∀ n : ℕ, T 0 ↔ T ((n : ZMod p) * d) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.trans (hstep _)
  have hT0 : ¬ T 0 := by simp [T, hp8]
  have hn : ((d⁻¹ : ZMod p).val : ZMod p) * d = 1 := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hd]
  exact hT0 ((hind (d⁻¹ : ZMod p).val).mpr (hn ▸ (Or.inl ⟨1, by simp⟩ : T 1)))

/-- Every automorphism of `szekeresTournament p` fixing `∞` is an affine automorphism
`szekeresAffine p hp8 hh c` for some `h ∈ H₄` and `c ∈ ZMod p`. -/
theorem exists_eq_szekeresAffine_of_fix_infty (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (σ : (szekeresTournament p).Iso (szekeresTournament p))
    (hfix : σ (szekeresInfty p) = szekeresInfty p) :
    ∃ (h : ZMod p) (hh : szekeresCoset p 0 h) (c : ZMod p), σ = szekeresAffine p hp8 hh c := by
  have hzero_layer : ∀ τ : (szekeresTournament p).Iso (szekeresTournament p),
      τ (szekeresInfty p) = szekeresInfty p →
      ∀ a : ZMod p, ∃ b : ZMod p, τ (Sum.inl (a, 0)) = Sum.inl (b, 0) := fun τ hτ a ↦
    eq_inl_zero_of_adj_infty (by rw [← hτ, τ.map_rel_iff]; exact trivial)
  choose f hf using hzero_layer σ hfix
  have hfbij : Bijective f := ⟨fun a₁ a₂ h ↦ by
    have : σ (Sum.inl (a₁, 0)) = σ (Sum.inl (a₂, 0)) := by rw [hf, hf, h]
    simpa using σ.injective this,
    fun b ↦ by
      obtain ⟨a, ha⟩ := hzero_layer σ.symm (by simpa using congrArg σ.symm hfix.symm) b
      have h1 : σ (Sum.inl (a, 0)) = Sum.inl (b, 0) := by rw [← ha, σ.apply_symm_apply]
      rw [hf] at h1; exact ⟨a, by simpa using h1⟩⟩
  have hfadj : ∀ a b : ZMod p,
      (szekeresCoset p 0 (f b - f a) ∨ szekeresCoset p 1 (f b - f a)) ↔
        (szekeresCoset p 0 (b - a) ∨ szekeresCoset p 1 (b - a)) := fun a b ↦ by
    simpa [hf] using σ.map_rel_iff (a := Sum.inl (a, 0)) (b := Sum.inl (b, 0))
  have hfcommon : ∀ a b : ZMod p,
      inftyCommonOut p 0 (f b - f a) = inftyCommonOut p 0 (b - a) := fun a b ↦ by
    rw [← inftyCommonOut_eq_zero_sub p (f a) (f b), ← inftyCommonOut_eq_zero_sub p a b]
    exact (card_bij (fun z _ ↦ f z) (fun z hz ↦ by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨(hfadj a z).mpr hz.1, (hfadj b z).mpr hz.2⟩) (fun _ _ _ _ h ↦ hfbij.injective h)
      (fun w hw ↦ let ⟨z, hz⟩ := hfbij.surjective w; ⟨z, by
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact ⟨(hfadj a z).mp (hz ▸ hw.1), (hfadj b z).mp (hz ▸ hw.2)⟩, hz⟩)).symm
  have hfpow : ∀ a b : ZMod p,
      (f b - f a) ^ ((p - 1) / 2) = (b - a) ^ ((p - 1) / 2) := fun a b ↦ by
    by_cases hab : b = a
    · subst hab; simp
    · obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 (sub_ne_zero.mpr hab)
      obtain ⟨k', hk', _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8
        (sub_ne_zero.mpr fun h ↦ hab (hfbij.injective h))
      have hiff : (k' = 0 ∨ k' = 2) ↔ (k = 0 ∨ k = 2) := by
        rw [← inftyCommonOut_eq_zero_one_iff p hp8 hk',
          ← inftyCommonOut_eq_zero_one_iff p hp8 hk, hfcommon a b]
      rw [pow_half_of_szekeresCoset hp8 hk, pow_half_of_szekeresCoset hp8 hk']
      rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
        rcases zmod4_cases k' with rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert hiff; decide) |
          norm_num [ZMod.val_zero, show (1 : ZMod 4).val = 1 from rfl,
            show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  obtain ⟨h, c, _, hfa⟩ :=
    carlitz_zmod (by have := (Fact.out : p.Prime).two_le; omega) hfbij (fun x y ↦ hfpow y x)
  have hh0 : szekeresCoset p 0 h :=
    (by simpa [hfa] using (hfadj 0 1).mpr (Or.inl ⟨1, by simp⟩) :
      szekeresCoset p 0 h ∨ szekeresCoset p 1 h).elim id fun h1 ↦ False.elim <| by
        have hneg := pow_half_of_szekeresCoset hp8 h1
        rw [(by simpa [hfa] using hfpow 0 1 : h ^ ((p - 1) / 2) = 1),
          show (1 : ZMod 4).val = 1 from rfl, pow_one] at hneg
        have h2c : szekeresCoset p 1 (2 : ZMod p) :=
          ⟨1, by simp [show (1 : ZMod 4).val = 1 from rfl]⟩
        exact h2c.ne_zero hp8 (by linear_combination hneg)
  refine ⟨h, hh0, c, ?_⟩
  let τ := szekeresAffine p hp8 hh0 c; let ρ := σ.trans τ.symm
  suffices hρ : ∀ v : SzekeresVertex p, ρ v = v by ext v; simpa [ρ] using congrArg τ (hρ v)
  have hρ_inf : ρ (szekeresInfty p) = szekeresInfty p := by
    change τ.symm (σ (szekeresInfty p)) = _
    rw [hfix, ← szekeresAffine_apply_infty p hp8 hh0 c]; exact τ.symm_apply_apply _
  have hρ_zero : ∀ a : ZMod p, ρ (Sum.inl (a, 0)) = Sum.inl (a, 0) := fun a ↦ by
    change τ.symm (σ (Sum.inl (a, 0))) = Sum.inl (a, 0)
    rw [hf, hfa]; exact τ.symm_apply_apply (Sum.inl (a, 0))
  rintro (⟨a, i⟩ | ⟨⟩)
  · rcases fin2_cases i with rfl | rfl
    · exact hρ_zero a
    · obtain ⟨b, h1⟩ := eq_inl_one_of_adj_infty (by
        rw [← hρ_inf, ρ.map_rel_iff]; exact trivial :
        (szekeresTournament p).Adj (ρ (Sum.inl (a, 1))) (szekeresInfty p))
      have hab : a = b := translate_coset_pair_eq_implies_eq hp8 fun x ↦ by
        have := ρ.map_rel_iff (a := Sum.inl (a, 1)) (b := Sum.inl (x, 0))
        rw [h1, hρ_zero x] at this; simpa using this.symm
      rw [h1, hab]
  · exact hρ_inf

end StabilizerOfInfty

/-! ### 3. Intransitivity of `S_p` for Prime `p ≡ 5 (mod 8)`, `p ≥ 13` -/

section Intransitivity

private lemma coset_inv_sub_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {i a b : ZMod 4} {y : ZMod p} (hy : szekeresCoset p i y)
    (hy1 : szekeresCoset p a (y - 1) ∨ szekeresCoset p b (y - 1)) :
    szekeresCoset p (-i) y⁻¹ ∧
      (szekeresCoset p (-i + 2 + a) (y⁻¹ - 1) ∨ szekeresCoset p (-i + 2 + b) (y⁻¹ - 1)) := by
  have h1c : szekeresCoset p 0 (1 : ZMod p) := ⟨1, by simp⟩
  have hinv : szekeresCoset p (-i) y⁻¹ := by simpa using h1c.div hp8 hy
  have hneg : szekeresCoset p (-i + 2) (-y⁻¹) := (szekeresCoset_add_two_neg p hp8 (-i) y⁻¹).mpr hinv
  have hrel : y⁻¹ - 1 = (-y⁻¹) * (y - 1) := by field_simp [hy.ne_zero hp8]; ring
  exact ⟨hinv, hy1.elim (fun h ↦ Or.inl (hrel ▸ hneg.mul hp8 h))
    (fun h ↦ Or.inr (hrel ▸ hneg.mul hp8 h))⟩

private def cosetPairFilter (p : ℕ) [NeZero p] (i a b : ZMod 4) : Finset (ZMod p) :=
  univ.filter fun y ↦ szekeresCoset p i y ∧ (szekeresCoset p a (y - 1) ∨ szekeresCoset p b (y - 1))

private lemma card_filter_coset_sub_one_sum (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    #(cosetPairFilter p 1 0 1) + #(cosetPairFilter p 3 0 3) = (p - 1) / 4 := by
  have hinv_bij : #(cosetPairFilter p 1 0 1) = #(cosetPairFilter p 3 1 2) :=
    card_bij (fun y _ ↦ y⁻¹) (fun y hy ↦ by
      simp only [cosetPairFilter, mem_filter, mem_univ, true_and] at hy ⊢
      have hc := coset_inv_sub_one hp8 hy.1 hy.2
      rwa [show (-1 : ZMod 4) = 3 from rfl, show (3 + 2 + 0 : ZMod 4) = 1 from rfl,
        show (3 + 2 + 1 : ZMod 4) = 2 from rfl] at hc) (fun _ _ _ _ h ↦ inv_injective h)
      (fun z hz ↦ ⟨z⁻¹, by
        simp only [cosetPairFilter, mem_filter, mem_univ, true_and] at hz ⊢
        have hc := coset_inv_sub_one hp8 hz.1 hz.2
        rwa [show (-3 : ZMod 4) = 1 from rfl, show (1 + 2 + 1 : ZMod 4) = 0 from rfl,
          show (1 + 2 + 2 : ZMod 4) = 1 from rfl] at hc, inv_inv z⟩)
  rw [hinv_bij]
  have hdisj : Disjoint (cosetPairFilter p 3 1 2) (cosetPairFilter p 3 0 3) :=
    (disjoint_coset_pair hp8 (· - 1) 1 2 0 3 (by decide) (by decide) (by decide) (by decide)).mono
      (fun z hz ↦ by simp only [cosetPairFilter, mem_filter, mem_univ,
        true_and] at hz ⊢; exact hz.2)
      (fun z hz ↦ by simp only [cosetPairFilter, mem_filter, mem_univ,
        true_and] at hz ⊢; exact hz.2)
  have hunion : cosetPairFilter p 3 1 2 ∪ cosetPairFilter p 3 0 3 =
    univ.filter (szekeresCoset p 3) := by
    ext z; simp only [cosetPairFilter, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hz3 ↦ ?_⟩
    have hz1 : z - 1 ≠ 0 := fun h0 ↦ (by decide : (3 : ZMod 4) ≠ 0)
      (szekeresCoset.eq_of_mem hp8 (sub_eq_zero.mp h0 ▸ hz3) ⟨1, by simp⟩)
    obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hz1
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> tauto
  rw [← card_union_of_disjoint hdisj, hunion, card_filter_szekeresCoset p hp8 3]

private lemma coset_two_ne_zero_three {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {x : ZMod p}
    (h2 : szekeresCoset p 2 x) (hx : x = 0 ∨ szekeresCoset p 0 x ∨ szekeresCoset p 3 x) :
    False := by
  rcases hx with rfl | h0 | h3
  · exact not_szekeresCoset_zero p hp8 2 h2
  · exact (by decide : (2 : ZMod 4) ≠ 0) (szekeresCoset.eq_of_mem hp8 h2 h0)
  · exact (by decide : (2 : ZMod 4) ≠ 3) (szekeresCoset.eq_of_mem hp8 h2 h3)

private lemma stab_fix_infty_of_fix_00_01 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    (τ : (szekeresTournament p).Iso (szekeresTournament p))
    (hτ_inf : τ (szekeresInfty p) = Sum.inl (0, 0))
    (hτ_00 : τ (Sum.inl (0, 0)) = Sum.inl (0, 1))
    (ψ : (szekeresTournament p).Iso (szekeresTournament p))
    (hψ00 : ψ (Sum.inl (0, 0)) = Sum.inl (0, 0))
    (hψ01 : ψ (Sum.inl (0, 1)) = Sum.inl (0, 1)) : ψ (szekeresInfty p) = szekeresInfty p := by
  classical
  let P (u v : SzekeresVertex p) : Finset (Equiv.Perm (SzekeresVertex p)) := univ.filter fun σ ↦
    (∀ x y, (szekeresTournament p).Adj (σ x) (σ y) ↔ (szekeresTournament p).Adj x y) ∧
      σ u = u ∧ σ v = v
  have hsub : P (szekeresInfty p) (Sum.inl (0, 0)) ⊆ P (Sum.inl (0, 0)) (Sum.inl (0, 1)) :=
    fun σ hσ ↦ by
      simp only [P, mem_filter, mem_univ, true_and] at hσ ⊢
      let eσ : (szekeresTournament p).Iso (szekeresTournament p) := ⟨σ, fun {u v} ↦ hσ.1 u v⟩
      obtain ⟨_, _, c, hfeq⟩ := exists_eq_szekeresAffine_of_fix_infty p hp8 eσ hσ.2.1
      have hc0 : c = 0 := by
        have h00 : eσ (Sum.inl (0, 0)) = Sum.inl (0, 0) := hσ.2.2
        rw [hfeq, szekeresAffine_apply_inl, mul_zero, zero_add] at h00; simpa using h00
      exact ⟨hσ.1, hσ.2.2, by
        change eσ (Sum.inl (0, 1)) = Sum.inl (0, 1)
        rw [hfeq, hc0, szekeresAffine_apply_inl, mul_zero, add_zero]⟩
  have hconj : ∀ (η : (szekeresTournament p).Iso (szekeresTournament p))
      {u₁ v₁ u₂ v₂ : SzekeresVertex p}, η u₁ = u₂ → η v₁ = v₂ →
      ∀ σ ∈ P u₁ v₁, η.toEquiv.symm.trans (σ.trans η.toEquiv) ∈ P u₂ v₂ :=
    fun η u₁ v₁ u₂ v₂ hu hv σ hσ ↦ by
      simp only [P, mem_filter, mem_univ, true_and] at hσ ⊢
      exact ⟨fun x y ↦ η.map_rel_iff.trans ((hσ.1 _ _).trans η.symm.map_rel_iff),
        by change η (σ (η.symm u₂)) = _; rw [← hu, η.symm_apply_apply, hσ.2.1, hu],
        by change η (σ (η.symm v₂)) = _; rw [← hv, η.symm_apply_apply, hσ.2.2, hv]⟩
  have hcard : #(P (szekeresInfty p) (Sum.inl (0, 0))) = #(P (Sum.inl (0, 0)) (Sum.inl (0, 1))) :=
    card_bij (fun σ _ ↦ τ.toEquiv.symm.trans (σ.trans τ.toEquiv)) (hconj τ hτ_inf hτ_00)
      (fun _ _ _ _ h ↦ Equiv.ext fun w ↦ by
        have hw := Equiv.congr_fun h (τ.toEquiv w); simp only [Equiv.trans_apply] at hw
        rw [τ.toEquiv.symm_apply_apply] at hw; exact τ.toEquiv.injective hw)
      (fun ρ hρ ↦ ⟨τ.toEquiv.trans (ρ.trans τ.toEquiv.symm), hconj τ.symm
        (by rw [← hτ_inf, τ.symm_apply_apply]) (by rw [← hτ_00, τ.symm_apply_apply]) ρ hρ,
        by ext w; simp⟩)
  have hmem : ψ.toEquiv ∈ P (szekeresInfty p) (Sum.inl (0, 0)) := by
    rw [eq_of_subset_of_card_le hsub hcard.ge]
    exact mem_filter.mpr ⟨mem_univ _, fun _ _ ↦ ψ.map_rel_iff, hψ00, hψ01⟩
  exact (mem_filter.mp hmem).2.2.1

/-- **Proposition `prop:Szekeres-intransitive` (Ito 1982, `MScript35.tex` lines 528--532)**:
for every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, the Szekeres tournament `S_p` is not
vertex-transitive. -/
theorem not_isVertexTransitive_szekeresTournament (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hp13 : 13 ≤ p) : ¬ (szekeresTournament p).IsVertexTransitive := by
  classical
  intro htrans
  obtain ⟨β, hβ⟩ := htrans (szekeresInfty p) (Sum.inl (0, 0))
  obtain ⟨a₀, ha₀⟩ := eq_inl_zero_of_adj_infty
    (by rw [← β.symm_apply_apply (szekeresInfty p), hβ, β.symm.map_rel_iff]; exact Or.inl rfl :
      (szekeresTournament p).Adj (szekeresInfty p) (β.symm (Sum.inl (0, 1))))
  let τ := (szekeresTranslation p a₀).trans β
  have hτ_inf : τ (szekeresInfty p) = Sum.inl (0, 0) := by
    change β (szekeresTranslation p a₀ (szekeresInfty p)) = _
    rw [szekeresTranslation_apply_infty, hβ]
  have hτ_00 : τ (Sum.inl (0, 0)) = Sum.inl (0, 1) := by
    change β (szekeresTranslation p a₀ (Sum.inl (0, 0))) = _
    rw [szekeresTranslation_apply_inl, zero_add, ← ha₀, β.apply_symm_apply]
  obtain ⟨h₀, hh₀_mem, hh₀_ne1⟩ : ∃ h₀ : ZMod p, szekeresCoset p 0 h₀ ∧ h₀ ≠ 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
      (by rw [card_filter_szekeresCoset p hp8 0]; omega : 1 < #(univ.filter (szekeresCoset p 0)))
    exact if hx1 : x = 1 then ⟨y, (mem_filter.mp hy).2, fun hy1 ↦ hxy (hx1.trans hy1.symm)⟩
      else ⟨x, (mem_filter.mp hx).2, hx1⟩
  let φ₀ := szekeresAffine p hp8 hh₀_mem 0; let ψ := τ.symm.trans (φ₀.trans τ)
  have hψ_00 : ψ (Sum.inl (0, 0)) = Sum.inl (0, 0) := by
    change τ (φ₀ (τ.symm (Sum.inl (0, 0)))) = _
    rw [← hτ_inf, τ.symm_apply_apply, szekeresAffine_apply_infty, hτ_inf]
  have hψ_01 : ψ (Sum.inl (0, 1)) = Sum.inl (0, 1) := by
    change τ (φ₀ (τ.symm (Sum.inl (0, 1)))) = _
    rw [← hτ_00, τ.symm_apply_apply, szekeresAffine_apply_inl, mul_zero, add_zero, hτ_00]
  have hψ_inf : ψ (szekeresInfty p) = szekeresInfty p :=
    stab_fix_infty_of_fix_00_01 hp8 τ hτ_inf hτ_00 ψ hψ_00 hψ_01
  obtain ⟨h₁, hh₁, c₁, hψ_eq⟩ := exists_eq_szekeresAffine_of_fix_infty p hp8 ψ hψ_inf
  have hc₁ : c₁ = 0 := by simpa [hψ_eq] using hψ_00
  have hh₁_ne1 : h₁ ≠ 1 := fun h1 ↦ by
    have hψ_id : ∀ v, ψ v = v := fun v ↦ by
      rw [hψ_eq, hc₁]; rcases v with ⟨a, i⟩ | ⟨⟩; exacts [by simp [h1],
        szekeresAffine_apply_infty ..]
    exact hh₀_ne1 (by simpa [φ₀, ψ] using congrArg τ.symm (hψ_id (τ (Sum.inl (1, 0)))))
  have hτ_01 : τ (Sum.inl (0, 1)) = szekeresInfty p := by
    rcases h : τ (Sum.inl (0, 1)) with ⟨a, i⟩ | ⟨⟩
    · exfalso
      have hfix01 : ψ (τ (Sum.inl (0, 1))) = τ (Sum.inl (0, 1)) := by
        change τ (φ₀ (τ.symm (τ (Sum.inl (0, 1))))) = _
        rw [τ.symm_apply_apply, szekeresAffine_apply_inl, mul_zero, add_zero]
      rw [h, hψ_eq, hc₁, szekeresAffine_apply_inl, add_zero] at hfix01
      have ha0 : a = 0 := (mul_eq_zero.mp (by
        linear_combination (by simpa using hfix01 : h₁ * a = a) : (h₁ - 1) * a = 0)).resolve_left
        (sub_ne_zero.mpr hh₁_ne1)
      subst ha0; rcases fin2_cases i with rfl | rfl
      · exact absurd (τ.injective (h.trans hτ_inf.symm)) (by simp [szekeresInfty_def])
      · exact absurd (τ.injective (h.trans hτ_00.symm)) (by simp)
    · rfl
  have h1c : szekeresCoset p 0 (1 : ZMod p) := ⟨1, by simp⟩
  have hτ_O0 : ∃ h : ZMod p, szekeresCoset p 0 h ∧ τ (Sum.inl (1, 0)) = Sum.inl (h, 0) := by
    obtain ⟨h, hv⟩ := eq_inl_zero_of_adj_infty (by
      rw [← hτ_01, τ.map_rel_iff]; simp [h1c] :
      (szekeresTournament p).Adj (szekeresInfty p) (τ (Sum.inl (1, 0))))
    have h1 : (szekeresTournament p).Adj (Sum.inl (0, 0)) (Sum.inl (h, 0)) := by
      rw [← hv, ← hτ_inf, τ.map_rel_iff]; exact trivial
    have h2 : (szekeresTournament p).Adj (Sum.inl (0, 1)) (Sum.inl (h, 0)) := by
      rw [← hv, ← hτ_00, τ.map_rel_iff]; simp [h1c]
    simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_one_zero, sub_zero] at h1 h2
    exact ⟨h, h1.elim id fun h1' ↦ h2.resolve_right fun h3' ↦
      (by decide : (1 : ZMod 4) ≠ 3) (szekeresCoset.eq_of_mem hp8 h1' h3'), hv⟩
  obtain ⟨h, hh, hτ_10⟩ := hτ_O0
  let ρ := τ.trans (szekeresAffine p hp8 hh 0).symm
  have hρ_eq : ∀ u v : SzekeresVertex p, τ u = szekeresAffine p hp8 hh 0 v → ρ u = v := fun u v h ↦
    by change (szekeresAffine p hp8 hh 0).symm (τ u) = v; rw [h]
       exact (szekeresAffine ..).symm_apply_apply v
  have hρ_10 : ρ (Sum.inl (1, 0)) = Sum.inl (1, 0) := hρ_eq _ _ (by simp [hτ_10])
  have hρ_inf : ρ (szekeresInfty p) = Sum.inl (0, 0) := hρ_eq _ _ (by simp [hτ_inf])
  have hρ_00 : ρ (Sum.inl (0, 0)) = Sum.inl (0, 1) := hρ_eq _ _ (by simp [hτ_00])
  have hρ_01 : ρ (Sum.inl (0, 1)) = szekeresInfty p := hρ_eq _ _ (by simp [hτ_01])
  have hρ_O1 : ∀ y : ZMod p, szekeresCoset p 1 y →
      ∃ z : ZMod p, szekeresCoset p 3 z ∧ ρ (Sum.inl (y, 0)) = Sum.inl (z, 1) := fun y hy1 ↦ by
    have hneg : szekeresCoset p 3 (-y) := by
      simpa [show (1 + 2 : ZMod 4) = 3 from rfl] using (szekeresCoset_add_two_neg p hp8 1 y).mpr hy1
    obtain ⟨z, hz⟩ := eq_inl_one_of_adj_infty (by
      rw [← hρ_01, ρ.map_rel_iff]; simp [hneg] :
      (szekeresTournament p).Adj (ρ (Sum.inl (y, 0))) (szekeresInfty p))
    have h1 : (szekeresTournament p).Adj (Sum.inl (0, 0)) (Sum.inl (z, 1)) := by
      rw [← hz, ← hρ_inf, ρ.map_rel_iff]; exact trivial
    have h2 : (szekeresTournament p).Adj (Sum.inl (0, 1)) (Sum.inl (z, 1)) := by
      rw [← hz, ← hρ_00, ρ.map_rel_iff]; simp [hy1]
    simp only [szekeresTournament_adj_zero_one, szekeresTournament_adj_one_one, sub_zero] at h1 h2
    exact h2.elim (fun h2' ↦ (coset_two_ne_zero_three hp8 h2' h1).elim) (fun h3' ↦ ⟨z, h3', hz⟩)
  have hρ_U3_symm : ∀ z : ZMod p, szekeresCoset p 3 z →
      ∃ y : ZMod p, szekeresCoset p 1 y ∧ ρ.symm (Sum.inl (z, 1)) = Sum.inl (y, 0) := fun z hz3 ↦ by
    obtain ⟨y, hy⟩ := eq_inl_zero_of_adj_infty (by
      rw [← ρ.symm_apply_apply (szekeresInfty p), hρ_inf, ρ.symm.map_rel_iff]; simp [hz3] :
      (szekeresTournament p).Adj (szekeresInfty p) (ρ.symm (Sum.inl (z, 1))))
    have h2 : (szekeresTournament p).Adj (Sum.inl (0, 0)) (Sum.inl (y, 0)) := by
      rw [← hy, ← ρ.symm_apply_apply (Sum.inl (0, 0)), hρ_00, ρ.symm.map_rel_iff]; simp [hz3]
    have h3 : (szekeresTournament p).Adj (Sum.inl (y, 0)) (Sum.inl (0, 1)) := by
      rw [← hy, ← ρ.symm_apply_apply (Sum.inl (0, 1)), hρ_01, ρ.symm.map_rel_iff]; exact trivial
    simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_zero_one,
      sub_zero, zero_sub] at h2 h3
    exact h2.elim (fun h0' ↦ (coset_two_ne_zero_three hp8 (by
      simpa [show (0 + 2 : ZMod 4) =
        2 from rfl] using (szekeresCoset_add_two_neg p hp8 0 y).mpr h0')
      (by simpa [eq_comm] using h3)).elim) (fun h1' ↦ ⟨y, h1', hy⟩)
  have hcount_eq : #(cosetPairFilter p 1 0 1) = #(cosetPairFilter p 3 0 3) := by
    let g : ZMod p → ZMod p := fun y ↦
      match ρ (Sum.inl (y, 0)) with | Sum.inl (z, _) => z | Sum.inr () => 0
    have hg : ∀ y z : ZMod p, ρ (Sum.inl (y, 0)) = Sum.inl (z, 1) → g y = z := fun y z hy ↦ by
      dsimp only [g]; rw [hy]
    refine card_bij (fun y _ ↦ g y) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun z hz ↦ ?_)
    · simp only [cosetPairFilter, mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨z, hz3, hρy⟩ := hρ_O1 y hy.1
      have hadj : (szekeresTournament p).Adj (Sum.inl (1, 0)) (Sum.inl (z, 1)) := by
        rw [← hρ_10, ← hρy, ρ.map_rel_iff]; simpa using hy.2
      simp only [szekeresTournament_adj_zero_one] at hadj
      exact hg y z hρy ▸ ⟨hz3, hadj.resolve_left fun h1 ↦
        (by decide : (3 : ZMod 4) ≠ 0) (szekeresCoset.eq_of_mem hp8 (h1 ▸ hz3) h1c)⟩
    · simp only [cosetPairFilter, mem_filter, mem_univ, true_and] at hy₁ hy₂
      obtain ⟨z₁, _, hρ₁⟩ := hρ_O1 y₁ hy₁.1; obtain ⟨z₂, _, hρ₂⟩ := hρ_O1 y₂ hy₂.1
      simpa using ρ.injective (by
        rw [hρ₁, hρ₂, (hg y₁ z₁ hρ₁).symm.trans (h.trans (hg y₂ z₂ hρ₂))] :
          ρ (Sum.inl (y₁, 0)) = ρ (Sum.inl (y₂, 0)))
    · simp only [cosetPairFilter, mem_filter, mem_univ, true_and] at hz ⊢
      obtain ⟨y, hy1, hρz⟩ := hρ_U3_symm z hz.1
      have hρy : ρ (Sum.inl (y, 0)) = Sum.inl (z, 1) := by rw [← hρz, ρ.apply_symm_apply]
      have hadj : (szekeresTournament p).Adj (Sum.inl (1, 0)) (Sum.inl (y, 0)) := by
        have h1 : (szekeresTournament p).Adj (Sum.inl (1, 0)) (Sum.inl (z, 1)) := by simp [hz.2]
        rwa [← hρ_10, ← hρy, ρ.map_rel_iff] at h1
      simp only [szekeresTournament_adj_zero_zero] at hadj; exact ⟨y, ⟨hy1, hadj⟩, hg y z hρy⟩
  have hsum := card_filter_coset_sub_one_sum p hp8; omega

end Intransitivity

end Papers.arxiv_2609_25282
