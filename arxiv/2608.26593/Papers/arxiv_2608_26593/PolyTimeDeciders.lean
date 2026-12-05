module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.PolyTimeRegular

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Deciders for $\mathcal{F}_0$-\textsc{Id-Code} and $\mathcal{F}_1$-\textsc{Id-Code}

This module formalizes deterministic polynomial-time deciders and `InP` membership proofs for
`regularIdCodeLanguage 0` and `regularIdCodeLanguage 1` (Theorem 2.1 of Soura Sena Das and Sagnik
Sen, *"On identifying codes on oriented graphs"*, `arXiv:2608.26593v1`, Section 2), using the
matching characterizations and augmenting-path decider from `PolyTimeRegular.lean`, under standard
Lean axioms.

## Main declarations

- `deciderZero`, `deciderZero_eq_true_iff`, `computableInPolyTime_deciderZero`,
  `regularIdCodeLanguage_zero_inP`.
- `deciderOne`, `deciderOne_eq_true_iff`, `computableInPolyTime_deciderOne`,
  `regularIdCodeLanguage_one_inP`.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 2 (line 233): polynomial-time solvability of $\mathcal{F}_0$-\textsc{Id-Code}.
  - Section 2 (`\label{thm poly}`, lines 245--303): polynomial-time solvability of
    $\mathcal{F}_1$-\textsc{Id-Code} via pruned candidate-set counting, auxiliary bipartite graph
    construction, and augmenting-path matching.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-! ### Section 1: Clamped Power-of-Two Computation and Subset Bitmask Encoding -/

private def clampPow2 (M k : ℕ) : ℕ := min (2 ^ k) M

private lemma length_clampPow2_iter (M k j : ℕ) :
    (iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦
        List.replicate (if 2 * p.2.length ≤ p.1.1.1 then 2 * p.2.length else p.1.1.1) true)
      (fun p ↦ List.replicate (if 1 ≤ p.1 then 1 else p.1) true) (M, k) j).length =
      clampPow2 M j := by
  induction j with
  | zero => rw [iterUnary_zero, List.length_replicate, clampPow2, pow_zero]; split_ifs <;> omega
  | succ j ih =>
    rw [iterUnary_succ, List.length_replicate]; dsimp only
    rw [ih, clampPow2, clampPow2, pow_succ']; split_ifs <;> omega

private lemma computableInPolyTime_clampPow2 :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p : ℕ × ℕ ↦ clampPow2 p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hM0 : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ List.replicate (if 1 ≤ p.1 then 1 else p.1) true) :=
    (((ComputableInPolyTime.ite (ple (pconst 1) hM0) (pconst 1) hM0).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate).of_eq fun _ ↦ by simp [Function.comp_apply]
  have hM : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have h2L : ComputableInPolyTime encS unaryUnit (fun q ↦ 2 * q.2.length) :=
    pmul (pconst 2) (psnd.comp (computableInPolyTime_length id))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ List.replicate (if 2 * q.2.length ≤ q.1.1.1 then 2 * q.2.length else q.1.1.1)
        true) :=
    (((ComputableInPolyTime.ite (ple h2L hM) h2L hM).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate).of_eq fun _ ↦ by simp [Function.comp_apply]
  exact ((psnd.iterate_unary hinit hstep Polynomial.X fun p j _ ↦ by
    rw [length_clampPow2_iter, clampPow2, Polynomial.eval_X, length_encodeProdList,
      length_unaryUnit, length_unaryUnit]
    exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)).comp
    (computableInPolyTime_length id)).of_eq fun p ↦ by
      dsimp only [Function.comp_apply]; exact length_clampPow2_iter p.1 p.2 p.2

private lemma sum_two_pow_lt_of_injOn {α : Type*} (S : Finset α)
    {f : α → ℕ} (hinj : Set.InjOn f S) {t : ℕ} (hlt : ∀ x ∈ S, f x < t) :
    ∑ x ∈ S, 2 ^ f x < 2 ^ t := by
  have h1 : ∑ x ∈ S, 2 ^ f x = ∑ j ∈ S.image f, 2 ^ j :=
    (Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)).symm
  have hsub : S.image f ⊆ Finset.range t := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩; exact Finset.mem_range.mpr (hlt x hx)
  have hle : ∑ j ∈ S.image f, 2 ^ j ≤ ∑ j ∈ Finset.range t, 2 ^ j :=
    Finset.sum_le_sum_of_subset hsub
  have hrng : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hm := hrng t
  omega

private lemma div_pow_two_mod_two_sum {α : Type*} (S : Finset α)
    {f : α → ℕ} (hinj : Set.InjOn f S) (k : ℕ) :
    ((∑ x ∈ S, 2 ^ f x) / 2 ^ k) % 2 =
      if ∃ x ∈ S, f x = k then 1 else 0 := by
  classical
  have hno : ∀ T : Finset α, Set.InjOn f T → (∀ x ∈ T, f x ≠ k) →
      ∃ q : ℕ, ∃ A < 2 ^ k, ∑ x ∈ T, 2 ^ f x = A + 2 ^ (k + 1) * q := fun T hT hne ↦ by
    let Tlt := T.filter fun x ↦ f x < k
    let Tgt := T.filter fun x ↦ k < f x
    have hpart : T = Tlt ∪ Tgt := by
      ext x; simp only [Tlt, Tgt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx ↦ (lt_or_gt_of_ne (hne x hx)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint Tlt Tgt := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Tlt, Tgt, Finset.mem_filter] at h1 h2; omega
    have hsum_lt : ∑ x ∈ Tlt, 2 ^ f x < 2 ^ k := sum_two_pow_lt_of_injOn Tlt
      (hT.mono (Finset.filter_subset _ _)) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    have hdvd : 2 ^ (k + 1) ∣ ∑ x ∈ Tgt, 2 ^ f x := Finset.dvd_sum fun x hx ↦
      Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hx).2
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ∑ x ∈ Tlt, 2 ^ f x, hsum_lt, ?_⟩
    rw [hpart, Finset.sum_union hdisj, hq]
  have hpos2k : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have h2k1 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
  by_cases hex : ∃ x ∈ S, f x = k
  · simp only [hex, ↓reduceIte]; rcases hex with ⟨x₀, hx₀, hfx₀⟩
    have hT : Set.InjOn f (S.erase x₀) := hinj.mono (Finset.erase_subset x₀ S)
    have hne : ∀ x ∈ S.erase x₀, f x ≠ k := fun x hx hfx ↦
      (Finset.ne_of_mem_erase hx) (hinj (Finset.mem_of_mem_erase hx) hx₀ (hfx.trans hfx₀.symm))
    obtain ⟨q, A, hA, hrest⟩ := hno (S.erase x₀) hT hne
    rw [← Finset.add_sum_erase S (fun x ↦ 2 ^ f x) hx₀, hfx₀, hrest, h2k1,
      show 2 ^ k + (A + 2 ^ k * 2 * q) = A + 2 ^ k * (1 + 2 * q) by ring,
      Nat.add_mul_div_left A (1 + 2 * q) hpos2k, Nat.div_eq_of_lt hA, zero_add]
    omega
  · simp only [hex, ↓reduceIte]
    obtain ⟨q, A, hA, hrest⟩ := hno S hinj fun x hx hfx ↦ hex ⟨x, hx, hfx⟩
    rw [hrest, h2k1, show A + 2 ^ k * 2 * q = A + 2 ^ k * (2 * q) by ring,
      Nat.add_mul_div_left A (2 * q) hpos2k, Nat.div_eq_of_lt hA, zero_add]
    omega

private lemma div_pow_two_mod_two_add_pow_two {j t m : ℕ} (hjt : j < t) :
    ((m + 2 ^ t) / 2 ^ j) % 2 = (m / 2 ^ j) % 2 := by
  obtain ⟨d, hd⟩ : ∃ d, t = j + 1 + d := ⟨t - j - 1, by omega⟩
  rw [hd, pow_add, pow_succ, show m + 2 ^ j * 2 * 2 ^ d = m + 2 ^ j * (2 * 2 ^ d) by ring,
    Nat.add_mul_div_left m _ (Nat.pow_pos (by omega))]
  omega

private lemma sum_two_pow_bitSet_eq : ∀ (t mask : ℕ), mask < 2 ^ t →
    ∑ j ∈ (Finset.range t).filter (fun j ↦ (mask / 2 ^ j) % 2 = 1), 2 ^ j = mask
  | 0, mask, hm => by simp only [pow_zero, Nat.lt_one_iff] at hm; subst hm; simp
  | t + 1, mask, hm => by
    have hsub : ∀ m < 2 ^ t,
        (Finset.range (t + 1)).filter (fun j ↦ (m / 2 ^ j) % 2 = 1) =
          (Finset.range t).filter (fun j ↦ (m / 2 ^ j) % 2 = 1) := fun m hm' ↦ by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun ⟨hj, hd⟩ ↦ ⟨lt_of_le_of_ne hj fun hjt ↦ ?_, hd⟩, fun ⟨hj, hd⟩ ↦ ⟨hj.le, hd⟩⟩
      subst hjt; rw [Nat.div_eq_of_lt hm'] at hd; simp at hd
    by_cases hlt : mask < 2 ^ t
    · rw [hsub mask hlt]; exact sum_two_pow_bitSet_eq t mask hlt
    · have h2t : 2 ^ t ≤ mask := Nat.le_of_not_lt hlt
      have hm' : mask - 2 ^ t < 2 ^ t := by rw [pow_succ'] at hm; omega
      have heq_flt : (Finset.range (t + 1)).filter (fun j ↦ (mask / 2 ^ j) % 2 = 1) =
          insert t ((Finset.range t).filter (fun j ↦ ((mask - 2 ^ t) / 2 ^ j) % 2 = 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hd⟩
          by_cases hjt : j = t
          · exact Or.inl hjt
          · refine Or.inr ⟨by omega, ?_⟩
            have heq := div_pow_two_mod_two_add_pow_two (m := mask - 2 ^ t) (by omega : j < t)
            rw [Nat.sub_add_cancel h2t] at heq; rw [← heq]; exact hd
        · rintro (hjt | ⟨hj, hd⟩)
          · rw [hjt]; refine ⟨Nat.lt_succ_self t, ?_⟩
            have hdiv : mask / 2 ^ t = 1 := by
              have hp : 0 < 2 ^ t := Nat.pow_pos (by omega)
              have hlt1 : mask / 2 ^ t < 2 :=
                (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ']; exact hm)
              have hge1 : 1 ≤ mask / 2 ^ t := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h2t)
              omega
            rw [hdiv]
          · refine ⟨Nat.lt_succ_of_lt hj, ?_⟩
            have heq := div_pow_two_mod_two_add_pow_two (m := mask - 2 ^ t) hj
            rw [Nat.sub_add_cancel h2t] at heq; rw [heq]; exact hd
      have hnot : t ∉ (Finset.range t).filter (fun j ↦ ((mask - 2 ^ t) / 2 ^ j) % 2 = 1) := by
        simp
      rw [heq_flt, Finset.sum_insert hnot, sum_two_pow_bitSet_eq t (mask - 2 ^ t) hm']
      omega

private lemma eq_of_lt_two_pow_of_div_mod {t m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ t) (h₂ : m₂ < 2 ^ t)
    (heq : ∀ j < t, (m₁ / 2 ^ j) % 2 = 1 ↔ (m₂ / 2 ^ j) % 2 = 1) : m₁ = m₂ := by
  have hf : (Finset.range t).filter (fun j ↦ (m₁ / 2 ^ j) % 2 = 1) =
      (Finset.range t).filter (fun j ↦ (m₂ / 2 ^ j) % 2 = 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; exact and_congr_right (heq j)
  rw [← sum_two_pow_bitSet_eq t m₁ h₁, ← sum_two_pow_bitSet_eq t m₂ h₂, hf]

/-! ### Section 2: Neighbor Ranking and Canonical Subset Representation -/

private noncomputable def nbrBit (I : IdCodeInstance) (u c : ℕ) : Bool :=
  instanceCodeBit I c && instanceAdjBit I u c

private lemma nbrBit_eq_true_iff (I : IdCodeInstance) {u c : ℕ} (hu : u < I.numVerts)
    (hc : c < I.numVerts) :
    nbrBit I u c = true ↔ (⟨c, hc⟩ : Fin I.numVerts) ∈ I.codeNeighborFinset ⟨u, hu⟩ := by
  simp only [nbrBit, Bool.and_eq_true, instanceCodeBit_eq_true_iff I hc,
    instanceAdjBit_eq_true_iff I hu hc, mem_codeNeighborFinset_iff, and_comm]

private lemma nbrBit_eq_false_of_le (I : IdCodeInstance) {u c : ℕ} (hc : I.numVerts ≤ c) :
    nbrBit I u c = false := by
  have hcode : instanceCodeBit I c = false := by
    rw [instanceCodeBit_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [hc])]; rfl
  simp [nbrBit, hcode]

private noncomputable def nbrCount (I : IdCodeInstance) (u : ℕ) : ℕ :=
  ((List.range I.numVerts).filter fun c ↦ nbrBit I u c).length

private noncomputable def nbrRank (I : IdCodeInstance) (u c : ℕ) : ℕ :=
  ((List.range c).filter fun c' ↦ nbrBit I u c').length

private lemma length_filter_nbrBit_eq (I : IdCodeInstance) (u : Fin I.numVerts) :
    ∀ c : ℕ, ((List.range c).filter fun x ↦ nbrBit I u.1 x).length =
      ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c).card
  | 0 => by simp
  | c + 1 => by
    have ih := length_filter_nbrBit_eq I u c
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    by_cases hcn : c < I.numVerts
    · by_cases hmem : (⟨c, hcn⟩ : Fin I.numVerts) ∈ I.codeNeighborFinset u
      · have hbit : nbrBit I u.1 c = true := (nbrBit_eq_true_iff I u.2 hcn).mpr hmem
        have hflt : ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c + 1) =
            insert ⟨c, hcn⟩
              ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hx, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl h
          · rintro (heq | ⟨hx, hlt⟩)
            · refine ⟨?_, by rw [heq]; exact Nat.lt_succ_self c⟩
              have hx_eq : x = ⟨c, hcn⟩ := Fin.ext heq
              rwa [hx_eq]
            · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        have hnot : (⟨c, hcn⟩ : Fin I.numVerts) ∉
            ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c) := by
          simp
        rw [hbit, hflt, Finset.card_insert_of_notMem hnot, ih]; simp
      · have hbit : nbrBit I u.1 c = false :=
          Bool.eq_false_iff.mpr fun h ↦ hmem ((nbrBit_eq_true_iff I u.2 hcn).mp h)
        have hflt : ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c + 1) =
            ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c) := by
          ext x; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦
            hmem ((Fin.ext heq : x = ⟨c, hcn⟩) ▸ hx)⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, Nat.lt_succ_of_lt hlt⟩⟩
        rw [hbit, hflt, ih]; simp
    · have hbit : nbrBit I u.1 c = false := nbrBit_eq_false_of_le I (Nat.le_of_not_lt hcn)
      have hflt : ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c + 1) =
          ((I.codeNeighborFinset u).filter fun x : Fin I.numVerts ↦ x.1 < c) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, _⟩ ↦ ⟨hx, by omega⟩, fun ⟨hx, _⟩ ↦ ⟨hx, by omega⟩⟩
      rw [hbit, hflt, ih]; simp

private lemma nbrCount_eq_card (I : IdCodeInstance) (u : Fin I.numVerts) :
    nbrCount I u.1 = (I.codeNeighborFinset u).card := by
  rw [nbrCount, length_filter_nbrBit_eq I u I.numVerts]
  congr 1; ext x; simp

private lemma nbrRank_lt_of_mem {I : IdCodeInstance} {u c : Fin I.numVerts}
    (hc : c ∈ I.codeNeighborFinset u) : nbrRank I u.1 c.1 < (I.codeNeighborFinset u).card := by
  rw [nbrRank, length_filter_nbrBit_eq I u c.1]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨c, hc, by simp⟩)

private lemma injOn_nbrRank (I : IdCodeInstance) (u : Fin I.numVerts) :
    Set.InjOn (fun c : Fin I.numVerts ↦ nbrRank I u.1 c.1) (I.codeNeighborFinset u) := by
  have hlt : ∀ {a b : Fin I.numVerts},
      a ∈ I.codeNeighborFinset u → b ∈ I.codeNeighborFinset u → a.1 < b.1 →
        nbrRank I u.1 a.1 < nbrRank I u.1 b.1 := fun {a b} ha _ hab ↦ by
    rw [nbrRank, nbrRank, length_filter_nbrBit_eq I u a.1, length_filter_nbrBit_eq I u b.1]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨a, ?_, by simp⟩)
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hab⟩
    · simp only [Finset.mem_filter]; exact ⟨ha, hab⟩
  intro a ha b hb heq
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact absurd heq (hlt ha hb h).ne
  · exact Fin.ext h
  · exact absurd heq.symm (hlt hb ha h).ne

private lemma exists_nbrRank_eq {I : IdCodeInstance} {u : Fin I.numVerts} {j : ℕ}
    (hj : j < (I.codeNeighborFinset u).card) :
    ∃ c ∈ I.codeNeighborFinset u, nbrRank I u.1 c.1 = j := by
  have hsub : (I.codeNeighborFinset u).image (fun c : Fin I.numVerts ↦ nbrRank I u.1 c.1) ⊆
      Finset.range (I.codeNeighborFinset u).card := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact Finset.mem_range.mpr (nbrRank_lt_of_mem hc)
  have heq : (I.codeNeighborFinset u).image (fun c : Fin I.numVerts ↦ nbrRank I u.1 c.1) =
      Finset.range (I.codeNeighborFinset u).card :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn (injOn_nbrRank I u), Finset.card_range])
  have hj_mem : j ∈ (I.codeNeighborFinset u).image (fun c : Fin I.numVerts ↦ nbrRank I u.1 c.1) :=
    heq ▸ Finset.mem_range.mpr hj
  exact Finset.mem_image.mp hj_mem

private lemma computableInPolyTime_nbrBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) encodeBool
      (fun p ↦ nbrBit p.1.1 p.1.2 p.2) :=
  (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_codeBit).and computableInPolyTime_adjBit

private lemma computableInPolyTime_nbrCount :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
      (fun p ↦ nbrCount p.1 p.2) :=
  (pfst.comp computableInPolyTime_numVerts).count_lt computableInPolyTime_nbrBit

private lemma computableInPolyTime_nbrRank :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) unaryUnit
      (fun p ↦ nbrRank p.1.1 p.1.2 p.2) :=
  psnd.count_lt (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_nbrBit)

private def subBoundM (I : IdCodeInstance) : ℕ := 3 * I.numVerts + 2

private lemma two_le_subBoundM (I : IdCodeInstance) : 2 ≤ subBoundM I := by
  dsimp only [subBoundM]; omega

private lemma computableInPolyTime_subBoundM :
    ComputableInPolyTime encodeIdCodeInstance unaryUnit subBoundM :=
  padd (pmul (pconst 3) computableInPolyTime_numVerts) (pconst 2)

private noncomputable def inSubBool (I : IdCodeInstance) (u₀ mask c : ℕ) : Bool :=
  nbrBit I u₀ c && decide ((mask / clampPow2 (subBoundM I) (nbrRank I u₀ c)) % 2 = 1)

private noncomputable def decodedFinset (I : IdCodeInstance) (u₀ mask : ℕ) :
    Finset (Fin I.numVerts) :=
  Finset.univ.filter fun c ↦ inSubBool I u₀ mask c.1 = true

private lemma computableInPolyTime_inSubBool :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ inSubBool q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc3 := encodeProdList
    (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc3 encodeIdCodeInstance (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hu : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hm : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hc : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hnbr := ((hI.prodMk hu).prodMk hc).comp computableInPolyTime_nbrBit
  have hrk := ((hI.prodMk hu).prodMk hc).comp computableInPolyTime_nbrRank
  have hpow := ((hI.comp computableInPolyTime_subBoundM).prodMk hrk).comp
    computableInPolyTime_clampPow2
  exact hnbr.and (peq (pmod (pdiv hm hpow) (pconst 2)) (pconst 1))

private lemma inSubBool_eq_true_of_pow_lt {I : IdCodeInstance} {u₀ : Fin I.numVerts}
    (hpow : 2 ^ (I.codeNeighborFinset u₀).card < subBoundM I) {mask : ℕ} {c : Fin I.numVerts} :
    inSubBool I u₀.1 mask c.1 = true ↔
      c ∈ I.codeNeighborFinset u₀ ∧ (mask / 2 ^ nbrRank I u₀.1 c.1) % 2 = 1 := by
  rw [inSubBool, Bool.and_eq_true, decide_eq_true_eq, nbrBit_eq_true_iff I u₀.2 c.2]
  refine and_congr_right fun hc ↦ ?_
  have hle : 2 ^ nbrRank I u₀.1 c.1 ≤ subBoundM I :=
    (Nat.pow_le_pow_right (by omega) (nbrRank_lt_of_mem hc).le).trans hpow.le
  rw [clampPow2, Nat.min_eq_left hle]

private noncomputable def canonSubRep (I : IdCodeInstance) (inA : ℕ → Bool)
    (notForbidden : ℕ → ℕ → Bool) (y : ℕ) : Bool :=
  let M := subBoundM I; let u₀ := y / M; let mask := y % M
  decide (u₀ < I.numVerts) && inA u₀ && decide (mask < clampPow2 M (nbrCount I u₀)) &&
    ((List.range I.numVerts).any fun c ↦ inSubBool I u₀ mask c) &&
    notForbidden u₀ mask &&
    ((List.range I.numVerts).all fun w ↦
      !(decide (w < u₀) && inA w &&
        (List.range I.numVerts).all fun c ↦ !(inSubBool I u₀ mask c) || nbrBit I w c))

private noncomputable def canonSubAdj (I : IdCodeInstance) (inA : ℕ → Bool)
    (notForbidden : ℕ → ℕ → Bool) (u y : ℕ) : Bool :=
  canonSubRep I inA notForbidden y &&
    ((List.range I.numVerts).all fun c ↦
      !(inSubBool I (y / subBoundM I) (y % subBoundM I) c) || nbrBit I u c)

private lemma computableInPolyTime_canonSubAdj {inA : IdCodeInstance → ℕ → Bool}
    {notForbidden : IdCodeInstance → ℕ → ℕ → Bool}
    (hinA : ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ inA p.1 p.2))
    (hnf : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) encodeBool
      (fun p ↦ notForbidden p.1.1 p.1.2 p.2)) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) encodeBool
      (fun q ↦ canonSubAdj q.1.1 (inA q.1.1) (notForbidden q.1.1) q.1.2 q.2) := by
  let encIy := encodeProdList encodeIdCodeInstance unaryUnit
  have hI : ComputableInPolyTime encIy encodeIdCodeInstance Prod.fst := pfst
  have hy : ComputableInPolyTime encIy unaryUnit Prod.snd := psnd
  have hM : ComputableInPolyTime encIy unaryUnit (fun p ↦ subBoundM p.1) :=
    hI.comp computableInPolyTime_subBoundM
  have hu₀ := pdiv hy hM; have hmask := pmod hy hM
  have hN := hI.comp computableInPolyTime_numVerts
  have hIum : ComputableInPolyTime encIy
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      (fun p ↦ ((p.1, p.2 / subBoundM p.1), p.2 % subBoundM p.1)) := (hI.prodMk hu₀).prodMk hmask
  let encIyc := encodeProdList encIy unaryUnit
  have hIu₀mC : ComputableInPolyTime encIyc
      (encodeProdList
        (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) unaryUnit)
      (fun q ↦ (((q.1.1, q.1.2 / subBoundM q.1.1), q.1.2 % subBoundM q.1.1), q.2)) :=
    (pfst.comp hIum).prodMk psnd
  have hInSub := hIu₀mC.comp computableInPolyTime_inSubBool
  have hpowC := (hM.prodMk ((hI.prodMk hu₀).comp computableInPolyTime_nbrCount)).comp
    computableInPolyTime_clampPow2
  let encIyw := encodeProdList encIy unaryUnit
  let encIywc := encodeProdList encIyw unaryUnit
  have hInSub_w : ComputableInPolyTime encIywc encodeBool
      (fun r ↦ inSubBool r.1.1.1 (r.1.1.2 / subBoundM r.1.1.1) (r.1.1.2 % subBoundM r.1.1.1) r.2) :=
    ((pfst.comp pfst).comp hIum).prodMk psnd |>.comp computableInPolyTime_inSubBool
  have hNbrW : ComputableInPolyTime encIywc encodeBool
      (fun r ↦ nbrBit r.1.1.1 r.1.2 r.2) :=
    ((((pfst.comp pfst).comp hI).prodMk (pfst.comp psnd)).prodMk psnd).comp
      computableInPolyTime_nbrBit
  have hIy_w : ComputableInPolyTime encIyw encIy Prod.fst := pfst
  have hw_w : ComputableInPolyTime encIyw unaryUnit Prod.snd := psnd
  have hPrevW := hN.forall_lt
    ((((plt hw_w (hIy_w.comp hu₀)).and
      (((hIy_w.comp hI).prodMk hw_w).comp hinA)).and
      ((hIy_w.comp hN).forall_lt (hInSub_w.not.or hNbrW))).not)
  have hRep : ComputableInPolyTime encIy encodeBool
      (fun p ↦ canonSubRep p.1 (inA p.1) (notForbidden p.1) p.2) :=
    ((((((plt hu₀ hN).and ((hI.prodMk hu₀).comp hinA)).and (plt hmask hpowC)).and
      (hN.exists_lt hInSub)).and (hIum.comp hnf)).and hPrevW).of_eq fun _ ↦ rfl
  let encIuy := encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
  have hIy : ComputableInPolyTime encIuy encIy (fun q ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  let encIuyc := encodeProdList encIuy unaryUnit
  have hInSub_u : ComputableInPolyTime encIuyc encodeBool
      (fun r ↦ inSubBool r.1.1.1 (r.1.2 / subBoundM r.1.1.1)
        (r.1.2 % subBoundM r.1.1.1) r.2) :=
    ((pfst.comp (hIy.comp hIum)).prodMk psnd).comp computableInPolyTime_inSubBool
  have hNbrU : ComputableInPolyTime encIuyc encodeBool
      (fun r ↦ nbrBit r.1.1.1 r.1.1.2 r.2) :=
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_nbrBit).of_eq fun _ ↦ rfl
  exact (hIy.comp hRep).and ((hIy.comp hN).forall_lt (hInSub_u.not.or hNbrU))

private lemma decodedFinset_subset_nbrs {I : IdCodeInstance} {u₀ : Fin I.numVerts} {mask : ℕ} :
    decodedFinset I u₀.1 mask ⊆ I.codeNeighborFinset u₀ := fun c hc ↦ by
  simp only [decodedFinset, Finset.mem_filter, inSubBool, Bool.and_eq_true] at hc
  exact (nbrBit_eq_true_iff I u₀.2 c.2).mp hc.2.1

private lemma canonSubRep_mem_and_inj {I : IdCodeInstance} {inA : ℕ → Bool}
    {notForbidden : ℕ → ℕ → Bool} {F : Finset (Finset (Fin I.numVerts))}
    (hpow : ∀ u : Fin I.numVerts, inA u.1 = true → 2 ^ (I.codeNeighborFinset u).card < subBoundM I)
    (hF : ∀ (u₀ : Fin I.numVerts) (mask : ℕ), inA u₀.1 = true →
      mask < 2 ^ (I.codeNeighborFinset u₀).card →
        (notForbidden u₀.1 mask = true ↔ decodedFinset I u₀.1 mask ∉ F)) :
    (∀ {y : ℕ} {u : Fin I.numVerts},
      canonSubAdj I inA notForbidden u.1 y = true →
        decodedFinset I (y / subBoundM I) (y % subBoundM I) ∈
          ((I.codeNeighborFinset u).powerset.erase ∅) \ F) ∧
    (∀ {y₁ y₂ : ℕ}, canonSubRep I inA notForbidden y₁ = true →
      canonSubRep I inA notForbidden y₂ = true →
        decodedFinset I (y₁ / subBoundM I) (y₁ % subBoundM I) =
          decodedFinset I (y₂ / subBoundM I) (y₂ % subBoundM I) → y₁ = y₂) ∧
    (∀ {u : Fin I.numVerts} {S : Finset (Fin I.numVerts)}, inA u.1 = true →
      S ∈ ((I.codeNeighborFinset u).powerset.erase ∅) \ F →
        ∃ y < I.numVerts * subBoundM I,
          canonSubAdj I inA notForbidden u.1 y = true ∧
            decodedFinset I (y / subBoundM I) (y % subBoundM I) = S) := by
  have hrep_spec : ∀ {y : ℕ}, canonSubRep I inA notForbidden y = true →
      let u₀ := y / subBoundM I; let mask := y % subBoundM I
      ∃ hu₀ : u₀ < I.numVerts, inA u₀ = true ∧
        mask < 2 ^ (I.codeNeighborFinset ⟨u₀, hu₀⟩).card ∧
        (decodedFinset I u₀ mask).Nonempty ∧ decodedFinset I u₀ mask ∉ F ∧
        ∀ w : Fin I.numVerts, w.1 < u₀ → inA w.1 = true →
          ¬ decodedFinset I u₀ mask ⊆ I.codeNeighborFinset w := by
    intro y hy; dsimp only [canonSubRep] at hy; dsimp only
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at hy
    rcases hy with ⟨⟨⟨⟨⟨hu₀, hinA⟩, hmask⟩, ⟨c₀, hc₀, hsub₀⟩⟩, hnf⟩, hmin⟩
    have hpow₀ := hpow ⟨y / subBoundM I, hu₀⟩ hinA
    have hnbr : nbrCount I (y / subBoundM I) =
        (I.codeNeighborFinset ⟨y / subBoundM I, hu₀⟩).card :=
      nbrCount_eq_card I ⟨y / subBoundM I, hu₀⟩
    rw [hnbr, clampPow2, Nat.min_eq_left hpow₀.le] at hmask
    refine ⟨hu₀, hinA, hmask, ⟨⟨c₀, hc₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub₀⟩⟩,
      (hF ⟨y / subBoundM I, hu₀⟩ _ hinA hmask).mp hnf, fun w hwu hwinA hsubW ↦ ?_⟩
    rcases hmin w.1 w.2 with (hnlt | hna) | hfull
    · exact absurd hwu hnlt
    · exact Bool.noConfusion (hna.symm.trans hwinA)
    · rw [← Bool.not_eq_true] at hfull
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        not_forall, not_or] at hfull
      rcases hfull with ⟨c₁, hc₁, hsub₁, hnotnbr⟩
      exact hnotnbr ((nbrBit_eq_true_iff I w.2 hc₁).mpr
        (hsubW (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (⟨c₁, hc₁⟩ : Fin I.numVerts),
            Bool.eq_true_of_not_eq_false hsub₁⟩)))
  refine ⟨fun {y u} hadj ↦ ?_, fun {y₁ y₂} h₁ h₂ heq ↦ ?_, fun {u S} huA hS ↦ ?_⟩
  · simp only [canonSubAdj, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at hadj
    obtain ⟨_, _, _, hne, hnotF, _⟩ := hrep_spec hadj.1
    rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_powerset]
    refine ⟨⟨Finset.nonempty_iff_ne_empty.mp hne, fun c hc ↦ ?_⟩, hnotF⟩
    have hc' : inSubBool I (y / subBoundM I) (y % subBoundM I) c.1 = true :=
      (Finset.mem_filter.mp hc).2
    rcases hadj.2 c.1 c.2 with hfalse | hnbr
    · exact Bool.noConfusion (hfalse.symm.trans hc')
    · exact (nbrBit_eq_true_iff I u.2 c.2).mp hnbr
  · obtain ⟨hu₁, hinA₁, hm₁, _, _, hmin₁⟩ := hrep_spec h₁
    obtain ⟨hu₂, hinA₂, hm₂, _, _, hmin₂⟩ := hrep_spec h₂
    have hu_eq : y₁ / subBoundM I = y₂ / subBoundM I := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine hmin₂ ⟨_, hu₁⟩ hlt hinA₁ ?_
        rw [← heq]; exact decodedFinset_subset_nbrs (u₀ := ⟨_, hu₁⟩)
      · refine hmin₁ ⟨_, hu₂⟩ hgt hinA₂ ?_
        rw [heq]; exact decodedFinset_subset_nbrs (u₀ := ⟨_, hu₂⟩)
    let u₀ : Fin I.numVerts := ⟨y₁ / subBoundM I, hu₁⟩
    have hpow₀ := hpow u₀ hinA₁
    have hm_eq : y₁ % subBoundM I = y₂ % subBoundM I := by
      refine eq_of_lt_two_pow_of_div_mod hm₁ (by simpa [u₀, hu_eq] using hm₂) fun j hj ↦ ?_
      obtain ⟨c, hc, hrk⟩ := exists_nbrRank_eq hj
      have hmem : c ∈ decodedFinset I (y₁ / subBoundM I) (y₁ % subBoundM I) ↔
          c ∈ decodedFinset I (y₂ / subBoundM I) (y₂ % subBoundM I) := by rw [heq]
      simp only [decodedFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h1 : inSubBool I u₀.1 (y₁ % subBoundM I) c.1 = true ↔
          (y₁ % subBoundM I / 2 ^ j) % 2 = 1 := by
        rw [inSubBool_eq_true_of_pow_lt hpow₀, hrk]; exact and_iff_right hc
      have h2' : inSubBool I (y₂ / subBoundM I) (y₂ % subBoundM I) c.1 = true ↔
          (y₂ % subBoundM I / 2 ^ j) % 2 = 1 := by
        rw [show y₂ / subBoundM I = u₀.1 from hu_eq.symm,
          inSubBool_eq_true_of_pow_lt hpow₀, hrk]
        exact and_iff_right hc
      rw [← h1, ← h2']
      change inSubBool I (y₁ / subBoundM I) (y₁ % subBoundM I) c.1 = true ↔
        inSubBool I (y₂ / subBoundM I) (y₂ % subBoundM I) c.1 = true
      exact hmem
    rw [← Nat.div_add_mod y₁ (subBoundM I), ← Nat.div_add_mod y₂ (subBoundM I), hu_eq, hm_eq]
  · rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_powerset] at hS
    rcases hS with ⟨⟨hSne, hSu⟩, hSF⟩
    let cand : Finset (Fin I.numVerts) :=
      Finset.univ.filter fun w ↦ inA w.1 = true ∧ S ⊆ I.codeNeighborFinset w
    have hu_cand : u ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huA, hSu⟩
    let u₀ := cand.min' ⟨u, hu_cand⟩
    obtain ⟨_, hu₀A, hSu₀⟩ := Finset.mem_filter.mp (Finset.min'_mem cand ⟨u, hu_cand⟩)
    have hpow₀ := hpow u₀ hu₀A
    let mask : ℕ := ∑ c ∈ S, 2 ^ (nbrRank I u₀.1 c.1)
    have hmask_lt : mask < 2 ^ (I.codeNeighborFinset u₀).card :=
      sum_two_pow_lt_of_injOn S ((injOn_nbrRank I u₀).mono hSu₀)
        fun c hc ↦ nbrRank_lt_of_mem (hSu₀ hc)
    have hmask_ltM : mask < subBoundM I := hmask_lt.trans hpow₀
    have hdiv_mod : (u₀.1 * subBoundM I + mask) < I.numVerts * subBoundM I ∧
        (u₀.1 * subBoundM I + mask) / subBoundM I = u₀.1 ∧
        (u₀.1 * subBoundM I + mask) % subBoundM I = mask := by
      have hMpos : 0 < subBoundM I := by have := two_le_subBoundM I; omega
      refine ⟨(Nat.add_lt_add_left hmask_ltM _).trans_le
          (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ u₀.2),
        by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hmask_ltM, zero_add],
        by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmask_ltM]⟩
    have hdec_eq : decodedFinset I u₀.1 mask = S := by
      ext c; simp only [decodedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        inSubBool_eq_true_of_pow_lt hpow₀]
      refine ⟨fun ⟨hc, hbit⟩ ↦ ?_, fun hcS ↦ ?_⟩
      · rw [div_pow_two_mod_two_sum S ((injOn_nbrRank I u₀).mono hSu₀)] at hbit
        split_ifs at hbit with hex
        rcases hex with ⟨c', hc', hrk⟩
        exact (injOn_nbrRank I u₀ (hSu₀ hc') hc hrk) ▸ hc'
      · refine ⟨hSu₀ hcS, ?_⟩
        have hex : ∃ x ∈ S, nbrRank I u₀.1 x.1 = nbrRank I u₀.1 c.1 := ⟨c, hcS, rfl⟩
        rw [div_pow_two_mod_two_sum S ((injOn_nbrRank I u₀).mono hSu₀)]
        simp only [hex, ↓reduceIte]
    refine ⟨u₀.1 * subBoundM I + mask, hdiv_mod.1, ?_, by rw [hdiv_mod.2.1, hdiv_mod.2.2, hdec_eq]⟩
    simp only [canonSubAdj, canonSubRep, hdiv_mod.2.1, hdiv_mod.2.2, Bool.and_eq_true,
      List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_true,
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨u₀.2, hu₀A⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun c hc ↦ ?_⟩
    · rw [nbrCount_eq_card, clampPow2, Nat.min_eq_left hpow₀.le]; exact hmask_lt
    · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hc₀' : c₀ ∈ decodedFinset I u₀.1 mask := hdec_eq.symm ▸ hc₀
      exact ⟨c₀.1, c₀.2, (Finset.mem_filter.mp hc₀').2⟩
    · exact (hF u₀ mask hu₀A hmask_lt).mpr (hdec_eq.symm ▸ hSF)
    · intro w _
      by_cases hwu : w < u₀.1
      · by_cases hwinA : inA w = true
        · have hnot_sub : ¬ S ⊆ I.codeNeighborFinset ⟨w, hwu.trans u₀.2⟩ := fun hsub ↦
            Nat.not_le.mpr hwu (Finset.min'_le cand ⟨w, hwu.trans u₀.2⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwinA, hsub⟩))
          obtain ⟨c, hcS, hc_not⟩ := Finset.not_subset.mp hnot_sub
          have hcS' : c ∈ decodedFinset I u₀.1 mask := by rwa [hdec_eq]
          have hc_in : inSubBool I u₀.1 mask c.1 = true := (Finset.mem_filter.mp hcS').2
          refine Or.inr (Bool.eq_false_iff.mpr fun hall ↦ ?_)
          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hall
          rcases hall c.1 c.2 with hfalse | hnbr
          · exact Bool.noConfusion (hfalse.symm.trans hc_in)
          · exact hc_not ((nbrBit_eq_true_iff I _ c.2).mp hnbr)
        · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hwinA))
      · exact Or.inl (Or.inl hwu)
    · by_cases hmem : (⟨c, hc⟩ : Fin I.numVerts) ∈ S
      · exact Or.inr ((nbrBit_eq_true_iff I u.2 hc).mpr (hSu hmem))
      · refine Or.inl (Bool.eq_false_iff.mpr fun h ↦ hmem ?_)
        rw [← hdec_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-! ### Section 3: Polynomial-Time Decider for $\mathcal{F}_0$-\textsc{Id-Code} -/

private noncomputable def inAZero (I : IdCodeInstance) (u : ℕ) : Bool :=
  !(instanceCodeBit I u) &&
    decide (clampPow2 (subBoundM I) (nbrCount I u) - nbrCount I u - 1 ≤ I.numVerts)

private noncomputable def notIcZeroBool (I : IdCodeInstance) (u₀ mask : ℕ) : Bool :=
  decide (((List.range I.numVerts).filter fun c ↦ inSubBool I u₀ mask c).length ≠ 1)

/-- Deterministic polynomial-time Boolean decider for `regularIdCodeLanguage 0`
($\mathcal{F}_0$-\textsc{Id-Code}). -/
noncomputable def deciderZero (I : IdCodeInstance) : Bool :=
  hasNonemptyCodeDecider I && isCodeRegularOfDegreeDecider 0 I &&
    bipartiteMatchingDecider I.numVerts (I.numVerts * subBoundM I) (inAZero I)
      (canonSubAdj I (inAZero I) (notIcZeroBool I))

private lemma inAZero_eq_true_iff (I : IdCodeInstance) (u : Fin I.numVerts) :
    inAZero I u.1 = true ↔ u ∈ prunedZeroNonCodewords I := by
  rw [inAZero, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    mem_prunedZeroNonCodewords_iff, card_pZeroFinset, card_filter_icZeroFinset_subset,
    nbrCount_eq_card]
  refine and_congr ⟨fun h hu ↦ Bool.noConfusion (h.symm.trans
      ((instanceCodeBit_eq_true_iff I u.2).mpr hu)),
    fun hu ↦ Bool.eq_false_iff.mpr fun h ↦ hu ((instanceCodeBit_eq_true_iff I u.2).mp h)⟩ ?_
  have hcard : (I.codeNeighborFinset u).card ≤ I.numVerts :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.numVerts)
  rw [clampPow2]
  rcases le_or_gt (2 ^ (I.codeNeighborFinset u).card) (subBoundM I) with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hgt.le]
    have h1 : ¬ subBoundM I - (I.codeNeighborFinset u).card - 1 ≤ I.numVerts := by
      dsimp only [subBoundM]; omega
    have h2 : ¬ 2 ^ (I.codeNeighborFinset u).card - (I.codeNeighborFinset u).card - 1 ≤
        I.numVerts := by dsimp only [subBoundM] at hgt; omega
    exact iff_of_false h1 h2

private lemma length_filter_inSubBool_eq (I : IdCodeInstance) (u₀ mask : ℕ) :
    ((List.range I.numVerts).filter fun c ↦ inSubBool I u₀ mask c).length =
      (decodedFinset I u₀ mask).card := by
  have hmap : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hnodup : ((List.finRange I.numVerts).filter fun c : Fin I.numVerts ↦
      inSubBool I u₀ mask c.1).Nodup := (List.nodup_finRange I.numVerts).filter _
  change ((List.finRange I.numVerts).filter fun c : Fin I.numVerts ↦
      inSubBool I u₀ mask c.1).length = (decodedFinset I u₀ mask).card
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext c
  simp [decodedFinset]

private lemma notIcZeroBool_eq_true_iff (I : IdCodeInstance) (u₀ : Fin I.numVerts) (mask : ℕ) :
    notIcZeroBool I u₀.1 mask = true ↔ decodedFinset I u₀.1 mask ∉ icZeroFinset I := by
  rw [notIcZeroBool, decide_eq_true_eq, length_filter_inSubBool_eq, mem_icZeroFinset_iff]
  constructor
  · rintro hne ⟨c, _, heq⟩; rw [← heq] at hne; exact hne rfl
  · intro hnot hcard; obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hc_mem : c ∈ I.code := by
      have hmem : c ∈ decodedFinset I u₀.1 mask := hc ▸ Finset.mem_singleton_self c
      exact codeNeighborFinset_subset_code I u₀ (decodedFinset_subset_nbrs hmem)
    exact hnot ⟨c, hc_mem, hc.symm⟩

/-- `deciderZero I = true` if and only if `I ∈ regularIdCodeLanguage 0`. -/
theorem deciderZero_eq_true_iff (I : IdCodeInstance) :
    deciderZero I = true ↔ I ∈ regularIdCodeLanguage 0 := by
  rw [deciderZero, Bool.and_eq_true, Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
    isCodeRegularOfDegreeDecider_eq_true_iff, mem_regularIdCodeLanguage_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun h0 ↦ ?_
  rw [isOrientedIdCode_iff_exists_prunedZero_matching h0, bipartiteMatchingDecider_eq_true_iff]
  obtain ⟨hmem, hinj, hsurj⟩ := canonSubRep_mem_and_inj (I := I) (inA := inAZero I)
    (notForbidden := notIcZeroBool I) (F := icZeroFinset I)
    (fun u hu ↦ (two_pow_card_codeNeighborFinset_le_of_mem_prunedZero
      ((inAZero_eq_true_iff I u).mp hu)).trans_lt (by dsimp [subBoundM]; omega))
    fun u₀ mask _ _ ↦ notIcZeroBool_eq_true_iff I u₀ mask
  constructor
  · rintro ⟨m, hm_adj, hm_inj⟩
    refine ⟨fun u ↦ decodedFinset I (m u / subBoundM I) (m u % subBoundM I),
      fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    · have hadj := (hm_adj u ((inAZero_eq_true_iff I u).mpr hu)).2
      exact hmem hadj
    · have hadj₁ := (hm_adj u₁ ((inAZero_eq_true_iff I u₁).mpr hu₁)).2
      have hadj₂ := (hm_adj u₂ ((inAZero_eq_true_iff I u₂).mpr hu₂)).2
      simp only [canonSubAdj, Bool.and_eq_true] at hadj₁ hadj₂
      exact hm_inj ((inAZero_eq_true_iff I u₁).mpr hu₁) ((inAZero_eq_true_iff I u₂).mpr hu₂)
        (hinj hadj₁.1 hadj₂.1 h12)
  · rintro ⟨m, hm_mem, hm_inj⟩
    let pick : Fin I.numVerts → ℕ := fun u ↦
      if hu : u ∈ prunedZeroNonCodewords I then
        (hsurj ((inAZero_eq_true_iff I u).mpr hu)
          (by rw [← pZeroFinset_def]; exact hm_mem u hu)).choose
      else 0
    have hpick_spec : ∀ {u : Fin I.numVerts} (hu : u ∈ prunedZeroNonCodewords I),
        pick u < I.numVerts * subBoundM I ∧
          canonSubAdj I (inAZero I) (notIcZeroBool I) u.1 (pick u) = true ∧
          decodedFinset I (pick u / subBoundM I) (pick u % subBoundM I) = m u := fun {u} hu ↦ by
      dsimp only [pick]; simp only [hu, ↓reduceDIte]
      exact (hsurj ((inAZero_eq_true_iff I u).mpr hu)
        (by rw [← pZeroFinset_def]; exact hm_mem u hu)).choose_spec
    refine ⟨pick, fun u huA ↦ ?_, fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    · have hu := (inAZero_eq_true_iff I u).mp huA
      exact ⟨(hpick_spec hu).1, (hpick_spec hu).2.1⟩
    · have hu₁' := (inAZero_eq_true_iff I u₁).mp hu₁
      have hu₂' := (inAZero_eq_true_iff I u₂).mp hu₂
      apply hm_inj hu₁' hu₂'
      rw [← (hpick_spec hu₁').2.2, ← (hpick_spec hu₂').2.2, h12]

private lemma computableInPolyTime_inAZero :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ inAZero p.1 p.2) :=
  computableInPolyTime_codeBit.not.and
    (ple (psub (psub (((pfst.comp computableInPolyTime_subBoundM).prodMk
      computableInPolyTime_nbrCount).comp computableInPolyTime_clampPow2)
      computableInPolyTime_nbrCount) (pconst 1)) (pfst.comp computableInPolyTime_numVerts))

/-- `deciderZero` is computable in polynomial time under `encodeIdCodeInstance`. -/
theorem computableInPolyTime_deciderZero :
    ComputableInPolyTime encodeIdCodeInstance encodeBool deciderZero := by
  have hnf : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit) encodeBool
      (fun p ↦ notIcZeroBool p.1.1 p.1.2 p.2) :=
    ((pfst.comp pfst).comp computableInPolyTime_numVerts).count_lt
      computableInPolyTime_inSubBool |>.prodMk (pconst 1) |>.comp
        computableInPolyTime_eq_unary |>.not
  exact (computableInPolyTime_hasNonemptyCodeDecider.and
    (computableInPolyTime_isCodeRegularOfDegree 0)).and
    (computableInPolyTime_bipartiteMatchingDecider computableInPolyTime_numVerts
      (pmul computableInPolyTime_numVerts computableInPolyTime_subBoundM)
      computableInPolyTime_inAZero
      (computableInPolyTime_canonSubAdj computableInPolyTime_inAZero hnf))

/-- $\mathcal{F}_0$-\textsc{Id-Code} (`regularIdCodeLanguage 0`) belongs to
`Computability.InP encodeIdCodeInstance`. -/
theorem regularIdCodeLanguage_zero_inP :
    InP encodeIdCodeInstance (regularIdCodeLanguage 0) :=
  inP_iff.mpr ⟨deciderZero, fun I ↦ (deciderZero_eq_true_iff I).symm,
    computableInPolyTime_deciderZero⟩

/-! ### Section 4: Polynomial-Time Decider for $\mathcal{F}_1$-\textsc{Id-Code} (Theorem 2.1) -/

private noncomputable def codeEdgeBool (I : IdCodeInstance) (idx : ℕ) : Bool :=
  let n := I.numVerts; let a := idx / n; let b := idx % n
  decide (a < b) && instanceCodeBit I a && instanceCodeBit I b && instanceAdjBit I a b

private noncomputable def sOneCount (I : IdCodeInstance) (u : ℕ) : ℕ :=
  nbrCount I u +
    ((List.range (I.numVerts * I.numVerts)).filter fun idx ↦
      codeEdgeBool I idx && nbrBit I u (idx / I.numVerts) &&
        nbrBit I u (idx % I.numVerts)).length

private noncomputable def inAOne (I : IdCodeInstance) (u : ℕ) : Bool :=
  !(instanceCodeBit I u) &&
    decide (clampPow2 (subBoundM I) (nbrCount I u) - sOneCount I u - 1 ≤ I.numVerts)

private noncomputable def notIcOneBool (I : IdCodeInstance) (u₀ mask : ℕ) : Bool :=
  let n := I.numVerts
  let isEdge : Bool :=
    decide (((List.range n).filter fun c ↦ inSubBool I u₀ mask c).length = 2) &&
    ((List.range n).all fun a ↦ (List.range n).all fun b ↦
      !(inSubBool I u₀ mask a && inSubBool I u₀ mask b && !(decide (a = b))) ||
        instanceAdjBit I a b)
  notIcZeroBool I u₀ mask && !isEdge

private noncomputable def adjOne (I : IdCodeInstance) (u y : ℕ) : Bool :=
  let cut := I.numVerts * subBoundM I
  if decide (y < cut) then canonSubAdj I (inAOne I) (notIcOneBool I) u y
  else
    let idx := y - cut; let n := I.numVerts; let a := idx / n; let b := idx % n
    codeEdgeBool I idx && (nbrBit I u a || nbrBit I u b)

/-- Deterministic polynomial-time Boolean decider for `regularIdCodeLanguage 1`
($\mathcal{F}_1$-\textsc{Id-Code}). -/
noncomputable def deciderOne (I : IdCodeInstance) : Bool :=
  hasNonemptyCodeDecider I && isCodeRegularOfDegreeDecider 1 I &&
    bipartiteMatchingDecider I.numVerts
      (I.numVerts * subBoundM I + I.numVerts * I.numVerts) (inAOne I) (adjOne I)

private lemma codeEdgeBool_eq_true_iff (I : IdCodeInstance) {idx : ℕ}
    (hidx : idx < I.numVerts * I.numVerts) :
    codeEdgeBool I idx = true ↔
      ∃ ha : idx / I.numVerts < I.numVerts, ∃ hb : idx % I.numVerts < I.numVerts,
        idx / I.numVerts < idx % I.numVerts ∧
        (⟨idx / I.numVerts, ha⟩ : Fin I.numVerts) ∈ I.code ∧
        (⟨idx % I.numVerts, hb⟩ : Fin I.numVerts) ∈ I.code ∧
        I.graph.Adj ⟨idx / I.numVerts, ha⟩ ⟨idx % I.numVerts, hb⟩ := by
  have hn : 0 < I.numVerts := by nlinarith
  have ha : idx / I.numVerts < I.numVerts := Nat.div_lt_of_lt_mul hidx
  have hb : idx % I.numVerts < I.numVerts := Nat.mod_lt idx hn
  simp only [codeEdgeBool, Bool.and_eq_true, decide_eq_true_eq,
    instanceCodeBit_eq_true_iff I ha, instanceCodeBit_eq_true_iff I hb,
    instanceAdjBit_eq_true_iff I ha hb]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨ha, hb, h1, h2, h3, h4⟩,
    fun ⟨_, _, h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

private lemma pair_eq_pair_of_lt {α : Type*} [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : ({a₁, b₁} : Finset α) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self a₁ {b₁}
  have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  have ha₂ : a₂ ∈ ({a₁, b₁} : Finset α) := heq.symm ▸ Finset.mem_insert_self a₂ {b₂}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂
  rcases ha₁ with rfl | rfl
  · rcases hb₁ with rfl | rfl
    · exact (h₁.ne rfl).elim
    · exact ⟨rfl, rfl⟩
  · rcases ha₂ with h | hEq
    · exact (h₂.ne h).elim
    · exact (lt_asymm h₁ (hEq ▸ h₂)).elim

private lemma sOneCount_eq_card (I : IdCodeInstance) (u : Fin I.numVerts) :
    sOneCount I u.1 = ((icOneFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset u).card := by
  classical
  have hsplit : (icOneFinset I).filter (fun X ↦ X ⊆ I.codeNeighborFinset u) =
      ((icZeroFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset u) ∪
      ((codeEdgeFinsets I).filter fun X ↦ X ⊆ I.codeNeighborFinset u) := by
    ext X; simp only [Finset.mem_filter, Finset.mem_union, mem_icOneFinset_iff]; tauto
  have hdisj : Disjoint ((icZeroFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset u)
      ((codeEdgeFinsets I).filter fun X ↦ X ⊆ I.codeNeighborFinset u) := by
    rw [Finset.disjoint_left]; intro X h0 hE
    rw [Finset.mem_filter, mem_icZeroFinset_iff] at h0
    rcases h0.1 with ⟨c, _, rfl⟩
    have hc := card_eq_two_of_mem_codeEdgeFinsets (Finset.mem_filter.mp hE).1
    simp at hc
  let n := I.numVerts
  let pBool : ℕ → Bool := fun idx ↦
    codeEdgeBool I idx && nbrBit I u.1 (idx / n) && nbrBit I u.1 (idx % n)
  let Fidx : Finset (Fin (n * n)) := Finset.univ.filter fun idx ↦ pBool idx.1 = true
  have hlen : ((List.range (n * n)).filter pBool).length = Fidx.card := by
    have hmap : List.range (n * n) = (List.finRange (n * n)).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (n * n)).filter _)]
    congr 1; ext x; simp [Fidx]
  have hcard_edge : Fidx.card =
      ((codeEdgeFinsets I).filter fun X ↦ X ⊆ I.codeNeighborFinset u).card := by
    refine Finset.card_bij
      (fun idx hidx ↦
        let hn : 0 < n := by have := idx.2; nlinarith
        ({⟨idx.1 / n, Nat.div_lt_of_lt_mul idx.2⟩, ⟨idx.1 % n, Nat.mod_lt idx.1 hn⟩} :
          Finset (Fin n)))
      (fun idx hidx ↦ ?_) (fun idx₁ h₁ idx₂ h₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have hp := (Finset.mem_filter.mp hidx).2
      simp only [pBool, Bool.and_eq_true] at hp
      obtain ⟨ha, hb, _, haC, hbC, hadj⟩ := (codeEdgeBool_eq_true_iff I idx.2).mp hp.1.1
      have hanb := (nbrBit_eq_true_iff I u.2 ha).mp hp.1.2
      have hbnb := (nbrBit_eq_true_iff I u.2 hb).mp hp.2
      refine Finset.mem_filter.mpr ⟨mem_codeEdgeFinsets_iff.mpr
          ⟨_, haC, _, hbC, hadj, rfl⟩, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact hanb
      · rw [Finset.mem_singleton.mp hxb]; exact hbnb
    · have hp₁ := (Finset.mem_filter.mp h₁).2; have hp₂ := (Finset.mem_filter.mp h₂).2
      simp only [pBool, Bool.and_eq_true] at hp₁ hp₂
      obtain ⟨ha₁, hb₁, hlt₁, _, _, _⟩ := (codeEdgeBool_eq_true_iff I idx₁.2).mp hp₁.1.1
      obtain ⟨ha₂, hb₂, hlt₂, _, _, _⟩ := (codeEdgeBool_eq_true_iff I idx₂.2).mp hp₂.1.1
      obtain ⟨hdiv, hmod⟩ := pair_eq_pair_of_lt
        (show (⟨idx₁.1 / n, ha₁⟩ : Fin n) < ⟨idx₁.1 % n, hb₁⟩ from hlt₁)
        (show (⟨idx₂.1 / n, ha₂⟩ : Fin n) < ⟨idx₂.1 % n, hb₂⟩ from hlt₂) heq
      have hd := congrArg Fin.val hdiv; have hm := congrArg Fin.val hmod
      dsimp only at hd hm
      apply Fin.ext
      rw [← Nat.div_add_mod idx₁.1 n, ← Nat.div_add_mod idx₂.1 n, hd, hm]
    · rw [Finset.mem_filter, mem_codeEdgeFinsets_iff] at he
      rcases he with ⟨⟨a, ha, b, hb, hadj, rfl⟩, hsub⟩
      have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne (I.graph.ne_of_adj hadj)
      have hpick : ∀ x y : Fin I.numVerts, x ∈ I.code → y ∈ I.code → I.graph.Adj x y →
          x.1 < y.1 → x ∈ I.codeNeighborFinset u → y ∈ I.codeNeighborFinset u →
          ∃ idx, ∃ (_ : idx ∈ Fidx),
            (let hn : 0 < n := by have := idx.2; nlinarith
             ({⟨idx.1 / n, Nat.div_lt_of_lt_mul idx.2⟩,
               ⟨idx.1 % n, Nat.mod_lt idx.1 hn⟩} : Finset (Fin n))) = {x, y} := by
        intro x y hx hy hxy hlt hxnb hynb
        have hmul : x.1 * n + y.1 < n * n :=
          (Nat.add_lt_add_left y.2 _).trans_le
            (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ x.2)
        have hn : 0 < n := Nat.zero_lt_of_lt y.2
        have hdiv : (x.1 * n + y.1) / n = x.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt y.2, zero_add]
        have hmod : (x.1 * n + y.1) % n = y.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.2]
        refine ⟨⟨x.1 * n + y.1, hmul⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [pBool, Bool.and_eq_true, hdiv, hmod, (codeEdgeBool_eq_true_iff I hmul).mpr
            ⟨by rw [hdiv]; exact x.2, by rw [hmod]; exact y.2, by rw [hdiv, hmod]; exact hlt,
              by convert hx using 1; exact Fin.ext hdiv,
              by convert hy using 1; exact Fin.ext hmod,
              by convert hxy using 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)⟩,
            (nbrBit_eq_true_iff I u.2 x.2).mpr hxnb,
            (nbrBit_eq_true_iff I u.2 y.2).mpr hynb]; exact ⟨⟨trivial, trivial⟩, trivial⟩
        · ext z; simp [Fin.ext_iff, hdiv, hmod]
      have ha_nb := hsub (Finset.mem_insert_self a {b})
      have hb_nb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpick a b ha hb hadj hlt ha_nb hb_nb
      · obtain ⟨idx, hidx, heq⟩ := hpick b a hb ha hadj.symm hgt hb_nb ha_nb
        exact ⟨idx, hidx, heq.trans (Finset.pair_comm b a)⟩
  rw [sOneCount, hsplit, Finset.card_union_of_disjoint hdisj, card_filter_icZeroFinset_subset,
    ← nbrCount_eq_card, hlen, hcard_edge]

private lemma inAOne_eq_true_iff {I : IdCodeInstance} (h1 : I.IsCodeRegularOfDegree 1)
    (u : Fin I.numVerts) : inAOne I u.1 = true ↔ u ∈ prunedOneNonCodewords I := by
  rw [inAOne, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    mem_prunedOneNonCodewords_iff, card_pOneFinset, nbrCount_eq_card, sOneCount_eq_card]
  refine and_congr ⟨fun h hu ↦ Bool.noConfusion (h.symm.trans
      ((instanceCodeBit_eq_true_iff I u.2).mpr hu)),
    fun hu ↦ Bool.eq_false_iff.mpr fun h ↦ hu ((instanceCodeBit_eq_true_iff I u.2).mp h)⟩ ?_
  have hs := card_filter_icOneFinset_subset_le h1 u
  have hcard : (I.codeNeighborFinset u).card ≤ I.numVerts :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.numVerts)
  rw [clampPow2]
  rcases le_or_gt (2 ^ (I.codeNeighborFinset u).card) (subBoundM I) with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hgt.le]
    have h1' : ¬ subBoundM I -
        ((icOneFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset u).card - 1 ≤ I.numVerts := by
      dsimp only [subBoundM]; omega
    have h2' : ¬ 2 ^ (I.codeNeighborFinset u).card -
        ((icOneFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset u).card - 1 ≤ I.numVerts := by
      dsimp only [subBoundM] at hgt; omega
    exact iff_of_false h1' h2'

private lemma notIcOneBool_eq_true_iff (I : IdCodeInstance) (u₀ : Fin I.numVerts) (mask : ℕ) :
    notIcOneBool I u₀.1 mask = true ↔ decodedFinset I u₀.1 mask ∉ icOneFinset I := by
  rw [notIcOneBool, Bool.and_eq_true, Bool.not_eq_true', notIcZeroBool_eq_true_iff,
    mem_icOneFinset_iff, not_or]
  refine and_congr_right fun _ ↦ ?_
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, length_filter_inSubBool_eq,
    Bool.eq_false_iff (b := (List.range I.numVerts).all _), ne_eq]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · intro h hedge
    rcases mem_codeEdgeFinsets_iff.mp hedge with ⟨a, _, b, _, hadj, heq⟩
    have hcard : (decodedFinset I u₀.1 mask).card = 2 := by
      rw [← heq]; exact Finset.card_pair (I.graph.ne_of_adj hadj)
    rcases h with hne | hfail
    · exact hne hcard
    · refine hfail fun u hu v hv ↦ ?_
      by_cases hu_mem : inSubBool I u₀.1 mask u = true
      · by_cases hv_mem : inSubBool I u₀.1 mask v = true
        · by_cases huv : u = v
          · exact Or.inl (Or.inr (by simp [huv]))
          · right
            have hu_pair : (⟨u, hu⟩ : Fin I.numVerts) ∈ ({a, b} : Finset (Fin I.numVerts)) :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mem⟩
            have hv_pair : (⟨v, hv⟩ : Fin I.numVerts) ∈ ({a, b} : Finset (Fin I.numVerts)) :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mem⟩
            refine (instanceAdjBit_eq_true_iff I hu hv).mpr ?_
            rcases Finset.mem_insert.mp hu_pair with hua_eq | hua <;>
              rcases Finset.mem_insert.mp hv_pair with hvb_eq | hvb
            · exact (huv (congrArg Fin.val (hua_eq.trans hvb_eq.symm))).elim
            · rw [hua_eq, Finset.mem_singleton.mp hvb]; exact hadj
            · rw [Finset.mem_singleton.mp hua, hvb_eq]; exact hadj.symm
            · exfalso; apply huv; exact congrArg Fin.val
                ((Finset.mem_singleton.mp hua).trans (Finset.mem_singleton.mp hvb).symm)
        · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hv_mem)))
      · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hu_mem)))
  · intro hnot
    by_cases hcard : (decodedFinset I u₀.1 mask).card = 2
    · right; intro hall
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
      have haS : a ∈ decodedFinset I u₀.1 mask := heq ▸ Finset.mem_insert_self a {b}
      have hbS : b ∈ decodedFinset I u₀.1 mask :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have ha_sub : inSubBool I u₀.1 mask a.1 = true := (Finset.mem_filter.mp haS).2
      have hb_sub : inSubBool I u₀.1 mask b.1 = true := (Finset.mem_filter.mp hbS).2
      have hadj : I.graph.Adj a b := by
        rcases hall a.1 a.2 b.1 b.2 with h1 | h2
        · rcases h1 with (h1 | h1) | h1
          · exact Bool.noConfusion (h1.symm.trans ha_sub)
          · exact Bool.noConfusion (h1.symm.trans hb_sub)
          · exact absurd (Fin.ext (by simpa using h1)) hab
        · exact (instanceAdjBit_eq_true_iff I a.2 b.2).mp h2
      have haC := codeNeighborFinset_subset_code I u₀ (decodedFinset_subset_nbrs haS)
      have hbC := codeNeighborFinset_subset_code I u₀ (decodedFinset_subset_nbrs hbS)
      exact hnot (mem_codeEdgeFinsets_iff.mpr ⟨a, haC, b, hbC, hadj, heq.symm⟩)
    · exact Or.inl hcard

private noncomputable def decodedSumOne (I : IdCodeInstance) (y : ℕ) :
    Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts) :=
  let cut := I.numVerts * subBoundM I
  if y < cut then .inl (decodedFinset I (y / subBoundM I) (y % subBoundM I))
  else
    let idx := y - cut; let n := I.numVerts
    if h : idx < n * n then
      have hn : 0 < n := by nlinarith
      .inr {⟨idx / n, Nat.div_lt_of_lt_mul h⟩, ⟨idx % n, Nat.mod_lt idx hn⟩}
    else .inr ∅

/-- `deciderOne I = true` if and only if `I ∈ regularIdCodeLanguage 1`. -/
theorem deciderOne_eq_true_iff (I : IdCodeInstance) :
    deciderOne I = true ↔ I ∈ regularIdCodeLanguage 1 := by
  rw [deciderOne, Bool.and_eq_true, Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
    isCodeRegularOfDegreeDecider_eq_true_iff, mem_regularIdCodeLanguage_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun h1 ↦ ?_
  rw [isOrientedIdCode_iff_exists_auxOne_matching h1, bipartiteMatchingDecider_eq_true_iff]
  obtain ⟨hmem, hinj, hsurj⟩ := canonSubRep_mem_and_inj (I := I) (inA := inAOne I)
    (notForbidden := notIcOneBool I) (F := icOneFinset I)
    (fun u hu ↦ (two_pow_card_codeNeighborFinset_le_of_mem_prunedOne h1
      ((inAOne_eq_true_iff h1 u).mp hu)).trans_lt (by dsimp [subBoundM]; omega))
    fun u₀ mask _ _ ↦ notIcOneBool_eq_true_iff I u₀ mask
  let cut := I.numVerts * subBoundM I
  let Mtot := cut + I.numVerts * I.numVerts
  constructor
  · rintro ⟨m, hm_adj, hm_inj⟩
    refine ⟨fun u ↦ decodedSumOne I (m u), fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    · have huA := (inAOne_eq_true_iff h1 u).mpr hu
      obtain ⟨hy, hadj⟩ := hm_adj u huA
      dsimp only [adjOne] at hadj; dsimp only [decodedSumOne]
      split_ifs at hadj with hlt
      · simp only [decide_eq_true_eq] at hlt; simp only [hlt, ↓reduceIte]
        rw [isAuxOneNeighbor_inl_iff]; exact hmem hadj
      · simp only [decide_eq_true_eq] at hlt; simp only [hlt, ↓reduceIte]
        have hidx : m u - I.numVerts * subBoundM I < I.numVerts * I.numVerts := by omega
        simp only [hidx, ↓reduceDIte, isAuxOneNeighbor_inr_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hadj
        obtain ⟨ha, hb, _, haC, hbC, hAB⟩ := (codeEdgeBool_eq_true_iff I hidx).mp hadj.1
        refine ⟨mem_codeEdgeFinsets_iff.mpr ⟨_, haC, _, hbC, hAB, rfl⟩, ?_⟩
        rcases hadj.2 with hnbr | hnbr
        · exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
            (nbrBit_eq_true_iff I u.2 ha).mp hnbr⟩⟩
        · exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (nbrBit_eq_true_iff I u.2 hb).mp hnbr⟩⟩
    · have hu₁A := (inAOne_eq_true_iff h1 u₁).mpr hu₁
      have hu₂A := (inAOne_eq_true_iff h1 u₂).mpr hu₂
      obtain ⟨hy₁, hadj₁⟩ := hm_adj u₁ hu₁A; obtain ⟨hy₂, hadj₂⟩ := hm_adj u₂ hu₂A
      apply hm_inj hu₁A hu₂A
      dsimp only [adjOne] at hadj₁ hadj₂; dsimp only [decodedSumOne] at h12
      by_cases hlt₁ : m u₁ < cut <;> by_cases hlt₂ : m u₂ < cut <;>
        dsimp only [cut] at hlt₁ hlt₂
      · simp only [hlt₁, hlt₂, ↓reduceIte, Sum.inl.injEq] at h12
        simp only [decide_eq_true hlt₁, decide_eq_true hlt₂, ↓reduceIte, canonSubAdj,
          Bool.and_eq_true] at hadj₁ hadj₂
        exact hinj hadj₁.1 hadj₂.1 h12
      · simp only [hlt₁, hlt₂, ↓reduceIte] at h12; split_ifs at h12
      · simp only [hlt₁, hlt₂, ↓reduceIte] at h12; split_ifs at h12
      · have hidx₁ : m u₁ - I.numVerts * subBoundM I < I.numVerts * I.numVerts := by omega
        have hidx₂ : m u₂ - I.numVerts * subBoundM I < I.numVerts * I.numVerts := by omega
        simp only [hlt₁, hlt₂, ↓reduceIte, hidx₁, hidx₂, ↓reduceDIte, Sum.inr.injEq] at h12
        simp only [decide_eq_false hlt₁, decide_eq_false hlt₂, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hadj₁ hadj₂
        obtain ⟨ha₁, hb₁, hl₁, _, _, _⟩ := (codeEdgeBool_eq_true_iff I hidx₁).mp hadj₁.1
        obtain ⟨ha₂, hb₂, hl₂, _, _, _⟩ := (codeEdgeBool_eq_true_iff I hidx₂).mp hadj₂.1
        obtain ⟨hdiv, hmod⟩ := pair_eq_pair_of_lt
          (show (⟨(m u₁ - I.numVerts * subBoundM I) / I.numVerts, ha₁⟩ : Fin I.numVerts) <
            ⟨(m u₁ - I.numVerts * subBoundM I) % I.numVerts, hb₁⟩ from hl₁)
          (show (⟨(m u₂ - I.numVerts * subBoundM I) / I.numVerts, ha₂⟩ : Fin I.numVerts) <
            ⟨(m u₂ - I.numVerts * subBoundM I) % I.numVerts, hb₂⟩ from hl₂) h12
        have hd := congrArg Fin.val hdiv; have hm := congrArg Fin.val hmod
        dsimp only at hd hm
        have hdiff : m u₁ - I.numVerts * subBoundM I = m u₂ - I.numVerts * subBoundM I := by
          rw [← Nat.div_add_mod (m u₁ - I.numVerts * subBoundM I) I.numVerts,
            ← Nat.div_add_mod (m u₂ - I.numVerts * subBoundM I) I.numVerts, hd, hm]
        omega
  · rintro ⟨m, hm_mem, hm_inj⟩
    have hex_y : ∀ {u : Fin I.numVerts}, u ∈ prunedOneNonCodewords I →
        ∃ y < Mtot, adjOne I u.1 y = true ∧ decodedSumOne I y = m u := fun {u} hu ↦ by
      have haux := hm_mem u hu
      rcases hm : m u with S | e
      · rw [hm, isAuxOneNeighbor_inl_iff] at haux
        obtain ⟨y, hy_lt, hadj_y, hdec_y⟩ :=
          hsurj ((inAOne_eq_true_iff h1 u).mpr hu) (by rwa [← pOneFinset_def])
        refine ⟨y, hy_lt.trans_le (Nat.le_add_right _ _), ?_, ?_⟩
        · simp only [adjOne, decide_eq_true hy_lt, ↓reduceIte, hadj_y]
        · dsimp only [decodedSumOne]; simp only [hy_lt, ↓reduceIte, hdec_y]
      · rw [hm, isAuxOneNeighbor_inr_iff] at haux
        rcases mem_codeEdgeFinsets_iff.mp haux.1 with ⟨a, haC, b, hbC, hadjAB, rfl⟩
        have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne (I.graph.ne_of_adj hadjAB)
        have hpick : ∀ x y : Fin I.numVerts, x ∈ I.code → y ∈ I.code → I.graph.Adj x y →
            x.1 < y.1 → ({x, y} : Finset (Fin I.numVerts)) = {a, b} →
            ∃ z < Mtot, adjOne I u.1 z = true ∧ decodedSumOne I z = .inr {a, b} := by
          intro x y hx hy hxy hlt hpair
          have hmul : x.1 * I.numVerts + y.1 < I.numVerts * I.numVerts :=
            (Nat.add_lt_add_left y.2 _).trans_le
              (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ x.2)
          have hn : 0 < I.numVerts := Nat.zero_lt_of_lt y.2
          have hdiv : (x.1 * I.numVerts + y.1) / I.numVerts = x.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt y.2, zero_add]
          have hmod : (x.1 * I.numVerts + y.1) % I.numVerts = y.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.2]
          let z := cut + (x.1 * I.numVerts + y.1)
          have hz_ge : ¬ z < cut := by dsimp [z]; omega
          have hz_sub : z - cut = x.1 * I.numVerts + y.1 := by dsimp [z]; omega
          have hedge_b : codeEdgeBool I (x.1 * I.numVerts + y.1) = true :=
            (codeEdgeBool_eq_true_iff I hmul).mpr
              ⟨by rw [hdiv]; exact x.2, by rw [hmod]; exact y.2,
                by rw [hdiv, hmod]; exact hlt,
                by convert hx using 1; exact Fin.ext hdiv,
                by convert hy using 1; exact Fin.ext hmod,
                by convert hxy using 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)⟩
          have hnb : (nbrBit I u.1 x.1 || nbrBit I u.1 y.1) = true := by
            rcases haux.2 with ⟨w, hw⟩; rw [Finset.mem_inter] at hw
            rcases Finset.mem_insert.mp (hpair ▸ hw.1) with rfl | hwy
            · exact (Bool.or_eq_true _ _).mpr (Or.inl ((nbrBit_eq_true_iff I u.2 w.2).mpr hw.2))
            · have hwy' := Finset.mem_singleton.mp hwy; subst hwy'
              exact (Bool.or_eq_true _ _).mpr (Or.inr ((nbrBit_eq_true_iff I u.2 w.2).mpr hw.2))
          refine ⟨z, by dsimp [z, Mtot]; omega, ?_, ?_⟩
          · dsimp only [adjOne]; dsimp only [cut] at hz_ge hz_sub
            rw [decide_eq_false hz_ge]
            change codeEdgeBool I (z - I.numVerts * subBoundM I) &&
              (nbrBit I u.1 ((z - I.numVerts * subBoundM I) / I.numVerts) ||
                nbrBit I u.1 ((z - I.numVerts * subBoundM I) % I.numVerts)) = true
            rw [hz_sub, hdiv, hmod, hedge_b, hnb]; rfl
          · dsimp only [decodedSumOne]; dsimp only [cut] at hz_ge hz_sub
            simp only [hz_ge, ↓reduceIte, hz_sub, hmul, ↓reduceDIte, Sum.inr.injEq]
            have hset : ({⟨(x.1 * I.numVerts + y.1) / I.numVerts, Nat.div_lt_of_lt_mul hmul⟩,
                ⟨(x.1 * I.numVerts + y.1) % I.numVerts, Nat.mod_lt _ hn⟩} :
                Finset (Fin I.numVerts)) = {x, y} := by
              ext w; simp [Fin.ext_iff, hdiv, hmod]
            exact hset.trans hpair
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpick a b haC hbC hadjAB hlt rfl
        · exact hpick b a hbC haC hadjAB.symm hgt (Finset.pair_comm b a)
    let pick : Fin I.numVerts → ℕ := fun u ↦
      if hu : u ∈ prunedOneNonCodewords I then (hex_y hu).choose else 0
    have hpick_spec : ∀ {u : Fin I.numVerts} (hu : u ∈ prunedOneNonCodewords I),
        pick u < Mtot ∧ adjOne I u.1 (pick u) = true ∧ decodedSumOne I (pick u) = m u :=
      fun {u} hu ↦ by dsimp only [pick]; simp only [hu, ↓reduceDIte]; exact (hex_y hu).choose_spec
    refine ⟨pick, fun u huA ↦ ?_, fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    · have hu := (inAOne_eq_true_iff h1 u).mp huA
      exact ⟨(hpick_spec hu).1, (hpick_spec hu).2.1⟩
    · have hu₁' := (inAOne_eq_true_iff h1 u₁).mp hu₁
      have hu₂' := (inAOne_eq_true_iff h1 u₂).mp hu₂
      apply hm_inj hu₁' hu₂'
      rw [← (hpick_spec hu₁').2.2, ← (hpick_spec hu₂').2.2, h12]

private lemma computableInPolyTime_codeEdgeBool :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ codeEdgeBool p.1 p.2) := by
  let enc := encodeProdList encodeIdCodeInstance unaryUnit
  have hI : ComputableInPolyTime enc encodeIdCodeInstance Prod.fst := pfst
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hn := hI.comp computableInPolyTime_numVerts
  have ha := pdiv hidx hn; have hb := pmod hidx hn
  exact (((plt ha hb).and ((hI.prodMk ha).comp computableInPolyTime_codeBit)).and
    ((hI.prodMk hb).comp computableInPolyTime_codeBit)).and
    (((hI.prodMk ha).prodMk hb).comp computableInPolyTime_adjBit)

private lemma computableInPolyTime_sOneCount :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
      (fun p ↦ sOneCount p.1 p.2) := by
  let encIu := encodeProdList encodeIdCodeInstance unaryUnit
  let encIux := encodeProdList encIu unaryUnit
  have hI : ComputableInPolyTime encIux encodeIdCodeInstance (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime encIux unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hidx : ComputableInPolyTime encIux unaryUnit Prod.snd := psnd
  have hn := hI.comp computableInPolyTime_numVerts
  have ha := pdiv hidx hn; have hb := pmod hidx hn
  have hbody := ((hI.prodMk hidx).comp computableInPolyTime_codeEdgeBool).and
    (((hI.prodMk hu).prodMk ha).comp computableInPolyTime_nbrBit) |>.and
      (((hI.prodMk hu).prodMk hb).comp computableInPolyTime_nbrBit)
  have hN : ComputableInPolyTime encIu unaryUnit (fun q ↦ q.1.numVerts) :=
    pfst.comp computableInPolyTime_numVerts
  exact padd computableInPolyTime_nbrCount ((pmul hN hN).count_lt hbody)

private lemma computableInPolyTime_inAOne :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ inAOne p.1 p.2) :=
  computableInPolyTime_codeBit.not.and
    (ple (psub (psub (((pfst.comp computableInPolyTime_subBoundM).prodMk
      computableInPolyTime_nbrCount).comp computableInPolyTime_clampPow2)
      computableInPolyTime_sOneCount) (pconst 1)) (pfst.comp computableInPolyTime_numVerts))

/-- `deciderOne` is computable in polynomial time under `encodeIdCodeInstance`. -/
theorem computableInPolyTime_deciderOne :
    ComputableInPolyTime encodeIdCodeInstance encodeBool deciderOne := by
  let encIum := encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
  have hI : ComputableInPolyTime encIum encodeIdCodeInstance (fun p ↦ p.1.1) := pfst.comp pfst
  have hu₀ : ComputableInPolyTime encIum unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hmask : ComputableInPolyTime encIum unaryUnit Prod.snd := psnd
  have hN := hI.comp computableInPolyTime_numVerts
  have hnotIcZero := (hN.count_lt computableInPolyTime_inSubBool).prodMk (pconst 1) |>.comp
    computableInPolyTime_eq_unary |>.not
  let enc1 := encodeProdList encIum unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hInSubA : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ inSubBool q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2) :=
    (pfst.comp pfst |>.prodMk (pfst.comp psnd)).comp computableInPolyTime_inSubBool
  have hInSubB : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ inSubBool q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2) :=
    (pfst.comp pfst |>.prodMk psnd).comp computableInPolyTime_inSubBool
  have hAdjAB : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ instanceAdjBit q.1.1.1.1 q.1.2 q.2) :=
    ((((pfst.comp pfst).comp hI).prodMk (pfst.comp psnd)).prodMk psnd).comp
      computableInPolyTime_adjBit
  have hisEdge := (peq (hN.count_lt computableInPolyTime_inSubBool) (pconst 2)).and
    (hN.forall_lt ((pfst.comp hN).forall_lt
      (((hInSubA.and hInSubB).and (peq (pfst.comp psnd) psnd).not).not.or hAdjAB)))
  have hnotIcOne : ComputableInPolyTime encIum encodeBool
      (fun p ↦ notIcOneBool p.1.1 p.1.2 p.2) :=
    (hnotIcZero.and hisEdge.not).of_eq fun _ ↦ rfl
  let encIuy := encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
  have hIy : ComputableInPolyTime encIuy encodeIdCodeInstance (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime encIuy unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hy : ComputableInPolyTime encIuy unaryUnit Prod.snd := psnd
  have hn := hIy.comp computableInPolyTime_numVerts
  have hcut := pmul hn (hIy.comp computableInPolyTime_subBoundM)
  have hidx := psub hy hcut; have ha := pdiv hidx hn; have hb := pmod hidx hn
  have hadjBranch := ((hIy.prodMk hidx).comp computableInPolyTime_codeEdgeBool).and
    ((((hIy.prodMk hu).prodMk ha).comp computableInPolyTime_nbrBit).or
      (((hIy.prodMk hu).prodMk hb).comp computableInPolyTime_nbrBit))
  have hadjOne : ComputableInPolyTime encIuy encodeBool (fun q ↦ adjOne q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt hy hcut)
      (computableInPolyTime_canonSubAdj computableInPolyTime_inAOne hnotIcOne)
      hadjBranch).of_eq fun _ ↦ rfl
  exact (computableInPolyTime_hasNonemptyCodeDecider.and
    (computableInPolyTime_isCodeRegularOfDegree 1)).and
    (computableInPolyTime_bipartiteMatchingDecider computableInPolyTime_numVerts
      (padd (pmul computableInPolyTime_numVerts computableInPolyTime_subBoundM)
        (pmul computableInPolyTime_numVerts computableInPolyTime_numVerts))
      computableInPolyTime_inAOne hadjOne)

/-- Polynomial-time decidability for $1$-regular code subgraphs: $\mathcal{F}_1$-\textsc{Id-Code}
(`regularIdCodeLanguage 1`) belongs to `Computability.InP encodeIdCodeInstance`. -/
theorem regularIdCodeLanguage_one_inP :
    InP encodeIdCodeInstance (regularIdCodeLanguage 1) :=
  inP_iff.mpr ⟨deciderOne, fun I ↦ (deciderOne_eq_true_iff I).symm,
    computableInPolyTime_deciderOne⟩

end Papers.arxiv_2608_26593

