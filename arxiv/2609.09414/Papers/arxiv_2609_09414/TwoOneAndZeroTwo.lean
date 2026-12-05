module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Abdollahi, J. Bagherian, F. Jafari, M.
   Khatami, Z. Shokoohi, R. Sobhani, "Existence of regular sets in circulant quartic graphs: a
   complete characterization", arXiv:2609.09414v2, https://arxiv.org/abs/2609.09414v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09414.CosetUniformity
public import Papers.arxiv_2609_09414.CyclotomicLemmas

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# `(2, 1)`-, `(3, 2)`-, `(0, 2)`-, and `(2, 4)`-Regular Sets in Circulant Quartic Graphs

This module formalizes Cases 3 and 13 of Theorem 1.3, the modulo-`3`
normalization lemma supporting Proposition 1.5, the Section 6
(`\label{sec:remaining}`, Subsection 6.3) proofs combining `\label{lem:constructions}`, and
`\label{prop:podd}`(a)–(b), and the
complement-dual characterizations for `(3, 2)`- and
`(2, 4)`-regular sets in `submission_revised_v7.tex`
(`arXiv:2609.09414v2`).

## Main declarations

* `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_mod_three`: normalizing
  `circulantQuarticGraph (3 * m) k ℓ` with `Nat.Coprime k ℓ` to `k₁ % 3 = 1` and
  `ℓ₁ % 3 = 0 ∨ ℓ₁ % 3 = 1` (supporting `\label{prop:completeness}`).
* `Papers.arxiv_2609_09414.isRegularSet_two_one_of_mod_three_one_zero`,
  `Papers.arxiv_2609_09414.hasRegularSet_two_one_iff_three_dvd`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_two_one_of_mod_three_one_one`: complete
  characterization of `(2, 1)`-regular sets (`\label{thm:main}` Case 13, proved in
  `\label{sec:remaining}` via `\label{lem:constructions}`, and
  `\label{prop:podd}`(a)).
* `Papers.arxiv_2609_09414.isRegularSet_three_two_of_mod_three_one_zero`,
  `Papers.arxiv_2609_09414.hasRegularSet_three_two_iff_three_dvd`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_three_two_of_mod_three_one_one`: complement
  characterization of `(3, 2)`-regular sets via `\label{ComplementaryRelation}` applied to
  `(2, 1)` (`\label{thm:main}` Case 13).
* `Papers.arxiv_2609_09414.isRegularSet_zero_two_of_mod_three_one_one`,
  `Papers.arxiv_2609_09414.hasRegularSet_zero_two_iff_three_dvd`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_zero_two_of_mod_three_one_zero`: complete
  characterization of `(0, 2)`-regular sets (`\label{thm:main}` Case 3, proved in
  `\label{sec:remaining}` via `\label{lem:constructions}`, and
  `\label{prop:podd}`(b)).
* `Papers.arxiv_2609_09414.isRegularSet_two_four_of_mod_three_one_one`,
  `Papers.arxiv_2609_09414.hasRegularSet_two_four_iff_three_dvd`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_two_four_of_mod_three_one_zero`: complement
  characterization of `(2, 4)`-regular sets via `\label{ComplementaryRelation}` applied to
  `(0, 2)` (`\label{thm:main}` Case 3).

## Source correspondence

Formalizes Cases 3 and 13 of `\label{thm:main}` and their complement duals via
`\label{ComplementaryRelation}` from `submission_revised_v7.tex`
(`arXiv:2609.09414v2`), together with the modulo-`3` normal form supporting
`\label{prop:completeness}` and the Section 6 (`\label{sec:remaining}`, Subsection 6.3) proofs
combining `\label{lem:constructions}`, and
`\label{prop:podd}`(a)–(b) (with the supporting prime-`3` cyclotomic root-sum nonvanishing
lemmas already proved in `Papers.arxiv_2609_09414.CyclotomicLemmas`). Redundant connectedness
and positivity assumptions are omitted where `4`-regularity suffices.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix
open Polynomial

/-! ### Shared Helpers for Circulant Quartic Graphs Modulo `3` and `3 ^ α` -/

section SharedHelpers

private lemma circulantQuartic_fin4_bij {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
    Function.Injective f ∧ Finset.univ.image f = circulantQuarticFinset n k ℓ := by
  intro f
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have hrange : Finset.univ.image f = circulantQuarticFinset n k ℓ := by
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_circulantQuarticFinset]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [hrange, hcard4, Finset.card_univ, Fintype.card_fin]
  exact ⟨fun a b hab ↦
    (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ a) (Finset.mem_univ b) hab, hrange⟩

private lemma card_filter_circulantQuarticFinset {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (P : Multiplicative (ZMod n) → Prop) [DecidablePred P] :
    ((circulantQuarticFinset n k ℓ).filter P).card =
      (Finset.univ.filter fun t : Fin 4 ↦ P (circulantGen n (![k, -k, ℓ, -ℓ] t))).card := by
  obtain ⟨hinj, hrange⟩ := circulantQuartic_fin4_bij hreg
  let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
  have hfilt : (Finset.univ.image f).filter P = (Finset.univ.filter fun t ↦ P (f t)).image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, rfl⟩, hP⟩
      exact ⟨t, hP, rfl⟩
    · rintro ⟨t, hP, rfl⟩
      exact ⟨⟨t, rfl⟩, hP⟩
  rw [← hrange, hfilt, Finset.card_image_of_injective _ hinj]

private lemma card_neighborFinset_inter_quartic {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (Cfin : Finset (Multiplicative (ZMod n))) (a : ℤ) :
    #((circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin) =
      (Finset.univ.filter fun t : Fin 4 ↦
        circulantGen n (a + ![k, -k, ℓ, -ℓ] t) ∈ Cfin).card := by
  classical
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard4
  have hsymm : ∀ s ∈ circulantQuarticFinset n k ℓ, s⁻¹ ∈ circulantQuarticFinset n k ℓ :=
    fun _ hs ↦ inv_mem_circulantQuarticFinset hs
  have hnb : (circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) =
      (circulantQuarticFinset n k ℓ).image (circulantGen n a * ·) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, circulantQuarticGraph_def, circulantQuarticSet_def,
      SimpleGraph.mulCayley_adj_iff_mem_of_symm h1 hsymm, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun h ↦ ⟨(circulantGen n a)⁻¹ * w, h, mul_inv_cancel_left _ _⟩,
      fun ⟨s, hs, hsw⟩ ↦ by simpa [← hsw] using hs⟩
  have hinter :
      ((circulantQuarticFinset n k ℓ).image (circulantGen n a * ·)) ∩ Cfin =
        ((circulantQuarticFinset n k ℓ).filter (fun s ↦ circulantGen n a * s ∈ Cfin)).image
          (circulantGen n a * ·) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hwC⟩
      exact ⟨s, ⟨hs, hwC⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hwC⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, hwC⟩
  rw [hnb, hinter, Finset.card_image_of_injective _ (mul_right_injective _),
    card_filter_circulantQuarticFinset hreg]
  congr 1
  ext t
  simp [circulantGen_add]

private lemma compl_circulantSubgroup_three_eq {n : ℕ} (h3 : 3 ∣ n) :
    (circulantSubgroup n 3 : Set (Multiplicative (ZMod n)))ᶜ =
      circulantGen n 1 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 2 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) := by
  ext v
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
  have hv : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
  rw [hv, Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, mem_circulantSubgroup_iff_dvd h3,
    mem_leftCoset_circulantSubgroup_iff h3, mem_leftCoset_circulantSubgroup_iff h3]
  omega

private lemma exists_max_three_pow_dvd {n : ℕ} [NeZero n] (h9 : 9 ∣ n) :
    ∃ α : ℕ, 2 ≤ α ∧ 3 ^ α ∣ n ∧ ¬ 3 ^ (α + 1) ∣ n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  refine ⟨n.factorization 3, ?_, Nat.ordProj_dvd n 3, ?_⟩
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (by simpa using h9)
  · intro h
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h
    omega

private lemma three_dvd_toNat_emod_three_pow_iff {α : ℕ} (hα : 0 < α) (x : ℤ) :
    3 ∣ (x % ((3 ^ α : ℕ) : ℤ)).toNat ↔ x % 3 = 0 := by
  have hm_pos : (0 : ℤ) < ((3 ^ α : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos (by decide) α)
  have hnn : 0 ≤ x % ((3 ^ α : ℕ) : ℤ) := Int.emod_nonneg x hm_pos.ne'
  have h3m : (3 : ℤ) ∣ ((3 ^ α : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 hα.ne'
  rw [← Int.natCast_dvd_natCast, Int.ofNat_toNat, max_eq_left hnn, Int.dvd_iff_emod_eq_zero,
    Nat.cast_ofNat, Int.emod_emod_of_dvd x h3m]

private lemma exists_finset_card_mul_of_hasRegularSet {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (h : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b) :
    ∃ Cfin : Finset (Multiplicative (ZMod n)),
      (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (Cfin : Set (Multiplicative (ZMod n))) ∧
        (Cfin.card : ℤ) * (4 + (b : ℤ) - a) = (b : ℤ) * n := by
  classical
  obtain ⟨C, hC⟩ := h
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard
  have hid := card_mul_eq_zmod h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hCfin
  rw [hcard] at hid
  exact ⟨Cfin, hCfin, hid⟩

private lemma isRegularSet_circulantSubgroup_three {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (h3 : 3 ∣ n)
    (hin : ∀ x : ℤ, x % 3 = 0 →
      (if (x + k) % 3 = 0 then 1 else 0) + (if (x + -k) % 3 = 0 then 1 else 0) +
        (if (x + ℓ) % 3 = 0 then 1 else 0) + (if (x + -ℓ) % 3 = 0 then 1 else 0) = a)
    (hout : ∀ x : ℤ, x % 3 ≠ 0 →
      (if (x + k) % 3 = 0 then 1 else 0) + (if (x + -k) % 3 = 0 then 1 else 0) +
        (if (x + ℓ) % 3 = 0 then 1 else 0) + (if (x + -ℓ) % 3 = 0 then 1 else 0) = b) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) := by
  classical
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter (· ∈ circulantSubgroup n 3)
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) := by
    ext v; simp [Cfin]
  have hmem_iff : ∀ x : ℤ, circulantGen n x ∈ Cfin ↔ x % 3 = 0 := fun x ↦ by
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_circulantSubgroup_iff_dvd h3, Int.dvd_iff_emod_eq_zero, Nat.cast_ofNat]
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (circulantSubgroup n 3).one_mem⟩⟩,
    fun huniv ↦ ?_, ?_, ?_⟩
  · have h1 : circulantGen n 1 ∈ Cfin := huniv ▸ Finset.mem_univ _
    rw [hmem_iff] at h1
    omega
  · intro v hv
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n x := by rw [circulantGen_def, hx, ofAdd_toAdd]
    rw [hv_eq] at hv ⊢
    rw [card_neighborFinset_inter_quartic hreg Cfin x, Finset.card_filter, Fin.sum_univ_four]
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmem_iff]
      using hin x ((hmem_iff x).mp hv)
  · intro v hv
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n x := by rw [circulantGen_def, hx, ofAdd_toAdd]
    rw [hv_eq] at hv ⊢
    rw [card_neighborFinset_inter_quartic hreg Cfin x, Finset.card_filter, Fin.sum_univ_four]
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmem_iff]
      using hout x (mt (hmem_iff x).mpr hv)

private lemma sum_cosetShiftCoeff_quartic_mul_pow {n m a b : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : m ∣ n) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {ω : ℂ} (hω : ω ^ m = 1) (j : Fin m) :
    ∑ d : Fin m, (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) *
        (ω ^ (j : ℕ)) ^ (d : ℕ) =
      (((b : ℤ) - a : ℤ) : ℂ) +
        ∑ t : Fin 4, ω ^ ((((![k, -k, ℓ, -ℓ] t) % (m : ℤ)).toNat * (j : ℕ)) % m) := by
  classical
  have hm_posZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm0
  let i : Fin 4 → ℕ := fun t ↦ ((![k, -k, ℓ, -ℓ] t) % (m : ℤ)).toNat
  have hi_cast : ∀ t : Fin 4, (i t : ℤ) = (![k, -k, ℓ, -ℓ] t) % (m : ℤ) := fun t ↦ by
    dsimp only [i]
    rw [Int.ofNat_toNat, max_eq_left (Int.emod_nonneg _ hm_posZ.ne')]
  have hi_lt : ∀ t : Fin 4, i t < m := fun t ↦ by
    have hlt := Int.emod_lt_of_pos (![k, -k, ℓ, -ℓ] t) hm_posZ
    have hcast := hi_cast t
    omega
  have hcoset_eq : ∀ d : Fin m,
      cosetCount n m (circulantQuarticFinset n k ℓ) d =
        (Finset.univ.filter fun t : Fin 4 ↦ i t = (d : ℕ)).card := fun d ↦ by
    rw [cosetCount_def, cosetSlice_def, card_filter_circulantQuarticFinset hreg]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_leftCoset_circulantSubgroup_iff hm]
    constructor
    · rintro ⟨q, hq⟩
      have hx : ![k, -k, ℓ, -ℓ] t = (m : ℤ) * q + (d : ℤ) := by linarith
      have hmod : (![k, -k, ℓ, -ℓ] t) % (m : ℤ) = (d : ℤ) := by
        rw [hx, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr d.isLt)]
      exact Int.ofNat.inj ((hi_cast t).trans hmod)
    · intro hEq
      have hdiv := Int.mul_ediv_add_emod (![k, -k, ℓ, -ℓ] t) (m : ℤ)
      have hmod : (![k, -k, ℓ, -ℓ] t) % (m : ℤ) = (d : ℤ) := by
        rw [← hi_cast t, hEq]
      exact ⟨(![k, -k, ℓ, -ℓ] t) / (m : ℤ), by linarith⟩
  simp_rw [cosetShiftCoeff_def, Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hshift :
      ∑ d : Fin m, ((if (d : ℕ) = 0 then (b : ℤ) - a else 0 : ℤ) : ℂ) *
          (ω ^ (j : ℕ)) ^ (d : ℕ) =
        (((b : ℤ) - a : ℤ) : ℂ) := by
    rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
    · simp
    · intro d _ hd
      have hne : (d : ℕ) ≠ 0 := fun h0 ↦ hd (Fin.ext h0)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hmain :
      ∑ d : Fin m, ((cosetCount n m (circulantQuarticFinset n k ℓ) d : ℤ) : ℂ) *
          (ω ^ (j : ℕ)) ^ (d : ℕ) =
        ∑ t : Fin 4, ω ^ ((i t * (j : ℕ)) % m) := by
    have hrew : ∀ d : Fin m,
        ((cosetCount n m (circulantQuarticFinset n k ℓ) d : ℤ) : ℂ) =
          ∑ t : Fin 4, if i t = (d : ℕ) then (1 : ℂ) else 0 := fun d ↦ by
      rw [hcoset_eq d, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hrew, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (⟨i t, hi_lt t⟩ : Fin m)]
    · simp only [↓reduceIte, one_mul, ← pow_mul, mul_comm (j : ℕ) (i t)]
      conv_lhs => rw [← Nat.div_add_mod (i t * (j : ℕ)) m, pow_add, pow_mul, hω, one_pow, one_mul]
    · intro d _ hd
      have hne : i t ≠ (d : ℕ) := fun h ↦ hd (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hmain, hshift, add_comm]

private lemma false_of_three_pow_eigenvalues_ne_zero {n a b α : ℕ} [NeZero n]
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {Cfin : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      (Cfin : Set (Multiplicative (ZMod n))))
    (h3C : 3 * Cfin.card = n) (h3α : 3 ^ α ∣ n) (h3α1 : ¬ 3 ^ (α + 1) ∣ n)
    (hsum_ne : (4 : ℤ) + b - a ≠ 0)
    (heig : ∀ {ω : ℂ}, IsPrimitiveRoot ω (3 ^ α) → ∀ j : Fin (3 ^ α),
      (((b : ℤ) - a : ℤ) : ℂ) +
        ∑ t : Fin 4,
          ω ^ ((((![k, -k, ℓ, -ℓ] t) % ((3 ^ α : ℕ) : ℤ)).toNat * (j : ℕ)) % 3 ^ α) ≠ 0) :
    False := by
  have hm0 : 0 < 3 ^ α := pow_pos (by decide) α
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((3 ^ α : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (3 ^ α) := Complex.isPrimitiveRoot_exp (3 ^ α) hm0.ne'
  have haeval : ∀ j : Fin (3 ^ α),
      ∑ d : Fin (3 ^ α),
        (cosetShiftCoeff n (3 ^ α) (circulantQuarticFinset n k ℓ) a b d : ℂ) *
          (ω ^ (j : ℕ)) ^ (d : ℕ) ≠ 0 := fun j ↦ by
    rw [sum_cosetShiftCoeff_quartic_mul_pow hm0 h3α hreg hω.pow_eq_one j]
    exact heig hω j
  have hdet := det_circulant_rat_ne_zero_of_forall_aeval_ne_zero hω _ haeval
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard4
  have hsymm : ∀ s ∈ circulantQuarticFinset n k ℓ, s⁻¹ ∈ circulantQuarticFinset n k ℓ :=
    fun _ hs ↦ inv_mem_circulantQuarticFinset hs
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet a b (Cfin : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hC
  have hsum' : ((circulantQuarticFinset n k ℓ).card : ℤ) + b - a ≠ 0 := by
    rw [hcard4]
    exact hsum_ne
  obtain ⟨_, h3α_dvd_C, _⟩ :=
    cosetCount_eq_const_of_det_ne_zero hm0 h3α h1 hsymm hC' hdet hsum'
  obtain ⟨q, hq⟩ := h3α_dvd_C
  apply h3α1
  refine ⟨q, ?_⟩
  rw [← h3C, hq, pow_succ']
  ring

private lemma three_add_sum_three_pow_ne_zero {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (3 ^ α)) {e : Fin 3 → ℕ}
    (he : ∀ t : Fin 3, 1 ≤ e t ∧ e t ≤ 3 ^ α - 1) :
    (3 : ℂ) + ∑ t : Fin 3, ω ^ e t ≠ 0 := by
  intro hsum
  let P : ℤ[X] := C (3 : ℤ) + ∑ t : Fin 3, C (1 : ℤ) * X ^ e t
  have hP_eval : Polynomial.aeval ω P = 0 := by
    simpa [P, map_add, map_sum, map_mul, map_pow, map_ofNat, aeval_C, aeval_X, eq_intCast]
      using hsum
  obtain ⟨Ψ, hΨ⟩ := cyclotomic_dvd_int_of_aeval_zero (pow_pos (by decide) α) hω P hP_eval
  have hc1 := coeff_prime_pow_sum_eq_of_cyclotomic_mul Nat.prime_three hα 3 (fun _ ↦ 1) e he hΨ
    (j := 1) (by decide)
  have hc2 := coeff_prime_pow_sum_eq_of_cyclotomic_mul Nat.prime_three hα 3 (fun _ ↦ 1) e he hΨ
    (j := 2) (by decide)
  have hcoeff_card : ∀ {j : ℕ}, 1 ≤ j →
      P.coeff (j * 3 ^ (α - 1)) =
        (((Finset.univ.filter fun t : Fin 3 ↦ e t = j * 3 ^ (α - 1)).card : ℕ) : ℤ) := by
    intro j hj
    have hpow_ne : j * 3 ^ (α - 1) ≠ 0 :=
      Nat.ne_of_gt (mul_pos hj (pow_pos (by decide) (α - 1)))
    rw [Finset.card_filter]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, hpow_ne, ↓reduceIte,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]
  let A := Finset.univ.filter fun t : Fin 3 ↦ e t = 1 * 3 ^ (α - 1)
  let B := Finset.univ.filter fun t : Fin 3 ↦ e t = 2 * 3 ^ (α - 1)
  have hA : (A.card : ℤ) = 3 := (hcoeff_card le_rfl).symm.trans hc1
  have hB : (B.card : ℤ) = 3 := (hcoeff_card (by decide)).symm.trans hc2
  have h3_pos : 0 < 3 ^ (α - 1) := pow_pos (by decide) (α - 1)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun t _ htA htB ↦ by omega
  have hcard_le : A.card + B.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  omega

end SharedHelpers

/-! ### Normalization Modulo `3` (Supporting `\label{prop:completeness}`) -/

section ModuloThreeNormalization

private lemma circulantQuarticGraph_iso_mod_three_of_not_dvd {m k ℓ : ℕ} (hm : 0 < m)
    (hk : 0 < k) (hℓ : 0 < ℓ) (h3k : ¬ 3 ∣ k) :
    ∃ k₁ ℓ₁ : ℕ, 0 < k₁ ∧ 0 < ℓ₁ ∧ k₁ % 3 = 1 ∧ (ℓ₁ % 3 = 0 ∨ ℓ₁ % 3 = 1) ∧
      Nonempty (circulantQuarticGraph (3 * m) k ℓ ≃g circulantQuarticGraph (3 * m) k₁ ℓ₁) := by
  have hcop3 : Nat.Coprime k 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3k).symm
  obtain ⟨y, hy_pos, hy_cop, hy_mod⟩ :=
    exists_pos_coprime_mul_modEq (mul_pos (by decide : 0 < 3) hm) (dvd_mul_right 3 m) hcop3
  have hk₁_mod : (k * y) % 3 = 1 := by simpa [Nat.ModEq] using hy_mod
  obtain ⟨iso⟩ := circulantQuarticGraph_iso_mul_coprime hy_cop (k : ℤ) (ℓ : ℤ)
  have iso' : circulantQuarticGraph (3 * m) k ℓ ≃g
      circulantQuarticGraph (3 * m) ((k * y : ℕ) : ℤ) ((ℓ * y : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using iso
  by_cases hℓ_mod : (ℓ * y) % 3 = 0 ∨ (ℓ * y) % 3 = 1
  · exact ⟨k * y, ℓ * y, mul_pos hk hy_pos, mul_pos hℓ hy_pos, hk₁_mod, hℓ_mod, ⟨iso'⟩⟩
  · have hℓ_mod2 : (ℓ * y) % 3 = 2 := by omega
    let r : ℕ := (ℓ * y) % (3 * m)
    have hr_lt : r < 3 * m := Nat.mod_lt _ (mul_pos (by decide : 0 < 3) hm)
    have hr_mod3 : r % 3 = 2 := by
      rw [Nat.mod_mod_of_dvd (ℓ * y) (dvd_mul_right 3 m), hℓ_mod2]
    let ℓ₁ : ℕ := 3 * m - r
    have hℓ₁_pos : 0 < ℓ₁ := by omega
    have hℓ₁_mod : ℓ₁ % 3 = 1 := by omega
    have hgen_eq :
        circulantGen (3 * m) (ℓ₁ : ℤ) = circulantGen (3 * m) (-((ℓ * y : ℕ) : ℤ)) := by
      rw [circulantGen_eq_iff_dvd]
      have hdiv := Nat.div_add_mod (ℓ * y) (3 * m)
      refine ⟨1 + (((ℓ * y) / (3 * m) : ℕ) : ℤ), ?_⟩
      have hr_le : r ≤ 3 * m := hr_lt.le
      have hdivZ : ((3 * m : ℕ) : ℤ) * (((ℓ * y) / (3 * m) : ℕ) : ℤ) + (r : ℤ) =
          ((ℓ * y : ℕ) : ℤ) := by exact_mod_cast hdiv
      have hsubZ : (ℓ₁ : ℤ) = ((3 * m : ℕ) : ℤ) - (r : ℤ) := by
        dsimp only [ℓ₁]
        omega
      linarith
    have hgen_neg :
        circulantGen (3 * m) (-(ℓ₁ : ℤ)) = circulantGen (3 * m) ((ℓ * y : ℕ) : ℤ) := by
      rw [circulantGen_neg, hgen_eq, circulantGen_neg, inv_inv]
    have hgraph_eq :
        circulantQuarticGraph (3 * m) ((k * y : ℕ) : ℤ) ((ℓ * y : ℕ) : ℤ) =
          circulantQuarticGraph (3 * m) ((k * y : ℕ) : ℤ) (ℓ₁ : ℤ) := by
      have hset :
          circulantQuarticSet (3 * m) ((k * y : ℕ) : ℤ) ((ℓ * y : ℕ) : ℤ) =
            circulantQuarticSet (3 * m) ((k * y : ℕ) : ℤ) (ℓ₁ : ℤ) := by
        ext g
        simp only [mem_circulantQuarticSet, hgen_eq, hgen_neg]
        tauto
      rw [circulantQuarticGraph_def, circulantQuarticGraph_def, hset]
    exact ⟨k * y, ℓ₁, mul_pos hk hy_pos, hℓ₁_pos, hk₁_mod, Or.inr hℓ₁_mod,
      ⟨hgraph_eq ▸ iso'⟩⟩

/-- Normalization modulo `3` (supporting `\label{prop:completeness}`): for `0 < m`, `0 < k`,
`0 < ℓ`, and `Nat.Coprime k ℓ`, `circulantQuarticGraph (3 * m) k ℓ` is isomorphic to
`circulantQuarticGraph (3 * m) k₁ ℓ₁` for positive integers `k₁, ℓ₁` with `k₁ % 3 = 1` and
`ℓ₁ % 3 = 0 ∨ ℓ₁ % 3 = 1`. -/
theorem circulantQuarticGraph_iso_mod_three {m k ℓ : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hℓ : 0 < ℓ) (hcop : Nat.Coprime k ℓ) :
    ∃ k₁ ℓ₁ : ℕ, 0 < k₁ ∧ 0 < ℓ₁ ∧ k₁ % 3 = 1 ∧ (ℓ₁ % 3 = 0 ∨ ℓ₁ % 3 = 1) ∧
      Nonempty (circulantQuarticGraph (3 * m) k ℓ ≃g circulantQuarticGraph (3 * m) k₁ ℓ₁) := by
  by_cases h3k : 3 ∣ k
  · have h3ℓ : ¬ 3 ∣ ℓ := fun h3ℓ ↦ by
      have h3g : 3 ∣ Nat.gcd k ℓ := Nat.dvd_gcd h3k h3ℓ
      rw [hcop] at h3g
      omega
    obtain ⟨k₁, ℓ₁, hk₁, hℓ₁, hk₁m, hℓ₁m, ⟨iso⟩⟩ :=
      circulantQuarticGraph_iso_mod_three_of_not_dvd hm hℓ hk h3ℓ
    rw [circulantQuarticGraph_symm_params]
    exact ⟨k₁, ℓ₁, hk₁, hℓ₁, hk₁m, hℓ₁m, ⟨iso⟩⟩
  · exact circulantQuarticGraph_iso_mod_three_of_not_dvd hm hk hℓ h3k

end ModuloThreeNormalization

/-! ### `(2, 1)`- and `(3, 2)`-Regular Sets (`\label{thm:main}` Case 13) -/

section TwoOneAndThreeTwo

/-- Explicit `(2, 1)`-regular set witness `circulantSubgroup n 3` in a `4`-regular circulant
quartic graph when `3 ∣ n` and one jump is `≡ 1 [ZMOD 3]` while the other is `≡ 0 [ZMOD 3]`
(`\label{thm:main}` Case 13(i), `\label{lem:constructions}` in `\label{sec:remaining}`). -/
theorem isRegularSet_two_one_of_mod_three_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) (h3 : 3 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 1
      (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) := by
  refine isRegularSet_circulantSubgroup_three hreg h3 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
    · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
        show (x + ℓ) % 3 = 0 by omega, show (x + -ℓ) % 3 = 0 by omega]
    · simp [show (x + k) % 3 = 0 by omega, show (x + -k) % 3 = 0 by omega,
        show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]
  · rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with hx1 | hx2 <;>
      rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
    · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 = 0 by omega,
        show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]
    · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
        show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 = 0 by omega]
    · simp [show (x + k) % 3 = 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
        show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]
    · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
        show (x + ℓ) % 3 = 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]

/-- Case 13(i) of `\label{thm:main}` (proved in `\label{sec:remaining}`): when one jump is
`≡ 1 [ZMOD 3]` and the other is `≡ 0 [ZMOD 3]`, a `4`-regular circulant quartic graph admits a
`(2, 1)`-regular set if and only if `3 ∣ n`. -/
theorem hasRegularSet_two_one_iff_three_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 1 ↔ 3 ∣ n := by
  constructor
  · intro h
    obtain ⟨Cfin, _, hid⟩ := exists_finset_card_mul_of_hasRegularSet hreg h
    exact Int.natCast_dvd_natCast.mp ⟨Cfin.card, by omega⟩
  · intro h3
    exact ⟨_, isRegularSet_two_one_of_mod_three_one_zero hreg hkl h3⟩

/-- Case 13(ii) of `\label{thm:main}` (proved in `\label{sec:remaining}` via
`\label{lem:obstruction}` and `\label{prop:podd}`(a)): when `k % 3 = 1` and `ℓ % 3 = 1`, a
`4`-regular circulant quartic graph admits no `(2, 1)`-regular set. -/
theorem not_hasRegularSet_two_one_of_mod_three_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 1 := by
  intro h
  obtain ⟨Cfin, hCfin, hid⟩ := exists_finset_card_mul_of_hasRegularSet hreg h
  have h3C : 3 * Cfin.card = n := by omega
  have h3n : 3 ∣ n := ⟨Cfin.card, h3C.symm⟩
  have hk_nd : ¬ (3 : ℤ) ∣ k := fun h ↦ by omega
  have hℓ_nd : ¬ (3 : ℤ) ∣ ℓ := fun h ↦ by omega
  obtain ⟨_, _, h3_dvd_C, _⟩ :=
    cosetCount_quartic_not_dvd Nat.prime_three h3n hreg hCfin hk_nd hℓ_nd
      (Or.inr (Or.inl ⟨rfl, by decide, by decide⟩))
  have h9n : 9 ∣ n := by
    obtain ⟨q, hq⟩ := h3_dvd_C
    exact ⟨q, by omega⟩
  obtain ⟨α, hα2, h3α, h3α1⟩ := exists_max_three_pow_dvd h9n
  have hα_pos : 0 < α := by omega
  refine false_of_three_pow_eigenvalues_ne_zero hreg hCfin h3C h3α h3α1 (by decide) ?_
  intro ω hω j
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
    norm_num
  · let i : Fin 4 → ℕ := fun t ↦ ((![k, -k, ℓ, -ℓ] t) % ((3 ^ α : ℕ) : ℤ)).toNat
    let i' : Fin 4 → ℕ := fun t ↦ (i t * (j : ℕ)) % 3 ^ α
    have hndvd : ∀ t : Fin 4, ¬ 3 ∣ i t := fun t ↦ by
      dsimp only [i]
      rw [three_dvd_toNat_emod_three_pow_iff hα_pos]
      fin_cases t <;> simp <;> omega
    have hj_bounds : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 3 ^ α - 1 := ⟨Nat.pos_of_ne_zero hj0, by omega⟩
    have hi'_ne : ∀ t : Fin 4, i' t ≠ 0 :=
      modEq_prime_pow_ne_zero_of_not_dvd Nat.prime_three hα_pos hj_bounds hndvd
        (fun t ↦ (Nat.mod_modEq (i t * (j : ℕ)) (3 ^ α)).symm)
    have hi'_bounds : ∀ t : Fin 4, 1 ≤ i' t ∧ i' t ≤ 3 ^ α - 1 := fun t ↦ by
      have hlt : i' t < 3 ^ α := Nat.mod_lt _ (pow_pos (by decide) α)
      exact ⟨Nat.pos_of_ne_zero (hi'_ne t), by omega⟩
    have hne := neg_add_sum_pow_ne_zero_of_isPrimitiveRoot_prime_pow hα_pos Nat.prime_three hω
      (b₀ := 1) one_pos (b := fun _ ↦ 1) (fun _ ↦ one_pos) hi'_bounds
    simpa [i', i] using hne

/-- Explicit `(3, 2)`-regular set witness `x⟨x^3⟩ ∪ x^2⟨x^3⟩` (the complement of `⟨x^3⟩`) when
`3 ∣ n` and one jump is `≡ 1 [ZMOD 3]` while the other is `≡ 0 [ZMOD 3]`
(`\label{ComplementaryRelation}` applied to `\label{thm:main}` Case 13(i)). -/
theorem isRegularSet_three_two_of_mod_three_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) (h3 : 3 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 3 2
      (circulantGen n 1 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 2 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n)))) := by
  rw [← compl_circulantSubgroup_three_eq h3]
  exact hreg.isProperRegularSet_compl (isRegularSet_two_one_of_mod_three_one_zero hreg hkl h3)

/-- Complement characterization of `(3, 2)`-regular sets (`\label{ComplementaryRelation}` applied
to `\label{thm:main}` Case 13(i)): when one jump is `≡ 1 [ZMOD 3]` and the other is
`≡ 0 [ZMOD 3]`, a `4`-regular circulant quartic graph admits a `(3, 2)`-regular set if and only
if `3 ∣ n`. -/
theorem hasRegularSet_three_two_iff_three_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 2 ↔ 3 ∣ n := by
  rw [← hasRegularSet_two_one_iff_three_dvd hreg hkl]
  exact (hasRegularSet_nat_iff_compl hreg (a := 2) (b := 1) (by decide) (by decide)).symm

/-- Complement nonexistence of `(3, 2)`-regular sets (`\label{ComplementaryRelation}` applied to
`\label{thm:main}` Case 13(ii)): when `k % 3 = 1` and `ℓ % 3 = 1`, a `4`-regular circulant
quartic graph admits no `(3, 2)`-regular set. -/
theorem not_hasRegularSet_three_two_of_mod_three_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 2 := by
  rw [← hasRegularSet_nat_iff_compl hreg (a := 2) (b := 1) (by decide) (by decide)]
  exact not_hasRegularSet_two_one_of_mod_three_one_one hreg hk hℓ

end TwoOneAndThreeTwo

/-! ### `(0, 2)`- and `(2, 4)`-Regular Sets (`\label{thm:main}` Case 3) -/

section ZeroTwoAndTwoFour

/-- Explicit `(0, 2)`-regular set witness `circulantSubgroup n 3` in a `4`-regular circulant
quartic graph when `k % 3 = 1`, `ℓ % 3 = 1`, and `3 ∣ n` (`\label{thm:main}` Case 3(i),
`\label{lem:constructions}` in `\label{sec:remaining}`). -/
theorem isRegularSet_zero_two_of_mod_three_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) (h3 : 3 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 0 2
      (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) := by
  refine isRegularSet_circulantSubgroup_three hreg h3 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
      show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]
  · rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with hx1 | hx2
    · simp [show (x + k) % 3 ≠ 0 by omega, show (x + -k) % 3 = 0 by omega,
        show (x + ℓ) % 3 ≠ 0 by omega, show (x + -ℓ) % 3 = 0 by omega]
    · simp [show (x + k) % 3 = 0 by omega, show (x + -k) % 3 ≠ 0 by omega,
        show (x + ℓ) % 3 = 0 by omega, show (x + -ℓ) % 3 ≠ 0 by omega]

/-- Case 3(i) of `\label{thm:main}` (proved in `\label{sec:remaining}`): when `k % 3 = 1` and
`ℓ % 3 = 1`, a `4`-regular circulant quartic graph admits a `(0, 2)`-regular set if and only if
`3 ∣ n`. -/
theorem hasRegularSet_zero_two_iff_three_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 2 ↔ 3 ∣ n := by
  constructor
  · intro h
    obtain ⟨Cfin, _, hid⟩ := exists_finset_card_mul_of_hasRegularSet hreg h
    exact Int.natCast_dvd_natCast.mp ⟨Cfin.card, by omega⟩
  · intro h3
    exact ⟨_, isRegularSet_zero_two_of_mod_three_one_one hreg hk hℓ h3⟩

private lemma not_hasRegularSet_zero_two_of_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 0) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 2 := by
  intro h
  obtain ⟨Cfin, hCfin, hid⟩ := exists_finset_card_mul_of_hasRegularSet hreg h
  have h3C : 3 * Cfin.card = n := by omega
  have h3n : 3 ∣ n := ⟨Cfin.card, h3C.symm⟩
  have hk_nd : ¬ (3 : ℤ) ∣ k := fun h ↦ by omega
  have hℓ_d : (3 : ℤ) ∣ ℓ := Int.dvd_of_emod_eq_zero hℓ
  obtain ⟨_, _, h3_dvd_C, _⟩ :=
    cosetCount_quartic_one_dvd Nat.prime_three h3n hreg hCfin (Or.inl ⟨hk_nd, hℓ_d⟩)
      (Or.inr (Or.inl ⟨rfl, by decide, by decide⟩))
  have h9n : 9 ∣ n := by
    obtain ⟨q, hq⟩ := h3_dvd_C
    exact ⟨q, by omega⟩
  obtain ⟨α, hα2, h3α, h3α1⟩ := exists_max_three_pow_dvd h9n
  have hα_pos : 0 < α := by omega
  refine false_of_three_pow_eigenvalues_ne_zero hreg hCfin h3C h3α h3α1 (by decide) ?_
  intro ω hω j
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
    norm_num
  · let i : Fin 4 → ℕ := fun t ↦ ((![k, -k, ℓ, -ℓ] t) % ((3 ^ α : ℕ) : ℤ)).toNat
    let i' : Fin 4 → ℕ := fun t ↦ (i t * (j : ℕ)) % 3 ^ α
    change (2 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0
    have hj_bounds : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 3 ^ α - 1 := ⟨Nat.pos_of_ne_zero hj0, by omega⟩
    have hnd0 : ¬ 3 ∣ i 0 := by
      dsimp only [i]; rw [three_dvd_toNat_emod_three_pow_iff hα_pos]; simp; omega
    have hnd1 : ¬ 3 ∣ i 1 := by
      dsimp only [i]; rw [three_dvd_toNat_emod_three_pow_iff hα_pos]; simp; omega
    have hd2 : 3 ∣ i 2 := by
      dsimp only [i]; rw [three_dvd_toNat_emod_three_pow_iff hα_pos]; simp; omega
    have hd3 : 3 ∣ i 3 := by
      dsimp only [i]; rw [three_dvd_toNat_emod_three_pow_iff hα_pos]; simp; omega
    have hmod : ∀ t : Fin 4, i t * (j : ℕ) ≡ i' t [MOD 3 ^ α] := fun t ↦
      (Nat.mod_modEq (i t * (j : ℕ)) (3 ^ α)).symm
    have hi'_lt : ∀ t : Fin 4, i' t ≤ 3 ^ α - 1 := fun t ↦ by
      have hlt : i' t < 3 ^ α := Nat.mod_lt _ (pow_pos (by decide) α)
      omega
    have hi'0_ne : i' 0 ≠ 0 :=
      modEq_prime_pow_ne_zero_of_not_dvd Nat.prime_three hα_pos hj_bounds
        (i := ![i 0, i 1]) (i' := ![i' 0, i' 1])
        (fun r ↦ by fin_cases r <;> [exact hnd0; exact hnd1])
        (fun r ↦ by fin_cases r <;> [exact hmod 0; exact hmod 1]) 0
    have hi'1_ne : i' 1 ≠ 0 :=
      modEq_prime_pow_ne_zero_of_not_dvd Nat.prime_three hα_pos hj_bounds
        (i := ![i 0, i 1]) (i' := ![i' 0, i' 1])
        (fun r ↦ by fin_cases r <;> [exact hnd0; exact hnd1])
        (fun r ↦ by fin_cases r <;> [exact hmod 0; exact hmod 1]) 1
    obtain ⟨hne02, hne03, hne12, hne13⟩ :=
      modEq_prime_pow_pairwise_ne_of_not_dvd_of_dvd hα2 Nat.prime_three hj_bounds
        hnd0 hnd1 hd2 hd3 (hmod 0) (hmod 1) (hmod 2) (hmod 3)
    by_cases h2 : i' 2 = 0 <;> by_cases h3 : i' 3 = 0
    · intro hsum
      have hω_norm : ‖ω‖ = 1 := hω.norm'_eq_one (by positivity)
      rw [Fin.sum_univ_four, h2, h3, pow_zero] at hsum
      have heq : ω ^ i' 0 + ω ^ i' 1 = -4 := by linear_combination hsum
      have htri : ‖ω ^ i' 0 + ω ^ i' 1‖ ≤ ‖ω ^ i' 0‖ + ‖ω ^ i' 1‖ := norm_add_le _ _
      rw [heq, norm_neg, norm_pow, norm_pow, hω_norm, one_pow, one_pow] at htri
      norm_num at htri
    · let e : Fin 3 → ℕ := ![i' 0, i' 1, i' 3]
      have he : ∀ t : Fin 3, 1 ≤ e t ∧ e t ≤ 3 ^ α - 1 := fun t ↦ by
        fin_cases t
        · exact ⟨Nat.pos_of_ne_zero hi'0_ne, hi'_lt 0⟩
        · exact ⟨Nat.pos_of_ne_zero hi'1_ne, hi'_lt 1⟩
        · exact ⟨Nat.pos_of_ne_zero h3, hi'_lt 3⟩
      have hne := three_add_sum_three_pow_ne_zero hα_pos hω he
      intro hsum
      apply hne
      rw [Fin.sum_univ_three]
      rw [Fin.sum_univ_four, h2, pow_zero] at hsum
      simp only [e, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsum
    · let e : Fin 3 → ℕ := ![i' 0, i' 1, i' 2]
      have he : ∀ t : Fin 3, 1 ≤ e t ∧ e t ≤ 3 ^ α - 1 := fun t ↦ by
        fin_cases t
        · exact ⟨Nat.pos_of_ne_zero hi'0_ne, hi'_lt 0⟩
        · exact ⟨Nat.pos_of_ne_zero hi'1_ne, hi'_lt 1⟩
        · exact ⟨Nat.pos_of_ne_zero h2, hi'_lt 2⟩
      have hne := three_add_sum_three_pow_ne_zero hα_pos hω he
      intro hsum
      apply hne
      rw [Fin.sum_univ_three]
      rw [Fin.sum_univ_four, h3, pow_zero] at hsum
      simp only [e, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsum
    · have hi'_bounds : ∀ t : Fin 4, 1 ≤ i' t ∧ i' t ≤ 3 ^ α - 1 := fun t ↦ by
        fin_cases t
        · exact ⟨Nat.pos_of_ne_zero hi'0_ne, hi'_lt 0⟩
        · exact ⟨Nat.pos_of_ne_zero hi'1_ne, hi'_lt 1⟩
        · exact ⟨Nat.pos_of_ne_zero h2, hi'_lt 2⟩
        · exact ⟨Nat.pos_of_ne_zero h3, hi'_lt 3⟩
      by_cases hpair : i' 0 = i' 1 ∧ i' 2 = i' 3
      · have hne := two_add_two_mul_pow_ne_zero_of_modEq_three_pow hα_pos hω
          (hi'_bounds 0) (hi'_bounds 2) hnd0 hd2 (hmod 0) (hmod 2)
        intro hsum
        apply hne
        rw [Fin.sum_univ_four, ← hpair.1, ← hpair.2] at hsum
        linear_combination hsum
      · have hnp : ¬ ∃ r₁ r₂ r₃ r₄ : Fin 4,
            r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
            i' r₁ = i' r₂ ∧ i' r₃ = i' r₄ ∧ i' r₁ ≠ i' r₃ := by
          have heq_pair : ∀ a b : Fin 4, a ≠ b → i' a = i' b →
              (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
            intro a b hab hval
            fin_cases a <;> fin_cases b <;> simp_all
          rintro ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, heq12, heq34, _⟩
          rcases heq_pair r₁ r₂ h12 heq12 with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases heq_pair r₃ r₄ h34 heq34 with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first
            | exact hpair ⟨heq12, heq34⟩
            | exact hpair ⟨heq12, heq34.symm⟩
            | exact hpair ⟨heq12.symm, heq34⟩
            | exact hpair ⟨heq12.symm, heq34.symm⟩
            | exact hpair ⟨heq34, heq12⟩
            | exact hpair ⟨heq34.symm, heq12⟩
            | exact hpair ⟨heq34, heq12.symm⟩
            | exact hpair ⟨heq34.symm, heq12.symm⟩
            | contradiction
        exact add_sum_four_pow_ne_zero_of_isPrimitiveRoot_three_pow hα_pos hω (b₀ := 2)
          (by decide) hi'_bounds hnp

/-- Case 3(ii) of `\label{thm:main}` (proved in `\label{sec:remaining}` via
`\label{lem:obstruction}` and `\label{prop:podd}`(b)): when one jump is `≡ 1 [ZMOD 3]` and the
other is `≡ 0 [ZMOD 3]`, a `4`-regular circulant quartic graph admits no `(0, 2)`-regular set. -/
theorem not_hasRegularSet_zero_two_of_mod_three_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 2 := by
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact not_hasRegularSet_zero_two_of_one_zero hreg hk hℓ
  · have hreg' : (circulantQuarticGraph n ℓ k).IsRegularOfDegree 4 := by
      rw [circulantQuarticGraph_isRegularOfDegree_iff] at hreg ⊢
      have hfin : circulantQuarticFinset n ℓ k = circulantQuarticFinset n k ℓ := by
        ext g; simp only [mem_circulantQuarticFinset]; tauto
      rwa [hfin]
    rw [circulantQuarticGraph_symm_params]
    exact not_hasRegularSet_zero_two_of_one_zero hreg' hℓ hk

/-- Explicit `(2, 4)`-regular set witness `x⟨x^3⟩ ∪ x^2⟨x^3⟩` (the complement of `⟨x^3⟩`) when
`k % 3 = 1`, `ℓ % 3 = 1`, and `3 ∣ n` (`\label{ComplementaryRelation}` applied to
`\label{thm:main}` Case 3(i)). -/
theorem isRegularSet_two_four_of_mod_three_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) (h3 : 3 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 4
      (circulantGen n 1 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 2 • (circulantSubgroup n 3 : Set (Multiplicative (ZMod n)))) := by
  rw [← compl_circulantSubgroup_three_eq h3]
  exact hreg.isProperRegularSet_compl (isRegularSet_zero_two_of_mod_three_one_one hreg hk hℓ h3)

/-- Complement characterization of `(2, 4)`-regular sets (`\label{ComplementaryRelation}` applied
to `\label{thm:main}` Case 3(i)): when `k % 3 = 1` and `ℓ % 3 = 1`, a `4`-regular circulant
quartic graph admits a `(2, 4)`-regular set if and only if `3 ∣ n`. -/
theorem hasRegularSet_two_four_iff_three_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 4 ↔ 3 ∣ n := by
  rw [← hasRegularSet_zero_two_iff_three_dvd hreg hk hℓ]
  exact (hasRegularSet_nat_iff_compl hreg (a := 0) (b := 2) (by decide) (by decide)).symm

/-- Complement nonexistence of `(2, 4)`-regular sets (`\label{ComplementaryRelation}` applied to
`\label{thm:main}` Case 3(ii)): when one jump is `≡ 1 [ZMOD 3]` and the other is `≡ 0 [ZMOD 3]`,
a `4`-regular circulant quartic graph admits no `(2, 4)`-regular set. -/
theorem not_hasRegularSet_two_four_of_mod_three_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 4 := by
  rw [← hasRegularSet_nat_iff_compl hreg (a := 0) (b := 2) (by decide) (by decide)]
  exact not_hasRegularSet_zero_two_of_mod_three_one_zero hreg hkl

end ZeroTwoAndTwoFour

end Papers.arxiv_2609_09414
