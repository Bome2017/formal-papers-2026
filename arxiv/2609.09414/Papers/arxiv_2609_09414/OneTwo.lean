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

/-!
# `(1, 2)`- and `(2, 3)`-Regular Sets in Circulant Quartic Graphs

This module formalizes Case 10 of Theorem 1.3, the modulo-`5` isomorphism
normal form supporting Proposition 1.5, the Section 6
(`\label{sec:remaining}`, Subsection 6.3) proofs for `(1, 2)`-regular sets combining
`\label{lem:constructions}`, and `\label{prop:podd}`(b)–(c), and the
complement-dual characterization of `(2, 3)`-regular sets in
`submission_revised_v7.tex` (`arXiv:2609.09414v2`). All proofs use
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_mod_five`: modulo-`5` normalization of a
  coprime-jump circulant quartic graph of order `5 * m` (supporting `\label{prop:completeness}`).
* `Papers.arxiv_2609_09414.isRegularSet_one_two_of_mod_five_one_two`,
  `Papers.arxiv_2609_09414.hasRegularSet_one_two_iff_five_dvd`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_one_two_of_mod_five_one_one`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_one_two_of_mod_five_one_zero`: complete
  characterization of `(1, 2)`-regular sets (`\label{thm:main}` Case 10, proved in
  `\label{sec:remaining}` via `\label{lem:constructions}`, and
  `\label{prop:podd}`(b)–(c)).
* `Papers.arxiv_2609_09414.isRegularSet_two_three_of_mod_five_one_two`,
  `Papers.arxiv_2609_09414.hasRegularSet_two_three_iff_five_dvd`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_two_three_of_mod_five_one_one`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_two_three_of_mod_five_one_zero`: complement-dual
  characterization and explicit coset-union witness for `(2, 3)`-regular sets via
  `\label{ComplementaryRelation}` applied to `(1, 2)` (`\label{thm:main}` Case 10).

## Source correspondence

Formalizes `\label{thm:main}` Case 10, the modulo-`5` normal form supporting
`\label{prop:completeness}`, and the complement-dual `(2, 3)` characterization via
`\label{ComplementaryRelation}` from `submission_revised_v7.tex`
(`arXiv:2609.09414v2`), following the Section 6 (`\label{sec:remaining}`, Subsection 6.3) proofs
via `\label{lem:constructions}`, and `\label{prop:podd}`(b)–(c).
Redundant connectedness and positivity hypotheses on `k, ℓ` are omitted where `4`-regularity and
`[NeZero n]` already suffice; the supporting prime-`5` cyclotomic root-sum nonvanishing lemmas
(`rem_lan_root_sum` and `lemb_8`, underlying `\label{prop:podd}`(b)–(c)) are imported from
`Papers.arxiv_2609_09414.CyclotomicLemmas`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix

/-! ### 1. Modulo-`5` Isomorphism Normal Form (Supporting `\label{prop:completeness}`) -/

section ModFiveNormalForm

private lemma circulantQuarticGraph_iso_mod_five_of_not_dvd {m a b : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hb : 0 < b) (ha5 : ¬ 5 ∣ a) :
    ∃ k₁ ℓ₁ : ℕ, 0 < k₁ ∧ 0 < ℓ₁ ∧ k₁ % 5 = 1 ∧ (ℓ₁ % 5 = 0 ∨ ℓ₁ % 5 = 1 ∨ ℓ₁ % 5 = 2) ∧
      Nonempty (circulantQuarticGraph (5 * m) a b ≃g circulantQuarticGraph (5 * m) k₁ ℓ₁) := by
  have hp5 : Nat.Prime 5 := by decide
  have hcop5 : Nat.Coprime a 5 := (hp5.coprime_iff_not_dvd.mpr ha5).symm
  obtain ⟨y, hy_pos, hy_cop, hy_mod⟩ :=
    exists_pos_coprime_mul_modEq (mul_pos (by norm_num) hm) (dvd_mul_right 5 m) hcop5
  have hk1_pos : 0 < a * y := mul_pos ha hy_pos
  have hb'_pos : 0 < b * y := mul_pos hb hy_pos
  have hk1_mod : (a * y) % 5 = 1 := by simpa [Nat.ModEq] using hy_mod
  obtain ⟨iso⟩ := circulantQuarticGraph_iso_mul_coprime hy_cop (a : ℤ) (b : ℤ)
  have hiso : Nonempty (circulantQuarticGraph (5 * m) a b ≃g
      circulantQuarticGraph (5 * m) (a * y : ℕ) (b * y : ℕ)) :=
    ⟨by simpa [Nat.cast_mul] using iso⟩
  by_cases hres : (b * y) % 5 = 0 ∨ (b * y) % 5 = 1 ∨ (b * y) % 5 = 2
  · exact ⟨a * y, b * y, hk1_pos, hb'_pos, hk1_mod, hres, hiso⟩
  · let r : ℕ := (b * y) % (5 * m)
    have hr_lt : r < 5 * m := Nat.mod_lt _ (by omega)
    have hr_mod5 : r % 5 = (b * y) % 5 := Nat.mod_mod_of_dvd (b * y) (dvd_mul_right 5 m)
    have hℓ1_pos : 0 < 5 * m - r := by omega
    have hℓ1_mod : (5 * m - r) % 5 = 0 ∨ (5 * m - r) % 5 = 1 ∨ (5 * m - r) % 5 = 2 := by
      have : r % 5 = 3 ∨ r % 5 = 4 := by omega
      omega
    have hgen_eq :
        circulantGen (5 * m) ((5 * m - r : ℕ) : ℤ) =
          circulantGen (5 * m) (-((b * y : ℕ) : ℤ)) := by
      rw [circulantGen_eq_iff_dvd, sub_neg_eq_add]
      refine ⟨1 + ((b * y) / (5 * m) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (b * y) (5 * m)
      have hr_le : r ≤ 5 * m := hr_lt.le
      have hsub_z : ((5 * m - r : ℕ) : ℤ) = (5 * m : ℤ) - (r : ℤ) := Int.ofNat_sub hr_le
      have hdiv_z : (5 * m : ℤ) * ((b * y) / (5 * m) : ℤ) + (r : ℤ) = ((b * y : ℕ) : ℤ) := by
        exact_mod_cast hdiv
      push_cast at hdiv_z ⊢
      linarith
    have hgen_neg_eq :
        circulantGen (5 * m) (-((5 * m - r : ℕ) : ℤ)) =
          circulantGen (5 * m) ((b * y : ℕ) : ℤ) := by
      rw [circulantGen_neg, hgen_eq, ← circulantGen_neg, neg_neg]
    have hgraph_eq :
        circulantQuarticGraph (5 * m) (a * y : ℕ) (b * y : ℕ) =
          circulantQuarticGraph (5 * m) (a * y : ℕ) (5 * m - r : ℕ) := by
      have hset :
          circulantQuarticSet (5 * m) (a * y : ℕ) (b * y : ℕ) =
            circulantQuarticSet (5 * m) (a * y : ℕ) (5 * m - r : ℕ) := by
        ext g
        simp only [mem_circulantQuarticSet, hgen_eq, hgen_neg_eq]
        tauto
      rw [circulantQuarticGraph_def, circulantQuarticGraph_def, hset]
    obtain ⟨iso'⟩ := hiso
    exact ⟨a * y, 5 * m - r, hk1_pos, hℓ1_pos, hk1_mod, hℓ1_mod, ⟨hgraph_eq ▸ iso'⟩⟩

/-- Normalizes a coprime-jump circulant quartic graph `circulantQuarticGraph (5 * m) k ℓ`
to an isomorphic one with positive jumps `k₁, ℓ₁` satisfying `k₁ % 5 = 1` and
`ℓ₁ % 5 ∈ {0, 1, 2}` (supporting `\label{prop:completeness}`). -/
theorem circulantQuarticGraph_iso_mod_five {m k ℓ : ℕ} (hm : 0 < m) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime k ℓ) :
    ∃ k₁ ℓ₁ : ℕ, 0 < k₁ ∧ 0 < ℓ₁ ∧ k₁ % 5 = 1 ∧ (ℓ₁ % 5 = 0 ∨ ℓ₁ % 5 = 1 ∨ ℓ₁ % 5 = 2) ∧
      Nonempty (circulantQuarticGraph (5 * m) k ℓ ≃g circulantQuarticGraph (5 * m) k₁ ℓ₁) := by
  by_cases hk5 : 5 ∣ k
  · have hℓ5 : ¬ 5 ∣ ℓ := fun hℓ5 ↦ by
      have h5gcd : 5 ∣ Nat.gcd k ℓ := Nat.dvd_gcd hk5 hℓ5
      rw [hcop] at h5gcd
      omega
    obtain ⟨k₁, ℓ₁, hk₁, hℓ₁, hk₁m, hℓ₁m, ⟨iso⟩⟩ :=
      circulantQuarticGraph_iso_mod_five_of_not_dvd hm hℓ hk hℓ5
    exact ⟨k₁, ℓ₁, hk₁, hℓ₁, hk₁m, hℓ₁m,
      ⟨by rwa [circulantQuarticGraph_symm_params (5 * m) (k : ℤ) (ℓ : ℤ)]⟩⟩
  · exact circulantQuarticGraph_iso_mod_five_of_not_dvd hm hk hℓ hk5

end ModFiveNormalForm

/-! ### 2. Shared Quartic Counting and Spectral Helpers -/

section Helpers

private lemma quartic_params_inj {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    Function.Injective (fun t : Fin 4 ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)) ∧
      Finset.univ.image (fun t : Fin 4 ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)) =
        circulantQuarticFinset n k ℓ := by
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have himg : Finset.univ.image (fun t : Fin 4 ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)) =
      circulantQuarticFinset n k ℓ := by
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_circulantQuarticFinset]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  refine ⟨fun a b hab ↦ ?_, himg⟩
  have hcard_img :
      (Finset.univ.image (fun t : Fin 4 ↦ circulantGen n (![k, -k, ℓ, -ℓ] t))).card =
        (Finset.univ : Finset (Fin 4)).card := by
    rw [himg, hcard, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ a) (Finset.mem_univ b) hab

private lemma circulantQuartic_neighborFinset_eq {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (v : Multiplicative (ZMod n)) :
    (circulantQuarticGraph n k ℓ).neighborFinset v =
      (circulantQuarticFinset n k ℓ).image (v * ·) := by
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard
  ext w
  rw [SimpleGraph.mem_neighborFinset, circulantQuarticGraph_def, circulantQuarticSet_def,
    SimpleGraph.mulCayley_adj_iff_mem_of_symm h1
      (fun _ hs ↦ inv_mem_circulantQuarticFinset hs),
    Finset.mem_coe, Finset.mem_image]
  exact ⟨fun h ↦ ⟨v⁻¹ * w, h, mul_inv_cancel_left v w⟩,
    fun ⟨s, hs, hsw⟩ ↦ by simpa [← hsw] using hs⟩

private lemma card_mul_five_of_isRegularSet_one_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {Cfin : Finset (Multiplicative (ZMod n))}
    (hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      (Cfin : Set (Multiplicative (ZMod n)))) :
    5 * Cfin.card = 2 * n ∧ 5 ∣ n := by
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet 1 2 (Cfin : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hCfin
  have hid := card_mul_eq_zmod h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hC'
  rw [hcard] at hid
  have h5C : 5 * Cfin.card = 2 * n := by omega
  have h5_dvd_2n : 5 ∣ 2 * n := ⟨Cfin.card, h5C.symm⟩
  exact ⟨h5C, (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_dvd_2n⟩

private lemma sum_cosetShiftCoeff_quartic_pow {n m a b : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : m ∣ n) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (z : ℂ) :
    ∑ d : Fin m,
        (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) * z ^ (d : ℕ) =
      (((b : ℤ) - a : ℤ) : ℂ) +
        ∑ t : Fin 4, z ^ ((![k, -k, ℓ, -ℓ] t % (m : ℤ)).toNat) := by
  classical
  obtain ⟨hf_inj, hf_img⟩ := quartic_params_inj hreg
  let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
  have hm_pos_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm0
  let res : Fin 4 → Fin m := fun t ↦
    ⟨(![k, -k, ℓ, -ℓ] t % (m : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (![k, -k, ℓ, -ℓ] t) hm_pos_z
      omega⟩
  have hmem_res : ∀ (t : Fin 4) (d : Fin m),
      f t ∈ circulantGen n d • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ↔
        res t = d := fun t d ↦ by
    dsimp only [f, res]
    rw [mem_leftCoset_circulantSubgroup_iff hm, Fin.ext_iff]
    change (m : ℤ) ∣ ![k, -k, ℓ, -ℓ] t - (d : ℤ) ↔
      (![k, -k, ℓ, -ℓ] t % (m : ℤ)).toNat = (d : ℕ)
    have hnn := Int.emod_nonneg (![k, -k, ℓ, -ℓ] t) hm_pos_z.ne'
    have hdl := Int.ofNat_lt.mpr d.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hu : ![k, -k, ℓ, -ℓ] t = (m : ℤ) * q + (d : ℤ) := by linarith
      have hmod : ![k, -k, ℓ, -ℓ] t % (m : ℤ) = (d : ℤ) := by
        rw [hu, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hdl]
      omega
    · intro htoNat
      have hmod : ![k, -k, ℓ, -ℓ] t % (m : ℤ) = (d : ℤ) := by omega
      refine ⟨![k, -k, ℓ, -ℓ] t / (m : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (![k, -k, ℓ, -ℓ] t) (m : ℤ)
      linarith
  have hcount : ∀ d : Fin m,
      cosetCount n m (circulantQuarticFinset n k ℓ) d =
        (Finset.univ.filter fun t : Fin 4 ↦ res t = d).card := fun d ↦ by
    rw [cosetCount_def]
    have hslice : cosetSlice n m d (circulantQuarticFinset n k ℓ) =
        (Finset.univ.filter fun t : Fin 4 ↦ res t = d).image f := by
      ext g
      rw [mem_cosetSlice, ← hf_img, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, _, rfl⟩, hcos⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (hmem_res t d).mp hcos⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, Finset.mem_univ t, rfl⟩, (hmem_res t d).mpr (Finset.mem_filter.mp ht).2⟩
    rw [hslice, Finset.card_image_of_injective _ hf_inj]
  simp_rw [cosetShiftCoeff_def, Int.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_natCast,
    hcount]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
    · simp
    · intro d _ hd
      have hne : (d : ℕ) ≠ 0 := fun h0 ↦ hd (Fin.ext h0)
      simp [hne]
    · intro h0
      exact absurd (Finset.mem_univ (⟨0, hm0⟩ : Fin m)) h0
  · have hfib :
        ∑ d : Fin m,
            ((Finset.univ.filter fun t : Fin 4 ↦ res t = d).card : ℂ) * z ^ (d : ℕ) =
          ∑ d : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ res t = d),
            z ^ (res t : ℕ) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      calc ((Finset.univ.filter fun t : Fin 4 ↦ res t = d).card : ℂ) * z ^ (d : ℕ)
          = ∑ _t ∈ Finset.univ.filter (fun t : Fin 4 ↦ res t = d), z ^ (d : ℕ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ res t = d), z ^ (res t : ℕ) :=
              Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]

private lemma circulantQuarticGraph_isRegularOfDegree_symm {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    (circulantQuarticGraph n ℓ k).IsRegularOfDegree 4 := by
  rw [circulantQuarticGraph_isRegularOfDegree_iff] at hreg ⊢
  have hfin : circulantQuarticFinset n ℓ k = circulantQuarticFinset n k ℓ := by
    ext g
    simp only [mem_circulantQuarticFinset]
    tauto
  rwa [hfin]

private lemma toNat_emod_five_pow_mod_five {α : ℕ} (hα : 1 ≤ α) (x : ℤ) :
    (x % (5 : ℤ) ^ α).toNat % 5 = (x % 5).toNat := by
  have h5_dvd : (5 : ℤ) ∣ (5 : ℤ) ^ α := dvd_pow_self (5 : ℤ) (by omega : α ≠ 0)
  have hpos : (0 : ℤ) < (5 : ℤ) ^ α := pow_pos (by norm_num) α
  have hnn : 0 ≤ x % (5 : ℤ) ^ α := Int.emod_nonneg x hpos.ne'
  have h5nn : 0 ≤ x % 5 := Int.emod_nonneg x (by norm_num)
  have hz : (((x % (5 : ℤ) ^ α).toNat % 5 : ℕ) : ℤ) = x % 5 := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, Nat.cast_ofNat, Int.emod_emod_of_dvd x h5_dvd]
  omega

private lemma false_of_isRegularSet_one_two_of_dvd_25 {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {Cfin : Finset (Multiplicative (ZMod n))}
    (hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      (Cfin : Set (Multiplicative (ZMod n))))
    (h5C : 5 * Cfin.card = 2 * n) (h25n : 25 ∣ n)
    (heig : ∀ (α : ℕ), 2 ≤ α → ∀ (ω : ℂ), IsPrimitiveRoot ω (5 ^ α) →
      ∀ j : Fin (5 ^ α), (j : ℕ) ≠ 0 →
        (1 : ℂ) + ∑ t : Fin 4,
          ω ^ ((![k, -k, ℓ, -ℓ] t % ((5 ^ α : ℕ) : ℤ)).toNat * (j : ℕ)) ≠ 0) :
    False := by
  have hp5 : Nat.Prime 5 := by decide
  let α : ℕ := n.factorization 5
  have hα2 : 2 ≤ α :=
    (hp5.pow_dvd_iff_le_factorization (NeZero.ne n)).mp (by simpa using h25n)
  have h5α_pos : 0 < 5 ^ α := pow_pos (by norm_num) α
  have h5α_dvd : 5 ^ α ∣ n := Nat.ordProj_dvd n 5
  have h5α1_ndvd : ¬ 5 ^ (α + 1) ∣ n := fun h ↦ by
    have hle := (hp5.pow_dvd_iff_le_factorization (NeZero.ne n)).mp h
    omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 ^ α : ℕ))
  have hω : IsPrimitiveRoot ω (5 ^ α) := Complex.isPrimitiveRoot_exp (5 ^ α) h5α_pos.ne'
  have haeval : ∀ j : Fin (5 ^ α),
      ∑ d : Fin (5 ^ α),
        (cosetShiftCoeff n (5 ^ α) (circulantQuarticFinset n k ℓ) 1 2 d : ℂ) *
          (ω ^ (j : ℕ)) ^ (d : ℕ) ≠ 0 := by
    intro j
    rw [sum_cosetShiftCoeff_quartic_pow h5α_pos h5α_dvd hreg (ω ^ (j : ℕ))]
    rw [show ((((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) : ℤ) : ℂ) = 1 by norm_num]
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, pow_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      norm_num
    · have hrew :
          ∑ t : Fin 4, (ω ^ (j : ℕ)) ^ (![k, -k, ℓ, -ℓ] t % ((5 ^ α : ℕ) : ℤ)).toNat =
            ∑ t : Fin 4,
              ω ^ ((![k, -k, ℓ, -ℓ] t % ((5 ^ α : ℕ) : ℤ)).toNat * (j : ℕ)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm]
      rw [hrew]
      exact heig α hα2 ω hω j hj0
  have hdet :
      (Matrix.circulant (fun d : Fin (5 ^ α) ↦
        (cosetShiftCoeff n (5 ^ α) (circulantQuarticFinset n k ℓ) 1 2 d : ℚ))).det ≠ 0 :=
    det_circulant_rat_ne_zero_of_forall_aeval_ne_zero hω _ haeval
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard4
  have hsymm : ∀ s ∈ circulantQuarticFinset n k ℓ, s⁻¹ ∈ circulantQuarticFinset n k ℓ :=
    fun _ hs ↦ inv_mem_circulantQuarticFinset hs
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet 1 2 (Cfin : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hCfin
  have hsum : ((circulantQuarticFinset n k ℓ).card : ℤ) + (2 : ℕ) - (1 : ℕ) ≠ 0 := by
    rw [hcard4]
    norm_num
  obtain ⟨_, h5α_dvd_C, _⟩ :=
    cosetCount_eq_const_of_det_ne_zero h5α_pos h5α_dvd h1 hsymm hC' hdet hsum
  have h5α1_dvd_2n : 5 ^ (α + 1) ∣ 2 * n := by
    rw [← h5C, pow_succ']
    exact Nat.mul_dvd_mul_left 5 h5α_dvd_C
  have hcop : Nat.Coprime (5 ^ (α + 1)) 2 := (by decide : Nat.Coprime 5 2).pow_left (α + 1)
  exact h5α1_ndvd (hcop.dvd_of_dvd_mul_left h5α1_dvd_2n)

end Helpers

/-! ### 3. `(1, 2)`-Regular Sets (`\label{thm:main}` Case 10) -/

section OneTwoCharacterization

private lemma isRegularSet_one_two_of_mod_five_one_two_aux {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 5 = 1) (hℓ : ℓ % 5 = 2) (h5 : 5 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      ((circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n)))) := by
  classical
  obtain ⟨hf_inj, hf_img⟩ := quartic_params_inj hreg
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter fun v ↦
      v ∈ (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n)))
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) := by
    ext v
    simp [Cfin]
  have hmem_iff : ∀ x : ℤ, circulantGen n x ∈ Cfin ↔ x % 5 = 0 ∨ x % 5 = 1 := fun x ↦ by
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      SetLike.mem_coe, mem_circulantSubgroup_iff_dvd h5,
      mem_leftCoset_circulantSubgroup_iff h5]
    omega
  have hcard_inter : ∀ a : ℤ,
      #((circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin) =
        ∑ t : Fin 4,
          if (a + ![k, -k, ℓ, -ℓ] t) % 5 = 0 ∨ (a + ![k, -k, ℓ, -ℓ] t) % 5 = 1
          then 1 else 0 := by
    intro a
    let g : Fin 4 → Multiplicative (ZMod n) :=
      fun t ↦ circulantGen n a * circulantGen n (![k, -k, ℓ, -ℓ] t)
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ hf_inj (mul_left_cancel h)
    have hinter :
        (circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin =
          (Finset.univ.filter fun t : Fin 4 ↦ g t ∈ Cfin).image g := by
      ext w
      rw [Finset.mem_inter, circulantQuartic_neighborFinset_eq hreg, ← hf_img, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hwC⟩
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hwC⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨circulantGen n (![k, -k, ℓ, -ℓ] t),
          Finset.mem_image_of_mem _ (Finset.mem_univ t), rfl⟩, (Finset.mem_filter.mp ht).2⟩
    rw [hinter, Finset.card_image_of_injective _ hg_inj, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [g, ← circulantGen_add, hmem_iff]
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (circulantSubgroup n 5).one_mem⟩⟩,
    fun huniv ↦ ?_, ?_, ?_⟩
  · have hmem : circulantGen n 2 ∈ Cfin := huniv ▸ Finset.mem_univ _
    rw [hmem_iff] at hmem
    omega
  · intro v hv
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    rw [hv_eq, hmem_iff] at hv
    rw [hv_eq, hcard_inter a, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hv with ha0 | ha1
    · simp [show (a + k) % 5 = 1 by omega, show (a + -k) % 5 = 4 by omega,
        show (a + ℓ) % 5 = 2 by omega, show (a + -ℓ) % 5 = 3 by omega]
    · simp [show (a + k) % 5 = 2 by omega, show (a + -k) % 5 = 0 by omega,
        show (a + ℓ) % 5 = 3 by omega, show (a + -ℓ) % 5 = 4 by omega]
  · intro v hv
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    rw [hv_eq, hmem_iff] at hv
    rw [hv_eq, hcard_inter a, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ha_res : a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases ha_res with ha2 | ha3 | ha4
    · simp [show (a + k) % 5 = 3 by omega, show (a + -k) % 5 = 1 by omega,
        show (a + ℓ) % 5 = 4 by omega, show (a + -ℓ) % 5 = 0 by omega]
    · simp [show (a + k) % 5 = 4 by omega, show (a + -k) % 5 = 2 by omega,
        show (a + ℓ) % 5 = 0 by omega, show (a + -ℓ) % 5 = 1 by omega]
    · simp [show (a + k) % 5 = 0 by omega, show (a + -k) % 5 = 3 by omega,
        show (a + ℓ) % 5 = 1 by omega, show (a + -ℓ) % 5 = 2 by omega]

/-- Explicit `(1, 2)`-regular set witness `⟨x^5⟩ ∪ x⟨x^5⟩` in `circulantQuarticGraph n k ℓ` when
`{k % 5, ℓ % 5} = {1, 2}` and `5 ∣ n` (`\label{thm:main}` Case 10(i), `\label{lem:constructions}`
in `\label{sec:remaining}`). -/
theorem isRegularSet_one_two_of_mod_five_one_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) (h5 : 5 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      ((circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n)))) := by
  rcases hmod with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact isRegularSet_one_two_of_mod_five_one_two_aux hreg hk hℓ h5
  · rw [circulantQuarticGraph_symm_params]
    exact isRegularSet_one_two_of_mod_five_one_two_aux
      (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk h5

/-- Case 10(i) of `\label{thm:main}` (proved in `\label{sec:remaining}`): when
`{k % 5, ℓ % 5} = {1, 2}`, a `4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ`
admits a `(1, 2)`-regular set if and only if `5 ∣ n`. -/
theorem hasRegularSet_one_two_iff_five_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 2 ↔ 5 ∣ n := by
  constructor
  · rintro ⟨C, hC⟩
    classical
    let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
    have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
        (Cfin : Set (Multiplicative (ZMod n))) := by
      rwa [Set.Finite.coe_toFinset]
    exact (card_mul_five_of_isRegularSet_one_two hreg hCfin).2
  · intro h5
    exact ⟨_, isRegularSet_one_two_of_mod_five_one_two hreg hmod h5⟩

/-- Case 10(ii) of `\label{thm:main}` (proved in `\label{sec:remaining}` via
`\label{lem:obstruction}` and `\label{prop:podd}`(c)): when `k % 5 = 1` and `ℓ % 5 = 1`, a
`4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` admits no `(1, 2)`-regular
set. -/
theorem not_hasRegularSet_one_two_of_mod_five_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 5 = 1) (hℓ : ℓ % 5 = 1) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 2 := by
  rintro ⟨C, hC⟩
  classical
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      (Cfin : Set (Multiplicative (ZMod n))) := by
    rwa [Set.Finite.coe_toFinset]
  obtain ⟨h5C, h5n⟩ := card_mul_five_of_isRegularSet_one_two hreg hCfin
  have hk_ndvd : ¬ (5 : ℤ) ∣ k := by omega
  have hℓ_ndvd : ¬ (5 : ℤ) ∣ ℓ := by omega
  have hcond :
      (5 = 2 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ 4) ∨
      (5 = 3 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ 2) ∨
      (5 = 5 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ∃ r ∈ ({1, 2} : Finset ℤ),
        (k % 5 = r ∨ k % 5 = 5 - r) ∧ (ℓ % 5 = r ∨ ℓ % 5 = 5 - r)) ∨
      (5 = 5 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ 1 ∧
        ∃ r₁ ∈ ({1, 2} : Finset ℤ), ∃ r₂ ∈ ({1, 2} : Finset ℤ), r₁ ≠ r₂ ∧
          (k % 5 = r₁ ∨ k % 5 = 5 - r₁) ∧ (ℓ % 5 = r₂ ∨ ℓ % 5 = 5 - r₂)) ∨
      (5 < 5 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num, 1, by simp, Or.inl hk, Or.inl hℓ⟩))
  obtain ⟨_, hdvd25_z, _, _⟩ := cosetCount_quartic_not_dvd (by decide : Nat.Prime 5) h5n
    hreg hCfin hk_ndvd hℓ_ndvd hcond
  have h25_dvd_2n : 25 ∣ 2 * n := by
    exact_mod_cast (show ((25 : ℕ) : ℤ) ∣ ((2 * n : ℕ) : ℤ) by simpa using hdvd25_z)
  have h25n : 25 ∣ n := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25_dvd_2n
  refine false_of_isRegularSet_one_two_of_dvd_25 hreg hCfin h5C h25n fun α hα ω hω j hj0 ↦ ?_
  let i : Fin 4 → ℕ := fun t ↦ (![k, -k, ℓ, -ℓ] t % ((5 ^ α : ℕ) : ℤ)).toNat
  let i' : Fin 4 → ℕ := fun t ↦ (i t * (j : ℕ)) % 5 ^ α
  have hnk : (-k) % 5 = 4 := by omega
  have hnℓ : (-ℓ) % 5 = 4 := by omega
  have hi0 : i 0 % 5 = 1 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) k, hk]
    rfl
  have hi1 : i 1 % 5 = 4 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) (-k), hnk]
    rfl
  have hi2 : i 2 % 5 = 1 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) ℓ, hℓ]
    rfl
  have hi3 : i 3 % 5 = 4 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) (-ℓ), hnℓ]
    rfl
  have hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 5 ^ α - 1 :=
    ⟨Nat.pos_of_ne_zero hj0, Nat.le_pred_of_lt j.isLt⟩
  have hmod_i' : ∀ t : Fin 4, i t * (j : ℕ) ≡ i' t [MOD 5 ^ α] :=
    fun t ↦ (Nat.mod_modEq _ _).symm
  have hndvd : ∀ t : Fin 4, ¬ 5 ∣ i t := fun t ↦ by
    fin_cases t
    · change ¬ 5 ∣ i 0; omega
    · change ¬ 5 ∣ i 1; omega
    · change ¬ 5 ∣ i 2; omega
    · change ¬ 5 ∣ i 3; omega
  have hi'_ne0 : ∀ t : Fin 4, i' t ≠ 0 :=
    modEq_prime_pow_ne_zero_of_not_dvd (by decide : Nat.Prime 5) (by omega) hj hndvd hmod_i'
  have hi'_spec : ∀ t : Fin 4, 1 ≤ i' t ∧ i' t ≤ 5 ^ α - 1 ∧ i t * (j : ℕ) ≡ i' t [MOD 5 ^ α] :=
    fun t ↦ ⟨Nat.pos_of_ne_zero (hi'_ne0 t),
      Nat.le_pred_of_lt (Nat.mod_lt _ (pow_pos (by norm_num) α)), hmod_i' t⟩
  have hrew : (1 : ℂ) + ∑ t : Fin 4, ω ^ (i t * (j : ℕ)) = (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t := by
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    conv_lhs =>
      rw [← Nat.div_add_mod (i t * (j : ℕ)) (5 ^ α), pow_add, pow_mul, hω.pow_eq_one,
        one_pow, one_mul]
  change (1 : ℂ) + ∑ t : Fin 4, ω ^ (i t * (j : ℕ)) ≠ 0
  rw [hrew]
  exact rem_lan_root_sum (by omega) hω hj hi0 hi1 hi2 hi3 hi'_spec

private lemma not_hasRegularSet_one_two_of_mod_five_one_zero_aux {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 5 = 1) (hℓ : ℓ % 5 = 0) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 2 := by
  rintro ⟨C, hC⟩
  classical
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      (Cfin : Set (Multiplicative (ZMod n))) := by
    rwa [Set.Finite.coe_toFinset]
  obtain ⟨h5C, h5n⟩ := card_mul_five_of_isRegularSet_one_two hreg hCfin
  have hdiv : (¬ (5 : ℤ) ∣ k ∧ (5 : ℤ) ∣ ℓ) ∨ ((5 : ℤ) ∣ k ∧ ¬ (5 : ℤ) ∣ ℓ) :=
    Or.inl ⟨by omega, Int.dvd_of_emod_eq_zero hℓ⟩
  have hcond :
      (5 = 2 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ 0) ∨
      (5 = 3 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -1) ∨
      (3 < 5 ∧ ((2 : ℕ) : ℤ) - (1 : ℕ) ≠ -4) :=
    Or.inr (Or.inr ⟨by decide, by norm_num⟩)
  obtain ⟨_, hdvd25_z, _, _⟩ := cosetCount_quartic_one_dvd (by decide : Nat.Prime 5) h5n
    hreg hCfin hdiv hcond
  have h25_dvd_2n : 25 ∣ 2 * n := by
    exact_mod_cast (show ((25 : ℕ) : ℤ) ∣ ((2 * n : ℕ) : ℤ) by simpa using hdvd25_z)
  have h25n : 25 ∣ n := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25_dvd_2n
  refine false_of_isRegularSet_one_two_of_dvd_25 hreg hCfin h5C h25n fun α hα ω hω j hj0 ↦ ?_
  let i : Fin 4 → ℕ := fun t ↦ (![k, -k, ℓ, -ℓ] t % ((5 ^ α : ℕ) : ℤ)).toNat
  have hnk : (-k) % 5 = 4 := by omega
  have hi0 : i 0 % 5 = 1 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) k, hk]
    rfl
  have hi1 : i 1 % 5 = 4 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) (-k), hnk]
    rfl
  have hi2 : i 2 % 5 = 0 := by
    dsimp [i]
    rw [toNat_emod_five_pow_mod_five (by omega) ℓ, hℓ]
    rfl
  have hnd0 : ¬ 5 ∣ i 0 := by omega
  have hnd1 : ¬ 5 ∣ i 1 := by omega
  have hd2 : 5 ∣ i 2 := Nat.dvd_of_mod_eq_zero hi2
  have hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 5 ^ α - 1 :=
    ⟨Nat.pos_of_ne_zero hj0, Nat.le_pred_of_lt j.isLt⟩
  exact lemb_8 (by omega) hω hj hnd0 hnd1 hd2

/-- Case 10(iii) of `\label{thm:main}` (proved in `\label{sec:remaining}` via
`\label{lem:obstruction}` and `\label{prop:podd}`(b)): when `{k % 5, ℓ % 5} = {0, 1}`, a
`4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` admits no `(1, 2)`-regular
set. -/
theorem not_hasRegularSet_one_two_of_mod_five_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 0) ∨ (ℓ % 5 = 1 ∧ k % 5 = 0)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 2 := by
  rcases hmod with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact not_hasRegularSet_one_two_of_mod_five_one_zero_aux hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact not_hasRegularSet_one_two_of_mod_five_one_zero_aux
      (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk

end OneTwoCharacterization

/-! ### 4. Complement Duality for `(2, 3)`-Regular Sets -/

section TwoThreeCharacterization

/-- Explicit `(2, 3)`-regular set witness `x^2⟨x^5⟩ ∪ x^3⟨x^5⟩ ∪ x^4⟨x^5⟩` in
`circulantQuarticGraph n k ℓ` when `{k % 5, ℓ % 5} = {1, 2}` and `5 ∣ n`
(`\label{ComplementaryRelation}` applied to `\label{thm:main}` Case 10(i)). -/
theorem isRegularSet_two_three_of_mod_five_one_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) (h5 : 5 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 3
      (circulantGen n 2 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 3 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 4 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n)))) := by
  have hcompl := hreg.isProperRegularSet_compl
    (isRegularSet_one_two_of_mod_five_one_two hreg hmod h5)
  have hset :
      ((circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))))ᶜ =
      circulantGen n 2 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 3 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 4 • (circulantSubgroup n 5 : Set (Multiplicative (ZMod n))) := by
    ext v
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    rw [hv]
    simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe,
      mem_circulantSubgroup_iff_dvd h5, mem_leftCoset_circulantSubgroup_iff h5]
    omega
  simpa only [hset] using hcompl

/-- Complement duality (`\label{ComplementaryRelation}` applied to `\label{thm:main}`
Case 10(i)): when `{k % 5, ℓ % 5} = {1, 2}`, a `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits a `(2, 3)`-regular set if and only if `5 ∣ n`. -/
theorem hasRegularSet_two_three_iff_five_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 3 ↔ 5 ∣ n := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 1 ≤ 4) (by decide : 2 ≤ 4)]
  exact hasRegularSet_one_two_iff_five_dvd hreg hmod

/-- Complement duality (`\label{ComplementaryRelation}` applied to `\label{thm:main}`
Case 10(ii)): when `k % 5 = 1` and `ℓ % 5 = 1`, a `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits no `(2, 3)`-regular set. -/
theorem not_hasRegularSet_two_three_of_mod_five_one_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 5 = 1) (hℓ : ℓ % 5 = 1) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 3 := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 1 ≤ 4) (by decide : 2 ≤ 4)]
  exact not_hasRegularSet_one_two_of_mod_five_one_one hreg hk hℓ

/-- Complement duality (`\label{ComplementaryRelation}` applied to `\label{thm:main}`
Case 10(iii)): when `{k % 5, ℓ % 5} = {0, 1}`, a `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits no `(2, 3)`-regular set. -/
theorem not_hasRegularSet_two_three_of_mod_five_one_zero {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hmod : (k % 5 = 1 ∧ ℓ % 5 = 0) ∨ (ℓ % 5 = 1 ∧ k % 5 = 0)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 3 := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 1 ≤ 4) (by decide : 2 ≤ 4)]
  exact not_hasRegularSet_one_two_of_mod_five_one_zero hreg hmod

end TwoThreeCharacterization

end Papers.arxiv_2609_09414
