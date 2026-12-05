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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_09414.Preliminaries
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Diagonal `(a, a)`- and Extremal `(0, |S|)`, `(1, |S|)`, `(|S|, 0)`-Regular Sets

This module formalizes Sections 3–5 of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`):
`(2, 2)`-regular sets in circulant quartic graphs and the `ZMod 8` example (Section 3),
bipartiteness and `(0, d)`- / `(0, 4)`-regular sets in connected regular and cyclic Cayley graphs
(Section 4), and nonexistence of `(1, |S|)`- and `(1, 4)`-regular sets (Section 5), together with
auxiliary cyclic character, eigenvalue, and extremal regular-set results.

## Main declarations

1. **Section 3 (`(2, 2)`-regular sets and the `ZMod 8` example)**:
   * `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_odd_mod_two`: normalizing an even-order
     coprime-jump circulant quartic graph to `k₁ % 2 = 1`.
   * `Papers.arxiv_2609_09414.isRegularSet_two_two_of_odd_even`,
     `Papers.arxiv_2609_09414.hasRegularSet_two_two_iff_even`,
     `Papers.arxiv_2609_09414.isRegularSet_two_two_of_odd_odd`,
     `Papers.arxiv_2609_09414.hasRegularSet_two_two_iff_four_dvd`: complete characterization of
     `(2, 2)`-regular sets in `4`-regular circulant quartic graphs (Case 14 of Theorem 1.3).
   * `Papers.arxiv_2609_09414.ex_Cayley8_two_two`,
     `Papers.arxiv_2609_09414.ex_Cayley8_three_three`,
     `Papers.arxiv_2609_09414.ex_Cayley8_one_one`, and
     `Papers.arxiv_2609_09414.ex_Cayley8_iso_K44`: concrete `(2, 2)`-, `(3, 3)`-, and
     `(1, 1)`-regular set witnesses on `ZMod 8`, and the isomorphism
     `circulantQuarticGraph 8 1 3 ≃g completeBipartiteGraph (Fin 4) (Fin 4)`.
2. **Section 4 (`(0, 4)`-regular sets, bipartiteness, and cyclic characters)**:
   * `Papers.arxiv_2609_09414.hasProperRegularSet_zero_self_iff_isBipartite_and_parts`:
     characterization of `(0, d)`-regular sets in connected `d`-regular graphs (`d ≥ 1`) as
     precisely the two parts of the unique bipartition.
   * `Papers.arxiv_2609_09414.isBipartite_mulCayley_zmod_iff`: bipartiteness criterion for
     connected cyclic Cayley graphs `Cay(ℤ_n, S)`.
   * `Papers.arxiv_2609_09414.hasRegularSet_zero_card_zmod_iff_even`,
     `Papers.arxiv_2609_09414.hasRegularSet_zero_four_of_odd_even`,
     `Papers.arxiv_2609_09414.hasRegularSet_zero_four_iff_even`: characterization of
     `(0, |S|)`-regular sets for all-odd generators and `(0, 4)`-regular sets in circulant
     quartic graphs (Case 4 of Theorem 1.3).
   * Auxiliary character and spectral APIs: `Papers.arxiv_2609_09414.zmodMonoidHom`,
     `Papers.arxiv_2609_09414.zmodMonoidHom_apply`,
     `Papers.arxiv_2609_09414.zmodMonoidHom_surjective`,
     `Papers.arxiv_2609_09414.mulCayley_adjMatrix_mulVec_abelian`,
     `Papers.arxiv_2609_09414.mulCayley_adjMatrix_charpoly_abelian`,
     `Papers.arxiv_2609_09414.mulCayley_adjMatrix_eigenvalue_iff_abelian`,
     `Papers.arxiv_2609_09414.mulCayley_adjMatrix_mem_spectrum_iff_abelian`,
     `Papers.arxiv_2609_09414.not_isBipartite_zmod_of_odd_even`,
     `Papers.arxiv_2609_09414.not_isBipartite_quartic_of_odd_even`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_zero_card_of_odd_even`,
     `Papers.arxiv_2609_09414.not_isBipartite_zmod_odd_of_odd_even`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_zero_card_odd_of_odd_even`, and
     `Papers.arxiv_2609_09414.ex_Cay_zero_card_witnesses`.
3. **Section 5 (`(1, 4)`-regular sets and extremal nonexistence)**:
   * `Papers.arxiv_2609_09414.not_hasRegularSet_one_card`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_one_four_quartic`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_zero_three_quartic`: nonexistence of
     `(1, |S|)`-regular sets under conjugation closure, and `(1, 4)`- /
     `(0, 3)`-regular nonexistence in circulant quartic graphs (Case 12 of Theorem 1.3).
   * Auxiliary preserved APIs: `Papers.arxiv_2609_09414.finset_eq_iff_forall_monoidHom_sum_eq`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_card_zero_even`,
     `Papers.arxiv_2609_09414.not_hasRegularSet_four_zero_quartic`, and
     `Papers.arxiv_2609_09414.not_hasRegularSet_card_zero_odd`.

## Source correspondence

Formalizes Sections 3–5 of `submission_revised_v7.tex`
(`arXiv:2609.09414v2`):

* **Section 3** (`(2, 2)`-regular sets, Case 14 of `\label{thm:main}`, and the `ZMod 8` example):
  `Papers.arxiv_2609_09414.isRegularSet_two_two_of_odd_even`,
  `Papers.arxiv_2609_09414.hasRegularSet_two_two_iff_even`,
  `Papers.arxiv_2609_09414.isRegularSet_two_two_of_odd_odd`,
  `Papers.arxiv_2609_09414.hasRegularSet_two_two_iff_four_dvd`,
  `Papers.arxiv_2609_09414.ex_Cayley8_two_two`,
  `Papers.arxiv_2609_09414.ex_Cayley8_three_three`,
  `Papers.arxiv_2609_09414.ex_Cayley8_one_one`, and
  `Papers.arxiv_2609_09414.ex_Cayley8_iso_K44`.
* **Section 4** (`(0, 4)`-regular sets, and
  Case 4 of `\label{thm:main}`):
  `Papers.arxiv_2609_09414.hasProperRegularSet_zero_self_iff_isBipartite_and_parts`,
  `Papers.arxiv_2609_09414.isBipartite_mulCayley_zmod_iff`,
  `Papers.arxiv_2609_09414.hasRegularSet_zero_four_of_odd_even`, and
  `Papers.arxiv_2609_09414.hasRegularSet_zero_four_iff_even`.
* **Section 5** (`(1, 4)`-regular sets, and Case 12 of `\label{thm:main}`):
  `Papers.arxiv_2609_09414.not_hasRegularSet_one_card`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_one_four_quartic`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_zero_three_quartic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Matrix Pointwise

/-! ### Section 3: `(a, a)`-Regular Sets -/

section DiagonalRegularSets

private lemma pairwise_ne_of_card_eq_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ x y z : α, ({x, y, z} : Finset α).card ≤ 3 := fun _ _ _ ↦ Finset.card_le_three
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun had ↦ ?_, fun hbc ↦ ?_, fun hbd ↦ ?_, fun hcd ↦ ?_⟩
  · subst hab
    have hsub : ({a, a, c, d} : Finset α) = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a c d; omega
  · subst hac
    have hsub : ({a, b, a, d} : Finset α) = {a, b, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a b d; omega
  · subst had
    have hsub : ({a, b, c, a} : Finset α) = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a b c; omega
  · subst hbc
    have hsub : ({a, b, b, d} : Finset α) = {a, b, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a b d; omega
  · subst hbd
    have hsub : ({a, b, c, b} : Finset α) = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a b c; omega
  · subst hcd
    have hsub : ({a, b, c, c} : Finset α) = {a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hsub ▸ hle3 a b c; omega

/-- Normalizes an even-order connected-jump circulant quartic graph
`circulantQuarticGraph (2 * m) k ℓ` with `Nat.Coprime k ℓ` to an isomorphic one with positive
jumps `k₁, ℓ₁` satisfying `k₁ % 2 = 1`. -/
theorem circulantQuarticGraph_iso_odd_mod_two {m k ℓ : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hℓ : 0 < ℓ) (hcop : Nat.Coprime k ℓ) :
    ∃ k₁ ℓ₁ : ℕ, 0 < k₁ ∧ 0 < ℓ₁ ∧ k₁ % 2 = 1 ∧ (ℓ₁ % 2 = 0 ∨ ℓ₁ % 2 = 1) ∧
      Nonempty (circulantQuarticGraph (2 * m) k ℓ ≃g circulantQuarticGraph (2 * m) k₁ ℓ₁) := by
  by_cases hk_odd : k % 2 = 1
  · have hcop2 : Nat.Coprime k 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hk_odd)
    obtain ⟨y, hy_pos, hy_cop, hy_mod⟩ :=
      exists_pos_coprime_mul_modEq (mul_pos two_pos hm) (dvd_mul_right 2 m) hcop2
    refine ⟨k * y, ℓ * y, mul_pos hk hy_pos, mul_pos hℓ hy_pos, ?_,
      Nat.mod_two_eq_zero_or_one _, ?_⟩
    · simpa [Nat.ModEq] using hy_mod
    · obtain ⟨iso⟩ := circulantQuarticGraph_iso_mul_coprime hy_cop (k : ℤ) (ℓ : ℤ)
      exact ⟨by simpa [Nat.cast_mul] using iso⟩
  · have hℓ_odd : ℓ % 2 = 1 := by
      by_contra hℓ_not
      have hd2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have hd2ℓ : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (by omega)
      have h2gcd : 2 ∣ Nat.gcd k ℓ := Nat.dvd_gcd hd2k hd2ℓ
      rw [hcop] at h2gcd
      omega
    have hcop2 : Nat.Coprime ℓ 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hℓ_odd)
    obtain ⟨y, hy_pos, hy_cop, hy_mod⟩ :=
      exists_pos_coprime_mul_modEq (mul_pos two_pos hm) (dvd_mul_right 2 m) hcop2
    refine ⟨ℓ * y, k * y, mul_pos hℓ hy_pos, mul_pos hk hy_pos, ?_,
      Nat.mod_two_eq_zero_or_one _, ?_⟩
    · simpa [Nat.ModEq] using hy_mod
    · obtain ⟨iso⟩ := circulantQuarticGraph_iso_mul_coprime hy_cop (ℓ : ℤ) (k : ℤ)
      rw [circulantQuarticGraph_symm_params]
      exact ⟨by simpa [Nat.cast_mul] using iso⟩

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

/-- Explicit `(2, 2)`-regular set witness `circulantSubgroup n 2` when `k % 2 = 1`, `ℓ % 2 = 0`,
and `2 ∣ n`. -/
theorem isRegularSet_two_two_of_odd_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 0) (h2 : 2 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 2
      (circulantSubgroup n 2 : Set (Multiplicative (ZMod n))) := by
  classical
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  rw [circulantQuarticFinset_def] at hcard
  obtain ⟨hne_k, _, _, _, _, hne_ℓ⟩ := pairwise_ne_of_card_eq_four hcard
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter (· ∈ circulantSubgroup n 2)
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      (circulantSubgroup n 2 : Set (Multiplicative (ZMod n))) := by
    ext v; simp [Cfin]
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (circulantSubgroup n 2).one_mem⟩⟩,
    fun huniv ↦ ?_, ?_, ?_⟩
  · have hmem : circulantGen n 1 ∈ Cfin := huniv ▸ Finset.mem_univ _
    rw [Finset.mem_filter] at hmem
    have hdvd : (2 : ℤ) ∣ 1 := (mem_circulantSubgroup_iff_dvd h2).mp hmem.2
    omega
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    have ha2 : (2 : ℤ) ∣ a := (mem_circulantSubgroup_iff_dvd h2).mp (hv_eq ▸ hv.2)
    have hinter : (circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin =
        {v * circulantGen n ℓ, v * circulantGen n (-ℓ)} := by
      ext w
      rw [Finset.mem_inter, circulantQuartic_neighborFinset_eq hreg v, Finset.mem_image,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, _, hsC⟩
        rw [mem_circulantQuarticFinset] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2] at hsC
          omega
        · rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2] at hsC
          omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨⟨circulantGen n ℓ,
            mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩,
            Finset.mem_univ _, ?_⟩
          rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2]
          omega
        · refine ⟨⟨circulantGen n (-ℓ),
              mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩,
              Finset.mem_univ _, ?_⟩
          rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2]
          omega
    rw [hinter, Finset.card_pair (fun h ↦ hne_ℓ (mul_left_cancel h))]
  · intro v hv
    rw [Finset.mem_filter, not_and] at hv
    have hv_not : v ∉ circulantSubgroup n 2 := hv (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    have ha2 : ¬ (2 : ℤ) ∣ a := fun hd ↦
      hv_not (hv_eq ▸ (mem_circulantSubgroup_iff_dvd h2).mpr hd)
    have hinter : (circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin =
        {v * circulantGen n k, v * circulantGen n (-k)} := by
      ext w
      rw [Finset.mem_inter, circulantQuartic_neighborFinset_eq hreg v, Finset.mem_image,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, _, hsC⟩
        rw [mem_circulantQuarticFinset] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2] at hsC
          omega
        · rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2] at hsC
          omega
      · rintro (rfl | rfl)
        · refine ⟨⟨circulantGen n k, mem_circulantQuarticFinset.mpr (Or.inl rfl), rfl⟩,
            Finset.mem_univ _, ?_⟩
          rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2]
          omega
        · refine ⟨⟨circulantGen n (-k), mem_circulantQuarticFinset.mpr (Or.inr (Or.inl rfl)),
            rfl⟩, Finset.mem_univ _, ?_⟩
          rw [hv_eq, ← circulantGen_add, mem_circulantSubgroup_iff_dvd h2]
          omega
    rw [hinter, Finset.card_pair (fun h ↦ hne_k (mul_left_cancel h))]

/-- When `k % 2 = 1` and `ℓ % 2 = 0`, a `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits a `(2, 2)`-regular set if and only if `2 ∣ n`. -/
theorem hasRegularSet_two_two_iff_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 0) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 2 ↔ 2 ∣ n := by
  constructor
  · rintro ⟨C, hC⟩
    classical
    let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
    have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
    have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 2
        (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
    have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
      circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
    have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
      one_notMem_circulantQuarticFinset_of_card_eq_four hcard
    have hid := card_mul_eq_zmod h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hCfin
    rw [hcard] at hid
    have h2n : (2 * Cfin.card : ℤ) = n := by omega
    exact Int.natCast_dvd_natCast.mp ⟨Cfin.card, by omega⟩
  · intro h2
    exact ⟨_, isRegularSet_two_two_of_odd_even hreg hk hℓ h2⟩

private lemma two_two_inter_card_pair {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {Cfin : Finset (Multiplicative (ZMod n))} {a x y : ℤ}
    (hxy : circulantGen n x ≠ circulantGen n y)
    (hxS : circulantGen n x ∈ circulantQuarticFinset n k ℓ)
    (hyS : circulantGen n y ∈ circulantQuarticFinset n k ℓ)
    (hxC : circulantGen n (a + x) ∈ Cfin) (hyC : circulantGen n (a + y) ∈ Cfin)
    (hother : ∀ s ∈ circulantQuarticFinset n k ℓ, s ≠ circulantGen n x → s ≠ circulantGen n y →
      circulantGen n a * s ∉ Cfin) :
    #((circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin) = 2 := by
  have hinter : (circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin =
      {circulantGen n a * circulantGen n x, circulantGen n a * circulantGen n y} := by
    ext w
    rw [Finset.mem_inter, circulantQuartic_neighborFinset_eq hreg (circulantGen n a),
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hwC⟩
      by_cases hsx : s = circulantGen n x
      · exact Or.inl (by rw [hsx])
      · by_cases hsy : s = circulantGen n y
        · exact Or.inr (by rw [hsy])
        · exact absurd hwC (hother s hs hsx hsy)
    · rintro (rfl | rfl)
      · exact ⟨⟨circulantGen n x, hxS, rfl⟩, by rw [← circulantGen_add]; exact hxC⟩
      · exact ⟨⟨circulantGen n y, hyS, rfl⟩, by rw [← circulantGen_add]; exact hyC⟩
  rw [hinter, Finset.card_pair (fun h ↦ hxy (mul_left_cancel h))]

/-- Explicit `(2, 2)`-regular set witness `⟨x^4⟩ ∪ x⟨x^4⟩` when `k % 2 = 1`, `ℓ % 2 = 1`, and
`4 ∣ n`. -/
theorem isRegularSet_two_two_of_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 1) (h4 : 4 ∣ n) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 2
      ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
  classical
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  rw [circulantQuarticFinset_def] at hcard
  obtain ⟨hne_k, hne_kℓ, hne_kℓn, hne_knℓ, hne_knℓn, hne_ℓ⟩ := pairwise_ne_of_card_eq_four hcard
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter fun v ↦
      v ∈ (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) := by
    ext v; simp [Cfin]
  have hmem_iff : ∀ x : ℤ, circulantGen n x ∈ Cfin ↔ x % 4 = 0 ∨ x % 4 = 1 :=
    fun x ↦ by
      simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
        SetLike.mem_coe, mem_circulantSubgroup_iff_dvd h4,
        mem_leftCoset_circulantSubgroup_iff h4]
      omega
  have hexact_one : ∀ a m : ℤ, m % 2 = 1 →
      ((circulantGen n (a + m) ∈ Cfin ∧ circulantGen n (a + (-m)) ∉ Cfin) ∨
        (circulantGen n (a + m) ∉ Cfin ∧ circulantGen n (a + (-m)) ∈ Cfin)) := by
    intro a m hm
    rw [hmem_iff, hmem_iff]
    omega
  have hS_k : circulantGen n k ∈ circulantQuarticFinset n k ℓ :=
    mem_circulantQuarticFinset.mpr (Or.inl rfl)
  have hS_nk : circulantGen n (-k) ∈ circulantQuarticFinset n k ℓ :=
    mem_circulantQuarticFinset.mpr (Or.inr (Or.inl rfl))
  have hS_ℓ : circulantGen n ℓ ∈ circulantQuarticFinset n k ℓ :=
    mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hS_nℓ : circulantGen n (-ℓ) ∈ circulantQuarticFinset n k ℓ :=
    mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hcount : ∀ v : Multiplicative (ZMod n),
      #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin) = 2 := by
    intro v
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
    rw [hv_eq]
    rcases hexact_one a k hk with ⟨hk_in, hkn_out⟩ | ⟨hk_out, hkn_in⟩ <;>
      rcases hexact_one a ℓ hℓ with ⟨hℓ_in, hℓn_out⟩ | ⟨hℓ_out, hℓn_in⟩
    · refine two_two_inter_card_pair hreg hne_kℓ hS_k hS_ℓ hk_in hℓ_in fun s hs hsk hsℓ ↦ ?_
      rw [mem_circulantQuarticFinset] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact absurd rfl hsk
      · rwa [← circulantGen_add]
      · exact absurd rfl hsℓ
      · rwa [← circulantGen_add]
    · refine two_two_inter_card_pair hreg hne_kℓn hS_k hS_nℓ hk_in hℓn_in fun s hs hsk hsℓ ↦ ?_
      rw [mem_circulantQuarticFinset] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact absurd rfl hsk
      · rwa [← circulantGen_add]
      · rwa [← circulantGen_add]
      · exact absurd rfl hsℓ
    · refine two_two_inter_card_pair hreg hne_knℓ hS_nk hS_ℓ hkn_in hℓ_in fun s hs hsk hsℓ ↦ ?_
      rw [mem_circulantQuarticFinset] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · rwa [← circulantGen_add]
      · exact absurd rfl hsk
      · exact absurd rfl hsℓ
      · rwa [← circulantGen_add]
    · refine two_two_inter_card_pair hreg hne_knℓn hS_nk hS_nℓ hkn_in hℓn_in
        fun s hs hsk hsℓ ↦ ?_
      rw [mem_circulantQuarticFinset] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · rwa [← circulantGen_add]
      · exact absurd rfl hsk
      · rwa [← circulantGen_add]
      · exact absurd rfl hsℓ
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (circulantSubgroup n 4).one_mem⟩⟩,
    fun huniv ↦ ?_, fun v _ ↦ hcount v, fun v _ ↦ hcount v⟩
  have hmem : circulantGen n 2 ∈ Cfin := huniv ▸ Finset.mem_univ _
  rw [hmem_iff] at hmem
  omega

/-- When `k % 2 = 1` and `ℓ % 2 = 1`, a `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits a `(2, 2)`-regular set if and only if `4 ∣ n`. -/
theorem hasRegularSet_two_two_iff_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 1) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 2 2 ↔ 4 ∣ n := by
  constructor
  · rintro ⟨C, hC⟩
    classical
    let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
    have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
    have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 2
        (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
    have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
      circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
    have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
      one_notMem_circulantQuarticFinset_of_card_eq_four hcard
    have hid := card_mul_eq_zmod h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hCfin
    rw [hcard] at hid
    have h2 : 2 ∣ n := Int.natCast_dvd_natCast.mp ⟨Cfin.card, by omega⟩
    let E : Finset (Multiplicative (ZMod n)) :=
      Finset.univ.filter (· ∈ circulantSubgroup n 2)
    let O : Finset (Multiplicative (ZMod n)) := Finset.univ \ E
    let C_O : Finset (Multiplicative (ZMod n)) := Cfin.filter (· ∉ E)
    have hE_flip : ∀ v : Multiplicative (ZMod n), v ∈ E ↔ v * circulantGen n 1 ∉ E := by
      intro v
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
      have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hv_eq, ← circulantGen_add,
        mem_circulantSubgroup_iff_dvd h2]
      omega
    have hO_card : E.card = O.card := by
      refine Finset.card_bij (fun v _ ↦ v * circulantGen n 1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hE_flip v).mp hv⟩
      · intro v₁ _ v₂ _ h
        exact mul_right_cancel h
      · intro w hw
        rw [Finset.mem_sdiff] at hw
        refine ⟨w * circulantGen n (-1), ?_, by simp [mul_assoc]⟩
        by_contra hnot
        have hmul : w * circulantGen n (-1) * circulantGen n 1 = w := by
          simp [mul_assoc]
        have heq := (hE_flip (w * circulantGen n (-1))).not.mp hnot
        rw [hmul, not_not] at heq
        exact hw.2 heq
    have hE_card : 2 * E.card = n := by
      have hsum : E.card + O.card = (Finset.univ : Finset (Multiplicative (ZMod n))).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ E)]
      rw [← hO_card, Finset.card_univ, Fintype.card_multiplicative, ZMod.card] at hsum
      omega
    have hstep_adj : ∀ {u v : Multiplicative (ZMod n)},
        (circulantQuarticGraph n k ℓ).Adj u v → (u ∈ E ↔ v ∉ E) := by
      intro u v hadj
      have huvS : u⁻¹ * v ∈ circulantQuarticFinset n k ℓ := by
        rw [circulantQuarticGraph_def, circulantQuarticSet_def,
          SimpleGraph.mulCayley_adj_iff_mem_of_symm h1
            (fun _ hs ↦ inv_mem_circulantQuarticFinset hs)] at hadj
        exact hadj
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective u.toAdd
      have hu_eq : u = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
      rw [mem_circulantQuarticFinset] at huvS
      have hveq : v = u * (u⁻¹ * v) := (mul_inv_cancel_left u v).symm
      rcases huvS with hs | hs | hs | hs <;>
        · rw [hs, hu_eq, ← circulantGen_add] at hveq
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hu_eq, hveq,
            mem_circulantSubgroup_iff_dvd h2]
          omega
    have hCfin_reg := SimpleGraph.isProperRegularSet_iff_finset.mp hCfin
    have h_lhs :
        ∑ v ∈ E, #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin) = 2 * E.card := by
      calc ∑ v ∈ E, #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin)
          = ∑ _v ∈ E, (2 : ℕ) := Finset.sum_congr rfl fun v _ ↦ by
              by_cases hvC : v ∈ Cfin
              · exact hCfin_reg.2.2.1 v hvC
              · exact hCfin_reg.2.2.2 v hvC
        _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h_inter_eq : ∀ v ∈ E,
        (circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin =
          (circulantQuarticGraph n k ℓ).neighborFinset v ∩ C_O := fun v hv ↦ by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, C_O, Finset.mem_filter]
      constructor
      · rintro ⟨hadj, hwC⟩
        exact ⟨hadj, hwC, (hstep_adj hadj).mp hv⟩
      · rintro ⟨hadj, hwC, _⟩
        exact ⟨hadj, hwC⟩
    have h_rhs : ∑ v ∈ E, #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin) =
        4 * C_O.card := by
      have h_sum_eq : ∑ v ∈ E, #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin) =
          ∑ v ∈ E, #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ C_O) :=
        Finset.sum_congr rfl fun v hv ↦ congrArg Finset.card (h_inter_eq v hv)
      rw [h_sum_eq]
      have hboole : ∀ v ∈ E,
          #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ C_O) =
            ∑ w ∈ C_O, if (circulantQuarticGraph n k ℓ).Adj v w then 1 else 0 := fun v _ ↦ by
        have hflt : (circulantQuarticGraph n k ℓ).neighborFinset v ∩ C_O =
            C_O.filter ((circulantQuarticGraph n k ℓ).Adj v ·) := by
          ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hflt, Finset.card_filter]
      rw [Finset.sum_congr rfl hboole, Finset.sum_comm]
      calc ∑ w ∈ C_O, ∑ v ∈ E, (if (circulantQuarticGraph n k ℓ).Adj v w then 1 else 0)
          = ∑ w ∈ C_O, ∑ v ∈ E, (if (circulantQuarticGraph n k ℓ).Adj w v then 1 else 0) :=
            Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              simp [SimpleGraph.adj_comm]
        _ = ∑ w ∈ C_O, #((circulantQuarticGraph n k ℓ).neighborFinset w ∩ E) :=
            Finset.sum_congr rfl fun w _ ↦ by
              have hflt : (circulantQuarticGraph n k ℓ).neighborFinset w ∩ E =
                  E.filter ((circulantQuarticGraph n k ℓ).Adj w ·) := by
                ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
              rw [hflt, Finset.card_filter]
        _ = ∑ w ∈ C_O, #((circulantQuarticGraph n k ℓ).neighborFinset w) :=
            Finset.sum_congr rfl fun w hw ↦ by
              have hw_notE : w ∉ E := (Finset.mem_filter.mp hw).2
              congr 1
              rw [Finset.inter_eq_left]
              intro v hv
              rw [SimpleGraph.mem_neighborFinset] at hv
              exact not_not.mp ((hstep_adj hv).not.mp hw_notE)
        _ = ∑ _w ∈ C_O, 4 := Finset.sum_congr rfl fun w _ ↦ by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w]
        _ = 4 * C_O.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact ⟨C_O.card, by omega⟩
  · intro h4
    exact ⟨_, isRegularSet_two_two_of_odd_odd hreg hk hℓ h4⟩

/-- Concrete witness on `ZMod 8`: `circulantSubgroup 8 2` (`{1, x^2, x^4, x^6}`) is a
`(2, 2)`-regular set in `circulantQuarticGraph 8 1 2`. -/
theorem ex_Cayley8_two_two :
    (circulantQuarticGraph 8 1 2).IsProperRegularSet 2 2
      (circulantSubgroup 8 2 : Set (Multiplicative (ZMod 8))) := by
  have hreg : (circulantQuarticGraph 8 1 2).IsRegularOfDegree 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mpr (by rw [circulantQuarticFinset_def]; decide)
  exact isRegularSet_two_two_of_odd_even hreg (by decide) (by decide) (by decide)

/-- Concrete witness on `ZMod 8`: `{1, x, x^2, x^3, x^4, x^5}` is a `(3, 3)`-regular set in
`circulantQuarticGraph 8 1 3`. -/
theorem ex_Cayley8_three_three :
    (circulantQuarticGraph 8 1 3).IsProperRegularSet 3 3
      (({circulantGen 8 0, circulantGen 8 1, circulantGen 8 2,
          circulantGen 8 3, circulantGen 8 4, circulantGen 8 5} :
        Finset (Multiplicative (ZMod 8))) : Set (Multiplicative (ZMod 8))) := by
  rw [SimpleGraph.isProperRegularSet_iff_finset]
  decide

/-- Concrete witness on `ZMod 8`: `{x^6, x^7}` is a `(1, 1)`-regular set in
`circulantQuarticGraph 8 1 3` (complement of `{1, x, x^2, x^3, x^4, x^5}`). -/
theorem ex_Cayley8_one_one :
    (circulantQuarticGraph 8 1 3).IsProperRegularSet 1 1
      (({circulantGen 8 6, circulantGen 8 7} :
        Finset (Multiplicative (ZMod 8))) : Set (Multiplicative (ZMod 8))) := by
  rw [SimpleGraph.isProperRegularSet_iff_finset]
  decide

/-- Graph isomorphism identifying `circulantQuarticGraph 8 1 3` with the complete bipartite graph
`completeBipartiteGraph (Fin 4) (Fin 4)` (`K_{4,4}`), sending even powers to the left part and odd
powers to the right part. -/
theorem ex_Cayley8_iso_K44 :
    Nonempty (circulantQuarticGraph 8 1 3 ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  let toFun : Multiplicative (ZMod 8) → Fin 4 ⊕ Fin 4 := fun v ↦
    if v.toAdd.val % 2 = 0 then
      Sum.inl ⟨v.toAdd.val / 2, by have := v.toAdd.val_lt; omega⟩
    else
      Sum.inr ⟨v.toAdd.val / 2, by have := v.toAdd.val_lt; omega⟩
  let invFun : Fin 4 ⊕ Fin 4 → Multiplicative (ZMod 8) := fun s ↦
    match s with
    | Sum.inl i => circulantGen 8 (2 * (i : ℤ))
    | Sum.inr i => circulantGen 8 (2 * (i : ℤ) + 1)
  have hrel : ∀ u v : Multiplicative (ZMod 8),
      (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (toFun u) (toFun v) ↔
        (circulantQuarticGraph 8 1 3).Adj u v := by
    simp only [completeBipartiteGraph]
    decide
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, fun {u v} ↦ hrel u v⟩⟩
  · decide
  · decide

end DiagonalRegularSets

/-! ### Section 4: `(0, 4)`-Regular Sets, Bipartiteness, and Cyclic Characters -/

section ZeroCardRegularSets

private lemma exp_two_pi_I_mul_zmod_val {n : ℕ} [NeZero n] (h : Fin n) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((k : ZMod n).val : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval_z : (((k : ZMod n).val : ℕ) : ℤ) = k % (n : ℤ) := ZMod.val_intCast k
  have hdiv : k = ((k : ZMod n).val : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
    rw [hval_z, add_comm, Int.mul_ediv_add_emod]
  have hdivC : (k : ℂ) = ((k : ZMod n).val : ℂ) + (n : ℂ) * ((k / (n : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp_eq :
      2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (h : ℂ) * ((k : ZMod n).val : ℂ) / (n : ℂ) +
          (((h : ℕ) : ℤ) * (k / (n : ℤ)) : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hdivC]
    push_cast
    field_simp [hn]
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `n` irreducible degree-`1` complex characters `χ_h(x ^ k) = exp(2π i h k / n)` of
`Multiplicative (ZMod n)`. -/
noncomputable def zmodMonoidHom {n : ℕ} [NeZero n] (h : Fin n) :
    Multiplicative (ZMod n) →* ℂˣ where
  toFun g :=
    (Complex.exp_ne_zero
      (2 * Real.pi * Complex.I * (h : ℂ) * (g.toAdd.val : ℂ) / (n : ℂ))).isUnit.unit
  map_one' := Units.ext (by simp)
  map_mul' g₁ g₂ := by
    apply Units.ext
    simp only [Units.val_mul, IsUnit.unit_spec, toAdd_mul]
    obtain ⟨k₁, hk₁⟩ := ZMod.intCast_surjective g₁.toAdd
    obtain ⟨k₂, hk₂⟩ := ZMod.intCast_surjective g₂.toAdd
    rw [← hk₁, ← hk₂, ← Int.cast_add,
      exp_two_pi_I_mul_zmod_val, exp_two_pi_I_mul_zmod_val, exp_two_pi_I_mul_zmod_val,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Evaluation of `zmodMonoidHom h` on `circulantGen n k`. -/
@[simp]
theorem zmodMonoidHom_apply {n : ℕ} [NeZero n] (h : Fin n) (k : ℤ) :
    ((zmodMonoidHom h (circulantGen n k) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (n : ℂ)) := by
  simp only [zmodMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec,
    circulantGen_def, toAdd_ofAdd]
  exact exp_two_pi_I_mul_zmod_val h k

/-- Every complex character `χ : Multiplicative (ZMod n) →* ℂˣ` is of the form `zmodMonoidHom h`
for some `h : Fin n`. -/
theorem zmodMonoidHom_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (zmodMonoidHom (n := n)) := by
  intro χ
  let x : Multiplicative (ZMod n) := circulantGen n 1
  let ω : ℂ := (χ x : ℂ)
  have hω_pow : ω ^ n = 1 := by
    have hx_pow : x ^ n = 1 := by
      rw [circulantGen_pow, one_mul, circulantGen_eq_one_iff]
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx_pow, map_one, Units.val_one]
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hε : IsPrimitiveRoot ε n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  obtain ⟨h, hh_lt, hh_eq⟩ := hε.eq_pow_of_pow_eq_one hω_pow
  refine ⟨⟨h, hh_lt⟩, ?_⟩
  apply MonoidHom.ext
  intro g
  apply Units.ext
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.toAdd
  have hg : g = circulantGen n k := by rw [circulantGen_def, hk, ofAdd_toAdd]
  rw [hg, zmodMonoidHom_apply, circulantGen_eq_zpow, map_zpow, Units.val_zpow_eq_zpow_val]
  symm
  calc ((χ (circulantGen n 1) : ℂ) ^ k)
      = (ε ^ h) ^ k := by rw [show (χ (circulantGen n 1) : ℂ) = ω from rfl, ← hh_eq]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((h : ℕ) : ℂ) * (k : ℂ) / (n : ℂ)) := by
        dsimp only [ε]
        rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
        congr 1
        ring

/-- Every complex character `χ : G →* ℂˣ` of a finite abelian group `G` gives an eigenvector
`fun g ↦ (χ g : ℂ)` of `(SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ` with eigenvalue
`∑ s ∈ S, (χ s : ℂ)`. -/
theorem mulCayley_adjMatrix_mulVec_abelian {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (χ : G →* ℂˣ) :
    (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ *ᵥ (fun g ↦ (χ g : ℂ)) =
      (∑ s ∈ S, (χ s : ℂ)) • (fun g ↦ (χ g : ℂ)) :=
  SimpleGraph.mulCayley_adjMatrix_mulVec_monoidHom h1 hsymm χ

private noncomputable def addCharToMonoidHom {G : Type*} [Group G]
    (ψ : AddChar (Additive G) ℂ) : G →* ℂˣ where
  toFun g := (ψ.val_isUnit (Additive.ofMul g)).unit
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [AddChar.map_add_eq_mul])

private def monoidHomToAddChar {G : Type*} [Group G]
    (χ : G →* ℂˣ) : AddChar (Additive G) ℂ where
  toFun a := (χ a.toMul : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [toMul_add, map_mul]

private noncomputable def addCharEquivMonoidHom (G : Type*) [Group G] :
    AddChar (Additive G) ℂ ≃ (G →* ℂˣ) where
  toFun := addCharToMonoidHom
  invFun := monoidHomToAddChar
  left_inv _ := AddChar.ext _ _ fun _ ↦ rfl
  right_inv _ := MonoidHom.ext fun _ ↦ Units.ext rfl

private lemma sum_addChar_neg_mul_eq_ite {G : Type*} [CommGroup G] [Fintype G]
    (ψ₁ ψ₂ : AddChar (Additive G) ℂ) [Decidable (ψ₁ = ψ₂)] :
    ∑ g : G, ψ₁ (-Additive.ofMul g) * ψ₂ (Additive.ofMul g) =
      if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
  classical
  let ψ : AddChar (Additive G) ℂ :=
    { toFun := fun a ↦ ψ₁ (-a) * ψ₂ a
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        simp only [neg_add_rev, AddChar.map_add_eq_mul]
        ring }
  have hψ0 : ψ = 0 ↔ ψ₁ = ψ₂ := by
    constructor
    · intro h
      refine AddChar.ext _ _ fun a ↦ ?_
      have ha : ψ₁ (-a) * ψ₂ a = 1 := by
        simpa [ψ] using congrArg (fun f : AddChar (Additive G) ℂ ↦ f a) h
      have hinv : ψ₁ a * ψ₁ (-a) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      symm
      calc ψ₂ a = (ψ₁ a * ψ₁ (-a)) * ψ₂ a := by rw [hinv, one_mul]
        _ = ψ₁ a * (ψ₁ (-a) * ψ₂ a) := mul_assoc _ _ _
        _ = ψ₁ a := by rw [ha, mul_one]
    · rintro rfl
      refine AddChar.ext _ _ fun a ↦ ?_
      change ψ₁ (-a) * ψ₁ a = 1
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  calc ∑ g : G, ψ₁ (-Additive.ofMul g) * ψ₂ (Additive.ofMul g)
      = ∑ a : Additive G, ψ a :=
        Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
    _ = if ψ = 0 then (Fintype.card (Additive G) : ℂ) else 0 := AddChar.sum_eq_ite ψ
    _ = if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
        simp [hψ0, Fintype.card_additive]

/-- For a finite abelian group `G` of order `n` and symmetric `S` with `1 ∉ S`, there exists a
bijection `χ : Fin (Fintype.card G) → (G →* ℂˣ)` of the `n` characters of `G` such that the
characteristic polynomial of `(SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ` is
`∏ i, (X - C (∑ s ∈ S, (χ i s : ℂ)))`. -/
theorem mulCayley_adjMatrix_charpoly_abelian {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ χ : Fin (Fintype.card G) → (G →* ℂˣ), Function.Bijective χ ∧
      ((SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ).charpoly =
        ∏ i : Fin (Fintype.card G),
          (Polynomial.X - Polynomial.C (∑ s ∈ S, (χ i s : ℂ))) := by
  classical
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let eC : Fin (Fintype.card G) ≃ AddChar (Additive G) ℂ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AddChar.card_eq, Fintype.card_additive])
  let χ : Fin (Fintype.card G) → (G →* ℂˣ) := fun i ↦ addCharEquivMonoidHom G (eC i)
  refine ⟨χ, (addCharEquivMonoidHom G).bijective.comp eC.bijective, ?_⟩
  let P : Matrix G G ℂ := Matrix.of fun g h ↦ (χ (eG h) g : ℂ)
  let Q : Matrix G G ℂ := Matrix.of fun h g ↦ (eC (eG h)) (-Additive.ofMul g)
  let d : G → ℂ := fun h ↦ ∑ s ∈ S, (χ (eG h) s : ℂ)
  have hQP : Q * P = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
    ext h₁ h₂
    simp only [Q, P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, χ, addCharEquivMonoidHom, addCharToMonoidHom,
      Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec]
    rw [sum_addChar_neg_mul_eq_ite]
    simp [eC.injective.eq_iff, eG.injective.eq_iff]
  have hP_det : P.det ≠ 0 := by
    intro hP0
    have hdet := congrArg Matrix.det hQP
    rw [Matrix.det_mul, hP0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact pow_ne_zero _ hcard hdet.symm
  have hAP :
      (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ * P = P * Matrix.diagonal d := by
    ext g h
    have hmul :
        ((SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ *ᵥ (fun g' ↦ (χ (eG h) g' : ℂ))) g =
          ((∑ s ∈ S, (χ (eG h) s : ℂ)) • (fun g' ↦ (χ (eG h) g' : ℂ))) g :=
      congrFun (mulCayley_adjMatrix_mulVec_abelian h1 hsymm (χ (eG h))) g
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [P, d, Matrix.mulVec, dotProduct, mul_comm] using hmul
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hAP, Matrix.charpoly_diagonal]
  exact Fintype.prod_equiv eG _ _ fun _ ↦ rfl

/-- Spectrum characterization for Cayley graphs of finite abelian groups: `μ ∈ spectrum ℂ A`
if and only if `μ = ∑ s ∈ S, (χ s : ℂ)` for some character `χ : G →* ℂˣ`. -/
theorem mulCayley_adjMatrix_mem_spectrum_iff_abelian {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (μ : ℂ) :
    μ ∈ spectrum ℂ ((SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ) ↔
      ∃ χ : G →* ℂˣ, μ = ∑ s ∈ S, (χ s : ℂ) := by
  classical
  obtain ⟨χs, hbij, hchar⟩ := mulCayley_adjMatrix_charpoly_abelian h1 hsymm
  let A := (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ
  have halg : (algebraMap ℂ (Matrix G G ℂ)) μ = Matrix.scalar G μ := by
    ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hspec : μ ∈ spectrum ℂ A ↔ A.charpoly.IsRoot μ := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      halg, ← Matrix.eval_charpoly]
    rfl
  rw [hspec, hchar, Polynomial.IsRoot, Polynomial.eval_prod]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨χs i, hi⟩, fun ⟨ψ, hψ⟩ ↦
    let ⟨i, hi⟩ := hbij.surjective ψ
    ⟨i, hi ▸ hψ⟩⟩

/-- Full eigenvalue characterization for Cayley graphs of finite abelian groups: `μ : ℂ` is an
eigenvalue of `(SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ` if and only if
`μ = ∑ s ∈ S, (χ s : ℂ)` for some character `χ : G →* ℂˣ`. -/
theorem mulCayley_adjMatrix_eigenvalue_iff_abelian {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (μ : ℂ) :
    (∃ v : G → ℂ, v ≠ 0 ∧ (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ *ᵥ v = μ • v) ↔
      ∃ χ : G →* ℂˣ, μ = ∑ s ∈ S, (χ s : ℂ) := by
  classical
  let A := (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℂ
  have halg : (algebraMap ℂ (Matrix G G ℂ)) μ = Matrix.scalar G μ := by
    ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply]
  have heig : (∃ v : G → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔ μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      halg, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have hmul : (Matrix.scalar G μ - A) *ᵥ v = μ • v - A *ᵥ v := by
      ext g
      simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    rw [hmul, sub_eq_zero, eq_comm]
  exact heig.trans (mulCayley_adjMatrix_mem_spectrum_iff_abelian h1 hsymm μ)

/-- If `S` is a symmetric generating finset on `Multiplicative (ZMod n)` with `1 ∉ S` containing
both an odd power `x ^ t` and an even power `x ^ r`, then `mulCayley (S : Set _)` is not
bipartite. -/
theorem not_isBipartite_zmod_of_odd_even {n : ℕ}
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : circulantGen n t ∈ S) (hrS : circulantGen n r ∈ S) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsBipartite :=
  SimpleGraph.not_isBipartite_mulCayley_zmod_of_odd_even h1 hsymm ht hr htS hrS

private lemma circulantQuarticFinset_props_of_reg {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    (circulantQuarticFinset n k ℓ).card = 4 ∧
      (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ ∧
      ∀ s ∈ circulantQuarticFinset n k ℓ, s⁻¹ ∈ circulantQuarticFinset n k ℓ := by
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  exact ⟨hcard, one_notMem_circulantQuarticFinset_of_card_eq_four hcard,
    fun _ hs ↦ inv_mem_circulantQuarticFinset hs⟩

/-- If `circulantQuarticGraph n k ℓ` is `4`-regular and one of `k, ℓ` is odd while the other is
even, then `circulantQuarticGraph n k ℓ` is not bipartite. -/
theorem not_isBipartite_quartic_of_odd_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hpar : (Odd k ∧ Even ℓ) ∨ (Even k ∧ Odd ℓ)) :
    ¬ (circulantQuarticGraph n k ℓ).IsBipartite := by
  obtain ⟨_, h1, hsymm⟩ := circulantQuarticFinset_props_of_reg hreg
  rw [circulantQuarticGraph_def, circulantQuarticSet_def]
  rcases hpar with ⟨hk_odd, hℓ_even⟩ | ⟨hk_even, hℓ_odd⟩
  · exact not_isBipartite_zmod_of_odd_even h1 hsymm hk_odd hℓ_even
      (mem_circulantQuarticFinset.mpr (Or.inl rfl))
      (mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inl rfl))))
  · exact not_isBipartite_zmod_of_odd_even h1 hsymm hℓ_odd hk_even
      (mem_circulantQuarticFinset.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_circulantQuarticFinset.mpr (Or.inl rfl))

/-- Under mixed generator parity `Odd t`, `Even r` in `S`, `mulCayley (S : Set _)` on
`Multiplicative (ZMod n)` admits no `(0, S.card)`-regular set. -/
theorem not_hasRegularSet_zero_card_of_odd_even {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : circulantGen n t ∈ S) (hrS : circulantGen n r ∈ S) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet 0 S.card :=
  SimpleGraph.not_hasProperRegularSet_zero_card_mulCayley_zmod_of_odd_even h1 hsymm ht hr htS hrS

/-- When `S` is a symmetric generating finset with `1 ∉ S` containing both an odd power and an
even power, `mulCayley (S : Set _)` is not bipartite (regardless of the parity of `S.card`). -/
theorem not_isBipartite_zmod_odd_of_odd_even {n : ℕ}
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : circulantGen n t ∈ S) (hrS : circulantGen n r ∈ S) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsBipartite :=
  SimpleGraph.not_isBipartite_mulCayley_zmod_of_odd_even h1 hsymm ht hr htS hrS

/-- Under mixed generator parity, `mulCayley (S : Set _)` admits no `(0, S.card)`-regular set
(regardless of the parity of `S.card`). -/
theorem not_hasRegularSet_zero_card_odd_of_odd_even {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : circulantGen n t ∈ S) (hrS : circulantGen n r ∈ S) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet 0 S.card :=
  SimpleGraph.not_hasProperRegularSet_zero_card_mulCayley_zmod_of_odd_even h1 hsymm ht hr htS hrS

/-- If `mulCayley (S : Set (Multiplicative (ZMod n)))` is connected and all elements of `S` are
odd powers of `circulantGen n 1`, then it admits a `(0, S.card)`-regular set if and only if
`Even n`. -/
theorem hasRegularSet_zero_card_zmod_iff_even {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconn : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).Connected)
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = circulantGen n k) :
    (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet 0 S.card ↔
      Even n := by
  constructor
  · rintro ⟨C, hC⟩
    classical
    let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
    have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
    have hCfin : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
        0 S.card (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
    have hid := card_mul_eq_zmod h1 hsymm hCfin
    have hS0_or : S.card = 0 ∨ 0 < S.card := Nat.eq_zero_or_pos S.card
    rcases hS0_or with hS0 | hSpos
    · exfalso
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hC_ne : Cfin.Nonempty := (SimpleGraph.isProperRegularSet_iff_finset.mp hCfin).1
      have hC_nu : Cfin ≠ Finset.univ := (SimpleGraph.isProperRegularSet_iff_finset.mp hCfin).2.1
      obtain ⟨u, hu⟩ := hC_ne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (by simpa using hC_nu : Cfinᶜ ≠ ∅)
      have hne_uv : u ≠ v := fun huv ↦ by
        subst huv
        exact (Finset.mem_compl.mp hv) hu
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact hne_uv rfl
      | cons hadj _ =>
        rw [SimpleGraph.mulCayley_adj] at hadj
        rcases hadj.2 with hmem | hmem <;> simp [hSempty] at hmem
    · have hid'' : (S.card : ℤ) * (2 * (Cfin.card : ℤ) - n) = 0 := by
        have hmul : (Cfin.card : ℤ) * (2 * (S.card : ℤ)) = (S.card : ℤ) * (n : ℤ) := by
          simpa [two_mul] using hid
        linear_combination hmul
      have hSposZ : (S.card : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hSpos.ne'
      have hzero := (mul_eq_zero.mp hid'').resolve_left hSposZ
      exact ⟨Cfin.card, by omega⟩
  · intro hn_even
    have hn2 : 2 ≤ n := by
      rcases hn_even with ⟨m, rfl⟩
      have hpos : 0 < m + m := NeZero.pos (m + m)
      omega
    exact SimpleGraph.hasProperRegularSet_zero_card_mulCayley_zmod_of_odd hn2 hn_even hsymm hodd

private lemma isBipartiteWith_walk_parity {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (p : G.Walk u v) :
    u ∈ A ↔ (v ∈ A ↔ Even p.length) := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    have hxy : x ∈ A ↔ y ∉ A := by
      rcases hAB.mem_of_adj hadj with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · exact ⟨fun _ hyA ↦ Set.disjoint_left.mp hAB.disjoint hyA hyB, fun _ ↦ hxA⟩
      · exact ⟨fun hxA ↦ absurd hxA (Set.disjoint_right.mp hAB.disjoint hxB),
          fun hyNA ↦ absurd hyA hyNA⟩
    have hpar : Even (SimpleGraph.Walk.cons hadj q).length ↔ ¬ Even q.length := by
      simp [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    rw [hxy, ih, hpar]
    tauto

/-- In a connected `d`-regular locally finite graph with `1 ≤ d`, a `(0, d)`-regular set exists if
and only if the graph is bipartite, and for any bipartition `(X, Y)` the `(0, d)`-regular sets are
precisely `X` and `Y`. -/
theorem hasProperRegularSet_zero_self_iff_isBipartite_and_parts {V : Type*} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    (G.HasProperRegularSet 0 d ↔ G.IsBipartite) ∧
      ∀ {X Y : Set V}, G.IsBipartiteWith X Y →
        ∀ C : Set V, G.IsProperRegularSet 0 d C ↔ C = X ∨ C = Y := by
  have hdpos : 0 < d := by omega
  refine ⟨hreg.hasProperRegularSet_zero_self_iff_isBipartite hdpos, fun {X Y} hXY C ↦ ?_⟩
  have hY_compl : Y = Xᶜ := by
    ext v
    constructor
    · exact fun hvY hvX ↦ Set.disjoint_left.mp hXY.disjoint hvX hvY
    · intro hvNX
      have hcard : 0 < (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
        exact hdpos
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      rcases hXY.mem_of_adj hadj with ⟨hvX, _⟩ | ⟨hvY, _⟩
      · exact absurd hvX hvNX
      · exact hvY
  rw [hreg.isProperRegularSet_zero_self_iff_isBipartiteWith hdpos C]
  constructor
  · intro hC
    obtain ⟨v₀⟩ := ‹Nonempty V›
    by_cases h0 : v₀ ∈ C ↔ v₀ ∈ X
    · left
      ext v
      obtain ⟨p⟩ := hconn v₀ v
      have hpC := isBipartiteWith_walk_parity hC p
      have hpX := isBipartiteWith_walk_parity hXY p
      tauto
    · right
      rw [hY_compl]
      ext v
      obtain ⟨p⟩ := hconn v₀ v
      have hpC := isBipartiteWith_walk_parity hC p
      have hpX := isBipartiteWith_walk_parity hXY p
      simp only [Set.mem_compl_iff]
      tauto
  · have hYX : G.IsBipartiteWith Y Yᶜ := by
      have hX_compl : X = Yᶜ := by rw [hY_compl, compl_compl]
      rw [← hX_compl]
      exact ⟨hXY.disjoint.symm, fun _ _ h ↦ (hXY.mem_of_adj h).symm⟩
    rintro (rfl | rfl)
    · rwa [← hY_compl]
    · exact hYX

/-- A connected cyclic Cayley graph `SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))`
with nonempty symmetric `S` not containing `1` is bipartite if and only if `n` is even and every
element of `S` is an odd power of `circulantGen n 1`. -/
theorem isBipartite_mulCayley_zmod_iff {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconn : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).Connected)
    (hS : S.Nonempty) :
    (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsBipartite ↔
      Even n ∧ ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = circulantGen n k := by
  classical
  have hreg : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsRegularOfDegree
      S.card := SimpleGraph.mulCayley_isRegularOfDegree h1 hsymm
  have hd : 0 < S.card := Finset.Nonempty.card_pos hS
  constructor
  · intro hbip
    have hregset : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet
        0 S.card := (hreg.hasProperRegularSet_zero_self_iff_isBipartite hd).mpr hbip
    obtain ⟨C, hC⟩ := hregset
    let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
    have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
    have hCfin : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
        0 S.card (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
    have hid := card_mul_eq_zmod h1 hsymm hCfin
    have hSposZ : (S.card : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    have hid'' : (S.card : ℤ) * (2 * (Cfin.card : ℤ) - n) = 0 := by
      have hmul : (Cfin.card : ℤ) * (2 * (S.card : ℤ)) = (S.card : ℤ) * (n : ℤ) := by
        simpa [two_mul] using hid
      linear_combination hmul
    have hzero := (mul_eq_zero.mp hid'').resolve_left hSposZ
    have hn_even : Even n := ⟨Cfin.card, by omega⟩
    have h2 : 2 ∣ n := even_iff_two_dvd.mp hn_even
    have hex_odd : ∃ t : ℤ, Odd t ∧ circulantGen n t ∈ S := by
      by_contra hno
      push Not at hno
      have hsub : ∀ s ∈ S, s ∈ circulantSubgroup n 2 := by
        intro s hs
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective s.toAdd
        have hs_eq : s = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
        rcases Int.even_or_odd a with ha_even | ha_odd
        · rw [hs_eq, mem_circulantSubgroup_iff_dvd h2]
          exact even_iff_two_dvd.mp ha_even
        · exact absurd (hs_eq ▸ hs) (hno a ha_odd)
      have hreach : ∀ {u v : Multiplicative (ZMod n)},
          (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).Reachable u v →
            u⁻¹ * v ∈ circulantSubgroup n 2 := by
        intro u v ⟨p⟩
        induction p with
        | nil =>
          rw [inv_mul_cancel]
          exact (circulantSubgroup n 2).one_mem
        | @cons a b c hadj _ ih =>
          have hab : a⁻¹ * b ∈ circulantSubgroup n 2 := by
            rw [SimpleGraph.mulCayley_adj_iff_mem_of_symm h1 hsymm] at hadj
            exact hsub _ hadj
          simpa [mul_assoc] using (circulantSubgroup n 2).mul_mem hab ih
      have h1_mem : circulantGen n 1 ∈ circulantSubgroup n 2 := by
        simpa using hreach (hconn 1 (circulantGen n 1))
      have hdvd : (2 : ℤ) ∣ 1 := (mem_circulantSubgroup_iff_dvd h2).mp h1_mem
      omega
    obtain ⟨t, ht_odd, htS⟩ := hex_odd
    refine ⟨hn_even, fun s hs ↦ ?_⟩
    obtain ⟨r, hr⟩ := ZMod.intCast_surjective s.toAdd
    have hs_eq : s = circulantGen n r := by rw [circulantGen_def, hr, ofAdd_toAdd]
    rcases Int.even_or_odd r with hr_even | hr_odd
    · exact absurd hbip (not_isBipartite_zmod_of_odd_even h1 hsymm ht_odd hr_even htS (hs_eq ▸ hs))
    · exact ⟨r, hr_odd, hs_eq⟩
  · rintro ⟨hn_even, hodd⟩
    exact (hreg.hasProperRegularSet_zero_self_iff_isBipartite hd).mp
      ((hasRegularSet_zero_card_zmod_iff_even h1 hsymm hconn hodd).mpr hn_even)

/-- A `4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` with `k % 2 = 1` and
`ℓ % 2 = 0` admits no `(0, 4)`-regular set. -/
theorem hasRegularSet_zero_four_of_odd_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 0) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 4 := by
  have hnbip : ¬ (circulantQuarticGraph n k ℓ).IsBipartite :=
    not_isBipartite_quartic_of_odd_even hreg (Or.inl ⟨Int.odd_iff.mpr hk, Int.even_iff.mpr hℓ⟩)
  exact hreg.not_hasProperRegularSet_zero_self_of_not_isBipartite hnbip

/-- A connected `4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` with `k % 2 = 1`
and `ℓ % 2 = 1` admits a `(0, 4)`-regular set if and only if `2 ∣ n`. -/
theorem hasRegularSet_zero_four_iff_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hconn : (circulantQuarticGraph n k ℓ).Connected)
    (hk : k % 2 = 1) (hℓ : ℓ % 2 = 1) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 4 ↔ 2 ∣ n := by
  obtain ⟨hcard, h1, hsymm⟩ := circulantQuarticFinset_props_of_reg hreg
  have hodd : ∀ s ∈ circulantQuarticFinset n k ℓ, ∃ m : ℤ, Odd m ∧ s = circulantGen n m := by
    intro s hs
    rw [mem_circulantQuarticFinset] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨k, Int.odd_iff.mpr hk, rfl⟩
    · exact ⟨-k, (Int.odd_iff.mpr hk).neg, rfl⟩
    · exact ⟨ℓ, Int.odd_iff.mpr hℓ, rfl⟩
    · exact ⟨-ℓ, (Int.odd_iff.mpr hℓ).neg, rfl⟩
  rw [circulantQuarticGraph_def, circulantQuarticSet_def] at hconn ⊢
  rw [← hcard, hasRegularSet_zero_card_zmod_iff_even h1 hsymm hconn hodd, even_iff_two_dvd]

/-- Concrete `(0, |S|)`-regular set witnesses with `C = ⟨x^2⟩` on `ZMod 6`, `ZMod 8`, `ZMod 10`,
and `ZMod 12`. -/
theorem ex_Cay_zero_card_witnesses :
    (SimpleGraph.mulCayley (({circulantGen 6 1, circulantGen 6 5, circulantGen 6 3} :
        Finset (Multiplicative (ZMod 6))) : Set (Multiplicative (ZMod 6)))).IsProperRegularSet 0 3
      (circulantSubgroup 6 2 : Set (Multiplicative (ZMod 6))) ∧
    (SimpleGraph.mulCayley (({circulantGen 8 1, circulantGen 8 7, circulantGen 8 5,
        circulantGen 8 3} : Finset (Multiplicative (ZMod 8))) :
        Set (Multiplicative (ZMod 8)))).IsProperRegularSet 0 4
      (circulantSubgroup 8 2 : Set (Multiplicative (ZMod 8))) ∧
    (SimpleGraph.mulCayley (({circulantGen 10 3, circulantGen 10 7, circulantGen 10 5,
        circulantGen 10 9, circulantGen 10 1} : Finset (Multiplicative (ZMod 10))) :
        Set (Multiplicative (ZMod 10)))).IsProperRegularSet 0 5
      (circulantSubgroup 10 2 : Set (Multiplicative (ZMod 10))) ∧
    (SimpleGraph.mulCayley (({circulantGen 12 1, circulantGen 12 11, circulantGen 12 3,
        circulantGen 12 9, circulantGen 12 5, circulantGen 12 7} :
        Finset (Multiplicative (ZMod 12))) : Set (Multiplicative (ZMod 12)))).IsProperRegularSet 0 6
      (circulantSubgroup 12 2 : Set (Multiplicative (ZMod 12))) := by
  have check_witness : ∀ {n : ℕ} [NeZero n] (S : Finset (Multiplicative (ZMod n))),
      2 ≤ n → Even n → S.card = n / 2 → (1 : Multiplicative (ZMod n)) ∉ S →
      (∀ s ∈ S, s⁻¹ ∈ S) → (∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = circulantGen n k) →
      (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet 0 (n / 2)
        (circulantSubgroup n 2 : Set (Multiplicative (ZMod n))) := by
    intro n _ S hn2 hn_even hcard h1 hsymm hodd
    classical
    have h2 : 2 ∣ n := even_iff_two_dvd.mp hn_even
    let Cfin : Finset (Multiplicative (ZMod n)) :=
      Finset.univ.filter (· ∈ circulantSubgroup n 2)
    have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
        (circulantSubgroup n 2 : Set (Multiplicative (ZMod n))) := by
      ext x; simp [Cfin]
    have hreg : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsRegularOfDegree
        S.card := SimpleGraph.mulCayley_isRegularOfDegree h1 hsymm
    rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
    refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (circulantSubgroup n 2).one_mem⟩⟩,
      fun huniv ↦ ?_, ?_, ?_⟩
    · have hmem : circulantGen n 1 ∈ Cfin := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_filter] at hmem
      have hdvd : (2 : ℤ) ∣ 1 := (mem_circulantSubgroup_iff_dvd h2).mp hmem.2
      omega
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
      have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
      have ha2 : (2 : ℤ) ∣ a := (mem_circulantSubgroup_iff_dvd h2).mp (hv_eq ▸ hv.2)
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mulCayley_adj_iff_mem_of_symm h1 hsymm, Finset.mem_coe, Finset.mem_filter]
        at hw
      obtain ⟨k, hk_odd, hks⟩ := hodd (v⁻¹ * w) hw.1
      have hw_eq : w = circulantGen n (a + k) := by
        have hmul : v * (v⁻¹ * w) = w := mul_inv_cancel_left v w
        rw [← hmul, hks, hv_eq, circulantGen_add]
      have hak2 : (2 : ℤ) ∣ a + k :=
        (mem_circulantSubgroup_iff_dvd h2).mp (hw_eq ▸ hw.2.2)
      have hk2 : (2 : ℤ) ∣ k := (dvd_add_right ha2).mp hak2
      exact (Int.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr hk2)
    · intro v hv
      rw [Finset.mem_filter, not_and] at hv
      have hv_not : v ∉ circulantSubgroup n 2 := hv (Finset.mem_univ _)
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective v.toAdd
      have hv_eq : v = circulantGen n a := by rw [circulantGen_def, ha, ofAdd_toAdd]
      have ha2 : ¬ (2 : ℤ) ∣ a := fun hd ↦
        hv_not (hv_eq ▸ (mem_circulantSubgroup_iff_dvd h2).mpr hd)
      have hsub : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).neighborFinset v ⊆
          Cfin := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset,
          SimpleGraph.mulCayley_adj_iff_mem_of_symm h1 hsymm, Finset.mem_coe] at hw
        obtain ⟨k, hk_odd, hks⟩ := hodd (v⁻¹ * w) hw
        have hw_eq : w = circulantGen n (a + k) := by
          have hmul : v * (v⁻¹ * w) = w := mul_inv_cancel_left v w
          rw [← hmul, hks, hv_eq, circulantGen_add]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hw_eq ▸ (mem_circulantSubgroup_iff_dvd h2).mpr ?_⟩
        have ha2' : a % 2 = 1 := by omega
        have hk2' : k % 2 = 1 := Int.odd_iff.mp hk_odd
        omega
      rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg v, hcard]
  refine ⟨check_witness _ (by decide) (by decide) (by decide) (by decide) ?_ ?_,
    check_witness _ (by decide) (by decide) (by decide) (by decide) ?_ ?_,
    check_witness _ (by decide) (by decide) (by decide) (by decide) ?_ ?_,
    check_witness _ (by decide) (by decide) (by decide) (by decide) ?_ ?_⟩
  · decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  · decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  · decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨11, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩

end ZeroCardRegularSets

/-! ### Section 5: `(1, 4)`-Regular Sets and Extremal Nonexistence -/

section ExtremalRegularSets

/-- A finite Cayley graph `SimpleGraph.mulCayley (S : Set G)` with `1 ∉ S = S⁻¹`, `3 ≤ S.card`,
and conjugation-closed `S` admits no `(1, S.card)`-regular set. -/
theorem not_hasRegularSet_one_card {G : Type*} [Group G] [Finite G] {S : Finset G}
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hcard : 3 ≤ S.card)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    ¬ (SimpleGraph.mulCayley (S : Set G)).HasProperRegularSet 1 S.card :=
  SimpleGraph.not_hasProperRegularSet_one_card_mulCayley h1 hsymm hcard hconj

/-- A `4`-regular circulant quartic graph admits no `(1, 4)`-regular set. -/
theorem not_hasRegularSet_one_four_quartic {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 4 := by
  obtain ⟨hcard, h1, hsymm⟩ := circulantQuarticFinset_props_of_reg hreg
  have hconj : ∀ g : Multiplicative (ZMod n), ∀ s ∈ circulantQuarticFinset n k ℓ,
      g * s * g⁻¹ ∈ circulantQuarticFinset n k ℓ := fun g s hs ↦ by
    simpa [mul_comm, mul_assoc] using hs
  rw [circulantQuarticGraph_def, circulantQuarticSet_def, ← hcard]
  exact not_hasRegularSet_one_card h1 hsymm (by omega) hconj

/-- By complement duality, a `4`-regular circulant quartic graph admits no `(0, 3)`-regular set.
-/
theorem not_hasRegularSet_zero_three_quartic {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 3 := by
  rw [hasRegularSet_nat_iff_compl hreg (by decide) (by decide)]
  exact not_hasRegularSet_one_four_quartic hreg

/-- Two finite subsets `A, B : Finset G` of a finite abelian group `G` agree if and only if every
character `χ : G →* ℂˣ` gives the same sum on `A` and `B`. -/
theorem finset_eq_iff_forall_monoidHom_sum_eq {G : Type*} [CommGroup G] [Finite G]
    (A B : Finset G) :
    (∀ χ : G →* ℂˣ, ∑ a ∈ A, (χ a : ℂ) = ∑ b ∈ B, (χ b : ℂ)) ↔ A = B :=
  ⟨Finset.eq_of_sum_monoidHom_eq, fun h _ ↦ by rw [h]⟩

/-- A connected Cayley graph `SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))` admits
no `(S.card, 0)`-regular set. -/
theorem not_hasRegularSet_card_zero_even {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (hconn : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).Connected) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet S.card 0 :=
  hconn.not_hasProperRegularSet_zero S.card

/-- A connected circulant quartic graph admits no `(4, 0)`-regular set. -/
theorem not_hasRegularSet_four_zero_quartic {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hconn : (circulantQuarticGraph n k ℓ).Connected) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 4 0 :=
  not_hasRegularSet_zero_right hconn

/-- A connected Cayley graph `SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))` admits
no `(S.card, 0)`-regular set (regardless of the parity of `S.card`). -/
theorem not_hasRegularSet_card_zero_odd {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (hconn : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).Connected) :
    ¬ (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet S.card 0 :=
  not_hasRegularSet_card_zero_even hconn

end ExtremalRegularSets

end Papers.arxiv_2609_09414
