module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01137.SingleShotDecoding

/-!
# Algebraic Helpers and Section V Code 1 Verification

This module provides shared `(ZMod 2)[X]` algebraic helper lemmas and formalizes the exact
algebraic verification of Section V **Code 1** (`N = 21 = 3 * 7`, `a(z) = b(z) = 1 + z^3 + z^9`,
`g(z) = 1 + z^3 + z^9`, quantum parameters `[[42, 18, d]]`, stabilizer redundancies
`rX = rZ = 9`, exact syndrome minimum distances `d_S^X = d_S^Z = 3`, one-round radii
`t_S^X = t_S^Z = 1`, exact Euclidean dual minimum distance `d((C_S^X)^⊥) = 4`, and the Section
IV-B single-shot vs. `3`-round majority-vote counterexample `code1_erratum4_counterexample`).
Section V Code 2 and the remaining source divergence counterexamples reside in
`Papers.arxiv_2601_01137.Counterexamples`.

## Main declarations

* Shared algebraic helpers: `Papers.arxiv_2601_01137.zmod2_gcd_eq_of_dvd`,
  `Papers.arxiv_2601_01137.zmod2_gcd_self_eq`,
  `Papers.arxiv_2601_01137.hammingNorm_polyToCodeword_sum_X_pow`,
  `Papers.arxiv_2601_01137.reverse_sum_X_pow`,
  `Papers.arxiv_2601_01137.three_le_hammingMinDist_cyclicCode_of_coprime_check_weight`.
* Section V Code 1: `Papers.arxiv_2601_01137.code1`, `Papers.arxiv_2601_01137.code1_def`,
  `Papers.arxiv_2601_01137.code1_params`, `Papers.arxiv_2601_01137.code1_g`,
  `Papers.arxiv_2601_01137.code1_dimension_and_redundancy`,
  `Papers.arxiv_2601_01137.code1_syndromeDistanceX`,
  `Papers.arxiv_2601_01137.code1_syndromeDistanceZ`,
  `Papers.arxiv_2601_01137.code1_dual_contains_weight_four`,
  `Papers.arxiv_2601_01137.code1_dual_hammingMinDist`,
  `Papers.arxiv_2601_01137.code1_erratum4_counterexample`.

## Source correspondence

* Section V (`Single-Shot_Decoding_from_Stabilizer_Redundancy_in_Bivariate_Bicycle_Codes5.tex`,
  lines 626–635) and Section IV-B (lines 541–545).
* Target preprint: `arXiv:2601.01137v1`.
-/

public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

/-! ### Helper Lemmas for `(ZMod 2)[X]` Divisibility, Weights, and Cyclic Distance Bounds -/

private lemma zmod2_poly_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Polynomial.Monic]
  rcases h : p.leadingCoeff with ⟨_ | _ | k, hk⟩
  · exact absurd (h.trans (Fin.ext rfl)) (Polynomial.leadingCoeff_ne_zero.mpr hp)
  · rfl
  · simp at hk

/-- If `d ≠ 0` divides both `f` and `h` in `(ZMod 2)[X]` and lies in the ideal `(f, h)`, then
`EuclideanDomain.gcd f h = d`. -/
theorem zmod2_gcd_eq_of_dvd {f h d : (ZMod 2)[X]} (hd0 : d ≠ 0)
    (hdf : d ∣ f) (hdh : d ∣ h)
    (hb : ∃ u v : (ZMod 2)[X], f * u + h * v = d) :
    EuclideanDomain.gcd f h = d := by
  have hdvd1 : d ∣ EuclideanDomain.gcd f h := EuclideanDomain.dvd_gcd hdf hdh
  obtain ⟨u, v, huv⟩ := hb
  have hdvd2 : EuclideanDomain.gcd f h ∣ d := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f h) u)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right f h) v)
  have hg0 : EuclideanDomain.gcd f h ≠ 0 := fun h0 ↦ hd0 (zero_dvd_iff.mp (h0 ▸ hdvd2))
  exact Polynomial.eq_of_monic_of_associated
    (zmod2_poly_monic_of_ne_zero hg0) (zmod2_poly_monic_of_ne_zero hd0)
    (associated_of_dvd_dvd hdvd2 hdvd1)

/-- Every nonzero polynomial `f : (ZMod 2)[X]` satisfies `EuclideanDomain.gcd f f = f`. -/
theorem zmod2_gcd_self_eq {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    EuclideanDomain.gcd f f = f :=
  zmod2_gcd_eq_of_dvd hf (dvd_refl f) (dvd_refl f) ⟨1, 0, by ring⟩

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases h : x with ⟨_ | _ | k, hk⟩
  · exact absurd (h.trans (Fin.ext rfl)) hx
  · rfl
  · simp at hk

private lemma zmod2_poly_two : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

private lemma coeff_sum_X_pow {S : Finset ℕ} {n : ℕ} :
    (∑ k ∈ S, (X : (ZMod 2)[X]) ^ k).coeff n = if n ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_X_pow, ih]
    by_cases hna : n = a
    · subst hna; simp [ha]
    · simp [hna]

/-- The Hamming weight of `polyToCodeword N (∑ k ∈ S, X ^ k)` over `ZMod 2` equals `S.card`
whenever every exponent in `S` is strictly less than `N`. -/
theorem hammingNorm_polyToCodeword_sum_X_pow {N : ℕ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, k < N) :
    hammingNorm (polyToCodeword N (∑ k ∈ S, (X : (ZMod 2)[X]) ^ k)) = S.card := by
  rw [hammingNorm]
  refine Finset.card_bij (fun (i : Fin N) _ ↦ (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyToCodeword_apply,
      coeff_sum_X_pow] at hi
    by_contra hnot
    simp [hnot] at hi
  · intro i _ j _ hij; exact Fin.ext hij
  · intro k hk
    refine ⟨⟨k, hS k hk⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyToCodeword_apply, coeff_sum_X_pow]
    simp [hk]

/-- Reversing a sum of distinct monomials `∑ k ∈ S, X ^ k` of degree `d` maps each exponent
`k` to `d - k`. -/
theorem reverse_sum_X_pow {S : Finset ℕ} {d : ℕ}
    (hdeg : (∑ k ∈ S, (X : (ZMod 2)[X]) ^ k).natDegree = d)
    (hS : ∀ k ∈ S, k ≤ d) :
    (∑ k ∈ S, (X : (ZMod 2)[X]) ^ k).reverse =
      ∑ k ∈ S.image (fun k ↦ d - k), (X : (ZMod 2)[X]) ^ k := by
  ext n
  rw [Polynomial.coeff_reverse, hdeg, coeff_sum_X_pow, coeff_sum_X_pow]
  by_cases hn : n ≤ d
  · rw [revAt_le hn]
    have hiff : d - n ∈ S ↔ n ∈ S.image (fun k ↦ d - k) := by
      simp only [Finset.mem_image]
      constructor
      · intro h; exact ⟨d - n, h, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        have hkd := hS k hk
        have heq : d - (d - k) = k := by omega
        rwa [heq]
    by_cases hmem : d - n ∈ S
    · simp [hmem, hiff.mp hmem]
    · simp [hmem, mt hiff.mpr hmem]
  · have hrev_eq : revAt d n = n := revAt_eq_self_of_lt (by omega)
    have h1 : revAt d n ∉ S := fun h ↦ by
      have := hS _ h
      omega
    have h2 : n ∉ S.image (fun k ↦ d - k) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k hk hEq
      have := hS k hk
      omega
    simp [h1, h2]

private lemma polyCirculantMatrix_entry {N : ℕ} [NeZero N] (f : (ZMod 2)[X]) (i j : Fin N) :
    polyCirculantMatrix N f i j =
      polyCirculantVec N f ((ZMod.finEquiv N).toEquiv i - (ZMod.finEquiv N).toEquiv j) := by
  rw [polyCirculantMatrix_def]
  simp

private lemma val_finEquiv_eq {N : ℕ} [NeZero N] (i : Fin N) :
    ((ZMod.finEquiv N).toEquiv i : ZMod N).val = (i : ℕ) := by
  rcases N with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · rfl

/-- If `g * h = X ^ N - 1` over `ZMod 2` with `deg g, deg h < N` and the Hamming weight of
`polyToCodeword N h` is coprime to `N`, then `cyclicCodeOfGenPoly N g` has minimum Hamming
distance at least `3`. -/
theorem three_le_hammingMinDist_cyclicCode_of_coprime_check_weight {N : ℕ} [NeZero N]
    {g h : (ZMod 2)[X]} (hmul : g * h = X ^ N - 1) (hg_deg : g.natDegree < N)
    (hh_deg : h.natDegree < N) (hcop : Nat.Coprime (hammingNorm (polyToCodeword N h)) N) :
    3 ≤ (cyclicCodeOfGenPoly N g : Set (Fin N → ZMod 2)).hammingMinDist := by
  have hN0 : (X ^ N : (ZMod 2)[X]).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow]; simp [(NeZero.ne N).symm]
  have h0_eq : (g * h).coeff 0 = 1 := by
    rw [hmul, Polynomial.coeff_sub, hN0, Polynomial.coeff_one]
    decide
  rw [Polynomial.mul_coeff_zero] at h0_eq
  have hg0 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ by simp [h0] at h0_eq
  have hh0 : h.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ by simp [h0] at h0_eq
  let w : Fin N → ZMod 2 := polyToCodeword N g
  have hw_mem : w ∈ cyclicCodeOfGenPoly N g := by
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hg_deg]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hc := congrFun h0 ⟨0, NeZero.pos N⟩
    simp [w, polyToCodeword_apply, hg0] at hc
  have hne_bot : (cyclicCodeOfGenPoly N g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw_ne ((Submodule.mem_bot (R := ZMod 2)).mp (by
      change w ∈ (⊥ : LinearCode (ZMod 2) (Fin N)).toAddSubgroup
      rw [Submodule.bot_toAddSubgroup, ← hbot]
      exact hw_mem))
  refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun v hv hv0 ↦ ?_
  have hv_mem : v ∈ cyclicCodeOfGenPoly N g := hv
  have hv_dvd : g ∣ codewordToPoly v := mem_cyclicCodeOfGenPoly.mp hv_mem
  have hMv : polyCirculantMatrix N h *ᵥ v = 0 := by
    apply codewordToPoly_injective
    rw [codewordToPoly_polyCirculantMatrix_mulVec, map_zero]
    obtain ⟨q, hq⟩ := hv_dvd
    have hdvd : (X ^ N - 1 : (ZMod 2)[X]) ∣ h * codewordToPoly v := by
      refine ⟨q, ?_⟩
      calc
        h * codewordToPoly v = (g * h) * q := by rw [hq]; ring
        _ = (X ^ N - 1) * q := by rw [hmul]
    exact EuclideanDomain.mod_eq_zero.mpr hdvd
  let e : Fin N ≃ ZMod N := (ZMod.finEquiv N).toEquiv
  let f : ZMod N → ZMod 2 := polyCirculantVec N h
  have hh_mod : h % (X ^ N - 1) = h := mod_X_pow_sub_one_eq_of_natDegree_lt hh_deg
  have hf_apply : ∀ i : Fin N, f (e i) = polyToCodeword N h i := fun i ↦ by
    rw [show f (e i) = polyCirculantVec N h (e i) from rfl, polyCirculantVec_def, hh_mod,
      val_finEquiv_eq, polyToCodeword_apply]
  have hf0 : f 0 = 1 := by
    rw [show f 0 = polyCirculantVec N h 0 from rfl, polyCirculantVec_def, hh_mod, ZMod.val_zero,
      hh0]
  have hwt_pos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  by_contra hlt3
  have h12 : hammingNorm v = 1 ∨ hammingNorm v = 2 := by omega
  rcases h12 with h1 | h2
  · rw [hammingNorm, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    have hmem_i : i ∈ Finset.univ.filter fun k : Fin N ↦ v k ≠ 0 := by rw [hi]; simp
    have hvi : v i = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmem_i).2
    have hv_eq : v = Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hvi]
      · simp only [Pi.single_eq_of_ne hji]
        by_contra hjne
        have hmem : j ∈ Finset.univ.filter fun k : Fin N ↦ v k ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
        rw [hi, Finset.mem_singleton] at hmem
        exact hji hmem
    have hi0 := congrFun hMv i
    rw [hv_eq, Matrix.mulVec_single, Pi.smul_apply, MulOpposite.op_one, one_smul,
      Matrix.col_apply, polyCirculantMatrix_entry, sub_self] at hi0
    exact one_ne_zero (hf0.symm.trans hi0)
  · rw [hammingNorm, Finset.card_eq_two] at h2
    obtain ⟨i, j, hij, hij_eq⟩ := h2
    have hmem_i : i ∈ Finset.univ.filter fun k : Fin N ↦ v k ≠ 0 := by rw [hij_eq]; simp
    have hmem_j : j ∈ Finset.univ.filter fun k : Fin N ↦ v k ≠ 0 := by rw [hij_eq]; simp
    have hvi : v i = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmem_i).2
    have hvj : v j = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmem_j).2
    have hv_eq : v = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [hvi, Pi.single_eq_of_ne hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hvj, Pi.single_eq_of_ne hij.symm]
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]
          by_contra hkne
          have hmem : k ∈ Finset.univ.filter fun m : Fin N ↦ v m ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
          rw [hij_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.elim hki hkj
    let d : ZMod N := e i - e j
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (e.injective h)
    have hf_shift : ∀ x : ZMod N, f x = f (x + d) := by
      intro x
      have hx0 := congrFun hMv (e.symm (x + e i))
      rw [hv_eq, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single, Matrix.mulVec_single,
        Pi.smul_apply, Pi.smul_apply, MulOpposite.op_one, one_smul, one_smul, Matrix.col_apply,
        Matrix.col_apply, polyCirculantMatrix_entry, polyCirculantMatrix_entry,
        Equiv.apply_symm_apply] at hx0
      have h1 : x + e i - e i = x := by ring
      have h2 : x + e i - e j = x + d := by dsimp only [d]; ring
      rw [h1, h2] at hx0
      exact CharTwo.add_eq_zero.mp hx0
    let S : Finset (ZMod N) := Finset.univ.filter fun x : ZMod N ↦ f x ≠ 0
    have hS_card : S.card = hammingNorm (polyToCodeword N h) := by
      rw [hammingNorm]
      refine Finset.card_bij (fun (x : ZMod N) _ ↦ e.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [← hf_apply, Equiv.apply_symm_apply]
      · intro x₁ _ x₂ _ hEq; exact e.symm.injective hEq
      · intro b hb
        refine ⟨e b, ?_, e.symm_apply_apply b⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [hf_apply]
    have hsum_eq : ∑ x ∈ S, x = ∑ x ∈ S, (x + d) := by
      refine (Finset.sum_equiv (Equiv.addRight d) ?_ ?_).symm
      · intro x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight,
          ← hf_shift x]
      · intro x _; rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_eq
    have hmul0 : (S.card : ZMod N) * d = 0 := by
      have := congrArg (fun z : ZMod N ↦ z - ∑ x ∈ S, x) hsum_eq.symm
      simpa using this
    rw [hS_card] at hmul0
    have hunit : IsUnit (hammingNorm (polyToCodeword N h) : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ N).mpr hcop
    exact hd_ne (hunit.mul_right_eq_zero.mp hmul0)

private lemma even_hammingNorm_of_eval_one_eq_zero {N : ℕ} {v : Fin N → ZMod 2}
    (h : (codewordToPoly v).eval 1 = 0) : Even (hammingNorm v) := by
  have heval : (codewordToPoly v).eval 1 = ∑ i : Fin N, v i := by
    rw [codewordToPoly_def]
    change Polynomial.evalRingHom (1 : ZMod 2) (∑ i : Fin N, Polynomial.monomial (i : ℕ) (v i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hsum : (∑ i : Fin N, v i) = (hammingNorm v : ZMod 2) := by
    rw [hammingNorm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ v i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ ¬ v i ≠ 0, v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    have h1 : ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ v i ≠ 0, v i =
        ((Finset.univ.filter fun i : Fin N ↦ v i ≠ 0).card : ZMod 2) := by
      trans ∑ _i ∈ Finset.univ.filter fun i : Fin N ↦ v i ≠ 0, (1 : ZMod 2)
      · exact Finset.sum_congr rfl fun i hi ↦
          zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2
      · simp
    rw [h0, add_zero, h1]
  rw [heval, hsum] at h
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (hammingNorm v) 2).mp h)

/-! ### Section V Code 1 (`N = 21 = 3 * 7`, `[[42, 18, d]]`) -/

/-- Section V Code 1 (`N = 21 = 3 * 7`): coprime BB code generated by
`a(z) = b(z) = 1 + z^3 + z^9`. -/
noncomputable def code1 : CoprimeBBCode 3 7 where
  hℓ := by decide
  hm := by decide
  hcop := by decide
  a := 1 + X ^ 3 + X ^ 9
  b := 1 + X ^ 3 + X ^ 9

/-- Defining equation for `code1`. -/
theorem code1_def :
    code1 = { hℓ := by decide
              hm := by decide
              hcop := by decide
              a := 1 + X ^ 3 + X ^ 9
              b := 1 + X ^ 3 + X ^ 9 } := by
  rfl

/-- Block size `N = 21` and physical qubit length `n = 42` for Code 1. -/
theorem code1_params : code1.N = 21 ∧ code1.length = 42 :=
  ⟨by rfl, by rfl⟩

private lemma code1_mul_eq :
    (1 + X ^ 3 + X ^ 9 : (ZMod 2)[X]) * (1 + X ^ 3 + X ^ 6 + X ^ 12) = X ^ 21 - 1 := by
  apply sub_eq_zero.mp
  ring_nf
  simp [zmod2_poly_two]

/-- Exact generator polynomial `g(z) = 1 + z^3 + z^9` of Code 1. -/
theorem code1_g : code1.g = 1 + X ^ 3 + X ^ 9 := by
  rw [CoprimeBBCode.g_def, CoprimeBBCode.N_def, code1_def]
  dsimp only
  have hg1_ne : (1 + X ^ 3 + X ^ 9 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h0
    simp at hcoeff
  rw [zmod2_gcd_self_eq hg1_ne]
  exact zmod2_gcd_eq_of_dvd hg1_ne (dvd_refl _) ⟨1 + X ^ 3 + X ^ 6 + X ^ 12, code1_mul_eq.symm⟩
    ⟨1, 0, by ring⟩

/-- Code 1 has `deg g(z) = 9`, logical dimension `k = 18`, and redundancies `rX = rZ = 9`. -/
theorem code1_dimension_and_redundancy :
    code1.g.natDegree = 9 ∧
      code1.toCSSCode.logicalDim = 18 ∧
      redundancyX code1.toCSSCode = 9 ∧
      redundancyZ code1.toCSSCode = 9 := by
  have hdeg : code1.g.natDegree = 9 := by
    rw [code1_g]
    compute_degree!
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [code1.logicalDim_eq, hdeg]
  · rw [code1.redundancyX_eq, hdeg]
  · rw [code1.redundancyZ_eq, hdeg]

private lemma code1_cyclic_minDist_three :
    (cyclicCodeOfGenPoly 21 (1 + X ^ 3 + X ^ 9 : (ZMod 2)[X]) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 3 := by
  set g₁ : (ZMod 2)[X] := 1 + X ^ 3 + X ^ 9
  set h₁ : (ZMod 2)[X] := 1 + X ^ 3 + X ^ 6 + X ^ 12
  have hg₁_deg : g₁.natDegree < 21 := by dsimp only [g₁]; compute_degree!
  have hh₁_deg : h₁.natDegree < 21 := by dsimp only [h₁]; compute_degree!
  let w : Fin 21 → ZMod 2 := polyToCodeword 21 g₁
  have hw_mem : w ∈ cyclicCodeOfGenPoly 21 g₁ := by
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hg₁_deg]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hc := congrFun h0 0
    simp [w, polyToCodeword_apply, g₁] at hc
  have hg₁_sum : g₁ = ∑ k ∈ ({0, 3, 9} : Finset ℕ), (X : (ZMod 2)[X]) ^ k := by
    simp [g₁]; ring
  have hw_norm : hammingNorm w = 3 := by
    rw [show w = polyToCodeword 21 (∑ k ∈ ({0, 3, 9} : Finset ℕ), (X : (ZMod 2)[X]) ^ k) from
      by rw [← hg₁_sum], hammingNorm_polyToCodeword_sum_X_pow (by decide)]
    decide
  have hle3 : (cyclicCodeOfGenPoly 21 g₁ : Set (Fin 21 → ZMod 2)).hammingMinDist ≤ 3 :=
    hw_norm ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw_ne
  have hh₁_sum : h₁ = ∑ k ∈ ({0, 3, 6, 12} : Finset ℕ), (X : (ZMod 2)[X]) ^ k := by
    simp [h₁]; ring
  have hh₁_norm : hammingNorm (polyToCodeword 21 h₁) = 4 := by
    rw [hh₁_sum, hammingNorm_polyToCodeword_sum_X_pow (by decide)]
    decide
  have hge3 : 3 ≤ (cyclicCodeOfGenPoly 21 g₁ : Set (Fin 21 → ZMod 2)).hammingMinDist :=
    three_le_hammingMinDist_cyclicCode_of_coprime_check_weight code1_mul_eq hg₁_deg hh₁_deg
      (by rw [hh₁_norm]; decide)
  exact le_antisymm hle3 hge3

/-- For Code 1, `g(z) = 1 + z^3 + z^9` is a weight-`3` codeword in `C_S^X`, and no nonzero
codeword of `C_S^X` has weight `1` or `2`; hence `d_S^X = 3` and `t_S^X = 1`. -/
theorem code1_syndromeDistanceX {rX : ℕ}
    {RX : Matrix (Fin rX) (Fin code1.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis code1.toCSSCode.hX RX) :
    syndromeDistanceX code1.toCSSCode RX = 3 ∧
      oneRoundRadiusX code1.toCSSCode RX = 1 := by
  have hd : syndromeDistanceX code1.toCSSCode RX = 3 := by
    rw [syndromeDistanceX_def, (code1.syndromeCodeX_eq_cyclicCode hRX).1]
    change (cyclicCodeOfGenPoly 21 code1.g : Set (Fin 21 → ZMod 2)).hammingMinDist = 3
    rw [code1_g]
    exact code1_cyclic_minDist_three
  exact ⟨hd, by rw [oneRoundRadiusX_def, hd]⟩

/-- For Code 1, `d_S^Z = 3` and `t_S^Z = 1`. -/
theorem code1_syndromeDistanceZ {rZ : ℕ}
    {RZ : Matrix (Fin rZ) (Fin code1.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis code1.toCSSCode.hZ RZ) :
    syndromeDistanceZ code1.toCSSCode RZ = 3 ∧
      oneRoundRadiusZ code1.toCSSCode RZ = 1 := by
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis code1.toCSSCode.hX
  rw [code1.syndromeDistanceZ_eq_syndromeDistanceX hRX hRZ,
    code1.oneRoundRadiusZ_eq_oneRoundRadiusX hRX hRZ]
  exact code1_syndromeDistanceX hRX

private lemma code1_checkPoly_reverse_eq :
    code1.checkPoly.reverse = 1 + X ^ 6 + X ^ 9 + X ^ 12 := by
  have hcheck : code1.checkPoly = 1 + X ^ 3 + X ^ 6 + X ^ 12 := by
    have hmul : code1.g * (1 + X ^ 3 + X ^ 6 + X ^ 12) = X ^ 21 - 1 := by
      rw [code1_g]; exact code1_mul_eq
    exact mul_left_cancel₀ code1.g_ne_zero (code1.g_mul_checkPoly.trans hmul.symm)
  have hsum : (1 + X ^ 3 + X ^ 6 + X ^ 12 : (ZMod 2)[X]) =
      ∑ k ∈ ({0, 3, 6, 12} : Finset ℕ), (X : (ZMod 2)[X]) ^ k := by
    simp; ring
  have hdeg : (∑ k ∈ ({0, 3, 6, 12} : Finset ℕ), (X : (ZMod 2)[X]) ^ k).natDegree = 12 := by
    rw [← hsum]; compute_degree!
  rw [hcheck, hsum, reverse_sum_X_pow hdeg (by decide)]
  have himg : ({0, 3, 6, 12} : Finset ℕ).image (fun k ↦ 12 - k) = {0, 6, 9, 12} := by decide
  rw [himg]
  simp; ring

/-- The Euclidean dual `(C_S^X)^⊥ = cyclicCodeOfGenPoly 21 code1.checkPoly.reverse` of Code 1's
syndrome code contains the weight-`4` codeword `1 + z^6 + z^9 + z^12`. -/
theorem code1_dual_contains_weight_four :
    ∃ u ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g),
      u ≠ 0 ∧ hammingNorm u = 4 := by
  let h₁rev : (ZMod 2)[X] := 1 + X ^ 6 + X ^ 9 + X ^ 12
  have hh₁_deg : h₁rev.natDegree < 21 := by dsimp only [h₁rev]; compute_degree!
  let u : Fin 21 → ZMod 2 := polyToCodeword 21 h₁rev
  have hu_mem : u ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g) := by
    rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd (n := 21) code1.g_dvd_X_pow_sub_one]
    change u ∈ cyclicCodeOfGenPoly 21 code1.checkPoly.reverse
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hh₁_deg,
      code1_checkPoly_reverse_eq]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hc := congrFun h0 0
    simp [u, polyToCodeword_apply, h₁rev] at hc
  have hsum : h₁rev = ∑ k ∈ ({0, 6, 9, 12} : Finset ℕ), (X : (ZMod 2)[X]) ^ k := by
    simp [h₁rev]; ring
  have hu_norm : hammingNorm u = 4 := by
    rw [show u = polyToCodeword 21 (∑ k ∈ ({0, 6, 9, 12} : Finset ℕ), (X : (ZMod 2)[X]) ^ k) from
      by rw [← hsum], hammingNorm_polyToCodeword_sum_X_pow (by decide)]
    decide
  exact ⟨u, hu_mem, hu_ne, hu_norm⟩

/-- Exact minimum Hamming distance of Code 1's Euclidean dual syndrome code:
`d((C_S^X)^⊥) = 4`. -/
theorem code1_dual_hammingMinDist :
    (Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 4 := by
  obtain ⟨u, hu_mem, hu_ne, hu_norm⟩ := code1_dual_contains_weight_four
  have hle4 :
      (Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g) :
        Set (Fin 21 → ZMod 2)).hammingMinDist ≤ 4 :=
    hu_norm ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hu_mem hu_ne
  have hdual_eq : Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g) =
      cyclicCodeOfGenPoly 21 (1 + X ^ 6 + X ^ 9 + X ^ 12) := by
    rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd (n := 21) code1.g_dvd_X_pow_sub_one]
    change cyclicCodeOfGenPoly 21 code1.checkPoly.reverse = _
    rw [code1_checkPoly_reverse_eq]
  have hfac : (1 + X ^ 6 + X ^ 9 + X ^ 12 : (ZMod 2)[X]) =
      (1 + X ^ 3) * (1 + X ^ 3 + X ^ 9) := by
    apply sub_eq_zero.mp
    ring_nf
    simp [zmod2_poly_two]
  have hne_bot :
      (Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g)).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hu_ne ((Submodule.mem_bot (R := ZMod 2)).mp (by
      change u ∈ (⊥ : LinearCode (ZMod 2) (Fin 21)).toAddSubgroup
      rw [Submodule.bot_toAddSubgroup, ← hbot]
      exact hu_mem))
  have hge4 :
      4 ≤ (Submodule.euclideanDual (cyclicCodeOfGenPoly 21 code1.g) :
        Set (Fin 21 → ZMod 2)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun v hv hv0 ↦ ?_
    have hv_cyc : v ∈ cyclicCodeOfGenPoly 21 (1 + X ^ 6 + X ^ 9 + X ^ 12) := hdual_eq ▸ hv
    rw [mem_cyclicCodeOfGenPoly, hfac] at hv_cyc
    have hv_g : v ∈ cyclicCodeOfGenPoly 21 (1 + X ^ 3 + X ^ 9 : (ZMod 2)[X]) := by
      rw [mem_cyclicCodeOfGenPoly]
      exact dvd_trans (dvd_mul_left _ _) hv_cyc
    have hge3 : 3 ≤ hammingNorm v := by
      rw [← code1_cyclic_minDist_three]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv_g hv0
    have heval0 : (codewordToPoly v).eval 1 = 0 := by
      obtain ⟨q, hq⟩ := dvd_trans (dvd_mul_right (1 + X ^ 3) _) hv_cyc
      rw [hq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, CharTwo.add_self_eq_zero, zero_mul]
    obtain ⟨k, hk⟩ := even_hammingNorm_of_eval_one_eq_zero heval0
    omega
  exact le_antisymm hle4 hge4

/-- **Section IV-B source divergence counterexample on Code 1**: since Code 1 has `d_S^X = 3`
and `t_S^X = 1`, there exists a weight-`2` syndrome error `ν` whose round-`0` embedding into
`R = 3` rounds is corrected by per-check `temporalMajorityVote`, yet every radius-`t_S^X`
one-round syndrome decoder misdecodes `0 + ν`. -/
theorem code1_erratum4_counterexample {rX : ℕ}
    {RX : Matrix (Fin rX) (Fin code1.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis code1.toCSSCode.hX RX) :
    ∃ ν : Fin code1.N → ZMod 2, hammingNorm ν = 2 ∧
      (∀ i, hammingNorm (fun r : Fin 3 ↦ if r.val = 0 then ν i else 0) ≤
        temporalRepetitionRadius 3) ∧
      temporalMajorityVote (fun i (r : Fin 3) ↦
        (0 : Fin code1.N → ZMod 2) i + (if r.val = 0 then ν i else 0)) = 0 ∧
      ∀ decSyn : (Fin code1.N → ZMod 2) → (Fin code1.N → ZMod 2),
        IsBoundedDistanceDecoder (syndromeCodeX code1.toCSSCode RX)
          (oneRoundRadiusX code1.toCSSCode RX) decSyn → decSyn (0 + ν) ≠ 0 := by
  have hrad : oneRoundRadiusX code1.toCSSCode RX = 1 := (code1_syndromeDistanceX hRX).2
  rw [hrad]
  set g₁ : (ZMod 2)[X] := 1 + X ^ 3 + X ^ 9
  have hg₁_deg : g₁.natDegree < 21 := by dsimp only [g₁]; compute_degree!
  let c : Fin code1.N → ZMod 2 := polyToCodeword 21 g₁
  have hc_mem : c ∈ syndromeCodeX code1.toCSSCode RX := by
    rw [(code1.syndromeCodeX_eq_cyclicCode hRX).1]
    change polyToCodeword 21 g₁ ∈ cyclicCodeOfGenPoly 21 code1.g
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hg₁_deg, code1_g]
  have hg₁_sum : g₁ = ∑ k ∈ ({0, 3, 9} : Finset ℕ), (X : (ZMod 2)[X]) ^ k := by
    simp [g₁]; ring
  have hc_wt : hammingNorm c = 3 := by
    change hammingNorm (polyToCodeword 21 g₁) = 3
    rw [hg₁_sum, hammingNorm_polyToCodeword_sum_X_pow (by decide)]
    decide
  exact not_oneRound_dominates_perCheck_of_weight_three (syndromeCodeX code1.toCSSCode RX)
    hc_mem hc_wt

end Papers.arxiv_2601_01137
