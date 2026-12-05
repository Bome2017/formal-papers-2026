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
# `(1, 3)`- and `(3, 1)`-Regular Sets in Circulant Quartic Graphs

This module formalizes Cases 11 and 15 of `\label{thm:main}` and the `(1, 3)`- and `(3, 1)`-
regular set results of Section `\label{sec:remaining}` (Section 6, including Subsection 6.2) of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`), giving the
universal quotient-eigenvalue formula for circulant quartic graphs, auxiliary modulo-`4` coset
uniformity and divisibility by `8` in the obstructed cases, nonexistence when both jumps are odd,
and the complete characterizations of `(1, 3)`- and `(3, 1)`-regular sets.

## Main declarations

* **Quotient eigenvalue bridge and prime-power divisibility** (supporting `\label{lem:engine}` and
  `\label{lem:obstruction}` in `\label{sec:remaining}`):
  * `Papers.arxiv_2609_09414.aeval_cosetShiftCoeff_quartic`
  * `Papers.arxiv_2609_09414.cosetCount_quartic_eq_const_of_forall_eig_ne_zero`
  * `Papers.arxiv_2609_09414.dvd_prime_pow_succ_of_eig_ne_zero`
* **Auxiliary modulo-`4` coset uniformity**:
  * `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_four_dvd`
  * `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_odd`
  * `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_mod_four_two`
* **Auxiliary divisibility by `8`**:
  * `Papers.arxiv_2609_09414.eight_dvd_of_hasRegularSet_one_three_odd_odd`
  * `Papers.arxiv_2609_09414.eight_dvd_of_hasRegularSet_one_three_odd_four_dvd`
  * `Papers.arxiv_2609_09414.eight_dvd_of_hasRegularSet_three_one_odd_odd`
  * `Papers.arxiv_2609_09414.eight_dvd_of_hasRegularSet_three_one_odd_mod_four_two`
* **Odd-odd nonexistence (`\label{thm:main}` Cases 11(iii), 15(iii) in `\label{sec:remaining}`) and
  odd residue dichotomy**:
  * `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_of_odd_odd`
  * `Papers.arxiv_2609_09414.not_hasRegularSet_three_one_of_odd_odd`
  * `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_and_three_one_of_odd_odd`
  * `Papers.arxiv_2609_09414.odd_mod_four_eq_one_or_three`
* **Complete characterizations of `(1, 3)`- and `(3, 1)`-regular sets (`\label{thm:main}` Cases 11
  and 15 in `\label{sec:remaining}`)**:
  * `Papers.arxiv_2609_09414.isRegularSet_one_three_of_odd_mod_four_two`,
    `Papers.arxiv_2609_09414.hasRegularSet_one_three_iff_four_dvd`,
    `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_of_odd_four_dvd`
  * `Papers.arxiv_2609_09414.isRegularSet_three_one_of_odd_four_dvd`,
    `Papers.arxiv_2609_09414.hasRegularSet_three_one_iff_four_dvd`,
    `Papers.arxiv_2609_09414.not_hasRegularSet_three_one_of_odd_mod_four_two`

## Source correspondence

Formalizes Cases 11 and 15 of `\label{thm:main}` and the `(1, 3)`- and `(3, 1)`-regular set
material in Section `\label{sec:remaining}` (Section 6, Subsection 6.2, and rows `(1, 3)` and
`(3, 1)` of `\label{lem:constructions}`) of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`), using the
prime-`2` root-sum nonvanishing lemmas in `Papers.arxiv_2609_09414.CyclotomicLemmas`
(supporting `\label{prop:p2}`), together with auxiliary modulo-`4` coset uniformity and
divisibility-by-`8` steps. Redundant connectedness and positivity assumptions are omitted where
`4`-regularity suffices.

* `\label{thm:main}` Case 11 (`(1, 3)`-regular sets) in `\label{sec:remaining}`:
  `Papers.arxiv_2609_09414.isRegularSet_one_three_of_odd_mod_four_two` (witness from
  `\label{lem:constructions}`), `Papers.arxiv_2609_09414.hasRegularSet_one_three_iff_four_dvd`
  (part (i)), `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_of_odd_four_dvd` (part (ii)),
  and `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_of_odd_odd` (part (iii)).
* `\label{thm:main}` Case 15 (`(3, 1)`-regular sets) in `\label{sec:remaining}`:
  `Papers.arxiv_2609_09414.isRegularSet_three_one_of_odd_four_dvd` (witness from
  `\label{lem:constructions}`), `Papers.arxiv_2609_09414.hasRegularSet_three_one_iff_four_dvd`
  (part (i)), `Papers.arxiv_2609_09414.not_hasRegularSet_three_one_of_odd_mod_four_two`
  (part (ii)), and `Papers.arxiv_2609_09414.not_hasRegularSet_three_one_of_odd_odd` (part (iii)),
  combined in `Papers.arxiv_2609_09414.not_hasRegularSet_one_three_and_three_one_of_odd_odd`.
* Quotient eigenvalue bridge and auxiliary `4`- and `8`-divisibility APIs (supporting
  `\label{lem:engine}`, and `\label{sec:remaining}`):
  `Papers.arxiv_2609_09414.aeval_cosetShiftCoeff_quartic`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_eq_const_of_forall_eig_ne_zero`,
  `Papers.arxiv_2609_09414.dvd_prime_pow_succ_of_eig_ne_zero`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_four_dvd`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_odd`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_four_odd_mod_four_two`, and the
  `eight_dvd_of_hasRegularSet_*` lemmas.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix

/-! ### 1. Universal Quartic Quotient Eigenvalue Bridge -/

section EigenvalueBridge

private lemma circulantQuarticGraph_isRegularOfDegree_symm {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    (circulantQuarticGraph n ℓ k).IsRegularOfDegree 4 := by
  rw [circulantQuarticGraph_isRegularOfDegree_iff] at hreg ⊢
  have hset : circulantQuarticFinset n ℓ k = circulantQuarticFinset n k ℓ := by
    ext g; simp only [mem_circulantQuarticFinset]; tauto
  rwa [hset]

private lemma circulantQuarticFinset_eq_image_fin4 {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let g : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
    Finset.univ.image g = circulantQuarticFinset n k ℓ ∧ Function.Injective g := by
  intro g
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have hrange : Finset.univ.image g = circulantQuarticFinset n k ℓ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_circulantQuarticFinset]
    constructor
    · rintro ⟨t, rfl⟩; fin_cases t <;> simp [g]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hcard_img : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [hrange, hcard4, Finset.card_univ, Fintype.card_fin]
  exact ⟨hrange, fun t₁ t₂ ht ↦
    (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ t₁) (Finset.mem_univ t₂) ht⟩

private lemma sum_cosetCount_mul_pow {n m : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    (S : Finset (Multiplicative (ZMod n))) {z : ℂ} (hz : z ^ m = 1) :
    ∑ d : Fin m, (cosetCount n m S d : ℂ) * z ^ (d : ℕ) = ∑ g ∈ S, z ^ g.toAdd.val := by
  classical
  let f : Multiplicative (ZMod n) → Fin m := fun g ↦ ⟨g.toAdd.val % m, Nat.mod_lt _ hm0⟩
  have hslice : ∀ d : Fin m, cosetSlice n m d S = S.filter fun g ↦ f g = d := fun d ↦ by
    ext g; rw [mem_cosetSlice, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    have hg : g = circulantGen n (g.toAdd.val : ℤ) := by
      rw [circulantGen_def, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    conv_lhs => rw [hg]
    rw [mem_leftCoset_circulantSubgroup_iff hm, Fin.ext_iff]
    change (m : ℤ) ∣ (g.toAdd.val : ℤ) - (d : ℤ) ↔ g.toAdd.val % m = (d : ℕ)
    have hdlt : (d : ℕ) < m := d.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hmod : ((g.toAdd.val : ℤ) % (m : ℤ)) = (d : ℤ) := by
        have h1 : (g.toAdd.val : ℤ) = (m : ℤ) * q + (d : ℤ) := by linarith
        rw [h1, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdlt)]
      exact_mod_cast (by simpa [Int.natCast_emod] using hmod : ((g.toAdd.val % m : ℕ) : ℤ) = d)
    · intro hmod; refine ⟨(g.toAdd.val / m : ℕ), ?_⟩
      have := Nat.div_add_mod g.toAdd.val m; omega
  have hpow : ∀ (d : Fin m) (g : Multiplicative (ZMod n)),
      f g = d → z ^ (d : ℕ) = z ^ g.toAdd.val := fun d g hfg ↦ by
    have hval : g.toAdd.val % m = (d : ℕ) := congrArg Fin.val hfg
    conv_rhs => rw [← Nat.div_add_mod g.toAdd.val m, pow_add, pow_mul, hz, one_pow, one_mul, hval]
  calc ∑ d : Fin m, (cosetCount n m S d : ℂ) * z ^ (d : ℕ)
      = ∑ d : Fin m, ∑ g ∈ S.filter (fun g ↦ f g = d), z ^ g.toAdd.val := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [cosetCount_def, hslice d, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun g hg ↦ hpow d g (Finset.mem_filter.mp hg).2
    _ = ∑ g ∈ S, z ^ g.toAdd.val :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma pow_val_circulantGen_eq_zpow {n m : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {z : ℂ} (hz : z ^ m = 1) (x : ℤ) :
    z ^ (circulantGen n x).toAdd.val = z ^ x := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm0.ne'] at hz; norm_num at hz
  obtain ⟨q, rfl⟩ := hm
  have hzn : z ^ ((m * q : ℕ) : ℤ) = 1 := by rw [zpow_natCast, pow_mul, hz, one_pow]
  have hval : (((x : ZMod (m * q)).val : ℕ) : ℤ) = x % ((m * q : ℕ) : ℤ) := ZMod.val_intCast x
  have hdiv : x = ((m * q : ℕ) : ℤ) * (x / ((m * q : ℕ) : ℤ)) +
      ((x : ZMod (m * q)).val : ℤ) := by rw [hval, Int.mul_ediv_add_emod]
  rw [circulantGen_def, toAdd_ofAdd]
  conv_rhs => rw [hdiv, zpow_add₀ hz_ne, zpow_mul, hzn, one_zpow, one_mul, zpow_natCast]

private lemma zpow_add_zpow_neg_eq_natAbs {z : ℂ} (x : ℤ) :
    z ^ x + z ^ (-x) = z ^ x.natAbs + (z ^ x.natAbs)⁻¹ := by
  rcases Int.natAbs_eq x with hx | hx
  · conv_lhs => rw [hx, zpow_natCast, zpow_neg, zpow_natCast]
  · conv_lhs => rw [hx, neg_neg, zpow_neg, zpow_natCast, add_comm]

/-- **Universal quartic quotient eigenvalue formula**: for any `0 < m` with `m ∣ n`, a `4`-regular
circulant quartic graph `circulantQuarticGraph n k ℓ`, an `m`-th root of unity `ω : ℂ`, and
`j : Fin m`, the `j`-th circulant eigenvalue of `cosetShiftCoeff n m S a b` equals
`(b - a) + (ω ^ j) ^ |k| + ((ω ^ j) ^ |k|)⁻¹ + (ω ^ j) ^ |ℓ| + ((ω ^ j) ^ |ℓ|)⁻¹`. -/
theorem aeval_cosetShiftCoeff_quartic {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {ω : ℂ} (hω : ω ^ m = 1) (j : Fin m) :
    ∑ d : Fin m, (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) *
        (ω ^ (j : ℕ)) ^ (d : ℕ) =
      ((b : ℤ) - a : ℂ) + (ω ^ (j : ℕ)) ^ k.natAbs + ((ω ^ (j : ℕ)) ^ k.natAbs)⁻¹ +
        (ω ^ (j : ℕ)) ^ ℓ.natAbs + ((ω ^ (j : ℕ)) ^ ℓ.natAbs)⁻¹ := by
  classical
  set z : ℂ := ω ^ (j : ℕ)
  have hz : z ^ m = 1 := by rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hω, one_pow]
  have hsplit :
      ∑ d : Fin m, (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) * z ^ (d : ℕ) =
        (∑ d : Fin m, (cosetCount n m (circulantQuarticFinset n k ℓ) d : ℂ) * z ^ (d : ℕ)) +
          ((b : ℤ) - a : ℂ) := by
    simp_rw [cosetShiftCoeff_def, Int.cast_add, Int.cast_natCast, Int.cast_ite, Int.cast_sub,
      Int.cast_zero, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
    · simp
    · intro d _ hd; have hne : (d : ℕ) ≠ 0 := fun h0 ↦ hd (Fin.ext h0); simp [hne]
    · intro h0; exact absurd (Finset.mem_univ (⟨0, hm0⟩ : Fin m)) h0
  rw [hsplit, sum_cosetCount_mul_pow hm0 hm _ hz]
  obtain ⟨hrange, hinj⟩ := circulantQuarticFinset_eq_image_fin4 hreg
  rw [← hrange, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pow_val_circulantGen_eq_zpow hm0 hm hz]
  linear_combination zpow_add_zpow_neg_eq_natAbs (z := z) k +
    zpow_add_zpow_neg_eq_natAbs (z := z) ℓ

/-- If all `m` quotient eigenvalues of a `4`-regular circulant quartic graph at a primitive `m`-th
root of unity `ω : ℂ` are nonzero, then any `(a, b)`-regular set `C` intersects every coset of
`⟨x ^ m⟩` in `((b : ℚ) * n) / (m * (4 + (b : ℚ) - a))` vertices,
`(m : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n`, `m ∣ C.card`, and `cosetCount n m C h = C.card / m`
for every `h : Fin m`. -/
theorem cosetCount_quartic_eq_const_of_forall_eig_ne_zero {n m a b : ℕ} [NeZero n]
    (hm0 : 0 < m) (hm : m ∣ n) {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    (heig : ∀ j : Fin m,
      ((b : ℤ) - a : ℂ) + (ω ^ (j : ℕ)) ^ k.natAbs + ((ω ^ (j : ℕ)) ^ k.natAbs)⁻¹ +
        (ω ^ (j : ℕ)) ^ ℓ.natAbs + ((ω ^ (j : ℕ)) ^ ℓ.natAbs)⁻¹ ≠ 0) :
    (∀ h : Fin m,
      (cosetCount n m C h : ℚ) = ((b : ℚ) * n) / (m * (4 + (b : ℚ) - a))) ∧
      (m : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      m ∣ C.card ∧ ∀ h : Fin m, cosetCount n m C h = C.card / m := by
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard4
  have hsymm : ∀ s ∈ circulantQuarticFinset n k ℓ, s⁻¹ ∈ circulantQuarticFinset n k ℓ :=
    fun _ hs ↦ inv_mem_circulantQuarticFinset hs
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hC
  have hdet :
      (Matrix.circulant
        (fun d : Fin m ↦ (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℚ))).det ≠
        0 :=
    det_circulant_rat_ne_zero_of_forall_aeval_ne_zero hω _ fun j ↦ by
      rw [aeval_cosetShiftCoeff_quartic hm0 hm hreg hω.pow_eq_one j]; exact heig j
  have h4 : (4 : ℤ) + b - a ≠ 0 := by
    have h0 := heig ⟨0, hm0⟩
    simp only [pow_zero, one_pow, inv_one] at h0
    intro hz; apply h0
    have hzc : ((4 : ℤ) + b - a : ℂ) = 0 := by exact_mod_cast hz
    linear_combination hzc
  obtain ⟨hq, hdvdC, hdivC⟩ := cosetCount_eq_const_of_det_ne_zero hm0 hm h1 hsymm hC' hdet
    (by simpa [hcard4] using h4)
  refine ⟨fun h ↦ by simpa [hcard4] using hq h, ?_, hdvdC, hdivC⟩
  obtain ⟨q, hqC⟩ := hdvdC
  have hmul := card_mul_eq_zmod h1 hsymm hC'
  rw [hcard4, hqC] at hmul; push_cast at hmul
  exact ⟨q, by linear_combination -hmul⟩

/-- Prime-power lifting criterion: if `p.Prime`, `p ^ α ∣ n`, `p ∣ 4 + b - a`, `¬ p ∣ b`, and
all quotient eigenvalues of a `4`-regular circulant quartic graph with an `(a, b)`-regular set `C`
at a primitive `p ^ α`-th root of unity are nonzero, then `p ^ (α + 1) ∣ n`. -/
theorem dvd_prime_pow_succ_of_eig_ne_zero {n p α a b : ℕ} [NeZero n] (hp : p.Prime)
    (hdiv : p ^ α ∣ n) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hpdvd : (p : ℤ) ∣ 4 + (b : ℤ) - a) (hpndvd : ¬ p ∣ b)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α))
    (heig : ∀ j : Fin (p ^ α),
      ((b : ℤ) - a : ℂ) + (ω ^ (j : ℕ)) ^ k.natAbs + ((ω ^ (j : ℕ)) ^ k.natAbs)⁻¹ +
        (ω ^ (j : ℕ)) ^ ℓ.natAbs + ((ω ^ (j : ℕ)) ^ ℓ.natAbs)⁻¹ ≠ 0) :
    p ^ (α + 1) ∣ n := by
  obtain ⟨t, ht⟩ := (cosetCount_quartic_eq_const_of_forall_eig_ne_zero
    (pow_pos hp.pos α) hdiv hreg hC hω heig).2.1
  obtain ⟨r, hr⟩ := hpdvd
  have h2 : ((p ^ (α + 1) : ℕ) : ℤ) ∣ (b : ℤ) * n := by
    refine ⟨r * t, ?_⟩
    rw [pow_succ]; push_cast at ht ⊢
    linear_combination ht + ((p : ℤ) ^ α) * t * hr
  have h3 : p ^ (α + 1) ∣ b * n := Int.natCast_dvd_natCast.mp (by simpa using h2)
  exact ((hp.coprime_iff_not_dvd.mpr hpndvd).pow_left (α + 1)).dvd_of_dvd_mul_left h3

end EigenvalueBridge

/-! ### 2. Auxiliary Modulo-`4` Coset Uniformity -/

section ModFourUniformity

private lemma regularSet_params_le_four {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
      :
    a ≤ 4 ∧ b ≤ 4 := by
  classical
  obtain ⟨⟨v, hv⟩, hnu, ha, hb⟩ := SimpleGraph.isProperRegularSet_iff_finset.mp hC
  obtain ⟨w, hw⟩ : ∃ w, w ∉ C := by
    by_contra hall; push Not at hall; exact hnu (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨?_, ?_⟩
  · calc a = #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ C) := (ha v hv).symm
      _ ≤ #((circulantQuarticGraph n k ℓ).neighborFinset v) :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  · calc b = #((circulantQuarticGraph n k ℓ).neighborFinset w ∩ C) := (hb w hw).symm
      _ ≤ #((circulantQuarticGraph n k ℓ).neighborFinset w) :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w]

private lemma isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  have h4 : Complex.I ^ 4 = 1 := by norm_num
  have hmod : Complex.I ^ (l % 4) = 1 := by
    have h := Nat.div_add_mod l 4
    rw [← h, pow_add, pow_mul, h4, one_pow, one_mul] at hl; exact hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
  have h0 : l % 4 = 0 := by
    interval_cases h : l % 4
    · rfl
    · exact absurd (congrArg Complex.im hmod) (by norm_num)
    · norm_num at hmod
    · have h3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [h3] at hmod; exact absurd (congrArg Complex.im hmod) (by norm_num)
  exact Nat.dvd_of_mod_eq_zero h0

private lemma odd_natAbs_of_odd {k : ℤ} (hk : Odd k) : Odd k.natAbs := by
  have hk2 : k % 2 = 1 := Int.odd_iff.mp hk
  rcases Int.natAbs_eq k with h | h <;> rw [Nat.odd_iff] <;> omega

private lemma natAbs_mod_four_eq_two {k : ℤ} (hk : k % 4 = 2) : k.natAbs % 4 = 2 := by
  rcases Int.natAbs_eq k with h | h <;> omega

private lemma I_pair_of_odd {z : ℂ} (hz2 : z ^ 2 = -1) {m : ℕ} (hm : Odd m) :
    z ^ m + (z ^ m)⁻¹ = 0 := by
  obtain ⟨r, rfl⟩ := hm
  have hz_inv : z⁻¹ = -z := inv_eq_of_mul_eq_one_right
    (by calc z * -z = -(z ^ 2) := by ring
      _ = 1 := by rw [hz2, neg_neg])
  have hneg_inv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
  rw [pow_add, pow_mul, hz2, pow_one, mul_inv, hneg_inv, hz_inv]; ring

private lemma I_pair_of_mod_four_two {z : ℂ} (hz2 : z ^ 2 = -1) {m : ℕ} (hm : m % 4 = 2) :
    z ^ m + (z ^ m)⁻¹ = -2 := by
  have hz4 : z ^ 4 = 1 := by
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hz2]; norm_num
  have hzm : z ^ m = -1 := by
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hz4, one_pow, one_mul, hm, hz2]
  rw [hzm]; norm_num

private lemma I_pow_three_sq : (Complex.I ^ 3) ^ 2 = -1 := by
  calc (Complex.I ^ 3) ^ 2 = (Complex.I ^ 2) ^ 3 := by ring
    _ = -1 := by rw [Complex.I_sq]; norm_num

private lemma I_pair_of_four_dvd {z : ℂ} (hz4 : z ^ 4 = 1) {m : ℕ} (hm : 4 ∣ m) :
    z ^ m + (z ^ m)⁻¹ = 2 := by
  obtain ⟨q, rfl⟩ := hm; rw [pow_mul, hz4, one_pow]; norm_num

/-- **Auxiliary modulo-`4` coset uniformity (odd and `4`-divisible jumps)**: if `4 ∣ n`,
`circulantQuarticGraph n k ℓ` is `4`-regular with an
`(a, b)`-regular set `C`, one jump is odd and the other is divisible by `4`, `a ≠ b`, and
`(a, b) ∉ {(2, 0), (3, 1), (4, 2), (4, 0)}`, then `C` intersects every coset of `⟨x ^ 4⟩` in
`((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))` vertices. -/
theorem cosetCount_quartic_four_odd_four_dvd {n a b : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hkl : (Odd k ∧ (4 : ℤ) ∣ ℓ) ∨ (Odd ℓ ∧ (4 : ℤ) ∣ k))
    (hab : a ≠ b)
    (hnot : (a, b) ∉ ({(2, 0), (3, 1), (4, 2), (4, 0)} : Finset (ℕ × ℕ))) :
    (∀ h : Fin 4,
      (cosetCount n 4 C h : ℚ) = ((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))) ∧
      (4 : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      4 ∣ C.card ∧ ∀ h : Fin 4, cosetCount n 4 C h = C.card / 4 := by
  obtain ⟨ha4, hb4⟩ := regularSet_params_le_four hreg hC
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hnot
  have hba0 : ((b : ℤ) - a : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a ≠ 0)
  have hba2 : ((b : ℤ) - a + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a + 2 ≠ 0)
  have hba4 : ((b : ℤ) - a + 4 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a + 4 ≠ 0)
  have hcore : ∀ (x y : ℤ), Odd x → (4 : ℤ) ∣ y → ∀ j : Fin 4,
      ((b : ℤ) - a : ℂ) + (Complex.I ^ (j : ℕ)) ^ x.natAbs +
        ((Complex.I ^ (j : ℕ)) ^ x.natAbs)⁻¹ + (Complex.I ^ (j : ℕ)) ^ y.natAbs +
        ((Complex.I ^ (j : ℕ)) ^ y.natAbs)⁻¹ ≠ 0 := by
    intro x y hx hy j
    have hx_odd : Odd x.natAbs := odd_natAbs_of_odd hx
    have hy4 : 4 ∣ y.natAbs := Int.natCast_dvd.mp hy
    have hy_even : Even y.natAbs := even_iff_two_dvd.mpr (dvd_trans (by decide) hy4)
    have hI34 : (Complex.I ^ 3) ^ 4 = 1 := by
      calc (Complex.I ^ 3) ^ 4 = ((Complex.I ^ 3) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [I_pow_three_sq]; norm_num
    fin_cases j
    · simp only [pow_zero, one_pow, inv_one]; intro h; apply hba4; linear_combination h
    · simp only [pow_one]
      have hx0 := I_pair_of_odd Complex.I_sq hx_odd
      have hy2 := I_pair_of_four_dvd (by norm_num : Complex.I ^ 4 = 1) hy4
      intro h; apply hba2; linear_combination h - hx0 - hy2
    · simp only [Complex.I_sq, hx_odd.neg_one_pow, hy_even.neg_one_pow]
      intro h; apply hba0; linear_combination h
    · change ((b : ℤ) - a : ℂ) + (Complex.I ^ 3) ^ x.natAbs +
          ((Complex.I ^ 3) ^ x.natAbs)⁻¹ + (Complex.I ^ 3) ^ y.natAbs +
          ((Complex.I ^ 3) ^ y.natAbs)⁻¹ ≠ 0
      have hx0 := I_pair_of_odd I_pow_three_sq hx_odd
      have hy2 := I_pair_of_four_dvd hI34 hy4
      intro h; apply hba2; linear_combination h - hx0 - hy2
  refine cosetCount_quartic_eq_const_of_forall_eig_ne_zero (by decide) h4 hreg hC
    isPrimitiveRoot_I_four fun j ↦ ?_
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore k ℓ hk hℓ j
  · exact fun h ↦ hcore ℓ k hℓ hk j (by linear_combination h)

/-- **Auxiliary modulo-`4` coset uniformity (both jumps odd)**:
if `4 ∣ n`, `circulantQuarticGraph n k ℓ` is `4`-regular with an `(a, b)`-regular set `C`,
both `k` and `ℓ` are odd, `a ≠ b`, and `(a, b) ∉ {(0, 4), (4, 0)}`, then `C` intersects every
coset of `⟨x ^ 4⟩` in `((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))` vertices. -/
theorem cosetCount_quartic_four_odd_odd {n a b : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hk : Odd k) (hℓ : Odd ℓ) (hab : a ≠ b)
    (hnot : (a, b) ∉ ({(0, 4), (4, 0)} : Finset (ℕ × ℕ))) :
    (∀ h : Fin 4,
      (cosetCount n 4 C h : ℚ) = ((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))) ∧
      (4 : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      4 ∣ C.card ∧ ∀ h : Fin 4, cosetCount n 4 C h = C.card / 4 := by
  obtain ⟨ha4, hb4⟩ := regularSet_params_le_four hreg hC
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hnot
  have hba0 : ((b : ℤ) - a : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a ≠ 0)
  have hba4 : ((b : ℤ) - a + 4 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a + 4 ≠ 0)
  have hba_m4 : ((b : ℤ) - a - 4 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a - 4 ≠ 0)
  have hk_odd : Odd k.natAbs := odd_natAbs_of_odd hk
  have hℓ_odd : Odd ℓ.natAbs := odd_natAbs_of_odd hℓ
  refine cosetCount_quartic_eq_const_of_forall_eig_ne_zero (by decide) h4 hreg hC
    isPrimitiveRoot_I_four fun j ↦ ?_
  fin_cases j
  · simp only [pow_zero, one_pow, inv_one]; intro h; apply hba4; linear_combination h
  · simp only [pow_one]
    have hk0 := I_pair_of_odd Complex.I_sq hk_odd
    have hℓ0 := I_pair_of_odd Complex.I_sq hℓ_odd
    intro h; apply hba0; linear_combination h - hk0 - hℓ0
  · simp only [Complex.I_sq, hk_odd.neg_one_pow, hℓ_odd.neg_one_pow]
    intro h; apply hba_m4; linear_combination h
  · change ((b : ℤ) - a : ℂ) + (Complex.I ^ 3) ^ k.natAbs +
        ((Complex.I ^ 3) ^ k.natAbs)⁻¹ + (Complex.I ^ 3) ^ ℓ.natAbs +
        ((Complex.I ^ 3) ^ ℓ.natAbs)⁻¹ ≠ 0
    have hk0 := I_pair_of_odd I_pow_three_sq hk_odd
    have hℓ0 := I_pair_of_odd I_pow_three_sq hℓ_odd
    intro h; apply hba0; linear_combination h - hk0 - hℓ0

/-- **Auxiliary modulo-`4` coset uniformity (odd and `2 mod 4` jumps)**:
if `4 ∣ n`, `circulantQuarticGraph n k ℓ` is `4`-regular with an `(a, b)`-regular set `C`,
one jump is odd and the other is congruent to `2` modulo `4`, `a ≠ b`, and
`(a, b) ∉ {(0, 2), (1, 3), (2, 4), (4, 0)}`, then `C` intersects every coset of `⟨x ^ 4⟩` in
`((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))` vertices. -/
theorem cosetCount_quartic_four_odd_mod_four_two {n a b : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2))
    (hab : a ≠ b)
    (hnot : (a, b) ∉ ({(0, 2), (1, 3), (2, 4), (4, 0)} : Finset (ℕ × ℕ))) :
    (∀ h : Fin 4,
      (cosetCount n 4 C h : ℚ) = ((b : ℚ) * n) / (4 * (4 + (b : ℚ) - a))) ∧
      (4 : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      4 ∣ C.card ∧ ∀ h : Fin 4, cosetCount n 4 C h = C.card / 4 := by
  obtain ⟨ha4, hb4⟩ := regularSet_params_le_four hreg hC
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hnot
  have hba0 : ((b : ℤ) - a : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a ≠ 0)
  have hba_m2 : ((b : ℤ) - a - 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a - 2 ≠ 0)
  have hba4 : ((b : ℤ) - a + 4 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (b : ℤ) - a + 4 ≠ 0)
  have hcore : ∀ (x y : ℤ), Odd x → y % 4 = 2 → ∀ j : Fin 4,
      ((b : ℤ) - a : ℂ) + (Complex.I ^ (j : ℕ)) ^ x.natAbs +
        ((Complex.I ^ (j : ℕ)) ^ x.natAbs)⁻¹ + (Complex.I ^ (j : ℕ)) ^ y.natAbs +
        ((Complex.I ^ (j : ℕ)) ^ y.natAbs)⁻¹ ≠ 0 := by
    intro x y hx hy j
    have hx_odd : Odd x.natAbs := odd_natAbs_of_odd hx
    have hy2 : y.natAbs % 4 = 2 := natAbs_mod_four_eq_two hy
    have hy_even : Even y.natAbs := even_iff_two_dvd.mpr (by omega)
    fin_cases j
    · simp only [pow_zero, one_pow, inv_one]; intro h; apply hba4; linear_combination h
    · simp only [pow_one]
      have hx0 := I_pair_of_odd Complex.I_sq hx_odd
      have hy_m2 := I_pair_of_mod_four_two Complex.I_sq hy2
      intro h; apply hba_m2; linear_combination h - hx0 - hy_m2
    · simp only [Complex.I_sq, hx_odd.neg_one_pow, hy_even.neg_one_pow]
      intro h; apply hba0; linear_combination h
    · change ((b : ℤ) - a : ℂ) + (Complex.I ^ 3) ^ x.natAbs +
          ((Complex.I ^ 3) ^ x.natAbs)⁻¹ + (Complex.I ^ 3) ^ y.natAbs +
          ((Complex.I ^ 3) ^ y.natAbs)⁻¹ ≠ 0
      have hx0 := I_pair_of_odd I_pow_three_sq hx_odd
      have hy_m2 := I_pair_of_mod_four_two I_pow_three_sq hy2
      intro h; apply hba_m2; linear_combination h - hx0 - hy_m2
  refine cosetCount_quartic_eq_const_of_forall_eig_ne_zero (by decide) h4 hreg hC
    isPrimitiveRoot_I_four fun j ↦ ?_
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore k ℓ hk hℓ j
  · exact fun h ↦ hcore ℓ k hℓ hk j (by linear_combination h)

end ModFourUniformity

/-! ### 3. Auxiliary Divisibility by `8` -/

section DivisibilityByEight

private lemma exists_finset_of_hasRegularSet {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b) :
    ∃ C : Finset (Multiplicative (ZMod n)),
      (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))) := by
  classical
  obtain ⟨S, hS⟩ := hhas
  exact ⟨(Set.toFinite S).toFinset, by simpa [Set.Finite.coe_toFinset] using hS⟩

private lemma two_mul_card_eq_of_one_three_or_three_one {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hab : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    2 * C.card = n := by
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hC
  have hid := card_mul_eq_zmod (one_notMem_circulantQuarticFinset_of_card_eq_four hcard4)
    (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hC'
  rw [hcard4] at hid
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma four_dvd_of_isRegularSet_one_three_or_three_one {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hab : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))
    (hodd : Odd k ∨ Odd ℓ) :
    4 ∣ n := by
  have h2C : 2 * C.card = n := two_mul_card_eq_of_one_three_or_three_one hreg hC hab
  have h2 : 2 ∣ n := ⟨C.card, h2C.symm⟩
  have hnot2 : ∀ x : ℤ, Odd x → ¬ (2 : ℤ) ∣ x := fun x hx hd ↦
    (Int.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr hd)
  have h2C_dvd : 2 ∣ C.card := by
    by_cases h2k : (2 : ℤ) ∣ k
    · have hℓ_odd : Odd ℓ := hodd.resolve_left (fun hk ↦ hnot2 k hk h2k)
      exact (cosetCount_quartic_one_dvd Nat.prime_two h2 hreg hC
        (Or.inr ⟨h2k, hnot2 ℓ hℓ_odd⟩)
        (Or.inl ⟨rfl, by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
          by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega⟩)).2.2.1
    · by_cases h2ℓ : (2 : ℤ) ∣ ℓ
      · exact (cosetCount_quartic_one_dvd Nat.prime_two h2 hreg hC (Or.inl ⟨h2k, h2ℓ⟩)
          (Or.inl ⟨rfl, by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
            by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega⟩)).2.2.1
      · exact (cosetCount_quartic_not_dvd Nat.prime_two h2 hreg hC h2k h2ℓ
          (Or.inl ⟨rfl, by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
            by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega⟩)).2.2.1
  obtain ⟨q, hq⟩ := h2C_dvd
  exact ⟨q, by omega⟩

/-- Auxiliary `2`-adic divisibility step for `\label{thm:main}` Case 11(iii): if
`circulantQuarticGraph n k ℓ` is `4`-regular with both `k` and `ℓ`
odd and admits a `(1, 3)`-regular set, then `8 ∣ n`. -/
theorem eight_dvd_of_hasRegularSet_one_three_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Odd ℓ)
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3) :
    8 ∣ n := by
  obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
  have h2C := two_mul_card_eq_of_one_three_or_three_one hreg hC (Or.inl ⟨rfl, rfl⟩)
  have h4 := four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inl ⟨rfl, rfl⟩)
    (Or.inl hk)
  obtain ⟨q, hq⟩ :=
    (cosetCount_quartic_four_odd_odd h4 hreg hC hk hℓ (by decide) (by decide)).2.2.1
  exact ⟨q, by omega⟩

/-- Auxiliary `2`-adic divisibility step for `\label{thm:main}` Case 11(ii): if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd
and the other divisible by `4`, and admits a `(1, 3)`-regular set, then `8 ∣ n`. -/
theorem eight_dvd_of_hasRegularSet_one_three_odd_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ (4 : ℤ) ∣ ℓ) ∨ (Odd ℓ ∧ (4 : ℤ) ∣ k))
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3) :
    8 ∣ n := by
  obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
  have h2C := two_mul_card_eq_of_one_three_or_three_one hreg hC (Or.inl ⟨rfl, rfl⟩)
  have h4 := four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inl ⟨rfl, rfl⟩)
    (hkl.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  obtain ⟨q, hq⟩ :=
    (cosetCount_quartic_four_odd_four_dvd h4 hreg hC hkl (by decide) (by decide)).2.2.1
  exact ⟨q, by omega⟩

/-- Auxiliary `2`-adic divisibility step for `\label{thm:main}` Case 15(iii): if
`circulantQuarticGraph n k ℓ` is `4`-regular with both `k` and `ℓ`
odd and admits a `(3, 1)`-regular set, then `8 ∣ n`. -/
theorem eight_dvd_of_hasRegularSet_three_one_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Odd ℓ)
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1) :
    8 ∣ n := by
  obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
  have h2C := two_mul_card_eq_of_one_three_or_three_one hreg hC (Or.inr ⟨rfl, rfl⟩)
  have h4 := four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inr ⟨rfl, rfl⟩)
    (Or.inl hk)
  obtain ⟨q, hq⟩ :=
    (cosetCount_quartic_four_odd_odd h4 hreg hC hk hℓ (by decide) (by decide)).2.2.1
  exact ⟨q, by omega⟩

/-- Auxiliary `2`-adic divisibility step for `\label{thm:main}` Case 15(ii): if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd
and the other congruent to `2` modulo `4`, and admits a `(3, 1)`-regular set, then `8 ∣ n`. -/
theorem eight_dvd_of_hasRegularSet_three_one_odd_mod_four_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2))
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1) :
    8 ∣ n := by
  obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
  have h2C := two_mul_card_eq_of_one_three_or_three_one hreg hC (Or.inr ⟨rfl, rfl⟩)
  have h4 := four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inr ⟨rfl, rfl⟩)
    (hkl.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  obtain ⟨q, hq⟩ :=
    (cosetCount_quartic_four_odd_mod_four_two h4 hreg hC hkl (by decide) (by decide)).2.2.1
  exact ⟨q, by omega⟩

end DivisibilityByEight

/-! ### 4. Odd-Odd Nonexistence (`\label{thm:main}` Cases 11(iii), 15(iii) in
`\label{sec:remaining}`) and Odd Residue Dichotomy -/

section OddOddNonexistence

private lemma not_hasRegularSet_of_eight_dvd_and_two_pow_eig {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hab : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))
    (h8 : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b → 8 ∣ n)
    (heig_pos : ∀ {α : ℕ} {ω : ℂ} {j : ℕ}, 3 ≤ α → IsPrimitiveRoot ω (2 ^ α) →
      1 ≤ j ∧ j ≤ 2 ^ α - 1 →
        ((b : ℤ) - a : ℂ) + (ω ^ j) ^ k.natAbs + ((ω ^ j) ^ k.natAbs)⁻¹ +
          (ω ^ j) ^ ℓ.natAbs + ((ω ^ j) ^ ℓ.natAbs)⁻¹ ≠ 0) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet a b := by
  intro hhas
  have h8n : 2 ^ 3 ∣ n := by simpa using h8 hhas
  obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
  set α : ℕ := n.factorization 2
  have hα : 3 ≤ α :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne n)).mp h8n
  have hdiv : 2 ^ α ∣ n := Nat.ordProj_dvd n 2
  have hndiv : ¬ 2 ^ (α + 1) ∣ n :=
    Nat.pow_succ_factorization_not_dvd (NeZero.ne n) Nat.prime_two
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ α : ℕ))
  have hω : IsPrimitiveRoot ω (2 ^ α) := Complex.isPrimitiveRoot_exp (2 ^ α) (by positivity)
  have hpdvd : (2 : ℤ) ∣ 4 + (b : ℤ) - a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hpndvd : ¬ 2 ∣ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact hndiv <|
    dvd_prime_pow_succ_of_eig_ne_zero Nat.prime_two hdiv hreg hC hpdvd hpndvd hω fun j ↦ by
      by_cases hj0 : (j : ℕ) = 0
      · simp only [hj0, pow_zero, one_pow, inv_one]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      · exact heig_pos hα hω ⟨Nat.pos_of_ne_zero hj0, Nat.le_pred_of_lt j.isLt⟩

/-- **Case 11(iii) of `\label{thm:main}`**: a `4`-regular circulant
quartic graph with both `k` and `ℓ` odd contains no `(1, 3)`-regular set. -/
theorem not_hasRegularSet_one_three_of_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Odd ℓ) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3 := by
  refine not_hasRegularSet_of_eight_dvd_and_two_pow_eig hreg (Or.inl ⟨rfl, rfl⟩)
    (eight_dvd_of_hasRegularSet_one_three_odd_odd hreg hk hℓ) fun hα hω hj ↦ ?_
  have h := add_paired_pow_ne_zero_of_odd_odd hα hω (Or.inr rfl) hj
    (odd_natAbs_of_odd hk) (odd_natAbs_of_odd hℓ)
  exact fun h0 ↦ h (by push_cast at h0 ⊢; linear_combination h0)

/-- **Case 15(iii) of `\label{thm:main}`**: a `4`-regular circulant
quartic graph with both `k` and `ℓ` odd contains no `(3, 1)`-regular set. -/
theorem not_hasRegularSet_three_one_of_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Odd ℓ) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1 := by
  refine not_hasRegularSet_of_eight_dvd_and_two_pow_eig hreg (Or.inr ⟨rfl, rfl⟩)
    (eight_dvd_of_hasRegularSet_three_one_odd_odd hreg hk hℓ) fun hα hω hj ↦ ?_
  have h := add_paired_pow_ne_zero_of_odd_odd hα hω (Or.inl rfl) hj
    (odd_natAbs_of_odd hk) (odd_natAbs_of_odd hℓ)
  exact fun h0 ↦ h (by push_cast at h0 ⊢; linear_combination h0)

/-- **Cases 11(iii) and 15(iii) of `\label{thm:main}`**: a `4`-regular
circulant quartic graph with both `k` and `ℓ` odd contains neither a `(1, 3)`-regular set nor
a `(3, 1)`-regular set. -/
theorem not_hasRegularSet_one_three_and_three_one_of_odd_odd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Odd ℓ) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3 ∧
      ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1 :=
  ⟨not_hasRegularSet_one_three_of_odd_odd hreg hk hℓ,
    not_hasRegularSet_three_one_of_odd_odd hreg hk hℓ⟩

/-- **Odd residue modulo `4`**: every odd integer satisfies `k % 4 = 1 ∨ k % 4 = 3`. -/
theorem odd_mod_four_eq_one_or_three {k : ℤ} (hk : Odd k) : k % 4 = 1 ∨ k % 4 = 3 := by
  rcases hk with ⟨p, rfl⟩; omega

end OddOddNonexistence

/-! ### 5. Complete Characterizations of `(1, 3)`- and `(3, 1)`-Regular Sets (`\label{thm:main}`
Cases 11 and 15 in `\label{sec:remaining}`) -/

section Characterizations

private lemma card_neighborFinset_inter_coset_four_union {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (Cfin : Finset (Multiplicative (ZMod n)))
    (hCfin : ∀ x : ℤ, circulantGen n x ∈ Cfin ↔ x % 4 = 0 ∨ x % 4 = 1) (a : ℤ) :
    #((circulantQuarticGraph n k ℓ).neighborFinset (circulantGen n a) ∩ Cfin) =
      (if (a + k) % 4 = 0 ∨ (a + k) % 4 = 1 then 1 else 0) +
      (if (a + -k) % 4 = 0 ∨ (a + -k) % 4 = 1 then 1 else 0) +
      (if (a + ℓ) % 4 = 0 ∨ (a + ℓ) % 4 = 1 then 1 else 0) +
      (if (a + -ℓ) % 4 = 0 ∨ (a + -ℓ) % 4 = 1 then 1 else 0) := by
  classical
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four
      (circulantQuarticGraph_isRegularOfDegree_iff.mp hreg)
  let v := circulantGen n a
  have hnb : (circulantQuarticGraph n k ℓ).neighborFinset v =
      (circulantQuarticFinset n k ℓ).image (v * ·) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, circulantQuarticGraph_def, circulantQuarticSet_def,
      SimpleGraph.mulCayley_adj_iff_mem_of_symm h1
        (fun _ hs ↦ inv_mem_circulantQuarticFinset hs),
      Finset.mem_coe, Finset.mem_image]
    exact ⟨fun h ↦ ⟨v⁻¹ * w, h, mul_inv_cancel_left v w⟩,
      fun ⟨s, hs, hsw⟩ ↦ by simpa [← hsw] using hs⟩
  obtain ⟨hrange, hginj⟩ := circulantQuarticFinset_eq_image_fin4 hreg
  let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ v * circulantGen n (![k, -k, ℓ, -ℓ] t)
  have hfinj : Function.Injective f := fun t₁ t₂ ht ↦ hginj (mul_left_cancel ht)
  have hnb_img : (circulantQuarticGraph n k ℓ).neighborFinset v = Finset.univ.image f := by
    rw [hnb, ← hrange, Finset.image_image]; rfl
  have hinter :
      (circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin =
        (Finset.univ.filter fun t : Fin 4 ↦ f t ∈ Cfin).image f := by
    ext w
    simp only [Finset.mem_inter, hnb_img, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨fun ⟨⟨t, ht⟩, hwC⟩ ↦ ⟨t, ht ▸ hwC, ht⟩, fun ⟨t, htC, ht⟩ ↦ ⟨⟨t, ht⟩, ht ▸ htC⟩⟩
  rw [hinter, Finset.card_image_of_injective _ hfinj, Finset.card_filter, Fin.sum_univ_four]
  have hf_eq : ∀ t : Fin 4, f t = circulantGen n (a + ![k, -k, ℓ, -ℓ] t) := fun t ↦
    (circulantGen_add n a (![k, -k, ℓ, -ℓ] t)).symm
  simp only [hf_eq, hCfin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma isRegularSet_coset_four_union_of_count {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (h4 : 4 ∣ n)
    (hin : ∀ x : ℤ, x % 4 = 0 ∨ x % 4 = 1 →
      (if (x + k) % 4 = 0 ∨ (x + k) % 4 = 1 then 1 else 0) +
      (if (x + -k) % 4 = 0 ∨ (x + -k) % 4 = 1 then 1 else 0) +
      (if (x + ℓ) % 4 = 0 ∨ (x + ℓ) % 4 = 1 then 1 else 0) +
      (if (x + -ℓ) % 4 = 0 ∨ (x + -ℓ) % 4 = 1 then 1 else 0) = a)
    (hout : ∀ x : ℤ, ¬ (x % 4 = 0 ∨ x % 4 = 1) →
      (if (x + k) % 4 = 0 ∨ (x + k) % 4 = 1 then 1 else 0) +
      (if (x + -k) % 4 = 0 ∨ (x + -k) % 4 = 1 then 1 else 0) +
      (if (x + ℓ) % 4 = 0 ∨ (x + ℓ) % 4 = 1 then 1 else 0) +
      (if (x + -ℓ) % 4 = 0 ∨ (x + -ℓ) % 4 = 1 then 1 else 0) = b) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
  classical
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter fun v ↦
      v ∈ (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) := by
    ext v; simp [Cfin]
  have hCfin : ∀ x : ℤ, circulantGen n x ∈ Cfin ↔ x % 4 = 0 ∨ x % 4 = 1 := fun x ↦ by
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      SetLike.mem_coe, mem_circulantSubgroup_iff_dvd h4,
      mem_leftCoset_circulantSubgroup_iff h4]
    omega
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  refine ⟨⟨circulantGen n 0, (hCfin 0).mpr (Or.inl rfl)⟩, fun huniv ↦ ?_, ?_, ?_⟩
  · have hmem : circulantGen n 2 ∈ Cfin := huniv ▸ Finset.mem_univ _
    rw [hCfin] at hmem; omega
  · intro v hv
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n x := by rw [circulantGen_def, hx, ofAdd_toAdd]
    rw [hv_eq] at hv ⊢
    rw [card_neighborFinset_inter_coset_four_union hreg Cfin hCfin x]
    exact hin x ((hCfin x).mp hv)
  · intro v hv
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.toAdd
    have hv_eq : v = circulantGen n x := by rw [circulantGen_def, hx, ofAdd_toAdd]
    rw [hv_eq] at hv ⊢
    rw [card_neighborFinset_inter_coset_four_union hreg Cfin hCfin x]
    exact hout x (fun h ↦ hv ((hCfin x).mpr h))

/-- Explicit `(1, 3)`-regular set witness `⟨x^4⟩ ∪ x⟨x^4⟩` (`\label{lem:constructions}` in
`\label{sec:remaining}`) for `\label{thm:main}` Case 11(i) when `4 ∣ n` and one jump is odd
while the other is congruent to `2` modulo `4`. -/
theorem isRegularSet_one_three_of_odd_mod_four_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (h4 : 4 ∣ n)
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 3
      ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
  have hcore : ∀ {p q : ℤ}, (circulantQuarticGraph n p q).IsRegularOfDegree 4 →
      Odd p → q % 4 = 2 →
      (circulantQuarticGraph n p q).IsProperRegularSet 1 3
        ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
          circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
    intro p q hreg' hp hq
    have hp13 := odd_mod_four_eq_one_or_three hp
    refine isRegularSet_coset_four_union_of_count hreg' h4
      (fun x hx ↦ by rcases hp13 with hp1 | hp3 <;> split_ifs <;> omega)
      (fun x hx ↦ by rcases hp13 with hp1 | hp3 <;> split_ifs <;> omega)
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact hcore (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk

/-- **Case 11(i) of `\label{thm:main}`**: if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd and the other congruent to `2`
modulo `4`, then it admits a `(1, 3)`-regular set if and only if `4 ∣ n`. -/
theorem hasRegularSet_one_three_iff_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3 ↔ 4 ∣ n := by
  constructor
  · intro hhas
    obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
    exact four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inl ⟨rfl, rfl⟩)
      (hkl.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  · exact fun h4 ↦ ⟨_, isRegularSet_one_three_of_odd_mod_four_two hreg h4 hkl⟩

/-- **Case 11(ii) of `\label{thm:main}`**: if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd and the other divisible by `4`,
then it contains no `(1, 3)`-regular set. -/
theorem not_hasRegularSet_one_three_of_odd_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ (4 : ℤ) ∣ ℓ) ∨ (Odd ℓ ∧ (4 : ℤ) ∣ k)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 3 := by
  have hcore : ∀ {p q : ℤ}, (circulantQuarticGraph n p q).IsRegularOfDegree 4 →
      Odd p → (4 : ℤ) ∣ q →
      ¬ (circulantQuarticGraph n p q).HasProperRegularSet 1 3 := by
    intro p q hreg' hp hq
    refine not_hasRegularSet_of_eight_dvd_and_two_pow_eig hreg' (Or.inl ⟨rfl, rfl⟩)
      (eight_dvd_of_hasRegularSet_one_three_odd_four_dvd hreg' (Or.inl ⟨hp, hq⟩))
      fun hα hω hj ↦ ?_
    have h := two_add_paired_pow_ne_zero_of_odd_four_dvd hα hω hj
      (odd_natAbs_of_odd hp) (Int.natCast_dvd.mp hq)
    exact fun h0 ↦ h (by push_cast at h0 ⊢; linear_combination h0)
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact hcore (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk

/-- Explicit `(3, 1)`-regular set witness `⟨x^4⟩ ∪ x⟨x^4⟩` (`\label{lem:constructions}` in
`\label{sec:remaining}`) for `\label{thm:main}` Case 15(i) when `4 ∣ n` and one jump is odd
while the other is divisible by `4`. -/
theorem isRegularSet_three_one_of_odd_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (h4 : 4 ∣ n)
    (hkl : (Odd k ∧ (4 : ℤ) ∣ ℓ) ∨ (Odd ℓ ∧ (4 : ℤ) ∣ k)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 3 1
      ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
        circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
  have hcore : ∀ {p q : ℤ}, (circulantQuarticGraph n p q).IsRegularOfDegree 4 →
      Odd p → (4 : ℤ) ∣ q →
      (circulantQuarticGraph n p q).IsProperRegularSet 3 1
        ((circulantSubgroup n 4 : Set (Multiplicative (ZMod n))) ∪
          circulantGen n 1 • (circulantSubgroup n 4 : Set (Multiplicative (ZMod n)))) := by
    intro p q hreg' hp hq
    have hp13 := odd_mod_four_eq_one_or_three hp
    have hq0 : q % 4 = 0 := Int.emod_eq_zero_of_dvd hq
    refine isRegularSet_coset_four_union_of_count hreg' h4
      (fun x hx ↦ by rcases hp13 with hp1 | hp3 <;> split_ifs <;> omega)
      (fun x hx ↦ by rcases hp13 with hp1 | hp3 <;> split_ifs <;> omega)
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact hcore (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk

/-- **Case 15(i) of `\label{thm:main}`**: if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd and the other divisible by `4`,
then it admits a `(3, 1)`-regular set if and only if `4 ∣ n`. -/
theorem hasRegularSet_three_one_iff_four_dvd {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ (4 : ℤ) ∣ ℓ) ∨ (Odd ℓ ∧ (4 : ℤ) ∣ k)) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1 ↔ 4 ∣ n := by
  constructor
  · intro hhas
    obtain ⟨C, hC⟩ := exists_finset_of_hasRegularSet hhas
    exact four_dvd_of_isRegularSet_one_three_or_three_one hreg hC (Or.inr ⟨rfl, rfl⟩)
      (hkl.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  · exact fun h4 ↦ ⟨_, isRegularSet_three_one_of_odd_four_dvd hreg h4 hkl⟩

/-- **Case 15(ii) of `\label{thm:main}`**: if
`circulantQuarticGraph n k ℓ` is `4`-regular with one jump odd and the other congruent to `2`
modulo `4`, then it contains no `(3, 1)`-regular set. -/
theorem not_hasRegularSet_three_one_of_odd_mod_four_two {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 1 := by
  have hcore : ∀ {p q : ℤ}, (circulantQuarticGraph n p q).IsRegularOfDegree 4 →
      Odd p → q % 4 = 2 →
      ¬ (circulantQuarticGraph n p q).HasProperRegularSet 3 1 := by
    intro p q hreg' hp hq
    refine not_hasRegularSet_of_eight_dvd_and_two_pow_eig hreg' (Or.inr ⟨rfl, rfl⟩)
      (eight_dvd_of_hasRegularSet_three_one_odd_mod_four_two hreg' (Or.inl ⟨hp, hq⟩))
      fun hα hω hj ↦ ?_
    have h := neg_two_add_paired_pow_ne_zero_of_odd_mod_four_eq_two hα hω hj
      (odd_natAbs_of_odd hp) (natAbs_mod_four_eq_two hq)
    exact fun h0 ↦ h (by push_cast at h0 ⊢; linear_combination h0)
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · exact hcore hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact hcore (circulantQuarticGraph_isRegularOfDegree_symm hreg) hℓ hk

end Characterizations

end Papers.arxiv_2609_09414
