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
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier Tools, Spectral Obstructions, and Coset-Union Constructions

Formalizes Subsections 6.1–6.3 of `submission_revised_v7.tex`
(`arXiv:2609.09414v2`), plus discrete Fourier inversion on quotient cosets:
* `fourierHat`, `fourierHat_def`, `fourierHat_zero`, `fourier_mul_quartic_eq_zero`,
  `fourier_inversion_cosetCount`.
* `\label{lem:engine}`: `cosetCount_quartic_eq_div_of_forall_eig_ne_zero`.
* `\label{lem:zerosum}`: `zero_sum_prime_pow_coeff`.
* `\label{lem:obstruction}`: `exists_eig_eq_zero_of_hasRegularSet_general`,
  `exists_eig_eq_zero_of_hasRegularSet_table`.
* `\label{lem:constructions}`: `isProperRegularSet_cosetUnion` and concrete constructions for
  `(0, 2)`, `(2, 1)`, `(1, 2)`, `(1, 3)`, and `(3, 1)`.
* `\label{prop:p2}`: `two_pow_eig_ne_zero`, `two_pow_eig_ne_zero_padicVal`.
* `\label{prop:podd}`: `odd_prime_eig_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix
open Polynomial

/-! ### 1. Discrete Fourier Transform and Inversion on Quotient Cosets -/

section FourierTools

/-- Discrete Fourier transform of `cosetCount n m C` at `ω ^ j`. -/
noncomputable def fourierHat (n m : ℕ) (C : Finset (Multiplicative (ZMod n))) (ω : ℂ)
    (j : Fin m) : ℂ :=
  ∑ h : Fin m, (cosetCount n m C h : ℂ) * (ω ^ (j : ℕ)) ^ (h : ℕ)

/-- Definitional unfolding of `fourierHat`. -/
theorem fourierHat_def (n m : ℕ) (C : Finset (Multiplicative (ZMod n))) (ω : ℂ)
    (j : Fin m) :
    fourierHat n m C ω j =
      ∑ h : Fin m, (cosetCount n m C h : ℂ) * (ω ^ (j : ℕ)) ^ (h : ℕ) := rfl

/-- At `j = 0`, `fourierHat n m C ω 0 = C.card` when `0 < m` and `m ∣ n`. -/
theorem fourierHat_zero {n m : ℕ} (hm0 : 0 < m) (hm : m ∣ n)
    (C : Finset (Multiplicative (ZMod n))) (ω : ℂ) :
    fourierHat n m C ω ⟨0, hm0⟩ = (C.card : ℂ) := by
  simp only [fourierHat_def, pow_zero, one_pow, mul_one]
  exact_mod_cast sum_cosetCount hm0 hm C

private lemma quartic_fin4_bij {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let g : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
    Finset.univ.image g = circulantQuarticFinset n k ℓ ∧ Function.Injective g := by
  intro g
  have hrange : Finset.univ.image g = circulantQuarticFinset n k ℓ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_circulantQuarticFinset]
    constructor
    · rintro ⟨t, rfl⟩; fin_cases t <;> simp [g]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp [g]⟩
      · exact ⟨1, by simp [g]⟩
      · exact ⟨2, by simp [g]⟩
      · exact ⟨3, by simp [g]⟩
  have hcard_img : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [hrange, circulantQuarticGraph_isRegularOfDegree_iff.mp hreg, Finset.card_univ,
      Fintype.card_fin]
  exact ⟨hrange, fun t₁ t₂ ht ↦
    (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ t₁) (Finset.mem_univ t₂) ht⟩

private lemma sum_cosetShiftCoeff_quartic_eval {n m a b : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : m ∣ n) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {z : ℂ} (hz : z ^ m = 1) :
    ∑ d : Fin m,
        (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) * z ^ (d : ℕ) =
      ((b : ℤ) - a : ℂ) + z ^ k + z ^ (-k) + z ^ ℓ + z ^ (-ℓ) := by
  classical
  let f : Multiplicative (ZMod n) → Fin m := fun g ↦ ⟨g.toAdd.val % m, Nat.mod_lt _ hm0⟩
  have hslice : ∀ d : Fin m,
      cosetSlice n m d (circulantQuarticFinset n k ℓ) =
        (circulantQuarticFinset n k ℓ).filter fun g ↦ f g = d := fun d ↦ by
    ext g; rw [mem_cosetSlice, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    conv_lhs => rw [show g = circulantGen n (g.toAdd.val : ℤ) by
      rw [circulantGen_def, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]]
    rw [mem_leftCoset_circulantSubgroup_iff hm, Fin.ext_iff]
    change (m : ℤ) ∣ (g.toAdd.val : ℤ) - (d : ℤ) ↔ g.toAdd.val % m = (d : ℕ)
    have hdlt : (d : ℕ) < m := d.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hmod : ((g.toAdd.val : ℤ) % (m : ℤ)) = (d : ℤ) := by
        rw [show (g.toAdd.val : ℤ) = (m : ℤ) * q + (d : ℤ) by linarith,
          Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdlt)]
      exact_mod_cast (by simpa [Int.natCast_emod] using hmod : ((g.toAdd.val % m : ℕ) : ℤ) = d)
    · intro hmod; refine ⟨(g.toAdd.val / m : ℕ), ?_⟩
      have := Nat.div_add_mod g.toAdd.val m; omega
  have hsum_count :
      ∑ d : Fin m, (cosetCount n m (circulantQuarticFinset n k ℓ) d : ℂ) * z ^ (d : ℕ) =
        ∑ g ∈ circulantQuarticFinset n k ℓ, z ^ g.toAdd.val := by
    calc ∑ d : Fin m, (cosetCount n m (circulantQuarticFinset n k ℓ) d : ℂ) * z ^ (d : ℕ)
        = ∑ d : Fin m, ∑ g ∈ (circulantQuarticFinset n k ℓ).filter (fun g ↦ f g = d),
            z ^ g.toAdd.val := Finset.sum_congr rfl fun d _ ↦ by
              rw [cosetCount_def, hslice d, ← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_congr rfl fun g hg ↦ ?_
              have hval : g.toAdd.val % m = (d : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hg).2
              conv_rhs =>
                rw [← Nat.div_add_mod g.toAdd.val m, pow_add, pow_mul, hz, one_pow, one_mul, hval]
      _ = ∑ g ∈ circulantQuarticFinset n k ℓ, z ^ g.toAdd.val :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsplit :
      ∑ d : Fin m, (cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d : ℂ) * z ^ (d : ℕ) =
        (∑ d : Fin m, (cosetCount n m (circulantQuarticFinset n k ℓ) d : ℂ) * z ^ (d : ℕ)) +
          ((b : ℤ) - a : ℂ) := by
    simp_rw [cosetShiftCoeff_def, Int.cast_add, Int.cast_natCast, Int.cast_ite, Int.cast_sub,
      Int.cast_zero, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
    · simp
    · intro d _ hd; simp [show (d : ℕ) ≠ 0 from fun h0 ↦ hd (Fin.ext h0)]
    · intro h0; exact absurd (Finset.mem_univ (⟨0, hm0⟩ : Fin m)) h0
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm0.ne'] at hz; norm_num at hz
  have hgen : ∀ x : ℤ, z ^ (circulantGen n x).toAdd.val = z ^ x := fun x ↦ by
    obtain ⟨q, rfl⟩ := hm
    have hzn : z ^ ((m * q : ℕ) : ℤ) = 1 := by rw [zpow_natCast, pow_mul, hz, one_pow]
    have hdiv : x = ((m * q : ℕ) : ℤ) * (x / ((m * q : ℕ) : ℤ)) +
        ((x : ZMod (m * q)).val : ℤ) := by rw [ZMod.val_intCast x, Int.mul_ediv_add_emod]
    rw [circulantGen_def, toAdd_ofAdd]
    conv_rhs => rw [hdiv, zpow_add₀ hz_ne, zpow_mul, hzn, one_zpow, one_mul, zpow_natCast]
  rw [hsplit, hsum_count]
  obtain ⟨hrange, hinj⟩ := quartic_fin4_bij hreg
  rw [← hrange, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hgen]; ring

/-- For a nontrivial frequency `j : Fin m` (`(j : ℕ) ≠ 0`), the product of the `j`-th quartic
eigenvalue and `fourierHat n m C ω j` vanishes. -/
theorem fourier_mul_quartic_eq_zero {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) (j : Fin m) (hj : (j : ℕ) ≠ 0) :
    (((b : ℤ) - a : ℂ) + (ω ^ (j : ℕ)) ^ k + (ω ^ (j : ℕ)) ^ (-k) +
        (ω ^ (j : ℕ)) ^ ℓ + (ω ^ (j : ℕ)) ^ (-ℓ)) *
      fourierHat n m C ω j = 0 := by
  have : NeZero m := ⟨hm0.ne'⟩
  let S := circulantQuarticFinset n k ℓ
  have h1 : (1 : Multiplicative (ZMod n)) ∉ S :=
    one_notMem_circulantQuarticFinset_of_card_eq_four
      (circulantQuarticGraph_isRegularOfDegree_iff.mp hreg)
  have hC' : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n))) := by
    simpa [S, circulantQuarticGraph_def, circulantQuarticSet_def] using hC
  have hsys := circulant_cosetShiftCoeff_mulVec hm0 hm h1
    (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hC'
  let z : ℂ := ω ^ (j : ℕ)
  have hz_pow : z ^ m = 1 := by rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hω.pow_eq_one, one_pow]
  have hsum_eq :
      ∑ i : Fin m, (∑ h : Fin m,
          (cosetShiftCoeff n m S a b (i - h) : ℂ) * (cosetCount n m C h : ℂ)) * z ^ (i : ℕ) =
        ∑ i : Fin m, (((b * n : ℤ) : ℂ) / m) * z ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hqi := congrFun hsys i
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply] at hqi
      have hci : ∑ h : Fin m, (cosetShiftCoeff n m S a b (i - h) : ℂ) *
          (cosetCount n m C h : ℂ) = ((b * n : ℤ) : ℂ) / m := by
        have h := congrArg (Rat.cast (K := ℂ)) hqi; push_cast at h ⊢; exact h
      rw [hci]
  have hrhs : ∑ i : Fin m, (((b * n : ℤ) : ℂ) / m) * z ^ (i : ℕ) = 0 := by
    rw [← Finset.mul_sum]
    have hgeom : (z - 1) * ∑ i : Fin m, z ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i), mul_geom_sum, hz_pow, sub_self]
    have hz_ne1 : z ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj j.isLt
    rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne1), mul_zero]
  have hlhs :
      ∑ i : Fin m, (∑ h : Fin m,
          (cosetShiftCoeff n m S a b (i - h) : ℂ) * (cosetCount n m C h : ℂ)) * z ^ (i : ℕ) =
        (∑ d : Fin m, (cosetShiftCoeff n m S a b d : ℂ) * z ^ (d : ℕ)) *
          fourierHat n m C ω j := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ h : Fin m,
        ∑ i : Fin m, (cosetShiftCoeff n m S a b (i - h) : ℂ) *
            (cosetCount n m C h : ℂ) * z ^ (i : ℕ) =
          (cosetCount n m C h : ℂ) * z ^ (h : ℕ) *
            ∑ d : Fin m, (cosetShiftCoeff n m S a b d : ℂ) * z ^ (d : ℕ) := fun h ↦ by
      have hreindex := Fintype.sum_equiv (Equiv.addLeft h)
        (fun d : Fin m ↦ (cosetShiftCoeff n m S a b ((h + d) - h) : ℂ) *
          (cosetCount n m C h : ℂ) * z ^ ((h + d : Fin m) : ℕ))
        (fun i : Fin m ↦ (cosetShiftCoeff n m S a b (i - h) : ℂ) *
          (cosetCount n m C h : ℂ) * z ^ (i : ℕ)) (fun _ ↦ rfl)
      rw [← hreindex, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [add_sub_cancel_left]
      have hpow_add : z ^ ((h + d : Fin m) : ℕ) = z ^ (h : ℕ) * z ^ (d : ℕ) := by
        rw [Fin.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod ((h : ℕ) + (d : ℕ)) m, pow_add, pow_mul, hz_pow,
          one_pow, one_mul]
      rw [hpow_add]; ring
    simp_rw [hinner, ← Finset.sum_mul, fourierHat_def]; ring
  rw [hlhs, hrhs, sum_cosetShiftCoeff_quartic_eval hm0 hm hreg hz_pow] at hsum_eq
  exact hsum_eq

/-- Discrete Fourier inversion recovering `m * cosetCount n m C h₀` from `fourierHat`. -/
theorem fourier_inversion_cosetCount {n m : ℕ} (hm0 : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (C : Finset (Multiplicative (ZMod n))) (h₀ : Fin m) :
    ∑ j : Fin m, fourierHat n m C ω j * (ω ^ (j : ℕ)) ^ (-(h₀ : ℤ)) =
      (m : ℂ) * (cosetCount n m C h₀ : ℂ) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hω_ne : ω ≠ 0 := hω.ne_zero hm0.ne'
  simp_rw [fourierHat_def, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ h : Fin m,
      ∑ j : Fin m, (cosetCount n m C h : ℂ) * (ω ^ (j : ℕ)) ^ (h : ℕ) *
          (ω ^ (j : ℕ)) ^ (-(h₀ : ℤ)) =
        (cosetCount n m C h : ℂ) * if h = h₀ then (m : ℂ) else 0 := fun h ↦ by
    have hmul_assoc : ∀ j : Fin m,
        (cosetCount n m C h : ℂ) * (ω ^ (j : ℕ)) ^ (h : ℕ) * (ω ^ (j : ℕ)) ^ (-(h₀ : ℤ)) =
          (cosetCount n m C h : ℂ) * (ω ^ ((h : ℤ) - (h₀ : ℤ))) ^ (j : ℕ) := fun j ↦ by
      rw [mul_assoc, ← zpow_natCast (ω ^ (j : ℕ)), ← zpow_add₀ (pow_ne_zero _ hω_ne),
        sub_eq_add_neg, ← zpow_natCast ω (j : ℕ), ← zpow_mul, mul_comm ((j : ℕ) : ℤ),
        zpow_mul, zpow_natCast]
    simp_rw [hmul_assoc, ← Finset.mul_sum]; congr 1
    let u : ℂ := ω ^ ((h : ℤ) - (h₀ : ℤ))
    by_cases hh : h = h₀
    · subst hh; simp
    · have hu_pow : u ^ m = 1 := by
        dsimp only [u]
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hω.zpow_eq_one, one_zpow]
      have hu_ne : u ≠ 1 := fun hu1 ↦ by
        obtain ⟨q, hq⟩ := (hω.zpow_eq_one_iff_dvd ((h : ℤ) - (h₀ : ℤ))).mp hu1
        have hlt1 : (h : ℕ) < m := h.isLt; have hlt2 : (h₀ : ℕ) < m := h₀.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq; exact hh (Fin.ext (by omega))
      have hgeom : (u - 1) * ∑ j : Fin m, u ^ (j : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ u ^ j), mul_geom_sum, hu_pow, sub_self]
      have hsum0 : ∑ j : Fin m, (ω ^ ((h : ℤ) - (h₀ : ℤ))) ^ (j : ℕ) = 0 :=
        (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hu_ne)
      simp only [hh, ↓reduceIte, hsum0]
  simp_rw [hterm]
  rw [Finset.sum_eq_single h₀]
  · simp [mul_comm]
  · intro h _ hh; simp [hh]
  · intro hh₀; exact absurd (Finset.mem_univ h₀) hh₀

end FourierTools

/-! ### 2. Prime-Power Coset Uniformity Engine -/

section Engine

/-- If `p.Prime`, `0 < α`, `p ^ α ∣ n`, and every nontrivial quotient eigenvalue `λ_j`
(`1 ≤ j ≤ p ^ α - 1`) at a primitive `p ^ α`-th root of unity `ω` is nonzero, then
`cosetCount n (p ^ α) C h = C.card / p ^ α` for every `h : Fin (p ^ α)` and `p ^ α ∣ C.card`. -/
theorem cosetCount_quartic_eq_div_of_forall_eig_ne_zero {n p α a b : ℕ} [NeZero n]
    (hp : p.Prime) (hα : 0 < α) (hdiv : p ^ α ∣ n) {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α))
    (heig : ∀ j : ℕ, 1 ≤ j → j ≤ p ^ α - 1 →
      ((b : ℤ) - a : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) +
        (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0) :
    (∀ h : Fin (p ^ α), (cosetCount n (p ^ α) C h : ℚ) = (C.card : ℚ) / p ^ α) ∧
      p ^ α ∣ C.card ∧ ∀ h : Fin (p ^ α), cosetCount n (p ^ α) C h = C.card / p ^ α := by
  have hm0 : 0 < p ^ α := zero_lt_one.trans (one_lt_pow₀ hp.one_lt hα.ne')
  have hhat0 : ∀ j : Fin (p ^ α), (j : ℕ) ≠ 0 → fourierHat n (p ^ α) C ω j = 0 := fun j hj ↦
    (mul_eq_zero.mp (fourier_mul_quartic_eq_zero hm0 hdiv hreg hC hω j hj)).resolve_left
      (heig (j : ℕ) (Nat.pos_of_ne_zero hj) (Nat.le_pred_of_lt j.isLt))
  have hcount_mul : ∀ h : Fin (p ^ α), p ^ α * cosetCount n (p ^ α) C h = C.card := fun h ↦ by
    have hinv := fourier_inversion_cosetCount hm0 hω C h
    have hsum :
        ∑ j : Fin (p ^ α), fourierHat n (p ^ α) C ω j * (ω ^ (j : ℕ)) ^ (-(h : ℤ)) =
          (C.card : ℂ) := by
      rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin (p ^ α))]
      · simp [fourierHat_zero hm0 hdiv C ω]
      · intro j _ hj; rw [hhat0 j (fun h0 ↦ hj (Fin.ext h0)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ (⟨0, hm0⟩ : Fin (p ^ α))) hmem
    rw [hsum] at hinv; exact_mod_cast hinv.symm
  refine ⟨fun h ↦ ?_, ⟨cosetCount n (p ^ α) C ⟨0, hm0⟩, (hcount_mul ⟨0, hm0⟩).symm⟩, fun h ↦ ?_⟩
  · have hq : (cosetCount n (p ^ α) C h : ℚ) * (p : ℚ) ^ α = (C.card : ℚ) := by
      exact_mod_cast (mul_comm _ _).trans (hcount_mul h)
    exact (eq_div_iff (pow_ne_zero α (Nat.cast_ne_zero.mpr hp.ne_zero))).mpr hq
  · rw [← hcount_mul h, Nat.mul_div_cancel_left _ hm0]

end Engine

/-! ### 3. Cyclotomic Zero-Sum Coefficient Rigidity -/

section ZeroSum

/-- If `b₀ + ∑ t, ω ^ m t = 0` for a primitive `p ^ α`-th root of unity `ω` (`p.Prime`, `0 < α`)
and `1 ≤ m t ≤ p ^ α - 1`, then each `j * p ^ (α - 1)` (`1 ≤ j ≤ p - 1`) occurs `b₀` times
among `m`, `0 ≤ b₀`, and if `1 ≤ b₀` then `(p - 1) * b₀ ≤ r` with equality only when every
`m t` equals `j * p ^ (α - 1)` for some `1 ≤ j ≤ p - 1`. -/
theorem zero_sum_prime_pow_coeff {p α r : ℕ} (hp : p.Prime) (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (p ^ α)) (b₀ : ℤ) (m : Fin r → ℕ)
    (hm : ∀ t, 1 ≤ m t ∧ m t ≤ p ^ α - 1)
    (hsum : (b₀ : ℂ) + ∑ t : Fin r, ω ^ m t = 0) :
    (∀ j : ℕ, 1 ≤ j → j ≤ p - 1 →
      (((Finset.univ.filter fun t : Fin r ↦ m t = j * p ^ (α - 1)).card : ℕ) : ℤ) = b₀) ∧
    0 ≤ b₀ ∧
    (1 ≤ b₀ → ((p - 1 : ℕ) : ℤ) * b₀ ≤ (r : ℤ)) ∧
    (1 ≤ b₀ → ((p - 1 : ℕ) : ℤ) * b₀ = (r : ℤ) →
      ∀ t : Fin r, ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 1 ∧ m t = j * p ^ (α - 1)) := by
  let P : ℤ[X] := C b₀ + ∑ t : Fin r, C (1 : ℤ) * X ^ m t
  have hP_eval : Polynomial.aeval ω P = 0 := by
    simpa [P, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_intCast] using hsum
  obtain ⟨Ψ, hΨ⟩ := cyclotomic_dvd_int_of_aeval_zero (pow_pos hp.pos α) hω P hP_eval
  have hcount : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 →
      (((Finset.univ.filter fun t : Fin r ↦ m t = j * p ^ (α - 1)).card : ℕ) : ℤ) = b₀ := by
    intro j hj₁ hj₂
    have hc := coeff_prime_pow_sum_eq_of_cyclotomic_mul hp hα b₀ (fun _ ↦ 1) m hm hΨ hj₂
    have hpow_ne : j * p ^ (α - 1) ≠ 0 := Nat.ne_of_gt (mul_pos hj₁ (pow_pos hp.pos (α - 1)))
    have hcard_coeff : P.coeff (j * p ^ (α - 1)) =
        (((Finset.univ.filter fun t : Fin r ↦ m t = j * p ^ (α - 1)).card : ℕ) : ℤ) := by
      rw [Finset.card_filter]
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, hpow_ne, ↓reduceIte,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]
    exact hcard_coeff.symm.trans hc
  have hb₀_nonneg : 0 ≤ b₀ := by
    have := hcount 1 le_rfl (Nat.le_sub_of_add_le (by linarith [hp.two_le])); omega
  let A : ℕ → Finset (Fin r) := fun j ↦ Finset.univ.filter fun t : Fin r ↦ m t = j * p ^ (α - 1)
  have hdisj : Set.Pairwise (Finset.Icc 1 (p - 1) : Set ℕ) (fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)) :=
    fun j₁ _ j₂ _ hne ↦ Finset.disjoint_filter.mpr fun t _ ht₁ ht₂ ↦
      hne (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (α - 1)) (ht₁.symm.trans ht₂))
  let U : Finset (Fin r) := (Finset.Icc 1 (p - 1)).biUnion A
  have hU_card : (U.card : ℤ) = ((p - 1 : ℕ) : ℤ) * b₀ := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    have hterm : ∑ j ∈ Finset.Icc 1 (p - 1), ((A j).card : ℤ) =
        ∑ _j ∈ Finset.Icc 1 (p - 1), b₀ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact hcount j hj.1 hj.2
    rw [hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hU_le : U.card ≤ r := (Finset.card_le_univ U).trans_eq (Fintype.card_fin r)
  refine ⟨hcount, hb₀_nonneg, fun _ ↦ by omega, fun _ heq t ↦ ?_⟩
  have hU_eq_card : U.card = (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hj, hmt⟩ := Finset.mem_biUnion.mp
    ((Finset.eq_univ_of_card U hU_eq_card).symm ▸ Finset.mem_univ t)
  rw [Finset.mem_Icc] at hj
  exact ⟨j, hj.1, hj.2, (Finset.mem_filter.mp hmt).2⟩

end ZeroSum

/-! ### 4. Spectral Obstruction Lemma -/

section SpectralObstruction

/-- **General spectral obstruction**: if `p.Prime`, `4 + b - a ≠ 0`, `b * p = (4 + b - a) * c₀`,
`¬ p ∣ c₀`, and `circulantQuarticGraph n k ℓ` has an `(a, b)`-regular set, then `p ∣ n` and for
every primitive `p ^ (n.factorization p)`-th root of unity `ω`, some nontrivial quotient
eigenvalue `λ_j` vanishes. -/
theorem exists_eig_eq_zero_of_hasRegularSet_general {n p a b c₀ : ℕ} [NeZero n]
    (hp : p.Prime) (h4 : 4 + (b : ℤ) - a ≠ 0) (hmul : (b : ℤ) * p = (4 + (b : ℤ) - a) * c₀)
    (hc₀ : ¬ p ∣ c₀) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b) :
    p ∣ n ∧
      ∀ {ω : ℂ}, IsPrimitiveRoot ω (p ^ n.factorization p) →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ p ^ n.factorization p - 1 ∧
          ((b : ℤ) - a : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) +
            (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) = 0 := by
  classical
  obtain ⟨C, hC⟩ := hhas
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      (Cfin : Set (Multiplicative (ZMod n))) := by rwa [Set.Finite.coe_toFinset]
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have hC' :
      (SimpleGraph.mulCayley (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))))
        |>.IsProperRegularSet a b (Cfin : Set (Multiplicative (ZMod n))) := by
    simpa [circulantQuarticGraph_def, circulantQuarticSet_def] using hCfin
  have hid := card_mul_eq_zmod (one_notMem_circulantQuarticFinset_of_card_eq_four hcard4)
    (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hC'
  rw [hcard4] at hid; push_cast at hid
  have hmul_z : ((Cfin.card * p : ℕ) : ℤ) = ((c₀ * n : ℕ) : ℤ) := by
    have hprod : (4 + (b : ℤ) - a) * (((Cfin.card * p : ℕ) : ℤ) - ((c₀ * n : ℕ) : ℤ)) = 0 := by
      push_cast
      calc (4 + (b : ℤ) - a) * ((Cfin.card : ℤ) * p - (c₀ : ℤ) * n)
          = ((Cfin.card : ℤ) * (4 + (b : ℤ) - a)) * p - ((4 + (b : ℤ) - a) * c₀) * n := by ring
        _ = ((b : ℤ) * n) * p - ((b : ℤ) * p) * n := by rw [hid, ← hmul]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h4)
  have hcard_p : Cfin.card * p = c₀ * n := by exact_mod_cast hmul_z
  have hpn : p ∣ n := (hp.dvd_mul.mp ⟨Cfin.card, by rw [← hcard_p, mul_comm]⟩).resolve_left hc₀
  refine ⟨hpn, fun {ω} hω ↦ ?_⟩
  set α : ℕ := n.factorization p
  have hα : 0 < α := hp.factorization_pos_of_dvd (NeZero.ne n) hpn
  by_contra hnone; push Not at hnone
  obtain ⟨_, hpα_dvd, _⟩ :=
    cosetCount_quartic_eq_div_of_forall_eig_ne_zero hp hα (Nat.ordProj_dvd n p) hreg hCfin hω hnone
  have hdvd_mul : p ^ (α + 1) ∣ c₀ * n := by
    rw [← hcard_p, pow_succ]; exact Nat.mul_dvd_mul_right hpα_dvd p
  exact Nat.pow_succ_factorization_not_dvd (NeZero.ne n) hp
    (((hp.coprime_iff_not_dvd.mpr hc₀).pow_left (α + 1)).dvd_of_dvd_mul_left hdvd_mul)

private lemma obstruction_table_row {n a b p : ℕ} (c₀ : ℕ) {d : ℤ} [NeZero n] {k ℓ : ℤ}
    (hp : p.Prime) (h4 : 4 + (b : ℤ) - a ≠ 0) (hmul : (b : ℤ) * p = (4 + (b : ℤ) - a) * c₀)
    (hc₀ : ¬ p ∣ c₀) (hd : (b : ℤ) - a = d)
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b) :
    p ∣ n ∧ ∀ {ω : ℂ}, IsPrimitiveRoot ω (p ^ n.factorization p) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ p ^ n.factorization p - 1 ∧
        (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) = 0 := by
  have h := exists_eig_eq_zero_of_hasRegularSet_general (c₀ := c₀) hp h4 hmul hc₀ hreg hhas
  refine ⟨h.1, fun hω ↦ ?_⟩
  obtain ⟨j, hj₁, hj₂, hl⟩ := h.2 hω
  exact ⟨j, hj₁, hj₂, by push_cast at hl ⊢; rw [← hd]; push_cast; exact hl⟩

/-- **Five-pair spectral obstruction table**: for
`(a, b) ∈ {(1, 3), (3, 1), (0, 2), (2, 1), (1, 2)}` with associated `(p, d, c₀)`, if
`circulantQuarticGraph n k ℓ` admits an `(a, b)`-regular set, then `p ∣ n` and for every primitive
`p ^ (n.factorization p)`-th root of unity `ω`, some nontrivial `λ_j` vanishes. -/
theorem exists_eig_eq_zero_of_hasRegularSet_table {n a b p : ℕ} {d : ℤ} {c₀ : ℕ} [NeZero n]
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (htab : (a = 1 ∧ b = 3 ∧ p = 2 ∧ d = 2 ∧ c₀ = 1) ∨
      (a = 3 ∧ b = 1 ∧ p = 2 ∧ d = -2 ∧ c₀ = 1) ∨
      (a = 0 ∧ b = 2 ∧ p = 3 ∧ d = 2 ∧ c₀ = 1) ∨
      (a = 2 ∧ b = 1 ∧ p = 3 ∧ d = -1 ∧ c₀ = 1) ∨
      (a = 1 ∧ b = 2 ∧ p = 5 ∧ d = 1 ∧ c₀ = 2))
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet a b) :
    p ∣ n ∧
      ∀ {ω : ℂ}, IsPrimitiveRoot ω (p ^ n.factorization p) →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ p ^ n.factorization p - 1 ∧
          (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) = 0 := by
  rcases htab with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact obstruction_table_row 1 Nat.prime_two (by decide) (by decide) (by decide) (by norm_num)
      hreg hhas
  · exact obstruction_table_row 1 Nat.prime_two (by decide) (by decide) (by decide) (by norm_num)
      hreg hhas
  · exact obstruction_table_row 1 Nat.prime_three (by decide) (by decide) (by decide) (by norm_num)
      hreg hhas
  · exact obstruction_table_row 1 Nat.prime_three (by decide) (by decide) (by decide) (by norm_num)
      hreg hhas
  · exact obstruction_table_row 2 (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
      (by norm_num) hreg hhas

end SpectralObstruction

/-! ### 5. Coset-Union Constructions -/

section CosetUnionConstructions

private lemma countP_map_add_four {q : ℕ} (r x₁ x₂ x₃ x₄ : ZMod q) (R : Finset (ZMod q)) :
    (({x₁, x₂, x₃, x₄} : Multiset (ZMod q)).map (r + ·)).countP (· ∈ R) =
      (if r + x₁ ∈ R then 1 else 0) + (if r + x₂ ∈ R then 1 else 0) +
        (if r + x₃ ∈ R then 1 else 0) + (if r + x₄ ∈ R then 1 else 0) := by
  have h : ({x₁, x₂, x₃, x₄} : Multiset (ZMod q)) = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ x₄ ::ₘ 0 := rfl
  rw [h]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons, Multiset.countP_zero,
    zero_add]; ring

/-- **General coset-union regularity criterion**: if `q ∣ n`,
`R : Finset (ZMod q)` is nonempty and proper, and every `r : ZMod q` has `a` (if `r ∈ R`) or `b`
(if `r ∉ R`) elements of `r + {(k : ZMod q), -k, ℓ, -ℓ}` in `R`, then
`{g | ZMod.castHom hq (ZMod q) g.toAdd ∈ R}` is `(a, b)`-regular. -/
theorem isProperRegularSet_cosetUnion {n q a b : ℕ} [NeZero n] (hq : q ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (R : Finset (ZMod q)) (hR_ne : R.Nonempty) (hR_nu : (R : Set (ZMod q)) ≠ Set.univ)
    (hcount : ∀ r : ZMod q,
      (({(k : ZMod q), -(k : ZMod q), (ℓ : ZMod q), -(ℓ : ZMod q)} :
          Multiset (ZMod q)).map (r + ·)).countP (· ∈ R) =
        if r ∈ R then a else b) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet a b
      {g : Multiplicative (ZMod n) | ZMod.castHom hq (ZMod q) g.toAdd ∈ R} := by
  classical
  let Cfin : Finset (Multiplicative (ZMod n)) :=
    Finset.univ.filter fun g ↦ ZMod.castHom hq (ZMod q) g.toAdd ∈ R
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) =
      {g : Multiplicative (ZMod n) | ZMod.castHom hq (ZMod q) g.toAdd ∈ R} := by
    ext g; simp only [Cfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [← hCcoe, SimpleGraph.isProperRegularSet_iff_finset]
  have hmem_cast : ∀ z : ℤ, ZMod.castHom hq (ZMod q) (circulantGen n z).toAdd = (z : ZMod q) :=
    fun z ↦ by simp [circulantGen_def]
  obtain ⟨r₀, hr₀⟩ := hR_ne; obtain ⟨z₀, hz₀⟩ := ZMod.intCast_surjective r₀
  have hC_ne : Cfin.Nonempty := ⟨circulantGen n z₀, by
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, hmem_cast, hz₀, hr₀]⟩
  have hC_nu : Cfin ≠ Finset.univ := by
    have hex : ∃ r₁ : ZMod q, r₁ ∉ R := by
      by_contra hall; push Not at hall; exact hR_nu (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨r₁, hr₁⟩ := hex; obtain ⟨z₁, hz₁⟩ := ZMod.intCast_surjective r₁
    intro huniv
    have hmem : circulantGen n z₁ ∈ Cfin := huniv ▸ Finset.mem_univ _
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, hmem_cast, hz₁] at hmem
    exact hr₁ hmem
  obtain ⟨hrange, hginj⟩ := quartic_fin4_bij hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
    one_notMem_circulantQuarticFinset_of_card_eq_four
      (circulantQuarticGraph_isRegularOfDegree_iff.mp hreg)
  have hnb_card : ∀ v : Multiplicative (ZMod n),
      #((circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin) =
        (({(k : ZMod q), -(k : ZMod q), (ℓ : ZMod q), -(ℓ : ZMod q)} :
            Multiset (ZMod q)).map (ZMod.castHom hq (ZMod q) v.toAdd + ·)).countP (· ∈ R) := by
    intro v
    let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ v * circulantGen n (![k, -k, ℓ, -ℓ] t)
    have hnb : (circulantQuarticGraph n k ℓ).neighborFinset v =
        (circulantQuarticFinset n k ℓ).image (v * ·) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, circulantQuarticGraph_def, circulantQuarticSet_def,
        SimpleGraph.mulCayley_adj_iff_mem_of_symm h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs),
        Finset.mem_coe, Finset.mem_image]
      exact ⟨fun h ↦ ⟨v⁻¹ * w, h, mul_inv_cancel_left v w⟩,
        fun ⟨s, hs, hsw⟩ ↦ by simpa [← hsw] using hs⟩
    have hinter : (circulantQuarticGraph n k ℓ).neighborFinset v ∩ Cfin =
        (Finset.univ.filter fun t : Fin 4 ↦ f t ∈ Cfin).image f := by
      have hnb_img : (circulantQuarticGraph n k ℓ).neighborFinset v = Finset.univ.image f := by
        rw [hnb, ← hrange, Finset.image_image]; rfl
      ext w
      simp only [Finset.mem_inter, hnb_img, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨⟨t, ht⟩, hwC⟩ ↦ ⟨t, ht ▸ hwC, ht⟩, fun ⟨t, htC, ht⟩ ↦ ⟨⟨t, ht⟩, ht ▸ htC⟩⟩
    rw [hinter, Finset.card_image_of_injective _ (fun t₁ t₂ ht ↦ hginj (mul_left_cancel ht)),
      Finset.card_filter, Fin.sum_univ_four, countP_map_add_four]
    have hf_mem : ∀ t : Fin 4, (f t ∈ Cfin) ↔
        ZMod.castHom hq (ZMod q) v.toAdd +
          (![(k : ZMod q), -(k : ZMod q), (ℓ : ZMod q), -(ℓ : ZMod q)] t) ∈ R := fun t ↦ by
      simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, f, toAdd_mul, map_add,
        hmem_cast]
      fin_cases t <;> simp
    simp only [hf_mem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨hC_ne, hC_nu, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hvR : ZMod.castHom hq (ZMod q) v.toAdd ∈ R := by
      simpa only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    rw [hnb_card v, hcount (ZMod.castHom hq (ZMod q) v.toAdd),
      ite_eq_left_iff.mpr (fun h ↦ absurd hvR h)]
  · have hvR : ZMod.castHom hq (ZMod q) v.toAdd ∉ R := by
      simpa only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    rw [hnb_card v, hcount (ZMod.castHom hq (ZMod q) v.toAdd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvR)]

private lemma ne_univ_of_notMem {q : ℕ} {R : Finset (ZMod q)} (x : ZMod q) (hx : x ∉ R) :
    (R : Set (ZMod q)) ≠ Set.univ := fun h ↦ by
  have hmem : x ∈ (R : Set (ZMod q)) := h ▸ Set.mem_univ x
  exact hx (Finset.mem_coe.mp hmem)

private lemma zmod_intCast_of_emod {q : ℕ} {x r : ℤ} (h : x % (q : ℤ) = r) :
    (x : ZMod q) = (r : ZMod q) := by
  have h' : x % ((q : ℕ) : ℤ) = r := h; rw [← ZMod.intCast_mod x q, h']

private lemma zmod_four_of_odd {x : ℤ} (hx : Odd x) : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  rcases (by rcases hx with ⟨m, rfl⟩; omega : x % 4 = 1 ∨ x % 4 = 3) with h1 | h3
  · exact Or.inl (by simpa using zmod_intCast_of_emod (q := 4) h1)
  · exact Or.inr (by simpa using zmod_intCast_of_emod (q := 4) h3)

/-- Concrete `(0, 2)`-regular coset-union witness for `3 ∣ n` and `k ≡ ℓ ≡ 1 (mod 3)`. -/
theorem isProperRegularSet_zero_two_cosetUnion {n : ℕ} [NeZero n] (h3 : 3 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 3 = 1) (hℓ : ℓ % 3 = 1) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 0 2
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h3 (ZMod 3) g.toAdd ∈ ({0} : Finset (ZMod 3))} := by
  refine isProperRegularSet_cosetUnion h3 hreg ({0} : Finset (ZMod 3)) ⟨0, by simp⟩
    (ne_univ_of_notMem 1 (by decide)) fun r ↦ ?_
  rw [show (k : ZMod 3) = 1 by simpa using zmod_intCast_of_emod (q := 3) hk,
    show (ℓ : ZMod 3) = 1 by simpa using zmod_intCast_of_emod (q := 3) hℓ, countP_map_add_four]
  fin_cases r <;> decide

/-- Concrete `(2, 1)`-regular coset-union witness for `3 ∣ n` and `{k, ℓ} ≡ {1, 0} (mod 3)`. -/
theorem isProperRegularSet_two_one_cosetUnion {n : ℕ} [NeZero n] (h3 : 3 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 2 1
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h3 (ZMod 3) g.toAdd ∈ ({0} : Finset (ZMod 3))} := by
  refine isProperRegularSet_cosetUnion h3 hreg ({0} : Finset (ZMod 3)) ⟨0, by simp⟩
    (ne_univ_of_notMem 1 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four]
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · rw [show (k : ZMod 3) = 1 by simpa using zmod_intCast_of_emod (q := 3) hk,
      show (ℓ : ZMod 3) = 0 by simpa using zmod_intCast_of_emod (q := 3) hℓ]
    fin_cases r <;> decide
  · rw [show (ℓ : ZMod 3) = 1 by simpa using zmod_intCast_of_emod (q := 3) hℓ,
      show (k : ZMod 3) = 0 by simpa using zmod_intCast_of_emod (q := 3) hk]
    fin_cases r <;> decide

/-- Concrete `(1, 2)`-regular coset-union witness for `5 ∣ n` and `{k, ℓ} ≡ {1, 2} (mod 5)`. -/
theorem isProperRegularSet_one_two_cosetUnion {n : ℕ} [NeZero n] (h5 : 5 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 2
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h5 (ZMod 5) g.toAdd ∈ ({0, 1} : Finset (ZMod 5))} := by
  refine isProperRegularSet_cosetUnion h5 hreg ({0, 1} : Finset (ZMod 5)) ⟨0, by simp⟩
    (ne_univ_of_notMem 2 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four]
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · rw [show (k : ZMod 5) = 1 by simpa using zmod_intCast_of_emod (q := 5) hk,
      show (ℓ : ZMod 5) = 2 by simpa using zmod_intCast_of_emod (q := 5) hℓ]
    fin_cases r <;> decide
  · rw [show (ℓ : ZMod 5) = 1 by simpa using zmod_intCast_of_emod (q := 5) hℓ,
      show (k : ZMod 5) = 2 by simpa using zmod_intCast_of_emod (q := 5) hk]
    fin_cases r <;> decide

/-- Concrete `(1, 3)`-regular coset-union witness for `4 ∣ n` with one jump odd and the other
`≡ 2 (mod 4)`. -/
theorem isProperRegularSet_one_three_cosetUnion {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ ℓ % 4 = 2) ∨ (Odd ℓ ∧ k % 4 = 2)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 3
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h4 (ZMod 4) g.toAdd ∈ ({0, 1} : Finset (ZMod 4))} := by
  refine isProperRegularSet_cosetUnion h4 hreg ({0, 1} : Finset (ZMod 4)) ⟨0, by simp⟩
    (ne_univ_of_notMem 2 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four]
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · rw [show (ℓ : ZMod 4) = 2 by simpa using zmod_intCast_of_emod (q := 4) hℓ]
    rcases zmod_four_of_odd hk with hkZ | hkZ <;> rw [hkZ] <;> fin_cases r <;> decide
  · rw [show (k : ZMod 4) = 2 by simpa using zmod_intCast_of_emod (q := 4) hk]
    rcases zmod_four_of_odd hℓ with hℓZ | hℓZ <;> rw [hℓZ] <;> fin_cases r <;> decide

/-- Concrete `(3, 1)`-regular coset-union witness for `4 ∣ n` with one jump odd and the other
`≡ 0 (mod 4)`. -/
theorem isProperRegularSet_three_one_cosetUnion {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hkl : (Odd k ∧ ℓ % 4 = 0) ∨ (Odd ℓ ∧ k % 4 = 0)) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 3 1
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h4 (ZMod 4) g.toAdd ∈ ({0, 1} : Finset (ZMod 4))} := by
  refine isProperRegularSet_cosetUnion h4 hreg ({0, 1} : Finset (ZMod 4)) ⟨0, by simp⟩
    (ne_univ_of_notMem 2 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four]
  rcases hkl with ⟨hk, hℓ⟩ | ⟨hℓ, hk⟩
  · rw [show (ℓ : ZMod 4) = 0 by simpa using zmod_intCast_of_emod (q := 4) hℓ]
    rcases zmod_four_of_odd hk with hkZ | hkZ <;> rw [hkZ] <;> fin_cases r <;> decide
  · rw [show (k : ZMod 4) = 0 by simpa using zmod_intCast_of_emod (q := 4) hk]
    rcases zmod_four_of_odd hℓ with hℓZ | hℓZ <;> rw [hℓZ] <;> fin_cases r <;> decide

end CosetUnionConstructions

/-! ### 6. Prime-2 Eigenvalue Nonvanishing -/

section PrimeTwoNonvanishing

private lemma odd_natAbs_of_odd' {x : ℤ} (hx : Odd x) : Odd x.natAbs := by
  have hx2 : x % 2 = 1 := Int.odd_iff.mp hx
  rcases Int.natAbs_eq x with h | h <;> rw [Nat.odd_iff] <;> omega

private lemma even_natAbs_of_even' {x : ℤ} (hx : Even x) : Even x.natAbs := by
  have hx2 : x % 2 = 0 := Int.even_iff.mp hx
  rcases Int.natAbs_eq x with h | h <;> rw [Nat.even_iff] <;> omega

private lemma zpow_add_zpow_neg_eq_natAbs' {z : ℂ} (x : ℤ) :
    z ^ x + z ^ (-x) = z ^ x.natAbs + (z ^ x.natAbs)⁻¹ := by
  rcases Int.natAbs_eq x with hx | hx
  · conv_lhs => rw [hx, zpow_natCast, zpow_neg, zpow_natCast]
  · conv_lhs => rw [hx, neg_neg, zpow_neg, zpow_natCast, add_comm]

private lemma pair_sum_zero_of_sq_eq_neg_one' {z : ℂ} (hz2 : z ^ 2 = -1) {m : ℕ} (hm : Odd m) :
    z ^ m + (z ^ m)⁻¹ = 0 := by
  obtain ⟨r, rfl⟩ := hm
  have hz_inv : z⁻¹ = -z := inv_eq_of_mul_eq_one_right (by calc z * -z = -(z ^ 2) := by ring
    _ = 1 := by rw [hz2, neg_neg])
  have hneg_inv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
  rw [pow_add, pow_mul, hz2, pow_one, mul_inv, hneg_inv, hz_inv]; ring

/-- **Prime-2 eigenvalue nonvanishing**: for `α ≥ 1`, a primitive `2 ^ α`-th
root of unity `ω`, `d ∈ {2, -2}`, odd `k`, and `ℓ : ℤ`, the nontrivial eigenvalues `λ_j`
(`1 ≤ j ≤ 2 ^ α - 1`) are nonzero in cases (a), (b), and (c). -/
theorem two_pow_eig_ne_zero {α : ℕ} (hα : 1 ≤ α) {ω : ℂ} (hω : IsPrimitiveRoot ω (2 ^ α))
    {d : ℤ} (hd : d = 2 ∨ d = -2) {k ℓ : ℤ} (hk : Odd k)
    (hcase :
      Odd ℓ ∨
      (Even ℓ ∧ α = 1) ∨
      (Even ℓ ∧ 2 ≤ α ∧ ((d = 2 ∧ (4 : ℤ) ∣ ℓ) ∨ (d = -2 ∧ ℓ % 4 = 2)))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ α - 1 →
      (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  intro j hj₁ hj₂
  have hk_nat : Odd k.natAbs := odd_natAbs_of_odd' hk
  have hrew : (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) =
      (d : ℂ) + (ω ^ j) ^ k.natAbs + ((ω ^ j) ^ k.natAbs)⁻¹ +
        (ω ^ j) ^ ℓ.natAbs + ((ω ^ j) ^ ℓ.natAbs)⁻¹ := by
    linear_combination zpow_add_zpow_neg_eq_natAbs' (z := ω ^ j) k +
      zpow_add_zpow_neg_eq_natAbs' (z := ω ^ j) ℓ
  rw [hrew]
  rcases Nat.lt_trichotomy α 2 with hα1 | rfl | hα3
  · have hα_eq : α = 1 := by omega
    subst hα_eq
    have hj_eq : j = 1 := by omega
    subst hj_eq
    have hω_neg : ω = -1 := (sq_eq_one_iff.mp (by simpa using hω.pow_eq_one)).resolve_left
      ((by simpa using hω : IsPrimitiveRoot ω 2).ne_one one_lt_two)
    rw [pow_one, hω_neg, hk_nat.neg_one_pow]
    rcases hcase with hℓ_odd | ⟨hℓ_even, _⟩ | ⟨_, h2, _⟩
    · rw [(odd_natAbs_of_odd' hℓ_odd).neg_one_pow]; rcases hd with rfl | rfl <;> norm_num
    · rw [(even_natAbs_of_even' hℓ_even).neg_one_pow]; rcases hd with rfl | rfl <;> norm_num
    · omega
  · have hω4 : ω ^ 4 = 1 := by simpa using hω.pow_eq_one
    have hω2 : ω ^ 2 = -1 := (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hω4)).resolve_left
      ((by simpa using hω : IsPrimitiveRoot ω 4).pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num))
    rcases (by omega : j = 2 ∨ j = 1 ∨ j = 3) with rfl | hj13
    · rw [hω2, hk_nat.neg_one_pow]
      rcases hcase with hℓ_odd | ⟨_, h1⟩ | ⟨hℓ_even, _, _⟩
      · rw [(odd_natAbs_of_odd' hℓ_odd).neg_one_pow]; rcases hd with rfl | rfl <;> norm_num
      · omega
      · rw [(even_natAbs_of_even' hℓ_even).neg_one_pow]; rcases hd with rfl | rfl <;> norm_num
    · have hz2 : (ω ^ j) ^ 2 = -1 := by
        rcases hj13 with rfl | rfl
        · simpa using hω2
        · calc (ω ^ 3) ^ 2 = (ω ^ 2) ^ 3 := by ring
            _ = -1 := by rw [hω2]; norm_num
      have hz4 : (ω ^ j) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hz2]; norm_num
      rw [add_assoc (d : ℂ) _ _, pair_sum_zero_of_sq_eq_neg_one' hz2 hk_nat, add_zero]
      rcases hcase with hℓ_odd | ⟨_, h1⟩ | ⟨_, _, hdl⟩
      · rw [add_assoc (d : ℂ) _ _, pair_sum_zero_of_sq_eq_neg_one' hz2 (odd_natAbs_of_odd' hℓ_odd),
          add_zero]
        rcases hd with rfl | rfl <;> norm_num
      · omega
      · rcases hdl with ⟨rfl, h4ℓ⟩ | ⟨rfl, hℓ2⟩
        · obtain ⟨q, hq⟩ : 4 ∣ ℓ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h4ℓ
          rw [hq, pow_mul, hz4, one_pow]; norm_num
        · have hmod : ℓ.natAbs % 4 = 2 := by rcases Int.natAbs_eq ℓ with h | h <;> omega
          have hpow : (ω ^ j) ^ ℓ.natAbs = -1 := by
            rw [← Nat.div_add_mod ℓ.natAbs 4, pow_add, pow_mul, hz4, one_pow, one_mul, hmod, hz2]
          rw [hpow]; norm_num
  · rcases hcase with hℓ_odd | ⟨_, h1⟩ | ⟨_, _, hdl⟩
    · exact add_paired_pow_ne_zero_of_odd_odd hα3 hω (Or.symm hd) ⟨hj₁, hj₂⟩ hk_nat
        (odd_natAbs_of_odd' hℓ_odd)
    · omega
    · rcases hdl with ⟨rfl, h4ℓ⟩ | ⟨rfl, hℓ2⟩
      · exact two_add_paired_pow_ne_zero_of_odd_four_dvd hα3 hω ⟨hj₁, hj₂⟩ hk_nat
          (by simpa using Int.natAbs_dvd_natAbs.mpr h4ℓ)
      · have hmod : ℓ.natAbs % 4 = 2 := by rcases Int.natAbs_eq ℓ with h | h <;> omega
        exact fun h ↦ neg_two_add_paired_pow_ne_zero_of_odd_mod_four_eq_two hα3 hω ⟨hj₁, hj₂⟩
          hk_nat hmod (by push_cast at h ⊢; exact h)

/-- `padicValNat`-based formulation of `two_pow_eig_ne_zero` matching `β = v_2(ℓ)` for nonzero
`ℓ : ℤ`. -/
theorem two_pow_eig_ne_zero_padicVal {α : ℕ} (hα : 1 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {d : ℤ} (hd : d = 2 ∨ d = -2) {k ℓ : ℤ} (hk : Odd k)
    (hℓ_ne : ℓ ≠ 0)
    (hcase :
      Odd ℓ ∨
      (Even ℓ ∧ α = 1) ∨
      (Even ℓ ∧ 2 ≤ α ∧
        ((d = 2 ∧ 2 ≤ padicValNat 2 ℓ.natAbs) ∨
         (d = -2 ∧ padicValNat 2 ℓ.natAbs = 1)))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ α - 1 →
      (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  have hℓ_nat_ne : ℓ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hℓ_ne
  refine two_pow_eig_ne_zero hα hω hd hk ?_
  rcases hcase with hℓ_odd | ⟨hℓ_even, h1⟩ | ⟨hℓ_even, h2, hdl⟩
  · exact Or.inl hℓ_odd
  · exact Or.inr (Or.inl ⟨hℓ_even, h1⟩)
  · refine Or.inr (Or.inr ⟨hℓ_even, h2, ?_⟩)
    rcases hdl with ⟨rfl, hval⟩ | ⟨rfl, hval⟩
    · left; refine ⟨rfl, ?_⟩
      rw [Nat.padicValNat_def] at hval
      exact Int.natCast_dvd.mpr
        ((Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hℓ_nat_ne).mpr hval)
    · right; refine ⟨rfl, ?_⟩
      rw [Nat.padicValNat_def] at hval
      have h2_dvd : 2 ∣ ℓ.natAbs := even_iff_two_dvd.mp (even_natAbs_of_even' hℓ_even)
      have h4_ndvd : ¬ 2 ^ 2 ∣ ℓ.natAbs := fun h4 ↦ by
        have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hℓ_nat_ne).mp h4; omega
      rcases Int.natAbs_eq ℓ with h | h <;> omega

end PrimeTwoNonvanishing

/-! ### 7. Odd-Prime Eigenvalue Nonvanishing -/

section OddPrimeNonvanishing

private lemma mod_toNat_ne_zero_of_not_dvd {p α j : ℕ} (hp : p.Prime)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ p ^ α - 1) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    (((j : ℤ) * x) % ((p ^ α : ℕ) : ℤ)).toNat ≠ 0 := by
  intro h0
  have hnn : 0 ≤ ((j : ℤ) * x) % ((p ^ α : ℕ) : ℤ) :=
    Int.emod_nonneg _ (Nat.cast_pos.mpr (pow_pos hp.pos α)).ne'
  have hdvd : ((p ^ α : ℕ) : ℤ) ∣ (j : ℤ) * x := Int.dvd_of_emod_eq_zero (by omega)
  have hcop : IsCoprime ((p ^ α : ℕ) : ℤ) x :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).pow_left
  have hle : p ^ α ≤ j :=
    Nat.le_of_dvd hj₁ (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right hdvd))
  have hpos : 0 < p ^ α := pow_pos hp.pos α
  omega

private lemma eig_eq_mod_terms {p α : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α))
    (d k ℓ : ℤ) (j : ℕ) :
    let u : ℕ := (((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ)).toNat
    let v : ℕ := (((j : ℤ) * ℓ) % ((p ^ α : ℕ) : ℤ)).toNat
    u < p ^ α ∧ v < p ^ α ∧
      (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) =
        (d : ℂ) + (ω ^ u + if u = 0 then ω ^ 0 else ω ^ (p ^ α - u)) +
          (ω ^ v + if v = 0 then ω ^ 0 else ω ^ (p ^ α - v)) := by
  intro u v
  have hm0 : 0 < p ^ α := pow_pos hp.pos α
  have hω_pow : ω ^ (p ^ α) = 1 := hω.pow_eq_one
  have hω_ne : ω ≠ 0 := hω.ne_zero hm0.ne'
  have hωm : ω ^ ((p ^ α : ℕ) : ℤ) = 1 := by rw [zpow_natCast, hω_pow]
  have hpair : ∀ x : ℤ, let w : ℕ := (((j : ℤ) * x) % ((p ^ α : ℕ) : ℤ)).toNat
      w < p ^ α ∧ (ω ^ j) ^ x + (ω ^ j) ^ (-x) = ω ^ w + if w = 0 then ω ^ 0 else ω ^ (p ^ α - w) :=
    fun x ↦ by
      intro w
      have hw_cast : (w : ℤ) = ((j : ℤ) * x) % ((p ^ α : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr hm0).ne')
      have hw_lt : w < p ^ α := by
        have hlt := Int.emod_lt_of_pos ((j : ℤ) * x) (Nat.cast_pos.mpr hm0); omega
      have hpow_w : (ω ^ j) ^ x = ω ^ w := by
        have hdiv : (j : ℤ) * x = ((p ^ α : ℕ) : ℤ) * (((j : ℤ) * x) / ((p ^ α : ℕ) : ℤ)) +
            (w : ℤ) := by rw [hw_cast, Int.mul_ediv_add_emod]
        rw [← zpow_natCast ω j, ← zpow_mul]
        conv_lhs => rw [hdiv, zpow_add₀ hω_ne, zpow_mul, hωm, one_zpow, one_mul, zpow_natCast]
      refine ⟨hw_lt, ?_⟩
      rw [zpow_neg, hpow_w]
      split_ifs with hw0
      · simp [hw0]
      · congr 1
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.add_sub_cancel' hw_lt.le, hω_pow])
  obtain ⟨hu_lt, hu_eq⟩ := hpair k; obtain ⟨hv_lt, hv_eq⟩ := hpair ℓ
  exact ⟨hu_lt, hv_lt, by linear_combination hu_eq + hv_eq⟩

private lemma dvd_of_mod_dvd_prime_pow_sub_one {p α j : ℕ} (hp : p.Prime)
    {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) (e : ℕ)
    (he : (((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ)).toNat = e * p ^ (α - 1)) :
    p ^ (α - 1) ∣ j := by
  have hnn : 0 ≤ ((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ) :=
    Int.emod_nonneg _ (Nat.cast_pos.mpr (pow_pos hp.pos α)).ne'
  have hmod_dvd : ((p ^ (α - 1) : ℕ) : ℤ) ∣ ((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn, he]; exact ⟨(e : ℤ), by push_cast; ring⟩
  have hdvd_jk : ((p ^ (α - 1) : ℕ) : ℤ) ∣ (j : ℤ) * k := by
    rw [← Int.mul_ediv_add_emod ((j : ℤ) * k) ((p ^ α : ℕ) : ℤ)]
    exact dvd_add (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.sub_le α 1))) _) hmod_dvd
  have hcop : IsCoprime ((p ^ (α - 1) : ℕ) : ℤ) k :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hk).pow_left
  exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right hdvd_jk)

private lemma eig_sum_four_of_ne_zero {p α : ℕ} (hp : p.Prime) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (p ^ α)) {d k ℓ : ℤ} {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ p ^ α - 1) (hk : ¬ (p : ℤ) ∣ k) (hℓ : ¬ (p : ℤ) ∣ ℓ)
    (hzero : (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) = 0) :
    let u : ℕ := (((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ)).toNat
    let v : ℕ := (((j : ℤ) * ℓ) % ((p ^ α : ℕ) : ℤ)).toNat
    let ms : Fin 4 → ℕ := ![u, p ^ α - u, v, p ^ α - v]
    (∀ t : Fin 4, 1 ≤ ms t ∧ ms t ≤ p ^ α - 1) ∧ (d : ℂ) + ∑ t : Fin 4, ω ^ ms t = 0 := by
  intro u v ms
  obtain ⟨hu_lt, hv_lt, hlam⟩ := eig_eq_mod_terms hp hω d k ℓ j
  have hu0 : u ≠ 0 := mod_toNat_ne_zero_of_not_dvd hp hj₁ hj₂ hk
  have hv0 : v ≠ 0 := mod_toNat_ne_zero_of_not_dvd hp hj₁ hj₂ hℓ
  refine ⟨fun t ↦ by fin_cases t <;> dsimp [ms] <;> omega, ?_⟩
  rw [hlam, ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)] at hzero
  simp only [ms, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination hzero

private lemma odd_prime_eig_ne_zero_neg {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 0 < α)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) {d k ℓ : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) (hℓ : ¬ (p : ℤ) ∣ ℓ) (hd : d < 0)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ p ^ α - 1) :
    (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  intro hzero
  obtain ⟨hms, hsum⟩ := eig_sum_four_of_ne_zero hp hω hj₁ hj₂ hk hℓ hzero
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hc2 := (zero_sum_prime_pow_coeff hp hα hω d _ hms hsum).1 2 (by omega) (by omega)
  omega

private lemma odd_prime_eig_ne_zero_one_dvd {p α : ℕ} (hp : p.Prime) (hα : 0 < α)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) {d k ℓ : ℤ}
    (hpd : (p = 3 ∧ d = 2) ∨ (p = 5 ∧ d = 1)) (hk : ¬ (p : ℤ) ∣ k) (hℓ : (p : ℤ) ∣ ℓ)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ p ^ α - 1) :
    (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  obtain ⟨hu_lt, hv_lt, hlam⟩ := eig_eq_mod_terms hp hω d k ℓ j
  set u : ℕ := (((j : ℤ) * k) % ((p ^ α : ℕ) : ℤ)).toNat
  set v : ℕ := (((j : ℤ) * ℓ) % ((p ^ α : ℕ) : ℤ)).toNat
  have hu0 : u ≠ 0 := mod_toNat_ne_zero_of_not_dvd hp hj₁ hj₂ hk
  by_cases hv0 : v = 0
  · rw [hlam, ite_eq_right_iff.mpr (fun h ↦ absurd h hu0)]
    simp only [hv0, ↓reduceIte, pow_zero]
    intro hzero
    have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (pow_pos hp.pos α).ne'
    have htri : ‖ω ^ u + ω ^ (p ^ α - u)‖ ≤ 2 :=
      (norm_add_le _ _).trans_eq (by rw [norm_pow, norm_pow, hnorm_ω, one_pow, one_pow]; norm_num)
    have heq : ω ^ u + ω ^ (p ^ α - u) = -(((d + 2 : ℤ) : ℂ)) := by
      push_cast; linear_combination hzero
    rw [heq, norm_neg, Complex.norm_intCast] at htri
    rcases hpd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num at htri
  · rw [hlam, ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)]
    intro hzero
    let ms : Fin 4 → ℕ := ![u, p ^ α - u, v, p ^ α - v]
    have hms : ∀ t : Fin 4, 1 ≤ ms t ∧ ms t ≤ p ^ α - 1 := fun t ↦ by
      fin_cases t <;> dsimp [ms] <;> omega
    have hsum : (d : ℂ) + ∑ t : Fin 4, ω ^ ms t = 0 := by
      simp only [ms, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linear_combination hzero
    have hd1 : 1 ≤ d := by rcases hpd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have heq_r : ((p - 1 : ℕ) : ℤ) * d = (4 : ℤ) := by
      rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨e, _, _, he⟩ := (zero_sum_prime_pow_coeff hp hα hω d ms hms hsum).2.2.2 hd1 heq_r 0
    change u = e * p ^ (α - 1) at he
    obtain ⟨q, hq⟩ := dvd_of_mod_dvd_prime_pow_sub_one hp hk e he
    obtain ⟨s, hs⟩ := hℓ
    have hpow : p ^ α = p ^ (α - 1) * p := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'; rw [Nat.succ_sub_one, pow_succ]
    have hdvd_jℓ : ((p ^ α : ℕ) : ℤ) ∣ (j : ℤ) * ℓ :=
      ⟨(q : ℤ) * s, by rw [hq, hs, hpow]; push_cast; ring⟩
    exact hv0 (by dsimp only [v]; rw [Int.emod_eq_zero_of_dvd hdvd_jℓ]; rfl)

private lemma odd_prime_eig_ne_zero_five_modEq {α : ℕ} (hα : 0 < α)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (5 ^ α)) {k ℓ : ℤ}
    (hk : ¬ (5 : ℤ) ∣ k) (hℓ : ¬ (5 : ℤ) ∣ ℓ) (hkℓ : k ≡ ℓ [ZMOD 5])
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ 5 ^ α - 1) :
    ((1 : ℤ) : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  have hp5 : Nat.Prime 5 := by decide
  intro hzero
  obtain ⟨hms, hsum⟩ := eig_sum_four_of_ne_zero hp5 hω hj₁ hj₂ hk hℓ hzero
  set u : ℕ := (((j : ℤ) * k) % ((5 ^ α : ℕ) : ℤ)).toNat
  set v : ℕ := (((j : ℤ) * ℓ) % ((5 ^ α : ℕ) : ℤ)).toNat
  let ms : Fin 4 → ℕ := ![u, 5 ^ α - u, v, 5 ^ α - v]
  have hz := zero_sum_prime_pow_coeff hp5 hα hω 1 ms hms hsum
  have hne_uv : u ≠ v := fun huv ↦ by
    have hmem : ∀ j₀ : ℕ, 1 ≤ j₀ → j₀ ≤ 3 →
        j₀ * 5 ^ (α - 1) = u ∨ j₀ * 5 ^ (α - 1) = 5 ^ α - u := fun j₀ hj1 hj3 ↦ by
      have hcard : (Finset.univ.filter fun t : Fin 4 ↦ ms t = j₀ * 5 ^ (α - 1)).card = 1 := by
        exact_mod_cast hz.1 j₀ hj1 (by omega)
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.one_pos)
      have hmt := (Finset.mem_filter.mp ht).2
      fin_cases t <;> dsimp only [ms, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hmt
      · exact Or.inl hmt.symm
      · exact Or.inr hmt.symm
      · exact Or.inl (hmt.symm.trans huv.symm)
      · rw [← huv] at hmt; exact Or.inr hmt.symm
    have h1 := hmem 1 (by decide) (by decide)
    have h2 := hmem 2 (by decide) (by decide)
    have h3 := hmem 3 (by decide) (by decide)
    have hpos : 0 < 5 ^ (α - 1) := pow_pos (by decide) (α - 1)
    omega
  obtain ⟨e, _, _, he⟩ := hz.2.2.2 le_rfl (by norm_num) 0
  change u = e * 5 ^ (α - 1) at he
  obtain ⟨q, hq⟩ := dvd_of_mod_dvd_prime_pow_sub_one hp5 hk e he
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hkℓ.symm
  have hpow : 5 ^ α = 5 ^ (α - 1) * 5 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'; rw [Nat.succ_sub_one, pow_succ]
  have hdvd_diff : ((5 ^ α : ℕ) : ℤ) ∣ (j : ℤ) * ℓ - (j : ℤ) * k :=
    ⟨-(q : ℤ) * s, by
      calc (j : ℤ) * ℓ - (j : ℤ) * k = -((j : ℤ) * (k - ℓ)) := by ring
        _ = -((5 ^ (α - 1) : ℕ) : ℤ) * (q : ℤ) * (5 * s) := by rw [hq, hs]; push_cast; ring
        _ = ((5 ^ α : ℕ) : ℤ) * (-(q : ℤ) * s) := by rw [hpow]; push_cast; ring⟩
  have hmod_eq : ((j : ℤ) * k) % ((5 ^ α : ℕ) : ℤ) = ((j : ℤ) * ℓ) % ((5 ^ α : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mpr hdvd_diff
  exact hne_uv (by dsimp only [u, v]; rw [hmod_eq])

/-- **Odd-prime eigenvalue nonvanishing**: for an odd prime `p`, `α ≥ 1`,
primitive `p ^ α`-th root of unity `ω`, and `d, k, ℓ : ℤ`, the nontrivial eigenvalues `λ_j`
(`1 ≤ j ≤ p ^ α - 1`) are nonzero in cases (a), (b), and (c). -/
theorem odd_prime_eig_ne_zero {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 0 < α)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) {d k ℓ : ℤ}
    (hcase :
      (¬ (p : ℤ) ∣ k ∧ ¬ (p : ℤ) ∣ ℓ ∧ d < 0) ∨
      (((p = 3 ∧ d = 2) ∨ (p = 5 ∧ d = 1)) ∧ ¬ (p : ℤ) ∣ k ∧ (p : ℤ) ∣ ℓ) ∨
      (p = 5 ∧ d = 1 ∧ ¬ (5 : ℤ) ∣ k ∧ ¬ (5 : ℤ) ∣ ℓ ∧ k ≡ ℓ [ZMOD 5])) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p ^ α - 1 →
      (d : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) + (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) ≠ 0 := by
  intro j hj₁ hj₂
  rcases hcase with ⟨hk, hℓ, hd⟩ | ⟨hpd, hk, hℓ⟩ | ⟨rfl, rfl, hk, hℓ, hkℓ⟩
  · exact odd_prime_eig_ne_zero_neg hp hp2 hα hω hk hℓ hd hj₁ hj₂
  · exact odd_prime_eig_ne_zero_one_dvd hp hα hω hpd hk hℓ hj₁ hj₂
  · exact odd_prime_eig_ne_zero_five_modEq hα hω hk hℓ hkℓ hj₁ hj₂

end OddPrimeNonvanishing

end Papers.arxiv_2609_09414
