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

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2609_09414.Preliminaries

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Coset Uniformity and Prime-Power Quotient Systems for Circulant Quartic Graphs

This module formalizes coset slices, the quotient circulant matrix identity in `ℤ[ℤ / mℤ]`
and `Fin m → ℚ`, the spectral nonsingularity criterion via the discrete Fourier transform over `ℂ`,
prime-modulus coset uniformity, circulant quartic uniformity corollaries, and prime-power coset
decompositions on `Multiplicative (ZMod n)`, supporting the spectral coset-uniformity machinery of
Section 6 of `submission_revised_v7.tex` (`arXiv:2609.09414v2`).

## Main declarations

* `Papers.arxiv_2609_09414.cosetSlice`, `Papers.arxiv_2609_09414.cosetSlice_def`,
  `Papers.arxiv_2609_09414.mem_cosetSlice`, `Papers.arxiv_2609_09414.cosetSlice_sum_card`,
  `Papers.arxiv_2609_09414.cosetCount`, `Papers.arxiv_2609_09414.cosetCount_def`,
  `Papers.arxiv_2609_09414.cosetShiftCoeff`, `Papers.arxiv_2609_09414.cosetShiftCoeff_def`:
  coset slice definitions and counting API on `Multiplicative (ZMod n)`.
* `Papers.arxiv_2609_09414.circulant_cosetShiftCoeff_mulVec`,
  `Papers.arxiv_2609_09414.cosetCount_eq_const_of_det_ne_zero`,
  `Papers.arxiv_2609_09414.det_circulant_rat_ne_zero_of_forall_aeval_ne_zero`: general quotient
  circulant linear system and DFT nonsingularity criterion.
* `Papers.arxiv_2609_09414.cosetCount_eq_const_prime_of_regularSet`,
  `Papers.arxiv_2609_09414.cosetCount_eq_div_prime_of_regularSet`: prime-modulus coset
  uniformity.
* `Papers.arxiv_2609_09414.cosetCount_quartic_one_dvd`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_not_dvd`: circulant quartic coset uniformity
  corollaries.
* `Papers.arxiv_2609_09414.prop_podd`, `Papers.arxiv_2609_09414.prop_even2`,
  `Papers.arxiv_2609_09414.prop_podd2`: prime-power coset decompositions for `cosetShiftCoeff`.

## Source correspondence

Formalizes the coset-count and quotient spectral uniformity framework underlying Section 6 of
`submission_revised_v7.tex`
(`arXiv:2609.09414v2`), together with auxiliary quotient circulant matrix, prime-modulus
uniformity, and prime-power coset decomposition APIs preserved for downstream modules:

* Coset counts and quotient circulant linear system (generalizing the Fourier coset-uniformity
  argument of `\label{lem:engine}` to arbitrary divisors `0 < m` with `m ∣ n`):
  `Papers.arxiv_2609_09414.cosetSlice`, `Papers.arxiv_2609_09414.cosetCount`,
  `Papers.arxiv_2609_09414.cosetShiftCoeff`,
  `Papers.arxiv_2609_09414.circulant_cosetShiftCoeff_mulVec`,
  `Papers.arxiv_2609_09414.cosetCount_eq_const_of_det_ne_zero`, and
  `Papers.arxiv_2609_09414.det_circulant_rat_ne_zero_of_forall_aeval_ne_zero`.
* Prime-modulus coset uniformity and circulant quartic specializations:
  `Papers.arxiv_2609_09414.cosetCount_eq_const_prime_of_regularSet`,
  `Papers.arxiv_2609_09414.cosetCount_eq_div_prime_of_regularSet`,
  `Papers.arxiv_2609_09414.cosetCount_quartic_one_dvd`, and
  `Papers.arxiv_2609_09414.cosetCount_quartic_not_dvd`.
* Prime-power coset decompositions for `cosetShiftCoeff`:
  `Papers.arxiv_2609_09414.prop_podd`, `Papers.arxiv_2609_09414.prop_even2`, and
  `Papers.arxiv_2609_09414.prop_podd2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix

/-! ### 1. Coset Slices, Counts, and Quotient Circulant Coefficients -/

section CosetDefs

/-- The subset of `A : Finset (Multiplicative (ZMod n))` lying in the left coset
`x ^ (h : ℕ) • ⟨x ^ m⟩`. -/
noncomputable def cosetSlice (n m : ℕ) (h : Fin m) (A : Finset (Multiplicative (ZMod n))) :
    Finset (Multiplicative (ZMod n)) := by
  classical
  exact A.filter
    (fun g ↦ g ∈ circulantGen n h • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))

/-- Definitional unfolding of `cosetSlice`. -/
theorem cosetSlice_def (n m : ℕ) (h : Fin m) (A : Finset (Multiplicative (ZMod n))) :
    cosetSlice n m h A =
      @Finset.filter (Multiplicative (ZMod n))
        (fun g ↦ g ∈ circulantGen n h • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
        (Classical.decPred _) A := rfl

@[simp, grind =]
theorem mem_cosetSlice {n m : ℕ} {h : Fin m} {A : Finset (Multiplicative (ZMod n))}
    {g : Multiplicative (ZMod n)} :
    g ∈ cosetSlice n m h A ↔
      g ∈ A ∧ g ∈ circulantGen n h • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) := by
  classical
  rw [cosetSlice_def]
  simp only [Finset.mem_filter]

/-- The number of elements of `A : Finset (Multiplicative (ZMod n))` in the coset
`x ^ (h : ℕ) • ⟨x ^ m⟩`. -/
noncomputable def cosetCount (n m : ℕ) (A : Finset (Multiplicative (ZMod n))) (h : Fin m) : ℕ :=
  (cosetSlice n m h A).card

/-- Definitional unfolding of `cosetCount`. -/
theorem cosetCount_def (n m : ℕ) (A : Finset (Multiplicative (ZMod n))) (h : Fin m) :
    cosetCount n m A h = (cosetSlice n m h A).card := rfl

/-- The quotient circulant matrix coefficient `s_d` associated to generating set `S` and
regularity parameters `(a, b)` modulo `m`. -/
noncomputable def cosetShiftCoeff (n m : ℕ) (S : Finset (Multiplicative (ZMod n)))
    (a b : ℕ) (d : Fin m) : ℤ :=
  (cosetCount n m S d : ℤ) + if (d : ℕ) = 0 then (b : ℤ) - a else 0

/-- Definitional unfolding of `cosetShiftCoeff`. -/
theorem cosetShiftCoeff_def (n m : ℕ) (S : Finset (Multiplicative (ZMod n)))
    (a b : ℕ) (d : Fin m) :
    cosetShiftCoeff n m S a b d =
      (cosetCount n m S d : ℤ) + if (d : ℕ) = 0 then (b : ℤ) - a else 0 := rfl

/-- When `m ∣ n`, an element `g : Multiplicative (ZMod n)` belongs to the coset
`circulantGen n (h : ℕ) • circulantSubgroup n m` if and only if
`ZMod.castHom hm (ZMod m) g.toAdd = (h : ZMod m)`. -/
private lemma mem_leftCoset_circulantSubgroup_iff_castHom {n m : ℕ}
    (hm : m ∣ n) (h : Fin m) (g : Multiplicative (ZMod n)) :
    g ∈ circulantGen n h • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ↔
      ZMod.castHom hm (ZMod m) g.toAdd = (h : ZMod m) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.toAdd
  have hg : g = circulantGen n k := by
    rw [circulantGen_def, hk, ofAdd_toAdd]
  rw [hg, mem_leftCoset_circulantSubgroup_iff hm, circulantGen_def, toAdd_ofAdd,
    map_intCast, ← sub_eq_zero, ← Int.cast_natCast (R := ZMod m), ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The coset slices `cosetSlice n m h A` (`h : Fin m`) partition `A` whenever `0 < m` and
`m ∣ n`. -/
theorem cosetSlice_sum_card {n m : ℕ} (hm0 : 0 < m) (hm : m ∣ n)
    (A : Finset (Multiplicative (ZMod n))) :
    ∑ h : Fin m, (cosetSlice n m h A).card = A.card := by
  classical
  have : NeZero m := ⟨hm0.ne'⟩
  let f : Multiplicative (ZMod n) → Fin m := fun g ↦
    ⟨(ZMod.castHom hm (ZMod m) g.toAdd).val, ZMod.val_lt _⟩
  have hmem : ∀ h : Fin m, ∀ g : Multiplicative (ZMod n),
      g ∈ cosetSlice n m h A ↔ g ∈ A ∧ f g = h := fun h g ↦ by
    rw [mem_cosetSlice, mem_leftCoset_circulantSubgroup_iff_castHom hm h g]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hg
      apply Fin.ext
      change (ZMod.castHom hm (ZMod m) g.toAdd).val = (h : ℕ)
      rw [hg, ZMod.val_natCast, Nat.mod_eq_of_lt h.isLt]
    · intro hg
      have hval := congrArg Fin.val hg
      change (ZMod.castHom hm (ZMod m) g.toAdd).val = (h : ℕ) at hval
      rw [← ZMod.natCast_zmod_val (ZMod.castHom hm (ZMod m) g.toAdd), hval]
  have heq : ∑ h : Fin m, (cosetSlice n m h A).card =
      ∑ h : Fin m, (A.filter fun g ↦ f g = h).card := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    congr 1
    ext g
    simp [hmem h g]
  rw [heq]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The sum of `cosetCount n m A h` over `h : Fin m` equals `A.card`. -/
theorem sum_cosetCount {n m : ℕ} (hm0 : 0 < m) (hm : m ∣ n)
    (A : Finset (Multiplicative (ZMod n))) :
    ∑ h : Fin m, cosetCount n m A h = A.card := by
  simpa [cosetCount_def] using cosetSlice_sum_card hm0 hm A

/-- The sum of `cosetShiftCoeff n m S a b d` over `d : Fin m` equals `(S.card : ℤ) + b - a`. -/
theorem sum_cosetShiftCoeff {n m : ℕ} (hm0 : 0 < m) (hm : m ∣ n)
    (S : Finset (Multiplicative (ZMod n))) (a b : ℕ) :
    ∑ d : Fin m, cosetShiftCoeff n m S a b d = (S.card : ℤ) + b - a := by
  have : NeZero m := ⟨hm0.ne'⟩
  simp_rw [cosetShiftCoeff_def, Finset.sum_add_distrib]
  have hsum1 : ∑ d : Fin m, (cosetCount n m S d : ℤ) = S.card := by
    exact_mod_cast sum_cosetCount hm0 hm S
  have hsum2 : ∑ d : Fin m, (if (d : ℕ) = 0 then (b : ℤ) - a else 0) = (b : ℤ) - a := by
    rw [Finset.sum_eq_single (0 : Fin m)]
    · simp
    · intro d _ hd
      have hne : (d : ℕ) ≠ 0 := fun h0 ↦ hd (Fin.ext h0)
      simp [hne]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin m)) h0
  rw [hsum1, hsum2]
  ring

end CosetDefs

/-! ### 2. Quotient Circulant Identity and Nonsingularity -/

section QuotientCirculant

/-- Canonical quotient homomorphism `Multiplicative (ZMod n) →* Multiplicative (ZMod m)` for
`m ∣ n`. -/
private def quotientMulHom {n m : ℕ} (hm : m ∣ n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod m) where
  toFun g := Multiplicative.ofAdd (ZMod.castHom hm (ZMod m) g.toAdd)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, map_add, ofAdd_add]

private lemma coeff_mapDomain_indicatorSum {n m : ℕ} (hm : m ∣ n)
    (A : Finset (Multiplicative (ZMod n))) (h : Fin m) :
    (MonoidAlgebra.mapDomainRingHom ℤ (quotientMulHom hm)
        (MonoidAlgebra.indicatorSum ℤ A)).coeff
        (Multiplicative.ofAdd (h : ZMod m)) =
      (cosetCount n m A h : ℤ) := by
  classical
  rw [MonoidAlgebra.indicatorSum_def, map_sum, MonoidAlgebra.coeff_sum]
  simp_rw [Finset.sum_apply', MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hfilter :
      ∑ g ∈ A, (if quotientMulHom hm g = Multiplicative.ofAdd (h : ZMod m) then (1 : ℤ) else 0) =
        ((A.filter fun g ↦ quotientMulHom hm g = Multiplicative.ofAdd (h : ZMod m)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> simp
  rw [hfilter, cosetCount_def]
  congr 2
  ext g
  simp only [Finset.mem_filter, mem_cosetSlice, mem_leftCoset_circulantSubgroup_iff_castHom hm h g]
  refine and_congr_right fun _ ↦ ?_
  change Multiplicative.ofAdd (ZMod.castHom hm (ZMod m) g.toAdd) =
      Multiplicative.ofAdd (h : ZMod m) ↔
    ZMod.castHom hm (ZMod m) g.toAdd = (h : ZMod m)
  exact Multiplicative.ofAdd.injective.eq_iff

private lemma cosetCount_univ_mul_eq {n m : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    (h : Fin m) :
    m * cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h = n := by
  classical
  have : NeZero m := ⟨hm0.ne'⟩
  have hbij : ∀ h₁ h₂ : Fin m,
      cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h₁ =
        cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h₂ := fun h₁ h₂ ↦ by
    rw [cosetCount_def, cosetCount_def]
    let d : Multiplicative (ZMod n) := circulantGen n ((h₂ : ℤ) - (h₁ : ℤ))
    refine Finset.card_bij (fun g _ ↦ g * d) ?_ ?_ ?_
    · intro g hg
      rw [mem_cosetSlice] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_leftCoset_circulantSubgroup_iff_castHom hm h₁ g] at hg
      rw [mem_leftCoset_circulantSubgroup_iff_castHom hm h₂ (g * d)]
      simp only [toAdd_mul, map_add, hg.2, d, circulantGen_def, toAdd_ofAdd, Int.cast_sub,
        Int.cast_natCast, map_sub, map_natCast]
      ring
    · intro g₁ _ g₂ _ heq
      exact mul_right_cancel heq
    · intro g hg
      rw [mem_cosetSlice] at hg
      refine ⟨g * d⁻¹, ?_, by simp⟩
      rw [mem_cosetSlice]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_leftCoset_circulantSubgroup_iff_castHom hm h₂ g] at hg
      rw [mem_leftCoset_circulantSubgroup_iff_castHom hm h₁ (g * d⁻¹)]
      simp only [toAdd_mul, toAdd_inv, map_add, map_neg, hg.2, d, circulantGen_def, toAdd_ofAdd,
        Int.cast_sub, Int.cast_natCast, map_sub, map_natCast]
      ring
  have hsum := sum_cosetCount hm0 hm (Finset.univ : Finset (Multiplicative (ZMod n)))
  have hconst : ∑ h' : Fin m, cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h' =
      m * cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h := by
    calc ∑ h' : Fin m, cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h'
        = ∑ _h' : Fin m, cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h :=
          Finset.sum_congr rfl fun h' _ ↦ hbij h' h
      _ = m * cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) h := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hconst, Finset.card_univ, Fintype.card_multiplicative, ZMod.card] at hsum
  exact hsum

/-- **Quotient circulant linear system**: for any divisor `0 < m` with `m ∣ n`,
if `1 ∉ S = S⁻¹` and `C` is `(a, b)`-regular in `mulCayley (S : Set _)`, then the `m × m`
circulant matrix with first column `cosetShiftCoeff n m S a b` maps the coset-count vector
`cosetCount n m C` to the constant vector `fun _ ↦ ((b * n : ℤ) : ℚ) / m`. -/
theorem circulant_cosetShiftCoeff_mulVec {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {S C : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n)))) :
    Matrix.circulant (fun d : Fin m ↦ (cosetShiftCoeff n m S a b d : ℚ)) *ᵥ
        (fun h : Fin m ↦ (cosetCount n m C h : ℚ)) =
      fun _ ↦ ((b * n : ℤ) : ℚ) / m := by
  have : NeZero m := ⟨hm0.ne'⟩
  have halg := ((cayley_isRegularSet_iff_monoidAlgebra_right (C := C) h1 hsymm a b).2.2.mp hC).2.2
  let Φ := MonoidAlgebra.mapDomainRingHom ℤ (quotientMulHom hm)
  have hΦ := congrArg Φ halg
  simp only [map_add, map_mul, map_zsmul] at hΦ
  let u : Fin m → Multiplicative (ZMod m) := fun j ↦ Multiplicative.ofAdd (j : ZMod m)
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have hZ : (i : ZMod m) = (j : ZMod m) := Multiplicative.ofAdd.injective hij
    apply Fin.ext
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
      congrArg ZMod.val hZ
  have hu_mul : ∀ j d : Fin m, u j * u d = u (j + d) := fun j d ↦ by
    simp [u, ← ofAdd_add, Fin.val_add, ZMod.natCast_mod]
  have hdecomp : ∀ x : MonoidAlgebra ℤ (Multiplicative (ZMod m)),
      x = ∑ j : Fin m, MonoidAlgebra.single (u j) (x.coeff (u j)) := fun x ↦ by
    ext g
    rw [MonoidAlgebra.coeff_sum]
    simp_rw [Finset.sum_apply', MonoidAlgebra.coeff_single, Finsupp.single_apply]
    let j₀ : Fin m := ⟨g.toAdd.val, ZMod.val_lt _⟩
    have hj₀ : u j₀ = g := by
      simp [u, j₀, ofAdd_toAdd]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hj
      have hne : u j ≠ g := fun heq ↦ hj (hu_inj (heq.trans hj₀.symm))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  ext i
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative (ZMod m)) ↦ x.coeff (u i)) hΦ
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at hcoeff
  have hcoeff_ev : ∀ A : Finset (Multiplicative (ZMod n)), ∀ k : Fin m,
      (Φ (MonoidAlgebra.indicatorSum ℤ A)).coeff (u k) = (cosetCount n m A k : ℤ) :=
    fun A k ↦ coeff_mapDomain_indicatorSum hm A k
  rw [hcoeff_ev C i, hcoeff_ev Finset.univ i] at hcoeff
  have hmul_coeff :
      (Φ (MonoidAlgebra.indicatorSum ℤ C) * Φ (MonoidAlgebra.indicatorSum ℤ S)).coeff (u i) =
        ∑ j : Fin m, (cosetCount n m S (i - j) : ℤ) * (cosetCount n m C j : ℤ) := by
    conv_lhs =>
      rw [hdecomp (Φ (MonoidAlgebra.indicatorSum ℤ C)),
        hdecomp (Φ (MonoidAlgebra.indicatorSum ℤ S)),
        Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, hu_mul, MonoidAlgebra.coeff_sum,
      Finset.sum_apply', MonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (i - j)]
    · simp only [add_sub_cancel, ↓reduceIte, hcoeff_ev]
      ring
    · intro d _ hd
      have hne : u (j + d) ≠ u i := fun heq ↦
        hd (eq_sub_of_add_eq' (hu_inj heq))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (i - j)) hmem
  rw [hmul_coeff] at hcoeff
  have hshift :
      ∑ j : Fin m, ((if (i - j : Fin m).1 = 0 then (b : ℤ) - a else 0) *
          (cosetCount n m C j : ℤ)) =
        ((b : ℤ) - a) * (cosetCount n m C i : ℤ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (i - j : Fin m).1 ≠ 0 := fun h0 ↦
        hji (sub_eq_zero.mp (Fin.ext h0)).symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hrat := congrArg (Int.cast (R := ℚ)) hcoeff
  push_cast at hrat ⊢
  have hmul_eq : (m : ℚ) * (cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) i : ℚ) =
      (n : ℚ) := by
    exact_mod_cast cosetCount_univ_mul_eq hm0 hm i
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have huniv_val :
      (cosetCount n m (Finset.univ : Finset (Multiplicative (ZMod n))) i : ℚ) =
        (n : ℚ) / m := by
    field_simp [hm_ne]
    linear_combination hmul_eq
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, cosetShiftCoeff_def,
    Int.cast_add, Int.cast_natCast, Int.cast_ite, Int.cast_sub, Int.cast_zero]
  have hrat_shift :
      ∑ j : Fin m, ((if (i - j : Fin m).1 = 0 then (b : ℚ) - a else 0) *
          (cosetCount n m C j : ℚ)) =
        ((b : ℚ) - a) * (cosetCount n m C i : ℚ) := by
    exact_mod_cast hshift
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hrat_shift, hrat, huniv_val]
  ring

/-- If the quotient circulant matrix `Matrix.circulant (cosetShiftCoeff n m S a b)` is
nonsingular over `ℚ` and `(S.card : ℤ) + b - a ≠ 0`, then `C` has equal intersection cardinality
with every coset of `circulantSubgroup n m`. -/
theorem cosetCount_eq_const_of_det_ne_zero {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {S C : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n))))
    (hdet : (Matrix.circulant (fun d : Fin m ↦ (cosetShiftCoeff n m S a b d : ℚ))).det ≠ 0)
    (hsum : (S.card : ℤ) + b - a ≠ 0) :
    (∀ h : Fin m, (cosetCount n m C h : ℚ) = ((b : ℚ) * n) / (m * ((S.card : ℚ) + b - a))) ∧
      m ∣ C.card ∧ ∀ h : Fin m, cosetCount n m C h = C.card / m := by
  have : NeZero m := ⟨hm0.ne'⟩
  let A : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.circulant (fun d : Fin m ↦ (cosetShiftCoeff n m S a b d : ℚ))
  let t : Fin m → ℚ := fun h ↦ (cosetCount n m C h : ℚ)
  let c : ℚ := ((b : ℚ) * n) / (m * ((S.card : ℚ) + b - a))
  have hAt : A *ᵥ t = fun _ ↦ ((b * n : ℤ) : ℚ) / m :=
    circulant_cosetShiftCoeff_mulVec hm0 hm h1 hsymm hC
  have hsum_q : (S.card : ℚ) + b - a ≠ 0 := by
    exact_mod_cast hsum
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hAc : A *ᵥ (fun _ ↦ c) = fun _ ↦ ((b * n : ℤ) : ℚ) / m := by
    ext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.circulant_apply, ← Finset.sum_mul]
    have hrow : ∑ x : Fin m, (cosetShiftCoeff n m S a b (i - x) : ℚ) =
        (S.card : ℚ) + b - a := by
      have heq := Fintype.sum_equiv (Equiv.subLeft i)
        (fun x : Fin m ↦ (cosetShiftCoeff n m S a b (i - x) : ℚ))
        (fun d : Fin m ↦ (cosetShiftCoeff n m S a b d : ℚ))
        (fun _ ↦ rfl)
      rw [heq]
      exact_mod_cast sum_cosetShiftCoeff hm0 hm S a b
    rw [hrow]
    dsimp only [c]
    push_cast
    field_simp [hm_ne, hsum_q]
  have hdet_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have htinj : Function.Injective A.mulVec := by
    intro v₁ v₂ hv
    have := congrArg (A⁻¹ *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet_unit] using this
  have hteq : ∀ h : Fin m, (cosetCount n m C h : ℚ) = c := fun h ↦
    congrFun (htinj (hAt.trans hAc.symm)) h
  refine ⟨hteq, ?_⟩
  have hconst_nat : ∀ h₁ h₂ : Fin m, cosetCount n m C h₁ = cosetCount n m C h₂ := fun h₁ h₂ ↦ by
    exact_mod_cast (hteq h₁).trans (hteq h₂).symm
  let h₀ : Fin m := ⟨0, hm0⟩
  have hcard : C.card = m * cosetCount n m C h₀ := by
    rw [← sum_cosetCount hm0 hm C]
    calc ∑ h : Fin m, cosetCount n m C h
        = ∑ _h : Fin m, cosetCount n m C h₀ :=
          Finset.sum_congr rfl fun h _ ↦ hconst_nat h h₀
      _ = m * cosetCount n m C h₀ := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  refine ⟨⟨cosetCount n m C h₀, hcard⟩, fun h ↦ ?_⟩
  rw [hconst_nat h h₀, hcard, Nat.mul_div_cancel_left _ hm0]

/-- Spectral nonsingularity criterion over `ℚ` via primitive `m`-th roots of unity in `ℂ`. -/
theorem det_circulant_rat_ne_zero_of_forall_aeval_ne_zero {m : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (s : Fin m → ℤ)
    (hne : ∀ j : Fin m, ∑ d : Fin m, (s d : ℂ) * (ω ^ (j : ℕ)) ^ (d : ℕ) ≠ 0) :
    (Matrix.circulant (fun d : Fin m ↦ (s d : ℚ))).det ≠ 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have : NeZero m := ⟨hm0⟩
  intro hdet
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.circulant (fun d : Fin m ↦ (s d : ℂ))
  have hAmap : A = (algebraMap ℚ ℂ).mapMatrix (Matrix.circulant (fun d : Fin m ↦ (s d : ℚ))) := by
    ext i j
    simp [A, Matrix.circulant_apply]
  have hAdet : A.det = 0 := by
    rw [hAmap, ← RingHom.map_det, hdet, map_zero]
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ (ω ^ (j : ℕ)) ^ (i : ℕ)
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k ↦ ((ω ^ (i : ℕ))⁻¹) ^ (k : ℕ)
  have hQP : Q * P = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Q, P, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hterm : ∀ k : Fin m,
        ((ω ^ (i : ℕ))⁻¹) ^ (k : ℕ) * (ω ^ (j : ℕ)) ^ (k : ℕ) =
          ((ω ^ (i : ℕ))⁻¹ * ω ^ (j : ℕ)) ^ (k : ℕ) := fun k ↦ (mul_pow _ _ _).symm
    simp_rw [hterm]
    split_ifs with hij
    · subst hij
      have hωi : ω ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hω.ne_zero hm0)
      simp [inv_mul_cancel₀ hωi]
    · set z : ℂ := (ω ^ (i : ℕ))⁻¹ * ω ^ (j : ℕ)
      have hωi : ω ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hω.ne_zero hm0)
      have hz_pow : z ^ m = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, hω.pow_eq_one, one_pow,
          inv_one, one_mul, ← pow_mul, mul_comm (j : ℕ), pow_mul, hω.pow_eq_one, one_pow]
      have hz_ne : z ≠ 1 := by
        intro hz1
        have heq : ω ^ (j : ℕ) = ω ^ (i : ℕ) := by
          have := congrArg (ω ^ (i : ℕ) * ·) hz1
          simpa [z, mul_assoc, mul_inv_cancel_left₀ hωi] using this
        exact hij (Fin.ext (hω.pow_inj j.isLt i.isLt heq)).symm
      have hgeom : (z - 1) * ∑ k : Fin m, z ^ (k : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k), mul_geom_sum, hz_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne)
  have hPdet : P.det ≠ 0 := by
    have hdet_mul := congrArg Matrix.det hQP
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_mul
    have hm_ne : ((m : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hm0)
    intro hP0
    rw [hP0, mul_zero] at hdet_mul
    exact hm_ne hdet_mul.symm
  let lam : Fin m → ℂ := fun j ↦ ∑ d : Fin m, (s d : ℂ) * (ω ^ (j : ℕ)) ^ (d : ℕ)
  have hdiag : Aᵀ * P = P * Matrix.diagonal lam := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply, Matrix.of_apply,
      A, P, lam]
    rw [Finset.mul_sum]
    have hreindex := Fintype.sum_equiv (Equiv.addLeft i)
      (fun d : Fin m ↦ (s ((i + d) - i) : ℂ) * (ω ^ (j : ℕ)) ^ ((i + d : Fin m) : ℕ))
      (fun k : Fin m ↦ (s (k - i) : ℂ) * (ω ^ (j : ℕ)) ^ (k : ℕ))
      (fun _ ↦ rfl)
    rw [← hreindex]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [add_sub_cancel_left]
    have hωj_pow : (ω ^ (j : ℕ)) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hpow_add : (ω ^ (j : ℕ)) ^ ((i + d : Fin m) : ℕ) =
        (ω ^ (j : ℕ)) ^ (i : ℕ) * (ω ^ (j : ℕ)) ^ (d : ℕ) := by
      rw [Fin.val_add, ← pow_add]
      have hdiv := Nat.div_add_mod ((i : ℕ) + (d : ℕ)) m
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hωj_pow, one_pow, one_mul]
    rw [hpow_add]
    ring
  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_transpose, hAdet, zero_mul, Matrix.det_mul,
    Matrix.det_diagonal] at hdet_eq
  have hprod0 : ∏ j : Fin m, lam j = 0 :=
    (mul_eq_zero.mp hdet_eq.symm).resolve_left hPdet
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
  exact hne j hj

end QuotientCirculant

/-! ### 3. Prime-Modulus Coset Uniformity -/

section PrimeCosetUniformity

/-- **Prime-modulus coset uniformity**: if `p` is prime with `p ∣ n`,
`1 ∉ S = S⁻¹`, `C` is `(a, b)`-regular in `mulCayley (S : Set _)`,
`∑ d : Fin p, cosetShiftCoeff n p S a b d ≠ 0`, and not all `cosetShiftCoeff n p S a b d` are
equal, then `p ∣ C.card` and `cosetCount n p C h = C.card / p` for every `h : Fin p` (and
`(cosetCount n p C h : ℚ) = ((b : ℚ) * n) / (p * ((S.card : ℚ) + b - a))`). -/
theorem cosetCount_eq_const_prime_of_regularSet {n p a b : ℕ} [NeZero n] (hp : p.Prime)
    (hpn : p ∣ n) {S C : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n))))
    (hsum : ∑ d : Fin p, cosetShiftCoeff n p S a b d ≠ 0)
    (hne : ∃ u v : Fin p, cosetShiftCoeff n p S a b u ≠ cosetShiftCoeff n p S a b v) :
    (∀ h : Fin p, (cosetCount n p C h : ℚ) = ((b : ℚ) * n) / (p * ((S.card : ℚ) + b - a))) ∧
      p ∣ C.card ∧ ∀ h : Fin p, cosetCount n p C h = C.card / p := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have haeval : ∀ j : Fin p,
      ∑ d : Fin p, (cosetShiftCoeff n p S a b d : ℂ) * (ω ^ (j : ℕ)) ^ (d : ℕ) ≠ 0 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, pow_zero, one_pow, mul_one]
      exact_mod_cast hsum
    · have hcop : Nat.Coprime (j : ℕ) p :=
        Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) j.isLt))
      have hωj : IsPrimitiveRoot (ω ^ (j : ℕ)) p := hω.pow_of_coprime (j : ℕ) hcop
      intro hzero
      have hforall := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hωj
        (cosetShiftCoeff n p S a b)).mp hzero
      obtain ⟨u, v, huv⟩ := hne
      exact huv (hforall u v)
  have hdet :
      (Matrix.circulant (fun d : Fin p ↦ (cosetShiftCoeff n p S a b d : ℚ))).det ≠ 0 :=
    det_circulant_rat_ne_zero_of_forall_aeval_ne_zero hω _ haeval
  have hSsum : (S.card : ℤ) + b - a ≠ 0 := by
    rwa [← sum_cosetShiftCoeff hp.pos hpn S a b]
  exact cosetCount_eq_const_of_det_ne_zero hp.pos hpn h1 hsymm hC hdet hSsum

/-- **Prime-modulus coset uniformity**: `p ∣ C.card` and
`cosetCount n p C h = C.card / p` for every `h : Fin p`. -/
theorem cosetCount_eq_div_prime_of_regularSet {n p a b : ℕ} [NeZero n] (hp : p.Prime)
    (hpn : p ∣ n) {S C : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n))))
    (hsum : ∑ d : Fin p, cosetShiftCoeff n p S a b d ≠ 0)
    (hne : ∃ u v : Fin p, cosetShiftCoeff n p S a b u ≠ cosetShiftCoeff n p S a b v) :
    p ∣ C.card ∧ ∀ h : Fin p, cosetCount n p C h = C.card / p :=
  (cosetCount_eq_const_prime_of_regularSet hp hpn h1 hsymm hC hsum hne).2

end PrimeCosetUniformity

/-! ### 4. Circulant Quartic Coset Uniformity -/

section QuarticCosetUniformity

private lemma mod_cast_fin_eq_coset_iff {n m : ℕ} (hm : m ∣ n)
    (a : ℤ) (d : Fin m) :
    circulantGen n a ∈
        circulantGen n d • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ↔
      a % (m : ℤ) = (d : ℤ) := by
  rw [mem_leftCoset_circulantSubgroup_iff hm]
  constructor
  · rintro ⟨q, hq⟩
    have ha : a = (m : ℤ) * q + (d : ℤ) := by linarith
    rw [ha, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr d.isLt)]
  · intro hmod
    refine ⟨a / (m : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod a (m : ℤ)
    linarith

/-- Helper: when `circulantQuarticGraph n k ℓ` is `4`-regular and `m ∣ n`,
`cosetCount n m (circulantQuarticFinset n k ℓ) d` counts the indices `t : Fin 4` whose exponent
`![k, -k, ℓ, -ℓ] t` has residue `(d : ℤ)` modulo `m`. -/
private lemma cosetCount_quartic_eq_card_filter {n m : ℕ} [NeZero n] (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (d : Fin m) :
    cosetCount n m (circulantQuarticFinset n k ℓ) d =
      (Finset.univ.filter fun t : Fin 4 ↦ (![k, -k, ℓ, -ℓ] t) % (m : ℤ) = (d : ℤ)).card := by
  classical
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  let f : Fin 4 → Multiplicative (ZMod n) := fun t ↦ circulantGen n (![k, -k, ℓ, -ℓ] t)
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
  have hinj : Function.Injective f := fun a b hab ↦
    (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ a) (Finset.mem_univ b) hab
  rw [cosetCount_def]
  refine Finset.card_bij
    (fun g hg ↦ Classical.choose (Finset.mem_image.mp (hrange.symm ▸ (mem_cosetSlice.mp hg).1)))
    ?_ ?_ ?_
  · intro g hg
    have ht := Classical.choose_spec (Finset.mem_image.mp (hrange.symm ▸ (mem_cosetSlice.mp hg).1))
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← mod_cast_fin_eq_coset_iff hm]
    change f _ ∈ _
    rw [ht.2]
    exact (mem_cosetSlice.mp hg).2
  · intro g₁ hg₁ g₂ hg₂ hch
    have h₁ :=
      (Classical.choose_spec (Finset.mem_image.mp (hrange.symm ▸ (mem_cosetSlice.mp hg₁).1))).2
    have h₂ :=
      (Classical.choose_spec (Finset.mem_image.mp (hrange.symm ▸ (mem_cosetSlice.mp hg₂).1))).2
    rw [← h₁, ← h₂, hch]
  · intro t ht
    rw [Finset.mem_filter] at ht
    have himg : f t ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ t)
    refine ⟨f t, mem_cosetSlice.mpr ⟨hrange ▸ himg,
      (mod_cast_fin_eq_coset_iff hm _ d).mpr ht.2⟩, ?_⟩
    have hspec := (Classical.choose_spec (Finset.mem_image.mp (hrange.symm ▸ (hrange ▸ himg)))).2
    exact hinj hspec

private lemma neg_emod_eq_sub_of_pos {a m : ℤ} (hm : 0 < m) (ha : 0 < a % m) :
    (-a) % m = m - a % m := by
  have h1 := Int.mul_ediv_add_emod a m
  have hlt := Int.emod_lt_of_pos a hm
  have hne : -a = m * (-(a / m) - 1) + (m - a % m) := by linarith
  rw [hne, Int.mul_add_emod_self_left, Int.emod_eq_of_lt] <;> omega

private lemma emod_neg_eq_zero {a m : ℤ} (ha : a % m = 0) : (-a) % m = 0 :=
  Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero ha))

private lemma cosetShiftCoeff_quartic_sum {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ∑ d : Fin m, cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d =
      4 + (b : ℤ) - a := by
  rw [sum_cosetShiftCoeff hm0 hm, circulantQuarticGraph_isRegularOfDegree_iff.mp hreg]
  norm_num

private lemma quartic_coset_uniform_of_pair_ne {n p a b : ℕ} [NeZero n] (hp : p.Prime)
    (hpn : p ∣ n) {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (h4 : (4 : ℤ) + b - a ≠ 0)
    (hpair : ∃ u v : Fin p,
      cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b u ≠
        cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b v) :
    (∀ h : Fin p,
      (cosetCount n p C h : ℚ) = ((b : ℚ) * n) / (p * (4 + (b : ℚ) - a))) ∧
      (p : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      p ∣ C.card ∧ ∀ h : Fin p, cosetCount n p C h = C.card / p := by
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
  have hsum : ∑ d : Fin p, cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b d ≠ 0 := by
    rw [cosetShiftCoeff_quartic_sum hp.pos hpn hreg]
    exact h4
  obtain ⟨hq, hdvdC, hdivC⟩ :=
    cosetCount_eq_const_prime_of_regularSet hp hpn h1 hsymm hC' hsum hpair
  refine ⟨?_, ?_, hdvdC, hdivC⟩
  · intro h
    simpa [hcard4] using hq h
  · obtain ⟨m, hm⟩ := hdvdC
    have hmul := card_mul_eq_zmod h1 hsymm hC'
    rw [hcard4, hm] at hmul
    push_cast at hmul
    refine ⟨m, ?_⟩
    linear_combination -hmul

/-- **Circulant quartic coset uniformity (one jump divisible by `p`)**:
for a prime `p ∣ n` dividing one of `k, ℓ` and not the other, in a `4`-regular circulant
quartic graph with an `(a, b)`-regular set `C` satisfying the spectral non-degeneracy conditions
for `p = 2`, `p = 3`, or `p > 3`, `C` intersects every coset of `⟨x ^ p⟩` in
`((b : ℚ) * n) / (p * (4 + (b : ℚ) - a))` vertices (and `p * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n`). -/
theorem cosetCount_quartic_one_dvd {n p a b : ℕ} [NeZero n] (hp : p.Prime) (hpn : p ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hdiv : (¬ (p : ℤ) ∣ k ∧ (p : ℤ) ∣ ℓ) ∨ ((p : ℤ) ∣ k ∧ ¬ (p : ℤ) ∣ ℓ))
    (hcond :
      (p = 2 ∧ (b : ℤ) - a ≠ -4 ∧ (b : ℤ) - a ≠ 0) ∨
      (p = 3 ∧ (b : ℤ) - a ≠ -4 ∧ (b : ℤ) - a ≠ -1) ∨
      (3 < p ∧ (b : ℤ) - a ≠ -4)) :
    (∀ h : Fin p,
      (cosetCount n p C h : ℚ) = ((b : ℚ) * n) / (p * (4 + (b : ℚ) - a))) ∧
      (p : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      p ∣ C.card ∧ ∀ h : Fin p, cosetCount n p C h = C.card / p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h4 : (4 : ℤ) + b - a ≠ 0 := by
    rcases hcond with ⟨_, hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, hba⟩ <;> omega
  have hpair : ∃ u v : Fin p,
      cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b u ≠
        cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b v := by
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    have hcase (x y : ℤ) (hx : ¬ (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y)
        (hxy : (x = k ∧ y = ℓ) ∨ (x = ℓ ∧ y = k)) :
        ∃ u v : Fin p,
          cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b u ≠
            cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b v := by
      have hx_mod0 : x % (p : ℤ) ≠ 0 := fun h ↦ hx (Int.dvd_of_emod_eq_zero h)
      have hx_mod_pos : 0 < x % (p : ℤ) := by
        have := Int.emod_nonneg x hp_pos.ne'; omega
      have hx_mod_lt : x % (p : ℤ) < p := Int.emod_lt_of_pos x hp_pos
      have hy_mod0 : y % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd hy
      have hny_mod0 : (-y) % (p : ℤ) = 0 := emod_neg_eq_zero hy_mod0
      have hnx_mod : (-x) % (p : ℤ) = (p : ℤ) - x % (p : ℤ) :=
        neg_emod_eq_sub_of_pos hp_pos hx_mod_pos
      have hcount_d (d : Fin p) :
          cosetCount n p (circulantQuarticFinset n k ℓ) d =
            (if x % (p : ℤ) = (d : ℤ) then 1 else 0) +
              (if (p : ℤ) - x % (p : ℤ) = (d : ℤ) then 1 else 0) +
              (if (0 : ℤ) = (d : ℤ) then 2 else 0) := by
        rw [cosetCount_quartic_eq_card_filter hpn hreg d, Finset.card_filter,
          Fin.sum_univ_four]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hnx_mod,
            hy_mod0, hny_mod0] <;>
          (by_cases h1 : x % (p : ℤ) = (d : ℤ) <;>
            by_cases h2 : (p : ℤ) - x % (p : ℤ) = (d : ℤ) <;>
            by_cases h3 : (0 : ℤ) = (d : ℤ) <;>
            simp [h1, h2, h3] <;> omega)
      rcases hcond with ⟨hp2, _, hba0⟩ | ⟨hp3, _, hba1⟩ | ⟨hp3, _⟩
      · subst hp2
        refine ⟨0, 1, ?_⟩
        have hx1 : x % 2 = 1 := by omega
        simp [cosetShiftCoeff_def, hcount_d, hx1]
        omega
      · subst hp3
        refine ⟨0, 1, ?_⟩
        have hx12 : x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hx12 with hx1 | hx2
        · simp [cosetShiftCoeff_def, hcount_d, hx1]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hx2]; omega
      · let d₁ : Fin p := ⟨(x % (p : ℤ)).toNat, by omega⟩
        let d₂ : Fin p := ⟨p - (d₁ : ℕ), by dsimp [d₁]; omega⟩
        have hd₁_pos : 0 < (d₁ : ℕ) := by dsimp [d₁]; omega
        have hd₁_val : (d₁ : ℤ) = x % (p : ℤ) := by dsimp [d₁]; omega
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          have h4' : p ≠ 4 := fun h4' ↦ by subst h4'; exact absurd hp (by decide)
          omega
        have hlt : ({0, d₁, d₂} : Finset (Fin p)).card <
            (Finset.univ : Finset (Fin p)).card := by
          rw [Finset.card_fin]
          exact Finset.card_le_three.trans_lt (by omega)
        obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
          true_and] at hv
        have hv0 : (v : ℕ) ≠ 0 := fun h0 ↦ hv.1 (Fin.ext h0)
        have hvd₁ : (d₁ : ℤ) ≠ (v : ℤ) := fun heq ↦ hv.2.1 (Fin.ext (by omega))
        have hvd₂ : (p : ℤ) - (d₁ : ℤ) ≠ (v : ℤ) := by
          intro heq
          apply hv.2.2
          apply Fin.ext
          change (v : ℕ) = p - (d₁ : ℕ)
          have : (d₁ : ℕ) < p := d₁.isLt
          omega
        have hv0_z : (0 : ℤ) ≠ (v : ℤ) := by omega
        refine ⟨d₁, v, ?_⟩
        simp only [cosetShiftCoeff_def, hcount_d, hd₁_pos.ne', hv0, ↓reduceIte, ← hd₁_val,
          hv0_z, add_zero, hvd₁, hvd₂]
        split_ifs <;> omega
    rcases hdiv with ⟨hk, hℓ⟩ | ⟨hk, hℓ⟩
    · exact hcase k ℓ hk hℓ (Or.inl ⟨rfl, rfl⟩)
    · exact hcase ℓ k hℓ hk (Or.inr ⟨rfl, rfl⟩)
  exact quartic_coset_uniform_of_pair_ne hp hpn hreg hC h4 hpair

/-- **Circulant quartic coset uniformity (neither jump divisible by `p`)**:
for a prime `p ∣ n` dividing neither `k` nor `ℓ`, in a `4`-regular circulant quartic
graph with an `(a, b)`-regular set `C` satisfying any of the five spectral non-degeneracy
conditions, `C` intersects every coset of `⟨x ^ p⟩` in
`((b : ℚ) * n) / (p * (4 + (b : ℚ) - a))` vertices (and `p * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n`). -/
theorem cosetCount_quartic_not_dvd {n p a b : ℕ} [NeZero n] (hp : p.Prime) (hpn : p ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {C : Finset (Multiplicative (ZMod n))}
    (hC : (circulantQuarticGraph n k ℓ).IsProperRegularSet a b (C : Set (Multiplicative (ZMod n))))
    (hk : ¬ (p : ℤ) ∣ k) (hℓ : ¬ (p : ℤ) ∣ ℓ)
    (hcond :
      (p = 2 ∧ (b : ℤ) - a ≠ -4 ∧ (b : ℤ) - a ≠ 4) ∨
      (p = 3 ∧ (b : ℤ) - a ≠ -4 ∧ (b : ℤ) - a ≠ 2) ∨
      (p = 5 ∧ (b : ℤ) - a ≠ -4 ∧ ∃ r ∈ ({1, 2} : Finset ℤ),
        (k % 5 = r ∨ k % 5 = 5 - r) ∧ (ℓ % 5 = r ∨ ℓ % 5 = 5 - r)) ∨
      (p = 5 ∧ (b : ℤ) - a ≠ -4 ∧ (b : ℤ) - a ≠ 1 ∧
        ∃ r₁ ∈ ({1, 2} : Finset ℤ), ∃ r₂ ∈ ({1, 2} : Finset ℤ), r₁ ≠ r₂ ∧
          (k % 5 = r₁ ∨ k % 5 = 5 - r₁) ∧ (ℓ % 5 = r₂ ∨ ℓ % 5 = 5 - r₂)) ∨
      (5 < p ∧ (b : ℤ) - a ≠ -4)) :
    (∀ h : Fin p,
      (cosetCount n p C h : ℚ) = ((b : ℚ) * n) / (p * (4 + (b : ℚ) - a))) ∧
      (p : ℤ) * (4 + (b : ℤ) - a) ∣ (b : ℤ) * n ∧
      p ∣ C.card ∧ ∀ h : Fin p, cosetCount n p C h = C.card / p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h4 : (4 : ℤ) + b - a ≠ 0 := by
    rcases hcond with ⟨_, hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, hba⟩ <;> omega
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hk_mod0 : k % (p : ℤ) ≠ 0 := fun h ↦ hk (Int.dvd_of_emod_eq_zero h)
  have hℓ_mod0 : ℓ % (p : ℤ) ≠ 0 := fun h ↦ hℓ (Int.dvd_of_emod_eq_zero h)
  have hk_pos : 0 < k % (p : ℤ) := by have := Int.emod_nonneg k hp_pos.ne'; omega
  have hℓ_pos : 0 < ℓ % (p : ℤ) := by have := Int.emod_nonneg ℓ hp_pos.ne'; omega
  have hnk : (-k) % (p : ℤ) = (p : ℤ) - k % (p : ℤ) := neg_emod_eq_sub_of_pos hp_pos hk_pos
  have hnℓ : (-ℓ) % (p : ℤ) = (p : ℤ) - ℓ % (p : ℤ) := neg_emod_eq_sub_of_pos hp_pos hℓ_pos
  have hcount_d (d : Fin p) :
      cosetCount n p (circulantQuarticFinset n k ℓ) d =
        (if k % (p : ℤ) = (d : ℤ) then 1 else 0) +
          (if (p : ℤ) - k % (p : ℤ) = (d : ℤ) then 1 else 0) +
          (if ℓ % (p : ℤ) = (d : ℤ) then 1 else 0) +
          (if (p : ℤ) - ℓ % (p : ℤ) = (d : ℤ) then 1 else 0) := by
    rw [cosetCount_quartic_eq_card_filter hpn hreg d, Finset.card_filter, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hnk, hnℓ]
    by_cases h1 : k % (p : ℤ) = (d : ℤ) <;> by_cases h2 : (p : ℤ) - k % (p : ℤ) = (d : ℤ) <;>
      by_cases h3 : ℓ % (p : ℤ) = (d : ℤ) <;> by_cases h4' : (p : ℤ) - ℓ % (p : ℤ) = (d : ℤ) <;>
      simp [h1, h2, h3, h4']
  have hpair : ∃ u v : Fin p,
      cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b u ≠
        cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b v := by
    rcases hcond with ⟨hp2, _, hba4⟩ | ⟨hp3, _, hba2⟩ | ⟨hp5, _, r, hr, hkr, hℓr⟩ |
        ⟨hp5, _, hba1, r₁, hr₁, r₂, hr₂, hr₁₂, hkr₁, hℓr₂⟩ | ⟨hp5, _⟩
    · subst hp2
      refine ⟨0, 1, ?_⟩
      have hk1 : k % 2 = 1 := by omega
      have hℓ1 : ℓ % 2 = 1 := by omega
      simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ1]
      omega
    · subst hp3
      refine ⟨0, 1, ?_⟩
      have hk12 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hℓ12 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
      rcases hk12 with hk1 | hk2 <;> rcases hℓ12 with hℓ1 | hℓ2
      · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ1]; omega
      · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ2]; omega
      · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ1]; omega
      · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ2]; omega
    · subst hp5
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · refine ⟨1, 2, ?_⟩
        rcases hkr with hk1 | hk4 <;> rcases hℓr with hℓ1 | hℓ4
        · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ1]
        · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ4]
        · simp [cosetShiftCoeff_def, hcount_d, hk4, hℓ1]
        · simp [cosetShiftCoeff_def, hcount_d, hk4, hℓ4]
      · refine ⟨2, 1, ?_⟩
        rcases hkr with hk2 | hk3 <;> rcases hℓr with hℓ2 | hℓ3
        · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ2]
        · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ3]
        · simp [cosetShiftCoeff_def, hcount_d, hk3, hℓ2]
        · simp [cosetShiftCoeff_def, hcount_d, hk3, hℓ3]
    · subst hp5
      refine ⟨0, 1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
      rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
      · exact absurd rfl hr₁₂
      · rcases hkr₁ with hk1 | hk4 <;> rcases hℓr₂ with hℓ2 | hℓ3
        · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ2]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk1, hℓ3]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk4, hℓ2]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk4, hℓ3]; omega
      · rcases hkr₁ with hk2 | hk3 <;> rcases hℓr₂ with hℓ1 | hℓ4
        · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ1]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk2, hℓ4]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk3, hℓ1]; omega
        · simp [cosetShiftCoeff_def, hcount_d, hk3, hℓ4]; omega
      · exact absurd rfl hr₁₂
    · have hk_lt : k % (p : ℤ) < p := Int.emod_lt_of_pos k hp_pos
      have hℓ_lt : ℓ % (p : ℤ) < p := Int.emod_lt_of_pos ℓ hp_pos
      let d₁ : Fin p := ⟨(k % (p : ℤ)).toNat, by omega⟩
      let d₂ : Fin p := ⟨p - (d₁ : ℕ), by dsimp [d₁]; omega⟩
      let d₃ : Fin p := ⟨(ℓ % (p : ℤ)).toNat, by omega⟩
      let d₄ : Fin p := ⟨p - (d₃ : ℕ), by dsimp [d₃]; omega⟩
      have hd₁_pos : 0 < (d₁ : ℕ) := by dsimp [d₁]; omega
      have hd₁_val : (d₁ : ℤ) = k % (p : ℤ) := by dsimp [d₁]; omega
      have hbad : ({0, d₁, d₂, d₃, d₄} : Finset (Fin p)).card ≤ 5 := by
        calc ({0, d₁, d₂, d₃, d₄} : Finset (Fin p)).card
            ≤ ({d₁, d₂, d₃, d₄} : Finset (Fin p)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({d₂, d₃, d₄} : Finset (Fin p)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ 3 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_three 1) 1
          _ = 5 := rfl
      have hlt : ({0, d₁, d₂, d₃, d₄} : Finset (Fin p)).card <
          (Finset.univ : Finset (Fin p)).card := by
        rw [Finset.card_fin]; omega
      obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
        true_and] at hv
      have hv0 : (v : ℕ) ≠ 0 := fun h0 ↦ hv.1 (Fin.ext h0)
      have hvd₁ : (d₁ : ℤ) ≠ (v : ℤ) := fun heq ↦ hv.2.1 (Fin.ext (by omega))
      have hvd₂ : (p : ℤ) - (d₁ : ℤ) ≠ (v : ℤ) := by
        intro heq
        apply hv.2.2.1
        apply Fin.ext
        change (v : ℕ) = p - (d₁ : ℕ)
        have : (d₁ : ℕ) < p := d₁.isLt
        omega
      have hvd₃ : ℓ % (p : ℤ) ≠ (v : ℤ) := by
        intro heq
        apply hv.2.2.2.1
        apply Fin.ext
        change (v : ℕ) = (ℓ % (p : ℤ)).toNat
        omega
      have hvd₄ : (p : ℤ) - ℓ % (p : ℤ) ≠ (v : ℤ) := by
        intro heq
        apply hv.2.2.2.2
        apply Fin.ext
        change (v : ℕ) = p - (d₃ : ℕ)
        have : (d₃ : ℕ) < p := d₃.isLt
        dsimp [d₃]
        omega
      have hd₁0 : (d₁ : ℕ) ≠ 0 := hd₁_pos.ne'
      have hlhs : 1 ≤ cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b d₁ := by
        rw [cosetShiftCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd₁0), add_zero, hcount_d,
          hd₁_val]
        simp only [↓reduceIte]
        omega
      have hrhs : cosetShiftCoeff n p (circulantQuarticFinset n k ℓ) a b v = 0 := by
        rw [cosetShiftCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv0), add_zero, hcount_d,
          ← hd₁_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hvd₁),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvd₂),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvd₃),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvd₄)]
        rfl
      refine ⟨d₁, v, ?_⟩
      omega
  exact quartic_coset_uniform_of_pair_ne hp hpn hreg hC h4 hpair

end QuarticCosetUniformity

/-! ### 5. Prime-Power Coset Decompositions -/

section PrimePowerDecompositions

private lemma fin_pred_pos_of_not_dvd {n m : ℕ} (hm0 : 0 < m) (hm : m ∣ n)
    {x : ℤ} (hx : ¬ (m : ℤ) ∣ x) :
    ∃ d : Fin m, 1 ≤ (d : ℕ) ∧ (d : ℕ) ≤ m - 1 ∧
      circulantGen n x ∈
        circulantGen n d • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) := by
  obtain ⟨d, hdm, hd⟩ := exists_lt_mem_leftCoset_circulantSubgroup (n := n) hm0 x
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, circulantGen_zero, one_smul, SetLike.mem_coe,
      mem_circulantSubgroup_iff_dvd hm] at hd
    exact hx hd
  exact ⟨⟨d, hdm⟩, Nat.pos_of_ne_zero hd0, Nat.le_pred_of_lt hdm, hd⟩

private lemma coset_disjoint_of_ne {n m : ℕ} (hm : m ∣ n) {x y : ℤ}
    (hne : circulantGen n x • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n y • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    {d : Fin m}
    (hx : circulantGen n x ∈
      circulantGen n d • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hy : circulantGen n y ∈
      circulantGen n d • (circulantSubgroup n m : Set (Multiplicative (ZMod n)))) :
    False := by
  rw [mem_leftCoset_circulantSubgroup_iff hm] at hx hy
  apply hne
  rw [leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hm]
  have hsub : x - y = (x - d) - (y - d) := by ring
  rw [hsub]
  exact dvd_sub hx hy

private lemma coset_same_of_dvd_sub {n m : ℕ} (hm : m ∣ n) {x y : ℤ} (hdvd : (m : ℤ) ∣ x - y) :
    circulantGen n x • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
      circulantGen n y • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) := by
  rw [leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hm]
  exact hdvd

private lemma coset_eq_of_mem_same {n m : ℕ} (hm : m ∣ n) {x y : ℤ} {d₁ d₂ : Fin m}
    (hsame : circulantGen n x • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
      circulantGen n y • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hx : circulantGen n x ∈
      circulantGen n d₁ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hy : circulantGen n y ∈
      circulantGen n d₂ • (circulantSubgroup n m : Set (Multiplicative (ZMod n)))) :
    d₁ = d₂ := by
  rw [leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hm] at hsame
  rw [mem_leftCoset_circulantSubgroup_iff hm] at hx hy
  have hdvd : (m : ℤ) ∣ (d₁ : ℤ) - (d₂ : ℤ) := by
    have hsub : (d₁ : ℤ) - d₂ = (y - d₂) - (x - d₁) + (x - y) := by ring
    rw [hsub]
    exact dvd_add (dvd_sub hy hx) hsame
  have h1 : ((d₁ : ℕ) : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr d₁.isLt
  have h2 : ((d₂ : ℕ) : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr d₂.isLt
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith
  have hval : (d₁ : ℕ) = (d₂ : ℕ) := by
    rw [hq0, mul_zero] at hq
    exact_mod_cast sub_eq_zero.mp hq
  exact Fin.ext hval

private lemma quartic_cosetShiftCoeff_formula {n m a b : ℕ} [NeZero n] (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    {i₁ i₂ i₃ i₄ : Fin m}
    (h₁ : circulantGen n k ∈
      circulantGen n i₁ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (h₂ : circulantGen n (-k) ∈
      circulantGen n i₂ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (h₃ : circulantGen n ℓ ∈
      circulantGen n i₃ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (h₄ : circulantGen n (-ℓ) ∈
      circulantGen n i₄ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (d : Fin m) :
    cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b d =
      ((if d = i₁ then 1 else 0) + (if d = i₂ then 1 else 0) +
        (if d = i₃ then 1 else 0) + (if d = i₄ then 1 else 0) : ℤ) +
        if (d : ℕ) = 0 then (b : ℤ) - a else 0 := by
  have heq : ∀ {x : ℤ} {i₀ : Fin m},
      circulantGen n x ∈
        circulantGen n i₀ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) →
      (x % (m : ℤ) = (d : ℤ) ↔ d = i₀) := fun {x i₀} hx ↦ by
    rw [← mod_cast_fin_eq_coset_iff hm]
    exact ⟨fun hd ↦ coset_eq_of_mem_same hm rfl hd hx, fun h ↦ h ▸ hx⟩
  rw [cosetShiftCoeff_def, cosetCount_quartic_eq_card_filter hm hreg d,
    Finset.card_filter, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    heq h₁, heq h₂, heq h₃, heq h₄]
  push_cast
  ring

private lemma quartic_two_pairs_coeffs {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk_nd : ¬ (m : ℤ) ∣ k) (hℓ_nd : ¬ (m : ℤ) ∣ ℓ)
    (hk_ne : circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hsame : (circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
        circulantGen n ℓ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ∧
      circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
        circulantGen n (-ℓ) • (circulantSubgroup n m : Set (Multiplicative (ZMod n)))) ∨
      (circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
        circulantGen n (-ℓ) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ∧
      circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) =
        circulantGen n ℓ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))) :
    cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b ⟨0, hm0⟩ = (b : ℤ) - a ∧
    ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ 1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ m - 1 ∧
      1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ m - 1 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₁ = 2 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₂ = 2 := by
  obtain ⟨i₁, hi₁_lo, hi₁_hi, hi₁_mem⟩ := fin_pred_pos_of_not_dvd hm0 hm hk_nd
  obtain ⟨i₂, hi₂_lo, hi₂_hi, hi₂_mem⟩ :=
    fin_pred_pos_of_not_dvd hm0 hm (fun h ↦ hk_nd (dvd_neg.mp h))
  obtain ⟨i₃, _, _, hi₃_mem⟩ := fin_pred_pos_of_not_dvd hm0 hm hℓ_nd
  obtain ⟨i₄, _, _, hi₄_mem⟩ :=
    fin_pred_pos_of_not_dvd hm0 hm (fun h ↦ hℓ_nd (dvd_neg.mp h))
  have hi₁₂ : i₁ ≠ i₂ := fun heq ↦ coset_disjoint_of_ne hm hk_ne hi₁_mem (heq ▸ hi₂_mem)
  have hi₁0 : (i₁ : ℕ) ≠ 0 := by omega
  have hi₂0 : (i₂ : ℕ) ≠ 0 := by omega
  have hcoeff := quartic_cosetShiftCoeff_formula (a := a) (b := b) hm hreg
    hi₁_mem hi₂_mem hi₃_mem hi₄_mem
  have hz1 : (⟨0, hm0⟩ : Fin m) ≠ i₁ := fun h ↦ hi₁0 (congrArg Fin.val h).symm
  have hz2 : (⟨0, hm0⟩ : Fin m) ≠ i₂ := fun h ↦ hi₂0 (congrArg Fin.val h).symm
  rcases hsame with ⟨hkl₁, hkl₂⟩ | ⟨hkl₁, hkl₂⟩
  · have hi₁₃ : i₁ = i₃ := coset_eq_of_mem_same hm hkl₁ hi₁_mem hi₃_mem
    have hi₂₄ : i₂ = i₄ := coset_eq_of_mem_same hm hkl₂ hi₂_mem hi₄_mem
    refine ⟨?_, i₁, i₂, hi₁₂, hi₁_lo, hi₁_hi, hi₂_lo, hi₂_hi, ?_, ?_⟩
    · simp [hcoeff ⟨0, hm0⟩, hz1, hz2, ← hi₁₃, ← hi₂₄]
    · simp [hcoeff i₁, hi₁0, hi₁₂, ← hi₁₃, ← hi₂₄]
    · simp [hcoeff i₂, hi₂0, hi₁₂.symm, ← hi₁₃, ← hi₂₄]
  · have hi₁₄ : i₁ = i₄ := coset_eq_of_mem_same hm hkl₁ hi₁_mem hi₄_mem
    have hi₂₃ : i₂ = i₃ := coset_eq_of_mem_same hm hkl₂ hi₂_mem hi₃_mem
    refine ⟨?_, i₁, i₂, hi₁₂, hi₁_lo, hi₁_hi, hi₂_lo, hi₂_hi, ?_, ?_⟩
    · simp [hcoeff ⟨0, hm0⟩, hz1, hz2, ← hi₁₄, ← hi₂₃]
    · simp [hcoeff i₁, hi₁0, hi₁₂, ← hi₁₄, ← hi₂₃]
    · simp [hcoeff i₂, hi₂0, hi₁₂.symm, ← hi₁₄, ← hi₂₃]

private lemma quartic_four_distinct_coeffs {n m a b : ℕ} [NeZero n] (hm0 : 0 < m) (hm : m ∣ n)
    {k ℓ : ℤ} (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk_nd : ¬ (m : ℤ) ∣ k) (hℓ_nd : ¬ (m : ℤ) ∣ ℓ)
    (hk_ne : circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hℓ_ne : circulantGen n ℓ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n (-ℓ) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hne₁₃ : circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n ℓ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hne₁₄ : circulantGen n k • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n (-ℓ) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hne₂₃ : circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n ℓ • (circulantSubgroup n m : Set (Multiplicative (ZMod n))))
    (hne₂₄ : circulantGen n (-k) • (circulantSubgroup n m : Set (Multiplicative (ZMod n))) ≠
      circulantGen n (-ℓ) • (circulantSubgroup n m : Set (Multiplicative (ZMod n)))) :
    cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b ⟨0, hm0⟩ = (b : ℤ) - a ∧
    ∃ i₁ i₂ i₃ i₄ : Fin m,
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧
      1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ m - 1 ∧ 1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ m - 1 ∧
      1 ≤ (i₃ : ℕ) ∧ (i₃ : ℕ) ≤ m - 1 ∧ 1 ≤ (i₄ : ℕ) ∧ (i₄ : ℕ) ≤ m - 1 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₂ = 1 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₃ = 1 ∧
      cosetShiftCoeff n m (circulantQuarticFinset n k ℓ) a b i₄ = 1 := by
  obtain ⟨i₁, hi₁_lo, hi₁_hi, hi₁_mem⟩ := fin_pred_pos_of_not_dvd hm0 hm hk_nd
  obtain ⟨i₂, hi₂_lo, hi₂_hi, hi₂_mem⟩ :=
    fin_pred_pos_of_not_dvd hm0 hm (fun h ↦ hk_nd (dvd_neg.mp h))
  obtain ⟨i₃, hi₃_lo, hi₃_hi, hi₃_mem⟩ := fin_pred_pos_of_not_dvd hm0 hm hℓ_nd
  obtain ⟨i₄, hi₄_lo, hi₄_hi, hi₄_mem⟩ :=
    fin_pred_pos_of_not_dvd hm0 hm (fun h ↦ hℓ_nd (dvd_neg.mp h))
  have hi₁₂ : i₁ ≠ i₂ := fun heq ↦ coset_disjoint_of_ne hm hk_ne hi₁_mem (heq ▸ hi₂_mem)
  have hi₃₄ : i₃ ≠ i₄ := fun heq ↦ coset_disjoint_of_ne hm hℓ_ne hi₃_mem (heq ▸ hi₄_mem)
  have hi₁₃ : i₁ ≠ i₃ := fun heq ↦ coset_disjoint_of_ne hm hne₁₃ hi₁_mem (heq ▸ hi₃_mem)
  have hi₁₄ : i₁ ≠ i₄ := fun heq ↦ coset_disjoint_of_ne hm hne₁₄ hi₁_mem (heq ▸ hi₄_mem)
  have hi₂₃ : i₂ ≠ i₃ := fun heq ↦ coset_disjoint_of_ne hm hne₂₃ hi₂_mem (heq ▸ hi₃_mem)
  have hi₂₄ : i₂ ≠ i₄ := fun heq ↦ coset_disjoint_of_ne hm hne₂₄ hi₂_mem (heq ▸ hi₄_mem)
  have hi₁0 : (i₁ : ℕ) ≠ 0 := by omega
  have hi₂0 : (i₂ : ℕ) ≠ 0 := by omega
  have hi₃0 : (i₃ : ℕ) ≠ 0 := by omega
  have hi₄0 : (i₄ : ℕ) ≠ 0 := by omega
  have hcoeff := quartic_cosetShiftCoeff_formula (a := a) (b := b) hm hreg
    hi₁_mem hi₂_mem hi₃_mem hi₄_mem
  have hz1 : (⟨0, hm0⟩ : Fin m) ≠ i₁ := fun h ↦ hi₁0 (congrArg Fin.val h).symm
  have hz2 : (⟨0, hm0⟩ : Fin m) ≠ i₂ := fun h ↦ hi₂0 (congrArg Fin.val h).symm
  have hz3 : (⟨0, hm0⟩ : Fin m) ≠ i₃ := fun h ↦ hi₃0 (congrArg Fin.val h).symm
  have hz4 : (⟨0, hm0⟩ : Fin m) ≠ i₄ := fun h ↦ hi₄0 (congrArg Fin.val h).symm
  refine ⟨?_, i₁, i₂, i₃, i₄, hi₁₂, hi₁₃, hi₁₄, hi₂₃, hi₂₄, hi₃₄,
    hi₁_lo, hi₁_hi, hi₂_lo, hi₂_hi, hi₃_lo, hi₃_hi, hi₄_lo, hi₄_hi, ?_, ?_, ?_, ?_⟩
  · simp [hcoeff ⟨0, hm0⟩, hz1, hz2, hz3, hz4]
  · simp [hcoeff i₁, hi₁0, hi₁₂, hi₁₃, hi₁₄]
  · simp [hcoeff i₂, hi₂0, hi₁₂.symm, hi₂₃, hi₂₄]
  · simp [hcoeff i₃, hi₃0, hi₁₃.symm, hi₂₃.symm, hi₃₄]
  · simp [hcoeff i₄, hi₄0, hi₁₄.symm, hi₂₄.symm, hi₃₄.symm]

/-- **Prime-power coset decomposition for odd primes**: for an odd prime `p`, `0 < α`,
`p ^ α ∣ n`, `k ≡ 1 [ZMOD p]`, `ℓ ≡ 1 [ZMOD p]`, and `4`-regular `circulantQuarticGraph n k ℓ`,
the coset separation and `cosetShiftCoeff` decompositions hold for
`H = circulantSubgroup n (p ^ α)`. -/
theorem prop_podd {n p α a b : ℕ} [NeZero n] (hp : p.Prime) (hp2 : p ≠ 2) (hα : 0 < α)
    (hdiv : p ^ α ∣ n) {k ℓ : ℤ} (hk : k ≡ 1 [ZMOD p]) (hℓ : ℓ ≡ 1 [ZMOD p])
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let H : Set (Multiplicative (ZMod n)) := circulantSubgroup n (p ^ α)
    (circulantGen n k • H ≠ circulantGen n (-k) • H ∧
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n k • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n (-k) • H ≠ circulantGen n ℓ • H) ∧
    ((p ^ α : ℤ) ∣ k - ℓ →
      circulantGen n k • H = circulantGen n ℓ • H ∧
      circulantGen n (-k) • H = circulantGen n (-ℓ) • H) ∧
    ((circulantGen n k • H = circulantGen n ℓ • H ∧
        circulantGen n (-k) • H = circulantGen n (-ℓ) • H) →
      cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos hp.pos α⟩ =
        (b : ℤ) - a ∧
      ∃ i₁ i₂ : Fin (p ^ α), i₁ ≠ i₂ ∧ 1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ p ^ α - 1 ∧
        1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ p ^ α - 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 2 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 2) ∧
    ((2 ≤ α ∧ circulantGen n k • H ≠ circulantGen n ℓ • H ∧
        circulantGen n (-k) • H ≠ circulantGen n (-ℓ) • H) →
      cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos hp.pos α⟩ =
        (b : ℤ) - a ∧
      ∃ i₁ i₂ i₃ i₄ : Fin (p ^ α),
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧
        1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ p ^ α - 1 ∧ 1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ p ^ α - 1 ∧
        1 ≤ (i₃ : ℕ) ∧ (i₃ : ℕ) ≤ p ^ α - 1 ∧ 1 ≤ (i₄ : ℕ) ∧ (i₄ : ℕ) ≤ p ^ α - 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₃ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₄ = 1) := by
  intro H
  have hm0 : 0 < p ^ α := pow_pos hp.pos α
  have hp_dvd_pow : (p : ℤ) ∣ ((p ^ α : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p hα.ne'
  have hpk : ¬ (p : ℤ) ∣ k := fun h ↦ by
    have hd1 : (p : ℤ) ∣ 1 - k := Int.modEq_iff_dvd.mp hk
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ((dvd_sub_left h).mp hd1))
  have hpℓ : ¬ (p : ℤ) ∣ ℓ := fun h ↦ by
    have hd1 : (p : ℤ) ∣ 1 - ℓ := Int.modEq_iff_dvd.mp hℓ
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ((dvd_sub_left h).mp hd1))
  have hpak : ¬ ((p ^ α : ℕ) : ℤ) ∣ k := fun h ↦ hpk (hp_dvd_pow.trans h)
  have hpaℓ : ¬ ((p ^ α : ℕ) : ℤ) ∣ ℓ := fun h ↦ hpℓ (hp_dvd_pow.trans h)
  have hkl_sum : ¬ ((p ^ α : ℕ) : ℤ) ∣ k + ℓ := fun h ↦ by
    have hp_sum : (p : ℤ) ∣ k + ℓ := hp_dvd_pow.trans h
    have hmod2 : k + ℓ ≡ 2 [ZMOD p] := by simpa using hk.add hℓ
    have hd2 : (p : ℤ) ∣ 2 - (k + ℓ) := Int.modEq_iff_dvd.mp hmod2
    have hp2' : p ∣ 2 := Int.natCast_dvd_natCast.mp ((dvd_sub_left hp_sum).mp hd2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2')
  have hpart1 :
      circulantGen n k • H ≠ circulantGen n (-k) • H ∧
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n k • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n (-k) • H ≠ circulantGen n ℓ • H := by
    dsimp only [H]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv]
      exact_mod_cast hpak
    · rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv]
      exact_mod_cast hpaℓ
    · rw [ne_eq, leftCoset_circulantGen_eq_iff, sub_neg_eq_add, mem_circulantSubgroup_iff_dvd hdiv]
      exact hkl_sum
    · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv, neg_sub_left,
        dvd_neg, add_comm]
      exact hkl_sum
  refine ⟨hpart1, fun hdvd ↦ ?_, fun hsame ↦ ?_, fun ⟨_, hne₁, hne₂⟩ ↦ ?_⟩
  · refine ⟨coset_same_of_dvd_sub hdiv (by exact_mod_cast hdvd),
      coset_same_of_dvd_sub hdiv ?_⟩
    have heq : -k - -ℓ = -(k - ℓ) := by ring
    rw [heq, dvd_neg]
    exact_mod_cast hdvd
  · exact quartic_two_pairs_coeffs hm0 hdiv hreg hpak hpaℓ hpart1.1 (Or.inl hsame)
  · exact quartic_four_distinct_coeffs hm0 hdiv hreg hpak hpaℓ hpart1.1 hpart1.2.1
      hne₁ hpart1.2.2.1 hpart1.2.2.2 hne₂

/-- **Prime-power coset decomposition for `p = 2`**: for `2 ≤ α`, `2 ^ α ∣ n`, odd `k, ℓ`, and
`4`-regular `circulantQuarticGraph n k ℓ`, the coset separation and `cosetShiftCoeff`
decompositions hold for `H = circulantSubgroup n (2 ^ α)`. -/
theorem prop_even2 {n α a b : ℕ} [NeZero n] (hα : 2 ≤ α) (hdiv : 2 ^ α ∣ n)
    {k ℓ : ℤ} (hk : Odd k) (hℓ : Odd ℓ)
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let H : Set (Multiplicative (ZMod n)) := circulantSubgroup n (2 ^ α)
    (circulantGen n k • H ≠ circulantGen n (-k) • H ∧
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H) ∧
    ((2 ^ α : ℤ) ∣ k - ℓ →
      circulantGen n k • H = circulantGen n ℓ • H ∧
      circulantGen n (-k) • H = circulantGen n (-ℓ) • H) ∧
    ((2 ^ α : ℤ) ∣ k + ℓ →
      circulantGen n k • H = circulantGen n (-ℓ) • H ∧
      circulantGen n (-k) • H = circulantGen n ℓ • H) ∧
    (((circulantGen n k • H = circulantGen n ℓ • H ∧
        circulantGen n (-k) • H = circulantGen n (-ℓ) • H) ∨
      (circulantGen n k • H = circulantGen n (-ℓ) • H ∧
        circulantGen n (-k) • H = circulantGen n ℓ • H)) →
      cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos two_pos α⟩ =
        (b : ℤ) - a ∧
      ∃ i₁ i₂ : Fin (2 ^ α), i₁ ≠ i₂ ∧ 1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ 2 ^ α - 1 ∧
        1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ 2 ^ α - 1 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 2 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 2) ∧
    ((3 ≤ α ∧ circulantGen n k • H ≠ circulantGen n ℓ • H ∧
        circulantGen n (-k) • H ≠ circulantGen n (-ℓ) • H ∧
        circulantGen n k • H ≠ circulantGen n (-ℓ) • H ∧
        circulantGen n (-k) • H ≠ circulantGen n ℓ • H) →
      cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos two_pos α⟩ =
        (b : ℤ) - a ∧
      ∃ i₁ i₂ i₃ i₄ : Fin (2 ^ α),
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧
        1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ 2 ^ α - 1 ∧ 1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ 2 ^ α - 1 ∧
        1 ≤ (i₃ : ℕ) ∧ (i₃ : ℕ) ≤ 2 ^ α - 1 ∧ 1 ≤ (i₄ : ℕ) ∧ (i₄ : ℕ) ≤ 2 ^ α - 1 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 1 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₃ = 1 ∧
        cosetShiftCoeff n (2 ^ α) (circulantQuarticFinset n k ℓ) a b i₄ = 1) := by
  intro H
  have hm0 : 0 < 2 ^ α := pow_pos two_pos α
  have h2_dvd_sub : (2 : ℤ) ∣ (2 ^ (α - 1) : ℤ) := by
    exact_mod_cast dvd_pow_self 2 (by omega : α - 1 ≠ 0)
  have h2_dvd_pow : (2 : ℤ) ∣ ((2 ^ α : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self 2 (by omega : α ≠ 0)
  have hnot2k : ¬ (2 : ℤ) ∣ k := fun h ↦
    (Int.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h)
  have hnot2ℓ : ¬ (2 : ℤ) ∣ ℓ := fun h ↦
    (Int.not_even_iff_odd.mpr hℓ) (even_iff_two_dvd.mpr h)
  have hpak : ¬ ((2 ^ α : ℕ) : ℤ) ∣ k := fun h ↦ hnot2k (h2_dvd_pow.trans h)
  have hpaℓ : ¬ ((2 ^ α : ℕ) : ℤ) ∣ ℓ := fun h ↦ hnot2ℓ (h2_dvd_pow.trans h)
  have hpart1 :
      circulantGen n k • H ≠ circulantGen n (-k) • H ∧
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H := by
    dsimp only [H]
    refine ⟨?_, ?_⟩
    · rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_two (by omega) hdiv]
      exact fun h ↦ hnot2k (h2_dvd_sub.trans (by exact_mod_cast h))
    · rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_two (by omega) hdiv]
      exact fun h ↦ hnot2ℓ (h2_dvd_sub.trans (by exact_mod_cast h))
  refine ⟨hpart1, fun hdvd ↦ ?_, fun hdvd ↦ ?_, fun hsame ↦ ?_,
      fun ⟨_, hne₁₃, hne₂₄, hne₁₄, hne₂₃⟩ ↦ ?_⟩
  · refine ⟨coset_same_of_dvd_sub hdiv (by exact_mod_cast hdvd),
      coset_same_of_dvd_sub hdiv ?_⟩
    have heq : -k - -ℓ = -(k - ℓ) := by ring
    rw [heq, dvd_neg]
    exact_mod_cast hdvd
  · refine ⟨coset_same_of_dvd_sub hdiv (by simpa [sub_neg_eq_add] using hdvd),
      coset_same_of_dvd_sub hdiv ?_⟩
    have heq : -k - ℓ = -(k + ℓ) := by ring
    rw [heq, dvd_neg]
    exact_mod_cast hdvd
  · exact quartic_two_pairs_coeffs hm0 hdiv hreg hpak hpaℓ hpart1.1 hsame
  · exact quartic_four_distinct_coeffs hm0 hdiv hreg hpak hpaℓ hpart1.1 hpart1.2
      hne₁₃ hne₁₄ hne₂₃ hne₂₄

/-- **Prime-power coset decomposition when `p` divides exactly one jump**: for prime `p`,
`0 < α`, `p ^ α ∣ n`, `(¬ p ∣ k ∧ p ∣ ℓ) ∨ (p ∣ k ∧ ¬ p ∣ ℓ)`, and `4`-regular
`circulantQuarticGraph n k ℓ`, the coset separation and `cosetShiftCoeff` decompositions hold for
`H = circulantSubgroup n (p ^ α)`. -/
theorem prop_podd2 {n p α a b : ℕ} [NeZero n] (hp : p.Prime) (hα : 0 < α) (hdiv : p ^ α ∣ n)
    {k ℓ : ℤ} (hkl : (¬ (p : ℤ) ∣ k ∧ (p : ℤ) ∣ ℓ) ∨ ((p : ℤ) ∣ k ∧ ¬ (p : ℤ) ∣ ℓ))
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    let H : Set (Multiplicative (ZMod n)) := circulantSubgroup n (p ^ α)
    (circulantGen n k • H ≠ circulantGen n ℓ • H ∧
      circulantGen n k • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n (-k) • H ≠ circulantGen n ℓ • H ∧
      circulantGen n (-k) • H ≠ circulantGen n (-ℓ) • H) ∧
    (p ≠ 2 →
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H ∨
      circulantGen n k • H ≠ circulantGen n (-k) • H) ∧
    ((p ≠ 2 ∧ (circulantGen n ℓ • H = circulantGen n (-ℓ) • H ∨
        circulantGen n k • H = circulantGen n (-k) • H)) →
      cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos hp.pos α⟩ =
        (b : ℤ) - a + 2 ∧
      ∃ i₁ i₂ : Fin (p ^ α), i₁ ≠ i₂ ∧ 1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ p ^ α - 1 ∧
        1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ p ^ α - 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 1) ∧
    ((2 ≤ α ∧ p ≠ 2 ∧ circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H ∧
        circulantGen n k • H ≠ circulantGen n (-k) • H) →
      cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b ⟨0, pow_pos hp.pos α⟩ =
        (b : ℤ) - a ∧
      ∃ i₁ i₂ i₃ i₄ : Fin (p ^ α),
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧
        1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ p ^ α - 1 ∧ 1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ p ^ α - 1 ∧
        1 ≤ (i₃ : ℕ) ∧ (i₃ : ℕ) ≤ p ^ α - 1 ∧ 1 ≤ (i₄ : ℕ) ∧ (i₄ : ℕ) ≤ p ^ α - 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₃ = 1 ∧
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₄ = 1) := by
  intro H
  have hm0 : 0 < p ^ α := pow_pos hp.pos α
  let z₀ : Fin (p ^ α) := ⟨0, hm0⟩
  have hp_dvd_pow : (p : ℤ) ∣ ((p ^ α : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p hα.ne'
  have hnot_dvd_pm : ∀ x y : ℤ, ¬ (p : ℤ) ∣ x → (p : ℤ) ∣ y →
      ¬ (p : ℤ) ∣ x - y ∧ ¬ (p : ℤ) ∣ x + y := fun x y hx hy ↦
    ⟨fun h ↦ hx ((dvd_sub_left hy).mp h), fun h ↦ hx ((dvd_add_left hy).mp h)⟩
  have hpart1 :
      circulantGen n k • H ≠ circulantGen n ℓ • H ∧
      circulantGen n k • H ≠ circulantGen n (-ℓ) • H ∧
      circulantGen n (-k) • H ≠ circulantGen n ℓ • H ∧
      circulantGen n (-k) • H ≠ circulantGen n (-ℓ) • H := by
    dsimp only [H]
    rcases hkl with ⟨hk, hℓ⟩ | ⟨hk, hℓ⟩
    · obtain ⟨hsub, hadd⟩ := hnot_dvd_pm k ℓ hk hℓ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv]
        exact fun h ↦ hsub (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, sub_neg_eq_add,
          mem_circulantSubgroup_iff_dvd hdiv]
        exact fun h ↦ hadd (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv,
          neg_sub_left, dvd_neg, add_comm]
        exact fun h ↦ hadd (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv,
          neg_sub_neg, ← dvd_neg, neg_sub]
        exact fun h ↦ hsub (hp_dvd_pow.trans h)
    · obtain ⟨hsub, hadd⟩ := hnot_dvd_pm ℓ k hℓ hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv,
          ← dvd_neg, neg_sub]
        exact fun h ↦ hsub (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, sub_neg_eq_add,
          mem_circulantSubgroup_iff_dvd hdiv, add_comm]
        exact fun h ↦ hadd (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv,
          neg_sub_left, dvd_neg]
        exact fun h ↦ hadd (hp_dvd_pow.trans h)
      · rw [ne_eq, leftCoset_circulantGen_eq_iff, mem_circulantSubgroup_iff_dvd hdiv,
          neg_sub_neg]
        exact fun h ↦ hsub (hp_dvd_pow.trans h)
  have hpart2 : p ≠ 2 →
      circulantGen n ℓ • H ≠ circulantGen n (-ℓ) • H ∨
      circulantGen n k • H ≠ circulantGen n (-k) • H := fun hp2 ↦ by
    dsimp only [H]
    rcases hkl with ⟨hk, _⟩ | ⟨_, hℓ⟩
    · right
      rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv]
      exact fun h ↦ hk (hp_dvd_pow.trans (by exact_mod_cast h))
    · left
      rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv]
      exact fun h ↦ hℓ (hp_dvd_pow.trans (by exact_mod_cast h))
  refine ⟨hpart1, hpart2, fun ⟨hp2, hsame⟩ ↦ ?_, fun ⟨_, hp2, hne_ℓ, hne_k⟩ ↦ ?_⟩
  · have hcase (x y : ℤ) (hx : ¬ (p : ℤ) ∣ x) (hy : ((p ^ α : ℕ) : ℤ) ∣ y)
        (hxy : (x = k ∧ y = ℓ) ∨ (x = ℓ ∧ y = k)) :
        cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b z₀ = (b : ℤ) - a + 2 ∧
        ∃ i₁ i₂ : Fin (p ^ α), i₁ ≠ i₂ ∧ 1 ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) ≤ p ^ α - 1 ∧
          1 ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) ≤ p ^ α - 1 ∧
          cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₁ = 1 ∧
          cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b i₂ = 1 := by
      have hx_pa : ¬ ((p ^ α : ℕ) : ℤ) ∣ x := fun h ↦ hx (hp_dvd_pow.trans h)
      have hx_coset_ne : circulantGen n x • H ≠ circulantGen n (-x) • H := by
        dsimp only [H]
        rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv]
        exact_mod_cast hx_pa
      have hy_coset0 : circulantGen n y ∈
          circulantGen n z₀ • (circulantSubgroup n (p ^ α) : Set (Multiplicative (ZMod n))) := by
        rw [mem_leftCoset_circulantSubgroup_iff hdiv]
        simpa [z₀] using hy
      have hny_coset0 : circulantGen n (-y) ∈
          circulantGen n z₀ • (circulantSubgroup n (p ^ α) : Set (Multiplicative (ZMod n))) := by
        rw [mem_leftCoset_circulantSubgroup_iff hdiv]
        simpa [z₀] using dvd_neg.mpr hy
      obtain ⟨i₁, hi₁_lo, hi₁_hi, hi₁_mem⟩ := fin_pred_pos_of_not_dvd hm0 hdiv hx_pa
      obtain ⟨i₂, hi₂_lo, hi₂_hi, hi₂_mem⟩ :=
        fin_pred_pos_of_not_dvd hm0 hdiv (fun h ↦ hx_pa (dvd_neg.mp h))
      have hi₁₂ : i₁ ≠ i₂ := fun heq ↦
        coset_disjoint_of_ne hdiv hx_coset_ne hi₁_mem (heq ▸ hi₂_mem)
      have hz1 : z₀ ≠ i₁ := fun h ↦ (Nat.pos_of_ne_zero (by omega) : 0 < (i₁ : ℕ)).ne'
        (congrArg Fin.val h).symm
      have hz2 : z₀ ≠ i₂ := fun h ↦ (Nat.pos_of_ne_zero (by omega) : 0 < (i₂ : ℕ)).ne'
        (congrArg Fin.val h).symm
      have hcoeff (d : Fin (p ^ α)) :
          cosetShiftCoeff n (p ^ α) (circulantQuarticFinset n k ℓ) a b d =
            ((if d = i₁ then 1 else 0) + (if d = i₂ then 1 else 0) +
              (if d = z₀ then 2 else 0) : ℤ) +
              if (d : ℕ) = 0 then (b : ℤ) - a else 0 := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hf := quartic_cosetShiftCoeff_formula (a := a) (b := b) hdiv hreg
            hi₁_mem hi₂_mem hy_coset0 hny_coset0 d
          rw [hf]; ring_nf
          have h2 : (if d = z₀ then (1 : ℤ) else 0) + (if d = z₀ then 1 else 0) =
              if d = z₀ then 2 else 0 := by split_ifs <;> norm_num
          linarith
        · have hf := quartic_cosetShiftCoeff_formula (a := a) (b := b) hdiv hreg
            hy_coset0 hny_coset0 hi₁_mem hi₂_mem d
          rw [hf]; ring_nf
          have h2 : (if d = z₀ then (1 : ℤ) else 0) + (if d = z₀ then 1 else 0) =
              if d = z₀ then 2 else 0 := by split_ifs <;> norm_num
          linarith
      refine ⟨?_, i₁, i₂, hi₁₂, hi₁_lo, hi₁_hi, hi₂_lo, hi₂_hi, ?_, ?_⟩
      · simp [hcoeff z₀, hz1, hz2, z₀]; ring
      · simp [hcoeff i₁, hi₁₂, hz1.symm]; omega
      · simp [hcoeff i₂, hi₁₂.symm, hz2.symm]; omega
    rcases hsame with hℓ_same | hk_same
    · have hpaℓ : ((p ^ α : ℕ) : ℤ) ∣ ℓ := by
        dsimp only [H] at hℓ_same
        rw [leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv] at hℓ_same
        exact_mod_cast hℓ_same
      have hk_ndvd : ¬ (p : ℤ) ∣ k := by
        rcases hkl with ⟨hk', _⟩ | ⟨_, hℓ'⟩
        · exact hk'
        · exact False.elim (hℓ' (hp_dvd_pow.trans hpaℓ))
      exact hcase k ℓ hk_ndvd hpaℓ (Or.inl ⟨rfl, rfl⟩)
    · have hpak : ((p ^ α : ℕ) : ℤ) ∣ k := by
        dsimp only [H] at hk_same
        rw [leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv] at hk_same
        exact_mod_cast hk_same
      have hℓ_ndvd : ¬ (p : ℤ) ∣ ℓ := by
        rcases hkl with ⟨hk', _⟩ | ⟨_, hℓ'⟩
        · exact False.elim (hk' (hp_dvd_pow.trans hpak))
        · exact hℓ'
      exact hcase ℓ k hℓ_ndvd hpak (Or.inr ⟨rfl, rfl⟩)
  · have hpak : ¬ ((p ^ α : ℕ) : ℤ) ∣ k := by
      dsimp only [H] at hne_k
      rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv] at hne_k
      exact_mod_cast hne_k
    have hpaℓ : ¬ ((p ^ α : ℕ) : ℤ) ∣ ℓ := by
      dsimp only [H] at hne_ℓ
      rw [ne_eq, leftCoset_circulantGen_eq_neg_iff_of_odd_prime hp hp2 hdiv] at hne_ℓ
      exact_mod_cast hne_ℓ
    exact quartic_four_distinct_coeffs hm0 hdiv hreg hpak hpaℓ hne_k hne_ℓ
      hpart1.1 hpart1.2.1 hpart1.2.2.1 hpart1.2.2.2

end PrimePowerDecompositions

end Papers.arxiv_2609_09414
