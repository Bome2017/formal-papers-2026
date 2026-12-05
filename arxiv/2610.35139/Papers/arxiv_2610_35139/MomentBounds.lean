module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35139.Distortion
public import Papers.arxiv_2610_35139.Preliminaries

/-!
# Stage Factorizations, Fiber Bounds, and Moment Euler Products

This module develops the stage-wise ideal factorization (`stagePrefix`, `stagePrimePartExp`), the
fiber-count fraction identity and union bound (`\eqref{eq:alphaUnion}`), Lemma 3.6
(`lem:generalMoment` / `\eqref{eq:generalMoment}` and `\eqref{eq:sharpFirstMoment}`), the general
`k`-th moment Euler-product factorization (`sum_lcm_distortNu_div_absNorm_eq` and its
infinite-series upper bound `sum_lcm_distortNu_div_absNorm_le_tsum`), and Proposition 3.7
(`prop:firstSecond` / `\eqref{eq:firstMomentProduct}` and `\eqref{eq:secondMomentProduct}`) over a
Dedekind domain `D`.

## Main declarations

- **Finiteness of ideal divisors**: `Papers.arxiv_2610_35139.instFintypeSubtypeDvd`.
- **Stage factorization**: `Papers.arxiv_2610_35139.stagePrefix`,
  `Papers.arxiv_2610_35139.stagePrefix_def`,
  `Papers.arxiv_2610_35139.coe_stagePrefix`, `Papers.arxiv_2610_35139.stagePrimePartExp`,
  `Papers.arxiv_2610_35139.stagePrimePartExp_def`,
  `Papers.arxiv_2610_35139.stagePrefix_dvd_stageModulus`,
  `Papers.arxiv_2610_35139.stagePrefix_mul_stagePrime_pow`,
  `Papers.arxiv_2610_35139.one_le_stagePrimePartExp_of_mem_stageIndices`,
  `Papers.arxiv_2610_35139.absNorm_eq_absNorm_stagePrefix_mul_of_mem_stageIndices`, and
  `Papers.arxiv_2610_35139.isCoprime_stagePrefix_stagePrime_pow`.
- **Fiber fraction and union bound**:
  `Papers.arxiv_2610_35139.card_stageFiber_inter_coset_div_eq`,
  `Papers.arxiv_2610_35139.stageAlpha_le_sum_stageIndices`.
- **General and sharp moment bounds (Lemma 3.6)**:
  `Papers.arxiv_2610_35139.stageMoment1_le_sharp`,
  `Papers.arxiv_2610_35139.stageMoment_kth_le`.
- **Euler-product factorization and Proposition 3.7**:
  `Papers.arxiv_2610_35139.sum_lcm_distortNu_div_absNorm_eq`,
  `Papers.arxiv_2610_35139.summable_pow_diff_div_pow`,
  `Papers.arxiv_2610_35139.sum_lcm_distortNu_div_absNorm_le_tsum`,
  `Papers.arxiv_2610_35139.stageMoment1_le_prod`, and
  `Papers.arxiv_2610_35139.stageMoment2_le_prod`.

## Source correspondence

- `arXiv:2610.35139`: Section 3 (from `\eqref{eq:alphaUnion}` through `\label{prop:firstSecond}` /
  `\eqref{eq:secondMomentProduct}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain

open scoped nonZeroDivisors

section LocalHelpers

private lemma ideal_ne_bot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    (Q : Ideal D) ≠ ⊥ := by
  simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2

private lemma quot_finite {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (Q : (Ideal D)⁰) : Finite (D ⧸ (Q : Ideal D)) :=
  Ring.HasFiniteQuotients.finiteQuotient (ideal_ne_bot Q)

private lemma natCard_quot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    Nat.card (D ⧸ (Q : Ideal D)) = Ideal.absNorm (Q : Ideal D) := by
  rw [Ideal.absNorm_of_ne_bot (ideal_ne_bot Q), Submodule.cardQuot_apply]

private lemma natCard_factor_fiber {D : Type*} [CommRing D] [IsDedekindDomain D]
    {I J : (Ideal D)⁰} (hIJ : (I : Ideal D) ≤ (J : Ideal D)) (y : D ⧸ (J : Ideal D)) :
    Nat.card {x : D ⧸ (I : Ideal D) // Ideal.Quotient.factor hIJ x = y} *
      Ideal.absNorm (J : Ideal D) = Ideal.absNorm (I : Ideal D) := by
  let g := (Ideal.Quotient.factor hIJ).toAddMonoidHom
  have hg := Ideal.Quotient.factor_surjective hIJ
  have hpre : ∀ t : Set (D ⧸ (J : Ideal D)),
      Nat.card (g ⁻¹' t) = Nat.card g.ker * Nat.card t := fun t ↦ by
    let e := QuotientAddGroup.quotientKerEquivOfSurjective g hg
    have hp : g ⁻¹' t = QuotientAddGroup.mk ⁻¹' (e ⁻¹' t) := rfl
    rw [hp, Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet g.ker (e ⁻¹' t)),
      Nat.card_prod, Nat.card_preimage_of_injective e.injective (by simp [e.surjective.range_eq])]
  have hnum := hpre {y}; have hden := hpre Set.univ
  rw [Set.preimage_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_coe_set_eq,
    Set.ncard_univ, natCard_quot I, natCard_quot J] at hden
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq {y}, Set.ncard_singleton, mul_one] at hnum
  have hset : g ⁻¹' {y} = {x : D ⧸ (I : Ideal D) | Ideal.Quotient.factor hIJ x = y} := rfl
  rw [← Nat.card_coe_set_eq, hset, Set.coe_ofPred] at hnum; rw [hden, ← hnum]

private lemma stageFiber_norm_pos {D Λ : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] [Fintype Λ] (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (0 : ℝ) < ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  have h1 := one_lt_absNorm_stagePrime I i; positivity

private lemma stageCrtEquiv_mk {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]
    (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) (w : D) :
    stageCrtEquiv I i (Ideal.Quotient.mk _ w) =
      (Ideal.Quotient.mk _ w, Ideal.Quotient.mk _ w) := rfl

/-- Canonical finiteness instance for nonzero divisors of a nonzero ideal `Q : (Ideal D)⁰`. -/
noncomputable instance instFintypeSubtypeDvd {D : Type*} [CommRing D] [IsDedekindDomain D]
    (Q : (Ideal D)⁰) :
    Fintype {J : (Ideal D)⁰ // (J : Ideal D) ∣ (Q : Ideal D)} := by
  have hfin : Fintype {J : Ideal D // J ∣ (Q : Ideal D)} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd (Q : Ideal D)
      (by simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2)
  have hfinite : Finite {J : (Ideal D)⁰ // (J : Ideal D) ∣ (Q : Ideal D)} :=
    Finite.of_injective (fun J : {J : (Ideal D)⁰ // (J : Ideal D) ∣ (Q : Ideal D)} ↦
      (⟨(J.1 : Ideal D), J.2⟩ : {J : Ideal D // J ∣ (Q : Ideal D)}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : {J : Ideal D // J ∣ (Q : Ideal D)} ↦
        (p : Ideal D)) h))
  exact @Fintype.ofFinite _ hfinite

private lemma iInf_dvd_stageModulus_mem {D Λ : Type*} [CommRing D] [IsDedekindDomain D]
    [Fintype Λ] {I : Λ → (Ideal D)⁰} {i : Fin (stageCount I)} {k : ℕ}
    (H : Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}) :
    ⨅ m : Fin k, ((H m).1 : Ideal D) ∈ (Ideal D)⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
  exact ne_bot_of_le_ne_bot (ideal_ne_bot (stageModulus I i.1))
    (le_iInf fun m ↦ Ideal.dvd_iff_le.mp (H m).2)

end LocalHelpers

section StageFactorization

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]

/-- The `< i`-stage prime-power prefix `H_J = ∏_{j < i} p_j^{v_{p_j}(J)}` of a nonzero
ideal `J`. -/
noncomputable def stagePrefix (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) (J : (Ideal D)⁰) :
    (Ideal D)⁰ :=
  ⟨∏ j : Fin (stageCount I) with j.1 < i.1, (stagePrime I j).asIdeal ^
    Multiset.count (stagePrime I j).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)), by
    rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I j).ne_bot⟩

/-- Definitional expansion of `Papers.arxiv_2610_35139.stagePrefix`. -/
theorem stagePrefix_def (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) (J : (Ideal D)⁰) :
    stagePrefix I i J =
      ⟨∏ j : Fin (stageCount I) with j.1 < i.1, (stagePrime I j).asIdeal ^
        Multiset.count (stagePrime I j).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)), by
        rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
        intro j _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I j).ne_bot⟩ :=
  rfl

/-- Coercion of `stagePrefix I i J` to `Ideal D`. -/
@[simp, grind =]
theorem coe_stagePrefix (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) (J : (Ideal D)⁰) :
    ((stagePrefix I i J : (Ideal D)⁰) : Ideal D) =
      ∏ j : Fin (stageCount I) with j.1 < i.1, (stagePrime I j).asIdeal ^
        Multiset.count (stagePrime I j).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)) :=
  rfl

/-- The exponent `r_J` of `stagePrime I i` in the prime factorization of `J : (Ideal D)⁰`. -/
noncomputable def stagePrimePartExp (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (J : (Ideal D)⁰) : ℕ :=
  Multiset.count (stagePrime I i).asIdeal
    (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D))

/-- Definitional expansion of `Papers.arxiv_2610_35139.stagePrimePartExp`. -/
theorem stagePrimePartExp_def (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (J : (Ideal D)⁰) :
    stagePrimePartExp I i J =
      Multiset.count (stagePrime I i).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)) :=
  rfl

/-- If `J ∣ Q_{i+1}`, then `stagePrefix I i J ∣ Q_i`. -/
theorem stagePrefix_dvd_stageModulus (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    {J : (Ideal D)⁰} (hJ : (J : Ideal D) ∣ (stageModulus I (i.1 + 1) : Ideal D)) :
    (stagePrefix I i J : Ideal D) ∣ (stageModulus I i.1 : Ideal D) := by
  rw [coe_stagePrefix, coe_stageModulus]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _ ?_
  exact Ideal.count_le_of_ideal_ge
    (Ideal.le_of_dvd (dvd_trans hJ (stageModulus_dvd_coveringLcm I (i.1 + 1))))
    (ideal_ne_bot (coveringLcm I)) _

/-- Stage factorization: if `J ∣ Q_{i+1}`, then `H_J * p_i^{r_J} = J`. -/
theorem stagePrefix_mul_stagePrime_pow (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    {J : (Ideal D)⁰} (hJ : (J : Ideal D) ∣ (stageModulus I (i.1 + 1) : Ideal D)) :
    (stagePrefix I i J : Ideal D) * (stagePrime I i).asIdeal ^ stagePrimePartExp I i J =
      (J : Ideal D) := by
  have hJ_Q : (J : Ideal D) ∣ (coveringLcm I : Ideal D) :=
    dvd_trans hJ (stageModulus_dvd_coveringLcm I (i.1 + 1))
  have hfp := prod_stagePrime_pow_count_eq I hJ_Q
  have hnot : (Finset.univ.filter fun j : Fin (stageCount I) ↦ ¬ j.1 < i.1) =
      Finset.univ.filter fun j : Fin (stageCount I) ↦ i.1 ≤ j.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hsuf : (∏ j : Fin (stageCount I) with i.1 ≤ j.1, (stagePrime I j).asIdeal ^
      Multiset.count (stagePrime I j).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D))) =
      (stagePrime I i).asIdeal ^ stagePrimePartExp I i J := by
    refine Finset.prod_eq_single i (fun j hj hji ↦ ?_)
      (fun hnotmem ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) hnotmem)
    have hnot_mem : (stagePrime I j).asIdeal ∉
        UniqueFactorizationMonoid.normalizedFactors (J : Ideal D) := fun hm ↦ by
      have hdvd := Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff (ideal_ne_bot J)).mp hm).2
      have hpQ : (stagePrime I j).asIdeal ∣ (stageModulus I (i.1 + 1) : Ideal D) :=
        dvd_trans hdvd hJ
      rw [coe_stageModulus] at hpQ
      obtain ⟨j', hj', hpj'⟩ := (stagePrime I j).prime.exists_mem_finset_dvd hpQ
      have heq := stagePrime_injective I (HeightOneSpectrum.ext
        ((stagePrime I j').isMaximal.eq_of_le (stagePrime I j).isPrime.ne_top
          (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hpj'))).symm)
      have h1 := (Finset.mem_filter.mp hj).2; have h2 := (Finset.mem_filter.mp hj').2
      subst heq; exact hji (Fin.ext (by omega))
    rw [Multiset.count_eq_zero_of_notMem hnot_mem, pow_zero, Ideal.one_eq_top]
  rw [coe_stagePrefix, ← hsuf, ← hnot,
    Finset.prod_filter_mul_prod_filter_not (p := fun j : Fin (stageCount I) ↦ j.1 < i.1)]
  exact hfp

/-- For any index `l ∈ stageIndices I i`, the `p_i`-exponent satisfies
`1 ≤ stagePrimePartExp I i (I l) ≤ stageExp I i`. -/
theorem one_le_stagePrimePartExp_of_mem_stageIndices (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) {l : Λ} (hl : l ∈ stageIndices I i) :
    1 ≤ stagePrimePartExp I i (I l) ∧ stagePrimePartExp I i (I l) ≤ stageExp I i := by
  obtain ⟨h1, h2⟩ := (mem_stageIndices_iff I i l).mp hl
  have hge1 : 1 ≤ stagePrimePartExp I i (I l) := by
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hr0 ↦ h2 ?_)
    have hmul := stagePrefix_mul_stagePrime_pow I i h1
    rw [hr0, pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hmul
    rw [← hmul]
    exact stagePrefix_dvd_stageModulus I i h1
  have hle : stagePrimePartExp I i (I l) ≤ stageExp I i :=
    Ideal.count_le_of_ideal_ge (Ideal.le_of_dvd (coveringLcm_dvd I l))
      (ideal_ne_bot (coveringLcm I)) _
  exact ⟨hge1, hle⟩

/-- Norm multiplicativity for the stage factorization of `I l` (`l ∈ stageIndices I i`). -/
theorem absNorm_eq_absNorm_stagePrefix_mul_of_mem_stageIndices (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) {l : Λ} (hl : l ∈ stageIndices I i) :
    Ideal.absNorm (I l : Ideal D) =
      Ideal.absNorm (stagePrefix I i (I l) : Ideal D) *
        (stagePrime I i).asIdeal.absNorm ^ stagePrimePartExp I i (I l) := by
  have h1 := ((mem_stageIndices_iff I i l).mp hl).1
  have hmul := congrArg Ideal.absNorm (stagePrefix_mul_stagePrime_pow I i h1)
  rw [map_mul, map_pow] at hmul
  exact hmul.symm

/-- `stagePrefix I i J` and `(stagePrime I i).asIdeal ^ r` are coprime. -/
theorem isCoprime_stagePrefix_stagePrime_pow (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (J : (Ideal D)⁰) (r : ℕ) :
    IsCoprime (stagePrefix I i J : Ideal D) ((stagePrime I i).asIdeal ^ r) := by
  rw [coe_stagePrefix]
  exact IsCoprime.prod_left fun j hj ↦ HeightOneSpectrum.isCoprime_pow_of_ne _ _
    (fun h ↦ (Finset.mem_filter.mp hj).2.ne (congrArg Fin.val (stagePrime_injective I h))) _ _

private lemma stageIndices_mapHR_card_le (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    {s k : ℕ} (hmult : coveringMultiplicity I ≤ s)
    (p : (Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}) ×
      (Fin k → Finset.Icc 1 (stageExp I i))) :
    (Finset.univ.filter fun ℓ : Fin k → stageIndices I i ↦
      (fun m ↦ (⟨stagePrefix I i (I (ℓ m).1), stagePrefix_dvd_stageModulus I i
          ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1⟩ :
          {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}),
        fun m ↦ ⟨stagePrimePartExp I i (I (ℓ m).1), Finset.mem_Icc.mpr
          (one_le_stagePrimePartExp_of_mem_stageIndices I i (ℓ m).2)⟩) = p).card ≤ s ^ k := by
  classical
  let mapHR : (Fin k → stageIndices I i) →
      (Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}) ×
        (Fin k → Finset.Icc 1 (stageExp I i)) := fun ℓ ↦
    (fun m ↦ ⟨stagePrefix I i (I (ℓ m).1),
        stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1⟩,
      fun m ↦ ⟨stagePrimePartExp I i (I (ℓ m).1), Finset.mem_Icc.mpr
        (one_le_stagePrimePartExp_of_mem_stageIndices I i (ℓ m).2)⟩)
  let target : Fin k → (Ideal D)⁰ := fun m ↦
    ⟨((p.1 m).1 : Ideal D) * (stagePrime I i).asIdeal ^ (p.2 m).1, by
      rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
      exact mul_ne_zero (ideal_ne_bot (p.1 m).1) (pow_ne_zero _ (stagePrime I i).ne_bot)⟩
  let inj : {ℓ : Fin k → stageIndices I i // mapHR ℓ = p} →
      ∀ m : Fin k, {l : Λ // I l = target m} := fun ⟨ℓ, hℓp⟩ m ↦
    ⟨(ℓ m).1, Subtype.ext (by
      have h1 := ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1
      have hfac := stagePrefix_mul_stagePrime_pow I i h1
      have hp1 := congrArg (fun q ↦ ((q m).1 : Ideal D)) (congrArg Prod.fst hℓp)
      have hp2 := congrArg Subtype.val (congrFun (congrArg Prod.snd hℓp) m)
      dsimp only [mapHR] at hp1 hp2
      rw [← hfac, hp1, hp2])⟩
  have hinj : Function.Injective inj := fun ⟨ℓ₁, _⟩ ⟨ℓ₂, _⟩ h ↦
    Subtype.ext (funext fun m ↦ Subtype.ext (congrArg
      (fun x : {l : Λ // I l = target m} ↦ (x : Λ)) (congrFun h m)))
  rw [← Fintype.card_subtype]
  calc Fintype.card {ℓ : Fin k → stageIndices I i // mapHR ℓ = p}
      ≤ Fintype.card (∀ m : Fin k, {l : Λ // I l = target m}) :=
        Fintype.card_le_of_injective inj hinj
    _ = ∏ m : Fin k, Fintype.card {l : Λ // I l = target m} := Fintype.card_pi
    _ ≤ ∏ _m : Fin k, s := Finset.prod_le_prod fun m _ ↦ by
        rw [← Nat.card_eq_fintype_card]
        exact (coveringMultiplicity_le_iff I s).mp hmult (target m)
    _ = s ^ k := by rw [Finset.prod_const, Finset.card_fin]

end StageFactorization

section FiberFraction

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

/-- Exact fiber-count identity for a single residue class `coset (a₀ l) (I l)` exposed at stage `i`:
`|F_i(x) ∩ (a_l + I_l)| / |F_i(x)| = q_i^{-r_l} * 1_{x ∈ a_l + H_l}`. -/
theorem card_stageFiber_inter_coset_div_eq (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) {l : Λ} (hl : l ∈ stageIndices I i)
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) :
    (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
      stageProj I i y = x ∧
        y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
          coset (a₀ l) (I l : Ideal D)} : ℝ) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) =
      @ite ℝ (x ∈ Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
          coset (a₀ l) (stagePrefix I i (I l) : Ideal D))
        (Classical.propDecidable _)
        (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I l))⁻¹ 0 := by
  classical
  have hQi1 : (stageModulus I (i.1 + 1) : Ideal D) ≤ (I l : Ideal D) :=
    Ideal.dvd_iff_le.mp ((mem_stageIndices_iff I i l).mp hl).1
  have hH_dvd := stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i l).mp hl).1
  have hHQi : (stageModulus I i.1 : Ideal D) ≤ (stagePrefix I i (I l) : Ideal D) :=
    Ideal.dvd_iff_le.mp hH_dvd
  let H := stagePrefix I i (I l)
  let r := stagePrimePartExp I i (I l)
  let p := (stagePrime I i).asIdeal
  let v := stageExp I i
  obtain ⟨hr1, hrv⟩ := one_le_stagePrimePartExp_of_mem_stageIndices I i hl
  have hmul : (H : Ideal D) * p ^ r = (I l : Ideal D) :=
    stagePrefix_mul_stagePrime_pow I i ((mem_stageIndices_iff I i l).mp hl).1
  have hcop : IsCoprime (H : Ideal D) (p ^ r) :=
    isCoprime_stagePrefix_stagePrime_pow I i (I l) r
  have hpr_le : p ^ v ≤ p ^ r := Ideal.dvd_iff_le.mp (pow_dvd_pow p hrv)
  let P_v : (Ideal D)⁰ := ⟨p ^ v, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
    exact pow_ne_zero _ (stagePrime I i).ne_bot⟩
  let P_r : (Ideal D)⁰ := ⟨p ^ r, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
    exact pow_ne_zero _ (stagePrime I i).ne_bot⟩
  have hmk_iff : ∀ {Q₀ J₀ : (Ideal D)⁰} (hQJ : (Q₀ : Ideal D) ≤ (J₀ : Ideal D)) (w : D),
      Ideal.Quotient.mk (Q₀ : Ideal D) w ∈
        Ideal.Quotient.mk (Q₀ : Ideal D) '' coset (a₀ l) (J₀ : Ideal D) ↔
        w - a₀ l ∈ (J₀ : Ideal D) := fun {Q₀ J₀} hQJ w ↦
    ⟨fun ⟨_, hu, huw⟩ ↦ ((isPeriodicMod_mono hQJ (isPeriodicMod_coset (a₀ l) J₀)).mem_iff_of_mk_eq
      huw).mp hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have hequiv_y : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
          coset (a₀ l) (I l : Ideal D) ↔
        stageProj I i y ∈ Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
            coset (a₀ l) (H : Ideal D) ∧
          Ideal.Quotient.factor hpr_le (stageCrtEquiv I i y).2 =
            Ideal.Quotient.mk (P_r : Ideal D) (a₀ l) := fun y ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmk_iff hQi1 w, stageProj_mk, stageCrtEquiv_mk, hmk_iff hHQi w]
    change w - a₀ l ∈ (I l : Ideal D) ↔ w - a₀ l ∈ (H : Ideal D) ∧
      Ideal.Quotient.factor hpr_le (Ideal.Quotient.mk (P_v : Ideal D) w) =
        Ideal.Quotient.mk (P_r : Ideal D) (a₀ l)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← hmul,
      Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
  split_ifs with hx
  · have hcard_eq : Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
        stageProj I i y = x ∧
          y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
            coset (a₀ l) (I l : Ideal D)} =
        Nat.card {z : D ⧸ (P_v : Ideal D) //
          Ideal.Quotient.factor hpr_le z = Ideal.Quotient.mk (P_r : Ideal D) (a₀ l)} := by
      refine Nat.card_congr
        { toFun := fun ⟨y, hy⟩ ↦ ⟨(stageCrtEquiv I i y).2, ((hequiv_y y).mp hy.2).2⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨(stageCrtEquiv I i).symm (x, z), by
            have h1 : stageProj I i ((stageCrtEquiv I i).symm (x, z)) = x := by
              rw [← stageCrtEquiv_fst, (stageCrtEquiv I i).apply_symm_apply]
            have h2 : (stageCrtEquiv I i ((stageCrtEquiv I i).symm (x, z))).2 = z := by
              rw [(stageCrtEquiv I i).apply_symm_apply]
            refine ⟨h1, (hequiv_y _).mpr ⟨h1.symm ▸ hx, h2.symm ▸ hz⟩⟩⟩
          left_inv := fun ⟨y, _hy⟩ ↦ Subtype.ext (by
            dsimp only
            have hp : (x, (stageCrtEquiv I i y).2) = stageCrtEquiv I i y :=
              Prod.ext ((stageCrtEquiv_fst I i y).trans _hy.1).symm rfl
            rw [hp, (stageCrtEquiv I i).symm_apply_apply])
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext
            (congrArg Prod.snd ((stageCrtEquiv I i).apply_symm_apply (x, z))) }
    have hfib := natCard_factor_fiber (I := P_v) (J := P_r) hpr_le
      (Ideal.Quotient.mk (P_r : Ideal D) (a₀ l))
    have hfib_real : (Nat.card {z : D ⧸ (P_v : Ideal D) //
        Ideal.Quotient.factor hpr_le z = Ideal.Quotient.mk (P_r : Ideal D) (a₀ l)} : ℝ) *
        ((p.absNorm : ℝ) ^ r) = ((p.absNorm : ℝ) ^ v) := by
      have hfib' : Nat.card {z : D ⧸ (P_v : Ideal D) //
          Ideal.Quotient.factor hpr_le z = Ideal.Quotient.mk (P_r : Ideal D) (a₀ l)} *
          p.absNorm ^ r = p.absNorm ^ v := by
        simpa only [P_v, P_r, map_pow] using hfib
      exact_mod_cast hfib'
    have hpr_pos : (0 : ℝ) < (p.absNorm : ℝ) ^ r := by
      have h1 := one_lt_absNorm_stagePrime I i; positivity
    have hpv_pos : (0 : ℝ) < (p.absNorm : ℝ) ^ v := stageFiber_norm_pos I i
    rw [hcard_eq, eq_div_of_mul_eq hpr_pos.ne' hfib_real]
    change (((p.absNorm : ℝ) ^ v) / ((p.absNorm : ℝ) ^ r)) / ((p.absNorm : ℝ) ^ v) = _
    dsimp only [p, r, v] at hpr_pos hpv_pos ⊢
    field_simp [hpr_pos.ne', hpv_pos.ne']
  · have hemp : IsEmpty {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
        stageProj I i y = x ∧
          y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
            coset (a₀ l) (I l : Ideal D)} :=
      ⟨fun ⟨y, hy1, hy2⟩ ↦ hx (hy1 ▸ ((hequiv_y y).mp hy2).1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- Fiber-counting union bound for `stageAlpha`:
`α_i(x) ≤ ∑_{λ ∈ Λ_i} q_i^{-r_λ} * 1_{x ≡ a_λ (mod H_λ)}`. -/
theorem stageAlpha_le_sum_stageIndices (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) (x : D ⧸ (stageModulus I i.1 : Ideal D)) :
    stageAlpha a₀ I i x ≤
      ∑ l ∈ stageIndices I i,
        @ite ℝ (x ∈ Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
            coset (a₀ l) (stagePrefix I i (I l) : Ideal D))
          (Classical.propDecidable _)
          (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I l))⁻¹ 0 := by
  classical
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite _)
  let mk1 := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D)
  have hsub : Finset.univ.filter (fun y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) ↦
      stageProj I i y = x ∧ y ∈ mk1 '' stageSet a₀ I i) ⊆
      (stageIndices I i).biUnion (fun l ↦ Finset.univ.filter fun y ↦
        stageProj I i y = x ∧ y ∈ mk1 '' coset (a₀ l) (I l : Ideal D)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨w, hwS, rfl⟩ := hy.2.2
    rw [mem_stageSet_iff] at hwS
    obtain ⟨l, hl, hwl⟩ := hwS
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hy.2.1, ⟨w, hwl, rfl⟩⟩⟩
  have hcard : Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
      stageProj I i y = x ∧ y ∈ mk1 '' stageSet a₀ I i} ≤
      ∑ l ∈ stageIndices I i, Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
        stageProj I i y = x ∧ y ∈ mk1 '' coset (a₀ l) (I l : Ideal D)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_real : (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
      stageProj I i y = x ∧ y ∈ mk1 '' stageSet a₀ I i} : ℝ) ≤
      ∑ l ∈ stageIndices I i,
        (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
          stageProj I i y = x ∧ y ∈ mk1 '' coset (a₀ l) (I l : Ideal D)} : ℝ) := by
    exact_mod_cast hcard
  rw [stageAlpha_def]
  calc (Nat.card {y // stageProj I i y = x ∧ y ∈ mk1 '' stageSet a₀ I i} : ℝ) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)
      ≤ (∑ l ∈ stageIndices I i,
          (Nat.card {y // stageProj I i y = x ∧
            y ∈ mk1 '' coset (a₀ l) (I l : Ideal D)} : ℝ)) /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) :=
        div_le_div_of_nonneg_right hcard_real (stageFiber_norm_pos I i).le
    _ = ∑ l ∈ stageIndices I i,
          (Nat.card {y // stageProj I i y = x ∧
            y ∈ mk1 '' coset (a₀ l) (I l : Ideal D)} : ℝ) /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := Finset.sum_div _ _ _
    _ = ∑ l ∈ stageIndices I i,
          @ite ℝ (x ∈ Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
              coset (a₀ l) (stagePrefix I i (I l) : Ideal D))
            (Classical.propDecidable _)
            (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I l))⁻¹ 0 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        exact card_stageFiber_inter_coset_div_eq a₀ I i hl x

end FiberFraction

section GeneralMoments

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

private lemma distortExp_ite_quotProj_eq (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) (c : ℝ) {S : Set D}
    (hS : IsPeriodicMod (stageModulus I k.1) S) :
    distortExp a₀ I θ k (fun z ↦
      @ite ℝ (quotProj I k.1 z ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' S)
        (Classical.propDecidable _) c 0) =
      c * distortSetMeas a₀ I θ k S := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortExp_eq_sum, distortSetMeas_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mem_mk_image_iff_quotProj I k.1 hS z]
  split_ifs <;> ring

private lemma sum_Icc_one_inv_pow_le (n : ℕ) {q : ℝ} (hq : 1 < q) :
    ∑ r ∈ Finset.Icc 1 n, (q ^ r)⁻¹ ≤ 1 / (q - 1) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hid : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (q ^ r)⁻¹ = (1 - (q ^ m)⁻¹) / (q - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      have hm : q ^ m ≠ 0 := pow_ne_zero m hq0.ne'
      field_simp [hq1.ne', hq0.ne', hm]
      ring
  rw [hid n]
  have hle : 1 - (q ^ n)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
  exact div_le_div_of_nonneg_right hle hq1.le

/-- Sharp first-moment upper bound:
`M_i^{(1)} ≤ ∑_{λ ∈ Λ_i} q_i^{-r_λ} * ν(H_λ) / N(H_λ)`. -/
theorem stageMoment1_le_sharp (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) :
    stageMoment1 a₀ I θ i ≤
      ∑ l ∈ stageIndices I i,
        (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I l))⁻¹ *
          (distortNu I θ (stagePrefix I i (I l) : Ideal D) /
            (Ideal.absNorm (stagePrefix I i (I l) : Ideal D) : ℝ)) := by
  classical
  rw [stageMoment1_def]
  have hmono := distortExp_mono a₀ I hθ i.castSucc fun z ↦
    stageAlpha_le_sum_stageIndices a₀ I i (quotProj I i.1 z)
  rw [distortExp_sum] at hmono
  refine hmono.trans (Finset.sum_le_sum fun l hl ↦ ?_)
  have hH_dvd := stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i l).mp hl).1
  have hper : IsPeriodicMod (stageModulus I i.castSucc.1)
      (coset (a₀ l) (stagePrefix I i (I l) : Ideal D)) :=
    isPeriodicMod_mono (Ideal.dvd_iff_le.mp hH_dvd) (isPeriodicMod_coset (a₀ l) _)
  rw [show i.1 = i.castSucc.1 from rfl,
    distortExp_ite_quotProj_eq a₀ I θ i.castSucc _ hper]
  have hcos := distortSetMeas_coset_le a₀ I hθ i.castSucc
    (dvd_trans hH_dvd (stageModulus_dvd_coveringLcm I i.1)) (a₀ l)
  have hsup : (stagePrefix I i (I l) : Ideal D) ⊔ (stageModulus I i.castSucc.1 : Ideal D) =
      (stagePrefix I i (I l) : Ideal D) :=
    sup_eq_left.mpr (Ideal.dvd_iff_le.mp hH_dvd)
  rw [hsup] at hcos
  exact mul_le_mul_of_nonneg_left hcos (by positivity)

private lemma stageAlpha_pow_le_sum (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) (k : ℕ) (z : D ⧸ (coveringLcm I : Ideal D)) :
    stageAlpha a₀ I i (quotProj I i.1 z) ^ k ≤
      ∑ ℓ : (Fin k → stageIndices I i),
        (∏ m : Fin k,
          (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I (ℓ m).1))⁻¹) *
          @ite ℝ (∀ m : Fin k, quotProj I i.1 z ∈
              Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
                coset (a₀ (ℓ m).1) (stagePrefix I i (I (ℓ m).1) : Ideal D))
            (Classical.propDecidable _) 1 0 := by
  classical
  have h1 := pow_le_pow_left₀ (stageAlpha_nonneg a₀ I i (quotProj I i.1 z))
    (stageAlpha_le_sum_stageIndices a₀ I i (quotProj I i.1 z)) k
  rw [← Finset.sum_attach (stageIndices I i) (fun l ↦
      @ite ℝ (quotProj I i.1 z ∈ Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
          coset (a₀ l) (stagePrefix I i (I l) : Ideal D))
        (Classical.propDecidable _)
        (((stagePrime I i).asIdeal.absNorm : ℝ) ^ stagePrimePartExp I i (I l))⁻¹ 0)] at h1
  change _ ≤ (∑ l : stageIndices I i, _) ^ k at h1
  rw [Fintype.sum_pow] at h1
  refine h1.trans_eq (Fintype.sum_congr _ _ fun ℓ ↦ ?_)
  split_ifs with hall
  · rw [mul_one]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs <;> [rfl; exact absurd (hall m) ‹_›]
  · rw [mul_zero]
    push Not at hall
    obtain ⟨m₀, hm₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (ite_eq_right fun h ↦ absurd h hm₀)

private lemma distortExp_stageIndices_iInter_le (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) (k : ℕ) (ℓ : Fin k → stageIndices I i) :
    distortExp a₀ I θ i.castSucc (fun z ↦
        @ite ℝ (∀ m : Fin k, quotProj I i.1 z ∈
          Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
            coset (a₀ (ℓ m).1) (stagePrefix I i (I (ℓ m).1) : Ideal D))
          (Classical.propDecidable _) 1 0) ≤
      distortNu I θ (⨅ m : Fin k, (stagePrefix I i (I (ℓ m).1) : Ideal D)) /
        (Ideal.absNorm (⨅ m : Fin k, (stagePrefix I i (I (ℓ m).1) : Ideal D)) : ℝ) := by
  classical
  let Hℓ : Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)} :=
    fun m ↦ ⟨stagePrefix I i (I (ℓ m).1),
      stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1⟩
  let Sℓ : Set D := ⋂ m : Fin k, coset (a₀ (ℓ m).1) ((Hℓ m).1 : Ideal D)
  have hSℓ_per : IsPeriodicMod (stageModulus I i.castSucc.1) Sℓ :=
    isPeriodicMod_iInter fun m ↦ isPeriodicMod_mono (Ideal.dvd_iff_le.mp (Hℓ m).2)
      (isPeriodicMod_coset (a₀ (ℓ m).1) (Hℓ m).1)
  have hSℓ_perQ : IsPeriodicMod (coveringLcm I) Sℓ :=
    isPeriodicMod_mono (Ideal.dvd_iff_le.mp (stageModulus_dvd_coveringLcm I i.1)) hSℓ_per
  have hind : ∀ z : D ⧸ (coveringLcm I : Ideal D),
      (∀ m : Fin k, quotProj I i.1 z ∈
        Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
          coset (a₀ (ℓ m).1) ((Hℓ m).1 : Ideal D)) ↔
        z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' Sℓ := fun z ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hm_iff : ∀ m : Fin k,
        quotProj I i.1 (Ideal.Quotient.mk (coveringLcm I : Ideal D) w) ∈
          Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
            coset (a₀ (ℓ m).1) ((Hℓ m).1 : Ideal D) ↔
          w ∈ coset (a₀ (ℓ m).1) ((Hℓ m).1 : Ideal D) := fun m ↦ by
      have hpm := isPeriodicMod_mono (Ideal.dvd_iff_le.mp (Hℓ m).2)
        (isPeriodicMod_coset (a₀ (ℓ m).1) (Hℓ m).1)
      rw [quotProj_mk]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ (hpm.mem_iff_of_mk_eq huw).mp hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
    simp_rw [hm_iff]
    exact ⟨fun hw ↦ ⟨w, Set.mem_iInter.mpr hw, rfl⟩,
      fun ⟨u, hu, huw⟩ ↦ Set.mem_iInter.mp ((hSℓ_perQ.mem_iff_of_mk_eq huw).mp hu)⟩
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hmeas_eq : distortExp a₀ I θ i.castSucc (fun z ↦
        @ite ℝ (∀ m : Fin k, quotProj I i.1 z ∈
          Ideal.Quotient.mk (stageModulus I i.1 : Ideal D) ''
            coset (a₀ (ℓ m).1) ((Hℓ m).1 : Ideal D)) (Classical.propDecidable _) 1 0) =
      distortSetMeas a₀ I θ i.castSucc Sℓ := by
    rw [distortExp_eq_sum, distortSetMeas_eq_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [hind z]
    split_ifs <;> simp
  rw [hmeas_eq]
  by_cases hne : Sℓ.Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hSℓ_cos : Sℓ = coset b (⨅ m : Fin k, ((Hℓ m).1 : Ideal D)) := by
      ext x
      simp only [Sℓ, Set.mem_iInter, mem_coset, Submodule.mem_iInf]
      refine forall_congr' fun m ↦ ?_
      have hbm := (Set.mem_iInter.mp hb m)
      rw [mem_coset] at hbm
      constructor
      · intro hxm; simpa only [sub_sub_sub_cancel_right] using ((Hℓ m).1 : Ideal D).sub_mem hxm hbm
      · intro hxb; simpa only [sub_add_sub_cancel] using ((Hℓ m).1 : Ideal D).add_mem hxb hbm
    let L₀ : (Ideal D)⁰ := ⟨⨅ m : Fin k, ((Hℓ m).1 : Ideal D), iInf_dvd_stageModulus_mem Hℓ⟩
    have hL0_dvd : (L₀ : Ideal D) ∣ (stageModulus I i.1 : Ideal D) :=
      Ideal.dvd_iff_le.mpr (le_iInf fun m ↦ Ideal.dvd_iff_le.mp (Hℓ m).2)
    have hcos := distortSetMeas_coset_le a₀ I hθ i.castSucc
      (dvd_trans hL0_dvd (stageModulus_dvd_coveringLcm I i.1)) b
    have hsup : (L₀ : Ideal D) ⊔ (stageModulus I i.castSucc.1 : Ideal D) = (L₀ : Ideal D) :=
      sup_eq_left.mpr (Ideal.dvd_iff_le.mp hL0_dvd)
    rw [hsup] at hcos
    simpa only [hSℓ_cos] using hcos
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, distortSetMeas_empty]
    exact div_nonneg (zero_le_one.trans (one_le_distortNu I hθ _)) (Nat.cast_nonneg _)

/-- General `k`-th moment bound (`1 ≤ k`) for a family of multiplicity at most `s`:
`E_{i-1}[α_i^k] ≤ (s / (q_i - 1))^k * ∑_{H_1,...,H_k ∣ Q_{i-1}} ν(lcm(H_1,...,H_k)) / N(...)`. -/
theorem stageMoment_kth_le (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {s k : ℕ} (hk : 1 ≤ k)
    (hmult : coveringMultiplicity I ≤ s) (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) :
    distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) ≤
      ((s : ℝ) / ((stagePrime I i).asIdeal.absNorm - 1 : ℝ)) ^ k *
        ∑ H : (Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}),
          distortNu I θ (⨅ m : Fin k, ((H m).1 : Ideal D)) /
            (Ideal.absNorm (⨅ m : Fin k, ((H m).1 : Ideal D)) : ℝ) := by
  classical
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' =>
    let k := k' + 1
    let q_i : ℝ := ((stagePrime I i).asIdeal.absNorm : ℝ)
    have hqi_gt : 1 < q_i := Nat.one_lt_cast.mpr (one_lt_absNorm_stagePrime I i)
    let HSpace := Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}
    let RSpace := Fin k → Finset.Icc 1 (stageExp I i)
    let W : HSpace → ℝ := fun H ↦ distortNu I θ (⨅ m : Fin k, ((H m).1 : Ideal D)) /
      (Ideal.absNorm (⨅ m : Fin k, ((H m).1 : Ideal D)) : ℝ)
    have hW_nonneg : ∀ H, 0 ≤ W H := fun H ↦
      div_nonneg (zero_le_one.trans (one_le_distortNu I hθ _)) (Nat.cast_nonneg _)
    have hexp1 : distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) ≤
        ∑ ℓ : (Fin k → stageIndices I i),
          (∏ m : Fin k, (q_i ^ stagePrimePartExp I i (I (ℓ m).1))⁻¹) *
            W (fun m ↦ ⟨stagePrefix I i (I (ℓ m).1), stagePrefix_dvd_stageModulus I i
              ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1⟩) := by
      have hm := distortExp_mono a₀ I hθ i.castSucc (stageAlpha_pow_le_sum a₀ I i k)
      rw [distortExp_sum] at hm
      refine hm.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      rw [distortExp_const_mul]
      exact mul_le_mul_of_nonneg_left (distortExp_stageIndices_iInter_le a₀ I hθ i k ℓ)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
    let mapHR : (Fin k → stageIndices I i) → HSpace × RSpace := fun ℓ ↦
      (fun m ↦ ⟨stagePrefix I i (I (ℓ m).1),
          stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i (ℓ m).1).mp (ℓ m).2).1⟩,
        fun m ↦ ⟨stagePrimePartExp I i (I (ℓ m).1), Finset.mem_Icc.mpr
          (one_le_stagePrimePartExp_of_mem_stageIndices I i (ℓ m).2)⟩)
    have hfib_sum : (∑ ℓ : (Fin k → stageIndices I i),
          (∏ m : Fin k, (q_i ^ stagePrimePartExp I i (I (ℓ m).1))⁻¹) * W (mapHR ℓ).1) =
        ∑ p : HSpace × RSpace,
          ((Finset.univ.filter fun ℓ : (Fin k → stageIndices I i) ↦ mapHR ℓ = p).card : ℝ) *
            ((∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := mapHR) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hconst : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin k → stageIndices I i ↦ mapHR ℓ = p),
          (∏ m : Fin k, (q_i ^ stagePrimePartExp I i (I (ℓ m).1))⁻¹) * W (mapHR ℓ).1 =
            (∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1 := fun ℓ hℓ ↦ by
        have hℓp := (Finset.mem_filter.mp hℓ).2
        rw [congrArg Prod.fst hℓp]
        congr 1
        exact Finset.prod_congr rfl fun m _ ↦ congrArg (fun t ↦ (q_i ^ t)⁻¹)
          (congrArg Subtype.val (congrFun (congrArg Prod.snd hℓp) m))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hbound2 : (∑ p : HSpace × RSpace,
          ((Finset.univ.filter fun ℓ : (Fin k → stageIndices I i) ↦ mapHR ℓ = p).card : ℝ) *
            ((∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1)) ≤
        ∑ p : HSpace × RSpace, (s : ℝ) ^ k * ((∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1) := by
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hW_nonneg p.1))
      exact_mod_cast stageIndices_mapHR_card_le I i hmult p
    have hfactor_sum : (∑ p : HSpace × RSpace,
          (s : ℝ) ^ k * ((∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1)) =
        (s : ℝ) ^ k * (∑ r : RSpace, ∏ m : Fin k, (q_i ^ (r m).1)⁻¹) * ∑ H : HSpace, W H := by
      rw [Fintype.sum_prod_type]
      have h1 : (∑ H : HSpace, ∑ r : RSpace, (s : ℝ) ^ k *
            ((∏ m : Fin k, (q_i ^ (r m).1)⁻¹) * W H)) =
          ∑ H : HSpace, ((s : ℝ) ^ k * W H) *
            (∑ r : RSpace, ∏ m : Fin k, (q_i ^ (r m).1)⁻¹) := by
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hR_sum : (∑ r : RSpace, ∏ m : Fin k, (q_i ^ (r m).1)⁻¹) =
        (∑ r ∈ Finset.Icc 1 (stageExp I i), (q_i ^ r)⁻¹) ^ k := by
      rw [← Finset.sum_attach (Finset.Icc 1 (stageExp I i)) (fun r ↦ (q_i ^ r)⁻¹)]
      change _ = (∑ r : Finset.Icc 1 (stageExp I i), (q_i ^ r.1)⁻¹) ^ k
      rw [Fintype.sum_pow]
    have hR_le : (∑ r ∈ Finset.Icc 1 (stageExp I i), (q_i ^ r)⁻¹) ^ k ≤ (1 / (q_i - 1)) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_Icc_one_inv_pow_le (stageExp I i) hqi_gt) k
    have hW_sum_nonneg : 0 ≤ ∑ H : HSpace, W H := Finset.sum_nonneg fun H _ ↦ hW_nonneg H
    calc distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k)
        ≤ ∑ p : HSpace × RSpace,
            ((Finset.univ.filter fun ℓ : (Fin k → stageIndices I i) ↦ mapHR ℓ = p).card : ℝ) *
              ((∏ m : Fin k, (q_i ^ (p.2 m).1)⁻¹) * W p.1) := hexp1.trans_eq hfib_sum
      _ ≤ (s : ℝ) ^ k * (∑ r : RSpace, ∏ m : Fin k, (q_i ^ (r m).1)⁻¹) * ∑ H : HSpace, W H :=
          hbound2.trans_eq hfactor_sum
      _ ≤ (s : ℝ) ^ k * (1 / (q_i - 1)) ^ k * ∑ H : HSpace, W H := by rw [hR_sum]; gcongr
      _ = ((s : ℝ) / (q_i - 1)) ^ k * ∑ H : HSpace, W H := by
          rw [div_pow, one_pow, mul_one_div, div_pow]

end GeneralMoments

section EulerFactorization

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]

private lemma distortNu_prod_of_pairwise_isCoprime {ι : Type*} (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (s : Finset ι) (f : ι → Ideal D)
    (hcop : (s : Set ι).Pairwise fun a b ↦ IsCoprime (f a) (f b)) :
    distortNu I θ (∏ a ∈ s, f a) = ∏ a ∈ s, distortNu I θ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcop_a : IsCoprime (f a) (∏ b ∈ s, f b) :=
      IsCoprime.prod_right fun b hb ↦ hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, distortNu_mul_of_isCoprime I θ hcop_a,
      ih (hcop.mono (by rw [Finset.coe_insert]; exact Set.subset_insert a s))]

private lemma multiset_count_prod_stagePrime_pow (I : Λ → (Ideal D)⁰)
    (s : Finset (Fin (stageCount I))) (e : Fin (stageCount I) → ℕ)
    {j₀ : Fin (stageCount I)} (hj₀ : j₀ ∈ s) :
    Multiset.count (stagePrime I j₀).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors
        (∏ j ∈ s, (stagePrime I j).asIdeal ^ e j)) = e j₀ := by
  classical
  let m : Multiset (Ideal D) := ∑ j ∈ s, Multiset.replicate (e j) (stagePrime I j).asIdeal
  have hm_prod : m.prod = ∏ j ∈ s, (stagePrime I j).asIdeal ^ e j := by
    clear j₀ hj₀
    dsimp only [m]
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Multiset.prod_add, Multiset.prod_replicate, ih,
        Finset.prod_insert hj]
  have hm_prime : ∀ p ∈ m, Prime p := by
    intro p hp
    simp only [m, Multiset.mem_sum, Multiset.mem_replicate] at hp
    obtain ⟨j, _, _, rfl⟩ := hp
    exact Ideal.prime_of_isPrime (stagePrime I j).ne_bot (stagePrime I j).isPrime
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (∏ j ∈ s, (stagePrime I j).asIdeal ^ e j) = m := by
    rw [← hm_prod]
    exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hm_prime
  rw [hnf, Multiset.count_sum']
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
    rw [Multiset.count_replicate, ite_eq_right]
    exact fun heq ↦ absurd (stagePrime_injective I (HeightOneSpectrum.ext heq)) hj)
    (fun hnot ↦ absurd hj₀ hnot)]
  simp

private lemma card_sup_fin_eq {k v r : ℕ} (hr : 1 ≤ r) (hrv : r ≤ v) :
    (Finset.univ.filter fun e : Fin k → Fin (v + 1) ↦
      Finset.univ.sup (fun m ↦ (e m).1) = r).card = (r + 1) ^ k - r ^ k := by
  classical
  let A : ℕ → Finset (Fin k → Fin (v + 1)) := fun b ↦
    Finset.univ.filter fun e : Fin k → Fin (v + 1) ↦ ∀ m, (e m).1 ≤ b
  have hA_card : ∀ b, b ≤ v → (A b).card = (b + 1) ^ k := fun b hb ↦ by
    have heqv : {e : Fin k → Fin (v + 1) // e ∈ A b} ≃ (Fin k → Fin (b + 1)) :=
      { toFun := fun ⟨e, he⟩ m ↦ ⟨(e m).1, Nat.lt_succ_of_le ((Finset.mem_filter.mp he).2 m)⟩
        invFun := fun f ↦ ⟨fun m ↦ ⟨(f m).1, Nat.lt_succ_of_le (Nat.le_trans
          (Nat.le_of_lt_succ (f m).2) hb)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ Nat.le_of_lt_succ (f m).2⟩⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (funext fun m ↦ Fin.ext rfl)
        right_inv := fun f ↦ funext fun m ↦ Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hsub : A (r - 1) ⊆ A r := fun e he ↦ by
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, fun m ↦ (he.2 m).trans (Nat.sub_le r 1)⟩
  have heq_sdiff : (Finset.univ.filter fun e : Fin k → Fin (v + 1) ↦
      Finset.univ.sup (fun m ↦ (e m).1) = r) = A r \ A (r - 1) := by
    ext e
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_forall,
      not_le]
    constructor
    · intro hsup
      refine ⟨fun m ↦ hsup ▸ Finset.le_sup (f := fun m : Fin k ↦ (e m).1) (Finset.mem_univ m), ?_⟩
      by_contra hle
      push Not at hle
      have hle_sup : Finset.univ.sup (fun m ↦ (e m).1) ≤ r - 1 :=
        Finset.sup_le fun m _ ↦ hle m
      omega
    · rintro ⟨hle, m₀, hm₀⟩
      have hsup_le : Finset.univ.sup (fun m ↦ (e m).1) ≤ r := Finset.sup_le fun m _ ↦ hle m
      have hm_le : r ≤ (e m₀).1 := by omega
      exact le_antisymm hsup_le
        (hm_le.trans (Finset.le_sup (f := fun m : Fin k ↦ (e m).1) (Finset.mem_univ m₀)))
  rw [heq_sdiff, Finset.card_sdiff_of_subset hsub, hA_card r hrv,
    hA_card (r - 1) ((Nat.sub_le r 1).trans hrv), Nat.sub_add_cancel hr]

private lemma prod_stagePrime_pow_count_of_dvd_stageModulus (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I))
    (J : {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}) :
    ∏ j : Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < i.1),
      (stagePrime I j.1).asIdeal ^ Multiset.count (stagePrime I j.1).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)) = (J.1 : Ideal D) := by
  let S_i := Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1
  have hfp := prod_stagePrime_pow_count_eq I (dvd_trans J.2 (stageModulus_dvd_coveringLcm I i.1))
  have hzero : ∀ j ∈ Finset.univ.filter (fun j : Fin (stageCount I) ↦ ¬ j.1 < i.1),
      (stagePrime I j).asIdeal ^ Multiset.count (stagePrime I j).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)) = 1 := fun j hj ↦ by
    have hnot_mem : (stagePrime I j).asIdeal ∉
        UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D) := fun hm ↦ by
      have hdvd := Ideal.dvd_iff_le.mpr
        ((Ideal.mem_normalizedFactors_iff (ideal_ne_bot J.1)).mp hm).2
      have hpQ : (stagePrime I j).asIdeal ∣ (stageModulus I i.1 : Ideal D) := dvd_trans hdvd J.2
      rw [coe_stageModulus] at hpQ
      obtain ⟨j', hj', hpj'⟩ := (stagePrime I j).prime.exists_mem_finset_dvd hpQ
      have heq := stagePrime_injective I (HeightOneSpectrum.ext
        ((stagePrime I j').isMaximal.eq_of_le (stagePrime I j).isPrime.ne_top
          (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hpj'))).symm)
      have h1 := (Finset.mem_filter.mp hj).2
      have h2 := (Finset.mem_filter.mp hj').2
      subst heq; exact h1 h2
    rw [Multiset.count_eq_zero_of_notMem hnot_mem, pow_zero]
  rw [← Finset.prod_filter_mul_prod_filter_not (p := fun j : Fin (stageCount I) ↦ j.1 < i.1)]
    at hfp
  have hprod_one : (∏ j : Fin (stageCount I) with ¬ j.1 < i.1,
      (stagePrime I j).asIdeal ^ Multiset.count (stagePrime I j).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D))) = 1 :=
    Finset.prod_eq_one hzero
  rw [hprod_one, mul_one, ← Finset.prod_coe_sort S_i] at hfp
  exact hfp

private lemma sum_sup_fin_distortNu_div_pow_eq (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : ℕ) (j : Fin (stageCount I)) :
    ∑ e : Fin k → Fin (stageExp I j + 1),
        distortNu I θ ((stagePrime I j).asIdeal ^ (Finset.univ.sup fun m ↦ (e m).1)) /
          (((stagePrime I j).asIdeal.absNorm : ℝ) ^ (Finset.univ.sup fun m ↦ (e m).1)) =
      1 + (1 - θ j)⁻¹ * ∑ r ∈ Finset.Icc 1 (stageExp I j),
        (((r + 1 : ℝ) ^ k - (r : ℝ) ^ k) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r) := by
  classical
  let v := stageExp I j
  let q : ℝ := ((stagePrime I j).asIdeal.absNorm : ℝ)
  have hsum_ite : ∀ (P : (Fin k → Fin (v + 1)) → Prop) (c : ℝ),
      (∑ e : Fin k → Fin (v + 1), @ite ℝ (P e) (Classical.propDecidable _) c 0) =
        (Nat.card {e : Fin k → Fin (v + 1) // P e} : ℝ) * c := fun P c ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ e : (Fin k → Fin (v + 1)),
        distortNu I θ ((stagePrime I j).asIdeal ^ (Finset.univ.sup fun m ↦ (e m).1)) /
          (q ^ (Finset.univ.sup fun m ↦ (e m).1)) =
      ∑ r ∈ Finset.Icc 0 v, ∑ e : (Fin k → Fin (v + 1)),
        @ite ℝ (Finset.univ.sup (fun m ↦ (e m).1) = r) (Classical.propDecidable _)
          (distortNu I θ ((stagePrime I j).asIdeal ^ r) / (q ^ r)) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsup_mem : (Finset.univ.sup fun m : Fin k ↦ (e m).1) ∈ Finset.Icc 0 v :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.sup_le fun m _ ↦ Nat.le_of_lt_succ (e m).2⟩
    rw [Finset.sum_eq_single (Finset.univ.sup fun m : Fin k ↦ (e m).1)
      (fun r _ hr ↦ by split_ifs with h <;> [exact absurd h.symm hr; rfl])
      (fun hnot ↦ absurd hsup_mem hnot)]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have h0_mem : (0 : ℕ) ∉ Finset.Icc 1 v := by simp
  have hIcc0 : Finset.Icc 0 v = insert 0 (Finset.Icc 1 v) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, hIcc0, Finset.sum_insert h0_mem]
  have h0_term : (∑ e : (Fin k → Fin (v + 1)),
      @ite ℝ (Finset.univ.sup (fun m ↦ (e m).1) = 0) (Classical.propDecidable _)
        (distortNu I θ ((stagePrime I j).asIdeal ^ 0) / (q ^ 0)) 0) = 1 := by
    have hpow0 : distortNu I θ ((stagePrime I j).asIdeal ^ 0) / (q ^ 0) = 1 := by
      rw [pow_zero, Ideal.one_eq_top, distortNu_top, pow_zero, div_one]
    have huniq_card : Nat.card {e : Fin k → Fin (v + 1) //
        Finset.univ.sup (fun m ↦ (e m).1) = 0} = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext
        (funext fun m ↦ Fin.ext (by
          have h1 : (e₁ m).1 = 0 := Nat.le_zero.mp (he₁ ▸ Finset.le_sup
            (f := fun m : Fin k ↦ (e₁ m).1) (Finset.mem_univ m))
          have h2 : (e₂ m).1 = 0 := Nat.le_zero.mp (he₂ ▸ Finset.le_sup
            (f := fun m : Fin k ↦ (e₂ m).1) (Finset.mem_univ m))
          exact h1.trans h2.symm))⟩,
        ⟨⟨fun _ ↦ 0, Nat.le_zero.mp (Finset.sup_le fun _ _ ↦ le_rfl)⟩⟩⟩
    rw [hsum_ite, huniq_card, Nat.cast_one, one_mul, hpow0]
  rw [h0_term, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrv⟩ := Finset.mem_Icc.mp hr
  have hnu := distortNu_stagePrime_pow I θ j hr1
  have hcard_r : Nat.card {e : Fin k → Fin (v + 1) //
      Finset.univ.sup (fun m ↦ (e m).1) = r} = (r + 1) ^ k - r ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_sup_fin_eq hr1 hrv
  rw [hsum_ite, hcard_r, hnu, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) k),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
  dsimp only [q]; ring

/-- General `k`-th moment Euler-product factorization:
`∑_{H_1,...,H_k ∣ Q_{i-1}} ν(lcm(H_1,...,H_k)) / N(lcm(H_1,...,H_k))` equals the prime-by-prime
product over `j < i`. -/
theorem sum_lcm_distortNu_div_absNorm_eq (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (k : ℕ) (i : Fin (stageCount I)) :
    ∑ H : (Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}),
      distortNu I θ (⨅ m : Fin k, ((H m).1 : Ideal D)) /
        (Ideal.absNorm (⨅ m : Fin k, ((H m).1 : Ideal D)) : ℝ) =
      ∏ j : Fin (stageCount I) with j.1 < i.1,
        (1 + (1 - θ j)⁻¹ * ∑ r ∈ Finset.Icc 1 (stageExp I j),
          (((r + 1 : ℝ) ^ k - (r : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r)) := by
  classical
  let S_i := Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1
  let DivQ := {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}
  let ExpVec := ∀ j : S_i, Fin (stageExp I j.1 + 1)
  have hQi_dvd : (stageModulus I i.1 : Ideal D) ∣ (coveringLcm I : Ideal D) :=
    stageModulus_dvd_coveringLcm I i.1
  have hcount_le : ∀ (J : DivQ) (j : S_i),
      Multiset.count (stagePrime I j.1).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)) ≤ stageExp I j.1 :=
    fun J j ↦ Ideal.count_le_of_ideal_ge
      (Ideal.le_of_dvd (dvd_trans J.2 hQi_dvd)) (ideal_ne_bot (coveringLcm I)) _
  let eqvDiv : DivQ ≃ ExpVec :=
    { toFun := fun J j ↦ ⟨Multiset.count (stagePrime I j.1).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)),
        Nat.lt_succ_of_le (hcount_le J j)⟩
      invFun := fun e ↦
        ⟨⟨∏ j : S_i, (stagePrime I j.1).asIdeal ^ (e j).1, by
          rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
          intro j _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I j.1).ne_bot⟩,
        by
          rw [coe_stageModulus, ← Finset.prod_coe_sort S_i]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦
            pow_dvd_pow _ (Nat.le_of_lt_succ (e j).2)⟩
      left_inv := fun J ↦
        Subtype.ext (Subtype.ext (prod_stagePrime_pow_count_of_dvd_stageModulus I i J))
      right_inv := fun e ↦ funext fun j ↦ Fin.ext (by
        let e' : Fin (stageCount I) → ℕ := fun j' ↦ if h : j' ∈ S_i then (e ⟨j', h⟩).1 else 0
        have hprod_eq : (∏ j' : S_i, (stagePrime I j'.1).asIdeal ^ (e j').1) =
            ∏ j' ∈ S_i, (stagePrime I j').asIdeal ^ e' j' := by
          rw [← Finset.prod_coe_sort S_i]
          refine Finset.prod_congr rfl fun j' _ ↦ ?_
          simp only [e', j'.2, ↓reduceDIte]
        change Multiset.count (stagePrime I j.1).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors
            (∏ j' : S_i, (stagePrime I j'.1).asIdeal ^ (e j').1)) = (e j).1
        rw [hprod_eq, multiset_count_prod_stagePrime_pow I S_i e' j.2]
        simp only [e', j.2, ↓reduceDIte]) }
  let eqvTuple : (Fin k → DivQ) ≃ (∀ j : S_i, Fin k → Fin (stageExp I j.1 + 1)) :=
    (Equiv.piCongrRight fun _ ↦ eqvDiv).trans (Equiv.piComm _)
  have hiInf_eq : ∀ E : (∀ j : S_i, Fin k → Fin (stageExp I j.1 + 1)),
      ⨅ m : Fin k, ((eqvTuple.symm E m).1 : Ideal D) =
        ∏ j : S_i, (stagePrime I j.1).asIdeal ^ (Finset.univ.sup fun m ↦ (E j m).1) := fun E ↦ by
    let H := eqvTuple.symm E
    let M : S_i → ℕ := fun j ↦ Finset.univ.sup fun m : Fin k ↦ (E j m).1
    let L : Ideal D := ∏ j : S_i, (stagePrime I j.1).asIdeal ^ M j
    let K : Ideal D := ⨅ m : Fin k, ((H m).1 : Ideal D)
    have hK_dvd : K ∣ (stageModulus I i.1 : Ideal D) :=
      Ideal.dvd_iff_le.mpr (le_iInf fun m ↦ Ideal.dvd_iff_le.mp (H m).2)
    let K₀ : DivQ := ⟨⟨K, iInf_dvd_stageModulus_mem H⟩, hK_dvd⟩
    have hL_le_K : L ≤ K := le_iInf fun m ↦ Ideal.dvd_iff_le.mp (Finset.prod_dvd_prod_of_dvd _ _
      fun j _ ↦ pow_dvd_pow _ (Finset.le_sup (f := fun m ↦ (E j m).1) (Finset.mem_univ m)))
    have hK_le_L : K ≤ L := by
      have hprodK := prod_stagePrime_pow_count_of_dvd_stageModulus I i K₀
      change (∏ j : S_i, (stagePrime I j.1).asIdeal ^
        Multiset.count (stagePrime I j.1).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors K)) = K at hprodK
      rw [← hprodK]
      refine Ideal.dvd_iff_le.mp (Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _ ?_)
      refine Finset.sup_le fun m _ ↦ ?_
      have hm_count : (E j m).1 = Multiset.count (stagePrime I j.1).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors ((H m).1 : Ideal D)) :=
        (congrArg Fin.val (congrFun (eqvDiv.apply_symm_apply fun j' ↦ E j' m) j)).symm
      rw [hm_count]
      exact Ideal.count_le_of_ideal_ge (iInf_le (fun m' ↦ ((H m').1 : Ideal D)) m)
        (ideal_ne_bot K₀.1) _
    exact le_antisymm hK_le_L hL_le_K
  rw [← Fintype.sum_equiv eqvTuple.symm
    (fun E ↦ distortNu I θ (⨅ m : Fin k, ((eqvTuple.symm E m).1 : Ideal D)) /
      (Ideal.absNorm (⨅ m : Fin k, ((eqvTuple.symm E m).1 : Ideal D)) : ℝ))
    (fun H ↦ distortNu I θ (⨅ m : Fin k, ((H m).1 : Ideal D)) /
      (Ideal.absNorm (⨅ m : Fin k, ((H m).1 : Ideal D)) : ℝ))
    (fun _ ↦ rfl)]
  have hterm : ∀ E : (∀ j : S_i, Fin k → Fin (stageExp I j.1 + 1)),
      distortNu I θ (⨅ m : Fin k, ((eqvTuple.symm E m).1 : Ideal D)) /
        (Ideal.absNorm (⨅ m : Fin k, ((eqvTuple.symm E m).1 : Ideal D)) : ℝ) =
        ∏ j : S_i, distortNu I θ ((stagePrime I j.1).asIdeal ^
            (Finset.univ.sup fun m ↦ (E j m).1)) /
          (((stagePrime I j.1).asIdeal.absNorm : ℝ) ^
            (Finset.univ.sup fun m ↦ (E j m).1)) := fun E ↦ by
    rw [hiInf_eq E]
    have hcop : ((Finset.univ : Finset S_i) : Set S_i).Pairwise fun a b ↦
        IsCoprime ((stagePrime I a.1).asIdeal ^ (Finset.univ.sup fun m ↦ (E a m).1))
          ((stagePrime I b.1).asIdeal ^ (Finset.univ.sup fun m ↦ (E b m).1)) :=
      fun a _ b _ hab ↦ HeightOneSpectrum.isCoprime_pow_of_ne _ _
        (fun h ↦ hab (Subtype.ext (stagePrime_injective I h))) _ _
    rw [distortNu_prod_of_pairwise_isCoprime I θ Finset.univ _ hcop, map_prod, Nat.cast_prod]
    simp_rw [map_pow, Nat.cast_pow]; rw [Finset.prod_div_distrib]
  rw [Fintype.sum_congr _ _ hterm,
    ← Fintype.prod_sum (fun (j : S_i) (e : Fin k → Fin (stageExp I j.1 + 1)) ↦
      distortNu I θ ((stagePrime I j.1).asIdeal ^ (Finset.univ.sup fun m ↦ (e m).1)) /
        (((stagePrime I j.1).asIdeal.absNorm : ℝ) ^ (Finset.univ.sup fun m ↦ (e m).1))),
    ← Finset.prod_coe_sort S_i]
  exact Finset.prod_congr rfl fun j _ ↦ sum_sup_fin_distortNu_div_pow_eq I θ k j

end EulerFactorization

section EulerWithFiniteQuotients

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

/-- Summability of `((r + 2)^k - (r + 1)^k) / q^(r + 1)` for `1 < q`. -/
theorem summable_pow_diff_div_pow (k : ℕ) {q : ℝ} (hq : 1 < q) :
    Summable fun r : ℕ ↦ (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q ^ (r + 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm : ‖q⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
    exact inv_lt_one_of_one_lt₀ hq
  have hdom : Summable fun r : ℕ ↦ (r + 2 : ℝ) ^ k / q ^ (r + 1) := by
    have h1 := ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective
      (fun a b (h : a + 2 = b + 2) ↦ by omega : Function.Injective (· + 2))).mul_left q
    refine h1.congr fun r ↦ ?_
    dsimp only [Function.comp_def]
    rw [Nat.cast_add, Nat.cast_ofNat, pow_succ, inv_pow, pow_succ]
    field_simp [hq0.ne']
  refine hdom.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
  · refine div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) ?_ k)) (by positivity)
    linarith
  · exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

/-- Upper bound for the `k`-th moment Euler-product sum with infinite prime-power series. -/
theorem sum_lcm_distortNu_div_absNorm_le_tsum (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (k : ℕ) (i : Fin (stageCount I)) :
    ∑ H : (Fin k → {J : (Ideal D)⁰ // (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D)}),
      distortNu I θ (⨅ m : Fin k, ((H m).1 : Ideal D)) /
        (Ideal.absNorm (⨅ m : Fin k, ((H m).1 : Ideal D)) : ℝ) ≤
      ∏ j : Fin (stageCount I) with j.1 < i.1,
        (1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
          (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1))) := by
  rw [sum_lcm_distortNu_div_absNorm_eq]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (stageExp I j),
        (((r + 1 : ℝ) ^ k - (r : ℝ) ^ k) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r) :=
      Finset.sum_nonneg fun r _ ↦ div_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg r) (by linarith) k)) (by positivity)
    linarith [mul_nonneg h1θ hsum_nn]
  · have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
    have hq : (1 : ℝ) < (stagePrime I j).asIdeal.absNorm := by
      exact_mod_cast one_lt_absNorm_stagePrime I j
    have hIcc_range : ∀ (n : ℕ) (f : ℕ → ℝ),
        ∑ r ∈ Finset.Icc 1 n, f r = ∑ r ∈ Finset.range n, f (r + 1) := fun n f ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
    have hshift : ∑ r ∈ Finset.Icc 1 (stageExp I j),
          (((r + 1 : ℝ) ^ k - (r : ℝ) ^ k) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r) =
        ∑ r ∈ Finset.range (stageExp I j),
          (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1)) := by
      rw [hIcc_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast; ring_nf
    have hle := (summable_pow_diff_div_pow k hq).sum_le_tsum (Finset.range (stageExp I j))
      fun r _ ↦ div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) k))
        (by positivity)
    rw [← hshift] at hle
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle h1θ) 1

/-- First-moment Euler-product upper bound:
`M_i^{(1)} ≤ (s / (q_i - 1)) * ∏_{j < i} (1 + 1 / ((1 - θ_j)(q_j - 1)))`. -/
theorem stageMoment1_le_prod (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {s : ℕ} (hmult : coveringMultiplicity I ≤ s)
    (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2)) (i : Fin (stageCount I)) :
    stageMoment1 a₀ I θ i ≤
      (s : ℝ) / ((stagePrime I i).asIdeal.absNorm - 1 : ℝ) *
        ∏ j : Fin (stageCount I) with j.1 < i.1,
          (1 + 1 / ((1 - θ j) * ((stagePrime I j).asIdeal.absNorm - 1 : ℝ))) := by
  have hm := stageMoment_kth_le a₀ I (s := s) (k := 1) le_rfl hmult hθ i
  simp only [pow_one] at hm
  rw [← stageMoment1_def, sum_lcm_distortNu_div_absNorm_eq] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
      have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (stageExp I j),
          (((r + 1 : ℝ) ^ 1 - (r : ℝ) ^ 1) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r) :=
        Finset.sum_nonneg fun r _ ↦ by simp only [pow_one, add_sub_cancel_left]; positivity
      linarith [mul_nonneg h1θ hnn]
    · have hq : (1 : ℝ) < (stagePrime I j).asIdeal.absNorm := by
        exact_mod_cast one_lt_absNorm_stagePrime I j
      have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
      have hsum : ∑ r ∈ Finset.Icc 1 (stageExp I j),
            (((r + 1 : ℝ) ^ 1 - (r : ℝ) ^ 1) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r) ≤
          1 / ((stagePrime I j).asIdeal.absNorm - 1 : ℝ) := by
        simpa only [pow_one, add_sub_cancel_left, one_div] using
          sum_Icc_one_inv_pow_le (stageExp I j) hq
      calc 1 + (1 - θ j)⁻¹ * ∑ r ∈ Finset.Icc 1 (stageExp I j),
              (((r + 1 : ℝ) ^ 1 - (r : ℝ) ^ 1) / ((stagePrime I j).asIdeal.absNorm : ℝ) ^ r)
          ≤ 1 + (1 - θ j)⁻¹ * (1 / ((stagePrime I j).asIdeal.absNorm - 1 : ℝ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsum h1θ) 1
        _ = 1 + 1 / ((1 - θ j) * ((stagePrime I j).asIdeal.absNorm - 1 : ℝ)) := by
            rw [one_div, one_div, mul_inv]
  · have hq : (1 : ℝ) < (stagePrime I i).asIdeal.absNorm := by
      exact_mod_cast one_lt_absNorm_stagePrime I i
    exact div_nonneg (Nat.cast_nonneg s) (sub_pos.mpr hq).le

/-- Second-moment Euler-product upper bound:
`M_i^{(2)} ≤ (s / (q_i - 1))^2 * ∏_{j < i} (1 + (3 q_j - 1) / ((1 - θ_j)(q_j - 1)^2))`. -/
theorem stageMoment2_le_prod (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {s : ℕ} (hmult : coveringMultiplicity I ≤ s)
    (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2)) (i : Fin (stageCount I)) :
    stageMoment2 a₀ I θ i ≤
      ((s : ℝ) / ((stagePrime I i).asIdeal.absNorm - 1 : ℝ)) ^ 2 *
        ∏ j : Fin (stageCount I) with j.1 < i.1,
          (1 + (3 * ((stagePrime I j).asIdeal.absNorm : ℝ) - 1) /
            ((1 - θ j) * (((stagePrime I j).asIdeal.absNorm : ℝ) - 1) ^ 2)) := by
  have hm := stageMoment_kth_le a₀ I (s := s) (k := 2) (by decide) hmult hθ i
  rw [← stageMoment2_def] at hm
  have heuler := sum_lcm_distortNu_div_absNorm_le_tsum I hθ 2 i
  refine (hm.trans (mul_le_mul_of_nonneg_left heuler (sq_nonneg _))).trans_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let q : ℝ := ((stagePrime I j).asIdeal.absNorm : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr (one_lt_absNorm_stagePrime I j)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have h1qx : 1 - q⁻¹ ≠ 0 := by
    have : 1 - q⁻¹ = (q - 1) / q := by field_simp [hq0.ne']
    rw [this]; exact div_ne_zero hq1 hq0.ne'
  have hnorm : ‖q⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
    exact inv_lt_one_of_one_lt₀ hq
  have hsum_geom : Summable fun r : ℕ ↦ (q⁻¹) ^ r :=
    summable_geometric_of_abs_lt_one (by simpa [Real.norm_eq_abs] using hnorm)
  have hsum_coe : Summable fun r : ℕ ↦ (r : ℝ) * (q⁻¹) ^ r :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have htsum_geom : (∑' r : ℕ, (q⁻¹) ^ r) = (1 - q⁻¹)⁻¹ :=
    tsum_geometric_of_abs_lt_one (by simpa [Real.norm_eq_abs] using hnorm)
  have htsum_coe : (∑' r : ℕ, (r : ℝ) * (q⁻¹) ^ r) = q⁻¹ / (1 - q⁻¹) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hrew : (fun r : ℕ ↦ (((r + 2 : ℝ) ^ 2 - (r + 1 : ℝ) ^ 2) / q ^ (r + 1))) =
      fun r : ℕ ↦ (2 * q⁻¹) * ((r : ℝ) * (q⁻¹) ^ r) + (3 * q⁻¹) * (q⁻¹) ^ r := by
    ext r
    rw [pow_succ, inv_pow]
    field_simp [hq0.ne']
    ring
  have htsum_eval : (∑' r : ℕ, (((r + 2 : ℝ) ^ 2 - (r + 1 : ℝ) ^ 2) / q ^ (r + 1))) =
      (3 * q - 1) / (q - 1) ^ 2 := by
    rw [hrew, (hsum_coe.mul_left (2 * q⁻¹)).tsum_add (hsum_geom.mul_left (3 * q⁻¹)),
      tsum_mul_left, tsum_mul_left, htsum_coe, htsum_geom]
    field_simp [hq0.ne', hq1, h1qx]
    ring
  rw [htsum_eval]
  change 1 + (1 - θ j)⁻¹ * ((3 * q - 1) / (q - 1) ^ 2) =
    1 + (3 * q - 1) / ((1 - θ j) * (q - 1) ^ 2)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

end EulerWithFiniteQuotients

end Papers.arxiv_2610_35139
