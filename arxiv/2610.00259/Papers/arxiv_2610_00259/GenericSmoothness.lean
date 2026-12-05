module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00259.JacobianRank
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Nakayama
import Papers.arxiv_2610_00259.LocalRings

/-!
# Generic Smoothness and Multiplicity One of Extremal Components (Section 4.2)

This module formalizes the generic smoothness and multiplicity-one clauses of Theorem 1.3
(`thm:components`) of Ying Xie, *Derivative and multiplicity loci of elementary symmetric
polynomials in positive characteristic* (`arXiv:2610.00259`, `main.tex:190-191, 512-535`):

- Nakayama criterion at the generic point $\eta_\pi$ of a partition space $D_\pi$: full Jacobian
  rank $n - |\pi|$ implies $I R_{P_\pi} = \mathfrak{m}_{P_\pi}$, hence $(R/I)_{P_\pi}$ is a field
  isomorphic to $K(y_B : B \in \pi)$ with `Module.length = 1`.
- Applications to all four extremal component families: $C_1(e_d)$, $Z_2(e_d)$, $C_q(e_d)$
  ($q \ge 2$), and $Z_s(e_d)$ ($s \ge 3$).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial
open scoped Matrix

/-! ## Part D: Generic Smoothness and Multiplicity One via Nakayama (`main.tex:190-191, 512-535`) -/

/-- The generic point $\eta_\pi : [n] \to \mathrm{Frac}(K[y_B : B \in \pi])$ of a partition space
$D_\pi$, mapping each coordinate $i$ to its block indeterminate $y_{\mathrm{blk}_\pi(i)}$. -/
noncomputable def partitionGenericPoint (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Fin n → FractionRing (MvPolynomial π.parts K) :=
  fun i => algebraMap (MvPolynomial π.parts K) (FractionRing (MvPolynomial π.parts K))
    (MvPolynomial.X (partBlk π i))

theorem partitionGenericPoint_mem_partitionSpace (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionGenericPoint K π ∈ partitionSpace (FractionRing (MvPolynomial π.parts K)) π :=
  blockPoint_mem π fun B =>
    algebraMap (MvPolynomial π.parts K) (FractionRing (MvPolynomial π.parts K)) (MvPolynomial.X B)

theorem partitionGenericPoint_distinct (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts, B₁ ≠ B₂ →
      ∀ i ∈ B₁, ∀ j ∈ B₂, partitionGenericPoint K π i ≠ partitionGenericPoint K π j := by
  intro B₁ hB₁ B₂ hB₂ hne i hi j hj heq; apply hne
  have hB : partBlk π i = partBlk π j := MvPolynomial.X_injective
    (IsFractionRing.injective (MvPolynomial π.parts K) (FractionRing (MvPolynomial π.parts K)) heq)
  rw [partBlk_eq π (B := ⟨B₁, hB₁⟩) hi, partBlk_eq π (B := ⟨B₂, hB₂⟩) hj] at hB
  exact congrArg Subtype.val hB

/-- Local ring $(K[x_1, \ldots, x_n] / I)_{P_\pi / I}$ at the generic point $\eta_\pi$. -/
noncomputable abbrev partitionQuotLocalRing (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (I : Ideal (MvPolynomial (Fin n) K))
    (hIP : I ≤ partitionIdeal K π) :=
  @Localization.AtPrime _ _ ((partitionIdeal K π).map (Ideal.Quotient.mk I))
    (have : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
     Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIP))

/-- Ambient local ring $K[x_1, \ldots, x_n]_{P_\pi}$ at the prime ideal $P_\pi$. -/
noncomputable abbrev partLoc (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :=
  @Localization.AtPrime _ _ (partitionIdeal K π) (isPrime_partitionIdeal K π)

private noncomputable def partitionResidueHom (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    MvPolynomial (Fin n) K →+* FractionRing (MvPolynomial π.parts K) :=
  (algebraMap (MvPolynomial π.parts K) (FractionRing (MvPolynomial π.parts K))).comp
    (partitionCollapse K π).toRingHom

private lemma partitionResidueHom_eq_eval_map (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (g : MvPolynomial (Fin n) K) :
    partitionResidueHom K π g =
      MvPolynomial.eval (partitionGenericPoint K π)
        (MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial π.parts K))) g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    change algebraMap (MvPolynomial π.parts K) (FractionRing (MvPolynomial π.parts K))
        (partitionCollapse K π (algebraMap K (MvPolynomial (Fin n) K) a)) = _
    rw [AlgHom.commutes]
    simp [IsScalarTower.algebraMap_apply K (MvPolynomial π.parts K)]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [partitionResidueHom, partitionCollapse_X, partitionGenericPoint]

private lemma ker_partitionResidueHom (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    RingHom.ker (partitionResidueHom K π) = partitionIdeal K π := by
  ext g
  simp only [RingHom.mem_ker, partitionResidueHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← ker_partitionCollapse K π, RingHom.mem_ker]
  exact ⟨fun h => IsFractionRing.injective (MvPolynomial π.parts K)
      (FractionRing (MvPolynomial π.parts K)) (by simpa using h),
    fun h => by change partitionCollapse K π g = 0 at h; simp [h]⟩

private lemma partitionResidueHom_ne_zero {K : Type*} [Field K] {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} {s : MvPolynomial (Fin n) K}
    (hs : s ∉ partitionIdeal K π) : partitionResidueHom K π s ≠ 0 := fun h0 =>
  hs (ker_partitionResidueHom K π ▸ RingHom.mem_ker.mpr h0)

private noncomputable def localResidueHom (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partLoc K π →+* FractionRing (MvPolynomial π.parts K) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  exact IsLocalization.lift (M := (partitionIdeal K π).primeCompl) (g := partitionResidueHom K π)
    fun s => isUnit_iff_ne_zero.mpr (partitionResidueHom_ne_zero s.2)

private lemma localResidueHom_mk (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (r : MvPolynomial (Fin n) K)
    (s : (@Ideal.primeCompl _ _ (partitionIdeal K π) (isPrime_partitionIdeal K π))) :
    localResidueHom K π (Localization.mk r s) =
      partitionResidueHom K π r / partitionResidueHom K π s.1 := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  rw [eq_div_iff (partitionResidueHom_ne_zero s.2), Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := partLoc K π) (g := partitionResidueHom K π)
    (fun t => isUnit_iff_ne_zero.mpr (partitionResidueHom_ne_zero t.2))
    r (localResidueHom K π (IsLocalization.mk' (partLoc K π) r s)) s).mp rfl
  linear_combination -h

private lemma localResidueHom_surjective (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Surjective (localResidueHom K π) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  intro u
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial π.parts K) u
  obtain ⟨a', ha'⟩ := partitionCollapse_surjective K π a
  obtain ⟨b', hb'⟩ := partitionCollapse_surjective K π b
  have hb'_mem : b' ∉ partitionIdeal K π := fun hP =>
    nonZeroDivisors.ne_zero hb (hb' ▸ (RingHom.mem_ker.mp (ker_partitionCollapse K π ▸ hP)))
  refine ⟨Localization.mk a' ⟨b', hb'_mem⟩, ?_⟩
  rw [localResidueHom_mk]; simp [partitionResidueHom, ha', hb']

private lemma ker_localResidueHom (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    RingHom.ker (localResidueHom K π) = IsLocalRing.maximalIdeal (partLoc K π) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  ext z
  induction z using Localization.induction_on with
  | H z =>
    rcases z with ⟨r, s⟩
    have hs := partitionResidueHom_ne_zero s.2
    rw [RingHom.mem_ker, localResidueHom_mk, div_eq_zero_iff]; simp only [hs, or_false]
    constructor
    · intro hr0
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem _ (ker_partitionResidueHom K π ▸ RingHom.mem_ker.mpr hr0))
    · intro hz
      rw [IsLocalization.mem_map_algebraMap_iff (partitionIdeal K π).primeCompl] at hz
      obtain ⟨⟨p', t⟩, htz⟩ := hz
      have hmul := congrArg (localResidueHom K π) htz
      rw [map_mul, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        localResidueHom_mk, localResidueHom_mk, localResidueHom_mk] at hmul
      have hp0 : partitionResidueHom K π p'.1 = 0 := by
        rw [← RingHom.mem_ker, ker_partitionResidueHom]; exact p'.2
      simp only [Submonoid.coe_one, map_one, div_one, hp0] at hmul
      exact (div_eq_zero_iff.mp
        ((mul_eq_zero.mp hmul).resolve_right (partitionResidueHom_ne_zero t.2))).resolve_right
        hs

private noncomputable def localDiff (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partLoc K π → (Fin n → FractionRing (MvPolynomial π.parts K)) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  let φ := partitionResidueHom K π
  let dR : MvPolynomial (Fin n) K → Fin n → FractionRing (MvPolynomial π.parts K) :=
    fun g j => φ (MvPolynomial.pderiv j g)
  have hdR_mul : ∀ u v j, dR (u * v) j = φ u * dR v j + φ v * dR u j := fun u v j => by
    simp [dR, Derivation.leibniz, map_add, map_mul]
  refine fun z => Localization.liftOn z
    (fun r s j => (φ s.1 * dR r j - φ r * dR s.1 j) / (φ s.1) ^ 2) ?_
  intro r₁ r₂ s₁ s₂ hrel; rw [Localization.r_iff_exists] at hrel; obtain ⟨c, hc⟩ := hrel
  ext j
  have hc0 := partitionResidueHom_ne_zero c.2
  have hs1 := partitionResidueHom_ne_zero s₁.2
  have hs2 := partitionResidueHom_ne_zero s₂.2
  have hφ : φ s₂.1 * φ r₁ = φ s₁.1 * φ r₂ := by
    have h1 := congrArg φ hc; simp only [map_mul] at h1
    exact mul_left_cancel₀ hc0 (by linear_combination h1)
  have hd : φ s₂.1 * dR r₁ j + φ r₁ * dR s₂.1 j = φ s₁.1 * dR r₂ j + φ r₂ * dR s₁.1 j := by
    have h1 := congrArg (fun g => dR g j) hc; simp only [hdR_mul, map_mul] at h1
    exact mul_left_cancel₀ hc0 (by linear_combination h1 - dR c.1 j * hφ)
  rw [div_eq_div_iff (pow_ne_zero 2 hs1) (pow_ne_zero 2 hs2)]
  linear_combination φ s₁.1 * φ s₂.1 * hd - (φ s₂.1 * dR s₁.1 j + φ s₁.1 * dR s₂.1 j) * hφ

private lemma localDiff_mk (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (r : MvPolynomial (Fin n) K)
    (s : (@Ideal.primeCompl _ _ (partitionIdeal K π) (isPrime_partitionIdeal K π))) (j : Fin n) :
    localDiff K π (Localization.mk r s) j =
      (partitionResidueHom K π s.1 * partitionResidueHom K π (MvPolynomial.pderiv j r) -
        partitionResidueHom K π r * partitionResidueHom K π (MvPolynomial.pderiv j s.1)) /
        (partitionResidueHom K π s.1) ^ 2 := rfl

private lemma localDiff_algebraMap (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (r : MvPolynomial (Fin n) K) (j : Fin n) :
    localDiff K π (algebraMap (MvPolynomial (Fin n) K) (partLoc K π) r) j =
      partitionResidueHom K π (MvPolynomial.pderiv j r) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  rw [← Localization.mk_one_eq_algebraMap, localDiff_mk]; simp

private lemma localDiff_add (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (a b : partLoc K π) :
    localDiff K π (a + b) = localDiff K π a + localDiff K π b := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  induction a using Localization.induction_on with
  | H a =>
    induction b using Localization.induction_on with
    | H b =>
      rcases a with ⟨r₁, s₁⟩; rcases b with ⟨r₂, s₂⟩; ext j
      rw [Localization.add_mk, Pi.add_apply, localDiff_mk, localDiff_mk, localDiff_mk]
      have hs1 := partitionResidueHom_ne_zero s₁.2
      have hs2 := partitionResidueHom_ne_zero s₂.2
      simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
      field_simp; ring

private lemma localDiff_mul (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (a b : partLoc K π) :
    localDiff K π (a * b) =
      localResidueHom K π a • localDiff K π b + localResidueHom K π b • localDiff K π a := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  induction a using Localization.induction_on with
  | H a =>
    induction b using Localization.induction_on with
    | H b =>
      rcases a with ⟨r₁, s₁⟩; rcases b with ⟨r₂, s₂⟩; ext j
      rw [Localization.mk_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        localDiff_mk, localDiff_mk, localDiff_mk, localResidueHom_mk, localResidueHom_mk]
      have hs1 := partitionResidueHom_ne_zero s₁.2
      have hs2 := partitionResidueHom_ne_zero s₂.2
      simp only [Submonoid.coe_mul, map_mul, Derivation.leibniz, map_add, smul_eq_mul]
      field_simp; ring

private lemma localDiff_sum {ι K : Type*} [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (s : Finset ι) (g : ι → partLoc K π) :
    localDiff K π (∑ i ∈ s, g i) = ∑ i ∈ s, localDiff K π (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; simpa using localDiff_algebraMap K π 0 j
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, localDiff_add, ih]

/-- General Nakayama criterion for generic smoothness along a partition space: if $I \le P_\pi$
contains a finite family $f$ whose Jacobian at the generic point $\eta_\pi$ has rank $n - |\pi|$,
then $I R_{P_\pi} = \mathfrak{m}_{P_\pi}$. -/
theorem map_eq_maximalIdeal_of_jacobian_rank {K ι : Type*} [Field K] [Finite ι] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (I : Ideal (MvPolynomial (Fin n) K))
    (f : ι → MvPolynomial (Fin n) K) (hIP : I ≤ partitionIdeal K π) (hfI : ∀ a, f a ∈ I)
    (hrank : (TauCeti.jacobiMatrixAt
      (fun a => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K))) (f a))
      (partitionGenericPoint K π)).rank = n - π.parts.card) :
    I.map (algebraMap (MvPolynomial (Fin n) K) (partLoc K π)) =
      IsLocalRing.maximalIdeal (partLoc K π) := by
  let _ : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  let _ : Fintype ι := Fintype.ofFinite ι
  let A := partLoc K π
  let κ := FractionRing (MvPolynomial π.parts K)
  let IA := I.map (algebraMap (MvPolynomial (Fin n) K) A)
  have hIA_le : IA ≤ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hIP
  let Sgen : Finset (Fin n) := Finset.univ.filter fun i => i ≠ partRep π (partBlk π i)
  have hSgen_compl : Sgenᶜ = Finset.univ.image (partRep π) := by
    ext i; simp only [Sgen, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not, Finset.mem_image]
    exact ⟨fun hi => ⟨partBlk π i, hi.symm⟩,
      fun ⟨B, hB⟩ => by rw [← hB, partBlk_eq π (partRep_mem π B)]⟩
  have hpartRep_inj : Function.Injective (partRep π) := fun B₁ B₂ heq => by
    rw [← partBlk_eq π (partRep_mem π B₁), heq, partBlk_eq π (partRep_mem π B₂)]
  have hSgen_card : Sgen.card = n - π.parts.card := by
    have hsum := Finset.card_add_card_compl Sgen
    rw [Fintype.card_fin, hSgen_compl, Finset.card_image_of_injective _ hpartRep_inj,
      Finset.card_univ, Fintype.card_coe] at hsum; omega
  let eR : Sgen → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.X i.1 - MvPolynomial.X (partRep π (partBlk π i.1))
  let eA : Sgen → A := fun i => algebraMap (MvPolynomial (Fin n) K) A (eR i)
  have hP_span : partitionIdeal K π = Ideal.span (Set.range eR) := by
    apply le_antisymm
    · rw [partitionIdeal_def, Ideal.span_le]
      rintro g ⟨B, hB, i, hi, j, hj, rfl⟩
      have hterm : ∀ k ∈ B, MvPolynomial.X k - MvPolynomial.X (partRep π ⟨B, hB⟩) ∈
          Ideal.span (Set.range eR) := fun k hk => by
        by_cases hk' : k = partRep π ⟨B, hB⟩
        · rw [hk', sub_self]; exact Ideal.zero_mem _
        · have hmem : k ∈ Sgen := Finset.mem_filter.mpr
            ⟨Finset.mem_univ k, by rw [partBlk_eq π (B := ⟨B, hB⟩) hk]; exact hk'⟩
          exact Ideal.subset_span ⟨⟨k, hmem⟩, by simp [eR, partBlk_eq π (B := ⟨B, hB⟩) hk]⟩
      rw [SetLike.mem_coe, show (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) K) =
        (MvPolynomial.X i - MvPolynomial.X (partRep π ⟨B, hB⟩)) -
        (MvPolynomial.X j - MvPolynomial.X (partRep π ⟨B, hB⟩)) by ring]
      exact Ideal.sub_mem _ (hterm i hi) (hterm j hj)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, partitionIdeal_def]
      exact Ideal.subset_span ⟨(partBlk π i.1).1, (partBlk π i.1).2, i.1, mem_partBlk π i.1,
        partRep π (partBlk π i.1), partRep_mem π (partBlk π i.1), rfl⟩
  have hm_span : IsLocalRing.maximalIdeal A = Ideal.span (Set.range eA) := by
    have hmap := congrArg (Ideal.map (algebraMap (MvPolynomial (Fin n) K) A)) hP_span
    rw [Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  have heA_mem : ∀ i : Sgen, eA i ∈ IsLocalRing.maximalIdeal A :=
    fun i => hm_span ▸ Ideal.subset_span ⟨i, rfl⟩
  have hd_mul_m : ∀ (a z : A), z ∈ IsLocalRing.maximalIdeal A →
      localDiff K π (a * z) = localResidueHom K π a • localDiff K π z := fun a z hz => by
    rw [localDiff_mul, show localResidueHom K π z = 0 from by
      rwa [← RingHom.mem_ker, ker_localResidueHom K π], zero_smul, add_zero]
  let L : (Sgen → κ) →ₗ[κ] (Fin n → κ) :=
    { toFun := fun c => ∑ i : Sgen, c i • localDiff K π (eA i)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have heA_diff : ∀ (i : Sgen) (j : Fin n),
      localDiff K π (eA i) j =
        (if j = i.1 then (1 : κ) else 0) -
        (if j = partRep π (partBlk π i.1) then (1 : κ) else 0) := fun i j => by
    rw [localDiff_algebraMap]
    simp only [eR, map_sub, MvPolynomial.pderiv_X, Pi.single_apply,
      apply_ite (partitionResidueHom K π), map_one, map_zero, eq_comm]
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext i
    have hi := congrFun hc i.1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [heA_diff i i.1] at hi; simpa [(Finset.mem_filter.mp i.2).2] using hi
    · intro k _ hki
      have hne1 : i.1 ≠ k.1 := fun h => hki (Subtype.ext h.symm)
      have hne2 : i.1 ≠ partRep π (partBlk π k.1) := fun h => by
        have hB : partBlk π i.1 = partBlk π k.1 := by rw [h, partBlk_eq π (partRep_mem π _)]
        exact (Finset.mem_filter.mp i.2).2 (by rw [hB]; exact h)
      rw [heA_diff k i.1]; simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ i) h
  let J : Matrix ι (Fin n) κ := TauCeti.jacobiMatrixAt
    (fun a => MvPolynomial.map (algebraMap K κ) (f a)) (partitionGenericPoint K π)
  have hJ_row : ∀ a : ι, J a = localDiff K π (algebraMap (MvPolynomial (Fin n) K) A (f a)) :=
    fun a => by
      ext j
      rw [show J a j = TauCeti.jacobiMatrixAt
          (fun a => MvPolynomial.map (algebraMap K κ) (f a)) (partitionGenericPoint K π) a j
        from rfl, TauCeti.jacobiMatrixAt_apply, MvPolynomial.pderiv_map,
        ← partitionResidueHom_eq_eval_map K π, localDiff_algebraMap]
  have hmem_m_comb : ∀ z ∈ IsLocalRing.maximalIdeal A,
      ∃ b : Sgen → A, ∑ i : Sgen, b i * eA i = z := fun z hz => by
    rw [hm_span, Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at hz
    obtain ⟨b, rfl⟩ := hz
    exact ⟨b, by rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]; rfl⟩
  have hrange_le : LinearMap.range Jᵀ.mulVecLin ≤ LinearMap.range L := by
    rintro _ ⟨c, rfl⟩
    have hrow_mem : ∀ a : ι, J a ∈ LinearMap.range L := fun a => by
      obtain ⟨b, hb⟩ := hmem_m_comb _ (hIA_le (Ideal.mem_map_of_mem _ (hfI a)))
      refine ⟨fun i => localResidueHom K π (b i), ?_⟩
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hJ_row a, ← hb, localDiff_sum]
      exact (Finset.sum_congr rfl fun i _ => hd_mul_m _ _ (heA_mem i)).symm
    have hvec : Jᵀ.mulVecLin c = ∑ a : ι, c a • J a := by
      ext j; simp [Matrix.vecMul, dotProduct]
    rw [hvec]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hrow_mem a)
  have hrange_eq : LinearMap.range Jᵀ.mulVecLin = LinearMap.range L := by
    refine Submodule.eq_of_le_of_finrank_eq hrange_le ?_
    have h1 : Module.finrank κ (LinearMap.range Jᵀ.mulVecLin) = n - π.parts.card := by
      change Jᵀ.rank = _; rw [Matrix.rank_transpose, hrank]
    rw [h1, LinearMap.finrank_range_of_inj hL_inj, Module.finrank_pi, Fintype.card_coe, hSgen_card]
  have hm_le : IsLocalRing.maximalIdeal A ≤
      IA ⊔ IsLocalRing.maximalIdeal A • IsLocalRing.maximalIdeal A := by
    conv_lhs => rw [hm_span]
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    have hei_mem : localDiff K π (eA i) ∈ LinearMap.range Jᵀ.mulVecLin := by
      rw [hrange_eq]; refine ⟨(Pi.single i (1 : κ) : Sgen → κ), ?_⟩
      change ∑ k : Sgen, (Pi.single i (1 : κ) : Sgen → κ) k • localDiff K π (eA k) =
        localDiff K π (eA i)
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨c, hc⟩ := hei_mem
    choose s hs using fun a : ι => localResidueHom_surjective K π (c a)
    let u : A := ∑ a : ι, s a * algebraMap (MvPolynomial (Fin n) K) A (f a)
    have hu_IA : u ∈ IA :=
      Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hfI a))
    have hdu : localDiff K π u = localDiff K π (eA i) := by
      rw [localDiff_sum]
      calc
        ∑ a : ι, localDiff K π (s a * algebraMap (MvPolynomial (Fin n) K) A (f a))
            = ∑ a : ι, c a • J a := Finset.sum_congr rfl fun a _ => by
              rw [hd_mul_m _ _ (hIA_le (Ideal.mem_map_of_mem _ (hfI a))), hs a, hJ_row a]
        _ = Jᵀ.mulVecLin c := by ext j; simp [Matrix.vecMul, dotProduct]
        _ = localDiff K π (eA i) := hc
    obtain ⟨b, hb⟩ := hmem_m_comb _ (Ideal.sub_mem _ (heA_mem i) (hIA_le hu_IA))
    have hLb : L (fun k => localResidueHom K π (b k)) = 0 := by
      have h1 : localDiff K π (eA i - u) = 0 := by
        have hadd := localDiff_add K π (eA i - u) u
        rw [sub_add_cancel, hdu] at hadd
        exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      rw [← hb, localDiff_sum] at h1
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk,
        fun k => hd_mul_m (b k) (eA k) (heA_mem k)] using h1
    have hb_m : ∀ k : Sgen, b k ∈ IsLocalRing.maximalIdeal A := fun k => by
      rw [← ker_localResidueHom K π, RingHom.mem_ker]
      exact congrFun (hL_inj (hLb.trans (map_zero L).symm)) k
    have hdiff_sq : eA i - u ∈ IsLocalRing.maximalIdeal A • IsLocalRing.maximalIdeal A := by
      rw [← hb]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hb_m k) (heA_mem k)
    rw [SetLike.mem_coe, show eA i = u + (eA i - u) by ring]
    exact Submodule.add_mem_sup hu_IA hdiff_sq
  have hm_fg : (IsLocalRing.maximalIdeal A).FG :=
    hm_span ▸ Submodule.fg_span (Set.finite_range eA)
  exact le_antisymm hIA_le
    (Submodule.le_of_le_smul_of_le_jacobson hm_fg
      (IsLocalRing.ringJacobson_eq_maximalIdeal (R := A)).ge hm_le)

/-- Generic smoothness at the generic point of a partition space: under full Jacobian rank
$n - |\pi|$, the local ring $(R / I)_{P_\pi / I}$ is isomorphic to the residue field
$\mathrm{Frac}(K[y_B : B \in \pi])$. -/
noncomputable def localRing_partition_equiv_field_of_jacobian_rank {K ι : Type*} [Field K]
    [Finite ι] {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (I : Ideal (MvPolynomial (Fin n) K)) (f : ι → MvPolynomial (Fin n) K)
    (hIP : I ≤ partitionIdeal K π) (hfI : ∀ a, f a ∈ I)
    (hrank : (TauCeti.jacobiMatrixAt
      (fun a => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K))) (f a))
      (partitionGenericPoint K π)).rank = n - π.parts.card) :
    partitionQuotLocalRing K π I hIP ≃+* FractionRing (MvPolynomial π.parts K) := by
  have : (partitionIdeal K π).IsPrime := isPrime_partitionIdeal K π
  have heq : I.map (algebraMap (MvPolynomial (Fin n) K) (partLoc K π)) =
      RingHom.ker (localResidueHom K π) :=
    (map_eq_maximalIdeal_of_jacobian_rank π I f hIP hfI hrank).trans
      (ker_localResidueHom K π).symm
  exact (localizationQuotientEquiv I (partitionIdeal K π) hIP).trans
    (((Ideal.quotientEquivAlgOfEq ℤ heq).toRingEquiv).trans
      (RingHom.quotientKerEquivOfSurjective (localResidueHom_surjective K π)))

/-- Under full Jacobian rank $n - |\pi|$, the local ring at the generic point of $D_\pi$ is a
field (regular of dimension $0$, i.e., generically smooth). -/
theorem isField_localRing_partition_of_jacobian_rank {K ι : Type*} [Field K] [Finite ι] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (I : Ideal (MvPolynomial (Fin n) K))
    (f : ι → MvPolynomial (Fin n) K) (hIP : I ≤ partitionIdeal K π) (hfI : ∀ a, f a ∈ I)
    (hrank : (TauCeti.jacobiMatrixAt
      (fun a => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K))) (f a))
      (partitionGenericPoint K π)).rank = n - π.parts.card) :
    IsField (partitionQuotLocalRing K π I hIP) :=
  (localRing_partition_equiv_field_of_jacobian_rank π I f hIP hfI hrank).toMulEquiv.isField
    (Field.toIsField (FractionRing (MvPolynomial π.parts K)))

/-- Under full Jacobian rank $n - |\pi|$, the generic multiplicity (self-module length of the local
ring at $\eta_\pi$) equals $1$. -/
theorem length_localRing_partition_of_jacobian_rank {K ι : Type*} [Field K] [Finite ι] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (I : Ideal (MvPolynomial (Fin n) K))
    (f : ι → MvPolynomial (Fin n) K) (hIP : I ≤ partitionIdeal K π) (hfI : ∀ a, f a ∈ I)
    (hrank : (TauCeti.jacobiMatrixAt
      (fun a => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K))) (f a))
      (partitionGenericPoint K π)).rank = n - π.parts.card) :
    Module.length (partitionQuotLocalRing K π I hIP) (partitionQuotLocalRing K π I hIP) = 1 := by
  rw [RingEquiv.moduleLength_eq
      (localRing_partition_equiv_field_of_jacobian_rank π I f hIP hfI hrank),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

/-! ### Applications to All Four Extremal Component Families (`main.tex:190-191, 512-535`) -/

private lemma map_pderivFinset_esymm {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (n d : ℕ) (I : Finset (Fin n)) :
    MvPolynomial.map φ (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) =
      pderivFinset I (MvPolynomial.esymm (Fin n) L d) := by
  rw [← pderivFinset_map, ← esymmSubset_univ K, esymmSubset_map, esymmSubset_univ]

private lemma charP_fractionRing_mvPolynomial {K σ : Type*} [Field K] {p : ℕ} [CharP K p] :
    CharP (FractionRing (MvPolynomial σ K)) p :=
  charP_of_injective_ringHom (f := algebraMap K (FractionRing (MvPolynomial σ K)))
    (RingHom.injective _) p

private lemma modEq_smallestPPowGe_of_gt {p d a b : ℕ} (hp : p.Prime)
    (h : a ≡ b [MOD smallestPPowGt p d]) : a ≡ b [MOD smallestPPowGe p d] := by
  have hdvd : smallestPPowGe p d ∣ smallestPPowGt p d := by
    rw [smallestPPowGe_def, smallestPPowGt_def]
    refine Nat.pow_dvd_pow p ?_
    rw [Nat.clog_le_iff_le_pow hp.one_lt]
    exact (Nat.lt_pow_succ_log_self hp.one_lt d).le
  exact h.of_dvd hdvd

private lemma smallestPPowGt_dvd_of_le {p a b : ℕ} (hab : a ≤ b) :
    smallestPPowGt p a ∣ smallestPPowGt p b := by
  rw [smallestPPowGt_def, smallestPPowGt_def]
  exact Nat.pow_dvd_pow p (Nat.add_le_add_right (Nat.log_mono_right hab) 1)

private lemma singleLargeBlockPartition_parts_mem {n : ℕ} (S : Finset (Fin n))
    (hS : S ≠ Finset.univ) :
    Sᶜ ∈ (singleLargeBlockPartition S hS).parts ∧
      ∀ i ∈ S, ({i} : Finset (Fin n)) ∈ (singleLargeBlockPartition S hS).parts := by
  let π := singleLargeBlockPartition S hS
  have hblk_compl : ∀ i ∉ S, ∀ j ∉ S, partBlk π i = partBlk π j := fun i hi j hj => by
    let x : Fin n → Bool := fun k => decide (k ∈ (partBlk π i).1)
    have hx : x ∈ singleLargeBlockSpace Bool S := by
      rw [← partitionSpace_singleLargeBlockPartition Bool S hS, mem_partitionSpace_iff]
      intro B hB a ha b hb
      by_cases hBi : B = (partBlk π i).1
      · subst hBi; simp [x, ha, hb]
      · have hd : Disjoint B (partBlk π i).1 :=
          π.supIndep.pairwiseDisjoint hB (partBlk π i).2 hBi
        simp [x, Finset.disjoint_left.mp hd ha, Finset.disjoint_left.mp hd hb]
    have hEq := mem_singleLargeBlockSpace_iff.mp hx j hj i hi
    simp only [x, mem_partBlk π i, decide_true, decide_eq_true_eq] at hEq
    exact (partBlk_eq π hEq).symm
  have hblk_sing : ∀ i ∈ S, (partBlk π i).1 = {i} := fun i hi => by
    ext j; simp only [Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun h => h ▸ mem_partBlk π i⟩
    let x : Fin n → Bool := fun k => decide (k = i)
    have hx : x ∈ partitionSpace Bool π := by
      rw [partitionSpace_singleLargeBlockPartition Bool S hS, mem_singleLargeBlockSpace_iff]
      intro a ha b hb
      simp [x, show a ≠ i from fun h => ha (h ▸ hi), show b ≠ i from fun h => hb (h ▸ hi)]
    simpa [x] using mem_partitionSpace_iff.mp hx _ (partBlk π i).2 j hj i (mem_partBlk π i)
  refine ⟨?_, fun i hi => hblk_sing i hi ▸ (partBlk π i).2⟩
  have hne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hS; ext k
    simp only [Finset.mem_univ, iff_true]; by_contra hk
    exact Finset.notMem_empty k (h ▸ Finset.mem_compl.mpr hk)
  obtain ⟨j₀, hj₀⟩ := hne
  have hEq : (partBlk π j₀).1 = Sᶜ := by
    ext k; simp only [Finset.mem_compl]
    refine ⟨fun hk hkS => ?_,
      fun hk => hblk_compl k hk j₀ (Finset.mem_compl.mp hj₀) ▸ mem_partBlk π k⟩
    have h2 : j₀ ∈ ({k} : Finset (Fin n)) := by
      rw [← hblk_sing k hkS, partBlk_eq π hk]; exact mem_partBlk π j₀
    exact Finset.mem_compl.mp hj₀ (Finset.mem_singleton.mp h2 ▸ hkS)
  exact hEq ▸ (partBlk π j₀).2

private lemma singleLargeBlock_genericPoint_props {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    let π := singleLargeBlockPartition S hS
    let b : FractionRing (MvPolynomial π.parts K) :=
      algebraMap (MvPolynomial π.parts K) _
        (MvPolynomial.X ⟨Sᶜ, (singleLargeBlockPartition_parts_mem S hS).1⟩)
    (∀ k ∈ Sᶜ, partitionGenericPoint K π k = b) ∧
      (∀ i ∈ S, partitionGenericPoint K π i ≠ b) := by
  let π := singleLargeBlockPartition S hS
  let B₀ : π.parts := ⟨Sᶜ, (singleLargeBlockPartition_parts_mem S hS).1⟩
  have hxb : ∀ k ∈ Sᶜ, partitionGenericPoint K π k =
      algebraMap (MvPolynomial π.parts K) _ (MvPolynomial.X B₀) := fun k hk => by
    simp only [partitionGenericPoint, partBlk_eq π (B := B₀) hk]
  refine ⟨hxb, fun i hi => ?_⟩
  have hBi := (singleLargeBlockPartition_parts_mem S hS).2 i hi
  have hne : ({i} : Finset (Fin n)) ≠ Sᶜ := fun h =>
    Finset.mem_compl.mp (h ▸ Finset.mem_singleton_self i) hi
  obtain ⟨j, hj⟩ := π.nonempty_of_mem_parts B₀.2
  rw [← hxb j hj]
  exact partitionGenericPoint_distinct K π _ hBi _ B₀.2 hne i (Finset.mem_singleton_self i) j hj

/-- Generic smoothness of every extremal component of $C_1(e_d)$ (`thm:components`,
`main.tex:190-191, 512`). -/
noncomputable def localRing_deriv_one_extremal_equiv_field {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d]) :
    partitionQuotLocalRing K π (derivIdeal K n d 1)
        (derivIdeal_one_le_partitionIdeal hd hπ hmod) ≃+*
      FractionRing (MvPolynomial π.parts K) := by
  have : CharP (FractionRing (MvPolynomial π.parts K)) p := charP_fractionRing_mvPolynomial
  refine localRing_partition_equiv_field_of_jacobian_rank π (derivIdeal K n d 1)
    (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d))
    (derivIdeal_one_le_partitionIdeal hd hπ hmod)
    (fun i => by
      rw [derivIdeal_def]; exact Ideal.subset_span ⟨{i}, Finset.card_singleton i, by simp⟩) ?_
  have hfun : (fun i : Fin n => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K)))
        (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d))) =
      fun i => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) _ d) :=
    funext fun i => (by
      simpa using map_pderivFinset_esymm (algebraMap K (FractionRing (MvPolynomial π.parts K)))
        n d {i})
  rw [hfun, hπ]
  exact rank_hessian_esymm_on_partition hd hπ hmod
    (partitionGenericPoint_mem_partitionSpace K π) (partitionGenericPoint_distinct K π)

/-- Every extremal component of $C_1(e_d)$ has generic multiplicity $1$ (`thm:components`,
`main.tex:190-191, 512`). -/
theorem length_localRing_deriv_one_extremal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d]) :
    Module.length
      (partitionQuotLocalRing K π (derivIdeal K n d 1)
        (derivIdeal_one_le_partitionIdeal hd hπ hmod))
      (partitionQuotLocalRing K π (derivIdeal K n d 1)
        (derivIdeal_one_le_partitionIdeal hd hπ hmod)) = 1 := by
  rw [RingEquiv.moduleLength_eq (localRing_deriv_one_extremal_equiv_field hd hπ hmod),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- Generic smoothness of every extremal component of $Z_2(e_d)$ (`thm:components`,
`main.tex:190-191, 512-514`). -/
noncomputable def localRing_mult_two_extremal_equiv_field {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d]) :
    partitionQuotLocalRing K π (multIdeal K n d 2)
        (multIdeal_two_le_partitionIdeal hd hπ hmod) ≃+*
      FractionRing (MvPolynomial π.parts K) := by
  have hp : p.Prime := Fact.out
  have : CharP (FractionRing (MvPolynomial π.parts K)) p := charP_fractionRing_mvPolynomial
  refine localRing_partition_equiv_field_of_jacobian_rank π (multIdeal K n d 2)
    (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d))
    (multIdeal_two_le_partitionIdeal hd hπ hmod)
    (fun i => by rw [multIdeal_def]; exact Ideal.subset_span ⟨{i}, by simp, by simp⟩) ?_
  have hfun : (fun i : Fin n => MvPolynomial.map
        (algebraMap K (FractionRing (MvPolynomial π.parts K)))
        (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d))) =
      fun i => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) _ d) :=
    funext fun i => (by
      simpa using map_pderivFinset_esymm (algebraMap K (FractionRing (MvPolynomial π.parts K)))
        n d {i})
  rw [hfun, hπ]
  exact rank_hessian_esymm_on_partition hd hπ
    (fun B hB => modEq_smallestPPowGe_of_gt hp (hmod B hB))
    (partitionGenericPoint_mem_partitionSpace K π) (partitionGenericPoint_distinct K π)

/-- Every extremal component of $Z_2(e_d)$ has generic multiplicity $1$ (`thm:components`,
`main.tex:190-191, 512-514`). -/
theorem length_localRing_mult_two_extremal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d]) :
    Module.length
      (partitionQuotLocalRing K π (multIdeal K n d 2)
        (multIdeal_two_le_partitionIdeal hd hπ hmod))
      (partitionQuotLocalRing K π (multIdeal K n d 2)
        (multIdeal_two_le_partitionIdeal hd hπ hmod)) = 1 := by
  rw [RingEquiv.moduleLength_eq (localRing_mult_two_extremal_equiv_field hd hπ hmod),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- Generic smoothness of every extremal component of $C_q(e_d)$ for $q \ge 2$ (`thm:components`,
`main.tex:190-191, 532-534`). -/
noncomputable def localRing_deriv_extremal_equiv_field {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d) :
    partitionQuotLocalRing K (singleLargeBlockPartition S hS) (derivIdeal K n d q)
        (derivIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv) ≃+*
      FractionRing (MvPolynomial (singleLargeBlockPartition S hS).parts K) := by
  let π := singleLargeBlockPartition S hS
  have : CharP (FractionRing (MvPolynomial π.parts K)) p := charP_fractionRing_mvPolynomial
  obtain ⟨hxb, hdist⟩ := singleLargeBlock_genericPoint_props (K := K) S hS
  refine localRing_partition_equiv_field_of_jacobian_rank π (derivIdeal K n d q)
    (fun I : {I : Finset (Fin n) // I.card = q} =>
      pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d))
    (derivIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv)
    (fun I => by rw [derivIdeal_def]; exact Ideal.subset_span ⟨I.1, I.2, rfl⟩) ?_
  have hfun : (fun I : {I : Finset (Fin n) // I.card = q} =>
        MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial π.parts K)))
          (pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d))) =
      fun I => pderivFinset I.1 (MvPolynomial.esymm (Fin n) _ d) :=
    funext fun I => map_pderivFinset_esymm _ n d I.1
  have hπcard : π.parts.card = d - q := by
    rw [card_parts_singleLargeBlockPartition S hS, hScard]; omega
  rw [hfun, hπcard]
  exact rank_jacobian_derivLocus_on_singleLargeBlock hq hqd hdn hScard hS hdiv hxb hdist

/-- Every extremal component of $C_q(e_d)$ ($q \ge 2$) has generic multiplicity $1$
(`thm:components`, `main.tex:190-191, 532-534`). -/
theorem length_localRing_deriv_extremal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d) :
    Module.length
      (partitionQuotLocalRing K (singleLargeBlockPartition S hS) (derivIdeal K n d q)
        (derivIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv))
      (partitionQuotLocalRing K (singleLargeBlockPartition S hS) (derivIdeal K n d q)
        (derivIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv)) = 1 := by
  rw [RingEquiv.moduleLength_eq
    (localRing_deriv_extremal_equiv_field hq hqd hdn hScard hS hdiv),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- Ideal containment for $Z_s(e_d)$ ($s \ge 3$) on a single-large-block extremal space:
$I(Z_s(e_d)) \le P_{\pi_S}$ when $P_+(d) \mid L$. -/
theorem multIdeal_s_le_partitionIdeal_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d s : ℕ} (hs : 3 ≤ s) (hsd : s ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - s) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p d ∣ paramL n d) :
    multIdeal K n d s ≤ partitionIdeal K (singleLargeBlockPartition S hS) := by
  rw [show s = (s - 1) + 1 by omega]
  exact multIdeal_le_partitionIdeal_singleLargeBlock (q := s - 1) (by omega) hdn
    (by omega) hS hdiv

/-- Generic smoothness of every extremal component of $Z_s(e_d)$ for $s \ge 3$ (`thm:components`,
`main.tex:190-191, 534-535`). -/
noncomputable def localRing_mult_extremal_equiv_field {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d s : ℕ} (hs : 3 ≤ s) (hsd : s ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - s) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p d ∣ paramL n d) :
    partitionQuotLocalRing K (singleLargeBlockPartition S hS) (multIdeal K n d s)
        (multIdeal_s_le_partitionIdeal_singleLargeBlock hs hsd hdn hScard hS hdiv) ≃+*
      FractionRing (MvPolynomial (singleLargeBlockPartition S hS).parts K) := by
  let π := singleLargeBlockPartition S hS
  have : CharP (FractionRing (MvPolynomial π.parts K)) p := charP_fractionRing_mvPolynomial
  obtain ⟨hxb, hdist⟩ := singleLargeBlock_genericPoint_props (K := K) S hS
  have hdiv_r := (smallestPPowGt_dvd_of_le (Nat.sub_le d (s - 1))).trans hdiv
  refine localRing_partition_equiv_field_of_jacobian_rank π (multIdeal K n d s)
    (fun I : {I : Finset (Fin n) // I.card = s - 1} =>
      pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d))
    (multIdeal_s_le_partitionIdeal_singleLargeBlock hs hsd hdn hScard hS hdiv)
    (fun I => by rw [multIdeal_def]; exact Ideal.subset_span ⟨I.1, by omega, rfl⟩) ?_
  have hfun : (fun I : {I : Finset (Fin n) // I.card = s - 1} =>
        MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial π.parts K)))
          (pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d))) =
      fun I => pderivFinset I.1 (MvPolynomial.esymm (Fin n) _ d) :=
    funext fun I => map_pderivFinset_esymm _ n d I.1
  have hπcard : π.parts.card = d - (s - 1) := by
    rw [card_parts_singleLargeBlockPartition S hS, hScard]; omega
  rw [hfun, hπcard]
  exact rank_jacobian_derivLocus_on_singleLargeBlock (by omega) (by omega) hdn (by omega) hS
    hdiv_r hxb hdist

/-- Every extremal component of $Z_s(e_d)$ ($s \ge 3$) has generic multiplicity $1$
(`thm:components`, `main.tex:190-191, 534-535`). -/
theorem length_localRing_mult_extremal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d s : ℕ} (hs : 3 ≤ s) (hsd : s ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - s) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p d ∣ paramL n d) :
    Module.length
      (partitionQuotLocalRing K (singleLargeBlockPartition S hS) (multIdeal K n d s)
        (multIdeal_s_le_partitionIdeal_singleLargeBlock hs hsd hdn hScard hS hdiv))
      (partitionQuotLocalRing K (singleLargeBlockPartition S hS) (multIdeal K n d s)
        (multIdeal_s_le_partitionIdeal_singleLargeBlock hs hsd hdn hScard hS hdiv)) = 1 := by
  rw [RingEquiv.moduleLength_eq
    (localRing_mult_extremal_equiv_field hs hsd hdn hScard hS hdiv),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

end Papers.arxiv_2610_00259
