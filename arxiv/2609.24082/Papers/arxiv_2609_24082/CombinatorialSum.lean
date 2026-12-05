module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Misra, Bidisha Roy, B. Sury, "On
   existence of generalised Lehmer numbers modulo primes", arXiv:2609.24082v1,
   https://arxiv.org/abs/2609.24082v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_24082/README.md.
-/

public import Papers.arxiv_2609_24082.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Cyclotomic Trace, Symmetry, and Inclusion-Exclusion Formula for $\mathcal{C}_q(h)$

Formalizes the cyclotomic trace identity, special evaluation, reflection symmetry, root-of-unity
orthogonality, and exact inclusion-exclusion formula for the power sum
$\mathcal{C}_q(h) = \sum_{m=1}^{q-1} c_{q,m}(h)^q$ from Bikram Misra, Bidisha Roy, and B. Sury,
*On existence of generalised Lehmer numbers modulo primes* (`arXiv:2609.24082v1`), strictly under
standard Lean axioms.

## Main declarations

- Cyclotomic trace representation and denominator observation:
  `Papers.arxiv_2609_24082.cyclotomic_one_sub_zeta_pow_eq_zero`,
  `Papers.arxiv_2609_24082.cyclotomic_one_sub_zeta_ne_zero`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_trace_cyclotomic`.
- Special values and reflection symmetry:
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_two`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_three_two`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_neg_reflect`.
- Root-of-unity orthogonality and congruence-count formula:
  `Papers.arxiv_2609_24082.sum_Ico_primRootUnity_pow_eq_ite`,
  `Papers.arxiv_2609_24082.lehmerCongruenceCount`,
  `Papers.arxiv_2609_24082.lehmerCongruenceCount_def`,
  `Papers.arxiv_2609_24082.lehmerInclusionExclusionCount`,
  `Papers.arxiv_2609_24082.lehmerInclusionExclusionCount_def`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSumInt`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSumInt_def`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_congruenceCount`,
  `Papers.arxiv_2609_24082.lehmerCongruenceCount_eq_inclusionExclusion`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_intCast`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_formula`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_im_eq_zero`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_re_eq_intCast`.

## Source correspondence

`main.tex`:
- Section 1.1 (lines 169–170) & Section 2 (lines 567–568): cyclotomic trace identity
  `lehmerRootPowerSum_eq_trace_cyclotomic` (and denominator note
  `cyclotomic_one_sub_zeta_pow_eq_zero`, `cyclotomic_one_sub_zeta_ne_zero`).
- Section 1.1 (lines 172–173) & Section 2 (lines 570–571): `lehmerRootPowerSum_two`,
  `lehmerRootPowerSum_three_two`, `lehmerRootPowerSum_eq_neg_reflect`.
- Section 2, equation (2.8) (lines 591–596): `sum_Ico_primRootUnity_pow_eq_ite`.
- Section 2, equation (2.9) (lines 603–611): `lehmerCongruenceCount`,
  `lehmerInclusionExclusionCount`, `lehmerCongruenceCount_eq_inclusionExclusion`.
- Section 1.1 (line 286) & Section 2, Lemma 2.3 (lines 572–614):
  `lehmerRootPowerSum_eq_congruenceCount`, `lehmerRootPowerSum_eq_intCast`,
  `lehmerRootPowerSum_eq_formula`.
-/

public section

namespace Papers.arxiv_2609_24082

open Finset

/-! ### Cyclotomic trace representation -/

local instance instIsCyclotomicExtensionCyclotomicField (q : ℕ) [NeZero q] :
    IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
  CyclotomicField.isCyclotomicExtension q ℚ

/-- In the cyclotomic field $\mathbb{Q}(\zeta_q)$, the element $1 - \zeta_q^q$ vanishes identically
since $\zeta_q^q = 1$. -/
theorem cyclotomic_one_sub_zeta_pow_eq_zero {q : ℕ} [Fact q.Prime] :
    (1 : CyclotomicField q ℚ) -
      (IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)) ^ q = 0 := by
  rw [IsCyclotomicExtension.zeta_pow, sub_self]

/-- In the cyclotomic field $\mathbb{Q}(\zeta_q)$ for a prime $q$, the denominator $1 - \zeta_q$ is
nonzero. -/
theorem cyclotomic_one_sub_zeta_ne_zero {q : ℕ} [Fact q.Prime] :
    (1 : CyclotomicField q ℚ) -
      IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ) ≠ 0 := by
  have hq : q.Prime := Fact.out
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)) q :=
    IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)
  exact sub_ne_zero.mpr (hζ.ne_one hq.one_lt).symm

private lemma sum_units_zmod_eq_sum_Ico {M : Type*} [AddCommMonoid M] {q : ℕ} [Fact q.Prime]
    (f : ℕ → M) :
    (∑ u : (ZMod q)ˣ, f (u : ZMod q).val) = ∑ m ∈ Finset.Ico 1 q, f m := by
  have hq : q.Prime := Fact.out
  refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_Ico]
    exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
  · intro u₁ _ u₂ _ hval
    exact Units.ext (ZMod.val_injective q hval)
  · intro m hm
    rw [Finset.mem_Ico] at hm
    have hcop : m.Coprime q :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm.1 hm.2)).symm
    refine ⟨ZMod.unitOfCoprime m hcop, Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt hm.2]
  · intro _ _
    rfl

private lemma lehmerPartialRootSum_pow_eq_geom_div_pow {q m h : ℕ} [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m < q) (hh : 1 ≤ h) :
    lehmerPartialRootSum q m h ^ q =
      ((1 - (primRootUnity q ^ m) ^ (h - 1)) / (1 - primRootUnity q ^ m)) ^ q := by
  have hq : q.Prime := Fact.out
  set w : ℂ := primRootUnity q ^ m
  have hw_ne : w ≠ 1 := by
    have hm_ndvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt hm1 hmq
    exact fun h1 ↦
      hm_ndvd (((isPrimitiveRoot_primRootUnity hq.ne_zero).pow_eq_one_iff_dvd m).mp h1)
  have hw_pow : w ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, primRootUnity_pow_self, one_pow]
  have hsum : lehmerPartialRootSum q m h = w * ((1 - w ^ (h - 1)) / (1 - w)) := by
    rw [lehmerPartialRootSum_def]
    have hshift : (∑ r ∈ Finset.Ico 1 h, primRootUnity q ^ (m * r)) =
        ∑ k ∈ Finset.range (h - 1), w ^ (k + 1) := by
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have hr1 : r - 1 + 1 = r := by omega
        rw [hr1, pow_mul]
    rw [hshift]
    have hfactor : (∑ k ∈ Finset.range (h - 1), w ^ (k + 1)) =
        w * ∑ k ∈ Finset.range (h - 1), w ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [hfactor, geom_sum_eq hw_ne]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne
    congr 1
    field_simp [h1w, hw1]
    ring
  rw [hsum, mul_pow, hw_pow, one_mul]

/-- Cyclotomic trace representation
$\mathcal{C}_q(h) = \mathrm{Tr}_{\mathbb{Q}(\zeta_q)/\mathbb{Q}}(((1 - \zeta_q^{h-1}) /
(1 - \zeta_q))^q)$ for prime $q$ and $h \ge 1$. -/
theorem lehmerRootPowerSum_eq_trace_cyclotomic {q h : ℕ} [Fact q.Prime] (hh : 1 ≤ h) :
    lehmerRootPowerSum q h =
      ((Algebra.trace ℚ (CyclotomicField q ℚ)
        (((1 - (IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)) ^ (h - 1)) /
          (1 - IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ))) ^ q) : ℚ) : ℂ) := by
  have hq : q.Prime := Fact.out
  set ζ : CyclotomicField q ℚ := IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hq.pos
  let pb : PowerBasis ℚ (CyclotomicField q ℚ) := hζ.powerBasis ℚ
  have hpb_gen : pb.gen = ζ := hζ.powerBasis_gen ℚ
  have hroot : Polynomial.aeval (primRootUnity q) (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_gen, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (isPrimitiveRoot_primRootUnity hq.ne_zero).isRoot_cyclotomic hq.pos
  let φ : CyclotomicField q ℚ →ₐ[ℚ] ℂ := pb.lift (primRootUnity q) hroot
  have hφ_zeta : φ ζ = primRootUnity q := by
    rw [← hpb_gen]
    exact pb.lift_gen (primRootUnity q) hroot
  have : FiniteDimensional ℚ (CyclotomicField q ℚ) :=
    IsCyclotomicExtension.finiteDimensional {q} ℚ (CyclotomicField q ℚ)
  have : IsGalois ℚ (CyclotomicField q ℚ) :=
    IsCyclotomicExtension.isGalois {q} ℚ (CyclotomicField q ℚ)
  set x : CyclotomicField q ℚ := ((1 - ζ ^ (h - 1)) / (1 - ζ)) ^ q
  have htr : ((Algebra.trace ℚ (CyclotomicField q ℚ) x : ℚ) : ℂ) =
      ∑ σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ, φ (σ x) := by
    have h1 := congrArg φ (trace_eq_sum_automorphisms (K := ℚ) x)
    rw [AlgHom.commutes, map_sum] at h1
    simpa only [eq_ratCast] using h1
  rw [htr]
  let e := IsCyclotomicExtension.autEquivPow (CyclotomicField q ℚ) hirr
  rw [← Equiv.sum_comp e.symm.toEquiv (fun σ ↦ φ (σ x))]
  have hterm : ∀ u : (ZMod q)ˣ,
      φ ((e.symm.toEquiv u) x) =
        ((1 - (primRootUnity q ^ (u : ZMod q).val) ^ (h - 1)) /
          (1 - primRootUnity q ^ (u : ZMod q).val)) ^ q := by
    intro u
    have hσζ : (e.symm.toEquiv u) ζ = ζ ^ (u : ZMod q).val :=
      IsCyclotomicExtension.autEquivPow_symm_apply_zeta (CyclotomicField q ℚ) hirr u
    simp only [x, map_pow, map_div₀, map_sub, map_one, hσζ, hφ_zeta]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
  rw [sum_units_zmod_eq_sum_Ico (fun m ↦
    ((1 - (primRootUnity q ^ m) ^ (h - 1)) / (1 - primRootUnity q ^ m)) ^ q)]
  rw [lehmerRootPowerSum_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  exact lehmerPartialRootSum_pow_eq_geom_div_pow hm.1 hm.2 hh

/-! ### Special values and reflection symmetry -/

/-- Special evaluation $\mathcal{C}_q(2) = q - 1$ for $q \ge 1$. -/
theorem lehmerRootPowerSum_two {q : ℕ} (hq : 1 ≤ q) :
    lehmerRootPowerSum q 2 = ((q - 1 : ℕ) : ℂ) := by
  rw [lehmerRootPowerSum_eq_sum_Icc hq]
  have hterm : ∀ m ∈ Finset.Icc 1 (q - 1), lehmerPartialRootSum q m 2 ^ q = 1 := by
    intro m _
    rw [lehmerPartialRootSum_def]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, mul_one, ← pow_mul, mul_comm, pow_mul,
      primRootUnity_pow_self, one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    Nat.add_sub_cancel]

/-- Concrete evaluation $\mathcal{C}_3(2) = 2$. -/
theorem lehmerRootPowerSum_three_two : lehmerRootPowerSum 3 2 = 2 := by
  rw [lehmerRootPowerSum_two (by omega)]
  norm_num

/-- Reflection symmetry $\mathcal{C}_q(h) = -\mathcal{C}_q(q + 2 - h)$ for odd primes $q$ and
$1 \le h \le q + 1$. -/
theorem lehmerRootPowerSum_eq_neg_reflect {q h : ℕ} [Fact q.Prime] (hq_odd : Odd q)
    (hh1 : 1 ≤ h) (hhq : h ≤ q + 1) :
    lehmerRootPowerSum q h = -lehmerRootPowerSum q (q + 2 - h) := by
  have hq : q.Prime := Fact.out
  rw [lehmerRootPowerSum_def, lehmerRootPowerSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  set w : ℂ := primRootUnity q ^ m
  have hw_ne : w ≠ 1 := by
    have hm_ndvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt hm.1 hm.2
    exact fun h1 ↦
      hm_ndvd (((isPrimitiveRoot_primRootUnity hq.ne_zero).pow_eq_one_iff_dvd m).mp h1)
  have hw_pow : w ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, primRootUnity_pow_self, one_pow]
  have hfull : ∑ r ∈ Finset.Ico 1 (q + 1), primRootUnity q ^ (m * r) = 0 := by
    have hshift : (∑ r ∈ Finset.Ico 1 (q + 1), primRootUnity q ^ (m * r)) =
        w * ∑ k ∈ Finset.range q, w ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, pow_mul, pow_succ']
    rw [hshift, geom_sum_eq hw_ne, hw_pow, sub_self, zero_div, mul_zero]
  have hle1 : 1 ≤ q + 2 - h := by omega
  have hle2 : q + 2 - h ≤ q + 1 := by omega
  rw [← Finset.sum_Ico_consecutive _ hle1 hle2] at hfull
  have htail : ∑ r ∈ Finset.Ico (q + 2 - h) (q + 1), primRootUnity q ^ (m * r) =
      w ^ (q + 1 - h) * lehmerPartialRootSum q m h := by
    rw [lehmerPartialRootSum_def, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - (q + 1 - h)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Ico] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ hEq
      rw [Finset.mem_Ico] at hr₁ hr₂
      omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      refine ⟨s + (q + 1 - h), ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hr_eq : r = (q + 1 - h) + (r - (q + 1 - h)) := by omega
      conv_lhs => rw [hr_eq, mul_add, pow_add, pow_mul]
  have hrel : lehmerPartialRootSum q m (q + 2 - h) =
      -(w ^ (q + 1 - h) * lehmerPartialRootSum q m h) := by
    rw [lehmerPartialRootSum_def]
    rw [htail] at hfull
    exact eq_neg_of_add_eq_zero_left hfull
  have hpow : lehmerPartialRootSum q m (q + 2 - h) ^ q = -(lehmerPartialRootSum q m h ^ q) := by
    rw [hrel, hq_odd.neg_pow, mul_pow, ← pow_mul, mul_comm (q + 1 - h) q, pow_mul, hw_pow,
      one_pow, one_mul]
  rw [hpow, neg_neg]

/-! ### Orthogonality and congruence-count reduction -/

/-- Root-of-unity orthogonality relation
$\sum_{m=1}^{q-1} \zeta_q^{m s} = q - 1$ if $q \mid s$ and $-1$ otherwise, for $q \ge 1$. -/
theorem sum_Ico_primRootUnity_pow_eq_ite {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    ∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * s) =
      if q ∣ s then ((q - 1 : ℕ) : ℂ) else -1 := by
  have hq0 : q ≠ 0 := by omega
  by_cases hdvd : q ∣ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdvd).elim)]
    obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * (q * k)) = 1 := by
      intro m _
      rw [show m * (q * k) = q * (m * k) by ring, pow_mul, primRootUnity_pow_self, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hdvd h).elim)]
    set ζ : ℂ := primRootUnity q ^ s
    have hζ_ne : ζ ≠ 1 := fun h1 ↦
      hdvd (((isPrimitiveRoot_primRootUnity hq0).pow_eq_one_iff_dvd s).mp h1)
    have hζ_pow : ζ ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primRootUnity_pow_self, one_pow]
    have hrewrite : (∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * s)) =
        ∑ m ∈ Finset.Ico 1 q, ζ ^ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, pow_mul]
    have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hrange : ∑ m ∈ Finset.range q, ζ ^ m = 0 := by
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
    rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hrange
    rw [hrewrite]
    exact eq_neg_of_add_eq_zero_right hrange

/-- Solution count $N_q(h)$ of tuples $(r_1, \dots, r_q) \in \{1, \dots, h - 1\}^q$ satisfying
$q \mid (r_1 + \dots + r_q)$. -/
def lehmerCongruenceCount (q h : ℕ) : ℕ :=
  #((Fintype.piFinset fun _ : Fin q ↦ Finset.Ico 1 h).filter fun r ↦
    q ∣ ∑ i : Fin q, r i)

/-- Definitional unfolding of `lehmerCongruenceCount`. -/
theorem lehmerCongruenceCount_def (q h : ℕ) :
    lehmerCongruenceCount q h =
      #((Fintype.piFinset fun _ : Fin q ↦ Finset.Ico 1 h).filter fun r ↦
        q ∣ ∑ i : Fin q, r i) := by
  rfl

/-- Inclusion-exclusion integer formula for $N_q(h)$:
$\sum_{t=1}^{h-1} \sum_{j=0}^{\lfloor q(t-1)/(h-1) \rfloor} (-1)^j \binom{q}{j}
\binom{tq - j(h-1) - 1}{q - 1}$. -/
def lehmerInclusionExclusionCount (q h : ℕ) : ℤ :=
  ∑ t ∈ Finset.Ico 1 h,
    ∑ j ∈ Finset.Icc 0 (q * (t - 1) / (h - 1)),
      (-1 : ℤ) ^ j * (q.choose j : ℤ) * ((t * q - j * (h - 1) - 1).choose (q - 1) : ℤ)

/-- Definitional unfolding of `lehmerInclusionExclusionCount`. -/
theorem lehmerInclusionExclusionCount_def (q h : ℕ) :
    lehmerInclusionExclusionCount q h =
      ∑ t ∈ Finset.Ico 1 h,
        ∑ j ∈ Finset.Icc 0 (q * (t - 1) / (h - 1)),
          (-1 : ℤ) ^ j * (q.choose j : ℤ) * ((t * q - j * (h - 1) - 1).choose (q - 1) : ℤ) := by
  rfl

/-- Integer value $q N_q(h) - (h - 1)^q$ of the power sum $\mathcal{C}_q(h)$. -/
def lehmerRootPowerSumInt (q h : ℕ) : ℤ :=
  (q : ℤ) * lehmerInclusionExclusionCount q h - ((h - 1 : ℕ) : ℤ) ^ q

/-- Definitional unfolding of `lehmerRootPowerSumInt`. -/
theorem lehmerRootPowerSumInt_def (q h : ℕ) :
    lehmerRootPowerSumInt q h =
      (q : ℤ) * lehmerInclusionExclusionCount q h - ((h - 1 : ℕ) : ℤ) ^ q := by
  rfl

/-- Reduction $\mathcal{C}_q(h) = q N_q(h) - (h - 1)^q$ for $q \ge 1$ and $h \ge 1$. -/
theorem lehmerRootPowerSum_eq_congruenceCount {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    lehmerRootPowerSum q h =
      (q : ℂ) * (lehmerCongruenceCount q h : ℂ) - ((h - 1 : ℕ) : ℂ) ^ q := by
  set P : Finset (Fin q → ℕ) := Fintype.piFinset fun _ : Fin q ↦ Finset.Ico 1 h
  have hexpand : ∀ m : ℕ,
      lehmerPartialRootSum q m h ^ q =
        ∑ r ∈ P, primRootUnity q ^ (m * ∑ i : Fin q, r i) := by
    intro m
    rw [lehmerPartialRootSum_def, Finset.sum_pow']
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  rw [lehmerRootPowerSum_def]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ P,
      (∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * ∑ i : Fin q, r i)) =
        (if q ∣ ∑ i : Fin q, r i then (q : ℂ) else 0) - 1 := by
    intro r _
    rw [sum_Ico_primRootUnity_pow_eq_ite hq, Nat.cast_sub hq, Nat.cast_one]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hfirst : (∑ r ∈ P, if q ∣ ∑ i : Fin q, r i then (q : ℂ) else 0) =
      (q : ℂ) * (lehmerCongruenceCount q h : ℂ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm, lehmerCongruenceCount_def]
  have hsecond : (∑ _r ∈ P, (1 : ℂ)) = ((h - 1 : ℕ) : ℂ) ^ q := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hIco : Finset.Ico 1 h = Finset.Icc 1 (h - 1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_iff_le_pred hh]
    have hcard : #P = (h - 1) ^ q := by
      simp [P, hIco, Fintype.card_piFinset, Nat.card_Icc]
    rw [hcard, Nat.cast_pow]
  rw [hfirst, hsecond]

/-! ### Bounded-composition inclusion-exclusion -/

private def compFinset (q S : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.range (S + 1)).filter fun x ↦ ∑ i : Fin q, x i = S

private lemma mem_compFinset {q S : ℕ} {x : Fin q → ℕ} :
    x ∈ compFinset q S ↔ ∑ i : Fin q, x i = S := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : x i ≤ ∑ j : Fin q, x j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_add_choose_eq (S n : ℕ) :
    ∑ k ∈ Finset.range (S + 1), (k + n).choose n = (S + n + 1).choose (n + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : S + 1 + n = S + n + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ]

private lemma card_compFinset {q : ℕ} (hq : 1 ≤ q) :
    ∀ S : ℕ, #(compFinset q S) = (S + q - 1).choose (q - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  induction n with
  | zero =>
    intro S
    have hEq : compFinset 1 S = {fun _ : Fin 1 ↦ S} := by
      ext x
      rw [mem_compFinset, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h
        funext i
        fin_cases i
        exact h
      · intro h
        subst h
        rfl
    rw [hEq, Finset.card_singleton]
    simp
  | succ n ih =>
    intro S
    have hpart : #(compFinset (n + 2) S) =
        ∑ a ∈ Finset.range (S + 1),
          #((compFinset (n + 2) S).filter fun x ↦ x (Fin.last (n + 1)) = a) := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx ↦ ?_
      simp only [Finset.mem_coe] at hx ⊢
      rw [mem_compFinset] at hx
      rw [Finset.mem_range]
      have hle : x (Fin.last (n + 1)) ≤ ∑ j : Fin (n + 2), x j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    rw [hpart]
    have hfiber : ∀ a ∈ Finset.range (S + 1),
        #((compFinset (n + 2) S).filter fun x ↦ x (Fin.last (n + 1)) = a) =
          #(compFinset (n + 1) (S - a)) := by
      intro a ha
      rw [Finset.mem_range] at ha
      refine Finset.card_bij (fun x _ ↦ Fin.init x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, mem_compFinset] at hx
        rw [mem_compFinset]
        have hsplit := Fin.sum_univ_castSucc x
        rw [hx.1, hx.2] at hsplit
        have hinit : ∑ i : Fin (n + 1), Fin.init x i = ∑ i : Fin (n + 1), x i.castSucc := rfl
        omega
      · intro x₁ hx₁ x₂ hx₂ hinit
        rw [Finset.mem_filter] at hx₁ hx₂
        have h1 := Fin.snoc_init_self x₁
        have h2 := Fin.snoc_init_self x₂
        rw [← h1, ← h2, hinit, hx₁.2, hx₂.2]
      · intro y hy
        rw [mem_compFinset] at hy
        refine ⟨Fin.snoc y a, ?_, by funext i; simp [Fin.init, Fin.snoc_castSucc]⟩
        rw [Finset.mem_filter, mem_compFinset, Fin.snoc_last]
        refine ⟨?_, rfl⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Fin.snoc_castSucc]
        omega
    rw [Finset.sum_congr rfl hfiber]
    have hih : ∀ a ∈ Finset.range (S + 1),
        #(compFinset (n + 1) (S - a)) = (S - a + n).choose n := by
      intro a _
      rw [ih (by omega) (S - a)]
      simp
    rw [Finset.sum_congr rfl hih]
    have hrefl : (∑ a ∈ Finset.range (S + 1), (S - a + n).choose n) =
        ∑ k ∈ Finset.range (S + 1), (k + n).choose n := by
      refine Finset.sum_bij (fun a _ ↦ S - a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_range] at ha ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        rw [Finset.mem_range] at ha₁ ha₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨S - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hrefl, sum_range_add_choose_eq]
    have hidx : S + (n + 2) - 1 = S + n + 1 := by omega
    rw [hidx]
    rfl

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (B : Finset α) :
    (∑ A ∈ B.powerset, (-1 : ℤ) ^ (#A)) = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ A ∈ s.powerset.image (insert a), (-1 : ℤ) ^ (#A)) =
          -(∑ A ∈ s.powerset, (-1 : ℤ) ^ (#A)) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem haA, pow_succ]
          ring
        · intro A₁ hA₁ A₂ hA₂ hEq
          have ha1 : a ∉ A₁ := fun h ↦ ha (Finset.mem_powerset.mp hA₁ h)
          have ha2 : a ∉ A₂ := fun h ↦ ha (Finset.mem_powerset.mp hA₂ h)
          have := congrArg (fun t ↦ t.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, add_neg_cancel, ite_eq_right_iff.mpr (fun h ↦ (Finset.insert_ne_empty a s h).elim)]
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_image] at hA2
      obtain ⟨A', _, rfl⟩ := hA2
      exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a A'))

private lemma card_compFinset_bounded_eq {q m S : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (#((compFinset q S).filter fun x ↦ ∀ i : Fin q, x i < m) : ℤ) =
      ∑ j ∈ Finset.Icc 0 (S / m),
        (-1 : ℤ) ^ j * (q.choose j : ℤ) * ((S - j * m + q - 1).choose (q - 1) : ℤ) := by
  set U : Finset (Fin q → ℕ) := compFinset q S
  let bad : (Fin q → ℕ) → Finset (Fin q) := fun x ↦ Finset.univ.filter fun i ↦ m ≤ x i
  have hLHS : (#(U.filter fun x ↦ ∀ i : Fin q, x i < m) : ℤ) =
      ∑ A : Finset (Fin q), (-1 : ℤ) ^ (#A) * (#(U.filter fun x ↦ A ⊆ bad x) : ℤ) := by
    have hcard_eq : ∀ A : Finset (Fin q),
        (-1 : ℤ) ^ (#A) * (#(U.filter fun x ↦ A ⊆ bad x) : ℤ) =
          ∑ x ∈ U, if A ⊆ bad x then (-1 : ℤ) ^ (#A) else 0 := by
      intro A
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ U,
        (∑ A : Finset (Fin q), if A ⊆ bad x then (-1 : ℤ) ^ (#A) else 0) =
          if ∀ i : Fin q, x i < m then (1 : ℤ) else 0 := by
      intro x _
      have hpow : (∑ A : Finset (Fin q), if A ⊆ bad x then (-1 : ℤ) ^ (#A) else 0) =
          ∑ A ∈ (bad x).powerset, (-1 : ℤ) ^ (#A) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        ext A
        simp [Finset.mem_powerset]
      rw [hpow, sum_powerset_neg_one_pow_card]
      have hiff : bad x = ∅ ↔ ∀ i : Fin q, x i < m := by
        rw [Finset.eq_empty_iff_forall_notMem]
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      by_cases h : ∀ i : Fin q, x i < m
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ (h (hiff.mp h0)).elim),
          ite_eq_right_iff.mpr (fun h0 ↦ (h h0).elim)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfiber_card : ∀ A : Finset (Fin q),
      #(U.filter fun x ↦ A ⊆ bad x) =
        if (#A) * m ≤ S then (S - (#A) * m + q - 1).choose (q - 1) else 0 := by
    intro A
    by_cases hle : (#A) * m ≤ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), ← card_compFinset hq (S - (#A) * m)]
      refine Finset.card_bij (fun x _ i ↦ if i ∈ A then x i - m else x i) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, mem_compFinset] at hx
        rw [mem_compFinset]
        have hge : ∀ i ∈ A, m ≤ x i := fun i hi ↦ by
          have := hx.2 hi
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hsum_add :
            (∑ i : Fin q, if i ∈ A then x i - m else x i) + (#A) * m = ∑ i : Fin q, x i := by
          have hAm : (#A) * m = ∑ i : Fin q, if i ∈ A then m else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            congr 2
            ext i
            simp
          rw [hAm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · exact Nat.sub_add_cancel (hge i hi)
          · omega
        omega
      · intro x₁ hx₁ x₂ hx₂ hEq
        rw [Finset.mem_filter] at hx₁ hx₂
        funext i
        have hiEq := congrFun hEq i
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte] at hiEq
          have h1 : m ≤ x₁ i := by
            have := hx₁.2 hi
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
          have h2 : m ≤ x₂ i := by
            have := hx₂.2 hi
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
          omega
        · simpa [hi] using hiEq
      · intro y hy
        rw [mem_compFinset] at hy
        refine ⟨fun i ↦ if i ∈ A then y i + m else y i, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_compFinset]
          refine ⟨?_, ?_⟩
          · have hsum_add :
                (∑ i : Fin q, if i ∈ A then y i + m else y i) =
                  (∑ i : Fin q, y i) + (#A) * m := by
              have hAm : (#A) * m = ∑ i : Fin q, if i ∈ A then m else 0 := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
                congr 2
                ext i
                simp
              rw [hAm, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> omega
            omega
          · intro i hi
            simp [bad, hi]
        · funext i
          dsimp only
          split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro x hx hsub
      rw [mem_compFinset] at hx
      have hge : ∑ i ∈ A, m ≤ ∑ i ∈ A, x i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have := hsub hi
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hle_tot : ∑ i ∈ A, x i ≤ ∑ i : Fin q, x i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [Finset.sum_const, smul_eq_mul] at hge
      omega
  rw [hLHS]
  simp_rw [hfiber_card]
  have hgroup :
      (∑ A : Finset (Fin q),
          (-1 : ℤ) ^ (#A) *
            ((if (#A) * m ≤ S then (S - (#A) * m + q - 1).choose (q - 1) else 0 : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (q + 1),
          (q.choose j : ℤ) *
            ((-1 : ℤ) ^ j *
              ((if j * m ≤ S then (S - j * m + q - 1).choose (q - 1) else 0 : ℕ) : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin q) ↦ #A)
      (t := Finset.range (q + 1)) (fun A _ ↦ Finset.mem_range.mpr (by
        have := Finset.card_le_univ A
        simp only [Fintype.card_fin] at this
        omega))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin q) ↦ #A = j),
        (-1 : ℤ) ^ (#A) *
          ((if (#A) * m ≤ S then (S - (#A) * m + q - 1).choose (q - 1) else 0 : ℕ) : ℤ) =
        (-1 : ℤ) ^ j *
          ((if j * m ≤ S then (S - j * m + q - 1).choose (q - 1) else 0 : ℕ) : ℤ) := by
      intro A hA
      rw [(Finset.mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_j : #(Finset.univ.filter (fun A : Finset (Fin q) ↦ #A = j)) = q.choose j := by
      have hpowCard : Finset.univ.filter (fun A : Finset (Fin q) ↦ #A = j) =
          Finset.powersetCard j (Finset.univ : Finset (Fin q)) := by
        ext A
        simp [Finset.mem_powersetCard]
      rw [hpowCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_j]
  rw [hgroup]
  let F : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ j * (q.choose j : ℤ) * ((S - j * m + q - 1).choose (q - 1) : ℤ)
  have hclean :
      (∑ j ∈ Finset.range (q + 1),
          (q.choose j : ℤ) *
            ((-1 : ℤ) ^ j *
              ((if j * m ≤ S then (S - j * m + q - 1).choose (q - 1) else 0 : ℕ) : ℤ))) =
        ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ j * m ≤ S), F j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [F]
      ring
    · simp
  rw [hclean]
  have hsub : (Finset.range (q + 1)).filter (fun j ↦ j * m ≤ S) ⊆ Finset.Icc 0 (S / m) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, (Nat.le_div_iff_mul_le hm).mpr hj.2⟩
  refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjm : j * m ≤ S := (Nat.le_div_iff_mul_le hm).mp hj.2
  have hgt : q < j := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjm⟩)
  simp [F, Nat.choose_eq_zero_of_lt hgt]

/-- Inclusion-exclusion evaluation $N_q(h) = \sum_{t=1}^{h-1}
\sum_{j=0}^{\lfloor q(t-1)/(h-1) \rfloor} (-1)^j \binom{q}{j} \binom{tq - j(h-1) - 1}{q - 1}$ for
$q \ge 1$ and $h \ge 1$. -/
theorem lehmerCongruenceCount_eq_inclusionExclusion {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    (lehmerCongruenceCount q h : ℤ) = lehmerInclusionExclusionCount q h := by
  by_cases hh1 : h = 1
  · subst hh1
    have hIco : Finset.Ico 1 1 = ∅ := by decide
    have hpi : (Fintype.piFinset fun _ : Fin q ↦ Finset.Ico 1 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [Fintype.mem_piFinset] at hr
      have := hr ⟨0, hq⟩
      simp at this
    rw [lehmerCongruenceCount_def, lehmerInclusionExclusionCount_def, hpi, hIco]
    simp
  · have hm : 1 ≤ h - 1 := by omega
    set R : Finset (Fin q → ℕ) :=
      (Fintype.piFinset fun _ : Fin q ↦ Finset.Ico 1 h).filter fun r ↦ q ∣ ∑ i : Fin q, r i
    have hpart : #R = ∑ t ∈ Finset.Ico 1 h, #(R.filter fun r ↦ (∑ i : Fin q, r i) / q = t) := by
      refine Finset.card_eq_sum_card_fiberwise fun r hr ↦ ?_
      simp only [Finset.mem_coe] at hr ⊢
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hr
      rw [Finset.mem_Ico]
      have hlo : q ≤ ∑ i : Fin q, r i := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
          (Finset.mem_Ico.mp (hr.1 i)).1
        simpa using this
      have hhi : ∑ i : Fin q, r i ≤ q * (h - 1) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
          Nat.le_pred_of_lt (Finset.mem_Ico.mp (hr.1 i)).2
        simpa using this
      obtain ⟨t, ht⟩ := hr.2
      have hdiv : (∑ i : Fin q, r i) / q = t := by
        rw [ht, Nat.mul_div_cancel_left t hq]
      rw [hdiv]
      have ht_le : t ≤ h - 1 := Nat.le_of_mul_le_mul_left (ht ▸ hhi) hq
      constructor
      · nlinarith
      · omega
    rw [lehmerCongruenceCount_def, hpart, Nat.cast_sum, lehmerInclusionExclusionCount_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have hbij : #(R.filter fun r ↦ (∑ i : Fin q, r i) / q = t) =
        #((compFinset q (q * (t - 1))).filter fun x ↦ ∀ i : Fin q, x i < h - 1) := by
      refine Finset.card_bij (fun r _ i ↦ r i - 1) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset] at hr
        rw [Finset.mem_filter, mem_compFinset]
        obtain ⟨⟨hmem, hdvd⟩, hdiv⟩ := hr
        have hsum_eq : ∑ i : Fin q, r i = q * t := by
          obtain ⟨k, hk⟩ := hdvd
          rw [hk, Nat.mul_div_cancel_left k hq] at hdiv
          rw [hk, hdiv]
        have hshift : (∑ i : Fin q, (r i - 1)) + q = ∑ i : Fin q, r i := by
          calc
            (∑ i : Fin q, (r i - 1)) + q
                = (∑ i : Fin q, (r i - 1)) + ∑ _i : Fin q, (1 : ℕ) := by simp
            _ = ∑ i : Fin q, (r i - 1 + 1) := (Finset.sum_add_distrib).symm
            _ = ∑ i : Fin q, r i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h1 : 1 ≤ r i := (Finset.mem_Ico.mp (hmem i)).1
              omega
        refine ⟨?_, ?_⟩
        · have hqt : q * (t - 1) + q = q * t := by
            cases t with
            | zero => omega
            | succ t' => simp [Nat.mul_succ]
          omega
        · intro i
          dsimp only
          have hi := Finset.mem_Ico.mp (hmem i)
          omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset] at hr₁ hr₂
        funext i
        have h1 : 1 ≤ r₁ i := (Finset.mem_Ico.mp (hr₁.1.1 i)).1
        have h2 : 1 ≤ r₂ i := (Finset.mem_Ico.mp (hr₂.1.1 i)).1
        have hiEq := congrFun hEq i
        omega
      · intro x hx
        rw [Finset.mem_filter, mem_compFinset] at hx
        refine ⟨fun i ↦ x i + 1, ?_, by funext i; dsimp only; omega⟩
        rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
        have hsum : ∑ i : Fin q, (x i + 1) = q * t := by
          rw [Finset.sum_add_distrib, hx.1]
          have h1 : ∑ _i : Fin q, (1 : ℕ) = q := by simp
          rw [h1]
          cases t with
          | zero => omega
          | succ t' => simp [Nat.mul_succ]
        refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · rw [Finset.mem_Ico]
          have := hx.2 i
          omega
        · exact ⟨t, hsum⟩
        · rw [hsum, Nat.mul_div_cancel_left t hq]
    rw [hbij, card_compFinset_bounded_eq hq hm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hjm : j * (h - 1) ≤ q * (t - 1) := (Nat.le_div_iff_mul_le hm).mp hj.2
    have hqt : q * (t - 1) + q = t * q := by
      cases t with
      | zero => omega
      | succ t' =>
        simp only [Nat.add_sub_cancel]
        ring
    have harg : q * (t - 1) - j * (h - 1) + q - 1 = t * q - j * (h - 1) - 1 := by omega
    rw [harg]

/-! ### Exact integer and complex closed forms for $\mathcal{C}_q(h)$ -/

/-- Exact integer evaluation $\mathcal{C}_q(h) = \mathrm{lehmerRootPowerSumInt}(q, h)$ in
$\mathbb{C}$ for $q \ge 1$ and $h \ge 1$. -/
theorem lehmerRootPowerSum_eq_intCast {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    lehmerRootPowerSum q h = (lehmerRootPowerSumInt q h : ℂ) := by
  rw [lehmerRootPowerSum_eq_congruenceCount hq hh, lehmerRootPowerSumInt_def,
    ← lehmerCongruenceCount_eq_inclusionExclusion hq hh]
  push_cast
  rfl

/-- Explicit combinatorial formula for $\mathcal{C}_q(h)$ in $\mathbb{C}$ for $q \ge 1$ and
$h \ge 1$. -/
theorem lehmerRootPowerSum_eq_formula {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    lehmerRootPowerSum q h =
      (q : ℂ) *
          (∑ t ∈ Finset.Ico 1 h,
            ∑ j ∈ Finset.Icc 0 (q * (t - 1) / (h - 1)),
              (-1 : ℂ) ^ j * (q.choose j : ℂ) *
                ((t * q - j * (h - 1) - 1).choose (q - 1) : ℂ)) -
        ((h - 1 : ℕ) : ℂ) ^ q := by
  rw [lehmerRootPowerSum_eq_intCast hq hh, lehmerRootPowerSumInt_def,
    lehmerInclusionExclusionCount_def]
  push_cast
  rfl

/-- The power sum $\mathcal{C}_q(h)$ is real-valued for $q \ge 1$ and $h \ge 1$. -/
theorem lehmerRootPowerSum_im_eq_zero {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    (lehmerRootPowerSum q h).im = 0 := by
  rw [lehmerRootPowerSum_eq_intCast hq hh, Complex.intCast_im]

/-- Real part of $\mathcal{C}_q(h)$ equals the integer value `lehmerRootPowerSumInt q h` for
$q \ge 1$ and $h \ge 1$. -/
theorem lehmerRootPowerSum_re_eq_intCast {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    (lehmerRootPowerSum q h).re = (lehmerRootPowerSumInt q h : ℝ) := by
  rw [lehmerRootPowerSum_eq_intCast hq hh, Complex.intCast_re]

end Papers.arxiv_2609_24082
