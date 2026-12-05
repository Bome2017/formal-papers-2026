module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Papers.arxiv_2610_15869.SemiprimeDefs

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Prime Component, Dauns' Condition, and Prime Decomposition Theorem

This module formalizes the prime component construction, Dauns' condition comparison over
Dedekind domains and $\mathbb{Z}$, the minimal-prime lemmas, the key separation lemma, and the
prime decomposition theorem (`\label{rem:dauns}`, `\label{lem:Np}`, `\label{lem:minprime}`,
`\label{lem:key}`, and `\label{thmA}`) of Jakob Cimprič, *Semiprime and real submodules of
arbitrary modules are intersections of prime and real prime submodules* (`arXiv:2610.15869`).

## Main declarations

- `IsColonSemiprime.isRadical_colon_singleton`,
  `IsColonSemiprimeModule.isRadical_colon_singleton`, `forall_isRadical_colon_singleton_iff`,
  `IsColonSemiprime.isSemiprime`, `isColonSemiprimeModule_of_isDedekindDomain`,
  `isColonSemiprime_of_isDedekindDomain`,
  `isColonSemiprime_iff_forall_isRadical_of_isDedekindDomain`,
  `isColonSemiprimeModule_iff_forall_isRadical_of_isDedekindDomain`,
  `isRadical_span_singleton_int_iff`, `isColonSemiprimeModule_int_iff`,
  `isColonSemiprimeModule_zmod_six`, `isColonSemiprimeModule_int_prod_zmod_two`,
  `not_isColonSemiprimeModule_zmod_prime_pow`:
  Dauns' radical-colon comparison, Dedekind domain converse, and abelian-group torsion criterion.
- `primeComponent`, `primeComponent_def`, `mem_primeComponent_iff`,
  `sup_smul_top_le_primeComponent`, `le_primeComponent`, `smul_top_le_primeComponent`,
  `mem_primeComponent_iff_mkQ`, `primeComponent_eq_top_or_isPrime`,
  `isPrime_primeComponent_of_ne_top`, `colon_univ_primeComponent_of_ne_top`,
  `primeComponent_le_of_isPrime`, `primeComponent_eq_sInf`,
  `primeComponent_eq_top_iff_not_exists_isPrime`: the $\mathfrak{p}$-prime component
  $K(N, \mathfrak{p})$.
- `ideal_isRadical_exists_mul_mem_of_mem_minimalPrimes`, `ideal_isReal_of_mem_minimalPrimes`,
  `polynomial_not_isRadical_span_X_sq`, `polynomial_span_X_mem_minimalPrimes_span_X_sq`,
  `polynomial_not_exists_mul_X_mem_span_X_sq`, `polynomial_isRadical_bot`,
  `polynomial_span_X_notMem_minimalPrimes_bot`, `polynomial_not_exists_mul_X_mem_bot`:
  minimal-prime multiplier property, realness inheritance, and $k[X]$ sharpness witnesses.
- `IsColonSemiprimeModule.smul_notMem_smul_top_of_mem_minimalPrimes`,
  `IsColonSemiprimeModule.notMem_bot_primeComponent_of_mem_minimalPrimes`,
  `IsColonSemiprimeModule.exists_mem_minimalPrimes_notMem_bot_primeComponent`,
  `eq_sInf_minimalPrimes_primeComponent_of_isColonSemiprime`, `isColonSemiprime_tfae`,
  `isColonSemiprime_iff_eq_iInf_primeComponent`, `isColonSemiprime_iff_exists_sInf_isPrime`,
  `isColonSemiprime_primeRadical`, `isColonSemiprime_iff_primeRadical_eq_self`,
  `primeRadical_le_of_isColonSemiprime`, `primeRadical_idem`, `isLeast_primeRadical`:
  key separation lemma and prime decomposition theorem (using `Submodule.primeRadical`).

## Source correspondence

- Section 2 (`\label{sec:prelim}`):
  - `\label{rem:dauns}` and abelian-group paragraph (lines 138–156):
    `IsColonSemiprime.isRadical_colon_singleton`,
    `IsColonSemiprimeModule.isRadical_colon_singleton`, `forall_isRadical_colon_singleton_iff`,
    `IsColonSemiprime.isSemiprime`, `isColonSemiprimeModule_of_isDedekindDomain`,
    `isColonSemiprime_of_isDedekindDomain`,
    `isColonSemiprime_iff_forall_isRadical_of_isDedekindDomain`,
    `isColonSemiprimeModule_iff_forall_isRadical_of_isDedekindDomain`,
    `isRadical_span_singleton_int_iff`, `isColonSemiprimeModule_int_iff`,
    `isColonSemiprimeModule_zmod_six`, `isColonSemiprimeModule_int_prod_zmod_two`,
    `not_isColonSemiprimeModule_zmod_prime_pow`.
  - `\label{lem:Np}` (lines 160–176):
    `primeComponent`, `primeComponent_def`, `mem_primeComponent_iff`,
    `sup_smul_top_le_primeComponent`, `le_primeComponent`, `smul_top_le_primeComponent`,
    `mem_primeComponent_iff_mkQ`, `primeComponent_eq_top_or_isPrime`,
    `isPrime_primeComponent_of_ne_top`, `colon_univ_primeComponent_of_ne_top`,
    `primeComponent_le_of_isPrime`, `primeComponent_eq_sInf`,
    `primeComponent_eq_top_iff_not_exists_isPrime`.
  - `\label{lem:minprime}` and sharpness remark (lines 180–194):
    `ideal_isRadical_exists_mul_mem_of_mem_minimalPrimes`, `ideal_isReal_of_mem_minimalPrimes`,
    `polynomial_not_isRadical_span_X_sq`, `polynomial_span_X_mem_minimalPrimes_span_X_sq`,
    `polynomial_not_exists_mul_X_mem_span_X_sq`, `polynomial_isRadical_bot`,
    `polynomial_span_X_notMem_minimalPrimes_bot`, `polynomial_not_exists_mul_X_mem_bot`.
- Section 3 (`\label{sec:A}`, `\label{lem:key}`, lines 198–208) and Section 1 (`\label{thmA}`,
  lines 61–69, 210–217):
  `IsColonSemiprimeModule.smul_notMem_smul_top_of_mem_minimalPrimes`,
  `IsColonSemiprimeModule.notMem_bot_primeComponent_of_mem_minimalPrimes`,
  `IsColonSemiprimeModule.exists_mem_minimalPrimes_notMem_bot_primeComponent`,
  `eq_sInf_minimalPrimes_primeComponent_of_isColonSemiprime`, `isColonSemiprime_tfae`,
  `isColonSemiprime_iff_eq_iInf_primeComponent`, `isColonSemiprime_iff_exists_sInf_isPrime`,
  `isColonSemiprime_primeRadical`, `isColonSemiprime_iff_primeRadical_eq_self`,
  `primeRadical_le_of_isColonSemiprime`, `primeRadical_idem`, `isLeast_primeRadical`.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule

/-! ### 1. Dauns' radical-colon condition, Dedekind domains, and abelian groups -/

section DaunsAndDedekind

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If $N \le M$ is colon-semiprime, then $(N :_R \{m\})$ is radical for every $m \in M$. -/
theorem IsColonSemiprime.isRadical_colon_singleton {N : Submodule R M}
    (hN : IsColonSemiprime N) (m : M) : (N.colon {m}).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro r hr
  rw [mem_colon_singleton, sq, mul_smul, ← mem_colon_singleton] at hr
  exact mem_colon_singleton.mpr
    (hN.mem_of_mem_colon_singleton_smul_top (smul_mem_smul hr mem_top))

/-- Every colon ideal $(N :_R \{m\})$ is radical iff $r^2 \cdot m \in N \implies r \cdot m \in N$.
-/
theorem forall_isRadical_colon_singleton_iff {N : Submodule R M} :
    (∀ m : M, (N.colon {m}).IsRadical) ↔ ∀ ⦃r : R⦄ ⦃m : M⦄, (r ^ 2) • m ∈ N → r • m ∈ N := by
  refine ⟨fun h r m hrm ↦ mem_colon_singleton.mp
    (h m ⟨2, mem_colon_singleton.mpr hrm⟩), fun h m ↦ ?_⟩
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  exact fun _ hr ↦ mem_colon_singleton.mpr (h (mem_colon_singleton.mp hr))

/-- Every proper colon-semiprime submodule $N \neq \top$ satisfies `Submodule.IsSemiprime`. -/
theorem IsColonSemiprime.isSemiprime {N : Submodule R M}
    (hN : IsColonSemiprime N) (hne : N ≠ ⊤) : N.IsSemiprime :=
  ⟨hne, forall_isRadical_colon_singleton_iff.mp hN.isRadical_colon_singleton⟩

/-- In a colon-semiprime $R$-module $M$, $(0 :_R \{m\})$ is radical for every $m \in M$. -/
theorem IsColonSemiprimeModule.isRadical_colon_singleton (hM : IsColonSemiprimeModule R M)
    (m : M) : ((⊥ : Submodule R M).colon {m}).IsRadical :=
  (isColonSemiprime_bot_iff.mpr hM).isRadical_colon_singleton m

/-- Over a Dedekind domain $R$, an $R$-module $M$ in which every $(0 :_R \{m\})$ is radical is
colon-semiprime. -/
theorem isColonSemiprimeModule_of_isDedekindDomain [IsDedekindDomain R]
    (h : ∀ m : M, ((⊥ : Submodule R M).colon {m}).IsRadical) :
    IsColonSemiprimeModule R M := by
  rw [isColonSemiprimeModule_iff]
  intro q hq_mem
  by_contra hq
  let I : Ideal R := (⊥ : Submodule R M).colon {q}
  have hI_bot : I ≠ ⊥ := fun hbot ↦
    hq ((mem_bot R).mp (by simpa only [I, hbot, bot_smul] using hq_mem))
  have hI_top : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ I := htop ▸ mem_top
    rw [mem_colon_singleton, mem_bot, one_smul] at h1
    exact hq h1
  obtain ⟨p, hp_max, hIp⟩ := Ideal.exists_le_maximal I hI_top
  have _ : p.IsPrime := hp_max.isPrime
  have hp_bot : p ≠ ⊥ := fun hp0 ↦ hI_bot (le_bot_iff.mp (hp0 ▸ hIp))
  let Rₚ := Localization.AtPrime p
  have _ : IsDiscreteValuationRing Rₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp_bot Rₚ
  let J : Ideal Rₚ := I.map (algebraMap R Rₚ)
  obtain ⟨π, hJ⟩ := (IsPrincipalIdealRing.principal J).principal
  have hπJ : π ∈ I.map (algebraMap R Rₚ) := by
    change π ∈ J; rw [hJ]; exact Ideal.mem_span_singleton_self π
  rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl Rₚ] at hπJ
  obtain ⟨⟨c, w⟩, hπ⟩ := hπJ
  have hcq : (c : R) • q = 0 := (mem_bot R).mp (mem_colon_singleton.mp c.2)
  have hdiv : ∀ z ∈ I • (⊤ : Submodule R M),
      ∃ (s : p.primeCompl) (y : M), ((w : R) * (s : R)) • z = (c : R) • y := by
    intro z hz
    refine smul_induction_on hz (fun a ha y₀ _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
    · have haJ : algebraMap R Rₚ a ∈ J := Ideal.mem_map_of_mem _ ha
      rw [hJ] at haJ
      obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton'.mp haJ
      obtain ⟨⟨d, v⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r₀
      have heq_loc :
          algebraMap R Rₚ (a * ((v : R) * (w : R))) = algebraMap R Rₚ (d * (c : R)) := by
        simp only [map_mul]
        calc
          algebraMap R Rₚ a * (algebraMap R Rₚ v * algebraMap R Rₚ w)
            = (IsLocalization.mk' Rₚ d v * π) * (algebraMap R Rₚ v * algebraMap R Rₚ w) := by
                rw [hr₀]
          _ = (algebraMap R Rₚ v * IsLocalization.mk' Rₚ d v) *
                (π * algebraMap R Rₚ w) := by ring
          _ = algebraMap R Rₚ d * algebraMap R Rₚ c := by
                rw [IsLocalization.mk'_spec' Rₚ d v, hπ]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.primeCompl Rₚ).mp heq_loc
      refine ⟨t * v, ((t : R) * d) • y₀, ?_⟩
      calc
        ((w : R) * ((t * v : p.primeCompl) : R)) • (a • y₀)
          = ((t : R) * (a * ((v : R) * (w : R)))) • y₀ := by
              rw [Submonoid.coe_mul, ← mul_smul]; ring_nf
        _ = ((t : R) * (d * (c : R))) • y₀ := by rw [ht]
        _ = (c : R) • (((t : R) * d) • y₀) := by rw [← mul_smul]; ring_nf
    · obtain ⟨s₁, y₁, hy₁⟩ := hz₁
      obtain ⟨s₂, y₂, hy₂⟩ := hz₂
      refine ⟨s₁ * s₂, (s₂ : R) • y₁ + (s₁ : R) • y₂, ?_⟩
      calc
        ((w : R) * ((s₁ * s₂ : p.primeCompl) : R)) • (z₁ + z₂)
          = (s₂ : R) • (((w : R) * (s₁ : R)) • z₁) +
              (s₁ : R) • (((w : R) * (s₂ : R)) • z₂) := by
              rw [Submonoid.coe_mul, smul_add, ← mul_smul, ← mul_smul]; ring_nf
        _ = (c : R) • ((s₂ : R) • y₁ + (s₁ : R) • y₂) := by
              rw [hy₁, hy₂, smul_add, smul_comm (s₂ : R) (c : R), smul_comm (s₁ : R) (c : R)]
  obtain ⟨s, y, hsy⟩ := hdiv q hq_mem
  have hc2y : ((c : R) ^ 2) • y = 0 := by
    rw [sq, mul_smul, ← hsy, smul_comm (c : R), hcq, smul_zero]
  have hcy : (c : R) • y = 0 := forall_isRadical_colon_singleton_iff.mp h hc2y
  have hwsI : (w : R) * (s : R) ∈ I := by
    rw [mem_colon_singleton, mem_bot]; exact hsy.trans hcy
  exact (w * s).2 (hIp hwsI)

/-- Over a Dedekind domain $R$, $M$ is colon-semiprime iff every $(0 :_R \{m\})$ is radical. -/
theorem isColonSemiprimeModule_iff_forall_isRadical_of_isDedekindDomain [IsDedekindDomain R] :
    IsColonSemiprimeModule R M ↔ ∀ m : M, ((⊥ : Submodule R M).colon {m}).IsRadical :=
  ⟨IsColonSemiprimeModule.isRadical_colon_singleton, isColonSemiprimeModule_of_isDedekindDomain⟩

/-- Over a Dedekind domain $R$, if every $(N :_R \{m\})$ is radical, then $N$ is colon-semiprime.
-/
theorem isColonSemiprime_of_isDedekindDomain [IsDedekindDomain R]
    {N : Submodule R M} (h : ∀ m : M, (N.colon {m}).IsRadical) : IsColonSemiprime N := by
  rw [isColonSemiprime_iff_quotient]
  refine isColonSemiprimeModule_of_isDedekindDomain fun q ↦ ?_
  obtain ⟨m, rfl⟩ := mkQ_surjective N q
  rw [← colon_singleton_eq_bot_colon_quotient]
  exact h m

/-- Over a Dedekind domain $R$, $N \le M$ is colon-semiprime iff every $(N :_R \{m\})$ is radical.
-/
theorem isColonSemiprime_iff_forall_isRadical_of_isDedekindDomain
    [IsDedekindDomain R] {N : Submodule R M} :
    IsColonSemiprime N ↔ ∀ m : M, (N.colon {m}).IsRadical :=
  ⟨IsColonSemiprime.isRadical_colon_singleton, isColonSemiprime_of_isDedekindDomain⟩

end DaunsAndDedekind

section AbelianGroupCriterion

/-- In $\mathbb{Z}$, the principal ideal $n\mathbb{Z}$ is radical if and only if $n = 0$, $n = 1$,
$n = -1$, or $n$ is squarefree. -/
theorem isRadical_span_singleton_int_iff (n : ℤ) :
    (Ideal.span ({n} : Set ℤ)).IsRadical ↔ n = 0 ∨ n = 1 ∨ n = -1 ∨ Squarefree n := by
  refine ⟨fun hrad ↦ ?_, fun h ↦ ?_⟩
  · by_cases hn0 : n = 0
    · exact Or.inl hn0
    · right; right; right
      intro d ⟨c, hc⟩
      have hsq_mem : (d * c) ^ 2 ∈ Ideal.span ({n} : Set ℤ) :=
        Ideal.mem_span_singleton.mpr ⟨c, by rw [hc]; ring⟩
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hrad ⟨2, hsq_mem⟩)
      have hdc_ne : d * c ≠ 0 := fun h0 ↦ hn0 (by rw [hc, mul_assoc, h0, mul_zero])
      have hmul : 1 * (d * c) = (d * k) * (d * c) := by
        calc
          1 * (d * c) = d * c := one_mul _
          _ = n * k := hk
          _ = (d * k) * (d * c) := by rw [hc]; ring
      exact isUnit_iff_dvd_one.mpr ⟨k, mul_right_cancel₀ hdc_ne hmul⟩
  · rcases h with rfl | rfl | rfl | hsq
    · rw [Set.singleton_zero, Ideal.span_zero]
      exact Ideal.radical_eq_iff.mp Ideal.radical_bot_of_isReduced
    · rw [Ideal.span_singleton_one]
      exact fun _ _ ↦ Submodule.mem_top
    · rw [Ideal.span_singleton_eq_top.mpr isUnit_neg_one]
      exact fun _ _ ↦ Submodule.mem_top
    · rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
      intro r hr
      rw [Ideal.mem_span_singleton] at hr ⊢
      exact (hsq.dvd_pow_iff_dvd two_ne_zero).mp hr

/-- An abelian group $M$ is a colon-semiprime $\mathbb{Z}$-module iff every torsion element
(`IsOfFinAddOrder m`) has squarefree additive order (`Squarefree (addOrderOf m)`). -/
theorem isColonSemiprimeModule_int_iff {M : Type*} [AddCommGroup M] :
    IsColonSemiprimeModule ℤ M ↔ ∀ m : M, IsOfFinAddOrder m → Squarefree (addOrderOf m) := by
  rw [isColonSemiprimeModule_iff_forall_isRadical_of_isDedekindDomain,
    forall_isRadical_colon_singleton_iff]
  simp only [mem_bot]
  refine ⟨fun h m hm d hd ↦ ?_, fun h r m hrm ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hd
    have hdc_ne : d * c ≠ 0 := fun h0 ↦ hm.addOrderOf_pos.ne' (by rw [hc, mul_assoc, h0, mul_zero])
    have hsq0 : ((d : ℤ) ^ 2) • (c • m) = 0 := by
      rw [← natCast_zsmul, ← mul_smul, ← Nat.cast_pow, ← Nat.cast_mul, sq, ← hc,
        natCast_zsmul, addOrderOf_nsmul_eq_zero]
    have hd0 : (d * c) • m = 0 := by
      have hz : (d : ℤ) • (c • m) = 0 := h hsq0
      rwa [← natCast_zsmul, ← mul_smul, ← Nat.cast_mul, natCast_zsmul] at hz
    have hdvd : d * (d * c) ∣ 1 * (d * c) := by
      rw [one_mul, ← mul_assoc, ← hc]; exact addOrderOf_dvd_of_nsmul_eq_zero hd0
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_right hdc_ne).mp hdvd)
  · rcases eq_or_ne r 0 with rfl | hr0
    · exact zero_smul ℤ m
    · let k : ℕ := r.natAbs
      have hk_pos : 0 < k := Int.natAbs_pos.mpr hr0
      have hk2 : (k ^ 2) • m = 0 := by rwa [← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq]
      have hm_fin : IsOfFinAddOrder m :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k ^ 2, pow_pos hk_pos 2, hk2⟩
      have hdvd : addOrderOf m ∣ k :=
        ((h m hm_fin).dvd_pow_iff_dvd two_ne_zero).mp (addOrderOf_dvd_of_nsmul_eq_zero hk2)
      have hkm : (k : ℤ) • m = 0 := by
        rw [natCast_zsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
      rcases Int.natAbs_eq r with hr | hr
      · rwa [hr]
      · rw [hr, neg_smul, hkm, neg_zero]

/-- The finite cyclic group $\mathbb{Z} / 6\mathbb{Z}$ is a colon-semiprime $\mathbb{Z}$-module. -/
theorem isColonSemiprimeModule_zmod_six : IsColonSemiprimeModule ℤ (ZMod 6) := by
  rw [isColonSemiprimeModule_int_iff]; intro m _
  have h6m : (6 : ℕ) • m = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hrel : IsRelPrime (2 : ℕ) 3 := fun c ⟨u, hu⟩ ⟨v, hv⟩ ↦
    isUnit_iff_dvd_one.mpr ⟨v - u, by rw [Nat.mul_sub, ← hv, ← hu]; rfl⟩
  have hsq6 : Squarefree (6 : ℕ) :=
    squarefree_mul_iff.mpr ⟨hrel, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  exact hsq6.squarefree_of_dvd (addOrderOf_dvd_of_nsmul_eq_zero h6m)

/-- The mixed abelian group $\mathbb{Z} \times \mathbb{Z} / 2\mathbb{Z}$ is a colon-semiprime
$\mathbb{Z}$-module. -/
theorem isColonSemiprimeModule_int_prod_zmod_two :
    IsColonSemiprimeModule ℤ (ℤ × ZMod 2) := by
  refine IsColonSemiprimeModule.prod
    (isColonSemiprime_bot_iff.mp
      (isColonSemiprime_of_isPrime (isPrime_bot_of_isTorsionFree (R := ℤ) (M := ℤ)))) ?_
  rw [isColonSemiprimeModule_int_iff]; intro m _
  have h2m : (2 : ℕ) • m = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact Nat.prime_two.squarefree.squarefree_of_dvd (addOrderOf_dvd_of_nsmul_eq_zero h2m)

/-- For every prime $p$ and $k \ge 2$, $\mathbb{Z} / p^k \mathbb{Z}$ is not colon-semiprime over
$\mathbb{Z}$. -/
theorem not_isColonSemiprimeModule_zmod_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) :
    ¬ IsColonSemiprimeModule ℤ (ZMod (p ^ k)) := by
  rw [isColonSemiprimeModule_int_iff]; intro h
  have h0 : (p ^ k) • (1 : ZMod (p ^ k)) = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hfin : IsOfFinAddOrder (1 : ZMod (p ^ k)) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp.pos k, h0⟩
  have hsq : Squarefree (addOrderOf (1 : ZMod (p ^ k))) := h 1 hfin
  rw [ZMod.addOrderOf_one (p ^ k)] at hsq
  exact hp.not_isUnit (hsq p (sq p ▸ pow_dvd_pow p hk))

end AbelianGroupCriterion

/-! ### 2. The `p`-prime component `K(N, p)` -/

section PrimeComponent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For $N \le M$ and a prime ideal $\mathfrak{p}$ of $R$, the $\mathfrak{p}$-prime component is
$K(N, \mathfrak{p}) = \{m \in M : \exists s \notin \mathfrak{p},\, s \cdot m \in N \sqcup
\mathfrak{p} \cdot \top\}$. -/
def primeComponent (N : Submodule R M) (p : Ideal R) [p.IsPrime] : Submodule R M where
  carrier := {m : M | ∃ s ∉ p, s • m ∈ N ⊔ p • (⊤ : Submodule R M)}
  zero_mem' := ⟨1, fun h1 ↦ Ideal.IsPrime.ne_top ‹_› (p.eq_top_of_isUnit_mem h1 isUnit_one),
    by simp⟩
  add_mem' {m₁ m₂} := by
    rintro ⟨s₁, hs₁, hm₁⟩ ⟨s₂, hs₂, hm₂⟩
    refine ⟨s₁ * s₂, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have heq : (s₁ * s₂) • (m₁ + m₂) = s₂ • (s₁ • m₁) + s₁ • (s₂ • m₂) := by
      simp only [smul_add, mul_smul, smul_comm s₁ s₂]
    exact heq ▸ (N ⊔ p • (⊤ : Submodule R M)).add_mem
      ((N ⊔ p • (⊤ : Submodule R M)).smul_mem s₂ hm₁)
      ((N ⊔ p • (⊤ : Submodule R M)).smul_mem s₁ hm₂)
  smul_mem' r {m} := fun ⟨s, hs, hm⟩ ↦
    ⟨s, hs, smul_comm s r m ▸ (N ⊔ p • (⊤ : Submodule R M)).smul_mem r hm⟩

/-- Explicit carrier formula for `primeComponent`. -/
theorem primeComponent_def (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    (primeComponent N p : Set M) =
      {m : M | ∃ s ∉ p, s • m ∈ N ⊔ p • (⊤ : Submodule R M)} := by
  rfl

/-- Membership characterization for `primeComponent`. -/
@[simp, grind =]
theorem mem_primeComponent_iff {N : Submodule R M} {p : Ideal R} [p.IsPrime] {m : M} :
    m ∈ primeComponent N p ↔ ∃ s ∉ p, s • m ∈ N ⊔ p • (⊤ : Submodule R M) := by
  rfl

/-- The submodule $N \sqcup \mathfrak{p} \cdot \top$ is contained in `primeComponent N p`. -/
theorem sup_smul_top_le_primeComponent (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    N ⊔ p • (⊤ : Submodule R M) ≤ primeComponent N p :=
  fun _ hm ↦ ⟨1, fun h1 ↦ Ideal.IsPrime.ne_top ‹_› (p.eq_top_of_isUnit_mem h1 isUnit_one),
    by simpa only [one_smul] using hm⟩

/-- Every submodule $N$ is contained in `primeComponent N p`. -/
theorem le_primeComponent (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    N ≤ primeComponent N p :=
  le_sup_left.trans (sup_smul_top_le_primeComponent N p)

/-- The submodule $\mathfrak{p} \cdot \top$ is contained in `primeComponent N p`. -/
theorem smul_top_le_primeComponent (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    p • (⊤ : Submodule R M) ≤ primeComponent N p :=
  le_sup_right.trans (sup_smul_top_le_primeComponent N p)

/-- Quotient compatibility: $m \in K(N, \mathfrak{p})$ iff $\bar{m} \in K(0, \mathfrak{p})$ in
$M / N$. -/
theorem mem_primeComponent_iff_mkQ {N : Submodule R M} {p : Ideal R} [p.IsPrime] {m : M} :
    m ∈ primeComponent N p ↔ N.mkQ m ∈ primeComponent (⊥ : Submodule R (M ⧸ N)) p := by
  have htop : (⊤ : Submodule R (M ⧸ N)) = (⊤ : Submodule R M).map N.mkQ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (mkQ_surjective N)]
  have hcomap : (p • (⊤ : Submodule R (M ⧸ N))).comap N.mkQ = N ⊔ p • (⊤ : Submodule R M) := by
    rw [htop, ← map_smul'', comap_map_mkQ]
  simp only [mem_primeComponent_iff, bot_sup_eq]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [← hcomap, mem_comap, map_smul]

private lemma mem_primeComponent_of_smul_mem {N : Submodule R M} {p : Ideal R} [p.IsPrime]
    {r : R} {m : M} (hr : r ∉ p) (hrm : r • m ∈ primeComponent N p) :
    m ∈ primeComponent N p := by
  obtain ⟨s, hs, hsrm⟩ := hrm
  exact ⟨s * r, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hs hr, by rwa [mul_smul]⟩

/-- Either $K(N, \mathfrak{p}) = \top$ or $K(N, \mathfrak{p})$ is a prime submodule with
$(K(N, \mathfrak{p}) :_R M) = \mathfrak{p}$. -/
theorem primeComponent_eq_top_or_isPrime (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    primeComponent N p = ⊤ ∨
      ((primeComponent N p).IsPrime ∧ (primeComponent N p).colon Set.univ = p) := by
  by_cases htop : primeComponent N p = ⊤
  · exact Or.inl htop
  · right
    have hcol : (primeComponent N p).colon Set.univ = p := by
      refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ mem_colon_univ_iff.mpr fun _ ↦
        smul_top_le_primeComponent N p (smul_mem_smul hr mem_top))
      by_contra hrp
      exact htop (eq_top_iff'.mpr fun x ↦
        mem_primeComponent_of_smul_mem hrp (mem_colon_univ_iff.mp hr x))
    refine ⟨⟨htop, fun {r x} hrx ↦ ?_⟩, hcol⟩
    by_cases hrp : r ∈ p
    · exact Or.inr (hcol.symm ▸ hrp)
    · exact Or.inl (mem_primeComponent_of_smul_mem hrp hrx)

/-- Whenever `primeComponent N p ≠ ⊤`, `primeComponent N p` is a prime submodule of $M$. -/
theorem isPrime_primeComponent_of_ne_top {N : Submodule R M} {p : Ideal R} [p.IsPrime]
    (hne : primeComponent N p ≠ ⊤) : (primeComponent N p).IsPrime :=
  ((primeComponent_eq_top_or_isPrime N p).resolve_left hne).1

/-- Whenever `primeComponent N p ≠ ⊤`, its full-module colon ideal equals $\mathfrak{p}$. -/
theorem colon_univ_primeComponent_of_ne_top {N : Submodule R M} {p : Ideal R} [p.IsPrime]
    (hne : primeComponent N p ≠ ⊤) : (primeComponent N p).colon Set.univ = p :=
  ((primeComponent_eq_top_or_isPrime N p).resolve_left hne).2

/-- Every prime submodule $P \ge N$ with $(P :_R M) = \mathfrak{p}$ contains
`primeComponent N p`. -/
theorem primeComponent_le_of_isPrime {N P : Submodule R M} {p : Ideal R} [p.IsPrime]
    (hNP : N ≤ P) (hP : P.IsPrime) (hcol : P.colon Set.univ = p) :
    primeComponent N p ≤ P := by
  rintro m ⟨s, hs, hsm⟩
  have hsup : N ⊔ p • (⊤ : Submodule R M) ≤ P :=
    sup_le hNP (smul_le.mpr fun r hr x _ ↦ mem_colon_univ_iff.mp (hcol ▸ hr) x)
  exact hP.mem_of_smul_mem (hsup hsm) (hcol ▸ hs)

/-- `primeComponent N p` is the intersection of all prime submodules $P \ge N$ with
$(P :_R M) = \mathfrak{p}$. -/
theorem primeComponent_eq_sInf (N : Submodule R M) (p : Ideal R) [p.IsPrime] :
    primeComponent N p = sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime ∧ P.colon Set.univ = p} := by
  refine le_antisymm (le_sInf fun P ⟨hNP, hP, hcol⟩ ↦ primeComponent_le_of_isPrime hNP hP hcol) ?_
  rcases primeComponent_eq_top_or_isPrime N p with htop | ⟨hPrime, hcol⟩
  · exact htop.symm ▸ le_top
  · exact sInf_le ⟨le_primeComponent N p, hPrime, hcol⟩

/-- `primeComponent N p = ⊤` iff there exists no prime submodule $P \ge N$ with
$(P :_R M) = \mathfrak{p}$. -/
theorem primeComponent_eq_top_iff_not_exists_isPrime {N : Submodule R M} {p : Ideal R}
    [p.IsPrime] :
    primeComponent N p = ⊤ ↔ ¬ ∃ P : Submodule R M, N ≤ P ∧ P.IsPrime ∧ P.colon Set.univ = p := by
  refine ⟨fun htop ⟨P, hNP, hP, hcol⟩ ↦ ?_, fun hno ↦ ?_⟩
  · exact hP.ne_top (top_unique (htop ▸ primeComponent_le_of_isPrime hNP hP hcol))
  · rcases primeComponent_eq_top_or_isPrime N p with htop | ⟨hPrime, hcol⟩
    · exact htop
    · exact absurd ⟨primeComponent N p, le_primeComponent N p, hPrime, hcol⟩ hno

end PrimeComponent

/-! ### 3. Minimal primes over radical and real ideals and sharpness on `k[X]` -/

section MinimalPrimes

variable {R : Type*} [CommRing R]

/-- If $I$ is a radical ideal and $\mathfrak{p}$ is a minimal prime over $I$, then for every
$a \in \mathfrak{p}$ there exists $t \notin \mathfrak{p}$ with $t a \in I$. -/
theorem ideal_isRadical_exists_mul_mem_of_mem_minimalPrimes {I p : Ideal R}
    (hI : I.IsRadical) (hp : p ∈ I.minimalPrimes) {a : R} (ha : a ∈ p) :
    ∃ t ∉ p, t * a ∈ I := by
  have _ : p.IsPrime := hp.isPrime
  let A := Localization.AtPrime p
  have hrad : algebraMap R A a ∈ (I.map (algebraMap R A)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A p I hp]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨n, hn⟩ := hrad
  rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl A] at hn
  obtain ⟨⟨i, s⟩, hn⟩ := hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists p.primeCompl] at hn
  obtain ⟨c, hc⟩ := hn
  dsimp only at hc
  let t : R := (c : R) * (s : R)
  have ht_notMem : t ∉ p := (c * s).2
  have hta_pow : (t * a) ^ (n + 1) ∈ I := by
    have hrew : (t * a) ^ (n + 1) = ((c : R) ^ (n + 1) * (s : R) ^ n * a) * (i : R) := by
      dsimp only [t]; linear_combination ((c : R) ^ n * (s : R) ^ n * a) * hc
    exact hrew ▸ I.mul_mem_left _ i.2
  exact ⟨t, ht_notMem, hI ⟨n + 1, hta_pow⟩⟩

/-- Every minimal prime over a real ideal $I$ of a commutative ring $R$ is itself a real ideal. -/
theorem ideal_isReal_of_mem_minimalPrimes {I p : Ideal R} (hI : I.IsReal)
    (hp : p ∈ I.minimalPrimes) : p.IsReal := by
  have _ : p.IsPrime := hp.isPrime
  intro a s hs has
  obtain ⟨t, ht, hmem⟩ := ideal_isRadical_exists_mul_mem_of_mem_minimalPrimes hI.isRadical hp has
  have hsq : (t * a) ^ 2 + t ^ 2 * s ∈ I :=
    (show (t * a) ^ 2 + t ^ 2 * s = t * (t * (a ^ 2 + s)) by ring) ▸ I.mul_mem_left t hmem
  exact (hp.isPrime.mem_or_mem (hp.le (hI ((IsSquare.sq t).isSumSq.mul hs) hsq))).resolve_left ht

end MinimalPrimes

section Sharpness

variable (k : Type*) [Field k]

/-- In $k[X]$ over a field $k$, the ideal $(X^2)$ is not radical. -/
theorem polynomial_not_isRadical_span_X_sq :
    ¬ (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))).IsRadical := by
  intro hrad
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (hrad ⟨2, Ideal.mem_span_singleton_self (Polynomial.X ^ 2)⟩)
  have h1 : Polynomial.X * (Polynomial.X * q) = Polynomial.X * 1 := by linear_combination -hq
  exact Polynomial.not_isUnit_X
    (IsUnit.of_mul_eq_one q (mul_left_cancel₀ Polynomial.X_ne_zero h1))

/-- In $k[X]$ over a field $k$, $(X)$ is a minimal prime over $(X^2)$. -/
theorem polynomial_span_X_mem_minimalPrimes_span_X_sq :
    Ideal.span ({Polynomial.X} : Set (Polynomial k)) ∈
      (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))).minimalPrimes := by
  have hprime : (Ideal.span ({Polynomial.X} : Set (Polynomial k))).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  refine ⟨⟨hprime, Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ two_ne_zero)⟩,
    fun q ⟨hq_prime, hq_le⟩ _ ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)⟩
  exact hq_prime.mem_of_pow_mem 2 (hq_le (Ideal.mem_span_singleton_self _))

/-- Sharpness of the radical hypothesis: in $k[X]$ over a field $k$, $(X)$ is a minimal prime over
$I = (X^2)$ and $X \in (X)$, yet no $t \notin (X)$ satisfies $t X \in (X^2)$. -/
theorem polynomial_not_exists_mul_X_mem_span_X_sq :
    ¬ ∃ t : Polynomial k,
      t ∉ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ∧
        t * Polynomial.X ∈ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k)) := by
  rintro ⟨t, ht_not, ht_mem⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ht_mem
  have hmul : t * Polynomial.X = (Polynomial.X * q) * Polynomial.X := by linear_combination hq
  exact ht_not (Ideal.mem_span_singleton.mpr ⟨q, mul_right_cancel₀ Polynomial.X_ne_zero hmul⟩)

/-- In $k[X]$ over a field $k$, the zero ideal $\bot$ is radical. -/
theorem polynomial_isRadical_bot : (⊥ : Ideal (Polynomial k)).IsRadical :=
  Ideal.radical_eq_iff.mp Ideal.radical_bot_of_isReduced

/-- In $k[X]$ over a field $k$, $(X)$ is not a minimal prime over $\bot$. -/
theorem polynomial_span_X_notMem_minimalPrimes_bot :
    Ideal.span ({Polynomial.X} : Set (Polynomial k)) ∉
      (⊥ : Ideal (Polynomial k)).minimalPrimes := by
  intro hmem
  have hbot : Ideal.span ({Polynomial.X} : Set (Polynomial k)) = ⊥ :=
    Set.mem_singleton_iff.mp (IsDomain.minimalPrimes_eq_singleton_bot (Polynomial k) ▸ hmem)
  exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hbot)

/-- Sharpness of the minimality hypothesis: in $k[X]$ over a field $k$, $\bot$ is radical and $(X)$
is prime over $\bot$, yet no $t \notin (X)$ satisfies $t X \in \bot$. -/
theorem polynomial_not_exists_mul_X_mem_bot :
    ¬ ∃ t : Polynomial k,
      t ∉ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ∧
        t * Polynomial.X ∈ (⊥ : Ideal (Polynomial k)) := by
  rintro ⟨t, ht_not, ht_mem⟩
  have ht0 : t = 0 :=
    (mul_eq_zero.mp (Ideal.mem_bot.mp ht_mem)).resolve_right Polynomial.X_ne_zero
  exact ht_not (ht0 ▸ zero_mem _)

end Sharpness

/-! ### 4. Key separation lemma and prime decomposition of colon-semiprime submodules -/

section KeyLemma

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-- **Key separation lemma**: if $Q$ is a colon-semiprime $R$-module and $\mathfrak{p}$ is any
minimal prime over $(0 :_R \{q\})$ for $q \in Q$ (forcing $q \neq 0$), then
$s \cdot q \notin \mathfrak{p} Q$ for every $s \notin \mathfrak{p}$. -/
theorem IsColonSemiprimeModule.smul_notMem_smul_top_of_mem_minimalPrimes
    (hQ : IsColonSemiprimeModule R Q) {q : Q} {p : Ideal R}
    (hp : p ∈ ((⊥ : Submodule R Q).colon {q}).minimalPrimes) {s : R} (hs : s ∉ p) :
    s • q ∉ p • (⊤ : Submodule R Q) := by
  have _ : p.IsPrime := hp.isPrime
  let I : Ideal R := (⊥ : Submodule R Q).colon {q}
  have hI_rad : I.IsRadical := hQ.isRadical_colon_singleton q
  intro hsq
  have hmul : ∀ x ∈ p • (⊤ : Submodule R Q), ∃ t ∉ p, t • x ∈ I • (⊤ : Submodule R Q) := by
    intro x hx
    refine smul_induction_on hx (fun a ha y _ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
    · obtain ⟨t, ht, hta⟩ := ideal_isRadical_exists_mul_mem_of_mem_minimalPrimes hI_rad hp ha
      exact ⟨t, ht, mul_smul t a y ▸ smul_mem_smul hta mem_top⟩
    · obtain ⟨t₁, ht₁, hx₁'⟩ := hx₁
      obtain ⟨t₂, ht₂, hx₂'⟩ := hx₂
      refine ⟨t₁ * t₂, fun h ↦ (hp.isPrime.mem_or_mem h).elim ht₁ ht₂, ?_⟩
      have heq : (t₁ * t₂) • (x₁ + x₂) = t₂ • (t₁ • x₁) + t₁ • (t₂ • x₂) := by
        simp only [smul_add, mul_smul, smul_comm t₁ t₂]
      exact heq ▸ (I • (⊤ : Submodule R Q)).add_mem
        ((I • (⊤ : Submodule R Q)).smul_mem t₂ hx₁')
        ((I • (⊤ : Submodule R Q)).smul_mem t₁ hx₂')
  obtain ⟨t, ht, htsq⟩ := hmul (s • q) hsq
  let u : R := t * s
  have hu_notMem : u ∉ p := fun h ↦ (hp.isPrime.mem_or_mem h).elim ht hs
  have huq_mem : u • q ∈ I • (⊤ : Submodule R Q) := by rwa [mul_smul]
  have hI_le : I ≤ (⊥ : Submodule R Q).colon {u • q} := by
    intro r hr
    rw [mem_colon_singleton, mem_bot] at hr ⊢
    rw [smul_comm r u q, hr, smul_zero]
  have huq0 : u • q = 0 :=
    hQ.eq_zero_of_mem_colon_singleton_smul_top (smul_mono_left hI_le huq_mem)
  exact hu_notMem (hp.le (by rw [mem_colon_singleton, mem_bot]; exact huq0))

/-- Equivalent prime-component form of the key separation lemma: if $Q$ is colon-semiprime and
$\mathfrak{p}$ is a minimal prime over $(0 :_R \{q\})$, then $q \notin K(0, \mathfrak{p})$. -/
theorem IsColonSemiprimeModule.notMem_bot_primeComponent_of_mem_minimalPrimes
    (hQ : IsColonSemiprimeModule R Q) {q : Q} {p : Ideal R} [p.IsPrime]
    (hp : p ∈ ((⊥ : Submodule R Q).colon {q}).minimalPrimes) :
    q ∉ primeComponent (⊥ : Submodule R Q) p := by
  rintro ⟨s, hs, hsq⟩
  rw [bot_sup_eq] at hsq
  exact hQ.smul_notMem_smul_top_of_mem_minimalPrimes hp hs hsq

/-- For every nonzero $q \neq 0$ in a colon-semiprime $R$-module $Q$, there exists a minimal prime
$\mathfrak{p} \in \mathrm{Spec}(R)$ over $(0 :_R \{q\})$ with $q \notin K(0, \mathfrak{p})$. -/
theorem IsColonSemiprimeModule.exists_mem_minimalPrimes_notMem_bot_primeComponent
    (hQ : IsColonSemiprimeModule R Q) {q : Q} (hq : q ≠ 0) :
    ∃ p : PrimeSpectrum R,
      p.asIdeal ∈ ((⊥ : Submodule R Q).colon {q}).minimalPrimes ∧
        q ∉ primeComponent (⊥ : Submodule R Q) p.asIdeal := by
  have hcol_ne_top : (⊥ : Submodule R Q).colon {q} ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ (⊥ : Submodule R Q).colon {q} := htop ▸ mem_top
    rw [mem_colon_singleton, mem_bot, one_smul] at h1
    exact hq h1
  obtain ⟨p₀, hp₀⟩ := Ideal.nonempty_minimalPrimes hcol_ne_top
  have _ : p₀.IsPrime := hp₀.isPrime
  exact ⟨⟨p₀, hp₀.isPrime⟩, hp₀, hQ.notMem_bot_primeComponent_of_mem_minimalPrimes hp₀⟩

end KeyLemma

section DecompositionTheorem

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Minimal-prime refinement of the prime-component decomposition: every colon-semiprime submodule
$N \le M$ is the intersection of $K(N, \mathfrak{p})$ over minimal primes $\mathfrak{p}$ above
$(N :_R \{m\})$ for $m \notin N$. -/
theorem eq_sInf_minimalPrimes_primeComponent_of_isColonSemiprime
    {N : Submodule R M} (hN : IsColonSemiprime N) :
    N = sInf {K : Submodule R M |
      ∃ m ∉ N, ∃ p : PrimeSpectrum R,
        p.asIdeal ∈ (N.colon {m}).minimalPrimes ∧ primeComponent N p.asIdeal = K} := by
  refine le_antisymm (le_sInf fun K ⟨_, _, p, _, hK⟩ ↦ hK ▸ le_primeComponent N p.asIdeal)
    (fun m hm ↦ ?_)
  by_contra hmN
  have hQ : IsColonSemiprimeModule R (M ⧸ N) := isColonSemiprime_iff_quotient.mp hN
  have hq0 : N.mkQ m ≠ 0 := fun h0 ↦ hmN (N.ker_mkQ ▸ LinearMap.mem_ker.mpr h0)
  obtain ⟨p, hp_quot, hq_notMem⟩ :=
    hQ.exists_mem_minimalPrimes_notMem_bot_primeComponent hq0
  rw [← colon_singleton_eq_bot_colon_quotient] at hp_quot
  rw [← mem_primeComponent_iff_mkQ] at hq_notMem
  exact hq_notMem (mem_sInf.mp hm (primeComponent N p.asIdeal) ⟨m, hmN, p, hp_quot, rfl⟩)

/-- **Prime Decomposition Theorem for Colon-Semiprime Submodules**: for any submodule $N$ of an
arbitrary $R$-module $M$ over a commutative ring $R$, the following are equivalent:
1. $N$ is colon-semiprime (`IsColonSemiprime N`);
2. $N = \bigcap_{\mathfrak{p} \in \mathrm{Spec}(R)} K(N, \mathfrak{p})$;
3. $N$ is an intersection of prime submodules of $M$. -/
theorem isColonSemiprime_tfae (N : Submodule R M) :
    List.TFAE
      [IsColonSemiprime N,
       N = ⨅ p : PrimeSpectrum R, primeComponent N p.asIdeal,
       ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ sInf S = N] := by
  tfae_have 1 → 2 := fun hN ↦ by
    refine le_antisymm (le_iInf fun p ↦ le_primeComponent N p.asIdeal) ?_
    calc
      (⨅ p : PrimeSpectrum R, primeComponent N p.asIdeal)
        ≤ sInf {K : Submodule R M |
            ∃ m ∉ N, ∃ p : PrimeSpectrum R,
              p.asIdeal ∈ (N.colon {m}).minimalPrimes ∧ primeComponent N p.asIdeal = K} :=
          le_sInf fun K ⟨_, _, p, _, hK⟩ ↦ hK ▸ iInf_le _ p
      _ = N := (eq_sInf_minimalPrimes_primeComponent_of_isColonSemiprime hN).symm
  tfae_have 2 → 3 := fun hN ↦ by
    let S : Set (Submodule R M) :=
      {P | ∃ p : PrimeSpectrum R, primeComponent N p.asIdeal ≠ ⊤ ∧ primeComponent N p.asIdeal = P}
    refine ⟨S, fun P ⟨_, hne, hP⟩ ↦ hP ▸ isPrime_primeComponent_of_ne_top hne, Eq.trans ?_ hN.symm⟩
    refine le_antisymm (le_iInf fun p ↦ ?_) (le_sInf fun P ⟨p, _, hP⟩ ↦ hP ▸ iInf_le _ p)
    by_cases htop : primeComponent N p.asIdeal = ⊤
    · exact htop.symm ▸ le_top
    · exact sInf_le ⟨p, htop, rfl⟩
  tfae_have 3 → 1 := fun ⟨S, hS, hInf⟩ ↦
    hInf ▸ isColonSemiprime_sInf fun P hP ↦ isColonSemiprime_of_isPrime (hS P hP)
  tfae_finish

/-- A submodule $N \le M$ is colon-semiprime iff
$N = \bigcap_{\mathfrak{p} \in \mathrm{Spec}(R)} K(N, \mathfrak{p})$. -/
theorem isColonSemiprime_iff_eq_iInf_primeComponent {N : Submodule R M} :
    IsColonSemiprime N ↔ N = ⨅ p : PrimeSpectrum R, primeComponent N p.asIdeal :=
  (isColonSemiprime_tfae N).out 1 2

/-- A submodule $N \le M$ is colon-semiprime iff $N$ is an intersection of prime submodules of $M$.
-/
theorem isColonSemiprime_iff_exists_sInf_isPrime {N : Submodule R M} :
    IsColonSemiprime N ↔ ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ sInf S = N :=
  (isColonSemiprime_tfae N).out 1 3

/-- For every submodule $N \le M$, `N.primeRadical` is colon-semiprime. -/
theorem isColonSemiprime_primeRadical (N : Submodule R M) :
    IsColonSemiprime N.primeRadical := by
  rw [Submodule.primeRadical_def]
  exact isColonSemiprime_sInf fun _ ⟨_, hP⟩ ↦ isColonSemiprime_of_isPrime hP

/-- A submodule $N \le M$ is colon-semiprime if and only if `N.primeRadical = N`. -/
theorem isColonSemiprime_iff_primeRadical_eq_self {N : Submodule R M} :
    IsColonSemiprime N ↔ N.primeRadical = N := by
  refine ⟨fun hN ↦ le_antisymm ?_ (Submodule.le_primeRadical N),
    fun h ↦ h ▸ isColonSemiprime_primeRadical N⟩
  obtain ⟨S, hS, rfl⟩ := isColonSemiprime_iff_exists_sInf_isPrime.mp hN
  rw [Submodule.primeRadical_def]
  exact sInf_le_sInf fun P hP ↦ ⟨sInf_le hP, hS P hP⟩

/-- Every colon-semiprime submodule $K \ge N$ contains `N.primeRadical`. -/
theorem primeRadical_le_of_isColonSemiprime {N K : Submodule R M} (hNK : N ≤ K)
    (hK : IsColonSemiprime K) : N.primeRadical ≤ K :=
  (Submodule.primeRadical_mono hNK).trans_eq (isColonSemiprime_iff_primeRadical_eq_self.mp hK)

/-- Idempotence of `Submodule.primeRadical`. -/
theorem primeRadical_idem (N : Submodule R M) :
    N.primeRadical.primeRadical = N.primeRadical :=
  isColonSemiprime_iff_primeRadical_eq_self.mp (isColonSemiprime_primeRadical N)

/-- For every submodule $N \le M$, `N.primeRadical` is the least colon-semiprime submodule of $M$
containing $N$. -/
theorem isLeast_primeRadical (N : Submodule R M) :
    IsLeast {K : Submodule R M | N ≤ K ∧ IsColonSemiprime K} N.primeRadical :=
  ⟨⟨Submodule.le_primeRadical N, isColonSemiprime_primeRadical N⟩,
    fun _ ⟨hNK, hK⟩ ↦ primeRadical_le_of_isColonSemiprime hNK hK⟩

end DecompositionTheorem

end Papers.arxiv_2610_15869
