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

public import PaperLib.RingTheory.Submodule.Multiplication
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Prime and Colon-Semiprime Submodules: Definitions and Basic Permanence

This module formalizes the foundational definitions and Section 2 permanence lemmas
(`\label{def:semiprime}` and `\label{lem:basic}`) of Jakob Cimprič, *Semiprime and real
submodules of arbitrary modules are intersections of prime and real prime submodules*
(`arXiv:2610.15869`).

Let $R$ be a commutative ring with unity and $M$ an $R$-module. Using `Submodule.IsPrime` for
prime submodules and `Submodule.primeRadical` (`PaperLib.RingTheory.Submodule.Multiplication`)
for the prime radical of a submodule, we define prime modules (`IsPrimeModule`), colon-semiprime
modules (`IsColonSemiprimeModule`), and colon-semiprime submodules (`IsColonSemiprime`, capturing
$m \in (N : m) M \implies m \in N$), and prove all quotient, intersection, submodule,
direct-product, direct-sum, `Finsupp`, and free-module coordinate properties.

## Main declarations

- `IsPrimeModule`, `isPrimeModule_def`, `isPrimeModule_iff`, `IsPrimeModule.nontrivial`,
  `IsPrimeModule.bot_colon_singleton_eq_annihilator`, `IsPrimeModule.isPrime_annihilator`.
- `IsColonSemiprimeModule`, `isColonSemiprimeModule_def`, `isColonSemiprimeModule_iff`,
  `isColonSemiprimeModule_of_subsingleton`.
- `IsColonSemiprime`, `isColonSemiprime_def`, `isColonSemiprime_iff`,
  `IsColonSemiprime.mem_of_mem_colon_singleton_smul_top`, `isColonSemiprime_bot_iff`,
  `isColonSemiprime_top`, `isColonSemiprime_pi_iff`, `isColonSemiprime_finsupp_iff`,
  `isColonSemiprime_ideal_iff`.
- `colon_singleton_eq_bot_colon_quotient`, `colon_univ_eq_annihilator_quotient`,
  `isPrime_bot_iff`, `isPrime_iff_quotient`, `isColonSemiprime_comap_iff_of_surjective`,
  `isColonSemiprime_iff_quotient`, `isColonSemiprime_comap_equiv_iff`,
  `isColonSemiprime_map_equiv_iff`, `isColonSemiprimeModule_congr`,
  `IsPrimeModule.isColonSemiprimeModule`, `isColonSemiprime_of_isPrime`, `isColonSemiprime_sInf`,
  `isColonSemiprime_iInf`, `IsColonSemiprime.inf`, `IsColonSemiprimeModule.of_injective`,
  `IsColonSemiprimeModule.submodule`, `IsPrimeModule.submodule`,
  `IsPrimeModule.submodule_of_ne_bot`, `IsColonSemiprimeModule.pi`,
  `IsColonSemiprimeModule.directSum`, `IsColonSemiprimeModule.finsupp`,
  `IsColonSemiprimeModule.prod`.

## Source correspondence

- Section 1 (`\label{def:semiprime}`, lines 54–59):
  `IsColonSemiprime`, `isColonSemiprime_def`, `isColonSemiprime_iff`,
  `isColonSemiprime_pi_iff`, `isColonSemiprime_finsupp_iff`, `isColonSemiprime_ideal_iff`.
  The prime radical of $N$ uses upstream `Submodule.primeRadical`.
- Section 2 (`\label{sec:prelim}`, `\label{lem:basic}`, lines 101–134):
  `IsPrimeModule`, `IsColonSemiprimeModule`, `colon_singleton_eq_bot_colon_quotient`,
  `colon_univ_eq_annihilator_quotient`, `isPrime_bot_iff`, `isPrime_iff_quotient`,
  `IsPrimeModule.isPrime_annihilator`, `isColonSemiprime_iff_quotient`,
  `IsPrimeModule.isColonSemiprimeModule`, `isColonSemiprime_of_isPrime`, `isColonSemiprime_sInf`,
  `isColonSemiprime_iInf`, `IsColonSemiprime.inf`, `IsColonSemiprimeModule.of_injective`,
  `IsColonSemiprimeModule.submodule`, `IsPrimeModule.submodule`,
  `IsPrimeModule.submodule_of_ne_bot`, `IsColonSemiprimeModule.pi`,
  `IsColonSemiprimeModule.directSum`, `IsColonSemiprimeModule.finsupp`,
  `IsColonSemiprimeModule.prod`.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule
open scoped DirectSum

/-! ### 1. Prime and colon-semiprime modules and submodules -/

section Defs

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ over a commutative ring $R$ is *prime* if $M$ is nontrivial and every nonzero
element $m \in M$ has annihilator $(0 :_R \{m\})$ equal to $\mathrm{Ann}_R(M)$. -/
def IsPrimeModule : Prop :=
  Nontrivial M ∧ ∀ m : M, m ≠ 0 → (⊥ : Submodule R M).colon {m} = Module.annihilator R M

/-- Definitional unfolding of `IsPrimeModule`. -/
theorem isPrimeModule_def :
    IsPrimeModule R M =
      (Nontrivial M ∧
        ∀ m : M, m ≠ 0 → (⊥ : Submodule R M).colon {m} = Module.annihilator R M) := by
  rfl

/-- An $R$-module $M$ over a commutative ring $R$ is *colon-semiprime* if every $m \in M$ belonging
to $\mathrm{Ann}_R(m) \cdot M$ equals $0$. -/
def IsColonSemiprimeModule : Prop :=
  ∀ m : M, m ∈ ((⊥ : Submodule R M).colon {m}) • (⊤ : Submodule R M) → m = 0

/-- Definitional unfolding of `IsColonSemiprimeModule`. -/
theorem isColonSemiprimeModule_def :
    IsColonSemiprimeModule R M =
      ∀ m : M, m ∈ ((⊥ : Submodule R M).colon {m}) • (⊤ : Submodule R M) → m = 0 := by
  rfl

end Defs

section BasicModuleAPI

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Characterization of `IsPrimeModule`. -/
@[grind =]
theorem isPrimeModule_iff :
    IsPrimeModule R M ↔
      Nontrivial M ∧
        ∀ m : M, m ≠ 0 → (⊥ : Submodule R M).colon {m} = Module.annihilator R M := by
  rfl

/-- A prime module is nontrivial. -/
theorem IsPrimeModule.nontrivial (hM : IsPrimeModule R M) : Nontrivial M :=
  hM.1

/-- In a prime module, the annihilator of any nonzero element equals the module annihilator. -/
theorem IsPrimeModule.bot_colon_singleton_eq_annihilator (hM : IsPrimeModule R M) {m : M}
    (hm : m ≠ 0) : (⊥ : Submodule R M).colon {m} = Module.annihilator R M :=
  hM.2 m hm

/-- Characterization of `IsColonSemiprimeModule`. -/
@[grind =]
theorem isColonSemiprimeModule_iff :
    IsColonSemiprimeModule R M ↔
      ∀ m : M, m ∈ ((⊥ : Submodule R M).colon {m}) • (⊤ : Submodule R M) → m = 0 := by
  rfl

/-- If $M$ is colon-semiprime and $m \in \mathrm{Ann}_R(m) \cdot M$, then $m = 0$. -/
theorem IsColonSemiprimeModule.eq_zero_of_mem_colon_singleton_smul_top
    (hM : IsColonSemiprimeModule R M) {m : M}
    (hm : m ∈ ((⊥ : Submodule R M).colon {m}) • (⊤ : Submodule R M)) : m = 0 :=
  hM m hm

/-- Every subsingleton $R$-module is colon-semiprime. -/
theorem isColonSemiprimeModule_of_subsingleton [Subsingleton M] :
    IsColonSemiprimeModule R M :=
  fun m _ ↦ Subsingleton.elim m 0

end BasicModuleAPI

section CoreSubmoduleDefs

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule $N \le M$ over a commutative ring $R$ is *colon-semiprime* if every $m \in M$
satisfying $m \in (N :_R \{m\}) \cdot M$ belongs to $N$. -/
def IsColonSemiprime (N : Submodule R M) : Prop :=
  ∀ m : M, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N

/-- Definitional unfolding of `IsColonSemiprime`. -/
theorem isColonSemiprime_def (N : Submodule R M) :
    IsColonSemiprime N = ∀ m : M, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N := by
  rfl

/-- Characterization of `IsColonSemiprime`. -/
@[grind =]
theorem isColonSemiprime_iff {N : Submodule R M} :
    IsColonSemiprime N ↔ ∀ m : M, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N := by
  rfl

/-- If $N$ is colon-semiprime and $m \in (N :_R \{m\}) \cdot M$, then $m \in N$. -/
theorem IsColonSemiprime.mem_of_mem_colon_singleton_smul_top {N : Submodule R M}
    (hN : IsColonSemiprime N) {m : M} (hm : m ∈ (N.colon {m}) • (⊤ : Submodule R M)) :
    m ∈ N :=
  hN m hm

/-- The zero submodule $\bot \le M$ is colon-semiprime if and only if $M$ is colon-semiprime. -/
theorem isColonSemiprime_bot_iff :
    IsColonSemiprime (⊥ : Submodule R M) ↔ IsColonSemiprimeModule R M := by
  simp only [isColonSemiprime_iff, isColonSemiprimeModule_iff, mem_bot]

/-- The improper submodule $\top \le M$ is always colon-semiprime. -/
@[simp]
theorem isColonSemiprime_top : IsColonSemiprime (⊤ : Submodule R M) :=
  fun _ _ ↦ mem_top

end CoreSubmoduleDefs

section Specializations

variable {R : Type*} [CommRing R]

private lemma mem_smul_top_fin_pi_iff {n : ℕ} (I : Ideal R) {f : Fin n → R} :
    f ∈ I • (⊤ : Submodule R (Fin n → R)) ↔ ∀ i : Fin n, f i ∈ I := by
  refine ⟨fun hf ↦ smul_induction_on hf (fun r hr g _ i ↦ I.mul_mem_right (g i) hr)
    (fun g₁ g₂ hg₁ hg₂ i ↦ I.add_mem (hg₁ i) (hg₂ i)), fun hf ↦ ?_⟩
  have heq : (∑ i : Fin n, (f i) • Pi.single i (1 : R)) = f := by ext j; simp [Pi.single_apply]
  exact heq ▸ sum_mem fun i _ ↦ smul_mem_smul (hf i) mem_top

/-- For an ideal $I$ of $R$, $f : \iota \to_0 R$ lies in $I \cdot \top$ iff every $f(i) \in I$. -/
theorem mem_smul_top_finsupp_iff {ι : Type*} (I : Ideal R) {f : ι →₀ R} :
    f ∈ I • (⊤ : Submodule R (ι →₀ R)) ↔ ∀ i : ι, f i ∈ I := by
  refine ⟨fun hf ↦ smul_induction_on hf
    (fun r hr g _ i ↦ Finsupp.smul_apply r g i ▸ I.mul_mem_right (g i) hr)
    (fun g₁ g₂ hg₁ hg₂ i ↦ Finsupp.add_apply g₁ g₂ i ▸ I.add_mem (hg₁ i) (hg₂ i)), fun hf ↦ ?_⟩
  classical
  have heq : (∑ i ∈ f.support, (f i) • Finsupp.single i (1 : R)) = f := by
    ext j
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finsupp.mem_support_iff, ite_not]
    split_ifs with hj
    · exact hj.symm
    · rfl
  exact heq ▸ sum_mem fun i _ ↦ smul_mem_smul (hf i) mem_top

/-- Coordinate characterization of colon-semiprime submodules of `Fin n → R`. -/
theorem isColonSemiprime_pi_iff {n : ℕ} {N : Submodule R (Fin n → R)} :
    IsColonSemiprime N ↔ ∀ f : Fin n → R, (∀ i : Fin n, f i • f ∈ N) → f ∈ N := by
  simp only [isColonSemiprime_iff, mem_smul_top_fin_pi_iff, mem_colon_singleton]

/-- Coordinate characterization of colon-semiprime submodules of `ι →₀ R`. -/
theorem isColonSemiprime_finsupp_iff {ι : Type*} {N : Submodule R (ι →₀ R)} :
    IsColonSemiprime N ↔ ∀ f : ι →₀ R, (∀ i : ι, f i • f ∈ N) → f ∈ N := by
  simp only [isColonSemiprime_iff, mem_smul_top_finsupp_iff, mem_colon_singleton]

/-- Viewing an ideal $I$ of $R$ as an $R$-submodule of $R$, colon-semiprimality is `I.IsRadical`. -/
theorem isColonSemiprime_ideal_iff {I : Ideal R} :
    IsColonSemiprime (I : Submodule R R) ↔ I.IsRadical := by
  refine ⟨fun hI ↦ ?_, fun hI m hm ↦ ?_⟩
  · rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
    intro a ha
    have hcol : a ∈ (I : Submodule R R).colon {a} := by
      rwa [mem_colon_singleton, smul_eq_mul, ← sq]
    exact hI a (by simpa only [smul_eq_mul, mul_one] using
      smul_mem_smul hcol (mem_top : (1 : R) ∈ ⊤))
  · have hle : ((I : Submodule R R).colon {m}) • (⊤ : Submodule R R) ≤
        (I : Submodule R R).colon {m} :=
      smul_le.mpr fun r hr s _ ↦ ((I : Submodule R R).colon {m}).mul_mem_right s hr
    have hm_col : m ∈ (I : Submodule R R).colon {m} := hle hm
    rw [mem_colon_singleton, smul_eq_mul, ← sq] at hm_col
    exact hI ⟨2, hm_col⟩

end Specializations

/-! ### 2. Quotient, intersection, submodule, and product permanence -/

section SubmodulePermanence

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The elementwise colon ideal $(N :_R \{m\})$ equals $(0 :_R \{N.\mathrm{mkQ}\,m\})$ in $M / N$.
-/
theorem colon_singleton_eq_bot_colon_quotient (N : Submodule R M) (m : M) :
    N.colon {m} = (⊥ : Submodule R (M ⧸ N)).colon {N.mkQ m} := by
  ext r
  rw [mem_colon_singleton, mem_colon_singleton, mem_bot, ← map_smul, mkQ_apply,
    Quotient.mk_eq_zero]

/-- The full-module colon ideal $(N :_R M)$ equals $\mathrm{Ann}_R(M / N)$. -/
theorem colon_univ_eq_annihilator_quotient (N : Submodule R M) :
    N.colon Set.univ = Module.annihilator R (M ⧸ N) :=
  N.annihilator_quotient.symm

private lemma bot_colon_univ_eq_annihilator :
    (⊥ : Submodule R M).colon Set.univ = Module.annihilator R M := by
  ext r
  simp only [mem_colon_univ_iff, mem_bot, Module.mem_annihilator]

/-- The zero submodule $\bot \le M$ is prime if and only if $M$ is a prime $R$-module. -/
theorem isPrime_bot_iff : (⊥ : Submodule R M).IsPrime ↔ IsPrimeModule R M := by
  rw [isPrime_iff, isPrimeModule_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨?_, fun m hm ↦ ?_⟩, fun ⟨hnt, h⟩ ↦ ⟨?_, fun {r m} hrm ↦ ?_⟩⟩
  · contrapose! hne
    exact eq_top_iff'.mpr fun x ↦ (mem_bot R).mpr (Subsingleton.elim x 0)
  · refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [mem_colon_singleton, mem_bot] at hr
      rw [← bot_colon_univ_eq_annihilator]
      exact (h ((mem_bot R).mpr hr)).resolve_left (mt (mem_bot R).mp hm)
    · exact mem_colon_singleton.mpr ((mem_bot R).mpr (Module.mem_annihilator.mp hr m))
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact fun htop ↦ hm ((mem_bot R).mp (htop.symm ▸ mem_top))
  · by_cases hm : m = 0
    · exact Or.inl ((mem_bot R).mpr hm)
    · exact Or.inr (by rwa [bot_colon_univ_eq_annihilator, ← h m hm, mem_colon_singleton])

/-- A submodule $N \le M$ is prime if and only if $M / N$ is a prime $R$-module. -/
theorem isPrime_iff_quotient {N : Submodule R M} :
    N.IsPrime ↔ IsPrimeModule R (M ⧸ N) := by
  rw [← isPrime_bot_quotient_iff, isPrime_bot_iff]

/-- Pulling back a submodule along a surjective $R$-linear map preserves colon-semiprimality. -/
theorem isColonSemiprime_comap_iff_of_surjective {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {N' : Submodule R M'} :
    IsColonSemiprime (N'.comap f) ↔ IsColonSemiprime N' := by
  have htop : (⊤ : Submodule R M') = (⊤ : Submodule R M).map f := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  have hcol : ∀ x : M, (N'.comap f).colon {x} = N'.colon {f x} := fun x ↦ by
    ext r
    simp only [mem_colon_singleton, mem_comap, map_smul]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [htop, ← map_smul''] at hy
    obtain ⟨x', hx', hfx'⟩ := mem_map.mp hy
    have hx'_mem : x' ∈ N'.comap f := h x' (by rwa [hcol, hfx'])
    rwa [mem_comap, hfx'] at hx'_mem
  · exact h (f x) (by rw [htop, ← map_smul'', ← hcol]; exact mem_map_of_mem hx)

/-- A submodule $N \le M$ is colon-semiprime iff $M / N$ is a colon-semiprime $R$-module. -/
theorem isColonSemiprime_iff_quotient {N : Submodule R M} :
    IsColonSemiprime N ↔ IsColonSemiprimeModule R (M ⧸ N) :=
  calc
    IsColonSemiprime N ↔ IsColonSemiprime ((⊥ : Submodule R (M ⧸ N)).comap N.mkQ) :=
      Iff.of_eq (congrArg IsColonSemiprime N.ker_mkQ.symm)
    _ ↔ IsColonSemiprime (⊥ : Submodule R (M ⧸ N)) :=
      isColonSemiprime_comap_iff_of_surjective (mkQ_surjective N)
    _ ↔ IsColonSemiprimeModule R (M ⧸ N) := isColonSemiprime_bot_iff

/-- Pulling back a submodule along an $R$-linear equivalence preserves colon-semiprimality. -/
@[simp, grind =]
theorem isColonSemiprime_comap_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {N' : Submodule R M'} :
    IsColonSemiprime (N'.comap e.toLinearMap) ↔ IsColonSemiprime N' :=
  isColonSemiprime_comap_iff_of_surjective e.surjective

/-- Pushing forward a submodule along an $R$-linear equivalence preserves colon-semiprimality. -/
@[simp, grind =]
theorem isColonSemiprime_map_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {N : Submodule R M} :
    IsColonSemiprime (N.map e.toLinearMap) ↔ IsColonSemiprime N := by
  rw [← isColonSemiprime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- Every prime submodule is colon-semiprime. -/
theorem isColonSemiprime_of_isPrime {P : Submodule R M} (hP : P.IsPrime) :
    IsColonSemiprime P := by
  intro m hm
  by_contra hmP
  have hcol : P.colon {m} = P.colon Set.univ :=
    le_antisymm (fun r hr ↦ hP.mem_colon_univ_of_smul_mem (mem_colon_singleton.mp hr) hmP)
      (colon_mono le_rfl (Set.subset_univ _))
  rw [hcol] at hm
  exact hmP ((smul_le.mpr fun r hr x _ ↦ mem_colon_univ_iff.mp hr x) hm)

/-- An arbitrary `sInf` intersection of colon-semiprime submodules is colon-semiprime. -/
theorem isColonSemiprime_sInf {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, IsColonSemiprime N) : IsColonSemiprime (sInf S) :=
  fun m hm ↦ mem_sInf.mpr fun N hN ↦
    hS N hN m (smul_mono_left (colon_mono (sInf_le hN) Set.Subset.rfl) hm)

/-- An indexed `iInf` intersection of colon-semiprime submodules is colon-semiprime. -/
theorem isColonSemiprime_iInf {ι : Sort*} {f : ι → Submodule R M}
    (hf : ∀ i, IsColonSemiprime (f i)) : IsColonSemiprime (⨅ i, f i) := by
  rw [iInf, isColonSemiprime_def]
  exact isColonSemiprime_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- The binary intersection of two colon-semiprime submodules is colon-semiprime. -/
protected theorem IsColonSemiprime.inf {N₁ N₂ : Submodule R M}
    (h₁ : IsColonSemiprime N₁) (h₂ : IsColonSemiprime N₂) : IsColonSemiprime (N₁ ⊓ N₂) :=
  fun m hm ↦ ⟨h₁ m (smul_mono_left (colon_mono inf_le_left Set.Subset.rfl) hm),
    h₂ m (smul_mono_left (colon_mono inf_le_right Set.Subset.rfl) hm)⟩

end SubmodulePermanence

section ModulePermanence

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If $M$ is a prime $R$-module, then its annihilator $\mathrm{Ann}_R(M)$ is a prime ideal. -/
theorem IsPrimeModule.isPrime_annihilator (hM : IsPrimeModule R M) :
    (Module.annihilator R M).IsPrime := by
  have hbot : (⊥ : Submodule R M).IsPrime := isPrime_bot_iff.mpr hM
  have heq : (⊥ : Submodule R M).colon Set.univ = Module.annihilator R M := by
    ext r; simp only [mem_colon_univ_iff, mem_bot, Module.mem_annihilator]
  exact heq ▸ hbot.isPrime_colon_univ

/-- Linearly equivalent $R$-modules have equivalent `IsColonSemiprimeModule` predicates. -/
theorem isColonSemiprimeModule_congr {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') : IsColonSemiprimeModule R M ↔ IsColonSemiprimeModule R M' := by
  rw [← isColonSemiprime_bot_iff, ← isColonSemiprime_bot_iff,
    ← isColonSemiprime_comap_equiv_iff e]
  have hker : (⊥ : Submodule R M').comap e.toLinearMap = ⊥ := by ext x; simp
  rw [hker]

/-- Every prime $R$-module is colon-semiprime. -/
theorem IsPrimeModule.isColonSemiprimeModule (hM : IsPrimeModule R M) :
    IsColonSemiprimeModule R M :=
  isColonSemiprime_bot_iff.mp (isColonSemiprime_of_isPrime (isPrime_bot_iff.mpr hM))

/-- Colon-semiprimality pulls back along any injective $R$-linear map. -/
theorem IsColonSemiprimeModule.of_injective {L : Type*} [AddCommGroup L] [Module R L]
    (hM : IsColonSemiprimeModule R M) {f : L →ₗ[R] M} (hf : Function.Injective f) :
    IsColonSemiprimeModule R L := by
  intro x hx
  have hcol : (⊥ : Submodule R L).colon {x} = (⊥ : Submodule R M).colon {f x} := by
    ext r
    simp only [mem_colon_singleton, mem_bot, ← map_smul, map_eq_zero_iff f hf]
  have hmem : f x ∈ (((⊥ : Submodule R L).colon {x}) • (⊤ : Submodule R L)).map f :=
    mem_map_of_mem hx
  rw [map_smul'', hcol] at hmem
  exact (map_eq_zero_iff f hf).mp (hM (f x) (smul_mono le_rfl le_top hmem))

/-- Every submodule of a colon-semiprime $R$-module is a colon-semiprime $R$-module. -/
theorem IsColonSemiprimeModule.submodule (hM : IsColonSemiprimeModule R M) (L : Submodule R M) :
    IsColonSemiprimeModule R L :=
  hM.of_injective L.subtype_injective

/-- Every nontrivial submodule of a prime $R$-module is a prime $R$-module. -/
theorem IsPrimeModule.submodule (hM : IsPrimeModule R M) (L : Submodule R M) [Nontrivial L] :
    IsPrimeModule R L := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hxM : (x : M) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hcol : (⊥ : Submodule R L).colon {x} = (⊥ : Submodule R M).colon {(x : M)} := by
    ext r; simp only [mem_colon_singleton, mem_bot]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hcol, hM.bot_colon_singleton_eq_annihilator hxM]
  refine le_antisymm (fun r hr ↦ Module.mem_annihilator.mpr fun y ↦
      Subtype.ext (Module.mem_annihilator.mp hr y.1))
    (fun r hr ↦ ?_)
  rw [← hM.bot_colon_singleton_eq_annihilator hxM, mem_colon_singleton, mem_bot]
  exact congrArg Subtype.val (Module.mem_annihilator.mp hr x)

/-- Every nonzero submodule $L \neq \bot$ of a prime $R$-module is a prime $R$-module. -/
theorem IsPrimeModule.submodule_of_ne_bot (hM : IsPrimeModule R M) {L : Submodule R M}
    (hL : L ≠ ⊥) : IsPrimeModule R L := by
  obtain ⟨m, hmL, hm0⟩ := L.ne_bot_iff.mp hL
  have : Nontrivial L := ⟨⟨m, hmL⟩, 0, fun h ↦ hm0 (congrArg Subtype.val h)⟩
  exact hM.submodule L

/-- An arbitrary direct product $\prod_\alpha M_\alpha$ of colon-semiprime modules is
colon-semiprime. -/
theorem IsColonSemiprimeModule.pi {α : Type*} {Mᵢ : α → Type*} [∀ a, AddCommGroup (Mᵢ a)]
    [∀ a, Module R (Mᵢ a)] (h : ∀ a, IsColonSemiprimeModule R (Mᵢ a)) :
    IsColonSemiprimeModule R (∀ a, Mᵢ a) := by
  intro q hq
  ext a
  have hcol : (⊥ : Submodule R (∀ b, Mᵢ b)).colon {q} ≤ (⊥ : Submodule R (Mᵢ a)).colon {q a} := by
    intro r hr
    rw [mem_colon_singleton, mem_bot] at hr ⊢
    exact congrFun hr a
  have hproj : q a ∈
      (((⊥ : Submodule R (∀ b, Mᵢ b)).colon {q}) • (⊤ : Submodule R (∀ b, Mᵢ b))).map
        (LinearMap.proj a) := mem_map_of_mem hq
  rw [map_smul''] at hproj
  exact h a (q a) (smul_mono hcol le_top hproj)

/-- An arbitrary direct sum $\bigoplus_\alpha M_\alpha$ of colon-semiprime modules is
colon-semiprime. -/
theorem IsColonSemiprimeModule.directSum {α : Type*} {Mᵢ : α → Type*} [∀ a, AddCommGroup (Mᵢ a)]
    [∀ a, Module R (Mᵢ a)] (h : ∀ a, IsColonSemiprimeModule R (Mᵢ a)) :
    IsColonSemiprimeModule R (⨁ a, Mᵢ a) :=
  (IsColonSemiprimeModule.pi h).of_injective (f := DirectSum.coeFnLinearMap R)
    DFunLike.coe_injective

/-- For any colon-semiprime $R$-module $M$, the finitely supported module $\iota \to_0 M$ is
colon-semiprime. -/
theorem IsColonSemiprimeModule.finsupp {ι : Type*} (hM : IsColonSemiprimeModule R M) :
    IsColonSemiprimeModule R (ι →₀ M) :=
  (IsColonSemiprimeModule.pi fun _ ↦ hM).of_injective (f := Finsupp.lcoeFun)
    DFunLike.coe_injective

/-- The binary product $M_1 \times M_2$ of two colon-semiprime $R$-modules is colon-semiprime. -/
theorem IsColonSemiprimeModule.prod {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R M₁] [Module R M₂] (h₁ : IsColonSemiprimeModule R M₁)
    (h₂ : IsColonSemiprimeModule R M₂) : IsColonSemiprimeModule R (M₁ × M₂) := by
  intro q hq
  have hcol₁ : (⊥ : Submodule R (M₁ × M₂)).colon {q} ≤ (⊥ : Submodule R M₁).colon {q.1} := by
    intro r hr
    rw [mem_colon_singleton, mem_bot] at hr ⊢
    exact congrArg Prod.fst hr
  have hcol₂ : (⊥ : Submodule R (M₁ × M₂)).colon {q} ≤ (⊥ : Submodule R M₂).colon {q.2} := by
    intro r hr
    rw [mem_colon_singleton, mem_bot] at hr ⊢
    exact congrArg Prod.snd hr
  have hfst : q.1 ∈
      (((⊥ : Submodule R (M₁ × M₂)).colon {q}) • (⊤ : Submodule R (M₁ × M₂))).map
        (LinearMap.fst R M₁ M₂) := mem_map_of_mem hq
  have hsnd : q.2 ∈
      (((⊥ : Submodule R (M₁ × M₂)).colon {q}) • (⊤ : Submodule R (M₁ × M₂))).map
        (LinearMap.snd R M₁ M₂) := mem_map_of_mem hq
  rw [map_smul''] at hfst hsnd
  exact Prod.ext (h₁ q.1 (smul_mono hcol₁ le_top hfst)) (h₂ q.2 (smul_mono hcol₂ le_top hsnd))

end ModulePermanence

end Papers.arxiv_2610_15869
